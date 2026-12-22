import Lean.Data.Json
import AdaptCert.Bretz
import AdaptCert.Protocol

open Lean (Json)
open AdaptCert

/-!
# adaptcert-check CLI

Reads `{"weights": [r, ...], "transitions": [[r, ...], ...]}` from stdin, with each rational `r`
given as `{"num": int, "den": nat}`, and prints

* `{"verdict": "CERTIFIED", "route": "bretz" | "exhaustive", ...}` when `certifyFast` returns
  `true` (then `Certified` holds by `certifyFast_sound`, and `fwer_le` gives strong FWER control
  at every level `α`). Route `bretz`: the graph satisfies `Valid` (`certified_of_valid`, any `m`).
  Route `exhaustive`: `Valid` fails but `Commutes ∧ Mono ∧ Budget` hold on all `2^m` intersections
  (`certify_iff`), run only for `m ≤ maxExhaustive`;
* `{"verdict": "UNKNOWN", "route": ..., "valid": {...}, ...}` otherwise, with the failed
  conditions and, after the exhaustive check, a violating intersection when one exists
  (diagnostics only, no proof attached);
* `{"verdict": "INVALID_INPUT", "error": ...}` on malformed input.

A top-level `"protocol"` key selects protocol mode (see `handleProtocol`): the two-stage adaptive
protocol DSL of `AdaptCert.Protocol`, checked by `checkProtocol`. The graph-only mode is unchanged.

Every `CERTIFIED` verdict also carries `"proved"` (the theorems the verdict rests on), an
explicit `"assumptions"` list (the premises of the cited theorems that the checker does not
prove: `certifiedAssumptions` for `fwer_le`, `protocolAssumptions` in protocol mode) and the scope
note `"out_of_scope"` (`outOfScope`); graph-mode verdicts also carry `"notes"` (`certifiedNotes`,
information about the conclusion). `UNKNOWN`, `REJECTED` and `INVALID_INPUT` outputs carry none of
these. Every theorem name in a `"proved"` list is written with `thm%`, which fails to compile
unless the name resolves to a declaration.
-/

open Lean Elab Term in
/-- `thm% foo.bar` is the string `"foo.bar"`; elaboration fails unless `foo.bar` resolves to a
    declaration. Every theorem name the CLI reports in `"proved"` goes through it, so a renamed or
    deleted theorem breaks the build instead of silently leaving a dangling name in the output. -/
elab "thm% " id:ident : term => do
  discard <| realizeGlobalConstNoOverloadWithInfo id
  return mkStrLit id.getId.toString

/-- Largest graph for the exhaustive route, which enumerates all `2^m` intersection graphs. -/
def maxExhaustive : Nat := 10

/-- One entry of the `"assumptions"` list. `discharged_by` is always `null`: the premise is the
    user's responsibility (not proved by this checker). -/
private def assumption (id statement : String) : Json :=
  Json.mkObj [("id", Json.str id), ("statement", Json.str statement),
    ("discharged_by", Json.null)]

/-- Every premise of `fwer_le` (and one piece of information about its conclusion) that the
    checker does not prove. Extend this list when a new premise or caveat appears. -/
def certifiedAssumptions : Array Json := #[
  assumption "superuniform_nulls"
    "Each true-null p-value is super-uniform: mu {p_i <= u} <= u for all u (hypothesis `hsu` of \
     `fwer_le`). This is the user's responsibility; for Gaussian p-value DGPs the dgptype lemma \
     `fwer_gaussianPValues` discharges it.",
  assumption "alpha_nonneg"
    "The significance level satisfies 0 <= alpha (hypothesis `hα` of `fwer_le`); trivially \
     checked on the user side."]

/-- Information about the conclusion (not premises). -/
def certifiedNotes : Array String := #[
  "The bound is on the outer probability mu(RejectsSome) <= alpha of the event that some true \
   null is rejected; no assumption is made on the joint dependence of the p-values."]

/-- Phenomena that no theorem here addresses. -/
def outOfScope : Array String :=
  #["operational bias", "model misspecification", "missing data", "analysis software correctness"]

/-- A `CERTIFIED` verdict: `base` (route, ...) plus the proved theorems, the assumptions, any
    `extra` fields and the scope note. -/
private def certifiedObj (base : List (String × Json)) (proved : Array String)
    (assumptions : Array Json) (extra : List (String × Json) := []) : Json :=
  Json.mkObj ((("verdict", Json.str "CERTIFIED") :: base) ++
    [("proved", Json.arr (proved.map Json.str)), ("assumptions", Json.arr assumptions)] ++ extra ++
    [("out_of_scope", Json.arr (outOfScope.map Json.str))])

/-- The graph-mode `CERTIFIED` verdict. `routeThm` names the theorem that produced `Certified`
    for this route. -/
private def certifiedJson (routeThm : String) (base : List (String × Json)) : Json :=
  certifiedObj base #[routeThm, thm% fwer_le] certifiedAssumptions
    [("notes", Json.arr (certifiedNotes.map Json.str))]

private def parseRat (j : Json) : Except String Rat := do
  let num ← (← j.getObjVal? "num").getInt?
  let den ← (← j.getObjVal? "den").getNat?
  if den == 0 then throw "rational denominator cannot be 0"
  pure ((num : Rat) / (den : Rat))

private def parseRow (j : Json) : Except String (Array Rat) := do
  (← j.getArr?).mapM parseRat

private def ratJson (q : Rat) : Json :=
  Json.mkObj [("num", Json.num q.num), ("den", Json.num q.den)]

private def setJson {m : Nat} (J : Finset (Fin m)) : Json :=
  Json.arr ((List.finRange m).filter (· ∈ J) |>.map (fun i => Json.num i.1)).toArray

/-- Which of the conditions of `Valid` hold (diagnostics only). -/
def validJson {m : Nat} (s : State m) : Json :=
  Json.mkObj [
    ("weights_nonneg", Json.bool (decide (∀ i, 0 ≤ s.w i))),
    ("weights_sum_le_one", Json.bool (decide (∑ i, s.w i ≤ 1))),
    ("weight_sum", ratJson (∑ i, s.w i)),
    ("transitions_nonneg", Json.bool (decide (∀ l k, 0 ≤ s.g l k))),
    ("no_self_loops", Json.bool (decide (∀ l, s.g l l = 0))),
    ("rows_sum_le_one", Json.bool (decide (∀ l, ∑ k, s.g l k ≤ 1))),
    ("rows_over_one", Json.arr ((List.finRange m).filter (fun l => ¬ (∑ k, s.g l k ≤ 1))
      |>.map (fun l => Json.num l.1)).toArray)]

/-- The graph state with weights `w` and transitions `g` (missing entries read as `0`). -/
private def mkState (m : Nat) (w : Array Rat) (g : Array (Array Rat)) : State m :=
  ⟨fun i => w.getD i.1 0, fun l k => (g.getD l.1 #[]).getD k.1 0⟩

private def checkSquare (m : Nat) (g : Array (Array Rat)) : Except String Unit :=
  if g.size != m || g.any (·.size != m) then throw "transitions must be an m x m matrix"
  else pure ()

def run (m : Nat) (w : Array Rat) (g : Array (Array Rat)) : Json :=
  let s0 := mkState m w g
  if decide (Valid s0) then
    certifiedJson (thm% certified_of_valid) [("route", "bretz"), ("m", Json.num m)]
  else if m > maxExhaustive then
    Json.mkObj [("verdict", "UNKNOWN"), ("route", "none"), ("m", Json.num m),
      ("valid", validJson s0),
      ("reason", Json.str s!"graph violates the Bretz conditions and has more than \
        {maxExhaustive} hypotheses for the exhaustive check")]
  else if certify s0 then
    certifiedJson (thm% certify_iff)
      [("route", "exhaustive"), ("m", Json.num m), ("valid", validJson s0)]
  else
    let c := decide (Commutes s0)
    let mo := decide (Mono s0)
    let b := decide (Budget s0)
    let bw := match budgetWitness s0 with
      | none => Json.null
      | some (J, tot) => Json.mkObj [("set", setJson J), ("weight_sum", ratJson tot),
          ("weights", Json.arr ((List.finRange m).filter (· ∈ J) |>.map
            (fun i => ratJson ((stateOf s0 J).w i))).toArray)]
    let cw := match commuteWitness s0 with
      | none => Json.null
      | some (J, j) => Json.mkObj [("set", setJson J), ("removed", Json.num j.1)]
    Json.mkObj [("verdict", "UNKNOWN"), ("route", "exhaustive"), ("m", Json.num m),
      ("valid", validJson s0), ("commutes", Json.bool c),
      ("mono", Json.bool mo), ("budget", Json.bool b), ("budget_witness", bw),
      ("commute_witness", cw)]

/-! ### Protocol mode -/

private def parseStrings (j : Json) (key : String) : Except String (List String) := do
  (← (← j.getObjVal? key).getArr?).toList.mapM (·.getStr?)

private def parseWeightSpec (j : Json) : Except String WeightSpec := do
  match ← (← j.getObjVal? "type").getStr? with
  | "fixed" => pure (.fixed (← parseRat (← j.getObjVal? "t")))
  | "interim_choice" =>
    pure (.interimChoice (← (← (← j.getObjVal? "options").getArr?).toList.mapM parseRat))
  | t => throw s!"unknown weights type '{t}' (expected fixed or interim_choice)"

private def parseCombination (j : Json) : Except String Combination := do
  match ← (← j.getObjVal? "type").getStr? with
  | "inverse_normal" => pure (.inverseNormal (← parseWeightSpec (← j.getObjVal? "weights")))
  | "fisher" =>
    pure (.fisher (← parseRat (← j.getObjVal? "alpha1")) (← parseRat (← j.getObjVal? "alpha0"))
      (← parseRat (← j.getObjVal? "c")))
  | t => throw s!"unknown combination type '{t}' (expected inverse_normal or fisher)"

private def parseAdaptKind (j : Json) : Except String AdaptKind := do
  match ← j.getStr? with
  | "sample_size" => pure .sampleSize
  | "drop_arms" => pure .dropArms
  | "enrich" => pure .enrich
  | "allocation_ratio" => pure .allocationRatio
  | "reallocate" => pure .reallocate
  | t => throw s!"unknown adaptation '{t}' (expected sample_size, drop_arms, enrich, \
      allocation_ratio or reallocate)"

private def parseHypothesis (j : Json) : Except String (String × Cutoff) := do
  let name ← (← j.getObjVal? "name").getStr?
  let cutoff ← match ← (← j.getObjVal? "stage1_cutoff").getStr? with
    | "prefixed" => pure Cutoff.prefixed
    | "after_interim" => pure Cutoff.afterInterim
    | t => throw s!"unknown stage1_cutoff '{t}' (expected prefixed or after_interim)"
  pure (name, cutoff)

private def parseClosure (m : Nat) (j : Json) : Except String (ClosureSpec m) := do
  match ← (← j.getObjVal? "type").getStr? with
  | "graph" =>
    let w ← (← j.getObjVal? "weights").getArr? >>= (·.mapM parseRat)
    let g ← (← j.getObjVal? "transitions").getArr? >>= (·.mapM parseRow)
    if w.size != m then throw s!"graph has {w.size} weights but {m} hypotheses are declared"
    checkSquare m g
    pure (.graph (mkState m w g))
  | "explicit" =>
    let xs ← (← j.getObjVal? "intersections").getArr?
    let tests ← xs.toList.mapM fun x => do
      let set ← (← (← x.getObjVal? "set").getArr?).mapM (·.getNat?)
      let ws ← (← (← x.getObjVal? "weights").getArr?).mapM parseRat
      if set.size != ws.size then throw "an intersection needs one weight per element of its set"
      if set.any (· ≥ m) then throw s!"intersection index out of range (m = {m})"
      if set.toList.eraseDups.length != set.size then
        throw "an intersection lists a hypothesis index more than once"
      let J : Finset (Fin m) := Finset.univ.filter fun i => set.contains i.1 = true
      let w : Fin m → ℚ := fun i =>
        match set.findIdx? (· == i.1) with
        | some k => ws.getD k 0
        | none => 0
      pure (J, w)
    pure (.explicit tests)
  | "co_primary" => pure .coPrimary
  | "simes" => pure .simes
  | "dunnett" =>
    let rho ← parseRat (← j.getObjVal? "rho")
    let xs ← (← j.getObjVal? "critical_values").getArr?
    let crits ← xs.toList.mapM fun x => do
      let k ← (← x.getObjVal? "k").getNat?
      let d ← parseRat (← x.getObjVal? "d")
      pure (k, d)
    pure (.dunnett rho crits)
  | t => throw s!"unknown closure type '{t}' (expected graph, explicit, co_primary, simes or dunnett)"

private def parseStage2Mode (pj : Json) : Except String Stage2Mode := do
  match pj.getObjVal? "stage2_statistic" with
  | .error _ => pure .cohorts
  | .ok j =>
    match ← (← j.getObjVal? "type").getStr? with
    | "cohorts" => pure .cohorts
    | "logrank_increments" =>
      pure (.logrankIncrements
        (← j.getObjValAs? Bool "decision_uses_only_interim_statistics"))
    | t => throw s!"unknown stage2_statistic type '{t}' (expected cohorts or logrank_increments)"

/-- The premises of the protocol soundness theorems that the checker does not prove. -/
def protocolAssumptions (P : Protocol m) : Array Json :=
  let declared := assumption "declared_dataflow"
      "The declared interim_reads, stage2_uses, stage2_statistic and per-hypothesis \
       stage1_cutoff match what the analysis actually does. The checker audits the \
       declaration's consistency (declared cohorts, disjointness or increments mode, pre-fixed \
       cutoffs), not its truth."
  let declaredAdapt := assumption "declared_adaptations"
      "The declared adaptations and interim_efficacy_stop match the trial: an interim \
       reallocation of hypothesis weights or conditional error is declared as `reallocate`, and \
       an absent interim_efficacy_stop means that no hypothesis can be rejected at the interim. \
       An undeclared reallocation or interim rejection is outside the theorem, and the checker \
       cannot detect it."
  let oneSided := assumption "one_sided_tests"
      "Every hypothesis is tested one-sided: a large statistic is evidence against the null, \
       p-values are upper-tail (`p = 1 - Phi(z)`), and the null law below is the law at the \
       boundary of a one-sided null (a point null)."
  -- Dropped arms: the keep-aware p-value (`p = 1` for a dropped hypothesis) is used by every
  -- inverse-normal route except group-sequential boundaries and Dunnett, which use the combined
  -- statistic of every hypothesis.
  let usesStat := match P.closure, P.interimEfficacyStop with
    | .dunnett _ _, _ | _, .boundaries _ => true
    | _, _ => false
  let dropped := match P.combination with
    | .fisher .. => #[]
    | .inverseNormal .. =>
      if P.closure matches .simes then #[assumption "dropped_arms"
        "No hypothesis is dropped at the interim (`keep = true` in the realization): the checker \
         rejects drop_arms and enrich with a Simes closure, because the PRDS premise requires \
         every true-null combined p-value to be exactly U[0,1]."]
      else if usesStat then #[assumption "dropped_arms"
        "The proved procedure uses the combined statistic of every hypothesis, including one \
         whose arm is dropped at the interim: a dropped arm needs a stage-2 statistic with the \
         stated null law (for instance an auxiliary N(0,1) variable independent of the trial), \
         and the trial's rejections must lie among those of the closed test on these \
         statistics."]
      else #[assumption "dropped_arms"
        "A hypothesis whose arm is dropped at the interim gets combined p-value 1 and is never \
         rejected (`keep = false` in the realization)."]
  -- By stage-2 mode: the data-flow assumptions, and the stage-2 null law of the inverse-normal
  -- combination.
  let (flow, stage2Null) := match P.stage2Mode with
    | .cohorts => (#[
      assumption "cohort_independence"
        "The data of the cohorts not read at the interim are generated by a kernel \
         `nu : Kernel D Omega2` that depends on stage 1 only through the chosen design: they come \
         from new or independent patients.",
      assumption "interim_rule_measurable"
        "The interim adaptation rule `d : Omega1 -> D` and the statistics are measurable; `d` is \
         otherwise arbitrary (sample size, arm selection, enrichment)."],
      assumption "stage2_null_marginal"
        "For each true null i and each design delta, the stage-2 statistic is marginally N(0,1) \
         under mu1 x nu(delta) (`null₂`); since the declared cohorts are disjoint it does not \
         read stage-1 data, so this is also its conditional law. Joint dependence across \
         hypotheses is unrestricted.")
    | .logrankIncrements _ => (#[
      assumption "stage2_kernel"
        "Omega1 holds the complete data (including all later follow-up) of the patients whose \
         data the interim read; the data of patients enrolled after the interim are generated by \
         a kernel `nu : Kernel D Omega2` given the chosen design.",
      assumption "decision_uses_only_interim_statistics"
        "The interim adaptation rule is `d = g(Z1)`, a measurable function of the vector of \
         interim log-rank statistics alone (no secondary endpoints, safety data, subgroup or \
         patient-level information of the interim patients); the design space D is countable \
         (integer event counts, finitely many arm choices). This is the condition under which \
         stage-wise log-rank increments are valid (Bauer & Posch 2004; Magirr et al. 2016); \
         the checker takes it from the protocol's declaration."],
      assumption "independent_increments"
        "For each true null i and each fixed design delta, the stage-2 log-rank increment is \
         N(0,1) and independent of the vector of interim statistics under mu1 x nu(delta) \
         (`increments`): the asymptotic independent-increments property of the log-rank score \
         process (Tsiatis 1981), assumed exact. Joint dependence across hypotheses is \
         unrestricted.")
  let comb := match P.combination with
    | .inverseNormal .. => #[
      assumption "stage1_null_normal"
        "For each true null i and each fixed design, the stage-1 statistic computed at its \
         pre-fixed cutoff is exactly N(0,1) (`null₁`).",
      stage2Null]
    | .fisher .. => #[
      assumption "stage1_p_uniform"
        "For each true null i and each fixed design, the stage-1 p-value computed at its \
         pre-fixed cutoff is exactly U[0,1] (`stage1_unif`).",
      assumption "stage2_p_marginal_valid"
        "For each true null i and each design delta, the stage-2 p-value is marginally \
         super-uniform under mu1 x nu(delta) (`stage2_valid`); since the declared cohorts are \
         disjoint it does not read stage-1 data, so this is also its conditional validity."]
  let realloc := if decide P.Reallocates then #[
      assumption "interim_conditional_error"
        "The adapted local test of the true-null intersection, decided at the interim, has \
         conditional error given the stage-1 data at most that of the pre-planned weighted \
         Bonferroni test run on the pre-planned design (`cep`). This is a computation done by \
         the DMC / statistician at the interim; the checker cannot do it in advance. Since the \
         true-null set is unknown, it has to be checked for every intersection the adaptation \
         changes."]
    else #[]
  let closureAssump := match P.closure with
    | .simes => #[
      assumption "prds_dependence"
        "The combined p-values satisfy Positive Regression Dependence on a Subset (PRDS) on the \
         true-null set (`hprds` of `adaptive_simes_closed_fwer_le`). The formal condition `PRDS` \
         normalizes by the thresholds, so it also requires each true-null p-value to be exactly \
         U[0,1]; for such p-values it follows from the usual PRDS condition."]
    | .dunnett _ _ => #[
      assumption "equicorrelated_dunnett"
        "The combined z-statistics on the true-null set satisfy the equicorrelated Gaussian \
         Dunnett bound with the declared correlation rho (`hdun` of \
         `adaptive_dunnett_closed_fwer_le`). This premise carries the whole distributional \
         claim for the adaptively realized statistics: it presumes the same correlation in both \
         stages (an unchanged allocation ratio) and known variances (normal, not multivariate \
         t)."]
    | _ => #[]
  #[declared, declaredAdapt, oneSided] ++ flow ++ comb ++ dropped ++ realloc ++ closureAssump

private def violationJson (names : Array String) (v : Violation) : Json :=
  let base := [("id", Json.str v.id), ("message", Json.str v.message),
    ("witness_theorem", Json.str v.witness), ("basis", Json.str v.basis)]
  Json.mkObj (match v with
    | .infoLeak shared => base ++ [("cohorts", Json.arr (shared.map Json.str).toArray)]
    | .unknownCohort ns => base ++ [("cohorts", Json.arr (ns.map Json.str).toArray)]
    | .closureIncomplete ms => base ++ [("missing_intersection", Json.arr (ms.map (Json.num ·)).toArray)]
    | .stage1CutoffDesignDependent i =>
      base ++ [("hypothesis_index", Json.num i), ("hypothesis", Json.str (names.getD i ""))]
    | _ => base)

/-- The theorems a `CERTIFIED` protocol verdict rests on, in proof order: the checker's
    specification, the closure, the soundness theorem for this combination and closure, and the
    ingredients of its proof. -/
private def provedTheorems (P : Protocol m) : Array String :=
  let closure : Array String := match P.closure with
    | .graph _ => #[thm% certifyFast_sound]
    | .explicit _ => #[thm% ClosureSpec.weights_spec]
    | .coPrimary => match P.interimEfficacyStop with
      | .boundaries _ => #[thm% ClosureSpec.weights_spec]
      | _ => #[thm% ClosureSpec.weights_spec, thm% Protocol.localTest_subset_bonf]
    | .simes => #[thm% simes_le, thm% adaptive_simes_closed_fwer_le]
    | .dunnett _ _ =>
      #[thm% Dunnett.dunnett_integral_le_upper, thm% adaptive_dunnett_closed_fwer_le]
  let soundness : Array String := match P.combination, P.closure, P.interimEfficacyStop with
    | .inverseNormal .., .simes, _ => #[thm% protocol_sound_invNormal_simes]
    | .inverseNormal .., .dunnett _ _, _ => #[thm% protocol_sound_invNormal_dunnett]
    | .inverseNormal .., .coPrimary, .boundaries _ =>
      #[thm% protocol_sound_invNormal_gs, thm% protocol_sound_invNormal_gs_coPrimary]
    | .inverseNormal .., _, .boundaries _ => #[thm% protocol_sound_invNormal_gs]
    | .inverseNormal .., _, _ => #[thm% protocol_sound_invNormal]
    | .fisher .., _, _ => #[thm% protocol_sound_fisher]
  let flow : Array String := match P.stage2Mode with
    | .cohorts => #[thm% flow_map_eq]
    | .logrankIncrements _ =>
      #[thm% incr_joint_law, thm% InvNormalData.pvalueWith_superUniform_incr]
  let route : Array String := match P.combination, P.interimEfficacyStop with
    | .inverseNormal .., .boundaries _ =>
      #[thm% invNormal_gs_le, thm% GroupSeq.gs_prob_le_gsUpperBound] ++ flow
    | .inverseNormal .., _ =>
      #[thm% invNormal_law, thm% tail_superUniform] ++ flow ++
        (match P.closure with
          | .simes | .dunnett _ _ => #[]
          | _ =>
            if decide P.Reallocates then
              #[thm% adaptive_graph_fwer_le, thm% preCondError_lintegral_le]
            else #[thm% adaptive_graph_nonadaptive_fwer_le])
    | .fisher .., _ =>
      #[thm% bauerKoehne_level, thm% flow_superUniform, thm% log_le_logUpper]
  #[thm% checkProtocol_eq_nil_iff] ++ closure ++ soundness ++ route

def runProtocol {m : Nat} (name : String) (hyps : Array String) (P : Protocol m) : Json :=
  match checkProtocol P with
  | [] =>
    let kind := match P.combination with
      | .inverseNormal .. => "inverse_normal"
      | .fisher .. => "fisher"
    certifiedObj [("name", Json.str name), ("combination", Json.str kind), ("m", Json.num m),
      ("hypotheses", Json.arr (hyps.map Json.str))] (provedTheorems P) (protocolAssumptions P)
  | vs =>
    Json.mkObj [("verdict", "REJECTED"), ("name", Json.str name),
      ("hypotheses", Json.arr (hyps.map Json.str)),
      ("violations", Json.arr (vs.map (violationJson hyps)).toArray)]

/-- Protocol mode: `{"protocol": {...}}`. -/
def handleProtocol (j : Json) : Except String Json := do
  let pj ← j.getObjVal? "protocol"
  -- Absent means unnamed; a present name must be a string.
  let name ← match pj.getObjVal? "name" with
    | .error _ => pure ""
    | .ok v => match v.getStr? with
      | .ok s => pure s
      | .error _ => throw "name must be a string"
  let alpha ← parseRat (← pj.getObjVal? "alpha")
  let hyps ← (← pj.getObjVal? "hypotheses").getArr? >>= (·.mapM parseHypothesis)
  let m := hyps.size
  if m == 0 then throw "no hypotheses"
  let closure ← parseClosure m (← pj.getObjVal? "closure")
  let comb ← parseCombination (← pj.getObjVal? "combination")
  let cohorts ← parseStrings pj "cohorts"
  let interimReads ← parseStrings pj "interim_reads"
  let stage2Uses ← parseStrings pj "stage2_uses"
  let adaptations ← (← pj.getObjVal? "adaptations").getArr? >>= (·.mapM parseAdaptKind)
  let stage2Mode ← parseStage2Mode pj
  -- Absent means no interim rejection; boolean `false`/`true` or boundary object.
  let interimEfficacyStop ← match pj.getObjVal? "interim_efficacy_stop" with
    | .error _ => pure InterimEfficacySpec.none
    | .ok v =>
      match v.getBool? with
      | .ok false => pure InterimEfficacySpec.none
      | .ok true => pure InterimEfficacySpec.unspecified
      | .error _ =>
        match v.getObjVal? "boundaries" with
        | .ok arr =>
          let xs ← arr.getArr?
          let entries ← xs.toList.mapM fun e => do
            let w ← parseRat (← e.getObjVal? "weight")
            let c1 ← parseRat (← e.getObjVal? "c1")
            let c2 ← parseRat (← e.getObjVal? "c2")
            pure (w, c1, c2)
          pure (.boundaries entries)
        | .error _ =>
          let c1 ← parseRat (← v.getObjVal? "c1")
          let c2 ← parseRat (← v.getObjVal? "c2")
          pure (.boundaries [(1, c1, c2)])
  pure (runProtocol name (hyps.map (·.1))
    { alpha, closure, combination := comb, cohorts, interimReads, stage2Uses,
      adaptations := adaptations.toList, stage1Cutoff := fun i => (hyps.getD i.1 ("", .prefixed)).2,
      stage2Mode, interimEfficacyStop : Protocol m })

def handle (input : String) : Json :=
  match (do
      let j ← Json.parse input
      if (j.getObjVal? "protocol").isOk then return ← handleProtocol j
      let w ← (← j.getObjVal? "weights").getArr? >>= (·.mapM parseRat)
      let g ← (← j.getObjVal? "transitions").getArr? >>= (·.mapM parseRow)
      let m := w.size
      if m == 0 then throw "no hypotheses"
      checkSquare m g
      pure (run m w g) : Except String Json) with
  | .ok r => r
  | .error e => Json.mkObj [("verdict", "INVALID_INPUT"), ("error", Json.str e)]

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  IO.println (handle input).compress
