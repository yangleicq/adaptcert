# AdaptCert

[![Lean](https://github.com/yangleicq/adaptcert/actions/workflows/lean.yml/badge.svg)](https://github.com/yangleicq/adaptcert/actions/workflows/lean.yml)

**Machine-checked type I error and strong FWER control for adaptive clinical trial designs in Lean 4.**

Paper: *Machine-Checked Type I Error Control: Bounding Decision Uncertainty in Adaptive Clinical
Trial Designs*, by Lei Yang, Fei Jiang, Yi Wang and Tianyu Ding,
[arXiv:2612.36078](https://arxiv.org/abs/2612.36078) ([PDF](https://arxiv.org/pdf/2612.36078)).
The LaTeX source is in [`paper/`](paper/).

A confirmatory adaptive trial must keep its type I error, the probability that chance alone
produces a false claim of efficacy, at most a prespecified α. Interim decisions (re-estimating the
sample size, dropping an arm, enriching a subgroup) react to the same data that this bound
describes, and the conditions that preserve it are usually checked by hand. `adaptcert-check`
reads a structured description of a two-stage protocol and checks it against theorems proved in
Lean 4. It answers `CERTIFIED`, naming the theorems the certificate rests on and the modeling
assumptions that remain, or `REJECTED`, naming each failed condition and the Lean theorem behind
it, often a machine-checked counterexample in which the error exceeds α.

A seamless Phase 2/3 design with two doses against a shared control, Holm multiplicity, interim arm
dropping and sample-size re-estimation is certified, resting on the soundness theorem
`protocol_sound_invNormal` among others:

```console
$ adaptcert-check < examples/protocols/ai11-valid-two-arm-selection.json | jq -r .verdict
CERTIFIED
```

Let the final analysis reuse the stage-1 patients the interim looked at, and it is rejected, with
the Lean theorem showing that such a design can exceed α:

```console
$ jq '.protocol.stage2_uses = ["stage1", "stage2"]' examples/protocols/ai11-valid-two-arm-selection.json \
    | adaptcert-check | jq -c '.violations[] | {id, basis, witness_theorem}'
{"id":"info_leak","basis":"counterexample","witness_theorem":"AdaptCert.flow_check_necessary"}
```

**New to `adaptcert`?** Start with the walkthrough
[`examples/check_your_protocol.md`](examples/check_your_protocol.md): it describes this design field
by field, shows four ways an adaptive design loses type I error control (each rejected, each fixed
by one field), and ends with two published trials whose posted documents fail a condition.

## Quick start

### Use the checker (no Lean needed)

Each [GitHub release](https://github.com/yangleicq/adaptcert/releases) has `adaptcert-check`
binaries for macOS 11 or later (Apple silicon and Intel) and Linux (x86-64 and ARM64; glibc 2.35
or later), built by CI from the release tag:

```sh
curl -LO https://github.com/yangleicq/adaptcert/releases/download/v0.1.0/adaptcert-check-v0.1.0-macos-arm64.tar.gz
tar xzf adaptcert-check-v0.1.0-macos-arm64.tar.gz
export PATH="$PWD/adaptcert-check-v0.1.0-macos-arm64:$PATH"
```

Replace `macos-arm64` with `macos-x86_64`, `linux-x86_64` or `linux-arm64` as needed. On macOS, a
binary downloaded with a browser instead of `curl` is quarantined; `xattr -d
com.apple.quarantine adaptcert-check` releases it. The examples above need a clone of this
repository and [`jq`](https://jqlang.org/).

### Build from source

With [elan](https://github.com/leanprover/elan) (the Lean toolchain is pinned in
`lean/lean-toolchain`):

```sh
cd lean
lake exe cache get          # prebuilt Mathlib (otherwise lake builds Mathlib from source, which takes hours)
lake build adaptcert-check  # the checker, at lean/.lake/build/bin/adaptcert-check
```

`lake build` without a target also builds every proof; [Build](#build) and
[Reproducing the paper](#reproducing-the-paper) cover the axiom audit and the evaluation corpus.

## Background

> Within a formal model of the trial, verification rules out an entire class of errors (procedure
> logic and multiplicity) and makes every remaining assumption explicit and auditable.

Confirmatory adaptive clinical trials—using unblinded sample-size re-estimation, seamless Phase 2/3
treatment selection, adaptive population enrichment, or mid-trial design modifications—rely on
subtle pre-specification and conditional-independence invariants (*p-clud*, the Conditional Error
Principle, and adaptive closed testing) to control the family-wise error rate (FWER) under FDA and
EMA regulatory guidance. `adaptcert` formalizes these principles in Lean 4 on top of Mathlib's
Markov-kernel probability theory and composes them with its own machine-checked graphical
multiplicity layer and with the proved null p-value contracts of
[`dgptype`](https://github.com/yangleicq/dgptype) (a separate study, used as a Lake dependency).

## Trust boundary

A proof guarantees its conclusion only relative to its hypotheses. AdaptCert separates the two:

- **Proved (within the formal model):** procedure logic and multiplicity. This covers closed-testing
  completeness, order independence of the graph update and FWER control for every rejection
  order, intersection weight budgets, and the
  passage from conditional to unconditional error. The ordinary inverse-normal graphical
  shortcut covers every valid rejection order without reallocation. Explicit group-sequential
  boundaries and reallocated tests are certified via closed testing, not that shortcut.
  Closed Simes requires PRDS (in a form that needs exactly uniform true-null p-values), so the
  checker rejects it with dropped arms (`simes_dropped_arms_unsupported`); Dunnett
  requires the equicorrelated Gaussian maximum bound for the realized statistics. All tests are
  one-sided.
- **Explicit and auditable (assumed, stated as Lean hypotheses):** every remaining premise appears
  in a theorem's signature. Examples are conditional super-uniformity of stage-2 p-values
  (`CondSuperUniform`, *p-clud*), the conditional error bound `hcond`, the error budget
  `∫⁻ A ≤ α`, and measurability of rejection regions. The proofs use only Lean's standard
  axioms. The JSON front end of `adaptcert-check` (`lean/Main.lean`), its prose assumption list,
  and the encoding of a protocol into JSON are not verified. Assumptions about whether a real
  trial fits the model (e.g. that pimodivir's weights may be treated as fixed given the interim
  enrolment) are not reported by the checker; they are stated per trial in the paper.
- **Out of scope:** operational bias (unblinding leaks, post-interim changes in who enrolls), model
  misspecification, missing data, and the correctness of the software that runs the analysis. A
  certificate does not address these, and does not replace review of them.

## What is proved (`lean/AdaptCert/`)

| Theorem | File | Statement |
|---|---|---|
| `condError_le` | `AdaptCert/ConditionalError.lean` | **Müller–Schäfer Conditional Error Principle (2004), integration step:** under any two-stage adaptive law `μ₁ ⊗ₘ κ`, if conditional type I error given stage-1 data `ω₁` is bounded a.e. by `A ω₁` with `∫⁻ A ∂μ₁ ≤ α`, then unconditional type I error is at most `α`. `A` is a premise; `preCondError_lintegral_le` derives it from a pre-planned graph. |
| `combTest_le` | `AdaptCert/ConditionalError.lean` | **Combination-test soundness:** under conditional super-uniformity (`CondSuperUniform κ p₂`, *p-clud*), any stage-1-determined stage-2 rejection threshold `τ ω₁` with `∫⁻ ofReal (τ ω₁) ∂μ₁ ≤ α` controls unconditional type I error at `α`. |
| `naive_retest_prob`, `naive_retest_inflates` | `AdaptCert/ConditionalError.lean` | **Constructive counterexample:** a naive two-stage peek-and-retest rule on independent `U[0, 1]` stage p-values has exact type I error `2α - α² > α` for every `0 < α < 1`. |
| `jointLaw_eq_prod`, `invNormal_law`, `invNormal_exact` | `AdaptCert/InverseNormal.lean` | **Inverse-normal combination test** (Lehmacher–Wassmer 1999; Cui–Hung–Wang 1999): with constant weights `w₁² + w₂² = 1`, `w₁Z₁ + w₂Z₂ ~ N(0,1)` exactly under any adaptive stage-2 kernel whose `Z₂` is `N(0,1)` given stage 1. Independence is derived, not assumed. |
| `bauerKoehne_le`, `bauerKoehne_level` | `AdaptCert/Fisher.lean` | **Fisher combination with early stopping** (Bauer–Köhne 1994): type I error `≤ α₁ + c (log α₀ − log α₁)` for `0 < c ≤ α₁ < α₀ ≤ 1`, with the logarithmic integral computed in Lean. |
| `condSuperUniform_of_design`, `adaptive_design_combTest_le` | `AdaptCert/PClud.lean` | ***p-clud* derived:** if stage-2 data see stage 1 only through the chosen design (`ν : Kernel D Ω₂`, enforced by the type) and each design's stage-2 test is valid, conditional super-uniformity holds. |
| `pipeline_not_condSuperUniform`, `pipeline_inflates` | `AdaptCert/PClud.lean` | **Counterexample (reused stage-1 patients):** *p-clud* fails and the error is `2α` while the conditional-error budget is exactly `α`. |
| `dataDependentWeights_budget_fails`, `dataDependentWeights_inflates` | `AdaptCert/Counterexamples.lean` | **Counterexample (interim choice of combination weights):** *p-clud* holds, the budget fails, error `2α − α²`. |
| `omitClosure_fwer_inflates`, `bonferroniClosure_fwer_le` | `AdaptCert/Counterexamples.lean` | **Counterexample (omitted adjusted intersection test):** testing the intersection of two true nulls at the unadjusted level gives FWER `2α − α²`; the Bonferroni-closed family stays `≤ α`. No adaptation or arm selection is modelled. |
| `adaptive_closed_fwer_le` | `AdaptCert/AdaptiveClosure.lean` | **Adaptive closed testing** (Posch et al. 2005; Bretz et al. 2006; Brannath et al. 2009): closed testing with intersection-level conditional error control achieves strong FWER `≤ α` under arbitrary stage-1-dependent arm dropping or enrichment, given a conditional error function for the true-null intersection with `∫⁻ A ≤ α` (a premise). |
| `graph_run_closed`, `rejectsSome_subset_closed` | `AdaptCert/AdaptiveClosure.lean` | Every rejection of the sequentially rejective graphical procedure is a rejection of the closed weighted-Bonferroni test. |
| `preCondError_lintegral_le`, `adaptive_graph_fwer_le`, `graph_fwer_le_prod` | `AdaptCert/AdaptiveClosure.lean` | **Adaptive graphical designs** (Klinglmueller, Posch & König 2014): the conditional error budget computed from a `Certified` pre-planned graph integrates to `≤ α`, and any adaptation that respects it at the interim keeps strong FWER `≤ α`. |
| `checkProtocol_eq_nil_iff`, `protocol_sound_invNormal`, `protocol_sound_fisher` | `AdaptCert/Protocol.lean` | **Protocol checker soundness:** the checker accepts exactly the protocols meeting its specification, and every accepted inverse-normal (`m` hypotheses, graph or explicit closure, optional reallocation) or Fisher (`m = 1`) protocol controls strong FWER at its `alpha` in every realization admitted by its structure. Realizations are indexed by the protocol, so the proof consumes every check except `alpha < 1` and, in log-rank increments mode, the requirement that every referenced cohort be declared (both well-formedness), and the exclusion of an interim efficacy stop without explicit boundaries (scope; explicit two-stage boundaries go through `protocol_sound_invNormal_gs`). |
| `flow_check_necessary`, `cutoff_check_necessary` | `AdaptCert/Protocol.lean` | A protocol failing only the information-flow (resp. stage-1 cut-off) check has a realization of its own type with error above its level. |
| `incr_joint_law`, `InvNormalData.pvalueWith_superUniform_incr` | `AdaptCert/Protocol.lean` | **Stage-wise log-rank increments** (Wassmer 2006): if, for every fixed design, the increment is `N(0,1)` and independent of the interim statistics, and the interim decision is a function of those statistics only (Bauer & Posch 2004; Magirr et al. 2016), the combined statistic stays exactly `N(0,1)` under the adaptive design (countable design space). |
| `Protocol.localTest_subset_bonf`, `protocol_sound_invNormal_gs_coPrimary` | `AdaptCert/Protocol.lean` | **Co-primary (intersection–union) claims:** the "all p-values ≤ α" local test lies inside a weighted-Bonferroni test with budget 1, so the claim is a closed test with strong FWER control; with group-sequential boundaries, the "every hypothesis crosses" procedure inherits the bound of `protocol_sound_invNormal_gs`. |
| `GroupSeq.gs_prob_le_gsUpperBound`, `invNormal_gs_le`, `protocol_sound_invNormal_gs` | `AdaptCert/GroupSeq.lean`, `AdaptCert/Protocol.lean` | **Two-stage group-sequential efficacy stopping:** verified rational upper bound on `P(Z₁ ≥ c₁ ∨ √t Z₁ + √(1−t) Z₂ ≥ c₂)` (Hermite–Hadamard quadrature + Mills' ratio + 6000-step backward sweep, error ≈ `2e-7`) and strong FWER control for two-stage inverse-normal designs with explicit boundaries. |
| `simes_le`, `adaptive_simes_closed_fwer_le`, `protocol_sound_invNormal_simes` | `AdaptCert/Simes.lean`, `AdaptCert/Protocol.lean` | **Closed Simes under PRDS (any `m`; Hommel for `m = 2`):** Benjamini–Yekutieli Simes inequality under PRDS, in a form that requires exactly uniform true-null p-values, and strong FWER control for adaptive closed Simes designs without dropped arms. |
| `Dunnett.dunnett_integral_le_upper`, `adaptive_dunnett_closed_fwer_le`, `protocol_sound_invNormal_dunnett` | `AdaptCert/Dunnett.lean`, `AdaptCert/Protocol.lean` | **Closed equicorrelated Dunnett:** verified rational upper bound on `P(max Z_j ≥ d_k)` (2400-step forward sweep over `[-6, 6]`, Mills-ratio tails, error ≈ `1.1e-4`) and strong FWER control for adaptive closed Dunnett designs, given the equicorrelated Gaussian bound for the realized combined statistics (a premise: same correlation in both stages, known variances). |
| `fwer_le`, `certified_of_valid`, `remove_comm`, `certify_iff` | `AdaptCert/{Graph,Bretz,Soundness}.lean` | Single-stage graphical multiplicity certification, order independence of the graph update, and strong FWER control for every rejection order. |
| `fwer_gaussianPValues` | `AdaptCert/Bridge.lean` | End-to-end composition with `dgptype`'s proved `NullsUniform` contract for Gaussian p-value models (point nulls `μ_i = 0`). |

Every theorem depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
verified by `lean/scripts/check_axioms.sh` (also run in CI).

## Module structure

An arrow `A → B` means module `B` imports `A`; its label names what `B` uses. Dotted arrows are
imports that no proof uses: `InverseNormal` and `Simes` import `ConditionalError` without using
its results, and `Protocol` names the counterexamples only as the justification of a violation
(`Violation.witness`) or to check that they exist. Mathlib underlies every module and is not drawn;
`AxiomAudit.lean` and `scripts/AuditAll.lean` import everything.

```mermaid
flowchart TB
  subgraph graphical["Single-stage graphical multiplicity"]
    Graph
    Bretz
    Soundness
    Bridge
  end
  subgraph twostage["Two-stage adaptive designs"]
    ConditionalError
    AdaptiveClosure
    InverseNormal
    GroupSeq
    Fisher
    Simes
    Dunnett
    PClud
    Counterexamples
  end
  subgraph checker["Protocol checker"]
    Protocol
    Main["Main (adaptcert-check)"]
  end
  dgptype[["dgptype (Lake dependency)"]]

  Graph -->|"State, remove"| Bretz
  Graph -->|Certified| Soundness
  Graph -->|"stateOf, Certified"| AdaptiveClosure
  Soundness -->|fwer_le| Bridge
  dgptype -->|NullsUniform| Bridge
  Soundness -->|run_rejects_null| AdaptiveClosure
  Soundness -->|SuperUniform| PClud

  ConditionalError -->|condError_le| AdaptiveClosure
  ConditionalError -->|condError_le| Fisher
  ConditionalError -->|combTest_le| PClud
  ConditionalError -->|"unif01, naiveRetest"| Counterexamples
  ConditionalError -.->|import only| InverseNormal
  ConditionalError -.->|import only| Simes
  AdaptiveClosure -->|closedRejectsSome_subset| Simes
  AdaptiveClosure -->|closedRejectsSome_subset| Dunnett
  AdaptiveClosure -->|ClosedRejectsSome| Counterexamples
  InverseNormal -->|jointLaw_eq_prod| GroupSeq
  GroupSeq -->|"Gaussian bounds"| Dunnett

  Bretz -->|certifyFast_sound| Protocol
  AdaptiveClosure -->|adaptive_graph_fwer_le| Protocol
  InverseNormal -->|invNormal_law| Protocol
  GroupSeq -->|invNormal_gs_le| Protocol
  Simes -->|adaptive_simes_closed_fwer_le| Protocol
  Dunnett -->|adaptive_dunnett_closed_fwer_le| Protocol
  Fisher -->|bauerKoehne_level| Protocol
  Counterexamples -.->|violation witnesses| Protocol
  PClud -.->|existence check| Protocol
  Bretz -->|"certifyFast (graph mode)"| Main
  Protocol -->|checkProtocol| Main
```

## Protocol checker (`adaptcert-check`)

`adaptcert-check` reads JSON on stdin and has two modes:

- **Graph mode** (`{"weights": …, "transitions": …}`) certifies a multiplicity graph.
- **Protocol mode** (`{"protocol": {…}}`) checks a structural two-stage protocol description:
  - level;
  - hypotheses, each with a stage-1 cut-off (`prefixed` / `after_interim`);
  - closure (`graph`, `explicit` intersection tests, `co_primary`, `simes` under PRDS, or
    `dunnett` with common correlation `rho` and critical values `d_k`; coverage of all `2^m − 1`
    intersections is computed for Bonferroni-like closures);
  - combination: inverse normal with a fixed information fraction `t` (weights `√t`, `√(1−t)`, so
    equal weights are `t = 1/2`) or interim-chosen options, or Bauer–Köhne Fisher;
  - cohorts, the cohorts the interim reads, and the cohorts entering stage 2 (disjointness is
    computed);
  - optional `stage2_statistic`: `{"type": "cohorts"}` (default) or
    `{"type": "logrank_increments", "decision_uses_only_interim_statistics": true|false}` for
    event-driven designs whose stage-2 log-rank increment includes patients the interim read.
    Only `true` with the inverse-normal combination and no reallocation is certified, and then
    `decision_uses_only_interim_statistics` and `independent_increments` are listed as assumptions;
  - optional `interim_efficacy_stop` (default `false` when absent): `true` (unspecified/unposted
    boundary) is rejected; explicit two-stage inverse-normal boundaries `{"c1": …, "c2": …}` or
    `{"boundaries": [{"weight": w, "c1": …, "c2": …}, …]}` are verified via
    `GroupSeq.gsUpperBound(t, c1, c2) ≤ w * alpha`;
  - adaptation kinds (`sample_size`, `drop_arms`, `enrich`, `allocation_ratio`, `reallocate`).
    Only `reallocate` (reallocation of conditional error / multiplicity weights, not of
    patients) changes the proof obligations.

  It returns either `CERTIFIED`, with the theorems it rests on, the assumptions still trusted
  (including `declared_dataflow`: the declaration matches what the analysis does;
  `declared_adaptations`: reallocation and interim efficacy stops are declared; `one_sided_tests`;
  and the `dropped_arms` convention), and the
  out-of-scope items; or `REJECTED`, where each violation names the theorem that justifies it
  and its `basis`: `counterexample` (proved inflation), `condition_unmet` (a sufficient
  condition fails), `unsupported` (outside the formalized fragment) or `invalid_specification`.

`examples/protocols/` holds the evaluation corpus (57 protocols in three groups):

- **Published trials:** sixteen trials (17 encodings: 12 `CERTIFIED`, 5 `REJECTED`) encoded from
  their posted protocols, SAPs and design papers, with the quoted sources in each file.
  - Two of the three trials discussed in the literature: MACiTEPH (primary `CERTIFIED`, hierarchy
    `REJECTED`) and VALOR. TAPPAS is not encoded: its design paper's supplement (S2.2) combines
    stage-wise Simes intersection p-values, which the DSL does not express.
  - Eight of the 25 trials found by the primary ClinicalTrials.gov document screen (2,870 PDFs):
    A DUE (`CERTIFIED`), ADHAND (`CERTIFIED`), WILLOW (`CERTIFIED`), pimodivir FLZ3002 (`CERTIFIED`),
    Vonoprazan-3002 (`CERTIFIED`), CanStem303C, NAVIGATE, IMPACT.
  - Six of the 16 additional trials found by the complementary broad ClinicalTrials.gov and
    EuropePMC/PubMed literature screen (273 further PDFs, disjoint from the primary screen):
    FARES-II, ALXN1210-PNH-303, Vedolizumab-3034, EASE, PRISMA-3 (one-sided closed Simes), and
    TRANSFORM-1 (truncated fixed-sequence gatekeeping), all `CERTIFIED`. Brightline-1 is not
    encoded: it Dunnett-adjusts the stage-1 p-values before combining them with stage 2.
  - Five certificates are direct for the stated endpoints. Seven are conditional: A DUE
    (reconstructed boundaries), pimodivir FLZ3002, Vedolizumab-3034 and Vonoprazan-3002 (null laws
    given realized interim counts; Vonoprazan-3002 also recomputes its boundaries at the observed
    information fraction), EASE (CHW only if the sample size is increased, CMH otherwise),
    TRANSFORM-1 (first two gatekeeping families), and PRISMA-3
    (one-sided closed Simes in place of the SAP's Hommel on two-sided p-values; PRDS holds in the
    normal model if the allocation ratio is not changed at the interim).
  - Both screen scripts (`screen_ctgov.py`, then `screen_expand.py`), candidate lists, the list of
    screened studies (`primary_studies.csv`), and per-candidate decisions are in `examples/screen/`.
- **Literature patterns:** 15 design patterns from the cited literature (including valid/invalid
  Dunnett and group-sequential boundary checks).
- **AI-generated variants:** 25 variants, 20 of them structurally invalid or outside the fragment.

`examples/run_eval.sh` runs the corpus and writes `examples/results.md`.

## Repository layout

- `lean/` — Lean 4 formalization (`AdaptCert`), axiom audit (`AxiomAudit.lean`, `scripts/check_axioms.sh`), and CLI (`adaptcert-check`).
- `examples/` — walkthrough (`check_your_protocol.md`), protocol evaluation corpus and runner;
  `examples/screen/` holds the trial screens.
- `artifact/` — `Dockerfile` and `reproduce.sh`, which rebuild the proofs and rerun every machine check.
- `paper/` — Manuscript (`main.tex`), bibliography (`references.bib`), and arXiv packaging
  script (`make_arxiv.sh`).
- `.github/workflows/` — CI: proofs, axiom audit, and the protocol corpus (`lean.yml`); release
  binaries of `adaptcert-check` (`binaries.yml`).

## Build

```sh
cd lean && lake exe cache get            # prebuilt Mathlib (if starting from a clean clone)
lake build && scripts/check_axioms.sh
cd .. && examples/run_eval.sh            # protocol corpus (needs python3)
cd paper && tectonic main.tex            # paper; ./make_arxiv.sh builds the arXiv source bundle
```

The screens (`examples/screen/`, Python 3 with PyMuPDF; `--ocr` needs macOS) query live registry
and literature services, so rerunning them later can return different counts; the committed
outputs record the run of 18 December 2026.

## Reproducing the paper

`artifact/reproduce.sh` builds every proof and `adaptcert-check`, runs the axiom audit, and
reruns the 57-protocol corpus against the expected verdicts. With Docker:

```sh
docker build -f artifact/Dockerfile -t adaptcert-artifact .
docker run --rm adaptcert-artifact
# keep examples/results.md on the host:
mkdir -p results && docker run --rm -v "$PWD/results:/out" adaptcert-artifact \
  sh -c './reproduce.sh && cp examples/results.md /out/'
```

Without Docker (needs elan and python3): `artifact/reproduce.sh`.

| Command | Paper | Output |
|---|---|---|
| `cd lean && lake build` | Sections 3–4: the theorems of Table 2 and the checker | compiled proofs, `lean/.lake/build/bin/adaptcert-check` |
| `lean/scripts/check_axioms.sh` | Section 3: no `sorry`, only `propext`, `Classical.choice`, `Quot.sound` | audit report on stdout |
| `examples/run_eval.sh` | Section 5: verdicts of the published trials (Table 4), the literature patterns and the AI-generated variants | `examples/results.md` |
| `examples/screen/screen_ctgov.py`, then `screen_expand.py` (not run by `reproduce.sh`) | Sections 5.1–5.2: the screens (Table 3) and the screened trials outside the DSL (Table 5) | `examples/screen/{funnel,expand_funnel}.json`, `candidates.csv`, `expand_candidates.csv`, `expand_lit_papers.csv`, `primary_studies.csv` |

The per-candidate decisions in `examples/screen/review.csv` and `expand_review.csv` were made by
hand; the screen scripts do not write them. Verdicts are deterministic; the checker's run time
varies by machine.

## Citing

```bibtex
@misc{yang2026adaptcert,
  title         = {Machine-Checked Type {I} Error Control: Bounding Decision Uncertainty in Adaptive Clinical Trial Designs},
  author        = {Yang, Lei and Jiang, Fei and Wang, Yi and Ding, Tianyu},
  year          = {2026},
  eprint        = {2612.36078},
  archivePrefix = {arXiv},
  primaryClass  = {stat.ME},
  url           = {https://arxiv.org/abs/2612.36078}
}
```

## License

Apache-2.0.
