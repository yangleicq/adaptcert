import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# AdaptCert.Graph

Weighted-Bonferroni multiplicity graphs (Bretz, Maurer, Brannath and Posch 2009) and the
executable checks behind a `CERTIFIED` verdict.

* `State m`: local weights `w i` and transition weights `g i j` of `m` hypotheses.
* `remove s j`: the graph update of Bretz et al. (2009, Algorithm 1) after rejecting `H_j`.
* `stateOf s0 J`: the graph left when every hypothesis outside `J` has been removed from `s0`, in
  increasing index order. It is the candidate intersection-hypothesis graph for `J`.
* `Commutes s0`, `Mono s0`, `Budget s0`: decidable properties of the `2^m` graphs `stateOf s0 J`,
  checked exactly over `ℚ` by `certify`. They are exactly what the FWER proof in
  `AdaptCert.Soundness` consumes; the published sufficient conditions on `s0` are not assumed.
-/

namespace AdaptCert

/-- Local weights `w` and transition weights `g` of a graph on hypotheses `Fin m`. -/
@[ext] structure State (m : ℕ) where
  w : Fin m → ℚ
  g : Fin m → Fin m → ℚ

variable {m : ℕ}

/-- Tabulates both functions into arrays so that iterated updates evaluate in polynomial time.
    Extensionally the identity (`tab_eq`). -/
def State.tab (s : State m) : State m :=
  let wa := Array.ofFn s.w
  let ga := Array.ofFn fun l => Array.ofFn (s.g l)
  ⟨fun i => wa[i.1]'(by simp [wa]), fun l k => (ga[l.1]'(by simp [ga]))[k.1]'(by simp [ga])⟩

@[simp] lemma State.tab_eq (s : State m) : s.tab = s := by
  ext <;> simp [State.tab]

/-- Bretz et al. (2009) update after rejecting `H_j`: `j` is removed, its weight is passed on along
    its outgoing edges, and the edges between the remaining hypotheses are re-routed through `j`. -/
def removeRaw (s : State m) (j : Fin m) : State m where
  w l := if l = j then 0 else s.w l + s.w j * s.g j l
  g l k :=
    if l = j ∨ k = j ∨ l = k then 0
    else if s.g l j * s.g j l < 1 then (s.g l k + s.g l j * s.g j k) / (1 - s.g l j * s.g j l)
    else 0

def remove (s : State m) (j : Fin m) : State m := (removeRaw s j).tab

lemma remove_eq (s : State m) (j : Fin m) : remove s j = removeRaw s j := by
  simp [remove]

/-- The graph of the intersection hypothesis `H_J`: remove every `j ∉ J` in increasing order. -/
def stateOf (s0 : State m) (J : Finset (Fin m)) : State m :=
  ((List.finRange m).filter (fun j => j ∉ J)).foldl remove s0

@[simp] lemma stateOf_univ (s0 : State m) : stateOf s0 Finset.univ = s0 := by
  simp [stateOf]

/-- Entrywise equality of two graphs (decidable). -/
def StateEq (s t : State m) : Prop := (∀ i, s.w i = t.w i) ∧ ∀ l k, s.g l k = t.g l k

instance (s t : State m) : Decidable (StateEq s t) := by unfold StateEq; infer_instance

lemma StateEq.eq {s t : State m} (h : StateEq s t) : s = t := by
  ext
  · exact h.1 _
  · exact h.2 _ _

/-- Removing any `j ∈ J` from the graph of `J` gives the graph of `J \ {j}`: the order in which
    hypotheses are rejected does not change the graph reached. -/
def Commutes (s0 : State m) : Prop :=
  ∀ J : Finset (Fin m), ∀ j ∈ J, StateEq (remove (stateOf s0 J) j) (stateOf s0 (J.erase j))

/-- Removing a hypothesis never lowers the weight of another remaining hypothesis. -/
def Mono (s0 : State m) : Prop :=
  ∀ J : Finset (Fin m), ∀ j ∈ J, ∀ i ∈ J, i ≠ j →
    (stateOf s0 J).w i ≤ (stateOf s0 (J.erase j)).w i

/-- Every intersection graph has nonnegative weights on `J` summing to at most `1`. -/
def Budget (s0 : State m) : Prop :=
  ∀ J : Finset (Fin m), (∀ i ∈ J, 0 ≤ (stateOf s0 J).w i) ∧ ∑ i ∈ J, (stateOf s0 J).w i ≤ 1

instance (s0 : State m) : Decidable (Commutes s0) := by unfold Commutes; infer_instance
instance (s0 : State m) : Decidable (Mono s0) := by unfold Mono; infer_instance
instance (s0 : State m) : Decidable (Budget s0) := by unfold Budget; infer_instance

/-- The three properties a `CERTIFIED` verdict requires. -/
def Certified (s0 : State m) : Prop := Commutes s0 ∧ Mono s0 ∧ Budget s0

/-- Executable checker: `true` exactly when `Certified s0` holds (`certify_iff`). -/
def certify (s0 : State m) : Bool := decide (Commutes s0) && decide (Mono s0) && decide (Budget s0)

theorem certify_iff (s0 : State m) : certify s0 = true ↔ Certified s0 := by
  simp [certify, Certified, and_assoc]

/-! ### Diagnostics for an `UNKNOWN` verdict (not used by any proof) -/
/-- The subset of `Fin m` whose indicator bits are those of `b`. -/
def subsetOfMask (b : ℕ) : Finset (Fin m) := Finset.univ.filter fun i => b.testBit i.1

/-- All `2^m` subsets of `Fin m`, in bitmask order. -/
def allSubsets : List (Finset (Fin m)) := (List.range (2 ^ m)).map subsetOfMask


/-- An intersection `J` whose weights violate `Budget`, with the largest weight sum. -/
def budgetWitness (s0 : State m) : Option (Finset (Fin m) × ℚ) :=
  let bad := (allSubsets (m := m)).filterMap fun J =>
    let s := stateOf s0 J
    let tot := ∑ i ∈ J, s.w i
    if (∀ i ∈ J, 0 ≤ s.w i) ∧ tot ≤ 1 then none else some (J, tot)
  bad.foldl (fun acc x => match acc with
    | none => some x
    | some y => if y.2 < x.2 then some x else some y) none

/-- An intersection `J` and a hypothesis `j ∈ J` for which `Commutes` fails. -/
def commuteWitness (s0 : State m) : Option (Finset (Fin m) × Fin m) :=
  (allSubsets (m := m)).findSome? fun J =>
    (List.finRange m).findSome? fun j =>
      if j ∈ J ∧ ¬ StateEq (remove (stateOf s0 J) j) (stateOf s0 (J.erase j)) then some (J, j)
      else none

end AdaptCert
