import AdaptCert.Graph
import Mathlib

/-!
# AdaptCert.Bretz

The structural route to `Certified`, linear in the graph size: the conditions of Bretz et al.
(2009) on the initial graph imply `Commutes`, `Mono` and `Budget` for all `2^m` intersections.

* `Valid s`: nonnegative weights summing to at most `1`, nonnegative transitions, no self-loops,
  and outgoing transitions of every node summing to at most `1`.
* `valid_remove`: the update `remove` preserves `Valid`.
* `remove_comm`: on a valid graph, removing `j` then `k` gives the same graph as removing `k` then
  `j` (weights and transitions, exactly, including the degenerate re-routing cases).
* `certified_of_valid`: `Valid s0 → Certified s0`.
-/

namespace AdaptCert

variable {m : ℕ}

/-- The conditions of Bretz et al. (2009) on a graph. -/
def Valid (s : State m) : Prop :=
  (∀ i, 0 ≤ s.w i) ∧ ∑ i, s.w i ≤ 1 ∧ (∀ l k, 0 ≤ s.g l k) ∧ (∀ l, s.g l l = 0) ∧
    ∀ l, ∑ k, s.g l k ≤ 1

instance (s : State m) : Decidable (Valid s) := by unfold Valid; infer_instance

section
variable {s : State m}

lemma Valid.w_nonneg (h : Valid s) (i : Fin m) : 0 ≤ s.w i := h.1 i
lemma Valid.w_sum (h : Valid s) : ∑ i, s.w i ≤ 1 := h.2.1
lemma Valid.g_nonneg (h : Valid s) (l k : Fin m) : 0 ≤ s.g l k := h.2.2.1 l k
lemma Valid.g_diag (h : Valid s) (l : Fin m) : s.g l l = 0 := h.2.2.2.1 l

lemma Valid.g_sum_le (h : Valid s) (l : Fin m) (T : Finset (Fin m)) : ∑ k ∈ T, s.g l k ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
    (fun k _ _ => h.g_nonneg l k)).trans (h.2.2.2.2 l)

lemma Valid.g_le_one (h : Valid s) (l k : Fin m) : s.g l k ≤ 1 := by
  simpa using h.g_sum_le l {k}

lemma Valid.g_pair (h : Valid s) (l : Fin m) {a b : Fin m} (hab : a ≠ b) :
    s.g l a + s.g l b ≤ 1 := by
  simpa [Finset.sum_pair hab] using h.g_sum_le l {a, b}

/-- A full edge `l → a` leaves no weight on any other edge out of `l`. -/
lemma Valid.g_zero_of_one (h : Valid s) {l a b : Fin m} (ha : s.g l a = 1) (hab : b ≠ a) :
    s.g l b = 0 :=
  le_antisymm (by linarith [h.g_pair l hab.symm]) (h.g_nonneg l b)

lemma Valid.prod_le_one (h : Valid s) (l j : Fin m) : s.g l j * s.g j l ≤ 1 := by
  nlinarith [h.g_le_one l j, h.g_nonneg j l, h.g_le_one j l, h.g_nonneg l j]

/-- A degenerate pair (`g l j * g j l = 1`) is a full two-cycle. -/
lemma Valid.eq_one_of_prod (h : Valid s) {l j : Fin m} (hp : s.g l j * s.g j l = 1) :
    s.g l j = 1 ∧ s.g j l = 1 := by
  have h1 := h.g_le_one l j; have h2 := h.g_le_one j l
  have h3 := h.g_nonneg l j; have h4 := h.g_nonneg j l
  constructor <;> nlinarith

end

@[simp] lemma remove_w (s : State m) (j l : Fin m) :
    (remove s j).w l = if l = j then 0 else s.w l + s.w j * s.g j l := by
  simp [remove_eq, removeRaw]

/-- On a valid graph the update of a transition is a plain quotient: in the degenerate case the
    denominator is `0`, and division by `0` is `0` in `ℚ`. -/
lemma Valid.remove_g {s : State m} (h : Valid s) (j l k : Fin m) :
    (remove s j).g l k = if l = j ∨ k = j ∨ l = k then 0
      else (s.g l k + s.g l j * s.g j k) / (1 - s.g l j * s.g j l) := by
  simp only [remove_eq, removeRaw]
  split_ifs with h1 h2
  · rfl
  · rfl
  · have : s.g l j * s.g j l = 1 := le_antisymm (h.prod_le_one l j) (not_lt.mp h2)
    rw [this, sub_self, div_zero]

lemma Valid.remove_g_row {s : State m} (h : Valid s) (j k : Fin m) : (remove s j).g j k = 0 := by
  rw [h.remove_g]; simp

lemma Valid.remove_g_col {s : State m} (h : Valid s) (j l : Fin m) : (remove s j).g l j = 0 := by
  rw [h.remove_g]; simp

theorem valid_remove {s : State m} (h : Valid s) (j : Fin m) : Valid (remove s j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l
    rw [remove_w]
    split_ifs
    · exact le_rfl
    · exact add_nonneg (h.w_nonneg l) (mul_nonneg (h.w_nonneg j) (h.g_nonneg j l))
  · have hpt : ∀ l, (remove s j).w l = (s.w l - if l = j then s.w l else 0) + s.w j * s.g j l := by
      intro l
      rw [remove_w]
      split_ifs with hl
      · subst hl; rw [h.g_diag]; ring
      · ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, ← Finset.mul_sum]
    have := h.g_sum_le j Finset.univ
    nlinarith [h.w_nonneg j, h.w_sum]
  · intro l k
    rw [h.remove_g]
    split_ifs
    · exact le_rfl
    · apply div_nonneg
      · exact add_nonneg (h.g_nonneg l k) (mul_nonneg (h.g_nonneg l j) (h.g_nonneg j k))
      · linarith [h.prod_le_one l j]
  · intro l
    rw [h.remove_g]
    simp
  · intro l
    by_cases hlj : l = j
    · subst hlj; simp [h.remove_g_row]
    set D := 1 - s.g l j * s.g j l
    have hD : 0 ≤ D := by linarith [h.prod_le_one l j]
    let T := Finset.univ.filter fun k => ¬ (k = j ∨ k = l)
    have hrow : ∀ k, (remove s j).g l k =
        if ¬ (k = j ∨ k = l) then (s.g l k + s.g l j * s.g j k) / D else 0 := by
      intro k
      rw [h.remove_g]
      by_cases hk : k = j ∨ k = l
      · rcases hk with hk | hk <;> simp [hk, hlj]
      · have : ¬ (l = j ∨ k = j ∨ l = k) := by
          rintro (h' | h' | h')
          · exact hlj h'
          · exact hk (Or.inl h')
          · exact hk (Or.inr h'.symm)
        simp [this, hk, D]
    simp only [hrow]
    rw [← Finset.sum_filter, ← Finset.sum_div]
    rcases hD.eq_or_lt with hD0 | hDpos
    · rw [← hD0, div_zero]; exact zero_le_one
    rw [div_le_one hDpos]
    have hjT : j ∉ T := by simp [T]
    have hlT : l ∉ T := by simp [T]
    have hl := h.g_sum_le l (insert j T)
    have hj := h.g_sum_le j (insert l T)
    rw [Finset.sum_insert hjT] at hl
    rw [Finset.sum_insert hlT] at hj
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [h.g_nonneg l j]

/-! ### Order independence -/

/-- Numerator of the transition `l → n` after removing `j` and `k` (symmetric in `j, k`). -/
def numJK (a : Fin m → Fin m → ℚ) (j k l n : Fin m) : ℚ :=
  a l n * (1 - a j k * a k j) + a l j * a j n + a l k * a k n + a l k * a k j * a j n +
    a l j * a j k * a k n

/-- Denominator of the transition `l → n` after removing `j` and `k` (symmetric in `j, k`). -/
def denJK (a : Fin m → Fin m → ℚ) (j k l : Fin m) : ℚ :=
  1 - a l j * a j l - a j k * a k j - a l k * a k l - a l k * a k j * a j l -
    a l j * a j k * a k l

lemma numJK_symm (a : Fin m → Fin m → ℚ) (j k l n : Fin m) : numJK a j k l n = numJK a k j l n := by
  unfold numJK; ring

lemma denJK_symm (a : Fin m → Fin m → ℚ) (j k l : Fin m) : denJK a j k l = denJK a k j l := by
  unfold denJK; ring

/-- Closed form of a transition between two hypotheses other than `j, k` after removing `j`
    then `k`. -/
lemma remove2_g {s : State m} (h : Valid s) {j k l n : Fin m} (hjk : j ≠ k) (hlj : l ≠ j)
    (hlk : l ≠ k) (hnj : n ≠ j) (hnk : n ≠ k) (hln : l ≠ n) :
    (remove (remove s j) k).g l n =
      if s.g j k * s.g k j = 1 then s.g l n else numJK s.g j k l n / denJK s.g j k l := by
  have h1 := valid_remove h j
  have hkj : k ≠ j := hjk.symm
  rw [h1.remove_g]
  simp only [hlk, hnk, hln, false_or, if_false]
  simp only [h.remove_g, hlj, hnj, hln, hlk, hkj, hnk, hnk.symm, hlk.symm, false_or, or_false,
    if_false]
  set a := s.g
  split_ifs with hP
  · obtain ⟨hjk1, hkj1⟩ := h.eq_one_of_prod hP
    have e1 : a j l = 0 := h.g_zero_of_one hjk1 hlk
    have e2 : a j n = 0 := h.g_zero_of_one hjk1 hnk
    have e3 : a k l = 0 := h.g_zero_of_one hkj1 hlj
    have e4 : a k n = 0 := h.g_zero_of_one hkj1 hnj
    simp [e1, e2, e3, e4]
  · have hDk : 1 - a k j * a j k ≠ 0 := by
      intro h0; apply hP; linarith [mul_comm (a k j) (a j k)]
    by_cases hDl : 1 - a l j * a j l = 0
    · have hp : a l j * a j l = 1 := by linarith
      obtain ⟨hlj1, hjl1⟩ := h.eq_one_of_prod hp
      have e1 : a l n = 0 := h.g_zero_of_one hlj1 hnj
      have e2 : a l k = 0 := h.g_zero_of_one hlj1 hkj
      have e3 : a j n = 0 := h.g_zero_of_one hjl1 hln.symm
      have e4 : a j k = 0 := h.g_zero_of_one hjl1 hlk.symm
      simp [hDl, numJK, e1, e2, e3, e4]
    · have key : ∀ X Y Z V Dl Dk : ℚ, Dl ≠ 0 → Dk ≠ 0 →
          (X / Dl + Y / Dl * (Z / Dk)) / (1 - Y / Dl * (V / Dk)) =
            (X * Dk + Y * Z) / (Dl * Dk - Y * V) := by
        intro X Y Z V Dl Dk h1 h2
        rw [show X / Dl + Y / Dl * (Z / Dk) = (X * Dk + Y * Z) / (Dl * Dk) by field_simp,
          show 1 - Y / Dl * (V / Dk) = (Dl * Dk - Y * V) / (Dl * Dk) by field_simp]
        exact div_div_div_cancel_right₀ (mul_ne_zero h1 h2) _ _
      rw [key _ _ _ _ _ _ hDl hDk]
      congr 1 <;> simp only [numJK, denJK] <;> ring

/-- Closed form of a weight of a hypothesis other than `j, k` after removing `j` then `k`. -/
lemma remove2_w {s : State m} (h : Valid s) {j k l : Fin m} (hjk : j ≠ k) (hlj : l ≠ j)
    (hlk : l ≠ k) :
    (remove (remove s j) k).w l =
      if s.g j k * s.g k j = 1 then s.w l
      else (s.w l * (1 - s.g j k * s.g k j) + s.w j * s.g j l + s.w k * s.g k l +
        s.w k * s.g k j * s.g j l + s.w j * s.g j k * s.g k l) / (1 - s.g j k * s.g k j) := by
  have hkj : k ≠ j := hjk.symm
  rw [remove_w, if_neg hlk, remove_w, remove_w, if_neg hlj, if_neg hkj, h.remove_g]
  simp only [hkj, hlj, hlk.symm, false_or, if_false]
  set a := s.g
  split_ifs with hP
  · obtain ⟨hjk1, hkj1⟩ := h.eq_one_of_prod hP
    have e1 : a j l = 0 := h.g_zero_of_one hjk1 hlk
    have e3 : a k l = 0 := h.g_zero_of_one hkj1 hlj
    simp [e1, e3]
  · have hD : 1 - a j k * a k j ≠ 0 := by intro h0; apply hP; linarith
    have hD' : 1 - a k j * a j k ≠ 0 := by rwa [mul_comm]
    field_simp
    ring

theorem remove_comm {s : State m} (h : Valid s) {j k : Fin m} (hjk : j ≠ k) :
    remove (remove s j) k = remove (remove s k) j := by
  have hj := valid_remove h j
  have hk := valid_remove h k
  have hjk' := valid_remove hj k
  have hkj' := valid_remove hk j
  ext l n
  · by_cases hlj : l = j
    · subst hlj
      simp [remove_w, hjk, h.remove_g_col]
    by_cases hlk : l = k
    · subst hlk
      simp [remove_w, hlj, h.remove_g_col]
    rw [remove2_w h hjk hlj hlk, remove2_w h hjk.symm hlk hlj, mul_comm (s.g k j) (s.g j k)]
    split_ifs
    · rfl
    · congr 1; ring
  · by_cases hbad : l = j ∨ l = k ∨ n = j ∨ n = k ∨ l = n
    · have lhs : (remove (remove s j) k).g l n = 0 := by
        rw [hj.remove_g]
        split_ifs with hc
        · rfl
        rcases hbad with h' | h' | h' | h' | h'
        · subst h'; simp [h.remove_g_row]
        · exact absurd (Or.inl h') hc
        · subst h'; simp [h.remove_g_col]
        · exact absurd (Or.inr (Or.inl h')) hc
        · exact absurd (Or.inr (Or.inr h')) hc
      have rhs : (remove (remove s k) j).g l n = 0 := by
        rw [hk.remove_g]
        split_ifs with hc
        · rfl
        rcases hbad with h' | h' | h' | h' | h'
        · exact absurd (Or.inl h') hc
        · subst h'; simp [h.remove_g_row]
        · exact absurd (Or.inr (Or.inl h')) hc
        · subst h'; simp [h.remove_g_col]
        · exact absurd (Or.inr (Or.inr h')) hc
      rw [lhs, rhs]
    push_neg at hbad
    obtain ⟨hlj, hlk, hnj, hnk, hln⟩ := hbad
    rw [remove2_g h hjk hlj hlk hnj hnk hln, remove2_g h hjk.symm hlk hlj hnk hnj hln,
      mul_comm (s.g k j) (s.g j k), numJK_symm, denJK_symm]

/-! ### From `Valid` to `Certified` -/

theorem valid_foldl {s : State m} (h : Valid s) (l : List (Fin m)) : Valid (l.foldl remove s) := by
  induction l generalizing s with
  | nil => exact h
  | cons x l ih => exact ih (valid_remove h x)

theorem foldl_perm {s : State m} (h : Valid s) {l₁ l₂ : List (Fin m)} (hp : l₁.Perm l₂)
    (hn : l₁.Nodup) : l₁.foldl remove s = l₂.foldl remove s := by
  induction hp generalizing s with
  | nil => rfl
  | cons x _ ih => exact ih (valid_remove h x) (List.nodup_cons.mp hn).2
  | swap x y l =>
    have hxy : x ≠ y := fun e => (List.nodup_cons.mp hn).1 (e ▸ List.mem_cons_self ..)
    simp only [List.foldl_cons, remove_comm h hxy]
  | trans p₁ _ ih₁ ih₂ => exact (ih₁ h hn).trans (ih₂ h (p₁.nodup_iff.mp hn))

theorem valid_stateOf {s0 : State m} (h : Valid s0) (J : Finset (Fin m)) : Valid (stateOf s0 J) :=
  valid_foldl h _

theorem remove_stateOf {s0 : State m} (h : Valid s0) {J : Finset (Fin m)} {j : Fin m} (hj : j ∈ J) :
    remove (stateOf s0 J) j = stateOf s0 (J.erase j) := by
  unfold stateOf
  set L := (List.finRange m).filter (fun x => x ∉ J)
  have hL : L.Nodup := (List.nodup_finRange m).filter _
  have hjL : j ∉ L := by simp [L, hj]
  have happ : remove (L.foldl remove s0) j = (L ++ [j]).foldl remove s0 := by
    simp [List.foldl_append]
  have hnd : (L ++ [j]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hL, List.nodup_singleton j, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    rintro rfl
    exact hjL hx
  rw [happ]
  apply foldl_perm h _ hnd
  rw [List.perm_ext_iff_of_nodup hnd ((List.nodup_finRange m).filter _)]
  intro x
  by_cases hxj : x = j
  · subst hxj; simp [L]
  · simp [L, hxj]

theorem certified_of_valid {s0 : State m} (h : Valid s0) : Certified s0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro J j hj
    rw [remove_stateOf h hj]
    exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  · intro J j hj i _ hij
    rw [← remove_stateOf h hj, remove_w, if_neg hij]
    have hv := valid_stateOf h J
    linarith [mul_nonneg (hv.w_nonneg j) (hv.g_nonneg j i)]
  · intro J
    have hv := valid_stateOf h J
    refine ⟨fun i _ => hv.w_nonneg i, ?_⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
      (fun i _ _ => hv.w_nonneg i)).trans hv.w_sum

/-- The checker used by the CLI: the structural test first, the exhaustive test otherwise. -/
def certifyFast (s0 : State m) : Bool := decide (Valid s0) || certify s0

theorem certifyFast_sound {s0 : State m} (h : certifyFast s0 = true) : Certified s0 := by
  unfold certifyFast at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact certified_of_valid (of_decide_eq_true h)
  · exact (certify_iff s0).mp h

end AdaptCert
