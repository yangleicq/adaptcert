import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import AdaptCert.InverseNormal

/-!
# AdaptCert.GroupSeq

Verified rational upper bound on the exact Type I error of a two-stage group-sequential
inverse-normal test under arbitrary stage-2 adaptation:
  `P(Z₁ ≥ c₁ ∨ √t · Z₁ + √(1 − t) · Z₂ ≥ c₂)`.

## Method
1. By `jointLaw_eq_prod`, `(Z₁, Z₂) ~ N(0,1) ⊗ N(0,1)` under `μ₁ ⊗ₘ κ` for any adaptive
   stage-2 kernel `κ` satisfying the z-scale *p-clud* condition.
2. Splitting the rejection event as `{Z_comb ≥ c₂} ∪ ({Z₁ ≥ c₁} \ {Z_comb ≥ c₂})` gives
     `P(reject) = Φ̄(c₂) + ∫_{c₁}^∞ Φ̄((√t · z − c₂) / √(1 − t)) φ(z) dz`.
3. The integrand factor `z ↦ Φ̄((√t · z − c₂) / √(1 − t))` is antitone in `z`, and `φ` is convex
   on `(-∞, -1]` and `[1, ∞)` and concave on `[-1, 1]`. Using fixed-point arithmetic at scale
   `S = 10¹²`, an `O(N)` backward sweep computes a provably sound upper bound `gsUpperBound t c₁ c₂`
   (on the Vonoprazan-3002 boundaries it is `0.024999945` against the exact `0.024999749`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace AdaptCert

namespace GroupSeq

/-! ### Fixed-point scale and basic integer bounds -/

/-- Fixed-point scale `S = 10¹²`. -/
def S : ℕ := 1000000000000

lemma S_pos : (0 : ℝ) < (S : ℝ) := by unfold S; positivity

/-- Ceiling division for natural numbers. -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

lemma le_ceilDiv {a b : ℕ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.2 hb
  rw [div_le_iff₀ hb']
  have hnat : a ≤ ceilDiv a b * b := by
    unfold ceilDiv
    have h1 := Nat.lt_div_mul_add (a := a + b - 1) hb
    omega
  exact_mod_cast hnat

/-- A nonnegative rational is `num.toNat / den` as a real number. -/
lemma ratCast_eq_toNat_div {q : ℚ} (hq : 0 ≤ q) :
    (q : ℝ) = ((q.num.toNat : ℕ) : ℝ) / (q.den : ℝ) := by
  rw [Rat.cast_def]; congr 1
  exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)).symm

/-- Integer lower bound on `√(num / den)` scaled by `S`. -/
def isqrtLo (num den : ℕ) : ℕ := Nat.sqrt ((num * S * S) / den)

/-- Integer upper bound on `√(num / den)` scaled by `S`. -/
def isqrtHi (num den : ℕ) : ℕ :=
  let q := ceilDiv (num * S * S) den
  let s := Nat.sqrt q
  if s * s = q then s else s + 1

lemma sqrt_div_mul_S (num den : ℕ) :
    Real.sqrt ((num : ℝ) / (den : ℝ)) * (S : ℝ) =
      Real.sqrt (((num : ℝ) / (den : ℝ)) * (S : ℝ) ^ 2) := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq S_pos.le]

lemma isqrtLo_le_sqrt {num den : ℕ} (hd : 0 < den) :
    (isqrtLo num den : ℝ) / (S : ℝ) ≤ Real.sqrt ((num : ℝ) / (den : ℝ)) := by
  rw [div_le_iff₀ S_pos]
  have h1 : (isqrtLo num den : ℝ) ^ 2 ≤ ((num : ℝ) / (den : ℝ)) * (S : ℝ) ^ 2 := by
    have hnat : isqrtLo num den * isqrtLo num den ≤ (num * S * S) / den := Nat.sqrt_le _
    have hnat2 : ((num * S * S) / den) * den ≤ num * S * S := Nat.div_mul_le_self _ _
    have hnat3 : isqrtLo num den * isqrtLo num den * den ≤ num * S * S :=
      le_trans (Nat.mul_le_mul_right den hnat) hnat2
    have hr : ((isqrtLo num den : ℝ) ^ 2) * (den : ℝ) ≤ (num : ℝ) * (S : ℝ) ^ 2 := by
      have : ((isqrtLo num den * isqrtLo num den * den : ℕ) : ℝ) ≤ ((num * S * S : ℕ) : ℝ) := by
        exact_mod_cast hnat3
      push_cast at this
      linarith
    have hd' : (0 : ℝ) < den := Nat.cast_pos.2 hd
    rw [div_mul_eq_mul_div, le_div_iff₀ hd']
    exact hr
  rw [sqrt_div_mul_S]
  exact Real.le_sqrt_of_sq_le h1

lemma sqrt_le_isqrtHi {num den : ℕ} (hd : 0 < den) :
    Real.sqrt ((num : ℝ) / (den : ℝ)) ≤ (isqrtHi num den : ℝ) / (S : ℝ) := by
  rw [le_div_iff₀ S_pos, sqrt_div_mul_S]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hq : ((num : ℝ) / (den : ℝ)) * (S : ℝ) ^ 2 ≤ (ceilDiv (num * S * S) den : ℝ) := by
    have := le_ceilDiv (a := num * S * S) hd
    push_cast at this
    calc ((num : ℝ) / (den : ℝ)) * (S : ℝ) ^ 2
        = ((num : ℝ) * (S : ℝ) * (S : ℝ)) / (den : ℝ) := by ring
      _ ≤ (ceilDiv (num * S * S) den : ℝ) := this
  have h2 : (ceilDiv (num * S * S) den : ℝ) ≤ (isqrtHi num den : ℝ) ^ 2 := by
    unfold isqrtHi
    dsimp only
    split_ifs with h
    · have : ceilDiv (num * S * S) den ≤ Nat.sqrt (ceilDiv (num * S * S) den) *
          Nat.sqrt (ceilDiv (num * S * S) den) := by omega
      have hr : (ceilDiv (num * S * S) den : ℝ) ≤
          ((Nat.sqrt (ceilDiv (num * S * S) den) : ℝ)) * (Nat.sqrt (ceilDiv (num * S * S) den) : ℝ) := by
        exact_mod_cast this
      linarith [sq (Nat.sqrt (ceilDiv (num * S * S) den) : ℝ)]
    · have hlt := Nat.lt_succ_sqrt (ceilDiv (num * S * S) den)
      have hle : ceilDiv (num * S * S) den ≤ (Nat.sqrt (ceilDiv (num * S * S) den) + 1) *
          (Nat.sqrt (ceilDiv (num * S * S) den) + 1) := le_of_lt hlt
      have hr : (ceilDiv (num * S * S) den : ℝ) ≤
          ((Nat.sqrt (ceilDiv (num * S * S) den) + 1 : ℕ) : ℝ) *
          ((Nat.sqrt (ceilDiv (num * S * S) den) + 1 : ℕ) : ℝ) := by
        exact_mod_cast hle
      push_cast at hr ⊢
      linarith [sq ((Nat.sqrt (ceilDiv (num * S * S) den) : ℝ) + 1)]
  exact le_trans hq h2

/-! ### Alternating Taylor bound for `exp (-u)` -/

/-- Alternating remainder sign for `exp (-u)`: for every `n : ℕ` and `u ≥ 0`,
    `0 ≤ (-1)^n * (∑_{k=0}^n (-u)^k / k! - exp (-u))`. -/
lemma exp_neg_taylor_alt (n : ℕ) :
    ∀ u : ℝ, 0 ≤ u →
      0 ≤ (-1 : ℝ) ^ n * ((∑ k ∈ Finset.range (n + 1), (-u) ^ k / (k.factorial : ℝ)) - Real.exp (-u)) := by
  induction n with
  | zero =>
    intro u hu
    simp [Real.exp_le_one_iff.2 (neg_nonpos.2 hu)]
  | succ n ih =>
    intro u hu
    set f : ℝ → ℝ := fun x =>
      (-1 : ℝ) ^ (n + 1) *
        ((∑ k ∈ Finset.range (n + 2), (-x) ^ k / (k.factorial : ℝ)) - Real.exp (-x)) with hf
    have hd : ∀ x : ℝ, HasDerivAt f
        ((-1 : ℝ) ^ n *
          ((∑ k ∈ Finset.range (n + 1), (-x) ^ k / (k.factorial : ℝ)) - Real.exp (-x))) x := by
      intro x
      have hsum : HasDerivAt (fun x : ℝ => ∑ k ∈ Finset.range (n + 2), (-x) ^ k / (k.factorial : ℝ))
          (-(∑ k ∈ Finset.range (n + 1), (-x) ^ k / (k.factorial : ℝ))) x := by
        have hterm : ∀ k ∈ Finset.range (n + 2),
            HasDerivAt (fun x : ℝ => (-x) ^ k / (k.factorial : ℝ))
              (if k = 0 then 0 else -((-x) ^ (k - 1) / ((k - 1).factorial : ℝ))) x := by
          intro k _
          cases k with
          | zero => simp [hasDerivAt_const]
          | succ j =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            have hneg : HasDerivAt (fun x : ℝ => -x) (-1) x := (hasDerivAt_id' x).fun_neg
            have h1 : HasDerivAt (fun x : ℝ => (-x) ^ (j + 1))
                (((j + 1 : ℕ) : ℝ) * (-x) ^ j * (-1)) x := hneg.pow (j + 1)
            have h2 := h1.div_const ((j + 1).factorial : ℝ)
            convert h2 using 1
            rw [Nat.factorial_succ]
            push_cast
            have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
            have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
            field_simp
        have htot := HasDerivAt.fun_sum hterm
        convert htot using 1
        symm
        rw [Finset.sum_range_succ']
        simp [Finset.sum_neg_distrib]
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
        simpa using ((hasDerivAt_id' x).neg).exp
      have hsub := (hsum.sub hexp).const_mul ((-1 : ℝ) ^ (n + 1))
      convert hsub using 1
      rw [pow_succ]
      ring
    have hmono : MonotoneOn f (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact fun x _ => (hd x).continuousAt.continuousWithinAt
      · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(hd x).deriv]
        exact ih x (le_of_lt hx)
    have h0 : f 0 = 0 := by
      simp only [hf, neg_zero, Real.exp_zero]
      rw [Finset.sum_range_succ']
      simp [zero_pow (Nat.succ_ne_zero _)]
    have := hmono (Set.mem_Ici.2 (le_refl (0 : ℝ))) (show u ∈ Ici 0 from hu) hu
    rwa [h0] at this

lemma exp_neg_le_taylor_even (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ ∑ k ∈ Finset.range (2 * m + 1), (-u) ^ k / (k.factorial : ℝ) := by
  have h := exp_neg_taylor_alt (2 * m) u hu
  have hp : (-1 : ℝ) ^ (2 * m) = 1 := by
    rw [pow_mul]
    norm_num
  rw [hp, one_mul, sub_nonneg] at h
  exact h

/-- Scale `S2 = 10¹⁶` used inside the 12-term Taylor evaluation. -/
def S2 : ℕ := S * 10000

/-- Recursive accumulation of the alternating Taylor sum for `exp (-u)` up to degree `12`,
    tracking conservative lower and upper bounds on each positive term `u^k / k!`. -/
def expNegTaylorLoop (uNum uDen : ℕ) : ℕ → ℕ → ℕ → ℤ → ℤ
  | 0, _, _, acc => acc
  | n + 1, tLo, tHi, acc =>
    let k := 12 - n
    let d := uDen * k
    let newLo := (tLo * uNum) / d
    let newHi := ceilDiv (tHi * uNum) d
    let acc' := if k % 2 = 1 then acc - (newLo : ℤ) else acc + (newHi : ℤ)
    expNegTaylorLoop uNum uDen n newLo newHi acc'

/-- Upper bound on `exp (-uNum / uDen)` scaled by `S` (valid for all `uNum ≥ 0, uDen > 0`). -/
def expNegSmallHi (uNum uDen : ℕ) : ℕ :=
  let s := expNegTaylorLoop uNum uDen 12 S2 S2 (S2 : ℤ)
  ceilDiv s.toNat 10000

lemma expNegTaylorLoop_sound (uNum uDen : ℕ) (hd : 0 < uDen) :
    ∀ (r : ℕ) (tLo tHi : ℕ) (acc : ℤ),
      r ≤ 12 →
      (tLo : ℝ) ≤ (S2 : ℝ) * ((uNum : ℝ) / (uDen : ℝ)) ^ (12 - r) / ((12 - r).factorial : ℝ) →
      (S2 : ℝ) * ((uNum : ℝ) / (uDen : ℝ)) ^ (12 - r) / ((12 - r).factorial : ℝ) ≤ (tHi : ℝ) →
      (S2 : ℝ) * (∑ j ∈ Finset.range (12 - r + 1), (-((uNum : ℝ) / (uDen : ℝ))) ^ j / (j.factorial : ℝ)) ≤
        (acc : ℝ) →
      (S2 : ℝ) * (∑ j ∈ Finset.range 13, (-((uNum : ℝ) / (uDen : ℝ))) ^ j / (j.factorial : ℝ)) ≤
        (expNegTaylorLoop uNum uDen r tLo tHi acc : ℝ) := by
  intro r
  induction r with
  | zero =>
    intro tLo tHi acc _ _ _ hacc
    simpa [expNegTaylorLoop] using hacc
  | succ r ih =>
    intro tLo tHi acc hr hlo hhi hacc
    unfold expNegTaylorLoop
    dsimp only
    set k := 12 - r with hk
    have hk_eq : k = (12 - (r + 1)) + 1 := by omega
    have hk_pos : 0 < k := by omega
    have hd_pos : 0 < uDen * k := Nat.mul_pos hd hk_pos
    set u : ℝ := (uNum : ℝ) / (uDen : ℝ) with hu
    have hu_nn : 0 ≤ u := by positivity
    have hstep_eq : (S2 : ℝ) * u ^ k / (k.factorial : ℝ) =
        ((S2 : ℝ) * u ^ (12 - (r + 1)) / ((12 - (r + 1)).factorial : ℝ)) * (uNum : ℝ) /
          ((uDen * k : ℕ) : ℝ) := by
      rw [hk_eq, pow_succ, Nat.factorial_succ]
      push_cast
      have h1 : (uDen : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
      have h2 : ((12 - (r + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have h3 : ((12 - (r + 1) : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      rw [hu]
      field_simp
    have hnewLo : (((tLo * uNum) / (uDen * k) : ℕ) : ℝ) ≤ (S2 : ℝ) * u ^ k / (k.factorial : ℝ) := by
      have hdiv : (((tLo * uNum) / (uDen * k) : ℕ) : ℝ) ≤
          ((tLo * uNum : ℕ) : ℝ) / ((uDen * k : ℕ) : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.2 hd_pos)]
        exact_mod_cast Nat.div_mul_le_self (tLo * uNum) (uDen * k)
      calc (((tLo * uNum) / (uDen * k) : ℕ) : ℝ)
          ≤ (tLo : ℝ) * (uNum : ℝ) / ((uDen * k : ℕ) : ℝ) := by
            simpa only [Nat.cast_mul] using hdiv
        _ ≤ ((S2 : ℝ) * u ^ (12 - (r + 1)) / ((12 - (r + 1)).factorial : ℝ)) * (uNum : ℝ) /
              ((uDen * k : ℕ) : ℝ) := by
            gcongr
        _ = (S2 : ℝ) * u ^ k / (k.factorial : ℝ) := hstep_eq.symm
    have hnewHi : (S2 : ℝ) * u ^ k / (k.factorial : ℝ) ≤ (ceilDiv (tHi * uNum) (uDen * k) : ℝ) := by
      have hdiv := le_ceilDiv (a := tHi * uNum) hd_pos
      calc (S2 : ℝ) * u ^ k / (k.factorial : ℝ)
          = ((S2 : ℝ) * u ^ (12 - (r + 1)) / ((12 - (r + 1)).factorial : ℝ)) * (uNum : ℝ) /
              ((uDen * k : ℕ) : ℝ) := hstep_eq
        _ ≤ (tHi : ℝ) * (uNum : ℝ) / ((uDen * k : ℕ) : ℝ) := by gcongr
        _ ≤ (ceilDiv (tHi * uNum) (uDen * k) : ℝ) := by
            simpa only [Nat.cast_mul] using hdiv
    have hacc' : (S2 : ℝ) * (∑ j ∈ Finset.range (k + 1), (-u) ^ j / (j.factorial : ℝ)) ≤
        ((if k % 2 = 1 then acc - (((tLo * uNum) / (uDen * k) : ℕ) : ℤ)
          else acc + ((ceilDiv (tHi * uNum) (uDen * k) : ℕ) : ℤ)) : ℝ) := by
      rw [hk_eq, Finset.sum_range_succ, mul_add, ← hk_eq]
      have hsign : (-u) ^ k = if k % 2 = 1 then -(u ^ k) else u ^ k := by
        rw [neg_pow]
        split_ifs with hodd
        · have : (-1 : ℝ) ^ k = -1 := by
            have hm : k = 2 * (k / 2) + 1 := by omega
            rw [hm, pow_add, pow_mul]; norm_num
          rw [this]; ring
        · have : (-1 : ℝ) ^ k = 1 := by
            have hm : k = 2 * (k / 2) := by omega
            rw [hm, pow_mul]; norm_num
          rw [this, one_mul]
      rw [hsign]
      split_ifs with hodd
      · simp only [Int.cast_sub, Int.cast_natCast]
        have hsum_eq : (S2 : ℝ) * ∑ j ∈ Finset.range k, (-u) ^ j / (j.factorial : ℝ) ≤ (acc : ℝ) := by
          rwa [hk_eq]
        have : (S2 : ℝ) * (-(u ^ k) / (k.factorial : ℝ)) = -((S2 : ℝ) * u ^ k / (k.factorial : ℝ)) := by ring
        rw [this]
        linarith
      · simp only [Int.cast_add, Int.cast_natCast]
        have hsum_eq : (S2 : ℝ) * ∑ j ∈ Finset.range k, (-u) ^ j / (j.factorial : ℝ) ≤ (acc : ℝ) := by
          rwa [hk_eq]
        have : (S2 : ℝ) * (u ^ k / (k.factorial : ℝ)) = (S2 : ℝ) * u ^ k / (k.factorial : ℝ) := by ring
        rw [this]
        linarith
    exact ih _ _ _ (by omega) (by simpa [hk] using hnewLo) (by simpa [hk] using hnewHi)
      (by simpa [hk] using hacc')

lemma exp_neg_le_expNegSmallHi {uNum uDen : ℕ} (hd : 0 < uDen) :
    Real.exp (-((uNum : ℝ) / (uDen : ℝ))) ≤ (expNegSmallHi uNum uDen : ℝ) / (S : ℝ) := by
  have htay := exp_neg_le_taylor_even 6 (u := (uNum : ℝ) / (uDen : ℝ)) (by positivity)
  have hloop := expNegTaylorLoop_sound uNum uDen hd 12 S2 S2 (S2 : ℤ) le_rfl
    (by simp) (by simp) (by simp)
  have hS2 : (S2 : ℝ) = (S : ℝ) * 10000 := by unfold S2; push_cast; ring
  have h1 : (S2 : ℝ) * Real.exp (-((uNum : ℝ) / (uDen : ℝ))) ≤
      (expNegTaylorLoop uNum uDen 12 S2 S2 (S2 : ℤ) : ℝ) := by
    calc (S2 : ℝ) * Real.exp (-((uNum : ℝ) / (uDen : ℝ)))
        ≤ (S2 : ℝ) * (∑ j ∈ Finset.range 13, (-((uNum : ℝ) / (uDen : ℝ))) ^ j / (j.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left htay (by positivity)
      _ ≤ _ := hloop
  have hnn : 0 ≤ expNegTaylorLoop uNum uDen 12 S2 S2 (S2 : ℤ) := by
    have hpos : (0 : ℝ) < (S2 : ℝ) * Real.exp (-((uNum : ℝ) / (uDen : ℝ))) := by
      rw [hS2]; exact mul_pos (mul_pos S_pos (by norm_num)) (Real.exp_pos _)
    have : (0 : ℝ) ≤ (expNegTaylorLoop uNum uDen 12 S2 S2 (S2 : ℤ) : ℝ) := le_trans hpos.le h1
    exact_mod_cast this
  have htoNat : ((expNegTaylorLoop uNum uDen 12 S2 S2 (S2 : ℤ)).toNat : ℝ) =
      (expNegTaylorLoop uNum uDen 12 S2 S2 (S2 : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnn
  have hceil := le_ceilDiv (a := (expNegTaylorLoop uNum uDen 12 S2 S2 (S2 : ℤ)).toNat)
    (b := 10000) (by norm_num)
  rw [htoNat] at hceil
  unfold expNegSmallHi
  rw [le_div_iff₀ S_pos]
  calc Real.exp (-((uNum : ℝ) / (uDen : ℝ))) * (S : ℝ)
      = ((S2 : ℝ) * Real.exp (-((uNum : ℝ) / (uDen : ℝ)))) / 10000 := by rw [hS2]; ring
    _ ≤ (expNegTaylorLoop uNum uDen 12 S2 S2 (S2 : ℤ) : ℝ) / 10000 := by gcongr
    _ ≤ (ceilDiv (expNegTaylorLoop uNum uDen 12 S2 S2 (S2 : ℤ)).toNat 10000 : ℝ) := by
        simpa using hceil

/-- Range reduction + squaring for `exp (-yNum / yDen)` scaled by `S`. -/
def expNegPow (k : ℕ) (yNum yDen : ℕ) : ℕ :=
  match k with
  | 0 => expNegSmallHi yNum yDen
  | k + 1 =>
    let h := expNegPow k yNum (2 * yDen)
    ceilDiv (h * h) S

lemma exp_neg_le_expNegPow (k : ℕ) :
    ∀ {yNum yDen : ℕ}, 0 < yDen →
      Real.exp (-((yNum : ℝ) / (yDen : ℝ))) ≤ (expNegPow k yNum yDen : ℝ) / (S : ℝ) := by
  induction k with
  | zero =>
    intro yNum yDen hd
    exact exp_neg_le_expNegSmallHi hd
  | succ k ih =>
    intro yNum yDen hd
    unfold expNegPow
    dsimp only
    have hhalf := ih (yNum := yNum) (yDen := 2 * yDen) (by omega)
    have hsq : Real.exp (-((yNum : ℝ) / (yDen : ℝ))) =
        (Real.exp (-((yNum : ℝ) / ((2 * yDen : ℕ) : ℝ)))) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hsq]
    have h1 : (Real.exp (-((yNum : ℝ) / ((2 * yDen : ℕ) : ℝ)))) ^ 2 ≤
        ((expNegPow k yNum (2 * yDen) : ℝ) / (S : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hhalf 2
    have hceil := le_ceilDiv (a := expNegPow k yNum (2 * yDen) * expNegPow k yNum (2 * yDen))
      (b := S) (by unfold S; norm_num)
    calc (Real.exp (-((yNum : ℝ) / ((2 * yDen : ℕ) : ℝ)))) ^ 2
        ≤ ((expNegPow k yNum (2 * yDen) : ℝ) / (S : ℝ)) ^ 2 := h1
      _ = (((expNegPow k yNum (2 * yDen) * expNegPow k yNum (2 * yDen) : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) := by
          push_cast; ring
      _ ≤ (ceilDiv (expNegPow k yNum (2 * yDen) * expNegPow k yNum (2 * yDen)) S : ℝ) / (S : ℝ) := by
          gcongr

/-- Number of halvings `k` so that `yNum / (yDen * 2^k) ≤ 1/2`. -/
def expHalvings (yNum yDen : ℕ) : ℕ :=
  if 2 * yNum ≤ yDen then 0 else Nat.log 2 ((2 * yNum + yDen - 1) / yDen) + 1

/-- Upper bound on `exp (-yNum / yDen)` scaled by `S`. -/
def expNegHi (yNum yDen : ℕ) : ℕ :=
  if yNum = 0 then S else expNegPow (expHalvings yNum yDen) yNum yDen

lemma exp_neg_le_expNegHi {yNum yDen : ℕ} (hd : 0 < yDen) :
    Real.exp (-((yNum : ℝ) / (yDen : ℝ))) ≤ (expNegHi yNum yDen : ℝ) / (S : ℝ) := by
  unfold expNegHi
  split_ifs with h0
  · subst h0; simp [div_self S_pos.ne']
  · exact exp_neg_le_expNegPow _ hd

/-! ### Standard normal density `φ` and its verified upper bound -/

/-- Upper bound on `1 / √(2π)` scaled by `S`: `398942280402 / 10¹² > 0.39894228040143...`. -/
def invSqrt2PiHi : ℕ := 398942280402

lemma inv_sqrt_two_pi_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ (invSqrt2PiHi : ℝ) / (S : ℝ) := by
  have hpi : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by linarith)
  rw [inv_eq_one_div, div_le_div_iff₀ hsqrt_pos S_pos]
  rw [one_mul]
  have h1 : (S : ℝ) ^ 2 ≤ (invSqrt2PiHi : ℝ) ^ 2 * (2 * Real.pi) := by
    unfold S invSqrt2PiHi
    push_cast
    nlinarith
  have h2 : (S : ℝ) ≤ Real.sqrt ((invSqrt2PiHi : ℝ) ^ 2 * (2 * Real.pi)) :=
    Real.le_sqrt_of_sq_le h1
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h2

/-- Upper bound on `gaussianPDFReal 0 1 (xNum / xDen)` scaled by `S`. -/
def pdfHi (xNum : ℤ) (xDen : ℕ) : ℕ :=
  ceilDiv (invSqrt2PiHi * expNegHi (xNum.natAbs * xNum.natAbs) (2 * xDen * xDen)) S

lemma gaussianPDFReal_std (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
  simp [gaussianPDFReal, mul_comm, neg_div]

lemma gaussianPDFReal_le_pdfHi (xNum : ℤ) {xDen : ℕ} (hd : 0 < xDen) :
    gaussianPDFReal 0 1 ((xNum : ℝ) / (xDen : ℝ)) ≤ (pdfHi xNum xDen : ℝ) / (S : ℝ) := by
  rw [gaussianPDFReal_std]
  have hsq : ((xNum : ℝ) / (xDen : ℝ)) ^ 2 / 2 =
      ((xNum.natAbs * xNum.natAbs : ℕ) : ℝ) / ((2 * xDen * xDen : ℕ) : ℝ) := by
    have habs : (xNum.natAbs : ℝ) ^ 2 = (xNum : ℝ) ^ 2 := by
      have h : ((xNum.natAbs : ℤ) ^ 2 : ℤ) = xNum ^ 2 := by
        simpa using Int.natAbs_sq xNum
      have h' : (((xNum.natAbs : ℤ) ^ 2 : ℤ) : ℝ) = ((xNum ^ 2 : ℤ) : ℝ) := by exact_mod_cast h
      simpa using h'
    push_cast
    rw [div_pow, ← habs]
    ring
  rw [hsq]
  have h1 := inv_sqrt_two_pi_le
  have h2 := exp_neg_le_expNegHi (yNum := xNum.natAbs * xNum.natAbs)
    (yDen := 2 * xDen * xDen) (by positivity)
  have hmul : (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(((xNum.natAbs * xNum.natAbs : ℕ) : ℝ) / ((2 * xDen * xDen : ℕ) : ℝ))) ≤
      ((invSqrt2PiHi : ℝ) / (S : ℝ)) *
      ((expNegHi (xNum.natAbs * xNum.natAbs) (2 * xDen * xDen) : ℝ) / (S : ℝ)) :=
    mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  have hceil := le_ceilDiv
    (a := invSqrt2PiHi * expNegHi (xNum.natAbs * xNum.natAbs) (2 * xDen * xDen))
    (b := S) (by unfold S; norm_num)
  unfold pdfHi
  calc (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(((xNum.natAbs * xNum.natAbs : ℕ) : ℝ) / ((2 * xDen * xDen : ℕ) : ℝ)))
      ≤ ((invSqrt2PiHi : ℝ) / (S : ℝ)) *
        ((expNegHi (xNum.natAbs * xNum.natAbs) (2 * xDen * xDen) : ℝ) / (S : ℝ)) := hmul
    _ = (((invSqrt2PiHi * expNegHi (xNum.natAbs * xNum.natAbs) (2 * xDen * xDen) : ℕ) : ℝ) /
          (S : ℝ)) / (S : ℝ) := by push_cast; ring
    _ ≤ (ceilDiv (invSqrt2PiHi * expNegHi (xNum.natAbs * xNum.natAbs) (2 * xDen * xDen)) S : ℝ) /
          (S : ℝ) := by gcongr

/-! ### Derivatives, convexity/concavity, and integral upper bounds on `φ` -/

lemma hasDerivAt_gaussianPDFReal (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
    have := ((hasDerivAt_pow 2 x).div_const 2).neg
    convert this using 1; ring
  have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  have heq : (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) =
      gaussianPDFReal 0 1 := by
    ext y; exact (gaussianPDFReal_std y).symm
  rw [heq] at h2
  convert h2 using 1
  rw [gaussianPDFReal_std]; ring

lemma hasDerivAt_deriv_gaussianPDFReal (x : ℝ) :
    HasDerivAt (fun y => -y * gaussianPDFReal 0 1 y)
      ((x ^ 2 - 1) * gaussianPDFReal 0 1 x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id' x).neg
  have h2 := h1.mul (hasDerivAt_gaussianPDFReal x)
  convert h2 using 1; ring

lemma continuous_stdPDF : Continuous (gaussianPDFReal 0 1) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_gaussianPDFReal x).continuousAt

lemma convexOn_gaussianPDFReal_Ici : ConvexOn ℝ (Ici 1) (gaussianPDFReal 0 1) := by
  refine convexOn_of_deriv2_nonneg (convex_Ici 1) continuous_stdPDF.continuousOn ?_ ?_ ?_
  · exact fun x _ => (hasDerivAt_gaussianPDFReal x).differentiableAt.differentiableWithinAt
  · intro x _
    have hd : deriv (gaussianPDFReal 0 1) = fun y => -y * gaussianPDFReal 0 1 y := by
      ext y; exact (hasDerivAt_gaussianPDFReal y).deriv
    rw [hd]
    exact (hasDerivAt_deriv_gaussianPDFReal x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hd : deriv (gaussianPDFReal 0 1) = fun y => -y * gaussianPDFReal 0 1 y := by
      ext y; exact (hasDerivAt_gaussianPDFReal y).deriv
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [hd, (hasDerivAt_deriv_gaussianPDFReal x).deriv]
    have hnn : 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1 x
    have h1 : 0 ≤ x ^ 2 - 1 := by rw [mem_Ioi] at hx; nlinarith
    exact mul_nonneg h1 hnn

lemma convexOn_gaussianPDFReal_Iic : ConvexOn ℝ (Iic (-1)) (gaussianPDFReal 0 1) := by
  refine convexOn_of_deriv2_nonneg (convex_Iic (-1)) continuous_stdPDF.continuousOn ?_ ?_ ?_
  · exact fun x _ => (hasDerivAt_gaussianPDFReal x).differentiableAt.differentiableWithinAt
  · intro x _
    have hd : deriv (gaussianPDFReal 0 1) = fun y => -y * gaussianPDFReal 0 1 y := by
      ext y; exact (hasDerivAt_gaussianPDFReal y).deriv
    rw [hd]
    exact (hasDerivAt_deriv_gaussianPDFReal x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Iic] at hx
    have hd : deriv (gaussianPDFReal 0 1) = fun y => -y * gaussianPDFReal 0 1 y := by
      ext y; exact (hasDerivAt_gaussianPDFReal y).deriv
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [hd, (hasDerivAt_deriv_gaussianPDFReal x).deriv]
    have hnn : 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1 x
    have h1 : 0 ≤ x ^ 2 - 1 := by rw [mem_Iio] at hx; nlinarith
    exact mul_nonneg h1 hnn

lemma antitoneOn_deriv_stdPDF_Icc :
    AntitoneOn (fun y => -y * gaussianPDFReal 0 1 y) (Icc (-1) 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc (-1) 1)
    (fun x _ => (hasDerivAt_deriv_gaussianPDFReal x).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_deriv_gaussianPDFReal x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_deriv_gaussianPDFReal x).deriv]
  have hnn : 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1 x
  have h1 : x ^ 2 - 1 ≤ 0 := by nlinarith [hx.1, hx.2]
  exact mul_nonpos_of_nonpos_of_nonneg h1 hnn

/-- Hermite–Hadamard upper bound for a convex continuous function:
    `∫_a^b f ≤ (b - a) * (f a + f b) / 2`. -/
lemma integral_le_trapezoid {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f)
    (hc : Continuous f) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b) :
    ∫ x in a..b, f x ≤ (b - a) * (f a + f b) / 2 := by
  by_cases heq : a = b
  · subst heq; simp
  have hlt : a < b := lt_of_le_of_ne hab heq
  have hlen : 0 < b - a := sub_pos.2 hlt
  have hle : ∀ x ∈ Icc a b, f x ≤ ((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b := by
    intro x hx
    have h1 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.2 hx.2) hlen.le
    have h2 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.2 hx.1) hlen.le
    have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by field_simp; ring
    have hcomb : ((b - x) / (b - a)) • a + ((x - a) / (b - a)) • b = x := by
      simp only [smul_eq_mul]; field_simp; ring
    have hcv := hf.2 ha hb h1 h2 hsum
    rw [hcomb] at hcv
    simpa [smul_eq_mul] using hcv
  have hint1 : IntervalIntegrable f volume a b := hc.intervalIntegrable a b
  have hint2 : IntervalIntegrable
      (fun x => ((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  have hmono := intervalIntegral.integral_mono_on hab hint1 hint2 hle
  have hcalc : ∫ x in a..b, (((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b) =
      (b - a) * (f a + f b) / 2 := by
    set F : ℝ → ℝ := fun x =>
      (-(b - x) ^ 2 / (2 * (b - a))) * f a + ((x - a) ^ 2 / (2 * (b - a))) * f b
    have hF : ∀ x ∈ uIcc a b, HasDerivAt F
        (((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b) x := by
      intro x _
      have hd1 : HasDerivAt (fun x => (-(b - x) ^ 2 / (2 * (b - a))) * f a)
          (((b - x) / (b - a)) * f a) x := by
        have h1 : HasDerivAt (fun x : ℝ => b - x) (-1) x := by
          simpa using (hasDerivAt_id' x).const_sub b
        have h2 := ((h1.pow 2).neg.div_const (2 * (b - a))).mul_const (f a)
        convert h2 using 1; field_simp; ring
      have hd2 : HasDerivAt (fun x => ((x - a) ^ 2 / (2 * (b - a))) * f b)
          (((x - a) / (b - a)) * f b) x := by
        have h1 : HasDerivAt (fun x : ℝ => x - a) 1 x := (hasDerivAt_id' x).sub_const a
        have h2 := ((h1.pow 2).div_const (2 * (b - a))).mul_const (f b)
        convert h2 using 1; field_simp; ring
      exact hd1.add hd2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint2]
    dsimp only [F]
    field_simp
    ring
  linarith

/-- Hermite–Hadamard upper bound for a function with antitone derivative on `[-1, 1]`:
    `∫_a^b f ≤ (b - a) * f ((a + b) / 2)`. -/
lemma integral_le_midpoint_concave {f : ℝ → ℝ} {f' : ℝ → ℝ} {a b : ℝ}
    (hc : Continuous f) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hant : AntitoneOn f' (Icc (-1) 1))
    (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    ∫ x in a..b, f x ≤ (b - a) * f ((a + b) / 2) := by
  set m := (a + b) / 2 with hm
  have hm_mem : m ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hle : ∀ x ∈ Icc a b, f x ≤ f m + f' m * (x - m) := by
    intro x hx
    set g : ℝ → ℝ := fun y => f m + f' m * (y - m) - f y
    have hgd : ∀ y, HasDerivAt g (f' m - f' y) y := by
      intro y
      have h1 : HasDerivAt (fun y : ℝ => f m + f' m * (y - m)) (f' m) y := by
        have ha1 := ((hasDerivAt_id' y).sub_const m).const_mul (f' m)
        simpa using ha1.const_add (f m)
      exact h1.sub (hd y)
    have hgm : g m = 0 := by simp [g]
    by_cases hxm : m ≤ x
    · have hmono : MonotoneOn g (Icc m x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc m x)
          (fun y _ => (hgd y).continuousAt.continuousWithinAt)
          (fun y _ => (hgd y).differentiableAt.differentiableWithinAt) ?_
        intro y hy
        rw [interior_Icc] at hy
        rw [(hgd y).deriv, sub_nonneg]
        exact hant hm_mem ⟨by linarith [hy.1, hm_mem.1], by linarith [hy.2, hx.2, hb]⟩ hy.1.le
      have := hmono ⟨le_rfl, hxm⟩ ⟨hxm, le_rfl⟩ hxm
      rw [hgm] at this
      dsimp only [g] at this
      linarith
    · push Not at hxm
      have hanti : AntitoneOn g (Icc x m) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x m)
          (fun y _ => (hgd y).continuousAt.continuousWithinAt)
          (fun y _ => (hgd y).differentiableAt.differentiableWithinAt) ?_
        intro y hy
        rw [interior_Icc] at hy
        rw [(hgd y).deriv, sub_nonpos]
        exact hant ⟨by linarith [hy.1, hx.1, ha], by linarith [hy.2, hm_mem.2]⟩ hm_mem hy.2.le
      have := hanti ⟨le_rfl, hxm.le⟩ ⟨hxm.le, le_rfl⟩ hxm.le
      rw [hgm] at this
      dsimp only [g] at this
      linarith
  have hint1 : IntervalIntegrable f volume a b := hc.intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun x => f m + f' m * (x - m)) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  have hmono := intervalIntegral.integral_mono_on hab hint1 hint2 hle
  have hcalc : ∫ x in a..b, (f m + f' m * (x - m)) = (b - a) * f m := by
    set F : ℝ → ℝ := fun x => f m * x + f' m * ((x - m) ^ 2 / 2)
    have hF : ∀ x ∈ uIcc a b, HasDerivAt F (f m + f' m * (x - m)) x := by
      intro x _
      have hd1 : HasDerivAt (fun x => f m * x) (f m) x := by
        simpa using (hasDerivAt_id' x).const_mul (f m)
      have hd2 : HasDerivAt (fun x => f' m * ((x - m) ^ 2 / 2)) (f' m * (x - m)) x := by
        have h1 : HasDerivAt (fun x : ℝ => x - m) 1 x := (hasDerivAt_id' x).sub_const m
        have h2 := ((h1.pow 2).div_const 2).const_mul (f' m)
        convert h2 using 1; ring
      exact hd1.add hd2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint2]
    dsimp only [F, hm]
    ring
  linarith

/-! ### Verified interval integral upper bound and Mills' ratio -/

lemma gaussianReal_Ico_eq_integral {a b : ℝ} (hab : a ≤ b) :
    gaussianReal 0 1 (Ico a b) = ENNReal.ofReal (∫ x in a..b, gaussianPDFReal 0 1 x) := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num), withDensity_apply _ measurableSet_Ico,
    Measure.restrict_congr_set Ico_ae_eq_Ioc, intervalIntegral.integral_of_le hab,
    ofReal_integral_eq_lintegral_ofReal
      (continuous_stdPDF.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_of_all _ fun x => gaussianPDFReal_nonneg 0 1 x)]
  rfl

/-- Verified upper bound on `∫_a^b φ(u) du` scaled by `S`, for `a = aN/aD ≤ b = bN/bD`. -/
def intPhiUpper (aN : ℤ) (aD : ℕ) (bN : ℤ) (bD : ℕ) : ℕ :=
  let span := (bN * (aD : ℤ) - aN * (bD : ℤ)).toNat
  let cd := aD * bD
  if aN ≥ (aD : ℤ) ∨ bN ≤ -(bD : ℤ) then
    let pa := pdfHi aN aD
    let pb := pdfHi bN bD
    ceilDiv ((pa + pb) * span) (2 * cd)
  else if aN ≥ -(aD : ℤ) ∧ bN ≤ (bD : ℤ) then
    let pm := pdfHi (aN * (bD : ℤ) + bN * (aD : ℤ)) (2 * cd)
    ceilDiv (pm * span) cd
  else
    let pmax0 := max (pdfHi aN aD) (pdfHi bN bD)
    let pmax := if aN < 0 ∧ 0 < bN then max pmax0 invSqrt2PiHi else pmax0
    ceilDiv (pmax * span) cd

lemma gaussianPDFReal_le_max_on_Icc {a b x : ℝ} (hx : x ∈ Icc a b) :
    gaussianPDFReal 0 1 x ≤
      max (max (gaussianPDFReal 0 1 a) (gaussianPDFReal 0 1 b))
        (if a < 0 ∧ 0 < b then (Real.sqrt (2 * Real.pi))⁻¹ else 0) := by
  have h1 : ∀ y : ℝ, gaussianPDFReal 0 1 y ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    intro y
    rw [gaussianPDFReal_std]
    have hle : Real.exp (-(y ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2))
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _
  by_cases hcross : a < 0 ∧ 0 < b
  · rw [if_pos hcross]
    exact le_trans (h1 x) (le_max_right _ _)
  · rw [if_neg hcross]
    refine le_trans ?_ (le_max_left _ _)
    have hsign : (0 ≤ a) ∨ (b ≤ 0) := by
      by_contra h
      push Not at h
      exact hcross h
    rw [gaussianPDFReal_std, gaussianPDFReal_std, gaussianPDFReal_std]
    rcases hsign with ha | hb
    · -- 0 ≤ a ≤ x ⇒ a^2 ≤ x^2 ⇒ exp(-x^2/2) ≤ exp(-a^2/2)
      refine le_trans ?_ (le_max_left _ _)
      have hsq : a ^ 2 ≤ x ^ 2 := by nlinarith [hx.1]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
    · -- x ≤ b ≤ 0 ⇒ b^2 ≤ x^2 ⇒ exp(-x^2/2) ≤ exp(-b^2/2)
      refine le_trans ?_ (le_max_right _ _)
      have hsq : b ^ 2 ≤ x ^ 2 := by nlinarith [hx.2]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)

lemma integral_gaussianPDFReal_le_intPhiUpper (aN : ℤ) {aD : ℕ} (haD : 0 < aD)
    (bN : ℤ) {bD : ℕ} (hbD : 0 < bD) (hle : aN * (bD : ℤ) ≤ bN * (aD : ℤ)) :
    ∫ x in ((aN : ℝ) / (aD : ℝ))..((bN : ℝ) / (bD : ℝ)), gaussianPDFReal 0 1 x ≤
      (intPhiUpper aN aD bN bD : ℝ) / (S : ℝ) := by
  set a : ℝ := (aN : ℝ) / (aD : ℝ) with ha_def
  set b : ℝ := (bN : ℝ) / (bD : ℝ) with hb_def
  have haD' : (0 : ℝ) < aD := Nat.cast_pos.2 haD
  have hbD' : (0 : ℝ) < bD := Nat.cast_pos.2 hbD
  have hab : a ≤ b := by
    rw [ha_def, hb_def, div_le_div_iff₀ haD' hbD']
    exact_mod_cast hle
  have hspan_nn : (0 : ℤ) ≤ bN * (aD : ℤ) - aN * (bD : ℤ) := sub_nonneg.2 hle
  set span := (bN * (aD : ℤ) - aN * (bD : ℤ)).toNat with hspan_def
  have hspan_eq : (span : ℝ) = (bN : ℝ) * (aD : ℝ) - (aN : ℝ) * (bD : ℝ) := by
    have : (span : ℤ) = bN * (aD : ℤ) - aN * (bD : ℤ) := Int.toNat_of_nonneg hspan_nn
    exact_mod_cast this
  have hba : b - a = (span : ℝ) / ((aD * bD : ℕ) : ℝ) := by
    rw [ha_def, hb_def, hspan_eq]
    push_cast
    field_simp
  unfold intPhiUpper
  dsimp only
  by_cases hcv : aN ≥ (aD : ℤ) ∨ bN ≤ -(bD : ℤ)
  · rw [if_pos hcv]
    -- Convex case: trapezoid
    have htrap : ∫ x in a..b, gaussianPDFReal 0 1 x ≤
        (b - a) * (gaussianPDFReal 0 1 a + gaussianPDFReal 0 1 b) / 2 := by
      rcases hcv with hge | hle1
      · have ha1 : (1 : ℝ) ≤ a := by
          rw [ha_def, one_le_div haD']; exact_mod_cast hge
        exact integral_le_trapezoid convexOn_gaussianPDFReal_Ici continuous_stdPDF
          ha1 (le_trans ha1 hab) hab
      · have hb1 : b ≤ -1 := by
          rw [hb_def, div_le_iff₀ hbD']
          have : (bN : ℝ) ≤ -(bD : ℝ) := by exact_mod_cast hle1
          linarith
        exact integral_le_trapezoid convexOn_gaussianPDFReal_Iic continuous_stdPDF
          (le_trans hab hb1) hb1 hab
    have hpa := gaussianPDFReal_le_pdfHi aN haD
    have hpb := gaussianPDFReal_le_pdfHi bN hbD
    have hceil := le_ceilDiv (a := (pdfHi aN aD + pdfHi bN bD) * span)
      (b := 2 * (aD * bD)) (by positivity)
    calc ∫ x in a..b, gaussianPDFReal 0 1 x
        ≤ (b - a) * (gaussianPDFReal 0 1 a + gaussianPDFReal 0 1 b) / 2 := htrap
      _ ≤ (b - a) * ((pdfHi aN aD : ℝ) / (S : ℝ) + (pdfHi bN bD : ℝ) / (S : ℝ)) / 2 := by
          have : 0 ≤ b - a := sub_nonneg.2 hab
          gcongr
      _ = ((((pdfHi aN aD + pdfHi bN bD) * span : ℕ) : ℝ) / ((2 * (aD * bD) : ℕ) : ℝ)) / (S : ℝ) := by
          rw [hba]; push_cast; ring
      _ ≤ (ceilDiv ((pdfHi aN aD + pdfHi bN bD) * span) (2 * (aD * bD)) : ℝ) / (S : ℝ) := by
          gcongr
  · rw [if_neg hcv]
    by_cases hcc : aN ≥ -(aD : ℤ) ∧ bN ≤ (bD : ℤ)
    · rw [if_pos hcc]
      -- Concave case: midpoint
      have ha1 : (-1 : ℝ) ≤ a := by
        rw [ha_def, le_div_iff₀ haD']
        have : -(aD : ℝ) ≤ (aN : ℝ) := by exact_mod_cast hcc.1
        linarith
      have hb1 : b ≤ 1 := by
        rw [hb_def, div_le_one hbD']
        exact_mod_cast hcc.2
      have hmid := integral_le_midpoint_concave continuous_stdPDF hasDerivAt_gaussianPDFReal
        antitoneOn_deriv_stdPDF_Icc ha1 hb1 hab
      have hm_eq : (a + b) / 2 =
          ((aN * (bD : ℤ) + bN * (aD : ℤ) : ℤ) : ℝ) / ((2 * (aD * bD) : ℕ) : ℝ) := by
        rw [ha_def, hb_def]; push_cast; field_simp
      have hpm := gaussianPDFReal_le_pdfHi (aN * (bD : ℤ) + bN * (aD : ℤ))
        (xDen := 2 * (aD * bD)) (by positivity)
      rw [← hm_eq] at hpm
      have hceil := le_ceilDiv
        (a := pdfHi (aN * (bD : ℤ) + bN * (aD : ℤ)) (2 * (aD * bD)) * span)
        (b := aD * bD) (by positivity)
      calc ∫ x in a..b, gaussianPDFReal 0 1 x
          ≤ (b - a) * gaussianPDFReal 0 1 ((a + b) / 2) := hmid
        _ ≤ (b - a) * ((pdfHi (aN * (bD : ℤ) + bN * (aD : ℤ)) (2 * (aD * bD)) : ℝ) / (S : ℝ)) := by
            have : 0 ≤ b - a := sub_nonneg.2 hab
            gcongr
        _ = (((pdfHi (aN * (bD : ℤ) + bN * (aD : ℤ)) (2 * (aD * bD)) * span : ℕ) : ℝ) /
              ((aD * bD : ℕ) : ℝ)) / (S : ℝ) := by
            rw [hba]; push_cast; ring
        _ ≤ (ceilDiv (pdfHi (aN * (bD : ℤ) + bN * (aD : ℤ)) (2 * (aD * bD)) * span) (aD * bD) : ℝ) /
              (S : ℝ) := by
            gcongr
    · rw [if_neg hcc]
      -- Crossing ±1 fallback: constant upper bound
      set pmax := if aN < 0 ∧ 0 < bN then max (max (pdfHi aN aD) (pdfHi bN bD)) invSqrt2PiHi
        else max (pdfHi aN aD) (pdfHi bN bD)
      have hpt : ∀ x ∈ Icc a b, gaussianPDFReal 0 1 x ≤ (pmax : ℝ) / (S : ℝ) := by
        intro x hx
        have hmax := gaussianPDFReal_le_max_on_Icc hx
        have hpa := gaussianPDFReal_le_pdfHi aN haD
        have hpb := gaussianPDFReal_le_pdfHi bN hbD
        have hpi := inv_sqrt_two_pi_le
        have hcross_iff : (a < 0 ∧ 0 < b) ↔ (aN < 0 ∧ 0 < bN) := by
          rw [ha_def, hb_def, div_neg_iff, div_pos_iff]
          constructor
          · rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), (⟨h3, h4⟩ | ⟨h3, h4⟩)⟩
            · linarith
            · linarith
            · exact ⟨by exact_mod_cast h1, by exact_mod_cast h3⟩
            · linarith
          · rintro ⟨h1, h2⟩
            exact ⟨Or.inr ⟨by exact_mod_cast h1, haD'⟩, Or.inl ⟨by exact_mod_cast h2, hbD'⟩⟩
        dsimp only [pmax]
        by_cases hc : aN < 0 ∧ 0 < bN
        · rw [if_pos hc]
          rw [if_pos (hcross_iff.2 hc)] at hmax
          refine le_trans hmax (max_le (max_le ?_ ?_) ?_)
          · exact le_trans hpa (div_le_div_of_nonneg_right
              (by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)) S_pos.le)
          · exact le_trans hpb (div_le_div_of_nonneg_right
              (by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)) S_pos.le)
          · exact le_trans hpi (div_le_div_of_nonneg_right
              (by exact_mod_cast le_max_right _ _) S_pos.le)
        · rw [if_neg hc]
          rw [if_neg (mt hcross_iff.1 hc)] at hmax
          have hmax' : gaussianPDFReal 0 1 x ≤ max (gaussianPDFReal 0 1 a) (gaussianPDFReal 0 1 b) :=
            le_trans hmax (max_le le_rfl (le_trans (gaussianPDFReal_nonneg 0 1 a) (le_max_left _ _)))
          refine le_trans hmax' (max_le ?_ ?_)
          · exact le_trans hpa (div_le_div_of_nonneg_right
              (by exact_mod_cast le_max_left _ _) S_pos.le)
          · exact le_trans hpb (div_le_div_of_nonneg_right
              (by exact_mod_cast le_max_right _ _) S_pos.le)
      have hint := intervalIntegral.integral_mono_on hab
        (continuous_stdPDF.intervalIntegrable a b)
        (continuous_const.intervalIntegrable (μ := volume) a b) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint
      have hceil := le_ceilDiv (a := pmax * span) (b := aD * bD) (by positivity)
      calc ∫ x in a..b, gaussianPDFReal 0 1 x
          ≤ (b - a) * ((pmax : ℝ) / (S : ℝ)) := hint
        _ = (((pmax * span : ℕ) : ℝ) / ((aD * bD : ℕ) : ℝ)) / (S : ℝ) := by
            rw [hba]; push_cast; ring
        _ ≤ (ceilDiv (pmax * span) (aD * bD) : ℝ) / (S : ℝ) := by gcongr

/-- **Mills' ratio:** for `x > 0`, `N(0,1) [x, ∞) ≤ φ(x) / x`. -/
lemma gaussianReal_Ici_le_mills {x : ℝ} (hx : 0 < x) :
    gaussianReal 0 1 (Ici x) ≤ ENNReal.ofReal (gaussianPDFReal 0 1 x / x) := by
  have hseg : ∀ n : ℕ, gaussianReal 0 1 (Ico x (x + (n : ℝ))) ≤
      ENNReal.ofReal (gaussianPDFReal 0 1 x / x) := by
    intro n
    have hle : x ≤ x + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [gaussianReal_Ico_eq_integral hle]
    refine ENNReal.ofReal_le_ofReal ?_
    set F : ℝ → ℝ := fun u => -(gaussianPDFReal 0 1 u / u)
    have hF : ∀ u ∈ uIcc x (x + (n : ℝ)),
        HasDerivAt F ((1 + 1 / u ^ 2) * gaussianPDFReal 0 1 u) u := by
      intro u hu
      rw [uIcc_of_le hle] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hx hu.1
      have hd := ((hasDerivAt_gaussianPDFReal u).div (hasDerivAt_id' u) hu_pos.ne').neg
      convert hd using 1
      field_simp
      ring
    have hpt : ∀ u ∈ Icc x (x + (n : ℝ)),
        gaussianPDFReal 0 1 u ≤ (1 + 1 / u ^ 2) * gaussianPDFReal 0 1 u := by
      intro u _
      have hnn := gaussianPDFReal_nonneg 0 1 u
      have : (1 : ℝ) ≤ 1 + 1 / u ^ 2 := le_add_of_nonneg_right (by positivity)
      nlinarith
    have hint2 : IntervalIntegrable (fun u => (1 + 1 / u ^ 2) * gaussianPDFReal 0 1 u)
        volume x (x + (n : ℝ)) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hle]
      intro u hu
      have hu_ne : u ≠ 0 := (lt_of_lt_of_le hx hu.1).ne'
      exact (((continuousAt_const.add (continuousAt_const.div (continuousAt_id.pow 2)
        (pow_ne_zero 2 hu_ne))).mul continuous_stdPDF.continuousAt)).continuousWithinAt
    have hmono := intervalIntegral.integral_mono_on hle
      (continuous_stdPDF.intervalIntegrable _ _) hint2 hpt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint2] at hmono
    dsimp only [F] at hmono
    have hnn_end : 0 ≤ gaussianPDFReal 0 1 (x + (n : ℝ)) / (x + (n : ℝ)) :=
      div_nonneg (gaussianPDFReal_nonneg 0 1 _) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hmono : Monotone (fun n : ℕ => Ico x (x + (n : ℝ))) := fun n m hnm =>
    Ico_subset_Ico_right (by linarith [Nat.cast_le (α := ℝ).2 hnm])
  have hU : (⋃ n : ℕ, Ico x (x + (n : ℝ))) = Ici x := by
    ext y
    simp only [mem_iUnion, mem_Ico, mem_Ici]
    constructor
    · rintro ⟨n, h1, _⟩; exact h1
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_gt (y - x)
      exact ⟨n, hy, by linarith⟩
  have ht := tendsto_measure_iUnion_atTop (μ := gaussianReal 0 1) hmono
  rw [hU] at ht
  exact le_of_tendsto' ht hseg

/-- Telescoping sum of `intPhiUpper` over `M` uniform subintervals of `[x, 7]`. -/
def phiBarGridSum (xN xD M : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
    let span := 7 * xD - xN
    let den := xD * M
    let aN : ℤ := (xN * M + k * span : ℕ)
    let bN : ℤ := (xN * M + (k + 1) * span : ℕ)
    phiBarGridSum xN xD M k (acc + intPhiUpper aN den bN den)

/-- Verified upper bound on `N(0,1) [xN / xD, ∞)` scaled by `S`, for `xN ≥ 0, xD > 0`. -/
def phiBarUpperPos (xN xD M : ℕ) : ℕ :=
  if 7 * xD ≤ xN then
    ceilDiv (pdfHi (xN : ℤ) xD * xD) xN
  else
    let tail7 := ceilDiv (pdfHi 7 1) 7
    phiBarGridSum xN xD M M tail7

lemma phiBarGridSum_sound (xN xD M : ℕ) (hxD : 0 < xD) (hM : 0 < M) (h7 : xN ≤ 7 * xD) :
    ∀ (k acc : ℕ), k ≤ M →
      gaussianReal 0 1 (Ico ((xN : ℝ) / (xD : ℝ))
        (((xN * M + k * (7 * xD - xN) : ℕ) : ℝ) / ((xD * M : ℕ) : ℝ))) +
        ENNReal.ofReal ((acc : ℝ) / (S : ℝ)) ≤
      ENNReal.ofReal ((phiBarGridSum xN xD M k acc : ℝ) / (S : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro acc _
    unfold phiBarGridSum
    have heq : ((xN * M + 0 * (7 * xD - xN) : ℕ) : ℝ) / ((xD * M : ℕ) : ℝ) =
        (xN : ℝ) / (xD : ℝ) := by
      push_cast
      have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
      field_simp; ring
    rw [heq, Ico_self, measure_empty, zero_add]
  | succ k ih =>
    intro acc hk
    unfold phiBarGridSum
    dsimp only
    set span := 7 * xD - xN
    set den := xD * M
    set x : ℝ := (xN : ℝ) / (xD : ℝ)
    set ptK : ℝ := ((xN * M + k * span : ℕ) : ℝ) / (den : ℝ)
    set ptK1 : ℝ := ((xN * M + (k + 1) * span : ℕ) : ℝ) / (den : ℝ)
    have hden_pos : 0 < den := Nat.mul_pos hxD hM
    have hle1 : x ≤ ptK := by
      rw [div_le_div_iff₀ (Nat.cast_pos.2 hxD) (Nat.cast_pos.2 hden_pos)]
      have : xN * den ≤ (xN * M + k * span) * xD := by
        calc xN * den = xN * M * xD := by dsimp only [den]; ring
          _ ≤ (xN * M + k * span) * xD := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      exact_mod_cast this
    have hle2 : ptK ≤ ptK1 := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have : xN * M + k * span ≤ xN * M + (k + 1) * span := by nlinarith
      exact_mod_cast this
    have hunion : Ico x ptK1 = Ico x ptK ∪ Ico ptK ptK1 := (Ico_union_Ico_eq_Ico hle1 hle2).symm
    have hdisj : Disjoint (Ico x ptK) (Ico ptK ptK1) :=
      Set.disjoint_left.2 fun _ h1 h2 => not_lt.2 h2.1 h1.2
    rw [hunion, measure_union hdisj measurableSet_Ico]
    have hseg : gaussianReal 0 1 (Ico ptK ptK1) ≤
        ENNReal.ofReal ((intPhiUpper ((xN * M + k * span : ℕ) : ℤ) den
          ((xN * M + (k + 1) * span : ℕ) : ℤ) den : ℝ) / (S : ℝ)) := by
      rw [gaussianReal_Ico_eq_integral hle2]
      refine ENNReal.ofReal_le_ofReal ?_
      have := integral_gaussianPDFReal_le_intPhiUpper
        ((xN * M + k * span : ℕ) : ℤ) hden_pos
        ((xN * M + (k + 1) * span : ℕ) : ℤ) hden_pos
        (by
          have : xN * M + k * span ≤ xN * M + (k + 1) * span := by nlinarith
          exact_mod_cast Nat.mul_le_mul_right den this)
      simpa [ptK, ptK1] using this
    have hadd : ENNReal.ofReal ((intPhiUpper ((xN * M + k * span : ℕ) : ℤ) den
          ((xN * M + (k + 1) * span : ℕ) : ℤ) den : ℝ) / (S : ℝ)) +
        ENNReal.ofReal ((acc : ℝ) / (S : ℝ)) =
        ENNReal.ofReal (((acc + intPhiUpper ((xN * M + k * span : ℕ) : ℤ) den
          ((xN * M + (k + 1) * span : ℕ) : ℤ) den : ℕ) : ℝ) / (S : ℝ)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; push_cast; ring
    calc gaussianReal 0 1 (Ico x ptK) + gaussianReal 0 1 (Ico ptK ptK1) +
            ENNReal.ofReal ((acc : ℝ) / (S : ℝ))
        = gaussianReal 0 1 (Ico x ptK) +
            (gaussianReal 0 1 (Ico ptK ptK1) + ENNReal.ofReal ((acc : ℝ) / (S : ℝ))) := add_assoc _ _ _
      _ ≤ gaussianReal 0 1 (Ico x ptK) +
            (ENNReal.ofReal ((intPhiUpper ((xN * M + k * span : ℕ) : ℤ) den
              ((xN * M + (k + 1) * span : ℕ) : ℤ) den : ℝ) / (S : ℝ)) +
            ENNReal.ofReal ((acc : ℝ) / (S : ℝ))) := by gcongr
      _ = gaussianReal 0 1 (Ico x ptK) +
            ENNReal.ofReal (((acc + intPhiUpper ((xN * M + k * span : ℕ) : ℤ) den
              ((xN * M + (k + 1) * span : ℕ) : ℤ) den : ℕ) : ℝ) / (S : ℝ)) := by
          rw [hadd]
      _ ≤ _ := ih _ (by omega)

lemma gaussianReal_Ici_le_phiBarUpperPos {xN xD M : ℕ} (hxD : 0 < xD) (hM : 0 < M) :
    gaussianReal 0 1 (Ici ((xN : ℝ) / (xD : ℝ))) ≤
      ENNReal.ofReal ((phiBarUpperPos xN xD M : ℝ) / (S : ℝ)) := by
  unfold phiBarUpperPos
  split_ifs with h7
  · have hxN : 0 < xN := by omega
    have hx_pos : 0 < (xN : ℝ) / (xD : ℝ) := div_pos (Nat.cast_pos.2 hxN) (Nat.cast_pos.2 hxD)
    refine le_trans (gaussianReal_Ici_le_mills hx_pos) (ENNReal.ofReal_le_ofReal ?_)
    have hp := gaussianPDFReal_le_pdfHi (xN : ℤ) hxD
    have hceil := le_ceilDiv (a := pdfHi (xN : ℤ) xD * xD) hxN
    calc gaussianPDFReal 0 1 ((xN : ℝ) / (xD : ℝ)) / ((xN : ℝ) / (xD : ℝ))
        ≤ ((pdfHi (xN : ℤ) xD : ℝ) / (S : ℝ)) / ((xN : ℝ) / (xD : ℝ)) := by
          gcongr; simpa using hp
      _ = (((pdfHi (xN : ℤ) xD * xD : ℕ) : ℝ) / (xN : ℝ)) / (S : ℝ) := by
          push_cast; field_simp
      _ ≤ (ceilDiv (pdfHi (xN : ℤ) xD * xD) xN : ℝ) / (S : ℝ) := by gcongr
  · push Not at h7
    have hx7 : (xN : ℝ) / (xD : ℝ) ≤ 7 := by
      rw [div_le_iff₀ (Nat.cast_pos.2 hxD)]
      exact_mod_cast h7.le
    have hunion : Ici ((xN : ℝ) / (xD : ℝ)) = Ico ((xN : ℝ) / (xD : ℝ)) 7 ∪ Ici 7 :=
      (Ico_union_Ici_eq_Ici hx7).symm
    have hdisj : Disjoint (Ico ((xN : ℝ) / (xD : ℝ)) 7) (Ici 7) :=
      Set.disjoint_left.2 fun _ h1 h2 => not_lt.2 h2 h1.2
    rw [hunion, measure_union hdisj measurableSet_Ici]
    have htail : gaussianReal 0 1 (Ici (7 : ℝ)) ≤
        ENNReal.ofReal ((ceilDiv (pdfHi 7 1) 7 : ℝ) / (S : ℝ)) := by
      refine le_trans (gaussianReal_Ici_le_mills (by norm_num)) (ENNReal.ofReal_le_ofReal ?_)
      have hp := gaussianPDFReal_le_pdfHi 7 (xDen := 1) (by norm_num)
      have hceil : (pdfHi 7 1 : ℝ) / 7 ≤ (ceilDiv (pdfHi 7 1) 7 : ℝ) := by
        simpa using le_ceilDiv (a := pdfHi 7 1) (b := 7) (by norm_num)
      calc gaussianPDFReal 0 1 7 / 7
          ≤ ((pdfHi 7 1 : ℝ) / (S : ℝ)) / 7 := by gcongr; simpa using hp
        _ = ((pdfHi 7 1 : ℝ) / 7) / (S : ℝ) := by ring
        _ ≤ (ceilDiv (pdfHi 7 1) 7 : ℝ) / (S : ℝ) := by gcongr
    have hgrid := phiBarGridSum_sound xN xD M hxD hM h7.le M (ceilDiv (pdfHi 7 1) 7) le_rfl
    have hend : ((xN * M + M * (7 * xD - xN) : ℕ) : ℝ) / ((xD * M : ℕ) : ℝ) = 7 := by
      have hnat : xN * M + M * (7 * xD - xN) = 7 * xD * M := by
        calc xN * M + M * (7 * xD - xN)
            = M * xN + (M * (7 * xD) - M * xN) := by rw [Nat.mul_sub_left_distrib, mul_comm xN M]
          _ = M * (7 * xD) := Nat.add_sub_of_le (Nat.mul_le_mul_left M h7.le)
          _ = 7 * xD * M := by ring
      rw [hnat]
      push_cast
      have h1 : (xD : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hxD.ne'
      have h2 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
      field_simp
    rw [hend] at hgrid
    exact le_trans (by gcongr) hgrid

/-! ### Two-stage group-sequential bivariate normal upper bound -/

/-- Compute a rational lower bound `(num, den)` on `(√t * z - c₂) / √(1 - t)` given integer
    bounds `stLo / S ≤ √t` and `s1tLo / S ≤ √(1 - t) ≤ s1tHi / S`, for `z = zN / zD ≥ 0`. -/
def uLoAt (stLo s1tLo s1tHi : ℕ) (c2N : ℤ) (c2D : ℕ) (zN zD : ℕ) : ℤ × ℕ :=
  let num : ℤ := (stLo : ℤ) * (zN : ℤ) * (c2D : ℤ) - c2N * (S : ℤ) * (zD : ℤ)
  let denBase : ℕ := zD * c2D
  if 0 ≤ num then (num, denBase * s1tHi) else (num, denBase * s1tLo)

lemma uLoAt_le {t : ℚ} (ht0 : 0 < t) (ht1 : t < 1) {c2 : ℚ} {zN zD : ℕ} (hzD : 0 < zD)
    (hs1tLo_pos : 0 < isqrtLo (1 - t).num.toNat (1 - t).den) :
    let stLo := isqrtLo t.num.toNat t.den
    let s1tLo := isqrtLo (1 - t).num.toNat (1 - t).den
    let s1tHi := isqrtHi (1 - t).num.toNat (1 - t).den
    let p := uLoAt stLo s1tLo s1tHi c2.num c2.den zN zD
    0 < p.2 ∧
      (p.1 : ℝ) / (p.2 : ℝ) ≤
        (Real.sqrt (t : ℝ) * ((zN : ℝ) / (zD : ℝ)) - (c2 : ℝ)) / Real.sqrt (1 - (t : ℝ)) := by
  dsimp only
  have h1t_pos : (0 : ℝ) < 1 - (t : ℝ) := by
    have : (t : ℝ) < 1 := by exact_mod_cast ht1
    linarith
  have ht_eq : (t : ℝ) = ((t.num.toNat : ℕ) : ℝ) / (t.den : ℝ) := by
    have hnn : 0 ≤ t.num := Rat.num_nonneg.2 ht0.le
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hnn).symm
  have h1t_eq : 1 - (t : ℝ) = (((1 - t).num.toNat : ℕ) : ℝ) / ((1 - t).den : ℝ) := by
    have hnn : 0 ≤ (1 - t).num := Rat.num_nonneg.2 (sub_nonneg.2 ht1.le)
    have hcast : 1 - (t : ℝ) = ((1 - t : ℚ) : ℝ) := by push_cast; rfl
    rw [hcast, Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hnn).symm
  set stLo := isqrtLo t.num.toNat t.den
  set s1tLo := isqrtLo (1 - t).num.toNat (1 - t).den
  set s1tHi := isqrtHi (1 - t).num.toNat (1 - t).den
  have hstLo : (stLo : ℝ) / (S : ℝ) ≤ Real.sqrt (t : ℝ) := by
    rw [ht_eq]; exact isqrtLo_le_sqrt t.pos
  have hs1tLo : (s1tLo : ℝ) / (S : ℝ) ≤ Real.sqrt (1 - (t : ℝ)) := by
    rw [h1t_eq]; exact isqrtLo_le_sqrt (1 - t).pos
  have hs1tHi : Real.sqrt (1 - (t : ℝ)) ≤ (s1tHi : ℝ) / (S : ℝ) := by
    rw [h1t_eq]; exact sqrt_le_isqrtHi (1 - t).pos
  have hs1tHi_pos : 0 < s1tHi := by
    by_contra h0
    have h0' : s1tHi = 0 := by omega
    rw [h0', Nat.cast_zero, zero_div] at hs1tHi
    linarith [Real.sqrt_pos.2 h1t_pos]
  set num : ℤ := (stLo : ℤ) * (zN : ℤ) * (c2.den : ℤ) - c2.num * (S : ℤ) * (zD : ℤ)
  have hnum_le : (num : ℝ) / ((S : ℝ) * (zD : ℝ) * (c2.den : ℝ)) ≤
      Real.sqrt (t : ℝ) * ((zN : ℝ) / (zD : ℝ)) - (c2 : ℝ) := by
    have h1 : (num : ℝ) / ((S : ℝ) * (zD : ℝ) * (c2.den : ℝ)) =
        ((stLo : ℝ) / (S : ℝ)) * ((zN : ℝ) / (zD : ℝ)) - (c2 : ℝ) := by
      dsimp only [num]
      rw [Rat.cast_def]
      have h1' : (S : ℝ) ≠ 0 := S_pos.ne'
      have h2' : (zD : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hzD.ne'
      have h3' : (c2.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 c2.pos.ne'
      push_cast
      field_simp
    rw [h1]
    gcongr
  unfold uLoAt
  dsimp only
  split_ifs with hnn
  · refine ⟨Nat.mul_pos (Nat.mul_pos hzD c2.pos) hs1tHi_pos, ?_⟩
    have hnum_nn : (0 : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnn
    have hden_eq : (num : ℝ) / ((zD * c2.den * s1tHi : ℕ) : ℝ) =
        ((num : ℝ) / ((S : ℝ) * (zD : ℝ) * (c2.den : ℝ))) / ((s1tHi : ℝ) / (S : ℝ)) := by
      push_cast
      have h1' : (S : ℝ) ≠ 0 := S_pos.ne'
      have h2' : (zD : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hzD.ne'
      have h3' : (c2.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 c2.pos.ne'
      have h4' : (s1tHi : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs1tHi_pos.ne'
      field_simp
    rw [hden_eq]
    calc ((num : ℝ) / ((S : ℝ) * (zD : ℝ) * (c2.den : ℝ))) / ((s1tHi : ℝ) / (S : ℝ))
        ≤ ((num : ℝ) / ((S : ℝ) * (zD : ℝ) * (c2.den : ℝ))) / Real.sqrt (1 - (t : ℝ)) := by
          apply div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 h1t_pos) hs1tHi
      _ ≤ (Real.sqrt (t : ℝ) * ((zN : ℝ) / (zD : ℝ)) - (c2 : ℝ)) / Real.sqrt (1 - (t : ℝ)) := by
          gcongr
  · refine ⟨Nat.mul_pos (Nat.mul_pos hzD c2.pos) hs1tLo_pos, ?_⟩
    push Not at hnn
    have hnum_neg : (num : ℝ) < 0 := by exact_mod_cast hnn
    have hden_eq : (num : ℝ) / ((zD * c2.den * s1tLo : ℕ) : ℝ) =
        ((num : ℝ) / ((S : ℝ) * (zD : ℝ) * (c2.den : ℝ))) / ((s1tLo : ℝ) / (S : ℝ)) := by
      push_cast
      have h1' : (S : ℝ) ≠ 0 := S_pos.ne'
      have h2' : (zD : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hzD.ne'
      have h3' : (c2.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 c2.pos.ne'
      have h4' : (s1tLo : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs1tLo_pos.ne'
      field_simp
    rw [hden_eq]
    have hs1tLo_rpos : (0 : ℝ) < (s1tLo : ℝ) / (S : ℝ) := div_pos (Nat.cast_pos.2 hs1tLo_pos) S_pos
    have hneg_div : ((num : ℝ) / ((S : ℝ) * (zD : ℝ) * (c2.den : ℝ))) / ((s1tLo : ℝ) / (S : ℝ)) ≤
        ((num : ℝ) / ((S : ℝ) * (zD : ℝ) * (c2.den : ℝ))) / Real.sqrt (1 - (t : ℝ)) := by
      have hneg_val : (num : ℝ) / ((S : ℝ) * (zD : ℝ) * (c2.den : ℝ)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum_neg.le (by positivity)
      rw [div_le_div_iff₀ hs1tLo_rpos (Real.sqrt_pos.2 h1t_pos)]
      nlinarith
    calc ((num : ℝ) / ((S : ℝ) * (zD : ℝ) * (c2.den : ℝ))) / ((s1tLo : ℝ) / (S : ℝ))
        ≤ ((num : ℝ) / ((S : ℝ) * (zD : ℝ) * (c2.den : ℝ))) / Real.sqrt (1 - (t : ℝ)) := hneg_div
      _ ≤ (Real.sqrt (t : ℝ) * ((zN : ℝ) / (zD : ℝ)) - (c2 : ℝ)) / Real.sqrt (1 - (t : ℝ)) := by
          gcongr

lemma uLoAt_mono {stLo s1tLo s1tHi : ℕ} {c2N : ℤ} {c2D zN1 zN2 zD : ℕ}
    (hzD : 0 < zD) (hc2D : 0 < c2D) (hs1tLo : 0 < s1tLo) (hs1tHi : s1tLo ≤ s1tHi)
    (hle : zN1 ≤ zN2) :
    let p1 := uLoAt stLo s1tLo s1tHi c2N c2D zN1 zD
    let p2 := uLoAt stLo s1tLo s1tHi c2N c2D zN2 zD
    p1.1 * (p2.2 : ℤ) ≤ p2.1 * (p1.2 : ℤ) := by
  unfold uLoAt
  dsimp only
  set n1 : ℤ := (stLo : ℤ) * (zN1 : ℤ) * (c2D : ℤ) - c2N * (S : ℤ) * (zD : ℤ)
  set n2 : ℤ := (stLo : ℤ) * (zN2 : ℤ) * (c2D : ℤ) - c2N * (S : ℤ) * (zD : ℤ)
  have hn : n1 ≤ n2 := by
    dsimp only [n1, n2]
    have h1 : (stLo : ℤ) * (zN1 : ℤ) ≤ (stLo : ℤ) * (zN2 : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (Int.natCast_nonneg _)
    have h2 : (stLo : ℤ) * (zN1 : ℤ) * (c2D : ℤ) ≤ (stLo : ℤ) * (zN2 : ℤ) * (c2D : ℤ) :=
      mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg _)
    linarith
  split_ifs with h1 h2 h2
  · exact mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg _)
  · exfalso; linarith
  · push_cast
    have : n1 * ((zD : ℤ) * (c2D : ℤ) * (s1tHi : ℤ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)
    have : 0 ≤ n2 * ((zD : ℤ) * (c2D : ℤ) * (s1tLo : ℤ)) :=
      mul_nonneg h2 (by positivity)
    linarith
  · exact mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg _)

/-- Number of steps of the backward sweep over `[c₁, c₁ + 3]`. -/
abbrev gsSteps : ℕ := 6000

/-- Number of grid cells in the quadrature bound on `Φ̄(c₂)`. -/
abbrev gsMainGrid : ℕ := 2048

/-- Number of grid cells in the quadrature bound on the sweep's starting tail probability. -/
abbrev gsTailGrid : ℕ := 128

/-- Fixed-point upper bound on `Φ̄(u.1 / u.2)`, trivially `S` (= 1) when `u.1 < 0`. -/
def cappedTail (u : ℤ × ℕ) (K : ℕ) : ℕ :=
  if 0 ≤ u.1 then min S (phiBarUpperPos u.1.toNat u.2 K) else S

/-- Backward sweep on `[c1, c1 + 3]` with `N` steps accumulating `f(a_k) * ∫_{a_k}^{b_k} φ(z) dz`. -/
def gsSweep (stLo s1tLo s1tHi : ℕ) (c1N c1D : ℕ) (c2N : ℤ) (c2D N : ℕ) :
    ℕ → ℤ × ℕ → ℕ → ℕ → ℕ
  | 0, _, _, total => total
  | k + 1, uPrev, fCur, total =>
    let ad := c1D * N
    let akN := c1N * N + 3 * k * c1D
    let bkN := c1N * N + 3 * (k + 1) * c1D
    let uk := uLoAt stLo s1tLo s1tHi c2N c2D akN ad
    let fNew := min S (fCur + intPhiUpper uk.1 uk.2 uPrev.1 uPrev.2)
    let dzProb := intPhiUpper (akN : ℤ) ad (bkN : ℤ) ad
    let total' := total + ceilDiv (fNew * dzProb) S
    gsSweep stLo s1tLo s1tHi c1N c1D c2N c2D N k uk fNew total'

/-- Verified fixed-point upper bound (scaled by `S`) on
    `P(Z₁ ≥ c₁ ∨ √t · Z₁ + √(1 − t) · Z₂ ≥ c₂)`.
    Returns `S` (= 1) when parameters are outside the domain `0 < t < 1, 0 < c₁, 0 < c₂`. -/
def gsUpperScaled (t c₁ c₂ : ℚ) : ℕ :=
  if h : 0 < t ∧ t < 1 ∧ 0 < c₁ ∧ 0 < c₂ then
    let stLo := isqrtLo t.num.toNat t.den
    let s1tLo := isqrtLo (1 - t).num.toNat (1 - t).den
    let s1tHi := isqrtHi (1 - t).num.toNat (1 - t).den
    if s1tLo = 0 then S
    else
      let main := phiBarUpperPos c₂.num.toNat c₂.den gsMainGrid
      let zEndN := c₁.num.toNat * gsSteps + 3 * gsSteps * c₁.den
      let zEndD := c₁.den * gsSteps
      let uEnd := uLoAt stLo s1tLo s1tHi c₂.num c₂.den zEndN zEndD
      let fEnd := cappedTail uEnd gsTailGrid
      let tailPhi := ceilDiv (pdfHi (zEndN : ℤ) zEndD * zEndD) zEndN
      let init := main + ceilDiv (fEnd * tailPhi) S
      gsSweep stLo s1tLo s1tHi c₁.num.toNat c₁.den c₂.num c₂.den gsSteps gsSteps uEnd fEnd init
  else S

/-- Verified rational upper bound on `P(Z₁ ≥ c₁ ∨ √t · Z₁ + √(1 − t) · Z₂ ≥ c₂)`. -/
def gsUpperBound (t c₁ c₂ : ℚ) : ℚ := (gsUpperScaled t c₁ c₂ : ℚ) / (S : ℚ)

lemma gaussianReal_Iio_eq_Ici_neg (u : ℝ) :
    gaussianReal 0 1 (Iio u) = gaussianReal 0 1 (Ici (-u)) := by
  have hsym : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    have h1 := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (-1 : ℝ)
    have hfun : (fun x : ℝ => (-1 : ℝ) * x) = fun x : ℝ => -x := by ext x; ring
    rw [hfun] at h1
    rw [h1]
    congr 1
    · norm_num
    · ext; norm_num
  have h1 : gaussianReal 0 1 (Ioi (-u)) = gaussianReal 0 1 (Iio u) := by
    conv_lhs => rw [← hsym, Measure.map_apply measurable_neg measurableSet_Ioi]
    congr 1; ext x; simp only [mem_preimage, mem_Ioi, mem_Iio]; exact neg_lt_neg_iff
  have hat : gaussianReal 0 1 {-u} = 0 := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
    exact measure_singleton (-u)
  rw [← h1]
  exact measure_congr (Ioi_ae_eq_Ici' hat)

/-! ### Shared helpers for the quadrature sweeps (also used by `AdaptCert.Dunnett`) -/

/-- Probability measures are bounded by `S / S`, the value returned on out-of-domain inputs. -/
lemma measure_le_ofReal_S_div {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) :
    μ s ≤ ENNReal.ofReal ((S : ℝ) / (S : ℝ)) := by
  rw [div_self S_pos.ne', ENNReal.ofReal_one]; exact prob_le_one

/-- Adding two fixed-point upper bounds. -/
lemma add_le_ofReal_nat {X Y : ℝ≥0∞} {a b : ℕ}
    (hX : X ≤ ENNReal.ofReal ((a : ℝ) / (S : ℝ))) (hY : Y ≤ ENNReal.ofReal ((b : ℝ) / (S : ℝ))) :
    X + Y ≤ ENNReal.ofReal (((a + b : ℕ) : ℝ) / (S : ℝ)) := by
  refine (add_le_add hX hY).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; push_cast; ring

/-- Product of two fixed-point upper bounds, rounded up to the grid. -/
lemma ofReal_mul_div_le_ceil (f d : ℕ) :
    ENNReal.ofReal ((f : ℝ) / (S : ℝ)) * ENNReal.ofReal ((d : ℝ) / (S : ℝ)) ≤
      ENNReal.ofReal ((ceilDiv (f * d) S : ℝ) / (S : ℝ)) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hceil := le_ceilDiv (a := f * d) (b := S) (by unfold S; norm_num)
  calc ((f : ℝ) / (S : ℝ)) * ((d : ℝ) / (S : ℝ))
      = (((f * d : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
    _ ≤ (ceilDiv (f * d) S : ℝ) / (S : ℝ) := by gcongr

/-- A set integral of `G` is at most `ceilDiv (f * d) S / S` when `G ≤ f / S` on the set and the
    set has `N(0,1)`-mass at most `d / S`. -/
lemma setLIntegral_le_ceil {s : Set ℝ} (hs : MeasurableSet s) {G : ℝ → ℝ≥0∞} {f d : ℕ}
    (hG : ∀ z ∈ s, G z ≤ ENNReal.ofReal ((f : ℝ) / (S : ℝ)))
    (hd : gaussianReal 0 1 s ≤ ENNReal.ofReal ((d : ℝ) / (S : ℝ))) :
    ∫⁻ z in s, G z ∂(gaussianReal 0 1) ≤
      ENNReal.ofReal ((ceilDiv (f * d) S : ℝ) / (S : ℝ)) :=
  calc ∫⁻ z in s, G z ∂(gaussianReal 0 1)
      ≤ ∫⁻ _ in s, ENNReal.ofReal ((f : ℝ) / (S : ℝ)) ∂(gaussianReal 0 1) :=
        setLIntegral_mono' hs hG
    _ = ENNReal.ofReal ((f : ℝ) / (S : ℝ)) * gaussianReal 0 1 s := by rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal ((f : ℝ) / (S : ℝ)) * ENNReal.ofReal ((d : ℝ) / (S : ℝ)) := by gcongr
    _ ≤ _ := ofReal_mul_div_le_ceil f d

/-- Backward step of the tail bound: if `Φ̄(b) ≤ f / S` and `Φ(a, b) ≤ m / S` then
    `Φ̄(a) ≤ min S (f + m) / S`. -/
lemma gaussianReal_Ici_le_min {a b : ℝ} (hab : a ≤ b) {m f : ℕ}
    (hseg : gaussianReal 0 1 (Ico a b) ≤ ENNReal.ofReal ((m : ℝ) / (S : ℝ)))
    (hf : gaussianReal 0 1 (Ici b) ≤ ENNReal.ofReal ((f : ℝ) / (S : ℝ))) :
    gaussianReal 0 1 (Ici a) ≤ ENNReal.ofReal (((min S (f + m) : ℕ) : ℝ) / (S : ℝ)) := by
  by_cases hmin : S ≤ f + m
  · rw [min_eq_left hmin]; exact measure_le_ofReal_S_div _ _
  · have hdisj : Disjoint (Ico a b) (Ici b) :=
      Set.disjoint_left.2 fun _ h1 h2 => not_lt.2 h2 h1.2
    rw [min_eq_right (not_le.1 hmin).le, ← Ico_union_Ici_eq_Ici hab,
      measure_union hdisj measurableSet_Ici, Nat.add_comm f m]
    exact add_le_ofReal_nat hseg hf

lemma gaussianReal_Ici_le_cappedTail {u : ℤ × ℕ} (hu : 0 < u.2) {K : ℕ} (hK : 0 < K) :
    gaussianReal 0 1 (Ici ((u.1 : ℝ) / (u.2 : ℝ))) ≤
      ENNReal.ofReal ((cappedTail u K : ℝ) / (S : ℝ)) := by
  unfold cappedTail
  split_ifs with hnn
  · by_cases hmin : S ≤ phiBarUpperPos u.1.toNat u.2 K
    · rw [min_eq_left hmin]; exact measure_le_ofReal_S_div _ _
    · rw [min_eq_right (not_le.1 hmin).le,
        show (u.1 : ℝ) = ((u.1.toNat : ℕ) : ℝ) by exact_mod_cast (Int.toNat_of_nonneg hnn).symm]
      exact gaussianReal_Ici_le_phiBarUpperPos hu hK
  · exact measure_le_ofReal_S_div _ _

lemma cappedTail_le_S (u : ℤ × ℕ) (K : ℕ) : cappedTail u K ≤ S := by
  unfold cappedTail
  split_ifs
  exacts [min_le_left _ _, le_rfl]

lemma setLIntegral_Ico_split {f : ℝ → ℝ≥0∞} {μ : Measure ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) :
    ∫⁻ x in Ico a c, f x ∂μ = ∫⁻ x in Ico a b, f x ∂μ + ∫⁻ x in Ico b c, f x ∂μ := by
  have hdisj : Disjoint (Ico a b) (Ico b c) :=
    Set.disjoint_left.2 fun _ h1 h2 => not_lt.2 h2.1 h1.2
  rw [← Ico_union_Ico_eq_Ico hab hbc, lintegral_union measurableSet_Ico hdisj]

lemma setLIntegral_Ici_split {f : ℝ → ℝ≥0∞} {μ : Measure ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ x in Ici a, f x ∂μ = ∫⁻ x in Ico a b, f x ∂μ + ∫⁻ x in Ici b, f x ∂μ := by
  have hdisj : Disjoint (Ico a b) (Ici b) :=
    Set.disjoint_left.2 fun _ h1 h2 => not_lt.2 h2 h1.2
  rw [← Ico_union_Ici_eq_Ici hab, lintegral_union measurableSet_Ici hdisj]

/-- Exact integral decomposition of the two-stage group-sequential rejection probability:
    `P(Z₁ ≥ c₁ ∨ √t Z₁ + √(1-t) Z₂ ≥ c₂) = Φ̄(c₂) + ∫⁻ z in [c₁, ∞), Φ̄((√t z - c₂)/√(1-t)) dΦ(z)`. -/
lemma gs_prob_eq_add_lintegral {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (c₁ c₂ : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1))
      {p : ℝ × ℝ | c₁ ≤ p.1 ∨ c₂ ≤ Real.sqrt t * p.1 + Real.sqrt (1 - t) * p.2} =
    gaussianReal 0 1 (Ici c₂) +
      ∫⁻ z in Ici c₁, gaussianReal 0 1 (Ici ((Real.sqrt t * z - c₂) / Real.sqrt (1 - t)))
        ∂(gaussianReal 0 1) := by
  set γ := gaussianReal 0 1
  set B : Set (ℝ × ℝ) := {p | c₂ ≤ Real.sqrt t * p.1 + Real.sqrt (1 - t) * p.2}
  set A : Set (ℝ × ℝ) := {p | c₁ ≤ p.1 ∧ Real.sqrt t * p.1 + Real.sqrt (1 - t) * p.2 < c₂}
  have hBm : MeasurableSet B :=
    measurableSet_le measurable_const
      ((measurable_fst.const_mul (Real.sqrt t)).add (measurable_snd.const_mul (Real.sqrt (1 - t))))
  have hAm : MeasurableSet A :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_lt
        ((measurable_fst.const_mul (Real.sqrt t)).add (measurable_snd.const_mul (Real.sqrt (1 - t))))
        measurable_const)
  have hunion : {p : ℝ × ℝ | c₁ ≤ p.1 ∨ c₂ ≤ Real.sqrt t * p.1 + Real.sqrt (1 - t) * p.2} =
      B ∪ A := by
    ext p; simp only [mem_ofPred_eq, mem_union, B, A]
    rcases le_or_gt c₂ (Real.sqrt t * p.1 + Real.sqrt (1 - t) * p.2) with h | h <;> tauto
  have hdisj : Disjoint B A := Set.disjoint_left.2 fun _ h1 h2 => not_lt.2 h1 h2.2
  rw [hunion, measure_union hdisj hAm]
  congr 1
  · -- (γ ⊗ γ) B = γ (Ici c₂)
    have hw : (Real.sqrt t) ^ 2 + (Real.sqrt (1 - t)) ^ 2 = 1 := by
      rw [Real.sq_sqrt ht0.le, Real.sq_sqrt (by linarith)]; ring
    have hlaw : (γ.prod γ).map (fun p : ℝ × ℝ => Real.sqrt t * p.1 + Real.sqrt (1 - t) * p.2) = γ := by
      have hcomp : (fun p : ℝ × ℝ => Real.sqrt t * p.1 + Real.sqrt (1 - t) * p.2) =
          (fun p : ℝ × ℝ => p.1 + p.2) ∘ Prod.map (Real.sqrt t * ·) (Real.sqrt (1 - t) * ·) := by
        ext p; simp
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
        gaussianReal_map_const_mul, gaussianReal_map_const_mul]
      have := gaussianReal_conv_gaussianReal (m₁ := Real.sqrt t * 0) (m₂ := Real.sqrt (1 - t) * 0)
        (v₁ := NNReal.mk ((Real.sqrt t) ^ 2) (sq_nonneg _) * 1)
        (v₂ := NNReal.mk ((Real.sqrt (1 - t)) ^ 2) (sq_nonneg _) * 1)
      rw [Measure.conv] at this
      rw [this]
      congr 1
      · simp
      · ext; simp [hw]
    have hm : Measurable (fun p : ℝ × ℝ => Real.sqrt t * p.1 + Real.sqrt (1 - t) * p.2) :=
      (measurable_fst.const_mul _).add (measurable_snd.const_mul _)
    conv_rhs => rw [← hlaw, Measure.map_apply hm measurableSet_Ici]
    rfl
  · -- (γ ⊗ γ) A = ∫⁻ z in Ici c₁, γ (Ici ((√t z - c₂)/√(1-t))) dγ(z)
    rw [Measure.prod_apply hAm, ← lintegral_indicator measurableSet_Ici]
    congr 1
    ext z
    have hs1t : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.2 (by linarith)
    by_cases hz : c₁ ≤ z
    · rw [indicator_of_mem hz]
      have hsec : Prod.mk z ⁻¹' A = Iio ((c₂ - Real.sqrt t * z) / Real.sqrt (1 - t)) := by
        ext y
        simp only [mem_preimage, mem_setOf_eq, mem_Iio, A, hz, true_and]
        rw [lt_div_iff₀ hs1t]
        constructor <;> intro h <;> linarith
      rw [hsec, gaussianReal_Iio_eq_Ici_neg]
      congr 2; ring
    · rw [indicator_of_notMem hz]
      have hsec : Prod.mk z ⁻¹' A = ∅ := by
        ext y; simp [A, hz]
      rw [hsec, measure_empty]

lemma gsSweep_sound {t c₁ c₂ : ℚ} (ht0 : 0 < t) (ht1 : t < 1) (hc₁ : 0 < c₁)
    (hs1tLo_pos : 0 < isqrtLo (1 - t).num.toNat (1 - t).den)
    {N : ℕ} (hN : 0 < N) :
    let stLo := isqrtLo t.num.toNat t.den
    let s1tLo := isqrtLo (1 - t).num.toNat (1 - t).den
    let s1tHi := isqrtHi (1 - t).num.toNat (1 - t).den
    ∀ (k : ℕ) (uPrev : ℤ × ℕ) (fCur total : ℕ),
      k ≤ N →
      uPrev = uLoAt stLo s1tLo s1tHi c₂.num c₂.den
        (c₁.num.toNat * N + 3 * k * c₁.den) (c₁.den * N) →
      gaussianReal 0 1 (Ici ((uPrev.1 : ℝ) / (uPrev.2 : ℝ))) ≤
        ENNReal.ofReal ((fCur : ℝ) / (S : ℝ)) →
      (∫⁻ z in Ico (c₁ : ℝ)
          (((c₁.num.toNat * N + 3 * k * c₁.den : ℕ) : ℝ) / ((c₁.den * N : ℕ) : ℝ)),
          gaussianReal 0 1 (Ici ((Real.sqrt (t : ℝ) * z - (c₂ : ℝ)) / Real.sqrt (1 - (t : ℝ))))
          ∂(gaussianReal 0 1)) +
        ENNReal.ofReal ((total : ℝ) / (S : ℝ)) ≤
      ENNReal.ofReal ((gsSweep stLo s1tLo s1tHi c₁.num.toNat c₁.den c₂.num c₂.den N k uPrev fCur total : ℝ) / (S : ℝ)) := by
  dsimp only
  set stLo := isqrtLo t.num.toNat t.den
  set s1tLo := isqrtLo (1 - t).num.toNat (1 - t).den
  set s1tHi := isqrtHi (1 - t).num.toNat (1 - t).den
  have hs1tLo_le_Hi : s1tLo ≤ s1tHi := by
    have h1 : (s1tLo : ℝ) / (S : ℝ) ≤ (s1tHi : ℝ) / (S : ℝ) :=
      le_trans (isqrtLo_le_sqrt (1 - t).pos) (sqrt_le_isqrtHi (1 - t).pos)
    have h2 : (s1tLo : ℝ) ≤ (s1tHi : ℝ) := (div_le_div_iff_of_pos_right S_pos).1 h1
    exact_mod_cast h2
  have hc1_eq := ratCast_eq_toNat_div hc₁.le
  set G : ℝ → ℝ≥0∞ := fun z =>
    gaussianReal 0 1 (Ici ((Real.sqrt (t : ℝ) * z - (c₂ : ℝ)) / Real.sqrt (1 - (t : ℝ))))
  intro k
  induction k with
  | zero =>
    intro uPrev fCur total _ _ _
    unfold gsSweep
    have heq : ((c₁.num.toNat * N + 3 * 0 * c₁.den : ℕ) : ℝ) / ((c₁.den * N : ℕ) : ℝ) = (c₁ : ℝ) := by
      rw [hc1_eq]; push_cast
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      field_simp; ring
    rw [heq, Ico_self, Measure.restrict_empty, lintegral_zero_measure, zero_add]
  | succ k ih =>
    intro uPrev fCur total hk huPrev hfCur
    unfold gsSweep
    dsimp only
    set ad := c₁.den * N
    set akN := c₁.num.toNat * N + 3 * k * c₁.den
    set bkN := c₁.num.toNat * N + 3 * (k + 1) * c₁.den
    set uk := uLoAt stLo s1tLo s1tHi c₂.num c₂.den akN ad
    set fNew := min S (fCur + intPhiUpper uk.1 uk.2 uPrev.1 uPrev.2)
    set dzProb := intPhiUpper (akN : ℤ) ad (bkN : ℤ) ad
    have had_pos : 0 < ad := Nat.mul_pos c₁.pos hN
    set ptK : ℝ := (akN : ℝ) / (ad : ℝ)
    set ptK1 : ℝ := (bkN : ℝ) / (ad : ℝ)
    have hle1 : (c₁ : ℝ) ≤ ptK := by
      rw [hc1_eq, div_le_div_iff₀ (Nat.cast_pos.2 c₁.pos) (Nat.cast_pos.2 had_pos)]
      have : c₁.num.toNat * ad ≤ akN * c₁.den := by
        calc c₁.num.toNat * ad = c₁.num.toNat * N * c₁.den := by dsimp only [ad]; ring
          _ ≤ akN * c₁.den := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      exact_mod_cast this
    have hle2 : ptK ≤ ptK1 := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have : akN ≤ bkN := by dsimp only [akN, bkN]; nlinarith
      exact_mod_cast this
    have huk := uLoAt_le ht0 ht1 (c2 := c₂) (zN := akN) had_pos hs1tLo_pos
    have huPrev_pos : 0 < uPrev.2 := by
      rw [huPrev]
      exact (uLoAt_le ht0 ht1 (c2 := c₂) (zN := bkN) had_pos hs1tLo_pos).1
    have huk_le_prev : uk.1 * (uPrev.2 : ℤ) ≤ uPrev.1 * (uk.2 : ℤ) := by
      rw [huPrev]
      exact uLoAt_mono had_pos c₂.pos hs1tLo_pos hs1tLo_le_Hi (by dsimp only [akN, bkN]; nlinarith)
    have hu_le : (uk.1 : ℝ) / (uk.2 : ℝ) ≤ (uPrev.1 : ℝ) / (uPrev.2 : ℝ) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.2 huk.1) (Nat.cast_pos.2 huPrev_pos)]
      exact_mod_cast huk_le_prev
    have hfNew : gaussianReal 0 1 (Ici ((uk.1 : ℝ) / (uk.2 : ℝ))) ≤
        ENNReal.ofReal ((fNew : ℝ) / (S : ℝ)) := by
      refine gaussianReal_Ici_le_min hu_le ?_ hfCur
      rw [gaussianReal_Ico_eq_integral hu_le]
      exact ENNReal.ofReal_le_ofReal
        (integral_gaussianPDFReal_le_intPhiUpper uk.1 huk.1 uPrev.1 huPrev_pos huk_le_prev)
    -- The integral over `[ptK, ptK1)` is at most `ceilDiv (fNew * dzProb) S / S`.
    have hseg_int : (∫⁻ z in Ico ptK ptK1, G z ∂(gaussianReal 0 1)) ≤
        ENNReal.ofReal ((ceilDiv (fNew * dzProb) S : ℝ) / (S : ℝ)) := by
      refine setLIntegral_le_ceil measurableSet_Ico (fun z hz => ?_) ?_
      · have harg : (uk.1 : ℝ) / (uk.2 : ℝ) ≤
            (Real.sqrt (t : ℝ) * z - (c₂ : ℝ)) / Real.sqrt (1 - (t : ℝ)) :=
          huk.2.trans (div_le_div_of_nonneg_right
            (by linarith [mul_le_mul_of_nonneg_left hz.1 (Real.sqrt_nonneg (t : ℝ))])
            (Real.sqrt_nonneg _))
        exact le_trans (measure_mono (Ici_subset_Ici.2 harg)) hfNew
      · rw [gaussianReal_Ico_eq_integral hle2]
        refine ENNReal.ofReal_le_ofReal ?_
        have := integral_gaussianPDFReal_le_intPhiUpper (akN : ℤ) had_pos (bkN : ℤ) had_pos
          (by exact_mod_cast Nat.mul_le_mul_right ad (show akN ≤ bkN by dsimp only [akN, bkN]; nlinarith))
        simpa [ptK, ptK1, dzProb] using this
    rw [setLIntegral_Ico_split hle1 hle2, add_assoc]
    calc _ ≤ (∫⁻ z in Ico (c₁ : ℝ) ptK, G z ∂(gaussianReal 0 1)) +
          ENNReal.ofReal (((total + ceilDiv (fNew * dzProb) S : ℕ) : ℝ) / (S : ℝ)) := by
          gcongr
          rw [Nat.add_comm total]
          exact add_le_ofReal_nat hseg_int le_rfl
      _ ≤ _ := ih uk fNew (total + ceilDiv (fNew * dzProb) S) (by omega) rfl hfNew

/-- **Soundness of `gsUpperBound` on `N(0,1) ⊗ N(0,1)`.** -/
theorem gs_prob_le_gsUpperBound (t c₁ c₂ : ℚ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1))
      {p : ℝ × ℝ | (c₁ : ℝ) ≤ p.1 ∨
        (c₂ : ℝ) ≤ Real.sqrt (t : ℝ) * p.1 + Real.sqrt (1 - (t : ℝ)) * p.2} ≤
    ENNReal.ofReal (gsUpperBound t c₁ c₂ : ℝ) := by
  unfold gsUpperBound gsUpperScaled
  by_cases h : 0 < t ∧ t < 1 ∧ 0 < c₁ ∧ 0 < c₂
  · rw [dif_pos h]
    obtain ⟨ht0, ht1, hc₁, hc₂⟩ := h
    set stLo := isqrtLo t.num.toNat t.den
    set s1tLo := isqrtLo (1 - t).num.toNat (1 - t).den
    set s1tHi := isqrtHi (1 - t).num.toNat (1 - t).den
    by_cases hs0 : s1tLo = 0
    · rw [if_pos hs0]
      push_cast
      exact measure_le_ofReal_S_div _ _
    · rw [if_neg hs0]
      have hs1tLo_pos : 0 < s1tLo := Nat.pos_of_ne_zero hs0
      have ht0r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht0
      have ht1r : (t : ℝ) < 1 := by exact_mod_cast ht1
      rw [gs_prob_eq_add_lintegral ht0r ht1r (c₁ : ℝ) (c₂ : ℝ)]
      set zEndN := c₁.num.toNat * gsSteps + 3 * gsSteps * c₁.den
      set zEndD := c₁.den * gsSteps
      set zEnd : ℝ := (zEndN : ℝ) / (zEndD : ℝ)
      have hzEndD_pos : 0 < zEndD := Nat.mul_pos c₁.pos (by norm_num [gsSteps])
      have hc1_eq := ratCast_eq_toNat_div hc₁.le
      have hc2_eq := ratCast_eq_toNat_div hc₂.le
      have hzEnd_eq : zEnd = (c₁ : ℝ) + 3 := by
        dsimp only [zEnd, zEndN, zEndD, gsSteps]
        rw [hc1_eq]; push_cast
        have : (c₁.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 c₁.pos.ne'
        field_simp; ring
      have hle_end : (c₁ : ℝ) ≤ zEnd := by linarith
      rw [setLIntegral_Ici_split hle_end]
      -- 1. Main term Φ̄(c₂) ≤ main / S
      set main := phiBarUpperPos c₂.num.toNat c₂.den gsMainGrid
      have hmain : gaussianReal 0 1 (Ici (c₂ : ℝ)) ≤ ENNReal.ofReal ((main : ℝ) / (S : ℝ)) := by
        rw [hc2_eq]; exact gaussianReal_Ici_le_phiBarUpperPos c₂.pos (by norm_num [gsMainGrid])
      -- 2. Tail [zEnd, ∞)
      set uEnd := uLoAt stLo s1tLo s1tHi c₂.num c₂.den zEndN zEndD
      set fEnd := cappedTail uEnd gsTailGrid
      set tailPhi := ceilDiv (pdfHi (zEndN : ℤ) zEndD * zEndD) zEndN
      have huEnd := uLoAt_le ht0 ht1 (c2 := c₂) (zN := zEndN) hzEndD_pos hs1tLo_pos
      have hfEnd := gaussianReal_Ici_le_cappedTail huEnd.1 (K := gsTailGrid) (by norm_num [gsTailGrid])
      have htail_int : (∫⁻ z in Ici zEnd,
          gaussianReal 0 1 (Ici ((Real.sqrt (t : ℝ) * z - (c₂ : ℝ)) / Real.sqrt (1 - (t : ℝ))))
          ∂(gaussianReal 0 1)) ≤
          ENNReal.ofReal ((ceilDiv (fEnd * tailPhi) S : ℝ) / (S : ℝ)) := by
        have hzEnd_pos : 0 < zEnd := by
          have : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast hc₁
          linarith
        have hzEndN_pos : 0 < zEndN :=
          Nat.add_pos_right _ (Nat.mul_pos (by norm_num [gsSteps]) c₁.pos)
        have htail_phi : gaussianReal 0 1 (Ici zEnd) ≤
            ENNReal.ofReal ((tailPhi : ℝ) / (S : ℝ)) := by
          refine le_trans (gaussianReal_Ici_le_mills hzEnd_pos) (ENNReal.ofReal_le_ofReal ?_)
          have hp : gaussianPDFReal 0 1 zEnd ≤ (pdfHi (zEndN : ℤ) zEndD : ℝ) / (S : ℝ) := by
            have := gaussianPDFReal_le_pdfHi (zEndN : ℤ) hzEndD_pos
            simpa [zEnd] using this
          have hceil := le_ceilDiv (a := pdfHi (zEndN : ℤ) zEndD * zEndD) hzEndN_pos
          calc gaussianPDFReal 0 1 zEnd / zEnd
              ≤ ((pdfHi (zEndN : ℤ) zEndD : ℝ) / (S : ℝ)) / zEnd :=
                div_le_div_of_nonneg_right hp hzEnd_pos.le
            _ = (((pdfHi (zEndN : ℤ) zEndD * zEndD : ℕ) : ℝ) / (zEndN : ℝ)) / (S : ℝ) := by
                dsimp only [zEnd]; push_cast
                have h1 : (zEndN : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hzEndN_pos.ne'
                have h2 : (zEndD : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hzEndD_pos.ne'
                field_simp
            _ ≤ (tailPhi : ℝ) / (S : ℝ) := by dsimp only [tailPhi]; gcongr
        refine setLIntegral_le_ceil measurableSet_Ici (fun z hz => ?_) htail_phi
        have harg : (uEnd.1 : ℝ) / (uEnd.2 : ℝ) ≤
            (Real.sqrt (t : ℝ) * z - (c₂ : ℝ)) / Real.sqrt (1 - (t : ℝ)) :=
          huEnd.2.trans (div_le_div_of_nonneg_right
            (by linarith [mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg (t : ℝ))])
            (Real.sqrt_nonneg _))
        exact le_trans (measure_mono (Ici_subset_Ici.2 harg)) hfEnd
      -- 3. Combine with gsSweep_sound
      have hsweep := gsSweep_sound ht0 ht1 hc₁ hs1tLo_pos (N := gsSteps) (by norm_num [gsSteps])
        gsSteps uEnd fEnd (main + ceilDiv (fEnd * tailPhi) S) le_rfl rfl hfEnd
      dsimp only
      push_cast
      set G : ℝ → ℝ≥0∞ := fun z =>
        gaussianReal 0 1 (Ici ((Real.sqrt (t : ℝ) * z - (c₂ : ℝ)) / Real.sqrt (1 - (t : ℝ))))
      calc gaussianReal 0 1 (Ici (c₂ : ℝ)) +
              ((∫⁻ z in Ico (c₁ : ℝ) zEnd, G z ∂(gaussianReal 0 1)) +
                (∫⁻ z in Ici zEnd, G z ∂(gaussianReal 0 1)))
          = (∫⁻ z in Ico (c₁ : ℝ) zEnd, G z ∂(gaussianReal 0 1)) +
              (gaussianReal 0 1 (Ici (c₂ : ℝ)) + (∫⁻ z in Ici zEnd, G z ∂(gaussianReal 0 1))) := by ac_rfl
        _ ≤ (∫⁻ z in Ico (c₁ : ℝ) zEnd, G z ∂(gaussianReal 0 1)) +
              ENNReal.ofReal (((main + ceilDiv (fEnd * tailPhi) S : ℕ) : ℝ) / (S : ℝ)) := by
            gcongr
            exact add_le_ofReal_nat hmain htail_int
        _ ≤ _ := hsweep
  · rw [dif_neg h]
    push_cast
    exact measure_le_ofReal_S_div _ _

end GroupSeq

/-- **Two-stage group-sequential inverse-normal Type I error control under arbitrary adaptation.**
    If `Z₁ ~ N(0,1)` and `Z₂ | ω₁ ~ N(0,1)` for every stage-1 outcome `ω₁`, and the verified
    rational upper bound `GroupSeq.gsUpperBound t c₁ c₂ ≤ α`, then rejecting at the interim when
    `Z₁ ≥ c₁` or at the final analysis when `√t · Z₁ + √(1 − t) · Z₂ ≥ c₂` controls the
    unconditional Type I error at `α`. -/
theorem invNormal_gs_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {κ : Kernel Ω₁ Ω₂} [IsMarkovKernel κ]
    {Z₁ : Ω₁ → ℝ} (hZ₁m : Measurable Z₁) (hZ₁ : μ₁.map Z₁ = gaussianReal 0 1)
    {Z₂ : Ω₁ → Ω₂ → ℝ} (hZ₂m : Measurable (fun ω : Ω₁ × Ω₂ => Z₂ ω.1 ω.2))
    (hZ₂ : ∀ ω₁, (κ ω₁).map (Z₂ ω₁) = gaussianReal 0 1)
    {t c₁ c₂ α : ℚ} (hbound : GroupSeq.gsUpperBound t c₁ c₂ ≤ α) :
    (μ₁ ⊗ₘ κ) {ω : Ω₁ × Ω₂ | (c₁ : ℝ) ≤ Z₁ ω.1 ∨
      (c₂ : ℝ) ≤ Real.sqrt (t : ℝ) * Z₁ ω.1 + Real.sqrt (1 - (t : ℝ)) * Z₂ ω.1 ω.2} ≤
    ENNReal.ofReal (α : ℝ) := by
  have hpair := jointLaw_eq_prod hZ₁m hZ₁ hZ₂m hZ₂
  have hm : Measurable (fun ω : Ω₁ × Ω₂ => (Z₁ ω.1, Z₂ ω.1 ω.2)) :=
    (hZ₁m.comp measurable_fst).prodMk hZ₂m
  set E : Set (ℝ × ℝ) := {p | (c₁ : ℝ) ≤ p.1 ∨
    (c₂ : ℝ) ≤ Real.sqrt (t : ℝ) * p.1 + Real.sqrt (1 - (t : ℝ)) * p.2}
  have hEm : MeasurableSet E :=
    (measurableSet_le measurable_const measurable_fst).union
      (measurableSet_le measurable_const
        ((measurable_fst.const_mul (Real.sqrt (t : ℝ))).add
          (measurable_snd.const_mul (Real.sqrt (1 - (t : ℝ))))))
  have hpre : (μ₁ ⊗ₘ κ) {ω : Ω₁ × Ω₂ | (c₁ : ℝ) ≤ Z₁ ω.1 ∨
      (c₂ : ℝ) ≤ Real.sqrt (t : ℝ) * Z₁ ω.1 + Real.sqrt (1 - (t : ℝ)) * Z₂ ω.1 ω.2} =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) E := by
    rw [← hpair, Measure.map_apply hm hEm]; rfl
  rw [hpre]
  refine le_trans (GroupSeq.gs_prob_le_gsUpperBound t c₁ c₂) (ENNReal.ofReal_le_ofReal ?_)
  exact_mod_cast hbound

end AdaptCert

