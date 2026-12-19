import AdaptCert.GroupSeq
import AdaptCert.AdaptiveClosure

/-!
# AdaptCert.Dunnett

Machine-checked **Dunnett (1955) intersection test** under equicorrelated joint normality, with a
verified rational upper bound `dunnettUpperBound k ρ d` and strong FWER control for closed Dunnett
testing.

## Model
Under an equicorrelated Gaussian joint null with correlation `0 < ρ < 1` (e.g. `ρ = 1/2` for equal
allocation of `k` active arms vs. a shared control), the `k` null z-statistics `Z j` (`j ∈ J`)
satisfy the latent-factor identity: conditionally on a common `N(0,1)` control factor `W = w`,
the `Z j` are independent with `P(Z j ≥ d | W = w) = Φ̄((d − √ρ · w) / √(1 − ρ))`.
Hence
  `P(∃ j ∈ J, Z j ≥ d) = ∫ (1 − (1 − Φ̄((d − √ρ · w) / √(1 − ρ))) ^ |J|) dΦ(w)`.

## Main theorems
* `dunnett_integral_le_upper`: the equicorrelated Dunnett integral is at most
  `ENNReal.ofReal (dunnettUpperBound k ρ d)`.
* `adaptive_dunnett_closed_fwer_le`: closed testing with equicorrelated Dunnett local tests
  controls strong FWER at `α` when every nonempty intersection size `k` has a critical value `d`
  with `dunnettUpperBound k ρ d ≤ α`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace AdaptCert

namespace Dunnett

open GroupSeq

/-- Fixed-point lower bound on `(q / S)^k` scaled by `S`, for `0 ≤ q ≤ S`. -/
def powLoScaled (q : ℕ) : ℕ → ℕ
  | 0 => S
  | k + 1 => (powLoScaled q k * q) / S

lemma powLoScaled_le (q : ℕ) (hq : q ≤ S) :
    ∀ k : ℕ, (powLoScaled q k : ℝ) / (S : ℝ) ≤ ((q : ℝ) / (S : ℝ)) ^ k := by
  intro k
  induction k with
  | zero => simp [powLoScaled, div_self S_pos.ne']
  | succ k ih =>
    unfold powLoScaled
    have hdiv : ((powLoScaled q k * q / S : ℕ) : ℝ) ≤
        ((powLoScaled q k * q : ℕ) : ℝ) / (S : ℝ) := by
      rw [le_div_iff₀ S_pos]
      exact_mod_cast Nat.div_mul_le_self (powLoScaled q k * q) S
    calc ((powLoScaled q k * q / S : ℕ) : ℝ) / (S : ℝ)
        ≤ (((powLoScaled q k * q : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) :=
          div_le_div_of_nonneg_right hdiv S_pos.le
      _ = ((powLoScaled q k : ℝ) / (S : ℝ)) * ((q : ℝ) / (S : ℝ)) := by push_cast; ring
      _ ≤ ((q : ℝ) / (S : ℝ)) ^ k * ((q : ℝ) / (S : ℝ)) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = ((q : ℝ) / (S : ℝ)) ^ (k + 1) := by rw [pow_succ]

lemma powLoScaled_le_S (q : ℕ) (hq : q ≤ S) : ∀ k : ℕ, powLoScaled q k ≤ S := by
  intro k
  have h1 := powLoScaled_le q hq k
  have hq1 : (q : ℝ) / (S : ℝ) ≤ 1 := (div_le_one S_pos).2 (by exact_mod_cast hq)
  have hpow : ((q : ℝ) / (S : ℝ)) ^ k ≤ 1 := pow_le_one₀ (by positivity) hq1
  have hle : (powLoScaled q k : ℝ) / (S : ℝ) ≤ 1 := le_trans h1 hpow
  have hle' : (powLoScaled q k : ℝ) ≤ (S : ℝ) := (div_le_one S_pos).1 hle
  exact_mod_cast hle'

/-- Fixed-point upper bound on `1 - (1 - p / S)^k` scaled by `S`, for `p ≤ S`. -/
def oneSubPowHi (p k : ℕ) : ℕ := S - powLoScaled (S - p) k

lemma one_sub_pow_le_oneSubPowHi {p : ℝ} {pHi k : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpHi : p ≤ (pHi : ℝ) / (S : ℝ)) (hS : pHi ≤ S) :
    1 - (1 - p) ^ k ≤ (oneSubPowHi pHi k : ℝ) / (S : ℝ) := by
  have hq_le : (S - pHi : ℝ) / (S : ℝ) ≤ 1 - p := by
    have h1 : (S - pHi : ℝ) / (S : ℝ) = 1 - (pHi : ℝ) / (S : ℝ) := by
      rw [sub_div, div_self S_pos.ne']
    linarith
  have hq_cast : ((S - pHi : ℕ) : ℝ) = (S : ℝ) - (pHi : ℝ) := Nat.cast_sub hS
  have hpow : (powLoScaled (S - pHi) k : ℝ) / (S : ℝ) ≤ (1 - p) ^ k := by
    refine le_trans (powLoScaled_le (S - pHi) (Nat.sub_le S pHi) k) ?_
    rw [hq_cast]
    exact pow_le_pow_left₀ (by rw [← hq_cast]; positivity) hq_le k
  unfold oneSubPowHi
  have hsub := powLoScaled_le_S (S - pHi) (Nat.sub_le S pHi) k
  have hsub_cast : ((S - powLoScaled (S - pHi) k : ℕ) : ℝ) = (S : ℝ) - (powLoScaled (S - pHi) k : ℝ) :=
    Nat.cast_sub hsub
  rw [hsub_cast, sub_div, div_self S_pos.ne']
  linarith

/-- Rational lower bound `(num, den)` on `(d - √ρ * w) / √(1 - ρ)` for signed `w = wN / wD`,
    given `srLo / S ≤ √ρ ≤ srHi / S` and `s1rLo / S ≤ √(1 - ρ) ≤ s1rHi / S`. -/
def vLoAt (srLo srHi s1rLo s1rHi : ℕ) (dN : ℤ) (dD : ℕ) (wN : ℤ) (wD : ℕ) : ℤ × ℕ :=
  let sr : ℤ := if 0 ≤ wN then (srHi : ℤ) else (srLo : ℤ)
  let num : ℤ := dN * (S : ℤ) * (wD : ℤ) - sr * wN * (dD : ℤ)
  let denBase : ℕ := wD * dD
  if 0 ≤ num then (num, denBase * s1rHi) else (num, denBase * s1rLo)

lemma vLoAt_le {ρ d : ℚ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {wN : ℤ} {wD : ℕ} (hwD : 0 < wD)
    (hs1rLo_pos : 0 < isqrtLo (1 - ρ).num.toNat (1 - ρ).den) :
    let srLo := isqrtLo ρ.num.toNat ρ.den
    let srHi := isqrtHi ρ.num.toNat ρ.den
    let s1rLo := isqrtLo (1 - ρ).num.toNat (1 - ρ).den
    let s1rHi := isqrtHi (1 - ρ).num.toNat (1 - ρ).den
    let p := vLoAt srLo srHi s1rLo s1rHi d.num d.den wN wD
    0 < p.2 ∧
      (p.1 : ℝ) / (p.2 : ℝ) ≤
        ((d : ℝ) - Real.sqrt (ρ : ℝ) * ((wN : ℝ) / (wD : ℝ))) / Real.sqrt (1 - (ρ : ℝ)) := by
  dsimp only
  have h1r_pos : (0 : ℝ) < 1 - (ρ : ℝ) := by
    have : (ρ : ℝ) < 1 := by exact_mod_cast hρ1
    linarith
  have hρ_eq := ratCast_eq_toNat_div hρ0.le
  have h1r_eq : 1 - (ρ : ℝ) = (((1 - ρ).num.toNat : ℕ) : ℝ) / ((1 - ρ).den : ℝ) := by
    rw [show 1 - (ρ : ℝ) = ((1 - ρ : ℚ) : ℝ) by push_cast; rfl]
    exact ratCast_eq_toNat_div (sub_nonneg.2 hρ1.le)
  set srLo := isqrtLo ρ.num.toNat ρ.den
  set srHi := isqrtHi ρ.num.toNat ρ.den
  set s1rLo := isqrtLo (1 - ρ).num.toNat (1 - ρ).den
  set s1rHi := isqrtHi (1 - ρ).num.toNat (1 - ρ).den
  have hsrLo : (srLo : ℝ) / (S : ℝ) ≤ Real.sqrt (ρ : ℝ) := by
    rw [hρ_eq]; exact isqrtLo_le_sqrt ρ.pos
  have hsrHi : Real.sqrt (ρ : ℝ) ≤ (srHi : ℝ) / (S : ℝ) := by
    rw [hρ_eq]; exact sqrt_le_isqrtHi ρ.pos
  have hs1rLo : (s1rLo : ℝ) / (S : ℝ) ≤ Real.sqrt (1 - (ρ : ℝ)) := by
    rw [h1r_eq]; exact isqrtLo_le_sqrt (1 - ρ).pos
  have hs1rHi : Real.sqrt (1 - (ρ : ℝ)) ≤ (s1rHi : ℝ) / (S : ℝ) := by
    rw [h1r_eq]; exact sqrt_le_isqrtHi (1 - ρ).pos
  have hs1rHi_pos : 0 < s1rHi := by
    by_contra h0
    have h0' : s1rHi = 0 := by omega
    rw [h0', Nat.cast_zero, zero_div] at hs1rHi
    linarith [Real.sqrt_pos.2 h1r_pos]
  set sr : ℤ := if 0 ≤ wN then (srHi : ℤ) else (srLo : ℤ)
  set num : ℤ := d.num * (S : ℤ) * (wD : ℤ) - sr * wN * (d.den : ℤ)
  have hprod : Real.sqrt (ρ : ℝ) * ((wN : ℝ) / (wD : ℝ)) ≤ ((sr : ℝ) / (S : ℝ)) * ((wN : ℝ) / (wD : ℝ)) := by
    dsimp only [sr]
    split_ifs with hw
    · have : (0 : ℝ) ≤ (wN : ℝ) / (wD : ℝ) := div_nonneg (by exact_mod_cast hw) (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right hsrHi this
    · push Not at hw
      have : (wN : ℝ) / (wD : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hw.le) (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonpos_right hsrLo this
  have hnum_le : (num : ℝ) / ((S : ℝ) * (wD : ℝ) * (d.den : ℝ)) ≤
      (d : ℝ) - Real.sqrt (ρ : ℝ) * ((wN : ℝ) / (wD : ℝ)) := by
    have h1 : (num : ℝ) / ((S : ℝ) * (wD : ℝ) * (d.den : ℝ)) =
        (d : ℝ) - ((sr : ℝ) / (S : ℝ)) * ((wN : ℝ) / (wD : ℝ)) := by
      dsimp only [num]
      rw [Rat.cast_def]
      have h1' : (S : ℝ) ≠ 0 := S_pos.ne'
      have h2' : (wD : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hwD.ne'
      have h3' : (d.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 d.pos.ne'
      push_cast
      field_simp
    rw [h1]; linarith
  have hveq : vLoAt srLo srHi s1rLo s1rHi d.num d.den wN wD =
      if 0 ≤ num then (num, wD * d.den * s1rHi) else (num, wD * d.den * s1rLo) := rfl
  rw [hveq]
  by_cases hnn : 0 ≤ num
  · rw [if_pos hnn]
    refine ⟨Nat.mul_pos (Nat.mul_pos hwD d.pos) hs1rHi_pos, ?_⟩
    have hnum_nn : (0 : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnn
    have hden_eq : (num : ℝ) / ((wD * d.den * s1rHi : ℕ) : ℝ) =
        ((num : ℝ) / ((S : ℝ) * (wD : ℝ) * (d.den : ℝ))) / ((s1rHi : ℝ) / (S : ℝ)) := by
      push_cast
      have h1' : (S : ℝ) ≠ 0 := S_pos.ne'
      have h2' : (wD : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hwD.ne'
      have h3' : (d.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 d.pos.ne'
      have h4' : (s1rHi : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs1rHi_pos.ne'
      field_simp
    rw [hden_eq]
    calc ((num : ℝ) / ((S : ℝ) * (wD : ℝ) * (d.den : ℝ))) / ((s1rHi : ℝ) / (S : ℝ))
        ≤ ((num : ℝ) / ((S : ℝ) * (wD : ℝ) * (d.den : ℝ))) / Real.sqrt (1 - (ρ : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 h1r_pos) hs1rHi
      _ ≤ ((d : ℝ) - Real.sqrt (ρ : ℝ) * ((wN : ℝ) / (wD : ℝ))) / Real.sqrt (1 - (ρ : ℝ)) := by gcongr
  · rw [if_neg hnn]
    refine ⟨Nat.mul_pos (Nat.mul_pos hwD d.pos) hs1rLo_pos, ?_⟩
    push Not at hnn
    have hnum_neg : (num : ℝ) < 0 := by exact_mod_cast hnn
    have hden_eq : (num : ℝ) / ((wD * d.den * s1rLo : ℕ) : ℝ) =
        ((num : ℝ) / ((S : ℝ) * (wD : ℝ) * (d.den : ℝ))) / ((s1rLo : ℝ) / (S : ℝ)) := by
      push_cast
      have h1' : (S : ℝ) ≠ 0 := S_pos.ne'
      have h2' : (wD : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hwD.ne'
      have h3' : (d.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 d.pos.ne'
      have h4' : (s1rLo : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs1rLo_pos.ne'
      field_simp
    rw [hden_eq]
    have hs1rLo_rpos : (0 : ℝ) < (s1rLo : ℝ) / (S : ℝ) := div_pos (Nat.cast_pos.2 hs1rLo_pos) S_pos
    have hneg_div : ((num : ℝ) / ((S : ℝ) * (wD : ℝ) * (d.den : ℝ))) / ((s1rLo : ℝ) / (S : ℝ)) ≤
        ((num : ℝ) / ((S : ℝ) * (wD : ℝ) * (d.den : ℝ))) / Real.sqrt (1 - (ρ : ℝ)) := by
      have hneg_val : (num : ℝ) / ((S : ℝ) * (wD : ℝ) * (d.den : ℝ)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum_neg.le (by positivity)
      rw [div_le_div_iff₀ hs1rLo_rpos (Real.sqrt_pos.2 h1r_pos)]
      nlinarith
    calc ((num : ℝ) / ((S : ℝ) * (wD : ℝ) * (d.den : ℝ))) / ((s1rLo : ℝ) / (S : ℝ))
        ≤ ((num : ℝ) / ((S : ℝ) * (wD : ℝ) * (d.den : ℝ))) / Real.sqrt (1 - (ρ : ℝ)) := hneg_div
      _ ≤ ((d : ℝ) - Real.sqrt (ρ : ℝ) * ((wN : ℝ) / (wD : ℝ))) / Real.sqrt (1 - (ρ : ℝ)) := by gcongr

lemma vLoAt_anti {srLo srHi s1rLo s1rHi : ℕ} {dN : ℤ} {dD wD : ℕ} {wN1 wN2 : ℤ}
    (hwD : 0 < wD) (hdD : 0 < dD) (hsr : srLo ≤ srHi) (hs1rLo : 0 < s1rLo) (hs1r : s1rLo ≤ s1rHi)
    (hle : wN1 ≤ wN2) :
    let p1 := vLoAt srLo srHi s1rLo s1rHi dN dD wN1 wD
    let p2 := vLoAt srLo srHi s1rLo s1rHi dN dD wN2 wD
    p2.1 * (p1.2 : ℤ) ≤ p1.1 * (p2.2 : ℤ) := by
  unfold vLoAt
  dsimp only
  set sr1 : ℤ := if 0 ≤ wN1 then (srHi : ℤ) else (srLo : ℤ)
  set sr2 : ℤ := if 0 ≤ wN2 then (srHi : ℤ) else (srLo : ℤ)
  set n1 : ℤ := dN * (S : ℤ) * (wD : ℤ) - sr1 * wN1 * (dD : ℤ)
  set n2 : ℤ := dN * (S : ℤ) * (wD : ℤ) - sr2 * wN2 * (dD : ℤ)
  have hprod : sr1 * wN1 ≤ sr2 * wN2 := by
    dsimp only [sr1, sr2]
    split_ifs with h1 h2 h2
    · exact mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg _)
    · omega
    · have : (srLo : ℤ) * wN1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (by omega)
      have : 0 ≤ (srHi : ℤ) * wN2 := mul_nonneg (Int.natCast_nonneg _) h2
      linarith
    · exact mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg _)
  have hn : n2 ≤ n1 := by
    dsimp only [n1, n2]
    have := mul_le_mul_of_nonneg_right hprod (Int.natCast_nonneg dD)
    linarith
  by_cases h1 : 0 ≤ n1 <;> by_cases h2 : 0 ≤ n2
  · rw [if_pos h1, if_pos h2]
    exact mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg _)
  · rw [if_pos h1, if_neg h2]
    push_cast
    have : n2 * ((wD : ℤ) * (dD : ℤ) * (s1rHi : ℤ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)
    have : 0 ≤ n1 * ((wD : ℤ) * (dD : ℤ) * (s1rLo : ℤ)) :=
      mul_nonneg h1 (by positivity)
    linarith
  · exfalso; linarith
  · rw [if_neg h1, if_neg h2]
    exact mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg _)

/-- Number of steps of the forward sweep over `[-6, 6]`. -/
abbrev dunnettSteps : ℕ := 2400

/-- Number of grid cells in the quadrature bound on the sweep's starting tail probability. -/
abbrev dunnettTailGrid : ℕ := 64

/-- Forward sweep on `[-6, 6]` with `N` steps (`h = 12 / N`), stepping from `i = 0` to `N - 1`. -/
def dunnettSweep (srLo srHi s1rLo s1rHi : ℕ) (dN : ℤ) (dD k N : ℕ) :
    ℕ → ℤ × ℕ → ℕ → ℕ → ℕ
  | 0, _, _, total => total
  | rem + 1, vPrev, pCur, total =>
    let idx := N - (rem + 1)
    let aN : ℤ := -6 * (N : ℤ) + 12 * (idx : ℤ)
    let bN : ℤ := -6 * (N : ℤ) + 12 * ((idx + 1 : ℕ) : ℤ)
    let vb := vLoAt srLo srHi s1rLo s1rHi dN dD bN N
    let pNew := min S (pCur + intPhiUpper vb.1 vb.2 vPrev.1 vPrev.2)
    let hHi := oneSubPowHi pNew k
    let dwProb := intPhiUpper aN N bN N
    let total' := total + ceilDiv (hHi * dwProb) S
    dunnettSweep srLo srHi s1rLo s1rHi dN dD k N rem vb pNew total'

/-- Verified fixed-point upper bound (scaled by `S`) on the equicorrelated Dunnett probability
    `∫ (1 - (1 - Φ̄((d - √ρ w) / √(1 - ρ)))^k) dΦ(w)`. -/
def dunnettUpperScaled (k : ℕ) (ρ d : ℚ) : ℕ :=
  if h : 1 ≤ k ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < d then
    let srLo := isqrtLo ρ.num.toNat ρ.den
    let srHi := isqrtHi ρ.num.toNat ρ.den
    let s1rLo := isqrtLo (1 - ρ).num.toNat (1 - ρ).den
    let s1rHi := isqrtHi (1 - ρ).num.toNat (1 - ρ).den
    if s1rLo = 0 then S
    else
      let tail6 := ceilDiv (pdfHi 6 1) 6
      let init := 2 * tail6
      let v0 := vLoAt srLo srHi s1rLo s1rHi d.num d.den (-6 * dunnettSteps) dunnettSteps
      let p0 := cappedTail v0 dunnettTailGrid
      dunnettSweep srLo srHi s1rLo s1rHi d.num d.den k dunnettSteps dunnettSteps v0 p0 init
  else S

/-- Verified rational upper bound on the equicorrelated Dunnett rejection probability. -/
def dunnettUpperBound (k : ℕ) (ρ d : ℚ) : ℚ := (dunnettUpperScaled k ρ d : ℚ) / (S : ℚ)

lemma dunnettSweep_sound {ρ d : ℚ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hs1rLo_pos : 0 < isqrtLo (1 - ρ).num.toNat (1 - ρ).den) {k N : ℕ} (hN : 0 < N) :
    let srLo := isqrtLo ρ.num.toNat ρ.den
    let srHi := isqrtHi ρ.num.toNat ρ.den
    let s1rLo := isqrtLo (1 - ρ).num.toNat (1 - ρ).den
    let s1rHi := isqrtHi (1 - ρ).num.toNat (1 - ρ).den
    ∀ (rem : ℕ) (vPrev : ℤ × ℕ) (pCur total : ℕ),
      rem ≤ N →
      vPrev = vLoAt srLo srHi s1rLo s1rHi d.num d.den (-6 * (N : ℤ) + 12 * ((N - rem : ℕ) : ℤ)) N →
      gaussianReal 0 1 (Ici ((vPrev.1 : ℝ) / (vPrev.2 : ℝ))) ≤
        ENNReal.ofReal ((pCur : ℝ) / (S : ℝ)) →
      pCur ≤ S →
      (∫⁻ w in Ico (((-6 * (N : ℤ) + 12 * ((N - rem : ℕ) : ℤ) : ℤ) : ℝ) / (N : ℝ)) 6,
          ENNReal.ofReal (1 - (1 - (gaussianReal 0 1
            (Ici (((d : ℝ) - Real.sqrt (ρ : ℝ) * w) / Real.sqrt (1 - (ρ : ℝ))))).toReal) ^ k)
          ∂(gaussianReal 0 1)) +
        ENNReal.ofReal ((total : ℝ) / (S : ℝ)) ≤
      ENNReal.ofReal ((dunnettSweep srLo srHi s1rLo s1rHi d.num d.den k N rem vPrev pCur total : ℝ) / (S : ℝ)) := by
  dsimp only
  set srLo := isqrtLo ρ.num.toNat ρ.den
  set srHi := isqrtHi ρ.num.toNat ρ.den
  set s1rLo := isqrtLo (1 - ρ).num.toNat (1 - ρ).den
  set s1rHi := isqrtHi (1 - ρ).num.toNat (1 - ρ).den
  have hsr_le : srLo ≤ srHi := by
    have h1 : (srLo : ℝ) / (S : ℝ) ≤ (srHi : ℝ) / (S : ℝ) :=
      le_trans (isqrtLo_le_sqrt ρ.pos) (sqrt_le_isqrtHi ρ.pos)
    exact_mod_cast (div_le_div_iff_of_pos_right S_pos).1 h1
  have hs1r_le : s1rLo ≤ s1rHi := by
    have h1 : (s1rLo : ℝ) / (S : ℝ) ≤ (s1rHi : ℝ) / (S : ℝ) :=
      le_trans (isqrtLo_le_sqrt (1 - ρ).pos) (sqrt_le_isqrtHi (1 - ρ).pos)
    exact_mod_cast (div_le_div_iff_of_pos_right S_pos).1 h1
  set H : ℝ → ℝ≥0∞ := fun w =>
    ENNReal.ofReal (1 - (1 - (gaussianReal 0 1
      (Ici (((d : ℝ) - Real.sqrt (ρ : ℝ) * w) / Real.sqrt (1 - (ρ : ℝ))))).toReal) ^ k)
  intro rem
  induction rem with
  | zero =>
    intro vPrev pCur total _ _ _ _
    unfold dunnettSweep
    have heq : (((-6 * (N : ℤ) + 12 * ((N - 0 : ℕ) : ℤ) : ℤ) : ℝ) / (N : ℝ)) = 6 := by
      simp only [Nat.sub_zero]; push_cast
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      field_simp; ring
    rw [heq, Ico_self, Measure.restrict_empty, lintegral_zero_measure, zero_add]
  | succ rem ih =>
    intro vPrev pCur total hrem hvPrev hpCur hpCurS
    unfold dunnettSweep
    dsimp only
    set idx := N - (rem + 1)
    set aN : ℤ := -6 * (N : ℤ) + 12 * (idx : ℤ)
    set bN : ℤ := -6 * (N : ℤ) + 12 * ((idx + 1 : ℕ) : ℤ)
    set vb := vLoAt srLo srHi s1rLo s1rHi d.num d.den bN N
    set pNew := min S (pCur + intPhiUpper vb.1 vb.2 vPrev.1 vPrev.2)
    set hHi := oneSubPowHi pNew k
    set dwProb := intPhiUpper aN N bN N
    have hidx1 : idx + 1 = N - rem := by omega
    have hvb_le : aN ≤ bN := by dsimp only [aN, bN]; push_cast; omega
    have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
    set ptA : ℝ := (aN : ℝ) / (N : ℝ)
    set ptB : ℝ := (bN : ℝ) / (N : ℝ)
    have hle1 : ptA ≤ ptB := div_le_div_of_nonneg_right (by exact_mod_cast hvb_le) hN_rpos.le
    have hle2 : ptB ≤ 6 := by
      dsimp only [ptB, bN]
      rw [div_le_iff₀ hN_rpos]
      have : (idx + 1 : ℕ) ≤ N := by omega
      have hr : ((idx + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
      push_cast at hr ⊢; linarith
    have hvb := vLoAt_le hρ0 hρ1 (d := d) (wN := bN) hN hs1rLo_pos
    have hvPrev_pos : 0 < vPrev.2 := by
      rw [hvPrev]; exact (vLoAt_le hρ0 hρ1 (d := d) (wN := aN) hN hs1rLo_pos).1
    have hvb_le_prev : vb.1 * (vPrev.2 : ℤ) ≤ vPrev.1 * (vb.2 : ℤ) := by
      rw [hvPrev]
      exact vLoAt_anti hN d.pos hsr_le hs1rLo_pos hs1r_le hvb_le
    have hpNewS : pNew ≤ S := min_le_left _ _
    have hv_le : (vb.1 : ℝ) / (vb.2 : ℝ) ≤ (vPrev.1 : ℝ) / (vPrev.2 : ℝ) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.2 hvb.1) (Nat.cast_pos.2 hvPrev_pos)]
      exact_mod_cast hvb_le_prev
    have hpNew : gaussianReal 0 1 (Ici ((vb.1 : ℝ) / (vb.2 : ℝ))) ≤
        ENNReal.ofReal ((pNew : ℝ) / (S : ℝ)) := by
      refine gaussianReal_Ici_le_min hv_le ?_ hpCur
      rw [gaussianReal_Ico_eq_integral hv_le]
      exact ENNReal.ofReal_le_ofReal
        (integral_gaussianPDFReal_le_intPhiUpper vb.1 hvb.1 vPrev.1 hvPrev_pos hvb_le_prev)
    rw [setLIntegral_Ico_split hle1 hle2]
    have hseg_int : (∫⁻ w in Ico ptA ptB, H w ∂(gaussianReal 0 1)) ≤
        ENNReal.ofReal ((ceilDiv (hHi * dwProb) S : ℝ) / (S : ℝ)) := by
      refine setLIntegral_le_ceil measurableSet_Ico (fun w hw => ?_) ?_
      · dsimp only [H]
        refine ENNReal.ofReal_le_ofReal ?_
        have harg : (vb.1 : ℝ) / (vb.2 : ℝ) ≤
            ((d : ℝ) - Real.sqrt (ρ : ℝ) * w) / Real.sqrt (1 - (ρ : ℝ)) :=
          hvb.2.trans (div_le_div_of_nonneg_right
            (by linarith [mul_le_mul_of_nonneg_left hw.2.le (Real.sqrt_nonneg (ρ : ℝ))])
            (Real.sqrt_nonneg _))
        have hp_le_enn : gaussianReal 0 1
            (Ici (((d : ℝ) - Real.sqrt (ρ : ℝ) * w) / Real.sqrt (1 - (ρ : ℝ)))) ≤
            ENNReal.ofReal ((pNew : ℝ) / (S : ℝ)) :=
          le_trans (measure_mono (Ici_subset_Ici.2 harg)) hpNew
        have hp_le : (gaussianReal 0 1
            (Ici (((d : ℝ) - Real.sqrt (ρ : ℝ) * w) / Real.sqrt (1 - (ρ : ℝ))))).toReal ≤
            (pNew : ℝ) / (S : ℝ) :=
          (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).1 hp_le_enn
        have hp_le1 : (gaussianReal 0 1
            (Ici (((d : ℝ) - Real.sqrt (ρ : ℝ) * w) / Real.sqrt (1 - (ρ : ℝ))))).toReal ≤ 1 := by
          have : gaussianReal 0 1
              (Ici (((d : ℝ) - Real.sqrt (ρ : ℝ) * w) / Real.sqrt (1 - (ρ : ℝ)))) ≤ 1 := prob_le_one
          exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 this
        exact one_sub_pow_le_oneSubPowHi ENNReal.toReal_nonneg hp_le1 hp_le hpNewS
      · rw [gaussianReal_Ico_eq_integral hle1]
        refine ENNReal.ofReal_le_ofReal ?_
        have := integral_gaussianPDFReal_le_intPhiUpper aN hN bN hN
          (mul_le_mul_of_nonneg_right hvb_le (Int.natCast_nonneg N))
        simpa [ptA, ptB, dwProb] using this
    have hih := ih vb pNew (total + ceilDiv (hHi * dwProb) S) (by omega)
      (by dsimp only [vb, bN]; rw [hidx1]) hpNew hpNewS
    have hptB_eq : (((-6 * (N : ℤ) + 12 * ((N - rem : ℕ) : ℤ) : ℤ) : ℝ) / (N : ℝ)) = ptB := by
      dsimp only [ptB, bN]; rw [hidx1]
    rw [hptB_eq] at hih
    calc (∫⁻ w in Ico ptA ptB, H w ∂(gaussianReal 0 1)) +
            (∫⁻ w in Ico ptB 6, H w ∂(gaussianReal 0 1)) +
            ENNReal.ofReal ((total : ℝ) / (S : ℝ))
        = (∫⁻ w in Ico ptB 6, H w ∂(gaussianReal 0 1)) +
            ((∫⁻ w in Ico ptA ptB, H w ∂(gaussianReal 0 1)) +
              ENNReal.ofReal ((total : ℝ) / (S : ℝ))) := by ac_rfl
      _ ≤ (∫⁻ w in Ico ptB 6, H w ∂(gaussianReal 0 1)) +
            ENNReal.ofReal (((total + ceilDiv (hHi * dwProb) S : ℕ) : ℝ) / (S : ℝ)) := by
          gcongr
          rw [Nat.add_comm total]
          exact add_le_ofReal_nat hseg_int le_rfl
      _ ≤ _ := hih

/-- **Soundness of `dunnettUpperBound` for the equicorrelated Dunnett integral.** -/
theorem dunnett_integral_le_upper (k : ℕ) (ρ d : ℚ) :
    (∫⁻ w, ENNReal.ofReal (1 - (1 - (gaussianReal 0 1
      (Ici (((d : ℝ) - Real.sqrt (ρ : ℝ) * w) / Real.sqrt (1 - (ρ : ℝ))))).toReal) ^ k)
      ∂(gaussianReal 0 1)) ≤
    ENNReal.ofReal (dunnettUpperBound k ρ d : ℝ) := by
  set H : ℝ → ℝ≥0∞ := fun w =>
    ENNReal.ofReal (1 - (1 - (gaussianReal 0 1
      (Ici (((d : ℝ) - Real.sqrt (ρ : ℝ) * w) / Real.sqrt (1 - (ρ : ℝ))))).toReal) ^ k)
  have hH_le1 : ∀ w, H w ≤ 1 := by
    intro w
    dsimp only [H]
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp1 : (gaussianReal 0 1
        (Ici (((d : ℝ) - Real.sqrt (ρ : ℝ) * w) / Real.sqrt (1 - (ρ : ℝ))))).toReal ≤ 1 :=
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 prob_le_one
    have : 0 ≤ (1 - (gaussianReal 0 1
        (Ici (((d : ℝ) - Real.sqrt (ρ : ℝ) * w) / Real.sqrt (1 - (ρ : ℝ))))).toReal) ^ k :=
      pow_nonneg (by linarith) k
    linarith
  have htriv : (∫⁻ w, H w ∂(gaussianReal 0 1)) ≤ ENNReal.ofReal ((S : ℝ) / (S : ℝ)) := by
    rw [div_self S_pos.ne', ENNReal.ofReal_one]
    calc (∫⁻ w, H w ∂(gaussianReal 0 1)) ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(gaussianReal 0 1) :=
          lintegral_mono hH_le1
      _ = 1 := by simp
  unfold dunnettUpperBound dunnettUpperScaled
  by_cases h : 1 ≤ k ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < d
  · rw [dif_pos h]
    obtain ⟨hk, hρ0, hρ1, hd⟩ := h
    set srLo := isqrtLo ρ.num.toNat ρ.den
    set srHi := isqrtHi ρ.num.toNat ρ.den
    set s1rLo := isqrtLo (1 - ρ).num.toNat (1 - ρ).den
    set s1rHi := isqrtHi (1 - ρ).num.toNat (1 - ρ).den
    by_cases hs0 : s1rLo = 0
    · rw [if_pos hs0]; push_cast; exact htriv
    · rw [if_neg hs0]
      have hs1rLo_pos : 0 < s1rLo := Nat.pos_of_ne_zero hs0
      -- Split ℝ = (-∞, -6) ∪ [-6, 6) ∪ [6, ∞)
      rw [← lintegral_add_compl H (measurableSet_Iio (a := (-6 : ℝ))), compl_Iio,
        setLIntegral_Ici_split (show (-6 : ℝ) ≤ 6 by norm_num)]
      set tail6 := ceilDiv (pdfHi 6 1) 6
      have htail6 : gaussianReal 0 1 (Ici (6 : ℝ)) ≤ ENNReal.ofReal ((tail6 : ℝ) / (S : ℝ)) := by
        refine le_trans (gaussianReal_Ici_le_mills (by norm_num)) (ENNReal.ofReal_le_ofReal ?_)
        have hp := gaussianPDFReal_le_pdfHi 6 (xDen := 1) (by norm_num)
        have hceil : (pdfHi 6 1 : ℝ) / 6 ≤ (tail6 : ℝ) := by
          simpa [tail6] using le_ceilDiv (a := pdfHi 6 1) (b := 6) (by norm_num)
        calc gaussianPDFReal 0 1 6 / 6
            ≤ ((pdfHi 6 1 : ℝ) / (S : ℝ)) / 6 := by gcongr; simpa using hp
          _ = ((pdfHi 6 1 : ℝ) / 6) / (S : ℝ) := by ring
          _ ≤ (tail6 : ℝ) / (S : ℝ) := by gcongr
      have hleft : (∫⁻ w in Iio (-6 : ℝ), H w ∂(gaussianReal 0 1)) ≤
          ENNReal.ofReal ((tail6 : ℝ) / (S : ℝ)) := by
        calc (∫⁻ w in Iio (-6 : ℝ), H w ∂(gaussianReal 0 1))
            ≤ ∫⁻ _ in Iio (-6 : ℝ), (1 : ℝ≥0∞) ∂(gaussianReal 0 1) :=
              setLIntegral_mono' measurableSet_Iio (fun w _ => hH_le1 w)
          _ = gaussianReal 0 1 (Iio (-6 : ℝ)) := by rw [setLIntegral_const, one_mul]
          _ = gaussianReal 0 1 (Ici (6 : ℝ)) := by
              simpa using gaussianReal_Iio_eq_Ici_neg (-6 : ℝ)
          _ ≤ ENNReal.ofReal ((tail6 : ℝ) / (S : ℝ)) := htail6
      have hright : (∫⁻ w in Ici (6 : ℝ), H w ∂(gaussianReal 0 1)) ≤
          ENNReal.ofReal ((tail6 : ℝ) / (S : ℝ)) := by
        calc (∫⁻ w in Ici (6 : ℝ), H w ∂(gaussianReal 0 1))
            ≤ ∫⁻ _ in Ici (6 : ℝ), (1 : ℝ≥0∞) ∂(gaussianReal 0 1) :=
              setLIntegral_mono' measurableSet_Ici (fun w _ => hH_le1 w)
          _ = gaussianReal 0 1 (Ici (6 : ℝ)) := by rw [setLIntegral_const, one_mul]
          _ ≤ ENNReal.ofReal ((tail6 : ℝ) / (S : ℝ)) := htail6
      set v0 := vLoAt srLo srHi s1rLo s1rHi d.num d.den (-6 * dunnettSteps) dunnettSteps
      set p0 := cappedTail v0 dunnettTailGrid
      have hv0 := vLoAt_le hρ0 hρ1 (d := d) (wN := -6 * dunnettSteps) (wD := dunnettSteps)
        (by norm_num [dunnettSteps]) hs1rLo_pos
      have hp0 := gaussianReal_Ici_le_cappedTail hv0.1 (K := dunnettTailGrid)
        (by norm_num [dunnettTailGrid])
      have hsweep := dunnettSweep_sound (d := d) hρ0 hρ1 hs1rLo_pos (k := k) (N := dunnettSteps)
        (by norm_num [dunnettSteps]) dunnettSteps v0 p0 (2 * tail6) le_rfl rfl hp0
        (cappedTail_le_S _ _)
      have hstart : (((-6 * ((dunnettSteps : ℕ) : ℤ) + 12 * ((dunnettSteps - dunnettSteps : ℕ) : ℤ) : ℤ) : ℝ) /
          ((dunnettSteps : ℕ) : ℝ)) = -6 := by norm_num [dunnettSteps]
      rw [hstart] at hsweep
      have htails := add_le_ofReal_nat hleft hright
      rw [← two_mul] at htails
      dsimp only
      push_cast
      calc (∫⁻ w in Iio (-6 : ℝ), H w ∂(gaussianReal 0 1)) +
              ((∫⁻ w in Ico (-6 : ℝ) 6, H w ∂(gaussianReal 0 1)) +
                (∫⁻ w in Ici (6 : ℝ), H w ∂(gaussianReal 0 1)))
          = (∫⁻ w in Ico (-6 : ℝ) 6, H w ∂(gaussianReal 0 1)) +
              ((∫⁻ w in Iio (-6 : ℝ), H w ∂(gaussianReal 0 1)) +
                (∫⁻ w in Ici (6 : ℝ), H w ∂(gaussianReal 0 1))) := by ac_rfl
        _ ≤ (∫⁻ w in Ico (-6 : ℝ) 6, H w ∂(gaussianReal 0 1)) +
              ENNReal.ofReal (((2 * tail6 : ℕ) : ℝ) / (S : ℝ)) := by gcongr
        _ ≤ _ := hsweep
  · rw [dif_neg h]; push_cast; exact htriv

end Dunnett

/-- **Equicorrelated Gaussian joint null assumption for Dunnett's test on `J`.**
    States that under `μ`, the rejection probability of the max-statistic `{∃ j ∈ J, d ≤ Z ω j}`
    is at most the equicorrelated Dunnett integral with correlation `ρ`. -/
def EquicorrelatedDunnett {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) (Z : Ω → Fin m → ℝ) (J : Finset (Fin m)) (ρ : ℝ) : Prop :=
  ∀ d : ℝ,
    μ {ω | ∃ j ∈ J, d ≤ Z ω j} ≤
      ∫⁻ w, ENNReal.ofReal (1 - (1 - (gaussianReal 0 1
        (Ici ((d - Real.sqrt ρ * w) / Real.sqrt (1 - ρ)))).toReal) ^ J.card)
      ∂(gaussianReal 0 1)

/-- **Dunnett local test:** rejects `H_J` iff `max_{j ∈ J} Z_j ≥ d`. -/
def dunnettLocal {Ω : Type*} {m : ℕ} (Z : Ω → Fin m → ℝ) (d : Finset (Fin m) → ℝ)
    (J : Finset (Fin m)) : Set Ω :=
  {ω | ∃ j ∈ J, d J ≤ Z ω j}

/-- **Strong FWER control for closed Dunnett testing.**
    If the combined z-statistics satisfy `EquicorrelatedDunnett μ Z I₀ ρ` on the true-null set `I₀`
    and the critical value `d` for size `|I₀|` satisfies `Dunnett.dunnettUpperBound |I₀| ρ d ≤ α`,
    then closed testing with Dunnett local tests controls strong FWER at `α`. -/
theorem adaptive_dunnett_closed_fwer_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {m : ℕ} {μ : Measure (Ω₁ × Ω₂)} [IsProbabilityMeasure μ]
    {Z : Ω₁ × Ω₂ → Fin m → ℝ} {ρ α : ℚ} {d : Finset (Fin m) → ℚ}
    {I₀ : Finset (Fin m)}
    (hdun : EquicorrelatedDunnett μ Z I₀ (ρ : ℝ))
    (hbound : I₀.Nonempty → Dunnett.dunnettUpperBound I₀.card ρ (d I₀) ≤ α) :
    μ (ClosedRejectsSome (dunnettLocal Z (fun J => (d J : ℝ))) I₀) ≤ ENNReal.ofReal (α : ℝ) := by
  by_cases hI₀ : I₀.Nonempty
  · refine le_trans (measure_mono (closedRejectsSome_subset _ I₀)) ?_
    refine le_trans (hdun (d I₀ : ℝ)) ?_
    refine le_trans (Dunnett.dunnett_integral_le_upper I₀.card ρ (d I₀)) ?_
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hbound hI₀)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hI₀]
    have hempty : ClosedRejectsSome (dunnettLocal Z (fun J => (d J : ℝ))) ∅ = ∅ := by
      ext ω; simp [ClosedRejectsSome]
    rw [hempty, measure_empty]; exact zero_le

end AdaptCert
