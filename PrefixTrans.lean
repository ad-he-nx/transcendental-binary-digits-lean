module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Detecting transcendence from binary prefixes

For each nonzero integer polynomial, one positive precision must certify
nonvanishing. The comparison at a given precision uses only rational arithmetic
on the polynomial coefficients and the two pairs of integer prefixes.
-/

set_option autoImplicit false

namespace PrimePeriods.UP

open Polynomial Finset

noncomputable def reDigit (z : ℂ) (m : ℕ) : ℤ := ⌊(2 : ℝ)^m * z.re⌋
noncomputable def imDigit (z : ℂ) (m : ℕ) : ℤ := ⌊(2 : ℝ)^m * z.im⌋

namespace TransTest

/-- The two rational coordinates of the point determined by the prefixes. -/
def point (r i : ℕ → ℤ) (m : ℕ) : ℚ × ℚ :=
  ((r m : ℚ) / 2^m, (i m : ℚ) / 2^m)

/-- Powers of a Gaussian rational as pairs of rational numbers. -/
def pairPow (w : ℚ × ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | j + 1 =>
    let v := pairPow w j
    (v.1 * w.1 - v.2 * w.2, v.1 * w.2 + v.2 * w.1)

/-- Polynomial evaluation by a finite sum. -/
def evalPair (P : ℤ[X]) (w : ℚ × ℚ) : ℚ × ℚ :=
  (∑ j ∈ range (P.natDegree + 1), (P.coeff j : ℚ) * (pairPow w j).1,
   ∑ j ∈ range (P.natDegree + 1), (P.coeff j : ℚ) * (pairPow w j).2)

def radius (r i : ℕ → ℤ) : ℚ := 4 + |(r 1 : ℚ)| + |(i 1 : ℚ)|

/-- A bound for the variation of P per unit distance in the disk of radius L. -/
def slopeBound (P : ℤ[X]) (L : ℚ) : ℚ :=
  ∑ j ∈ range (P.natDegree + 1), (j : ℚ) * |(P.coeff j : ℚ)| * L ^ (j-1)

/-- Squaring turns the modulus comparison into an exact rational inequality. -/
def passes (r i : ℕ → ℤ) (P : ℤ[X]) (m : ℕ) : Prop :=
  let v := evalPair P (point r i m)
  (2 / (2 : ℚ)^m * slopeBound P (radius r i))^2 < v.1^2 + v.2^2

instance (r i : ℕ → ℤ) (P : ℤ[X]) (m : ℕ) : Decidable (passes r i P m) := by
  unfold passes
  infer_instance

end TransTest

/-- For each nonzero polynomial a single finite prefix must pass. -/
def TransTest (r i : ℕ → ℤ) : Prop :=
  ∀ P : ℤ[X], P ≠ 0 → ∃ m : ℕ, 1 ≤ m ∧ TransTest.passes r i P m

namespace TransTest

noncomputable def toComplex (w : ℚ × ℚ) : ℂ := ⟨w.1, w.2⟩

lemma pairPow_cast (w : ℚ × ℚ) (j : ℕ) :
    toComplex (pairPow w j) = toComplex w ^ j := by
  induction j with
  | zero => apply Complex.ext <;> simp [toComplex, pairPow]
  | succ j ih =>
    rw [pow_succ, ← ih]
    apply Complex.ext <;> simp [toComplex, pairPow]

lemma evalPair_cast (P : ℤ[X]) (w : ℚ × ℚ) :
    toComplex (evalPair P w) = aeval (toComplex w) P := by
  rw [aeval_eq_sum_range]
  simp_rw [zsmul_eq_mul, ← pairPow_cast]
  apply Complex.ext <;> simp [evalPair, toComplex, Complex.re_sum, Complex.im_sum]

lemma radius_nonneg (r i : ℕ → ℤ) : 0 ≤ radius r i := by
  unfold radius
  positivity

lemma slope_nonneg (P : ℤ[X]) {L : ℚ} (hL : 0 ≤ L) : 0 ≤ slopeBound P L := by
  apply sum_nonneg
  intro j _
  positivity

lemma passes_iff (r i : ℕ → ℤ) (P : ℤ[X]) (m : ℕ) :
    passes r i P m ↔
      2 / (2 : ℝ)^m * (slopeBound P (radius r i) : ℝ) <
        ‖aeval (toComplex (point r i m)) P‖ := by
  have hs : (0 : ℝ) ≤ (slopeBound P (radius r i) : ℝ) := by
    exact_mod_cast slope_nonneg P (radius_nonneg r i)
  rw [← sq_lt_sq₀ (by positivity) (norm_nonneg _), ← evalPair_cast,
      Complex.sq_norm, Complex.normSq_apply]
  unfold passes toComplex
  dsimp only
  simp only [← sq]
  rw [← Rat.cast_lt (K := ℝ)]
  push_cast
  rfl

/-- The factor j in the bound comes from the j terms of the power difference. -/
lemma power_difference {z w : ℂ} {L : ℝ} (hz : ‖z‖ ≤ L) (hw : ‖w‖ ≤ L) (j : ℕ) :
    ‖z ^ j - w ^ j‖ ≤ ‖z - w‖ * ((j : ℝ) * L ^ (j-1)) := by
  have hL := (norm_nonneg z).trans hz
  induction j with
  | zero => simp
  | succ j ih =>
    have hmul : (j : ℝ) * L ^ (j - 1) * L = (j : ℝ) * L ^ j := by
      cases j with
      | zero => simp
      | succ k => simp [pow_succ, mul_assoc]
    calc
      ‖z ^ (j+1) - w ^ (j+1)‖ =
          ‖(z ^ j - w ^ j) * w + z ^ j * (z - w)‖ := by
            congr 1
            ring
      _ ≤ ‖(z ^ j - w ^ j) * w‖ + ‖z ^ j * (z - w)‖ := norm_add_le _ _
      _ = ‖z ^ j - w ^ j‖ * ‖w‖ + ‖z‖ ^ j * ‖z - w‖ := by
            rw [norm_mul, norm_mul, norm_pow]
      _ ≤ ‖z - w‖ * ((j : ℝ) * L ^ (j-1)) * L + L ^ j * ‖z - w‖ := by
            gcongr
      _ = ‖z - w‖ * (((j + 1 : ℕ) : ℝ) * L ^ (j+1-1)) := by
            rw [mul_assoc ‖z - w‖, hmul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
            ring

lemma eval_difference (P : ℤ[X]) {z w : ℂ} {L : ℚ}
    (hz : ‖z‖ ≤ (L : ℝ)) (hw : ‖w‖ ≤ (L : ℝ)) :
    ‖aeval z P - aeval w P‖ ≤ ‖z-w‖ * (slopeBound P L : ℝ) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, ← sum_sub_distrib]
  simp_rw [zsmul_eq_mul, ← mul_sub]
  unfold slopeBound
  rw [Rat.cast_sum, Finset.mul_sum]
  refine le_trans (norm_sum_le _ _) (sum_le_sum ?_)
  intro j _
  rw [norm_mul, Complex.norm_intCast]
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_left (power_difference hz hw j) (abs_nonneg _)) ?_
  exact le_of_eq (by ring)

lemma coordinate_error (x : ℝ) (m : ℕ) :
    |x - (⌊(2 : ℝ)^m * x⌋ : ℝ) / 2^m| ≤ 1 / 2^m := by
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  have he : x - (⌊(2 : ℝ)^m * x⌋ : ℝ) / 2^m =
      ((2 : ℝ)^m * x - ⌊(2 : ℝ)^m * x⌋) / 2^m := by
    rw [sub_div, mul_div_cancel_left₀ _ hp.ne']
  rw [he, abs_div, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _)), abs_of_pos hp]
  exact div_le_div_of_nonneg_right (by linarith [Int.lt_floor_add_one (2^m * x)]) hp.le

noncomputable def approx (z : ℂ) (m : ℕ) :=
  toComplex (point (reDigit z) (imDigit z) m)

lemma approx_error (z : ℂ) (m : ℕ) :
    ‖z - approx z m‖ ≤ 2 / (2 : ℝ)^m := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp [approx, toComplex, point, reDigit, imDigit]
  refine (add_le_add (coordinate_error z.re m) (coordinate_error z.im m)).trans_eq ?_
  rw [← add_div]
  norm_num

lemma radius_bounds (z : ℂ) (m : ℕ) :
    ‖z‖ ≤ (radius (reDigit z) (imDigit z) : ℝ) ∧
    ‖approx z m‖ ≤ (radius (reDigit z) (imDigit z) : ℝ) := by
  have e := approx_error z 1
  norm_num at e
  have p : ‖approx z 1‖ ≤ |(reDigit z 1 : ℝ)| / 2 + |(imDigit z 1 : ℝ)| / 2 := by
    simpa [approx, toComplex, point, abs_div] using
      Complex.norm_le_abs_re_add_abs_im (approx z 1)
  have hm : ‖z - approx z m‖ ≤ 2 := by
    refine le_trans (approx_error z m) ?_
    exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hz := norm_le_norm_sub_add z (approx z 1)
  have hw := norm_le_norm_add_norm_sub z (approx z m)
  unfold radius
  push_cast
  constructor <;> linarith [abs_nonneg ((reDigit z 1 : ℤ) : ℝ),
    abs_nonneg ((imDigit z 1 : ℤ) : ℝ)]

lemma eval_error (z : ℂ) (P : ℤ[X]) (m : ℕ) :
    ‖aeval z P - aeval (approx z m) P‖ ≤
      2 / (2 : ℝ)^m * (slopeBound P (radius (reDigit z) (imDigit z)) : ℝ) := by
  obtain ⟨hz, hw⟩ := radius_bounds z m
  refine (eval_difference P hz hw).trans (mul_le_mul_of_nonneg_right (approx_error _ _) ?_)
  exact_mod_cast slope_nonneg P (radius_nonneg (reDigit z) (imDigit z))

/-- The finite rational comparisons certify precisely nonvanishing at z. -/
theorem detects (z : ℂ) (P : ℤ[X]) :
    (∃ m : ℕ, 1 ≤ m ∧ passes (reDigit z) (imDigit z) P m) ↔ aeval z P ≠ 0 := by
  constructor
  · rintro ⟨m, _, hm⟩ hzero
    have h := eval_error z P m
    rw [hzero, zero_sub, norm_neg] at h
    exact (not_lt_of_ge h) ((passes_iff _ _ _ _).mp hm)
  · intro hn
    have hpos := norm_pos_iff.mpr hn
    let S : ℝ := slopeBound P (radius (reDigit z) (imDigit z))
    obtain ⟨n, h⟩ := pow_unbounded_of_one_lt (4*S / ‖aeval z P‖) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n+1, Nat.succ_pos n, (passes_iff _ _ _ _).mpr ?_⟩
    change 2 / (2 : ℝ)^(n+1) * S < ‖aeval (approx z (n+1)) P‖
    have hsmall : 2 * (2 / (2 : ℝ)^(n+1) * S) < ‖aeval z P‖ := by
      rw [div_mul_eq_mul_div, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
      have h' := (div_lt_iff₀ hpos).mp
        (h.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)))
      rw [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num, mul_comm ‖aeval z P‖]
      exact h'
    have htriangle := norm_le_norm_sub_add (aeval z P) (aeval (approx z (n+1)) P)
    have herror := eval_error z P (n+1)
    change _ ≤ 2 / (2 : ℝ)^(n+1) * S at herror
    linarith

end TransTest

/-- Transcendence over the rationals detected entirely by integer prefixes. -/
theorem transTest_iff (z : ℂ) :
    TransTest (reDigit z) (imDigit z) ↔ Transcendental ℚ z := by
  rw [Transcendental, ← IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ]
  change _ ↔ Transcendental ℤ z
  rw [transcendental_iff]
  simp only [TransTest, TransTest.detects]
  constructor
  · exact fun h P hp => Classical.byContradiction fun hP => h P hP hp
  · exact fun h P hP hp => hP (h P hp)

end PrimePeriods.UP

#print axioms PrimePeriods.UP.transTest_iff
