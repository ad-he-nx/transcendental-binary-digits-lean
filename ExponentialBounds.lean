module

public import VolumesAndCost

@[expose] public section

/-!
# Exponential lists and the prime test

The rounded computation, range certificates, and uniform power estimate
work for both bounded and unrestricted imaginary parts.
-/

set_option autoImplicit false

/-!
# Repeated rounded squaring

Compare directly with exp(2^j z/L) after j steps. A single invariant
controls both the growing error and the intermediate magnitudes.
-/
noncomputable section
namespace PrimePeriods.Rounding
open Term

lemma down_bound {L : ℝ} (hL : 0 < L) (x : ℝ) :
    down L x ≤ x ∧ |down L x - x| ≤ 1/L := by
  have ha := Int.floor_le (L*x)
  have hb := Int.lt_floor_add_one (L*x)
  have he : down L x ≤ x := (div_le_iff₀ hL).mpr (by linarith)
  refine ⟨he,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr he),neg_sub,down,sub_le_iff_le_add,← add_div,
    le_div_iff₀ hL]
  linarith

lemma down_nonneg {L x : ℝ} (hL : 0 < L) (hx : 0 ≤ x) : 0 ≤ down L x :=
  div_nonneg (Int.cast_nonneg (Int.floor_nonneg.mpr (mul_nonneg hL.le hx))) hL.le

lemma sq_round {L : ℝ} (hL : 0 < L) (w : ℂ) :
    ‖roundedSquare L w - w^2‖ ≤ 2/L^4 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h := down_bound (pow_pos hL 4)
  simp only [roundedSquare,Complex.sub_re,Complex.sub_im]
  exact (add_le_add (h _).2 (h _).2).trans_eq (by ring)

lemma step {w y : ℂ} {b δ r L : ℝ} (hL : 0 < L)
    (hw : ‖w‖ ≤ b) (hy : ‖y‖ ≤ b) (hd : ‖w-y‖ ≤ δ) (hr : 2/L^4 ≤ r) :
    ‖roundedSquare L w - y^2‖ ≤ r + δ*(2*b) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (w^2) _).trans
    (add_le_add ((sq_round hL w).trans hr) ?_)
  rw [sq_sub_sq, norm_mul,mul_comm]
  exact mul_le_mul hd ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _)
    ((norm_nonneg _).trans hd)

lemma growth {w y : ℂ} {H t r : ℝ} (_hh : 0 ≤ H) (ht : 0 ≤ t) (_h : r ≤ t)
    (hy : ‖y‖ ≤ Real.exp (H*t))
    (hd : ‖w-y‖ ≤ r * Real.exp ((H+1)*t))
    (hs : 2*r ≤ t) (hu : t ≤ 1) :
    ‖w‖ ≤ Real.exp ((H+1)*t) := by
  have he : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have he' : (1-r) * Real.exp t ≥ 1 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1-r))
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right he' (Real.exp_pos (H*t)).le
  have hstep : Real.exp ((H+1)*t) = Real.exp (H*t)*Real.exp t := by
    rw [add_mul,one_mul,Real.exp_add]
  rw [hstep] at hd ⊢
  have hw := norm_sub_le_norm_sub_add_norm_sub w y 0
  simp only [sub_zero] at hw
  linarith

lemma iterate {H L a : ℝ} (hh : 0 ≤ H) (hL : 0 < L) (ha : 0 ≤ a)
    (hs : 4*L*a ≤ 1) (hr : 2/L^4 ≤ a) (w z : ℂ)
    (hz : z.re ≤ H/L) (hw : ‖w-Complex.exp z‖ ≤ a) (j : ℕ) (hj : (2:ℝ)^j ≤ L) :
    ‖(roundedSquare L)^[j] w - Complex.exp ((2:ℂ)^j*z)‖ ≤
      (2*(2:ℝ)^j-1)*a * Real.exp ((H+1)*((2:ℝ)^j/L)) := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero,one_mul]
    refine hw.trans ?_
    rw [show (2*(1:ℝ)-1) = 1 by norm_num,one_mul]
    exact le_mul_of_one_le_right ha (Real.one_le_exp (by positivity))
  | succ j ih =>
    rw [pow_succ] at hj
    have hj0 : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    have hj1 : (2:ℝ)^j ≤ L := by linarith
    have ht : 0 ≤ (2:ℝ)^j / L := by positivity
    have hu : (2:ℝ)^j / L ≤ 1 := (div_le_iff₀ hL).mpr (by linarith)
    have hsmall : 2 * ((2*(2:ℝ)^j-1)*a) ≤ (2:ℝ)^j/L := by
      rw [le_div_iff₀ hL]
      have h := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (2:ℝ)^j)
      linarith [mul_nonneg hL.le ha]
    let y := Complex.exp ((2:ℂ)^j*z)
    have hy : ‖y‖ ≤ Real.exp (H*((2:ℝ)^j/L)) := by
      rw [Complex.norm_exp,Real.exp_le_exp]
      have hz' := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (2:ℝ)^j)
      have hc : (2:ℂ)^j = Complex.ofReal ((2:ℝ)^j) := by simp
      rw [hc,Complex.re_ofReal_mul]
      exact hz'.trans_eq (by ring)
    have hw' := growth hh ht (by linarith : (2*(2:ℝ)^j-1)*a ≤ (2:ℝ)^j/L)
      hy (ih hj1) hsmall hu
    have hy' := hy.trans (Real.exp_le_exp.mpr (by linarith : H*((2:ℝ)^j/L) ≤ (H+1)*((2:ℝ)^j/L)))
    have hh' := step hL hw' hy' (ih hj1) hr
    rw [Function.iterate_succ_apply',pow_succ,pow_succ,
      show (2:ℂ)^j*2*z = (2:ℂ)^j*z+(2:ℂ)^j*z by ring,Complex.exp_add,← sq]
    refine hh'.trans ?_
    rw [show (H+1)*((2:ℝ)^j*2/L) = (H+1)*((2:ℝ)^j/L)+(H+1)*((2:ℝ)^j/L) by ring,Real.exp_add]
    have h1 := Real.one_le_exp (by positivity : 0 ≤ (H+1)*((2:ℝ)^j/L))
    linarith [le_mul_of_one_le_right ha (one_le_mul_of_one_le_of_one_le h1 h1)]

end PrimePeriods.Rounding
end

/-!
# Error bound for the complex step of the retained computation
-/
noncomputable section
namespace PrimePeriods.Rounding
open Term

theorem power_error {L H R : ℝ} (hL : 1 ≤ L) (hh : 0 ≤ H) (_hR : 0 ≤ R)
    (hsmall : 4*(2+R^2) ≤ L) {z z' : ℂ} (hz : z.re ≤ H)
    (hzr : ‖z‖ ≤ R) (he : ‖z'-z‖ ≤ 2/L) {j : ℕ} (hj : (2:ℝ)^j = L) :
    ‖(roundedSquare L)^[j] (1 + z' / (L:ℂ)) - Complex.exp z‖ ≤
      2 * (2+R^2) / L * Real.exp (H+1) := by
  have hp := zero_lt_one.trans_le hL
  let a := (2+R^2)/L^2
  have ha : 0 ≤ a := by unfold a; positivity
  have hs : 4*L*a ≤ 1 := by
    unfold a
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < L^2)]
    linarith [mul_le_mul_of_nonneg_left hsmall hp.le]
  have hr : 2/L^4 ≤ a := by
    refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 < L^2)
      (pow_le_pow_right₀ hL (by decide : 2 ≤ 4))).trans ?_
    exact div_le_div_of_nonneg_right (by nlinarith : 2 ≤ 2+R^2) (by positivity)
  have he' : ‖z/(L:ℂ)‖ ≤ R/L := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact div_le_div_of_nonneg_right hzr hp.le
  have hl : R / L ≤ 1 := (div_le_iff₀ hp).mpr (by nlinarith [sq_nonneg (R-1)])
  have he'' := Complex.norm_exp_sub_one_sub_id_le (he'.trans hl)
  have hw : ‖(1+z'/(L:ℂ))-Complex.exp (z/(L:ℂ))‖ ≤ a := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (1+z/(L:ℂ)) _).trans ?_
    rw [add_sub_add_left_eq_sub,← sub_div,norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,
      norm_sub_rev (1+z/(L:ℂ)),← sub_sub]
    refine (add_le_add (div_le_div_of_nonneg_right he hp.le)
      (he''.trans (pow_le_pow_left₀ (norm_nonneg _) he' 2))).trans_eq ?_
    unfold a
    ring
  have hz' : (z/(L:ℂ)).re ≤ H/L := by
    rw [Complex.div_ofReal_re]
    exact div_le_div_of_nonneg_right hz hp.le
  have ht := iterate hh hp ha hs hr _ _ hz' hw j hj.le
  have hj' : (2:ℂ)^j = (L:ℂ) := by exact_mod_cast hj
  rw [hj',mul_div_cancel₀ _ (by exact_mod_cast hp.ne' : (L:ℂ) ≠ 0),hj,div_self hp.ne',mul_one] at ht
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  refine (mul_le_mul_of_nonneg_right (by linarith : 2*L-1 ≤ 2*L) ha).trans_eq ?_
  unfold a
  field_simp

variable {d : ℕ}

lemma z_bounds (u : Term d) {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ M) (hb' : b ≤ M) :
    (u.z a b).re ≤ u.H ∧ ‖u.z a b‖ ≤ u.H + 2*M := by
  constructor
  · simp [Term.z,ha]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h : |(u.H:ℝ) - a| ≤ (u.H:ℝ) + M := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) u.H],
    by linarith⟩
  simp [Term.z,abs_of_nonneg hb]
  linarith

lemma z_rounded (u : Term d) {L : ℝ} (hL : 0 < L) (a b : ℝ) :
    ‖u.z (down L a) (down L b) - u.z a b‖ ≤ 2/L := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h : (u.z (down L a) (down L b) - u.z a b).re = -(down L a - a) := by
    simp [Term.z]
  have h' : (u.z (down L a) (down L b) - u.z a b).im = down L b - b := by
    simp [Term.z]
  rw [h,h',abs_neg]
  exact (add_le_add (down_bound hL a).2 (down_bound hL b).2).trans_eq (by ring)

end PrimePeriods.Rounding
end

/-!
# Lemma 3 on the exact retained terms of the paper

The bound below is cubic in the reciprocal mesh parameter. We only
need the quadratic estimate in the application.
-/
noncomputable section
namespace PrimePeriods.Rounding
open Term
variable {d : ℕ}

lemma component_le (u : Term d) (z : ℂ) : |u.component z| ≤ ‖z‖ := by
  unfold component
  split
  · exact Complex.abs_im_le_norm _
  · exact Complex.abs_re_le_norm _

lemma component_sub (u : Term d) (z w : ℂ) :
    |u.component z - u.component w| ≤ ‖z-w‖ := by
  have he : u.component z - u.component w = u.component (z-w) := by
    unfold component
    split <;> rfl
  rw [he]
  exact component_le _ _

lemma exp_size (u : Term d) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    ‖Complex.exp (u.z a b)‖ ≤ Real.exp u.H := by
  simp [Complex.norm_exp,Real.exp_le_exp,Term.z,ha]

def radius (u : Term d) : ℝ :=
  (2:ℝ)^u.m * (22 * Real.exp (u.H+1) + u.m * Real.exp u.H)

lemma radius_nonneg (u : Term d) : 0 ≤ radius u := by unfold radius; positivity

theorem retained (u : Term d) (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hM : 44 ≤ (2:ℝ)^k) (hH : (u.H:ℝ) ≤ (2:ℝ)^k)
    (hA : a ≤ (2:ℝ)^k) (hB : b^2 ≤ (2:ℝ)^k) :
    let M := (2:ℝ)^k
    let L := M^(u.m+5)
    let w := 1 + u.z (down L a) (down L b) / (L:ℂ)
    let v := (roundedSquare L)^[k*(u.m+5)] w
    |(1+down L a)^u.m * u.component v -
      (1+a)^u.m * u.component (Complex.exp (u.z a b))| ≤ radius u / M^3 := by
  intro M L w v
  change 44 ≤ M at hM
  change (u.H:ℝ) ≤ M at hH
  change a ≤ M at hA
  change b^2 ≤ M at hB
  have hm : 1 ≤ M := by linarith
  have hmp : 0 < M := by linarith
  have hl : 1 ≤ L := one_le_pow₀ hm
  have hlp : 0 < L := by linarith
  have hb' : b ≤ M := by nlinarith
  obtain ⟨hz,hz'⟩ := z_bounds u ha hb hA hb'
  have hR : ‖u.z a b‖ ≤ 3*M := hz'.trans (by linarith)
  have hc : 2+(3*M)^2 ≤ 11*M^2 := by nlinarith
  have hs : 4*(2+(3*M)^2) ≤ L := by
    refine le_trans (b := M^3) ?_ (pow_le_pow_right₀ hm (by omega : 3 ≤ u.m+5))
    linarith [mul_le_mul_of_nonneg_right hM (sq_nonneg M)]
  have hj : (2:ℝ)^(k*(u.m+5)) = L := pow_mul _ _ _
  let E := Complex.exp (u.z a b)
  have he : |u.component v - u.component E| ≤ (22 * Real.exp (u.H+1)) * (M^2/L) := by
    refine (component_sub _ _ _).trans ((power_error hl (Nat.cast_nonneg u.H)
      (by positivity : 0 ≤ 3*M) hs hz hR (z_rounded u hlp a b) hj).trans ?_)
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)) hlp.le) (Real.exp_pos _).le).trans_eq ?_
    ring
  have h0 := down_nonneg hlp ha
  have h1 := (down_bound hlp a).1
  have h2 := (down_bound hlp a).2
  have hp : (1+down L a)^u.m ≤ (2*M)^u.m :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have ht : |(1+down L a)^u.m - (1+a)^u.m| ≤ (M^2/L) * u.m * (2*M)^u.m := by
    refine (abs_pow_sub_pow_le _ _ _).trans ?_
    rw [add_sub_add_left_eq_sub,abs_of_pos (by positivity : 0 < 1+down L a),
      abs_of_pos (by positivity : 0 < 1+a)]
    have hb' : max (1+down L a) (1+a) ≤ 2*M := max_le (by linarith) (by linarith)
    have h3 := h2.trans (div_le_div_of_nonneg_right (one_le_pow₀ (n := 2) hm) hlp.le)
    exact mul_le_mul (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _))
      ((pow_le_pow_left₀ (by positivity) hb' _).trans
        (pow_le_pow_right₀ (by linarith : 1 ≤ 2*M) (Nat.sub_le _ _))) (by positivity) (by positivity)
  have hu : |u.component E| ≤ Real.exp u.H := (component_le _ _).trans (exp_size _ ha b)
  refine (abs_sub_le _ ((1+down L a)^u.m * u.component E) _).trans ?_
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (1+down L a)^u.m)]
  refine (add_le_add (mul_le_mul hp he (abs_nonneg _) (by positivity))
    (mul_le_mul ht hu (abs_nonneg _) (by positivity))).trans_eq ?_
  unfold L radius
  rw [mul_pow,pow_add]
  field_simp

def errorConst (u : Term d) : ℝ := |(u.c:ℝ)| * radius u

theorem retained_score (u : Term d) (k : ℕ) (x : Point d)
    (ha : 0 ≤ u.A.endpoint x) (hb : 0 ≤ u.B.endpoint x)
    (hM : 44 ≤ (2:ℝ)^k) (hH : (u.H:ℝ) ≤ (2:ℝ)^k)
    (hA : u.A.endpoint x ≤ (2:ℝ)^k) (hB : u.B.endpoint x ^ 2 ≤ (2:ℝ)^k) :
    |u.gridScore k x - u.exactScore x| ≤ errorConst u / ((2:ℝ)^k)^3 := by
  have hm : |u.mult x| ≤ |(u.c:ℝ)| := by
    cases h : u.region.run x 0 <;> simp [mult,h,bit]
  simp only [gridScore,if_neg (not_or.mpr ⟨not_lt.mpr hA,not_lt.mpr hB⟩),exactScore,
    ← mul_sub,abs_mul,errorConst,mul_div_assoc]
  exact mul_le_mul hm (retained u k ha hb hM hH hA hB) (abs_nonneg _) (abs_nonneg _)

end PrimePeriods.Rounding
end

/-!
# Taylor certificates for the range, equations (3) and (4)
-/
noncomputable section
namespace PrimePeriods.Certificate
open Finset Rounding Filter Term
open scoped Topology
variable {d : ℕ}

lemma exp_nat (k : ℕ) : Real.exp k ≤ (3:ℝ)^k := by
  have he : Real.exp 1 ≤ 3 := by
    have h := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/8)
      (by norm_num)
    have h' := pow_le_pow_left₀ (Real.exp_pos _).le h 8
    rw [← Real.exp_nat_mul] at h'
    norm_num at h'
    linarith
  simpa only [← Real.exp_nat_mul,mul_one] using pow_le_pow_left₀ (Real.exp_pos _).le he k

lemma factorial_tail (z : ℂ) (n : ℕ) :
    ‖Complex.exp z - ∑ j ∈ range n, z^j / (j.factorial:ℂ)‖ ≤
      ‖z‖^n / (n.factorial:ℝ) * Real.exp ‖z‖ := by
  have hz : HasSum (fun j : ℕ => z^j / (j.factorial:ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have hr : HasSum (fun j : ℕ => ‖z‖^j / (j.factorial:ℝ)) (Real.exp ‖z‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ‖z‖
  refine ((hasSum_nat_add_iff' n).mpr hz).norm_le_of_bounded
    (hr.mul_left (‖z‖^n / (n.factorial:ℝ))) ?_
  intro i
  simp only [norm_div,norm_pow,Complex.norm_natCast,div_mul_div_comm,← pow_add]
  rw [add_comm i n]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add n i)

def slack (k n : ℕ) := (3:ℝ)^k * (k:ℝ)^(n+1) / ((n+1).factorial:ℝ)

theorem taylor (z : ℂ) {k : ℕ} (hk : ‖z‖ ≤ k) (n : ℕ) :
    ‖Complex.exp z - ∑ j ∈ range (n+1), z^j / (j.factorial:ℂ)‖ ≤ slack k n := by
  refine (factorial_tail _ _).trans ?_
  have h := (Real.exp_le_exp.mpr hk).trans (exp_nat k)
  refine (mul_le_mul (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hk (n+1)) (Nat.cast_nonneg _)) h
      (Real.exp_pos _).le (by positivity)).trans_eq ?_
  unfold slack
  ring

theorem slack_tends (k : ℕ) : Tendsto (slack k) atTop (𝓝 0) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (k:ℝ)).summable.tendsto_atTop_zero
  have hh := (h.comp (tendsto_add_atTop_nat 1)).const_mul ((3:ℝ)^k)
  unfold slack
  simpa only [Function.comp_def,← mul_div_assoc,mul_zero] using hh

lemma monomial (a : ℝ) (ha : 0 ≤ a) (j : ℕ) :
    a^j * Real.exp (-a) ≤ (j.factorial:ℝ) := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < (j.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp a ha j)

lemma amplitude (u : Term d) {a : ℝ} (ha : 0 ≤ a) :
    (1+a)^u.m * Real.exp (u.H-a) ≤ u.envelope := by
  rw [sub_eq_add_neg,Real.exp_add,mul_left_comm,add_comm 1 a,add_pow,sum_mul]
  unfold envelope
  refine mul_le_mul (exp_nat _) (sum_le_sum ?_) ?_ (by positivity)
  · intro j _
    rw [one_pow,mul_one,mul_comm (a^j),mul_assoc]
    exact mul_le_mul_of_nonneg_left (monomial a ha j) (Nat.cast_nonneg _)
  · exact sum_nonneg (fun _ _ => by positivity)

def value (u : Term d) (a b : ℝ) := (1+a)^u.m * u.component (Complex.exp (u.z a b))

lemma bound (u : Term d) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : |value u a b| ≤ u.envelope := by
  rw [value,abs_mul,abs_of_pos (by positivity : 0 < (1+a)^u.m)]
  refine (mul_le_mul_of_nonneg_left (component_le _ _) (by positivity)).trans ?_
  simpa [Term.z,Complex.norm_exp] using amplitude u ha

lemma envelope_nonneg (u : Term d) : 0 ≤ u.envelope :=
  (abs_nonneg _).trans (bound u (le_refl 0) 0)

lemma taylor_component (u : Term d) (v : Taylor) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ v.T) (hb' : b ≤ v.T) :
    let k := u.H+2*v.T
    let y := u.component (∑ j ∈ range (v.N+1), (u.z a b)^j / (j.factorial:ℂ))
    |u.component (Complex.exp (u.z a b)) - y| ≤ slack k v.N := by
  have hr : ‖u.z a b‖ ≤ ((u.H+2*v.T:ℕ):ℝ) := by
    push_cast
    exact (z_bounds u ha hb ha' hb').2
  exact (component_sub _ _ _).trans (taylor _ hr v.N)

end PrimePeriods.Certificate
end

/-!
# Soundness of the interval certificate on every point of the cube
-/
noncomputable section
namespace PrimePeriods.Certificate
open Term Finset
variable {d : ℕ} {C : Family}

lemma enclosure_sound (u : Term d) (x : Point d)
    (ha : 0 ≤ u.A.endpoint x) (hb : 0 ≤ u.B.endpoint x) :
    let V := value u (u.A.endpoint x) (u.B.endpoint x)
    (u.enclosure x).1 ≤ V ∧ V ≤ (u.enclosure x).2 := by
  have hh := abs_le.mp (bound u ha (u.B.endpoint x))
  cases h : u.precision with
  | none => simpa only [Term.enclosure,h] using hh
  | some v =>
    simp only [Term.enclosure,h]
    split
    · rename_i hv
      have ht := abs_le.mp (taylor_component u v ha hb hv.1 hv.2)
      have hp : 0 ≤ (1+u.A.endpoint x)^u.m := by positivity
      refine ⟨max_le hh.1 (mul_le_mul_of_nonneg_left ?_ hp),
        le_min hh.2 (mul_le_mul_of_nonneg_left ?_ hp)⟩
      · unfold slack at ht
        linarith
      · unfold slack at ht
        linarith
    · exact hh

lemma term_sound (u : Term d) (x : Point d)
    (ha : 0 ≤ u.A.endpoint x) (hb : 0 ≤ u.B.endpoint x) :
    u.lo x ≤ u.exactScore x ∧ u.exactScore x ≤ u.hi x := by
  obtain ⟨hl,hu⟩ := enclosure_sound u x ha hb
  rcases le_total 0 (u.mult x) with h|h
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hl h),
      le_max_of_le_right (mul_le_mul_of_nonneg_left hu h)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hu h),
      le_max_of_le_left (mul_le_mul_of_nonpos_left hl h)⟩

theorem list_sound {ts : List (Term d)} (hvalid : ∀ u ∈ ts, u.valid C)
    (x : Point d) (hx : x ∈ cube d) :
    total ts (fun u => u.lo x) ≤ score ts x ∧ score ts x ≤ total ts (fun u => u.hi x) := by
  induction ts with
  | nil => simp [total,score]
  | cons u ts ih =>
    have hu := hvalid u (by simp)
    obtain ⟨hl,hh⟩ := term_sound u x (hu.1 x hx).1 (hu.2.1 x hx).1
    obtain ⟨h1,h2⟩ := ih (fun v hv => hvalid _ (List.mem_cons_of_mem u hv))
    exact ⟨add_le_add hl h1,add_le_add hh h2⟩

theorem range_sound {ts : List (Term d)} (hc : Body.valid C (.exponential ts))
    (x : Point d) (hx : x ∈ cube d) : score ts x ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hl,hu⟩ := list_sound hc.2.1 x hx
  obtain ⟨ha,hb⟩ := hc.2.2 x hx
  exact ⟨ha.trans hl,hu.trans hb⟩

end PrimePeriods.Certificate
end

/-!
# Coordinate oscillation of vertical cuts

Compare corresponding samples in two complete translated grids. The
absolute difference is taken before summing. The height is arbitrary.
-/
noncomputable section
namespace PrimePeriods.Quadrature
open Grid Finset MeasureTheory
open scoped Classical
variable {d J : ℕ}

def mean (f : Index d J → ℝ) : ℝ := (∑ v, f v) / (J:ℝ)^d

lemma mean_add (f g : Index d J → ℝ) :
    mean (fun v => f v + g v) = mean f + mean g := by simp only [mean,sum_add_distrib,add_div]

lemma mean_mul (c : ℝ) (f : Index d J → ℝ) :
    mean (fun v => c * f v) = c * mean f := by simp only [mean,← mul_sum,mul_div_assoc]

lemma mean_const (hJ : 0 < J) (c : ℝ) :
    mean (fun _ : Index d J => c) = c := by
  simp [mean,Index,Fintype.card_fun,mul_div_cancel_left₀ _ (by positivity : 0 < (J:ℝ)^d).ne']

lemma mean_le {f g : Index d J → ℝ} (h : ∀ v, f v ≤ g v) :
    mean f ≤ mean g := div_le_div_of_nonneg_right (sum_le_sum (fun v _ => h v)) (by positivity)

lemma mean_dist (f g : Index d J → ℝ) : |mean f - mean g| ≤ mean (fun v => |f v - g v|) := by
  rw [mean,mean,mean,← sub_div,← sum_sub_distrib,abs_div,abs_of_nonneg (by positivity : 0 ≤ (J:ℝ)^d)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

def distGrid (J : ℕ) (f : Point d → ℝ) (x y : Point d) :=
  mean (fun v : Index d J => |f (sample v x) - f (sample v y)|)

lemma dist_triangle (J : ℕ) (f : Point d → ℝ) (x y z : Point d) :
    distGrid J f x z ≤ distGrid J f x y + distGrid J f y z := by
  unfold distGrid
  rw [← mean_add]
  exact mean_le fun _ => abs_sub_le _ _ _

def cut (s : Test d) (r : ℝ) (x : Point d) := bit (s.run x r)
def cost (s : Test d) : ℝ := d * (2*(extend s).complexity)

lemma cost_pos (s : Test d) : 0 ≤ cost s := by unfold cost; positivity

lemma vertical_run (s : Test d) (r : ℝ) (x : Point d) (i : Fin d) (u : ℝ) :
    (extend s).run (Function.update (Fin.snoc (α := fun _ => ℝ) x r) i.castSucc u) 0 =
      s.run (Function.update x i u) r := by
  rw [extend_run,Function.update_of_ne i.castSucc_ne_last.symm,Fin.snoc_last]
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [Function.update_of_ne h,Function.update_of_ne (show j.castSucc ≠ i.castSucc from
      fun he => h (Fin.castSucc_injective _ he))]

lemma cut_line (hJ : 0 < J) (s : Test d) (r : ℝ) (x : Point d) (i : Fin d)
    {t u : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (∑ j : Fin J, |cut s r (Function.update x i (((j.val:ℝ)+t)/J)) -
        cut s r (Function.update x i (((j.val:ℝ)+u)/J))|) ≤ 2 * (extend s).complexity := by
  let a (j : Fin J) := ((j.val:ℝ)+t)/J
  let b (j : Fin J) := ((j.val:ℝ)+u)/J
  let bad (j : Fin J) := s.run (Function.update x i (a j)) r ≠ s.run (Function.update x i (b j)) r
  have hc : (univ.filter bad).card ≤ 2 * (extend s).complexity := by
    have h := along_line hJ (extend s) (Fin.snoc (α := fun _ => ℝ) x r) i.castSucc a b
      (fun j => in_cell j ht) (fun j => in_cell j hu)
    simp_rw [vertical_run] at h
    exact h
  refine le_trans (b := ∑ j : Fin J, if bad j then (1:ℝ) else 0) ?_ ?_
  · apply sum_le_sum
    intro j _
    unfold bad a b cut
    cases s.run (Function.update x i (((j.val:ℝ)+t)/J)) r <;>
      cases s.run (Function.update x i (((j.val:ℝ)+u)/J)) r <;> norm_num [bit]
  · rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hc

lemma cut_shift (hJ : 0 < J) (s : Test d) (r : ℝ) (x : Point d) (i : Fin d)
    {t u : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    distGrid J (cut s r) (Function.update x i t) (Function.update x i u) ≤
      2 * (extend s).complexity / (J:ℝ) := by
  have hpos : 0 < (J:ℝ) := by exact_mod_cast hJ
  let F (v : Index d J) := |cut s r (sample v (Function.update x i t)) -
      cut s r (sample v (Function.update x i u))|
  have hb : (J:ℝ) * ∑ v, F v ≤ (J:ℝ)^d * (2*(extend s).complexity:ℝ) := by
    rw [← resample i F]
    refine le_trans (b := ∑ _v : Index d J, (2*(extend s).complexity:ℝ)) ?_ ?_
    · apply sum_le_sum
      intro v _
      simp only [F,sample_update]
      exact cut_line hJ s r (sample v x) i ht hu
    · simp [Index,Fintype.card_fun]
  unfold distGrid mean
  rw [div_le_div_iff₀ (by positivity) hpos,mul_comm _ (J:ℝ),mul_comm _ ((J:ℝ)^d)]
  exact hb

lemma cut_dist (hJ : 0 < J) (s : Test d) (r : ℝ) {x y : Point d} (hx : x ∈ cube d) (hy : y ∈ cube d) :
    distGrid J (cut s r) x y ≤ cost s / J := by
  have bound (T : Finset (Fin d)) :
      distGrid J (cut s r) (T.piecewise x y) y ≤
        (T.card : ℝ) * (2*(extend s).complexity / (J:ℝ)) := by
    induction T using Finset.induction_on with
    | empty => simp [distGrid,mean]
    | @insert i T hi ih =>
      have h := cut_shift hJ s r (T.piecewise x y) i
        (show x i ∈ Set.Icc (0:ℝ) 1 from ⟨hx.1 i,hx.2 i⟩)
        (show T.piecewise x y i ∈ Set.Icc (0:ℝ) 1 by
          simp only [Finset.piecewise,if_neg hi]
          exact ⟨hy.1 i,hy.2 i⟩)
      rw [Function.update_eq_self] at h
      rw [piecewise_insert,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      exact (dist_triangle _ _ _ (T.piecewise x y) _).trans (add_le_add h ih)
  simpa only [piecewise_univ,card_univ,Fintype.card_fin,cost,mul_div_assoc] using bound univ

end PrimePeriods.Quadrature
end

/-!
# The threshold integral for truncated endpoints
-/
noncomputable section
namespace PrimePeriods.Quadrature
open Grid Finset MeasureTheory Vertical
open scoped Classical
variable {d J : ℕ}

def strip (a : ℝ) : ℝ → ℝ := (Set.Ico 0 a).indicator (fun _ => 1)

lemma strip_int (a : ℝ) : Integrable (strip a) := by
  rw [strip,integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const measure_Ico_lt_top.ne

lemma strip_eq {a : ℝ} (ha : 0 ≤ a) : (∫ t, strip a t) = a := by
  rw [strip,integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul,mul_one,
    Measure.real,Real.volume_Ico,sub_zero,ENNReal.toReal_ofReal ha]

lemma strip_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ t, |strip a t - strip b t|) = |a-b| := by
  have one {c e : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (h : e ≤ c) :
      (∫ t, |strip c t - strip e t|) = |c-e| := by
    have hh (t : ℝ) : strip e t ≤ strip c t := by
      by_cases ht : t ∈ Set.Ico 0 e
      · have ht' : t ∈ Set.Ico 0 c := ⟨ht.1,ht.2.trans_le h⟩
        simp [strip,ht,ht']
      · simp [strip,ht,Set.indicator]
        split <;> norm_num
    simp_rw [abs_of_nonneg (sub_nonneg.mpr (hh _))]
    rw [integral_sub (strip_int c) (strip_int e),strip_eq hc,strip_eq he,abs_of_nonneg (sub_nonneg.mpr h)]
  rcases le_total b a with h|h
  · exact one ha hb h
  · simp_rw [abs_sub_comm (strip a _) (strip b _),abs_sub_comm a b]
    exact one hb ha h

def clip (s : Test d) (T : ℝ) (x : Point d) := min T (s.endpoint x)

lemma clipped_strip {s : Test d} (hs : s.interval) (T : ℝ) {x : Point d} (hx : x ∈ cube d) (t : ℝ) :
    strip (clip s T x) t = strip T t * cut s t x := by
  by_cases ht : 0 ≤ t
  · by_cases ht' : t < T
    · simp [strip,clip,cut,bit,Set.indicator,ht,ht',lt_min_iff,(hs x hx).2 t ht]
    · simp [strip,clip,Set.indicator,ht',lt_min_iff]
  · simp [strip,Set.indicator,ht]

lemma clip_dist (hJ : 0 < J) {s : Test d} (hs : s.interval) {T : ℝ} (hT : 0 ≤ T)
    {x y : Point d} (hx : x ∈ cube d) (hy : y ∈ cube d) :
    distGrid J (clip s T) x y ≤ T * (cost s / J) := by
  let f (z : Point d) (v : Index d J) := clip s T (sample v z)
  let g (v : Index d J) (t : ℝ) := |strip (f x v) t - strip (f y v) t|
  have hp (z : Point d) (hz : z ∈ cube d) (v : Index d J) : 0 ≤ f z v :=
    le_min hT (hs _ (grid_mem hJ v hz)).1
  have hi (v : Index d J) : Integrable (g v) :=
    ((strip_int _).sub (strip_int _)).abs
  have hg (v : Index d J) : |f x v - f y v| = ∫ t, g v t :=
    (strip_sub (hp _ hx v) (hp _ hy v)).symm
  have he (t : ℝ) : mean (fun v => g v t) ≤ strip T t * (cost s / J) := by
    have hn : 0 ≤ strip T t := by unfold strip Set.indicator; split <;> norm_num
    have he' (v : Index d J) : g v t =
        strip T t * |cut s t (sample v x) - cut s t (sample v y)| := by
      unfold g f
      rw [clipped_strip hs T (grid_mem hJ v hx),clipped_strip hs T (grid_mem hJ v hy),
        ← mul_sub,abs_mul,abs_of_nonneg hn]
    simp_rw [he']
    rw [mean_mul]
    exact mul_le_mul_of_nonneg_left (cut_dist hJ s t hx hy) hn
  have hf : Integrable (fun t => mean (fun v => g v t)) :=
    (integrable_finsetSum univ (fun v _ => hi v)).div_const _
  have hh := integral_mono hf ((strip_int T).mul_const (cost s / J)) he
  rw [integral_mul_const,strip_eq hT] at hh
  change (∑ v, |f x v - f y v|)/(J:ℝ)^d ≤ _
  simp_rw [hg]
  rw [← integral_finsetSum _ (fun v _ => hi v),← integral_div]
  exact hh

end PrimePeriods.Quadrature
end

/-!
# A global Lipschitz bound, including unbounded imaginary parts
-/
noncomputable section
namespace PrimePeriods.Certificate
open Rounding Term
variable {d : ℕ}

lemma exp_difference (z w : ℂ) (h : ‖Complex.exp w‖ ≤ ‖Complex.exp z‖) :
    ‖Complex.exp z - Complex.exp w‖ ≤ ‖Complex.exp z‖ * (2 * ‖z-w‖) := by
  by_cases hu : ‖w-z‖ ≤ 1
  · rw [norm_sub_rev,norm_sub_rev z w]
    have he : Complex.exp w - Complex.exp z = Complex.exp z * (Complex.exp (w-z)-1) := by
      rw [mul_sub,← Complex.exp_add,show z+(w-z) = w by ring,mul_one]
    rw [he,norm_mul]
    exact mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hu) (norm_nonneg _)
  · rw [norm_sub_rev z w]
    refine (norm_sub_le _ _).trans ?_
    have ht := le_of_not_ge hu
    linarith [le_mul_of_one_le_right (norm_nonneg (Complex.exp z)) ht]

def lipschitz (u : Term d) := u.envelope * (2+(u.m:ℝ))
lemma lip_pos (u : Term d) : 0 ≤ lipschitz u :=
  mul_nonneg (envelope_nonneg _) (by positivity)

lemma value_le (u : Term d) {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (b e : ℝ) :
    |value u a b - value u c e| ≤ lipschitz u * (|a-c| + |b-e|) := by
  let z := u.z a b
  let w := u.z c e
  let s := |a-c| + |b-e|
  have hs : 0 ≤ s := by unfold s; positivity
  have hc := ha.trans hac
  have hz : ‖Complex.exp z‖ = Real.exp (u.H - a) := by simp [z,Term.z,Complex.norm_exp]
  have hw : ‖Complex.exp w‖ = Real.exp (u.H - c) := by simp [w,Term.z,Complex.norm_exp]
  have he : ‖Complex.exp w‖ ≤ ‖Complex.exp z‖ := by rw [hz,hw,Real.exp_le_exp]; linarith
  have hzw : ‖z-w‖ ≤ s := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hr : (z-w).re = -(a-c) := by simp [z,w,Term.z]
    have hi : (z-w).im = b-e := by simp [z,w,Term.z]
    rw [hr,hi,abs_neg]
  have hv : (1+a)^u.m * |u.component (Complex.exp z) - u.component (Complex.exp w)| ≤
      u.envelope * (2*s) := by
    refine (mul_le_mul_of_nonneg_left ((component_sub _ _ _).trans
      ((exp_difference z w he).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hzw (by norm_num)) (norm_nonneg _)))) (by positivity)).trans ?_
    rw [hz,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (amplitude _ ha) (by positivity)
  have ht : |(1+a)^u.m - (1+c)^u.m| * |u.component (Complex.exp w)| ≤
      u.envelope * (s*u.m) := by
    have hh := abs_pow_sub_pow_le (1+a) (1+c) u.m
    rw [add_sub_add_left_eq_sub,abs_of_pos (by positivity : 0 < 1+a),
      abs_of_pos (by positivity : 0 < 1+c),max_eq_right (by linarith : 1+a ≤ 1+c)] at hh
    have hl := pow_le_pow_right₀ (by linarith : 1 ≤ 1+c) (Nat.sub_le u.m 1)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_right (show |a-c| ≤ s from
      le_add_of_nonneg_right (abs_nonneg _)) (Nat.cast_nonneg u.m)) hl (by positivity) (by positivity)
    refine (mul_le_mul (hh.trans h1) (component_le _ _) (abs_nonneg _) (by positivity)).trans ?_
    rw [hw,mul_assoc,mul_comm (s*↑u.m)]
    exact mul_le_mul_of_nonneg_right (amplitude _ hc) (by positivity)
  unfold value lipschitz
  refine (abs_sub_le _ ((1+a)^u.m * u.component (Complex.exp w)) _).trans ?_
  change |(1+a)^u.m * u.component (Complex.exp z) - _| +
    |_ - (1+c)^u.m * u.component (Complex.exp w)| ≤ _ * s
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (1+a)^u.m)]
  exact (add_le_add hv ht).trans_eq (by ring)

theorem value_lip (u : Term d) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (b e : ℝ) :
    |value u a b - value u c e| ≤ lipschitz u * (|a-c| + |b-e|) := by
  rcases le_total a c with h|h
  · exact value_le u ha h b e
  · rw [abs_sub_comm,abs_sub_comm a c,abs_sub_comm b e]
    exact value_le u hc h e b

end PrimePeriods.Certificate
end

/-!
# Measurability and absolute integrability of exponential scores
-/
noncomputable section
namespace PrimePeriods.Quadrature
open Grid MeasureTheory Certificate Term
open scoped Classical
variable {d : ℕ} {C : Family}

def endpoint (s : Test d) := (cube d).indicator s.endpoint

lemma endpoint_eq (s : Test d) {x : Point d} (hx : x ∈ cube d) :
    endpoint s x = s.endpoint x := Set.indicator_of_mem hx _

lemma endpoint_nonneg {s : Test d} (hs : s.interval) (x : Point d) :
    0 ≤ endpoint s x := by
  by_cases hx : x ∈ cube d
  · rw [endpoint_eq _ hx]
    exact (hs x hx).1
  · simp [endpoint,hx]

lemma endpoint_measurable {s : Test d} (hs : s.interval) : Measurable (endpoint s) := by
  apply measurable_of_Ioi
  intro t
  by_cases ht : 0 ≤ t
  · let e (x : Point d) : Point (d+1) := Fin.snoc (α := fun _ => ℝ) x t
    have hm : Measurable e := by
      apply measurable_pi_lambda
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [e,measurable_const]
      · simp [e,measurable_pi_apply]
    have he : endpoint s ⁻¹' Set.Ioi t =
        cube d ∩ e ⁻¹' {x | (extend s).run x 0 = true} := by
      ext x
      by_cases hx : x ∈ cube d
      · simp [endpoint_eq _ hx,hx,e,extend_run,(hs x hx).2 t ht]
      · simp [endpoint,hx,not_lt.mpr ht]
    rw [he]
    exact (show MeasurableSet (cube d) from measurableSet_Icc).inter
      (hm (sign_measurable _))
  · have hh : endpoint s ⁻¹' Set.Ioi t = Set.univ :=
      Set.eq_univ_of_forall (fun x => lt_of_lt_of_le (lt_of_not_ge ht) (endpoint_nonneg hs x))
    rw [hh]
    exact MeasurableSet.univ

def exact (u : Term d) (x : Point d) := u.mult x * value u (endpoint u.A x) (endpoint u.B x)

lemma exact_eq (u : Term d) {x : Point d} (hx : x ∈ cube d) :
    exact u x = u.exactScore x := by
  rw [exact,endpoint_eq _ hx,endpoint_eq _ hx]
  rfl

def boundTerm (u : Term d) := |(u.c:ℝ)| * u.envelope
lemma bound_nonneg (u : Term d) : 0 ≤ boundTerm u := mul_nonneg (abs_nonneg _) (envelope_nonneg _)

lemma mult_le (u : Term d) (x : Point d) : |u.mult x| ≤ |(u.c:ℝ)| := by
  cases h : u.region.run x 0 <;> simp [Term.mult,h,bit]

theorem nice_exact {u : Term d} (hu : u.valid C) : Nice (exact u) := by
  refine ⟨?_,boundTerm u,fun x => ?_⟩
  · have ha := endpoint_measurable hu.1
    have hb := endpoint_measurable hu.2.1
    have hm : Measurable u.mult :=
      measurable_const.mul (nice_indicator u.region).1
    have he : Measurable (fun x => u.z (endpoint u.A x) (endpoint u.B x)) := by
      unfold Term.z
      fun_prop
    have hc : Measurable u.component := by
      unfold Term.component
      cases h : u.imag <;> simp only [h,Bool.false_eq_true,if_false,if_true]
      · exact Complex.continuous_re.measurable
      · exact Complex.continuous_im.measurable
    exact hm.mul (((measurable_const.add ha).pow_const u.m).mul
      (hc.comp (Complex.continuous_exp.measurable.comp he)))
  · rw [Real.norm_eq_abs,exact,abs_mul]
    exact mul_le_mul (mult_le _ _) (bound u (endpoint_nonneg hu.1 x) _) (abs_nonneg _) (abs_nonneg _)

lemma exact_bound {u : Term d} (hu : u.valid C) {x : Point d} (hx : x ∈ cube d) :
    |u.exactScore x| ≤ boundTerm u := by
  rw [Term.exactScore,abs_mul]
  exact mul_le_mul (mult_le _ _) (bound u (hu.1 x hx).1 _) (abs_nonneg _) (abs_nonneg _)

theorem score_integrable {ts : List (Term d)} (h : ∀ u ∈ ts, u.valid C) :
    IntegrableOn (score ts) (cube d) := by
  induction ts with
  | nil => exact integrable_zero _ _ _
  | cons u ts ih =>
    have hu := nice_exact (h u (by simp))
    have hi : IntegrableOn u.exactScore (cube d) := (hu.integrable (cube_finite _)).congr_fun
      (fun x hx => exact_eq u hx) measurableSet_Icc
    exact hi.add (ih fun v hv => h v (List.mem_cons_of_mem u hv))

end PrimePeriods.Quadrature
end

/-!
# Comparing clipped endpoints and counting tail samples
-/
noncomputable section
namespace PrimePeriods.Quadrature
open Grid Vertical MeasureTheory
open scoped Classical
variable {d n J : ℕ}

def displacement (s : Test d) (N : ℕ) (x y : Point d) :=
  |clip s N x - clip s N y| + cut s N x + cut s N y

lemma cut_pos (s : Test d) (r : ℝ) (x : Point d) : 0 ≤ cut s r x := (bit_bounds _).1

lemma disp_pos (s : Test d) (N : ℕ) (x y : Point d) : 0 ≤ displacement s N x y :=
  add_nonneg (add_nonneg (abs_nonneg _) (cut_pos _ _ _)) (cut_pos _ _ _)

lemma disp_lt {s : Test d} (hs : s.interval) (N : ℕ)
    {x y : Point d} (hx : x ∈ cube d) (hy : y ∈ cube d)
    (h : displacement s N x y < 1) :
    s.endpoint x ≤ N ∧ s.endpoint y ≤ N ∧
    |s.endpoint x - s.endpoint y| ≤ displacement s N x y := by
  have hx' : s.endpoint x ≤ N := by
    by_contra! hh
    have he : cut s N x = 1 := by simp [cut,bit,((hs x hx).2 N (by positivity)).mpr hh]
    unfold displacement at h
    linarith [cut_pos s N y,abs_nonneg (clip s N x - clip s N y)]
  have hy' : s.endpoint y ≤ N := by
    by_contra! hh
    have he : cut s N y = 1 := by simp [cut,bit,((hs y hy).2 N (by positivity)).mpr hh]
    unfold displacement at h
    linarith [cut_pos s N x,abs_nonneg (clip s N x - clip s N y)]
  refine ⟨hx',hy',?_⟩
  rw [displacement,clip,clip,min_eq_right hx',min_eq_right hy']
  linarith [cut_pos s N x,cut_pos s N y]

def simpleCost (s : Test d) : ℝ := d * (2*s.complexity)
lemma simple_nonneg (s : Test d) : 0 ≤ simpleCost s := by unfold simpleCost; positivity

lemma cut_count (hJ : 0 < J) {s : Test d} (hs : s.interval) (N : ℕ)
    {x : Point d} (hx : x ∈ cube d) :
    mean (fun v : Index d J => cut s N (sample v x)) ≤
      simpleCost s / J + volume.real (tailSet s N) := by
  have h := sign_rate (freeze N s) J hJ x hx
  rw [← signVolume_eq,← tail_eq hs,freeze_size] at h
  have he : cut s N = indicator (freeze N s) := by ext z; simp [cut,indicator,freeze_run]
  rw [he]
  exact sub_le_iff_le_add.mp (abs_le.mp h).2

def DispRate (s : Test d) (L : ℕ) : Prop :=
  ∀ n J : ℕ, 2 ≤ n → n^(L+1) ≤ J → ∀ x ∈ cube d, ∀ y ∈ cube d,
    mean (fun v : Index d J => displacement s (n^L) (sample v x) (sample v y)) ≤
      (cost s + 4*simpleCost s) / n

lemma displacement_rate {s : Test d} (hs : s.interval) :
    ∃ L : ℕ, 0 < L ∧ DispRate s L := by
  obtain ⟨L,hL,h⟩ := tail_grid hs
  refine ⟨L,hL,?_⟩
  intro n J hn hJ x hx y hy
  have h0 : 0 < n := by omega
  have h1 : n ≤ J :=
    (show n ≤ n^(L+1) by simpa using Nat.pow_le_pow_right h0 (show 1 ≤ L+1 by omega)).trans hJ
  have hj : 0 < J := h0.trans_le h1
  have hT (z : Point d) (hz : z ∈ cube d) :
      mean (fun v : Index d J => cut s (n^L:ℕ) (sample v z)) ≤ simpleCost s / n + simpleCost s / n := by
    refine (cut_count hj hs _ hz).trans (add_le_add
      (div_le_div_of_nonneg_left (simple_nonneg s) (by positivity) (by exact_mod_cast h1)) ?_)
    rw [Nat.cast_pow]
    exact h n hn
  have hc : distGrid J (clip s ((n^L:ℕ):ℝ)) x y ≤ cost s / n := by
    refine (clip_dist hj hs (Nat.cast_nonneg _) hx hy).trans ?_
    have h' : (n:ℝ)^L*n ≤ J := by exact_mod_cast (show n^L*n ≤ J by rwa [← pow_succ])
    rw [Nat.cast_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h' (cost_pos s))
  unfold displacement
  rw [mean_add,mean_add]
  exact (add_le_add (add_le_add hc (hT x hx)) (hT y hy)).trans_eq (by ring)

end PrimePeriods.Quadrature
end

/-!
# Comparing a computed or exact term with the exact term at another shift
-/
noncomputable section
namespace PrimePeriods.Quadrature
open Grid Vertical Certificate Rounding Term
variable {d k : ℕ} {C : Family}

def computed (r : Bool) (k : ℕ) (u : Term d) (x : Point d) :=
  if r then u.gridScore k x else u.exactScore x

def motion (u : Term d) (A B : ℕ) (x y : Point d) :=
  |cut u.region 0 x - cut u.region 0 y| +
    (displacement u.A A x y + displacement u.B B x y)

def coefficient (u : Term d) := 2*boundTerm u + |(u.c:ℝ)| * lipschitz u
lemma coefficient_nonneg (u : Term d) : 0 ≤ coefficient u :=
  add_nonneg (mul_nonneg (by norm_num) (bound_nonneg _)) (mul_nonneg (abs_nonneg _) (lip_pos _))

lemma error_nonneg (u : Term d) : 0 ≤ errorConst u :=
  mul_nonneg (abs_nonneg _) (radius_nonneg _)

lemma motion_nonneg (u : Term d) (A B : ℕ) (x y : Point d) : 0 ≤ motion u A B x y :=
  add_nonneg (abs_nonneg _) (add_nonneg (disp_pos _ _ _ _) (disp_pos _ _ _ _))

lemma kept {u : Term d} (hu : u.valid C) (r : Bool)
    {x : Point d} (hx : x ∈ cube d) (hM : 44 ≤ (2:ℝ)^k) (hH : (u.H:ℝ) ≤ (2:ℝ)^k)
    (hA : u.A.endpoint x ≤ (2:ℝ)^k) (hB : u.B.endpoint x ^ 2 ≤ (2:ℝ)^k) :
    |computed r k u x - u.exactScore x| ≤ errorConst u / ((2:ℝ)^k)^3 := by
  cases r
  · simp only [computed,Bool.false_eq_true,if_false,sub_self,abs_zero]
    exact div_nonneg (error_nonneg _) (by positivity)
  · exact retained_score u k x (hu.1 x hx).1 (hu.2.1 x hx).1 hM hH hA hB

lemma computed_bound {u : Term d} (hu : u.valid C) (r : Bool)
    {x : Point d} (hx : x ∈ cube d) (hM : 44 ≤ (2:ℝ)^k) (hH : (u.H:ℝ) ≤ (2:ℝ)^k) :
    |computed r k u x| ≤ errorConst u / ((2:ℝ)^k)^3 + boundTerm u := by
  by_cases hh : (2:ℝ)^k < u.A.endpoint x ∨ (2:ℝ)^k < u.B.endpoint x ^ 2
  · have hh' : 0 ≤ errorConst u / ((2:ℝ)^k)^3 := div_nonneg (error_nonneg _) (by positivity)
    cases r
    · exact (exact_bound hu hx).trans (le_add_of_nonneg_left hh')
    · simp only [computed,if_true,Term.gridScore,if_pos hh,abs_zero]
      exact add_nonneg hh' (bound_nonneg _)
  · push_neg at hh
    have hg := kept hu r hx hM hH hh.1 hh.2
    simpa only [sub_zero] using (abs_sub_le (computed r k u x) (u.exactScore x) 0).trans
      (add_le_add hg (by simpa using exact_bound hu hx : |u.exactScore x - 0| ≤ boundTerm u))

lemma point_estimate {u : Term d} (hu : u.valid C) (r : Bool)
    {x y : Point d} (hx : x ∈ cube d) (hy : y ∈ cube d)
    (hM : 44 ≤ (2:ℝ)^k) (hH : (u.H:ℝ) ≤ (2:ℝ)^k)
    {A B : ℕ} (hA : (A:ℝ) ≤ (2:ℝ)^k) (hB : (B:ℝ)^2 ≤ (2:ℝ)^k) :
    |computed r k u x - u.exactScore y| ≤
      errorConst u / ((2:ℝ)^k)^3 + coefficient u * motion u A B x y := by
  have ha := disp_pos u.A A x y
  have hb := disp_pos u.B B x y
  have hr := abs_nonneg (cut u.region 0 x - cut u.region 0 y)
  have hc := mul_nonneg (abs_nonneg (u.c:ℝ)) (lip_pos u)
  have h0 := bound_nonneg u
  by_cases h : motion u A B x y < 1
  · unfold motion at h
    obtain ⟨ax,_,da⟩ := disp_lt hu.1 A hx hy (by linarith)
    obtain ⟨bx,_,db⟩ := disp_lt hu.2.1 B hx hy (by linarith)
    have he : u.mult x = u.mult y := by
      have hh : |cut u.region 0 x - cut u.region 0 y| < 1 := by linarith
      cases h1 : u.region.run x 0 <;> cases h2 : u.region.run y 0 <;>
        simp [mult,h1,h2] <;> norm_num [cut,bit,h1,h2] at hh
    have hk := kept hu r hx hM hH (ax.trans hA)
      ((pow_le_pow_left₀ (hu.2.1 x hx).1 bx 2).trans hB)
    refine (abs_sub_le _ (u.exactScore x) _).trans (add_le_add hk ?_)
    change |u.mult x * value u (u.A.endpoint x) (u.B.endpoint x) -
      u.mult y * value u (u.A.endpoint y) (u.B.endpoint y)| ≤ _
    rw [← he,← mul_sub,abs_mul]
    have hl := value_lip u (hu.1 x hx).1 (hu.1 y hy).1 (u.B.endpoint x) (u.B.endpoint y)
    refine (mul_le_mul (mult_le _ _) hl (abs_nonneg _) (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_left (by positivity : 0 ≤ 2*boundTerm u))
      ((add_le_add da db).trans (le_add_of_nonneg_left hr)) (by positivity) (coefficient_nonneg u)
  · have hlo := le_mul_of_one_le_right (coefficient_nonneg u) (le_of_not_gt h)
    have hk := computed_bound hu r hx hM hH
    have hh := abs_sub (computed r k u x) (u.exactScore y)
    unfold coefficient at *
    linarith [exact_bound hu hy]

end PrimePeriods.Quadrature
end

/-!
# A uniform modulus for the entire exponential list

The auxiliary integer n controls precision. It suffices that the grid
side be at least n^D, for a fixed positive D depending on the list.
-/
noncomputable section
namespace PrimePeriods.Quadrature
open Grid Vertical Rounding MeasureTheory
variable {d : ℕ} {C : Family}

def displacementCost (s : Test d) := cost s + 4*simpleCost s

def Compare (f : Bool → ℕ → Point d → ℝ) (g : Point d → ℝ) : Prop :=
  ∃ (D N : ℕ) (K : ℝ), 0 < D ∧ 2 ≤ N ∧ 0 < K ∧
    ∀ n : ℕ, N ≤ n → ∀ k : ℕ, n^D ≤ 2^k → ∀ r : Bool, ∀ x ∈ cube d, ∀ y ∈ cube d,
      mean (fun v : Index d (2^k) => |f r k (sample v x) - g (sample v y)|) ≤ K / n

lemma lower_power {D n k : ℕ} (hD : 0 < D) (hn : 2 ≤ n) (hk : n^D ≤ 2^k) :
    n ≤ 2^k := by
  simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < n) hD).trans hk

theorem term_rate {u : Term d} (hu : u.valid C) :
    Compare (fun r k => computed r k u) u.exactScore := by
  obtain ⟨A,hA,hda⟩ := displacement_rate hu.1
  obtain ⟨B,hB,hdb⟩ := displacement_rate hu.2.1
  let D := A + 2*B + 2
  let K := cost u.region + (displacementCost u.A + displacementCost u.B)
  have hc : 0 ≤ K := by
    unfold K displacementCost
    have := cost_pos u.region
    have := cost_pos u.A
    have := cost_pos u.B
    have := simple_nonneg u.A
    have := simple_nonneg u.B
    positivity
  have hd : 0 < D := by unfold D; omega
  refine ⟨D,u.H+44,errorConst u + coefficient u*K + 1,hd,by omega,?_,?_⟩
  · have := coefficient_nonneg u
    have := error_nonneg u
    positivity
  intro n hn k hk r x hx y hy
  have hn' : 2 ≤ n := by omega
  have hnp : 0 < n := by omega
  have hJ : 0 < (2:ℕ)^k := by positivity
  have hi := lower_power hd hn' hk
  have hj : (n:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hi
  have hM : 44 ≤ (2:ℝ)^k := by exact_mod_cast (show 44 ≤ (2:ℕ)^k by omega)
  have hH : (u.H:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast (show u.H ≤ (2:ℕ)^k by omega)
  have hl (m : ℕ) (hm : m ≤ D) := (Nat.pow_le_pow_right hnp hm).trans hk
  have hA' : ((n^A:ℕ):ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hl A (by unfold D; omega)
  have hB' : ((n^B:ℕ):ℝ)^2 ≤ (2:ℝ)^k := by
    exact_mod_cast (show (n^B)^2 ≤ (2:ℕ)^k by rw [← pow_mul]; exact hl _ (by unfold D; omega))
  have hr := cut_dist hJ u.region 0 hx hy
  have hr' := hr.trans (div_le_div_of_nonneg_left (cost_pos _)
    (by positivity : 0 < (n:ℝ)) (by exact_mod_cast hi))
  have ha := hda n _ hn' (hl _ (by unfold D; omega)) x hx y hy
  have hb := hdb n _ hn' (hl _ (by unfold D; omega)) x hx y hy
  have hmo : mean (fun v : Index d (2^k) => motion u (n^A) (n^B) (sample v x) (sample v y)) ≤ K/n := by
    unfold motion K displacementCost
    rw [mean_add,mean_add,add_div,add_div (cost u.A + 4 * simpleCost u.A)]
    exact add_le_add hr' (add_le_add ha hb)
  refine (mean_le (fun v : Index d (2^k) => point_estimate hu r
    (grid_mem hJ v hx) (grid_mem hJ v hy) hM hH hA' hB')).trans ?_
  rw [mean_add,mean_const hJ,mean_mul]
  have hw : (n:ℝ) ≤ ((2:ℝ)^k)^3 :=
    hj.trans (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ (2:ℝ)^k) (by decide : 1 ≤ 3))
  refine (add_le_add (div_le_div_of_nonneg_left (error_nonneg u) (by positivity) hw)
    (mul_le_mul_of_nonneg_left hmo (coefficient_nonneg _))).trans ?_
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

def approxList (ts : List (Term d)) (r : Bool) (k : ℕ) (x : Point d) :=
  total ts (fun u => computed r k u x)

lemma approx_false (ts : List (Term d)) (k : ℕ) : approxList ts false k = score ts := by
  ext x
  simp [approxList,score,computed]

theorem list_rate {ts : List (Term d)} (h : ∀ u ∈ ts, u.valid C) :
    Compare (approxList ts) (score ts) := by
  induction ts with
  | nil =>
    refine ⟨1,2,1,by decide,le_rfl,by norm_num,?_⟩
    intro n hn k _ r x _ y _
    simp only [approxList,score,total,List.map_nil,List.sum_nil,sub_self,abs_zero,
      mean,Finset.sum_const_zero,zero_div]
    positivity
  | cons u ts ih =>
    obtain ⟨D,N,K,hd,hn,hk,h1⟩ := term_rate (h u (by simp))
    obtain ⟨E,M,L,_,_,hl,h2⟩ := ih (fun v hv => h v (List.mem_cons_of_mem u hv))
    refine ⟨max D E,max N M,K+L,by omega,by omega,by positivity,?_⟩
    intro n hn' k hJ r x hx y hy
    have ha := h1 n (by omega) k ((Nat.pow_le_pow_right (by omega : 0 < n)
      (le_max_left D E)).trans hJ) r x hx y hy
    have hb := h2 n (by omega) k ((Nat.pow_le_pow_right (by omega : 0 < n)
      (le_max_right D E)).trans hJ) r x hx y hy
    rw [add_div]
    refine le_trans ?_ (add_le_add ha hb)
    rw [← mean_add]
    apply mean_le
    intro v
    simp only [approxList,score,total,List.map_cons,List.sum_cons,add_sub_add_comm]
    exact abs_add_le _ _

end PrimePeriods.Quadrature
end

/-!
# From bounds on individual shifts to bounds on the integral
-/
noncomputable section
namespace PrimePeriods.Quadrature
open Grid Vertical MeasureTheory
variable {d J : ℕ} {C : Family}

def corrected (ts : List (Term d)) (x : Point d) := total ts (fun u => exact u x)

lemma corrected_nice {ts : List (Term d)} (h : ∀ u ∈ ts, u.valid C) : Nice (corrected ts) := by
  induction ts with
  | nil => exact ⟨measurable_const,0,by simp [corrected,total]⟩
  | cons u ts ih => exact (nice_exact (h u (by simp))).add (ih fun v hv => h v (List.mem_cons_of_mem u hv))

lemma corrected_eq (ts : List (Term d)) {x : Point d} (hx : x ∈ cube d) :
    corrected ts x = score ts x := by simp only [corrected,total,score,exact_eq _ hx]

theorem mean_integral {ts : List (Term d)} (h : ∀ u ∈ ts, u.valid C) (hJ : 0 < J)
    {c K : ℝ} (hb : ∀ y ∈ cube d, |c - mean (fun v : Index d J => score ts (sample v y))| ≤ K) :
    |c - integralValue ts| ≤ K := by
  have hn := corrected_nice h
  have hc : IntegrableOn (fun _ => c) (cube d) :=
    integrableOn_const (cube_finite _).ne
  have he := norm_setIntegral_le_of_norm_le_const
    (f := fun y => c - average J (corrected ts) y) (C := K) (cube_finite d)
    (fun y hy => by
      rw [Real.norm_eq_abs]
      change |c - mean (fun v : Index d J => corrected ts (sample v y))| ≤ K
      simp_rw [corrected_eq ts (grid_mem hJ _ hy)]
      exact hb y hy)
  have heq : (∫ x in cube d, corrected ts x) = integralValue ts :=
    setIntegral_congr_fun (show MeasurableSet (cube d) from measurableSet_Icc) fun _ hx => corrected_eq ts hx
  rw [integral_sub hc (average_integrable hn J),setIntegral_const,
    preserve hJ hn,volume_real,smul_eq_mul,one_mul,mul_one,Real.norm_eq_abs,heq] at he
  exact he

theorem raw_modulus {ts : List (Term d)} (h : ∀ u ∈ ts, u.valid C) :
    ∃ (D N : ℕ) (K : ℝ), 0 < D ∧ 2 ≤ N ∧ 0 < K ∧
    ∀ n : ℕ, N ≤ n → ∀ k : ℕ, n^D ≤ 2^k → ∀ r : Bool, ∀ x ∈ cube d,
      |average (2^k) (approxList ts r k) x - integralValue ts| ≤ K / n := by
  obtain ⟨D,N,K,hd,hn,hk,hc⟩ := list_rate h
  refine ⟨D,N,K,hd,hn,hk,?_⟩
  intro n hn' k hj r x hx
  apply mean_integral h (by positivity : 0 < (2:ℕ)^k)
  intro y hy
  exact (mean_dist (fun v : Index d (2^k) => approxList ts r k (sample v x)) _).trans
    (hc n hn' k hj r x hx y hy)

end PrimePeriods.Quadrature
end

/-!
# The independent final coordinate, including clipping at 0 and 1

The score q can lie outside [0,1]. Only the comparison target a has
to be in that interval.
-/
noncomputable section
namespace PrimePeriods.Quadrature
open Grid Finset MeasureTheory
open scoped Classical
variable {d J k : ℕ}

def fraction (J : ℕ) (q : ℝ) :=
  (∑ j : Fin J, bit (decide (((j.val:ℝ)+1/2)/J < q))) / (J:ℝ)

lemma card_upper (S : Finset (Fin J)) (f : Fin J → Fin J) (hi : Function.Injective f)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ j ∈ S, ((f j).val:ℝ) ≤ r) :
    (S.card:ℝ) ≤ r+1 := by
  have hc : S.card ≤ (range (⌊r⌋₊+1)).card :=
    card_le_card_of_injOn (fun j => (f j).val)
      (fun j hj => mem_range.mpr (Nat.lt_succ.mpr (Nat.le_floor (h j hj))))
      (fun _ _ _ _ he => hi (Fin.ext he))
  rw [card_range] at hc
  exact le_trans (by exact_mod_cast hc : (S.card:ℝ) ≤ (⌊r⌋₊:ℝ)+1)
    (add_le_add (Nat.floor_le hr) le_rfl)

lemma fraction_error (hJ : 0 < J) (q : ℝ) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    |fraction J q - a| ≤ |q-a| + 1/J := by
  let S := univ.filter (fun j : Fin J => ((j.val:ℝ)+1/2)/J < q)
  have he : fraction J q = (S.card:ℝ)/J := by
    simp [fraction,bit,S,← sum_filter]
  have hj : 0 < (J:ℝ) := by positivity
  have hh : q ≤ a + |q-a| := by linarith [le_abs_self (q-a)]
  have hl : a - |q-a| ≤ q := by linarith [neg_le_abs (q-a)]
  have hu : (S.card:ℝ) ≤ (a+|q-a|)*J+1 := by
    refine card_upper S id Function.injective_id (mul_nonneg (add_nonneg ha.1 (abs_nonneg _)) hj.le) ?_
    intro j h
    have hc := (div_lt_iff₀ hj).mp (mem_filter.mp h).2
    change (j.val:ℝ) ≤ _
    linarith [mul_le_mul_of_nonneg_right hh hj.le]
  have hd : ((Sᶜ.card:ℕ):ℝ) ≤ (1-a+|q-a|)*J+1 := by
    refine card_upper Sᶜ Fin.rev Fin.rev_injective
      (mul_nonneg (add_nonneg (sub_nonneg.mpr ha.2) (abs_nonneg _)) hj.le) ?_
    intro j h
    have hc : q ≤ ((j.val:ℝ)+1/2)/J := le_of_not_gt (fun hf =>
      (mem_compl.mp h) (mem_filter.mpr ⟨mem_univ _,hf⟩))
    have ht : (j.rev.val:ℝ) + (j.val + 1:ℝ) = J := by
      exact_mod_cast (show j.rev.val + (j.val+1) = J by rw [Fin.val_rev]; omega)
    linarith [(le_div_iff₀ hj).mp hc,mul_le_mul_of_nonneg_right hl hj.le]
  have hs : (Sᶜ.card:ℝ) + S.card = J := by
    exact_mod_cast (show Sᶜ.card + S.card = J by
      rw [card_compl,Fintype.card_fin,Nat.sub_add_cancel (by simpa using card_le_univ S)])
  rw [he,abs_le]
  constructor <;> field_simp <;> linarith

theorem binary_fraction (f : Point d → ℝ) (k : ℕ) :
    Walsh.mean (fun w : Word ((d+1)*k) =>
      decide (midpoint w k d < f (fun i => midpoint w k i.val))) =
    mean (fun v : Index d (2^k) => fraction (2^k) (f (sample v (center d)))) := by
  let J := 2^k
  let e := (Fin.snocEquiv (fun _ : Fin (d+1) => Fin J)).symm
  let b := (Equiv.ofBijective address (address_bijective (d := d+1) (k := k))).trans e
  let g (p : Fin J × Index d J) :=
    bit (decide (((p.1.val:ℝ)+1/2)/J < f (sample p.2 (center d))))
  have he : (∑ w : Word ((d+1)*k), bit (decide
      (midpoint w k d < f (fun i => midpoint w k i.val)))) = ∑ p, g p := by
    apply Fintype.sum_equiv b
    intro w
    have h1 (i : Fin d) : midpoint w k i.val = sample (address w) (center (d+1)) i.castSucc :=
      address_sample w i.castSucc
    have h2 : midpoint w k d = sample (address w) (center (d+1)) (Fin.last d) :=
      address_sample w (Fin.last d)
    simp_rw [h1,h2]
    rfl
  unfold Walsh.mean mean fraction
  rw [he,Fintype.sum_prod_type,sum_comm,← Finset.sum_div,div_div]
  have hc : (2:ℝ)^((d+1)*k) = ((2^k:ℕ):ℝ) * ((2^k:ℕ):ℝ)^d := by
    push_cast
    rw [mul_comm (d+1) k,pow_mul,pow_succ,mul_comm]
  rw [hc]

end PrimePeriods.Quadrature
end

/-!
# Power saving for the actual rounded acceptance test in both exponential families

The comparison with the last digit permits a computed score outside
the unit interval. The exact score lies inside by the certificate.
-/
noncomputable section
namespace PrimePeriods.Quadrature
open Grid Vertical Certificate Filter
variable {d : ℕ} {C : Family}

def accepted (ts : List (Term d)) (k : ℕ) :=
  Walsh.mean (fun w : Word ((d+1)*k) =>
    (Body.exponential ts).evaluate k (fun i => midpoint w k i.val) (midpoint w k d))

theorem acceptance_modulus {ts : List (Term d)} (h : Body.valid C (.exponential ts)) :
    ∃ (D N : ℕ) (K : ℝ), 0 < D ∧ 2 ≤ N ∧ 0 < K ∧
    ∀ n : ℕ, N ≤ n → ∀ k : ℕ, n^D ≤ 2^k →
      |accepted ts k - integralValue ts| ≤ K/n := by
  obtain ⟨D,N,K,hd,hn,hk,hc⟩ := list_rate h.2.1
  refine ⟨D,N,K+1,hd,hn,by positivity,?_⟩
  intro n hn' k hj
  have hJ : 0 < (2:ℕ)^k := by positivity
  have hnp : 0 < n := by omega
  have hle := lower_power hd (hn.trans hn') hj
  apply mean_integral h.2.1 hJ
  intro y hy
  let f := approxList ts true k
  change |Walsh.mean (fun w : Word ((d+1)*k) =>
      decide (midpoint w k d < f (fun i => midpoint w k i.val))) - _| ≤ _
  rw [binary_fraction]
  refine (mean_dist _ _).trans ?_
  have he (v : Index d (2^k)) := fraction_error hJ (f (sample v (center d)))
    (range_sound h _ (grid_mem hJ v hy))
  refine (mean_le he).trans ?_
  rw [mean_add,mean_const hJ,add_div]
  exact add_le_add (hc n hn' k hj true _ (center_mem _) y hy)
    (div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast hle))

lemma power_modulus {D N : ℕ} {K : ℝ} (hd : 0 < D) (hn : 2 ≤ N) (hk : 0 < K)
    {M : ℕ} (hm : N^D ≤ M) {a : ℝ} (ha : ∀ n : ℕ, N ≤ n → n^D ≤ M → a ≤ K/n) :
    a ≤ (2*K) * (M:ℝ) ^ (- (D:ℝ)⁻¹) := by
  have hmp : 0 < M := (pow_pos (by omega : 0 < N) _).trans_le hm
  let R := (M:ℝ) ^ (D:ℝ)⁻¹
  have hr : R^D = (M:ℝ) := Real.rpow_inv_natCast_pow (by positivity) hd.ne'
  have hrp : 0 < R := by unfold R; positivity
  have hrn : (N:ℝ) ≤ R := by
    by_contra! hh
    have hl := pow_lt_pow_left₀ hh hrp.le hd.ne'
    rw [hr] at hl
    exact (not_lt.mpr (by exact_mod_cast hm : (N:ℝ)^D ≤ M)) hl
  let n := ⌊R⌋₊
  have h1 : N ≤ n := Nat.le_floor hrn
  have h2 : n^D ≤ M := by
    exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg n) (Nat.floor_le hrp.le) D).trans_eq hr
  have h3 : (2:ℝ) ≤ n := by exact_mod_cast hn.trans h1
  refine (ha n h1 h2).trans ?_
  rw [Real.rpow_neg (Nat.cast_nonneg M),← div_eq_mul_inv]
  change _ ≤ _ / R
  rw [div_le_div_iff₀ (by linarith : 0 < (n:ℝ)) hrp]
  have hb : R ≤ 2 * (n:ℝ) := by linarith [show R < (n:ℝ)+1 from Nat.lt_floor_add_one R]
  exact (mul_le_mul_of_nonneg_left hb hk.le).trans_eq (by ring)

end PrimePeriods.Quadrature

namespace PrimePeriods
open Grid Quadrature Filter

theorem all_midpoint (C : Family) : MidpointEstimate C := by
  rintro ⟨d,hd,b,hb⟩
  cases b with
  | ordinary s =>
    change C = .ordinary at hb
    subst C
    exact ordinary_midpoint _
  | constant b =>
    refine ⟨1,1,by norm_num,by norm_num,?_⟩
    filter_upwards [eventually_ge_atTop (2*(d+1))] with h hh
    rw [beta_positive (⟨d,hd,.constant b,hb⟩ : Rule C) (h := h) (show 0 < h / (2*(d+1)) from Nat.div_pos hh (by positivity))]
    simp only [Body.evaluate,Grid.mean_const,Rule.value,Body.value,sub_self,abs_zero]
    positivity
  | exponential ts =>
    obtain ⟨D,N,K,hD,hN,hK,h⟩ := acceptance_modulus hb
    let R : Rule C := ⟨d,hd,.exponential ts,hb⟩
    refine ⟨2*K,(D:ℝ)⁻¹,by positivity,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop ((N^D+1)*(2*(d+1)))] with j hj
    have hkj : N^D+1 ≤ R.k j := (Nat.le_div_iff_mul_le (by positivity : 0 < 2*(d+1))).mpr hj
    have hp : 0 < R.k j := by omega
    have hsmall : N^D ≤ (2:ℕ)^(R.k j) :=
      (show N^D ≤ R.k j by omega).trans Nat.lt_two_pow_self.le
    change |R.beta j - R.value| ≤ 2*K * ((2:ℝ)^(R.k j)) ^ (- (D:ℝ)⁻¹)
    rw [beta_positive R hp]
    have hh := power_modulus hD hN hK hsmall
      (a := |accepted ts (R.k j) - integralValue ts|) (fun n hn => h n hn _)
    rw [Nat.cast_pow,Nat.cast_ofNat] at hh
    exact hh

end PrimePeriods
end

#print axioms PrimePeriods.Rounding.iterate
#print axioms PrimePeriods.Rounding.power_error
#print axioms PrimePeriods.Rounding.retained_score
#print axioms PrimePeriods.Certificate.taylor
#print axioms PrimePeriods.Certificate.slack_tends
#print axioms PrimePeriods.Certificate.range_sound
#print axioms PrimePeriods.Certificate.value_lip
#print axioms PrimePeriods.Quadrature.cut_dist
#print axioms PrimePeriods.Quadrature.clip_dist
#print axioms PrimePeriods.Quadrature.score_integrable
#print axioms PrimePeriods.Quadrature.displacement_rate
#print axioms PrimePeriods.Quadrature.term_rate
#print axioms PrimePeriods.Quadrature.raw_modulus
#print axioms PrimePeriods.Quadrature.fraction_error
#print axioms PrimePeriods.Quadrature.binary_fraction
#print axioms PrimePeriods.Quadrature.acceptance_modulus
#print axioms PrimePeriods.all_midpoint
