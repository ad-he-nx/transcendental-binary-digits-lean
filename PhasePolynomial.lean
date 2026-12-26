module

public import SectionLength
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NthRewrite

@[expose] public section

/-!
A positive rational polynomial for each of the five phase factors.
The auxiliary polynomial P fixes the endpoint values and derivatives. Subtracting
a quartic with double zeros at both endpoints preserves these conditions.
We then lift a single semialgebraic term, evaluate its product integral,
and prove that its linear exponent is proper on the closure.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.UP.Phase
open Polynomial MeasureTheory Set
open Complex (I)

def P₀ (u v : ℚ) : ℚ[X] :=
  (1 - C (1/6) * X)^2 * (C (u - v/3) * X - C v)

def R : ℚ[X] := X^2 * (C 6 - X)^2

def P (u v : ℚ) : ℚ[X] := P₀ u v - R

def h (u v : ℚ) : ℚ[X] :=
  -derivative (derivative (P u v)) - P u v

lemma eval_P₀ (u v : ℚ) (t : ℝ) :
    aeval t (P₀ u v) = (1 - t/6)^2 * (((u : ℝ) - v/3) * t - v) := by
  norm_num [P₀]
  left
  ring

lemma eval_ddP₀ (u v : ℚ) (t : ℝ) :
    aeval t (derivative (derivative (P₀ u v))) =
      (((u : ℝ) - v/3) * t - v)/18 - (2/3)*(1-t/6)*(u-v/3) := by
  norm_num [P₀, derivative_mul, derivative_pow]
  ring

lemma eval_R (t : ℝ) :
    aeval t (R + derivative (derivative R)) = ((t-3)^2 - 3)^2 + 36 := by
  norm_num [R, derivative_mul, derivative_pow]
  ring

lemma endpoints (u v : ℚ) :
    aeval (0 : ℝ) (P u v) = -(v : ℝ) ∧
    aeval (0 : ℝ) (derivative (P u v)) = (u : ℝ) ∧
    aeval (6 : ℝ) (P u v) = 0 ∧
    aeval (6 : ℝ) (derivative (P u v)) = 0 := by
  norm_num [P, P₀, R, derivative_mul, derivative_pow]
  ring

lemma eval_h (u v : ℚ) (t : ℝ) :
    aeval t (h u v) = ((t-3)^2 - 3)^2 + 36 -
      aeval t (P₀ u v) - aeval t (derivative (derivative (P₀ u v))) := by
  rw [← eval_R]
  simp only [P, h, map_sub, map_neg, map_add]
  ring

lemma bounds {u v : ℚ} (hu : |(u : ℝ)| ≤ 1) (hv : |(v : ℝ)| ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 6) :
    25 ≤ aeval t (h u v) ∧ aeval t (h u v) ≤ 83 := by
  obtain ⟨hl,hr⟩ := ht
  have ha : |(u : ℝ) - v/3| ≤ 4/3 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hb : |((u : ℝ) - v/3)*t - v| ≤ 9 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hl]
    linarith [mul_le_mul ha hr hl (by norm_num : (0 : ℝ) ≤ 4/3)]
  have he : |1-t/6| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₀ : |aeval t (P₀ u v)| ≤ 9 := by
    rw [eval_P₀, abs_mul, abs_pow]
    simpa using mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) he 2) hb
      (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1^2)
  have h₂ : |aeval t (derivative (derivative (P₀ u v)))| ≤ 2 := by
    rw [eval_ddP₀]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 18),
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2/3)]
    have hh := mul_le_mul he ha (abs_nonneg _) zero_le_one
    linarith
  have hy : (t-3)^2 ≤ 9 := by nlinarith
  have hh : ((t-3)^2-3)^2 ≤ 36 := by
    nlinarith [sq_nonneg (t-3), mul_nonneg (show 0 ≤ 9-(t-3)^2 by linarith)
      (show 0 ≤ (t-3)^2+3 by positivity)]
  rw [eval_h]
  obtain ⟨ha',hb'⟩ := abs_le.mp h₀
  obtain ⟨hc',hd'⟩ := abs_le.mp h₂
  constructor <;> linarith [sq_nonneg ((t-3)^2-3)]

/-- A primitive for the complex polynomial times the unit phase. -/
def primitive (u v : ℚ) (t : ℝ) : ℂ :=
  (-(aeval t (derivative (P u v)) : ℂ) + I * (aeval t (P u v) : ℂ))
  * Complex.exp (I*t)

lemma primitive_deriv (u v : ℚ) (t : ℝ) :
    HasDerivAt (primitive u v) ((aeval t (h u v) : ℂ) * Complex.exp (I*t)) t := by
  have h₁ := ((P u v).hasDerivAt_aeval t).ofReal_comp
  have h₂ := ((derivative (P u v)).hasDerivAt_aeval t).ofReal_comp
  have h₃ := (((hasDerivAt_id' t).ofReal_comp).const_mul I).cexp
  convert (h₂.neg.add (h₁.const_mul I)).mul h₃ using 1
  · rfl
  simp only [h, map_sub, map_neg, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one, Pi.add_apply, Pi.neg_apply]
  linear_combination -(aeval t (P u v) : ℂ) * Complex.exp (I*t) * Complex.I_sq

theorem integral_h (u v : ℚ) :
    (∫ t in (0 : ℝ)..6, (aeval t (h u v) : ℂ) * Complex.exp (I*t)) =
      (u : ℂ) + I*v := by
  have hc : Continuous (fun t : ℝ => (aeval t (h u v) : ℂ) * Complex.exp (I*t)) :=
    (Complex.continuous_ofReal.comp (h u v).continuous_aeval).mul
      (continuous_const.mul Complex.continuous_ofReal).cexp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => primitive_deriv u v t)
    (hc.intervalIntegrable _ _)]
  obtain ⟨h₀,h₁,h₂,h₃⟩ := endpoints u v
  simp [primitive, h₀, h₁, h₂, h₃]
  ring

lemma coordinates {c : ℂ} (hc : c ∈ ({0, 1, -1, I, -I} : Set ℂ)) :
    ∃ u v : ℚ, |(u : ℝ)| ≤ 1 ∧ |(v : ℝ)| ≤ 1 ∧ (u : ℂ) + I*v = c := by
  simp only [mem_insert_iff, mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,0,by norm_num⟩
  · exact ⟨1,0,by norm_num⟩
  · exact ⟨-1,0,by norm_num⟩
  · exact ⟨0,1,by norm_num⟩
  · exact ⟨0,-1,by norm_num⟩

/-- Lemma 6, with a uniform lower and upper bound for the fiber length. -/
theorem positive_polynomial {c : ℂ} (hc : c ∈ ({0, 1, -1, I, -I} : Set ℂ)) :
    ∃ p : ℚ[X], (∀ t ∈ Icc (0 : ℝ) 6, 0 < aeval t p ∧ 25 ≤ aeval t p ∧ aeval t p ≤ 83) ∧
      (∫ t in (0 : ℝ)..6, (aeval t p : ℂ) * Complex.exp (I*t)) = c := by
  obtain ⟨u,v,hu,hv,rfl⟩ := coordinates hc
  refine ⟨h u v, ?_, integral_h u v⟩
  intro t ht
  exact ⟨lt_of_lt_of_le (by norm_num : (0 : ℝ) < 25) (bounds hu hv ht).1,
    bounds hu hv ht⟩

/-! ### Integrating over the three added coordinates -/

private lemma integrate_slices {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    {S : Set A} {D : Set (A × B)} {T : A → Set B} {f : A × B → ℂ}
    (hs : MeasurableSet S) (hd : MeasurableSet D)
    (ht : ∀ x, MeasurableSet (T x))
    (hm : ∀ x y, (x,y) ∈ D ↔ x ∈ S ∧ y ∈ T x)
    (hf : Measurable f)
    (hi : ∀ x ∈ S, IntegrableOn (fun y => f (x,y)) (T x) ν)
    (hn : IntegrableOn (fun x => ∫ y in T x, ‖f (x,y)‖ ∂ν) S μ) :
    IntegrableOn f D (μ.prod ν) ∧
    (∫ z in D, f z ∂μ.prod ν) = (∫ x in S, ∫ y in T x, f (x,y) ∂ν ∂μ) ∧
    (∫ z in D, ‖f z‖ ∂μ.prod ν) = ∫ x in S, ∫ y in T x, ‖f (x,y)‖ ∂ν ∂μ := by
  have yes (x : A) (hx : x ∈ S) :
      (fun y => D.indicator f (x,y)) = (T x).indicator (fun y => f (x,y)) := by
    funext y
    by_cases h : y ∈ T x
    · rw [indicator_of_mem ((hm x y).mpr ⟨hx,h⟩), indicator_of_mem h]
    · rw [indicator_of_notMem (show (x,y) ∉ D from fun hy => h ((hm x y).mp hy).2),
          indicator_of_notMem h]
  have no (x : A) (hx : x ∉ S) : (fun y => D.indicator f (x,y)) = (fun _ => 0) := by
    funext y
    simp [Set.indicator,hm,hx]
  have norm (x : A) : (∫ y, ‖D.indicator f (x,y)‖ ∂ν) =
      S.indicator (fun x => ∫ y in T x, ‖f (x,y)‖ ∂ν) x := by
    by_cases hx : x ∈ S
    · have hy (y : B) : D.indicator f (x,y) = (T x).indicator (fun z => f (x,z)) y :=
        congrFun (yes x hx) y
      simp only [hy,indicator_of_mem hx,norm_indicator_eq_indicator_norm,
        integral_indicator (ht x)]
    · have hy (y : B) : D.indicator f (x,y) = 0 := congrFun (no x hx) y
      simp only [hy,indicator_of_notMem hx,norm_zero,integral_zero]
  have hi' : Integrable (D.indicator f) (μ.prod ν) := by
    apply (integrable_prod_iff (hf.indicator hd).aestronglyMeasurable).mpr
    constructor
    · filter_upwards with x
      by_cases hx : x ∈ S
      · rw [yes x hx]; exact (hi x hx).integrable_indicator (ht x)
      · rw [no x hx]; exact integrable_zero _ _ _
    · simp_rw [norm]
      exact hn.integrable_indicator hs
  refine ⟨(integrable_indicator_iff hd).mp hi', ?_, ?_⟩
  · rw [← integral_indicator hd, integral_prod _ hi', ← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ S
    · rw [yes x hx, indicator_of_mem hx, integral_indicator (ht x)]
    · rw [no x hx,indicator_of_notMem hx, integral_zero]
  · rw [← integral_indicator hd, ← integral_indicator hs]
    simp only [← norm_indicator_eq_indicator_norm]
    rw [integral_prod _ hi'.norm]
    exact integral_congr_ae (Filter.Eventually.of_forall norm)

def phaseDomain (p : ℚ[X]) (b w : ℝ) : Set (ℝ × ℝ) :=
  regionBetween (fun _ => 0) (fun v => w * aeval (v-b) p) (Ioo b (6+b))

lemma phaseDomain_meas (p : ℚ[X]) (b w : ℝ) : MeasurableSet (phaseDomain p b w) :=
  measurableSet_regionBetween measurable_const
    (continuous_const.mul (p.continuous_aeval.comp (continuous_id.sub continuous_const))).measurable
    measurableSet_Ioo

lemma phase_integral {p : ℚ[X]} {c : ℂ}
    (hp : ∀ t ∈ Icc (0:ℝ) 6, 0 < aeval t p)
    (hc : (∫ t in (0:ℝ)..6, (aeval t p : ℂ) * Complex.exp (I*t)) = c)
    (b : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    IntegrableOn (fun z : ℝ × ℝ => Complex.exp (I*z.1)) (phaseDomain p b w) ∧
    (∫ z in phaseDomain p b w, Complex.exp (I*z.1)) = (w:ℂ)*Complex.exp (I*b)*c ∧
    (∫ z in phaseDomain p b w, ‖Complex.exp (I*z.1)‖) = w*(∫ t in (0:ℝ)..6, aeval t p) := by
  let T (v : ℝ) := Ioo 0 (w * aeval (v-b) p)
  have he (v : ℝ) (hv : v ∈ Ioo b (6+b)) :
      volume.real (T v) = w * aeval (v-b) p := by
    have hh := hp (v-b) ⟨by linarith [hv.1], by linarith [hv.2]⟩
    rw [Measure.real,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal (mul_nonneg hw hh.le)]
  have he' (v : ℝ) (hv : v ∈ Ioo b (6+b)) :
      (∫ _u in T v, ‖Complex.exp (I*v)‖) = w * aeval (v-b) p := by
    rw [setIntegral_const,he v hv]
    simp [Complex.norm_exp]
  have hi : IntegrableOn (fun v => ∫ _u in T v, ‖Complex.exp (I*v)‖) (Ioo b (6+b)) := by
    have h₁ : Continuous (fun v : ℝ => w * aeval (v-b) p) :=
      continuous_const.mul (p.continuous_aeval.comp (continuous_id.sub continuous_const))
    apply ((h₁.integrableOn_Icc).mono_set Ioo_subset_Icc_self).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact (he' v hv).symm
  have hh := integrate_slices (μ := volume) (ν := volume) (T := T)
    (S := Ioo b (6+b)) (f := fun z : ℝ × ℝ => Complex.exp (I*z.1))
    measurableSet_Ioo (phaseDomain_meas p b w) (fun _ => measurableSet_Ioo)
    (fun _ _ => Iff.rfl) (by fun_prop)
    (fun v _ => integrableOn_const (C := Complex.exp (I*v)) measure_Ioo_lt_top.ne) hi
  rw [← Measure.volume_eq_prod] at hh
  refine ⟨hh.1, hh.2.1.trans ?_, hh.2.2.trans ?_⟩
  · have hg : (∫ v in Ioo b (6+b), ∫ _u in T v, Complex.exp (I*v)) =
        ∫ v in Ioo b (6+b), ((w * aeval (v-b) p : ℝ) : ℂ) * Complex.exp (I*v) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro v hv
      dsimp only
      rw [setIntegral_const,he v hv,Complex.real_smul]
    rw [hg, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
    nth_rw 2 [← zero_add b]
    rw [← intervalIntegral.integral_comp_add_right]
    simp only [add_sub_cancel_right,Complex.ofReal_mul,Complex.ofReal_add,
      mul_add,Complex.exp_add]
    rw [← hc, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  · rw [setIntegral_congr_fun measurableSet_Ioo he', ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith)]
    nth_rw 2 [← zero_add b]
    rw [← intervalIntegral.integral_comp_add_right]
    simp only [add_sub_cancel_right,intervalIntegral.integral_const_mul]

/-- For a fixed old point, the three new coordinates are s, v and u. -/
def fiber (p : ℚ[X]) (a b w : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Ioi a ×ˢ phaseDomain p b w

def kernel (z : ℝ × ℝ × ℝ) : ℂ := Complex.exp (-(z.1 : ℂ) + I*z.2.1)

lemma fiber_integral {p : ℚ[X]} {c : ℂ}
    (hp : ∀ t ∈ Icc (0:ℝ) 6, 0 < aeval t p)
    (hc : (∫ t in (0:ℝ)..6, (aeval t p : ℂ) * Complex.exp (I*t)) = c)
    (a b : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    IntegrableOn kernel (fiber p a b w) ∧
    (∫ z in fiber p a b w, kernel z) = c * ((w:ℂ)*Complex.exp (-(a:ℂ)+I*b)) ∧
    (∫ z in fiber p a b w, ‖kernel z‖) = w * Real.exp (-a) * (∫ t in (0:ℝ)..6, aeval t p) := by
  obtain ⟨hi,hg,hn⟩ := phase_integral hp hc b hw
  have he : kernel =
      fun z : ℝ × ℝ × ℝ => (Real.exp (-z.1) : ℂ) * Complex.exp (I*z.2.1) := by
    funext z
    simp [kernel,Complex.exp_add]
  rw [he, fiber, Measure.volume_eq_prod]
  refine ⟨?_, ?_, ?_⟩
  · rw [IntegrableOn, ← Measure.prod_restrict]
    exact ((integrableOn_exp_neg_Ioi a).ofReal (𝕜 := ℂ)).mul_prod hi
  · rw [setIntegral_prod_mul (fun s : ℝ => (Real.exp (-s) : ℂ))
        (fun z : ℝ × ℝ => Complex.exp (I*z.1)), integral_complex_ofReal, integral_exp_neg_Ioi,
        hg, Complex.ofReal_exp, Complex.ofReal_neg, Complex.exp_add]
    ring
  · simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    rw [setIntegral_prod_mul (fun s : ℝ => Real.exp (-s))
      (fun z : ℝ × ℝ => ‖Complex.exp (I*z.1)‖), integral_exp_neg_Ioi, hn]
    ring

/-- Lift the domain using one half-line and two bounded intervals. -/
def lifted {A : Type*} (p : ℚ[X]) (S : Set A) (a b w : A → ℝ) :
    Set (A × ℝ × ℝ × ℝ) :=
  {z | z.1 ∈ S ∧ z.2 ∈ fiber p (a z.1) (b z.1) (w z.1)}

lemma mem_lifted {A : Type*} (p : ℚ[X]) (S : Set A) (a b w : A → ℝ)
    (x : A) (s v u : ℝ) :
    (x,s,v,u) ∈ lifted p S a b w ↔
      x ∈ S ∧ a x < s ∧ 0 < v - b x ∧ v - b x < 6 ∧ 0 < u ∧ u < w x * aeval (v-b x) p := by
  change (x ∈ S ∧ a x < s ∧ (b x < v ∧ v < 6+b x) ∧ 0 < u ∧ u < w x * aeval (v-b x) p) ↔ _
  rw [sub_pos, sub_lt_iff_lt_add, and_assoc]

variable {A : Type*} [MeasurableSpace A] {S : Set A} {a b w : A → ℝ}

lemma lifted_meas (p : ℚ[X]) (hs : MeasurableSet S)
    (ha : Measurable a) (hb : Measurable b) (hw : Measurable w) :
    MeasurableSet (lifted p S a b w) := by
  change MeasurableSet {z : A × ℝ × ℝ × ℝ | z.1 ∈ S ∧ a z.1 < z.2.1 ∧
    (b z.1 < z.2.2.1 ∧ z.2.2.1 < 6+b z.1) ∧ 0 < z.2.2.2 ∧
    z.2.2.2 < w z.1 * aeval (z.2.2.1-b z.1) p}
  simp only [ofPred_and]
  have hs' : Measurable (fun z : A × ℝ × ℝ × ℝ => z.2.1) := by fun_prop
  have hv : Measurable (fun z : A × ℝ × ℝ × ℝ => z.2.2.1) := by fun_prop
  have hu : Measurable (fun z : A × ℝ × ℝ × ℝ => z.2.2.2) := by fun_prop
  have hl : Measurable (fun z : A × ℝ × ℝ × ℝ => b z.1) := hb.comp measurable_fst
  exact (hs.preimage measurable_fst).inter
    ((measurableSet_lt (ha.comp measurable_fst) hs').inter
      (((measurableSet_lt hl hv).inter (measurableSet_lt hv (measurable_const.add hl))).inter
        ((measurableSet_lt measurable_const hu).inter
          (measurableSet_lt hu ((hw.comp measurable_fst).mul
            (p.continuous_aeval.measurable.comp (hv.sub hl)))))))

/-- The three-coordinate lift of a single term. Both the complex integral
and the exact absolute integral are tracked under the product measure. -/
theorem lift_integral {μ : Measure A} [SFinite μ] {p : ℚ[X]} {c : ℂ}
    (hp : ∀ t ∈ Icc (0:ℝ) 6, 0 < aeval t p)
    (hc : (∫ t in (0:ℝ)..6, (aeval t p : ℂ) * Complex.exp (I*t)) = c)
    (hs : MeasurableSet S) (ha : Measurable a) (hb : Measurable b) (hw : Measurable w)
    (hw' : ∀ x ∈ S, 0 ≤ w x)
    (hi : IntegrableOn (fun x => w x * Real.exp (-a x)) S μ) :
    IntegrableOn (fun z => kernel z.2) (lifted p S a b w) (μ.prod volume) ∧
    (∫ z in lifted p S a b w, kernel z.2 ∂μ.prod volume) =
      c * (∫ x in S, (w x : ℂ) * Complex.exp (-(a x : ℂ) + I*b x) ∂μ) ∧
    (∫ z in lifted p S a b w, ‖kernel z.2‖ ∂μ.prod volume) =
      (∫ x in S, w x * Real.exp (-a x) ∂μ) * (∫ t in (0:ℝ)..6, aeval t p) := by
  let T (x : A) := fiber p (a x) (b x) (w x)
  have he (x : A) (hx : x ∈ S) := fiber_integral hp hc (a x) (b x) (hw' x hx)
  have hn : IntegrableOn (fun x => ∫ z in T x, ‖kernel z‖) S μ := by
    apply (hi.mul_const (∫ t in (0:ℝ)..6, aeval t p)).congr
    filter_upwards [ae_restrict_mem hs] with x hx
    exact (he x hx).2.2.symm
  have h := integrate_slices (μ := μ) (ν := volume) (T := T)
    (f := fun z : A × ℝ × ℝ × ℝ => kernel z.2) hs (lifted_meas p hs ha hb hw)
    (fun x => measurableSet_Ioi.prod (phaseDomain_meas p (b x) (w x)))
    (fun _ _ => Iff.rfl) (by unfold kernel; fun_prop) (fun x hx => (he x hx).1) hn
  refine ⟨h.1,h.2.1.trans ?_,h.2.2.trans ?_⟩
  · rw [← integral_const_mul]
    exact setIntegral_congr_fun hs (fun x hx => (he x hx).2.1)
  · rw [← integral_mul_const]
    exact setIntegral_congr_fun hs (fun x hx => (he x hx).2.2)

section Semialgebraic

open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective

variable {d : ℕ} {U : Set (Point d)}

lemma lifted_sa (p : ℚ[X]) (hU : SA ∅ (fun x => x ∈ U)) (a b w : SAMap (Point d) ℝ) :
    SA ∅ (fun z => z ∈ lifted p U a b w) := by
  let D : SAMap (Point d) Prop := ⟨_,hU⟩
  let F : SAMap ℝ ℝ := ⟨fun t => aeval t p,SA.aeval p (by sadef) (fun _ => SA.ratCast _)⟩
  change SA ∅ (fun z : Point d × ℝ × ℝ × ℝ => D z.1 ∧ a z.1 < z.2.1 ∧
    (b z.1 < z.2.2.1 ∧ z.2.2.1 < 6+b z.1) ∧ 0 < z.2.2.2 ∧
    z.2.2.2 < w z.1 * F (z.2.2.1-b z.1))
  sadef

/-- Absorb any of the five allowed coefficients into one semialgebraic
domain with the fixed linear exponent −s + iv and no extra amplitude. -/
theorem single_term {c : ℂ} (hc : c ∈ ({0, 1, -1, I, -I} : Set ℂ))
    (hU : SA ∅ (fun x => x ∈ U)) (a b w : SAMap (Point d) ℝ)
    (hw : ∀ x ∈ U, 0 ≤ w x)
    (hi : IntegrableOn (fun x => w x * Real.exp (-a x)) U) :
    ∃ p : ℚ[X], (∀ t ∈ Icc (0:ℝ) 6, 25 ≤ aeval t p ∧ aeval t p ≤ 83) ∧
      SA ∅ (fun z => z ∈ lifted p U a b w) ∧
      IntegrableOn (fun z => kernel z.2) (lifted p U a b w) ∧
      (∫ z in lifted p U a b w, kernel z.2) =
        c * (∫ x in U, (w x : ℂ) * Complex.exp (-(a x : ℂ) + I*b x)) := by
  obtain ⟨p,hp,hc'⟩ := positive_polynomial hc
  refine ⟨p,fun t ht => (hp t ht).2,lifted_sa p hU a b w,?_⟩
  have hh := lift_integral (fun t ht => (hp t ht).1) hc' (Rearrange.measurable hU)
    (Rearrange.measurable_scalar a.sa) (Rearrange.measurable_scalar b.sa)
    (Rearrange.measurable_scalar w.sa) hw hi
  rw [← Measure.volume_eq_prod] at hh
  exact ⟨hh.1,hh.2.1⟩

end Semialgebraic

/-! ### Growth of the lifted domain and properness of the exponent -/
section Growth

variable {d : ℕ} {U : Set (Point d)} {a b w : Point d → ℝ} {p : ℚ[X]}

/-- Uniform growth and the strip bound survive taking the closure.
All four coordinates may approach the boundary of the lifted set. -/
theorem closure_growth {H B C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hp : ∀ t ∈ Icc (0:ℝ) 6, aeval t p ≤ 83)
    (hg : ∀ x ∈ U, -H ≤ a x ∧ |b x| ≤ B ∧ 0 ≤ w x ∧
      w x ≤ C*(1+a x+H)^m ∧ ∀ j, |x j| ≤ C*(1+a x+H)^m)
    (z : Point d × ℝ × ℝ × ℝ) (hz : z ∈ closure (lifted p U a b w)) :
    -H ≤ z.2.1 ∧ |z.2.2.1| ≤ B+6 ∧
    |z.2.2.2| ≤ 83*(C*(1+z.2.1+H)^m) ∧ ∀ j, |z.1 j| ≤ C*(1+z.2.1+H)^m := by
  let D := {y : Point d × ℝ × ℝ × ℝ | -H ≤ y.2.1 ∧ |y.2.2.1| ≤ B+6 ∧
    |y.2.2.2| ≤ 83*(C*(1+y.2.1+H)^m) ∧ ∀ j, |y.1 j| ≤ C*(1+y.2.1+H)^m}
  have hd : IsClosed D := by
    unfold D
    simp only [ofPred_and, ofPred_forall]
    refine IsClosed.inter (isClosed_le ?_ ?_) (IsClosed.inter (isClosed_le ?_ ?_)
      (IsClosed.inter (isClosed_le ?_ ?_) (isClosed_iInter (fun j => isClosed_le ?_ ?_))))
    all_goals fun_prop
  suffices hh : lifted p U a b w ⊆ D from closure_minimal hh hd hz
  rintro ⟨x,s,v,u⟩ h
  obtain ⟨hx,hs,hv,hv',hu,hu'⟩ := (mem_lifted p U a b w x s v u).mp h
  obtain ⟨ha,hb,hw,hw',hx'⟩ := hg x hx
  have he : C*(1+a x+H)^m ≤ C*(1+s+H)^m :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) hC
  refine ⟨ha.trans hs.le,?_,?_,fun j => (hx' j).trans he⟩
  · have hh := abs_le.mp hb
    change |v| ≤ B+6
    exact abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩
  · change |u| ≤ 83*(C*(1+s+H)^m)
    rw [abs_of_pos hu]
    refine hu'.le.trans ?_
    have h₁ := mul_le_mul_of_nonneg_left (hp _ ⟨hv.le,hv'.le⟩) hw
    linarith

/-- On the closure every sublevel of the real part of the exponent
is compact. This proves properness in the strip. -/
theorem compact_sublevel {H B C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hp : ∀ t ∈ Icc (0:ℝ) 6, aeval t p ≤ 83)
    (hg : ∀ x ∈ U, -H ≤ a x ∧ |b x| ≤ B ∧ 0 ≤ w x ∧
      w x ≤ C*(1+a x+H)^m ∧ ∀ j, |x j| ≤ C*(1+a x+H)^m)
    (T : ℝ) : IsCompact (closure (lifted p U a b w) ∩ {z | z.2.1 ≤ T}) := by
  let K := C*(1+T+H)^m
  let low : Point d × ℝ × ℝ × ℝ := (fun _ => -K, -H,-(B+6),-(83*K))
  let high : Point d × ℝ × ℝ × ℝ := (fun _ => K, T,B+6,83*K)
  refine (isCompact_Icc (a := low) (b := high)).of_isClosed_subset
    (isClosed_closure.inter (isClosed_le (by fun_prop) continuous_const)) ?_
  rintro z ⟨hz,ht⟩
  change z.2.1 ≤ T at ht
  obtain ⟨hs,hv,hu,hx⟩ := closure_growth hC hp hg z hz
  have he : C*(1+z.2.1+H)^m ≤ K :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) hC
  have hu' := abs_le.mp (hu.trans (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 83)))
  have hx' (j : Fin d) := abs_le.mp ((hx j).trans he)
  exact ⟨⟨fun j => (hx' j).1, hs, (abs_le.mp hv).1, hu'.1⟩,
         ⟨fun j => (hx' j).2, ht, (abs_le.mp hv).2, hu'.2⟩⟩

/-- The linear exponent in the CHH convention. -/
def linearExponent (z : Point d × ℝ × ℝ × ℝ) : ℂ := (z.2.1 : ℂ) - Complex.I*z.2.2.1

lemma kernel_eq (z : Point d × ℝ × ℝ × ℝ) :
    kernel z.2 = Complex.exp (-linearExponent z) := by
  unfold kernel linearExponent
  congr 1
  ring

/-- This also applies to the closure of the interior of the lift. -/
theorem exponent_proper {H B C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hp : ∀ t ∈ Icc (0:ℝ) 6, aeval t p ≤ 83)
    (hg : ∀ x ∈ U, -H ≤ a x ∧ |b x| ≤ B ∧ 0 ≤ w x ∧
      w x ≤ C*(1+a x+H)^m ∧ ∀ j, |x j| ≤ C*(1+a x+H)^m)
    {G : Set (Point d × ℝ × ℝ × ℝ)} (hG : IsClosed G) (hsub : G ⊆ closure (lifted p U a b w)) :
    IsProperMap (fun x : G => linearExponent x.val) ∧
    ∀ x ∈ G, -H ≤ (linearExponent x).re ∧ |(linearExponent x).im| ≤ B+6 := by
  constructor
  · have hf : Continuous (linearExponent (d := d)) := by unfold linearExponent; fun_prop
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hf.comp continuous_subtype_val,?_⟩
    intro K hK
    obtain ⟨T,hT⟩ := (hK.image Complex.continuous_re).bddAbove
    have hc : IsCompact (G ∩ linearExponent ⁻¹' K) := by
      apply (compact_sublevel hC hp hg T).of_isClosed_subset (hG.inter (hK.isClosed.preimage hf))
      intro z hz
      have hh : (linearExponent z).re ≤ T := hT ⟨linearExponent z,hz.2,rfl⟩
      exact ⟨hsub hz.1,by simpa [linearExponent] using hh⟩
    rw [Subtype.isCompact_iff]
    have he : Subtype.val '' ((fun z : G => linearExponent z.val) ⁻¹' K) =
        G ∩ linearExponent ⁻¹' K := by
      ext z
      exact ⟨fun ⟨y,hy,hy'⟩ => hy' ▸ ⟨y.property,hy⟩,fun h => ⟨⟨z,h.1⟩,h.2,rfl⟩⟩
    rwa [he]
  · intro x hx
    obtain ⟨hs,hv,_⟩ := closure_growth hC hp hg x (hsub hx)
    simpa [linearExponent] using And.intro hs hv

end Growth

section SingleTerm
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
variable {d : ℕ} {U : Set (Point d)}

/-- Combine the phase construction, Fubini, and the properness assertion
for the same polynomial and the same lifted domain. The integral is over
the lift itself. Properness holds on its entire closure. -/
theorem single_term_proper {c : ℂ} (hc : c ∈ ({0, 1, -1, Complex.I, -Complex.I} : Set ℂ))
    (hU : SA ∅ (fun x => x ∈ U)) (a b w : SAMap (Point d) ℝ)
    {H B C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hg : ∀ x ∈ U, -H ≤ a x ∧ |b x| ≤ B ∧ 0 ≤ w x ∧
      w x ≤ C*(1+a x+H)^m ∧ ∀ j, |x j| ≤ C*(1+a x+H)^m)
    (hi : IntegrableOn (fun x => w x * Real.exp (-a x)) U) :
    ∃ p : ℚ[X], (∀ t ∈ Icc (0:ℝ) 6, 25 ≤ aeval t p ∧ aeval t p ≤ 83) ∧
      SA ∅ (fun z => z ∈ lifted p U a b w) ∧
      IntegrableOn (fun z => Complex.exp (-linearExponent z)) (lifted p U a b w) ∧
      (∫ z in lifted p U a b w, Complex.exp (-linearExponent z)) =
        c * (∫ x in U, (w x : ℂ) * Complex.exp (-(a x : ℂ) + Complex.I*b x)) ∧
      (∀ T : ℝ, IsCompact (closure (lifted p U a b w) ∩ {z | z.2.1 ≤ T})) ∧
      IsProperMap (fun x : closure (lifted p U a b w) => linearExponent x.val) ∧
      ∀ x ∈ closure (lifted p U a b w),
        -H ≤ (linearExponent x).re ∧ |(linearExponent x).im| ≤ B+6 := by
  obtain ⟨p,hp,hs,hk,he⟩ := single_term hc hU a b w (fun x hx => (hg x hx).2.2.1) hi
  have hp' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 6) := (hp t ht).2
  simp_rw [kernel_eq] at hk he
  exact ⟨p,hp,hs,hk,he,compact_sublevel hC hp' hg,
    exponent_proper hC hp' hg isClosed_closure (Set.Subset.refl _)⟩

end SingleTerm
end PrimePeriods.UP.Phase
#print axioms PrimePeriods.UP.Phase.positive_polynomial
#print axioms PrimePeriods.UP.Phase.lift_integral
#print axioms PrimePeriods.UP.Phase.single_term
#print axioms PrimePeriods.UP.Phase.exponent_proper
#print axioms PrimePeriods.UP.Phase.single_term_proper
