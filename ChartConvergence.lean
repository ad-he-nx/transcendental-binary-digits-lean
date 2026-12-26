module

public import ChartProjection
public import ProperHeight

@[expose] public section

/-!
Absolute convergence is a consequence of the geometric input. Each
coordinate wedge is dominated by the pullback of a rapidly decreasing
weight in the projected variables, including on noncompact charts.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Charted
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Filter
open scoped Classical ENNReal Topology
variable {d n : ℕ}

lemma norm_le_sum (z : Point d) : ‖z‖ ≤ ∑ i, |z i| := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ∑ i, |z i|)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j => |z j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

lemma coeff_majorant (q : Datum d n) (v : Wedge d n) (hv : RationalOn q.p.G v.coeff) :
    ∃ h : Point d → ℝ, Integrable h ∧ ∀ x ∈ q.p.U,
      |v.coeff (q.p.param x)| * Real.exp (-q.a (q.p.param x)) ≤ h (q.p.coords v.k x) := by
  let f : SAMap (Point n) ℝ :=
    ⟨fun y => |v.coeff y| * (1 + ∑ i, |y (v.k i)|)^(d+1),by sadef⟩
  have hc : ContinuousOn f q.p.G := by
    change ContinuousOn (fun y => |v.coeff y| * (1 + ∑ i, |y (v.k i)|)^(d+1)) _
    apply hv.cont.abs.mul
    exact Continuous.continuousOn (by fun_prop)
  obtain ⟨C,hC,h⟩ := damped q f hc
  have hd : (Module.finrank ℝ (Point d) : ℝ) < ((d+1:ℕ):ℝ) := by simp [Point]
  refine ⟨_,(integrable_one_add_norm (μ := volume) hd).const_mul C,?_⟩
  intro x hx
  let z := q.p.coords v.k x
  let y := q.p.param x
  change |v.coeff y| * Real.exp (-q.a y) ≤ C * (1+‖z‖)^(-((d+1:ℕ):ℝ))
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ ≤ |v.coeff y| * Real.exp (-q.a y) * (1 + ∑ i, |z i|)^(d+1) := by
      gcongr; exact norm_le_sum _
    _ = f y * Real.exp (-q.a y) := mul_right_comm _ _ _
    _ ≤ C := h _ (q.p.maps hx)

lemma form_majorant (q : Datum d n) (ω : Form d n)
    (hw : ∀ v ∈ ω, RationalOn q.p.G v.coeff) :
    ∃ g : Point d → ℝ, IntegrableOn g q.p.U ∧ ∀ x ∈ q.p.U,
      |pullback q.p ω x| * Real.exp (-q.a (q.p.param x)) ≤ g x := by
  induction ω with
  | nil => exact ⟨_,integrableOn_zero,by simp [pullback]⟩
  | cons v ω ih =>
    obtain ⟨g,hg,he⟩ := ih (fun w h => hw w (List.mem_cons_of_mem _ h))
    obtain ⟨h,hh,hl⟩ := coeff_majorant q v (hw v (by simp))
    refine ⟨_,(q.p.projected v.k hh).add hg,fun x hx => ?_⟩
    change |v.coeff (q.p.param x) * q.p.minor v.k x + pullback q.p ω x| * _ ≤ _ + g x
    refine le_trans (mul_le_mul_of_nonneg_right (abs_add_le ..) (Real.exp_pos _).le) ?_
    rw [add_mul,abs_mul,mul_comm |v.coeff _|,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (hl x hx) (abs_nonneg _)) (he x hx)

theorem convergence (q : Datum d n) : IntegrableOn q.coordinates.integrand q.p.U := by
  obtain ⟨g,hg,h1⟩ := form_majorant q q.first q.firstRegular
  obtain ⟨f,hf,h2⟩ := form_majorant q q.second q.secondRegular
  apply Integrable.mono' (hg.add hf) q.coordinates.meas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem q.p.openU.measurableSet] with x hx
  rw [q.coordinates.norm_eq]
  refine le_trans (mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im _)
    (Real.exp_pos _).le) ?_
  simp only [AffineExp.Data.amplitude,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,mul_zero,zero_add,add_zero,sub_zero,add_mul]
  exact add_le_add (h1 x hx) (h2 x hx)

/-- Only rationality, chart geometry, properness and the strip condition
enter the real chart presentation of the bounded-phase class. -/
def Unconditional : Submodule ℚ ℝ :=
  Submodule.span ℚ {y | ∃ d n : ℕ, ∃ q : Datum d n, q.coordinates.value = y}

theorem unconditional_eq : Unconditional = Naive := by
  unfold Unconditional Naive
  congr 1
  ext y
  exact ⟨fun ⟨d,n,q,h⟩ => ⟨d,n,q,convergence q,h⟩,fun ⟨d,n,q,_,h⟩ => ⟨d,n,q,h⟩⟩

end PrimePeriods.Charted
#print axioms PrimePeriods.Charted.convergence
#print axioms PrimePeriods.Charted.unconditional_eq
