module

public import Amplitudes

@[expose] public section

/-!
Affine exponential periods. We take real parts *after* integrating
complex amplitudes on arbitrary semialgebraic sets with respect to
Lebesgue measure. All four scalar components are semialgebraic over
the real algebraic numbers. The integrability test is complex absolute
convergence. A bounded imaginary part can be required separately.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.AffineExp
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Filter Rearrange CubeForms
open scoped Classical ENNReal
variable {d : ℕ} {C : Family}

structure Data (d : ℕ) where
  domain : Set (Point d)
  semialgebraic : SA ∅ (fun x => x ∈ domain)
  u : SAMap (Point d) ℝ
  v : SAMap (Point d) ℝ
  a : SAMap (Point d) ℝ
  b : SAMap (Point d) ℝ

def Data.amplitude (D : Data d) (x : Point d) : ℂ := D.u x + Complex.I * D.v x

def Data.integrand (D : Data d) (x : Point d) : ℂ :=
  D.amplitude x * Complex.exp (-(D.a x : ℂ) + Complex.I * D.b x)

def Data.value (D : Data d) := (∫ x in D.domain, D.integrand x).re

def Data.valid (D : Data d) (C : Family) :=
  IntegrableOn D.integrand D.domain ∧
  (C = .bounded → ∃ B : ℕ, ∀ x ∈ D.domain, |D.b x| ≤ B)

def Generators (C : Family) : Set ℝ :=
  {x | ∃ d : ℕ, ∃ D : Data d, D.valid C ∧ D.value = x}

def Periods (C : Family) : Submodule ℚ ℝ := Submodule.span ℚ (Generators C)

lemma Data.norm_eq (D : Data d) (x : Point d) :
    ‖D.integrand x‖ = ‖D.amplitude x‖ * Real.exp (-D.a x) := by
  simp [integrand,Complex.norm_exp]

lemma Data.re_eq (D : Data d) (x : Point d) :
    (D.integrand x).re = D.u x * (Real.exp (-D.a x) * osc false (D.b x)) -
      D.v x * (Real.exp (-D.a x) * osc true (D.b x)) := by
  simp [integrand,amplitude,Complex.exp_re,Complex.exp_im,osc]

lemma Data.meas (D : Data d) : Measurable D.integrand := by
  have hu := Complex.measurable_ofReal.comp (measurable_scalar D.u.sa)
  have hv := Complex.measurable_ofReal.comp (measurable_scalar D.v.sa)
  have ha := Complex.measurable_ofReal.comp (measurable_scalar D.a.sa)
  have hb := Complex.measurable_ofReal.comp (measurable_scalar D.b.sa)
  exact (hu.add (measurable_const.mul hv)).mul (ha.neg.add (measurable_const.mul hb)).cexp

lemma component (hc : C ≠ .ordinary) {D : Data d} (hd : D.valid C)
    (w : SAMap (Point d) ℝ) (hw : ∀ x, |w x| ≤ ‖D.amplitude x‖) (imag : Bool) :
    Period C (∫ x in D.domain, w x * (Real.exp (-D.a x) * osc imag (D.b x))) ∧
    IntegrableOn (fun x => w x * (Real.exp (-D.a x) * osc imag (D.b x))) D.domain := by
  have hm := Rearrange.measurable D.semialgebraic
  let s : SAMap (Point d) Prop := ⟨_,D.semialgebraic⟩
  let f : SAMap (Point d) ℝ := ⟨fun x => if s x then w x else 0,by sadef⟩
  have ha : Measurable (fun x => Real.exp (-D.a x)) := (measurable_scalar D.a.sa).neg.exp
  have hdom (x : Point d) : |w x| * Real.exp (-D.a x) ≤ ‖D.integrand x‖ := by
    rw [D.norm_eq]
    exact mul_le_mul_of_nonneg_right (hw _) (Real.exp_pos _).le
  have hi : IntegrableOn (fun x => |w x| * Real.exp (-D.a x)) D.domain := by
    apply hd.1.norm.mono' ((measurable_scalar w.sa).norm.mul ha).aestronglyMeasurable
    filter_upwards with x
    dsimp only [Pi.mul_apply]
    rw [Real.norm_of_nonneg (by positivity)]
    exact hdom x
  have hi' : Integrable (fun x => |f x| * Real.exp (-D.a x)) := by
    refine (hi.integrable_indicator hm).congr (Eventually.of_forall fun x => ?_)
    by_cases h : s x
    · rw [indicator_of_mem (show x ∈ D.domain from h)]
      simp only [f,ite_eq_left h]
    · rw [indicator_of_notMem (show x ∉ D.domain from h)]
      simp [f,h]
  obtain ⟨B,hB⟩ : ∃ B : ℕ, C = .bounded → ∀ x ∈ D.domain, |D.b x| ≤ B := by
    by_cases he : C = .bounded
    · obtain ⟨B,hB⟩ := hd.2 he
      exact ⟨B,fun _ => hB⟩
    · exact ⟨0,fun h => (he h).elim⟩
  have hp := Layers.signed_amplitude hc f D.a D.b imag B
    (fun e x hx => hB e _ (show s x from by by_contra h; exact hx (ite_eq_right h))) hi'
  constructor
  · rw [← integral_indicator hm]
    convert hp using 1
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : s x
    · rw [indicator_of_mem (show x ∈ D.domain from h)]
      simp only [f,ite_eq_left h]
    · rw [indicator_of_notMem (show x ∉ D.domain from h)]
      simp [f,h]
  · have ho : Measurable (fun x => osc imag (D.b x)) :=
      (osc_meas imag).comp (measurable_scalar D.b.sa)
    apply hi.mono' ((measurable_scalar w.sa).mul (ha.mul ho)).aestronglyMeasurable
    filter_upwards with x
    simp only [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_pos _).le
      (osc_bound ..)) (abs_nonneg _)

theorem to_cube (hc : C ≠ .ordinary) {D : Data d} (hd : D.valid C) : Period C D.value := by
  obtain ⟨hr,hir⟩ := component hc hd D.u (fun x => by
    simpa [Data.amplitude] using Complex.abs_re_le_norm (D.amplitude x)) false
  obtain ⟨hi,hii⟩ := component hc hd D.v (fun x => by
    simpa [Data.amplitude] using Complex.abs_im_le_norm (D.amplitude x)) true
  have he : D.value = ∫ x in D.domain, (D.integrand x).re := (integral_re hd.1).symm
  rw [he]
  simp_rw [D.re_eq]
  rw [integral_sub hir hii,sub_eq_add_neg]
  exact hr.add hi.neg

lemma cube_generator {p : Piece d} (hp : Admissible C p) :
    CubeForms.value p ∈ Generators C := by
  let r : SAMap (Point d) ℝ := ⟨fun x => (p.c:ℝ) * p.w x,by sadef⟩
  let z : SAMap (Point d) ℝ := ⟨fun _ => 0,by sadef⟩
  let D : Data d := ⟨cube d,Brackets.sa_cube d,if p.imag then z else r,
    ⟨fun x => if p.imag then -r x else 0,by cases h : p.imag <;> simp <;> sadef⟩,
    ⟨fun x => p.a x - p.H,by sadef⟩,p.b⟩
  have he (x : Point d) : (D.integrand x).re = p.w x * factor p x := by
    rw [D.re_eq,factor_eq]
    cases h : p.imag <;> simp [D,h,z,r,neg_sub] <;> ring
  have hn (x : Point d) : ‖D.amplitude x‖ = |(p.c:ℝ)| * |p.w x| := by
    cases h : p.imag <;> simp [Data.amplitude,D,h,z,r]
  have hi := admissible_integrable hp
  obtain ⟨m,M,h⟩ := hp
  have hg : IntegrableOn D.integrand (cube d) := by
    apply (hi.const_mul |(p.c:ℝ)|).mono' D.meas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (show MeasurableSet (cube d) from measurableSet_Icc)] with x hx
    rw [D.norm_eq,hn,abs_of_nonneg (h x hx).2.2.1]
    simp only [D,neg_sub,mul_assoc]
    exact le_rfl
  refine ⟨d,D,⟨hg,fun e => ⟨M,?_⟩⟩,?_⟩
  · intro x hx
    rw [abs_of_nonneg (h x hx).2.1]
    exact (h x hx).2.2.2.2.1 e
  · have he' : D.value = ∫ x in cube d, (D.integrand x).re := (integral_re hg).symm
    rw [he']
    simp_rw [he]
    rfl

theorem iff_cube (hc : C ≠ .ordinary) (x : ℝ) : x ∈ Periods C ↔ Period C x := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨_,D,h,rfl⟩ := hy
      exact to_cube hc h
    | zero => exact Period.zero _
    | add x y _ _ hx hy => exact hx.add hy
    | smul a x _ hx => rw [Rat.smul_def]; exact hx.scale a
  · rintro ⟨d,l,hl,rfl⟩
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.forall_mem_cons] at hl
      rw [List.map_cons,List.sum_cons]
      exact (Periods C).add_mem (Submodule.subset_span (cube_generator hl.1)) (ih hl.2)

theorem iff_list (hc : C ≠ .ordinary) (x : ℝ) : x ∈ Periods C ↔ ListPeriod C x :=
  (iff_cube hc x).trans (CubeForms.iff_list C x)

end PrimePeriods.AffineExp
#print axioms PrimePeriods.AffineExp.iff_list
