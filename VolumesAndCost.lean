module

public import Applications

@[expose] public section

/-!
# Rational integrals, bit-cost approximation, and endpoint tails

This file extends the ordinary volume formalization and proves (11).
All references to section and equation numbers are to Henriksson, v1, 8 December 2026.
-/

set_option autoImplicit false

/-!
# Absolutely convergent rational integrals in arbitrary affine space

A polynomial quotient is evaluated on a Boolean sign region and extended
by zero. Coefficients are integers because a numerator and a denominator
can share a common multiple of the rational denominators. No bound on
the region, the quotient or its distance from its poles is required.
-/
noncomputable section
namespace PrimePeriods.KZ
open MeasureTheory Grid
open scoped Classical
variable {d : ℕ}

structure Data (d : ℕ) where
  region : Test d
  p : Poly d
  q : Poly d
  regular : ∀ x : Point d, region.run x 0 = true → q.eval x 0 ≠ 0

def Data.f (D : Data d) (x : Point d) :=
  if D.region.run x 0 then D.p.eval x 0 / D.q.eval x 0 else (0:ℝ)

def Data.neg (D : Data d) : Data d :=
  { D with p := .mul (.const (-1)) D.p }

lemma Data.f_neg (D : Data d) (x : Point d) : D.neg.f x = - D.f x := by
  cases h : D.region.run x 0 <;> simp [f,neg,Poly.eval,neg_div,h]

def Data.graph (D : Data d) : Test d :=
  .both (.neg (.pos (.mul (.const (-1)) .last)))
    (.both D.region.atZero (.pos (.mul
      (.add D.p.atZero (.mul (.const (-1)) (.mul .last D.q.atZero))) D.q.atZero)))

lemma Data.graph_iff (D : Data d) (x : Point d) (t : ℝ) :
    D.graph.run x t = true ↔ t ∈ Set.Ico (0:ℝ) (max (D.f x) 0) := by
  simp only [graph,Test.run,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    decide_eq_true_eq,Poly.eval,Poly.eval_atZero,Test.run_atZero,Int.cast_neg,Int.cast_one,
    neg_one_mul,neg_pos,not_lt,Set.mem_Ico,f,lt_max_iff]
  by_cases ht : 0 ≤ t
  · simp only [ht,true_and,not_lt.mpr ht,or_false]
    by_cases h : D.region.run x 0 = true
    · simp only [h,if_true,true_and]
      rcases lt_or_gt_of_ne (D.regular x h) with hq|hq
      · rw [lt_div_iff_of_neg hq,mul_pos_iff]
        simp [hq,not_lt.mpr hq.le,← sub_eq_add_neg,sub_neg]
      · rw [lt_div_iff₀ hq,mul_pos_iff]
        simp [hq,not_lt.mpr hq.le,← sub_eq_add_neg,sub_pos]
    · simp [h,not_lt.mpr ht]
  · simp [ht]

def Data.slice (D : Data d) (z : ℝ × Point d) : ℝ := bit (D.graph.run z.2 z.1)

lemma Data.slice_eq (D : Data d) (x : Point d) :
    (fun t => D.slice (t,x)) = (Set.Ico (0:ℝ) (max (D.f x) 0)).indicator (fun _ => (1:ℝ)) := by
  ext t
  simp [slice,bit,Set.indicator,graph_iff]

lemma Data.slice_value (D : Data d) (x : Point d) :
    (∫ t, D.slice (t,x)) = max (D.f x) 0 := by
  rw [D.slice_eq,integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul,mul_one,
    Measure.real,Real.volume_Ico,sub_zero,ENNReal.toReal_ofReal (le_max_right _ _)]

/-- Fubini with the last coordinate as the height of the positive subgraph. -/
theorem graph_integral (D : Data d) (hi : Integrable D.f) :
    Integrable (indicator (extend D.graph)) ∧
    (∫ z, indicator (extend D.graph) z) = ∫ x, max (D.f x) 0 := by
  let e : Point (d+1) ≃ᵐ ℝ × Point d :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last d)
  have he (z : Point (d+1)) : e z = (z (Fin.last d),fun i => z i.castSucc) := by
    change (z (Fin.last d),fun i => z ((Fin.last d).succAbove i)) = _
    rw [Fin.succAbove_last]
  have hm : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last d)
  have hf : D.slice ∘ e = indicator (extend D.graph) := by
    funext z
    simp only [Function.comp_apply,Data.slice,he,indicator,extend_run]
  have hme : Measurable D.slice := by
    have hh := (nice_indicator (extend D.graph)).1
    rw [← hf] at hh
    have g := hh.comp e.symm.measurable
    rwa [show (D.slice ∘ e) ∘ e.symm = D.slice by ext z; simp] at g
  have hp : Integrable (fun x => max (D.f x) 0) := by
    have ha := (hi.add hi.abs).div_const 2
    exact ha.congr (Filter.Eventually.of_forall fun x => by
      change (D.f x + |D.f x|)/2 = max (D.f x) 0
      rcases le_total 0 (D.f x) with h|h
      · rw [abs_of_nonneg h,max_eq_left h]; ring
      · rw [abs_of_nonpos h,max_eq_right h]; ring)
  have hi' : Integrable D.slice (volume.prod volume) := by
    refine (integrable_prod_iff' hme.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact Filter.Eventually.of_forall fun x => by
        rw [D.slice_eq,integrable_indicator_iff measurableSet_Ico]
        exact integrableOn_const measure_Ico_lt_top.ne
    · have hnorm (t : ℝ) (x : Point d) : ‖D.slice (t,x)‖ = D.slice (t,x) :=
        Real.norm_of_nonneg (bit_bounds _).1
      simp_rw [hnorm,D.slice_value]
      exact hp
  rw [← hf,hm.integrable_comp_emb e.measurableEmbedding,Function.comp_def,hm.integral_comp' D.slice,
      Measure.volume_eq_prod,integral_prod_symm _ hi']
  exact ⟨hi',by simp_rw [D.slice_value]⟩

end PrimePeriods.KZ
end

/-!
# Reduction of rational integrals to volumes

The rational span convention allows finite signed sums. The two
subgraphs of each generator require only one additional coordinate.
-/
noncomputable section
namespace PrimePeriods.KZ
open MeasureTheory Grid
open scoped Classical
variable {d : ℕ}

def Integral (a : ℝ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∃ D : Data d, Integrable D.f ∧ (∫ x, D.f x) = a

def Periods : Submodule ℚ ℝ := Submodule.span ℚ {a | Integral a}

def FiniteVolume (a : ℝ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∃ s : Test d, Integrable (indicator s) ∧ (∫ x, indicator s x) = a

def InBox (s : Test d) (N : ℕ) : Prop :=
  ∀ x : Point d, s.run x 0 = true → ∀ i, |x i| ≤ (N:ℝ)

def BoundedIntegral (a : ℝ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∃ D : Data d, Integrable D.f ∧ (∫ x, D.f x) = a ∧
    ∃ N : ℕ, 0 < N ∧ InBox D.region N ∧ ∀ x, |D.f x| ≤ (N:ℝ)

def BoundedPeriods : Submodule ℚ ℝ := Submodule.span ℚ {a | BoundedIntegral a}

def constantOne (s : Test d) : Data d :=
  ⟨s,.const 1,.const 1,by simp [Poly.eval]⟩

lemma one_eq (s : Test d) : (constantOne s).f = indicator s := by
  ext x
  simp [constantOne,Data.f,Poly.eval,indicator,bit]

theorem finite_is_integral {x : ℝ} (hx : FiniteVolume x) : Integral x := by
  obtain ⟨d,hd,s,hi,rfl⟩ := hx
  refine ⟨d,hd,constantOne s,?_⟩
  rw [one_eq]
  exact ⟨hi,rfl⟩

lemma negative_integrable {D : Data d} (hi : Integrable D.f) : Integrable D.neg.f := by
  rw [show D.neg.f = -D.f by ext x; exact D.f_neg x]
  exact hi.neg

theorem signed_volume (D : Data d) (hi : Integrable D.f) :
    (∫ x, D.f x) = (∫ z, indicator (extend D.graph) z) -
      ∫ z, indicator (extend D.neg.graph) z := by
  rw [(graph_integral D hi).2,(graph_integral D.neg (negative_integrable hi)).2,
    ← integral_sub hi.pos_part (negative_integrable hi).pos_part]
  apply integral_congr_ae
  filter_upwards with x
  change D.f x = max (D.f x) 0 - max (D.neg.f x) 0
  rw [D.f_neg]
  rcases le_total 0 (D.f x) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

theorem integral_is_difference {x : ℝ} (hx : Integral x) :
    ∃ a b, FiniteVolume a ∧ FiniteVolume b ∧ x = a - b := by
  obtain ⟨d,_,D,hi,rfl⟩ := hx
  exact ⟨_,_,⟨d+1,Nat.succ_pos _,_,(graph_integral D hi).1,rfl⟩,
    ⟨d+1,Nat.succ_pos _,_,(graph_integral D.neg (negative_integrable hi)).1,rfl⟩,
    signed_volume D hi⟩

theorem periods_eq_volumes :
    Periods = Submodule.span ℚ {x | FiniteVolume x} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨a,b,ha,hb,rfl⟩ := integral_is_difference hx
    exact (Submodule.span ℚ {x | FiniteVolume x}).sub_mem
      (Submodule.subset_span ha) (Submodule.subset_span hb)
  · exact Submodule.span_le.mpr fun _ h => Submodule.subset_span (finite_is_integral h)

lemma graph_box {D : Data d} {N : ℕ} (h : InBox D.region N) (hb : ∀ x, |D.f x| ≤ (N:ℝ)) :
    InBox (extend D.graph) N := by
  intro z hz i
  rw [extend_run,D.graph_iff] at hz
  let x : Point d := fun j => z j.castSucc
  have ht := hz.1
  have hp : z (Fin.last d) < D.f x :=
    (lt_max_iff.mp hz.2).resolve_right (not_lt.mpr ht)
  have hr : D.region.run x 0 = true := by
    by_contra hn
    simp only [Data.f,if_neg hn] at hp
    exact (not_lt.mpr ht) hp
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change |z (Fin.last d)| ≤ _
    rw [abs_of_nonneg ht]
    exact hp.le.trans ((le_abs_self _).trans (hb x))
  · exact h x hr j

end PrimePeriods.KZ
end

/-!
# Bounded domains with bounded rational integrands
-/
noncomputable section
namespace PrimePeriods.KZ
open MeasureTheory Grid Finset
open scoped Classical Pointwise
variable {d : ℕ}

lemma box_test (I : Finset (Fin d)) : ∃ s : Test d, ∀ x : Point d,
    s.run x 0 = true ↔ ∀ i ∈ I, x i ∈ Set.Icc (0:ℝ) 1 := by
  induction I using Finset.induction_on with
  | empty => exact ⟨.pos (.const 1),by simp [Test.run,Poly.eval]⟩
  | @insert i J _ ih =>
    obtain ⟨s,hs⟩ := ih
    let lo : Test d := .neg (.pos (.mul (.const (-1)) (.coord i)))
    let hi : Test d := .neg (.pos (.add (.coord i) (.const (-1))))
    refine ⟨.both (.both lo hi) s,fun x => ?_⟩
    simp [Test.run,Poly.eval,lo,hi,hs,Set.mem_Icc,sub_nonpos,← sub_eq_add_neg]

theorem cube_bounded {a : ℝ} (ha : CubeVolume a) : BoundedIntegral a := by
  obtain ⟨d,hd,s,rfl⟩ := ha
  obtain ⟨t,ht⟩ := box_test (univ : Finset (Fin d))
  have h (x : Point d) : t.run x 0 = true ↔ x ∈ cube d := by
    simp [ht,cube,Set.mem_Icc,Pi.le_def,forall_and]
  have he : indicator (.both t s) = (cube d).indicator (indicator s) := by
    ext x
    by_cases hx : x ∈ cube d <;> simp [indicator,Set.indicator,bit,Test.run,h,hx]
  refine ⟨d,hd,constantOne (.both t s),?_⟩
  rw [one_eq,he,integrable_indicator_iff (show MeasurableSet (cube d) from measurableSet_Icc),
    integral_indicator (show MeasurableSet (cube d) from measurableSet_Icc),signVolume_eq]
  refine ⟨(nice_indicator _).integrable (cube_finite _),rfl,1,by decide,?_,?_⟩
  · intro x hx i
    have hc := (h x).mp (Bool.and_eq_true _ _ |>.mp hx).1
    rw [abs_of_nonneg (show 0 ≤ x i from hc.1 i),Nat.cast_one]
    exact hc.2 i
  · intro x
    rw [← he,Nat.cast_one]
    exact (abs_of_nonneg (bit_bounds _).1).trans_le (bit_bounds _).2

def affine (N : ℕ) (x : Point d) : Point d := fun i => -(N:ℝ) + (2*(N:ℝ))*x i

lemma pull_poly (N : ℕ) (p : Poly d) : ∃ q : Poly d,
    ∀ x : Point d, q.eval x 0 = p.eval (affine N x) 0 := by
  induction p with
  | const z => exact ⟨.const z,fun _ => rfl⟩
  | last => exact ⟨.last,fun _ => rfl⟩
  | coord i =>
    exact ⟨.add (.const (-(N:ℤ))) (.mul (.const (2*(N:ℤ))) (.coord i)),
      fun x => by simp [Poly.eval,affine]⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨.add a b,fun x => by simp [Poly.eval,ha,hb]⟩
  | mul p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨.mul a b,fun x => by simp [Poly.eval,ha,hb]⟩

lemma pull_test (N : ℕ) (s : Test d) : ∃ t : Test d,
    ∀ x : Point d, t.run x 0 = s.run (affine N x) 0 := by
  induction s with
  | pos p =>
    obtain ⟨a,ha⟩ := pull_poly N p
    exact ⟨.pos a,fun x => by simp [Test.run,ha]⟩
  | neg _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨.neg a,fun x => by simp [Test.run,ha]⟩
  | both _ _ ht hu =>
    obtain ⟨a,ha⟩ := ht
    obtain ⟨b,hb⟩ := hu
    exact ⟨.both a b,fun x => by simp [Test.run,ha,hb]⟩

theorem bounded_volume (hd : 1 ≤ d) {s : Test d} {N : ℕ} (hN : 0 < N) (hs : InBox s N) :
    (∫ x, indicator s x) ∈ VolumeSpan := by
  let v : Point d := fun _ => -(N:ℝ)
  let R : ℝ := 2 * (N:ℝ)
  have hR : 0 < R := by unfold R; positivity
  let S := (fun x => v + x) '' (R • cube d)
  have hS (x : Point d) (hx : x ∉ S) : indicator s x = 0 := by
    have hn : ¬ s.run x 0 = true := by
      intro hr
      apply hx
      refine ⟨x-v,?_,add_sub_cancel _ _⟩
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne']
      constructor <;> intro i
      · change 0 ≤ R⁻¹ * (x i - -(N:ℝ))
        exact mul_nonneg (by positivity) (sub_nonneg.mpr (abs_le.mp (hs x hr i)).1)
      · change R⁻¹ * (x i - -(N:ℝ)) ≤ 1
        rw [← div_eq_inv_mul,div_le_iff₀ hR]
        unfold R
        linarith [(abs_le.mp (hs x hr i)).2]
    simp [indicator,bit,hn]
  obtain ⟨t,ht⟩ := pull_test N s
  have he : signVolume t = (R^d)⁻¹ * ∫ x, indicator s x := by
    rw [signVolume_eq,← setIntegral_eq_integral_of_forall_compl_eq_zero hS]
    unfold S
    rw [(measurePreserving_add_left volume v).setIntegral_image_emb
      (measurableEmbedding_addLeft v) (indicator s)]
    have h := Measure.setIntegral_comp_smul_of_pos volume (fun x => indicator s (v+x)) (cube d) hR
    rw [Module.finrank_pi,Fintype.card_fin,smul_eq_mul] at h
    rw [← h]
    apply setIntegral_congr_fun (show MeasurableSet (cube d) from measurableSet_Icc)
    intro x _
    simp only [indicator,ht]
    rfl
  have hm : signVolume t ∈ VolumeSpan := Submodule.subset_span (show CubeVolume _ from ⟨d,hd,t,rfl⟩)
  have hh := VolumeSpan.smul_mem ((2 * (N:ℚ))^d) hm
  rw [Rat.smul_def,he] at hh
  push_cast at hh
  change R^d * ((R^d)⁻¹ * _) ∈ VolumeSpan at hh
  rwa [mul_inv_cancel_left₀ (pow_ne_zero _ hR.ne')] at hh

end PrimePeriods.KZ
end

/-!
# The compactification step

An affine chart suffices for bounded domains and bounded quotients.
The remaining geometric assertion only concerns sets of finite volume.
-/
noncomputable section
namespace PrimePeriods.KZ
open MeasureTheory Grid

theorem bounded_eq : BoundedPeriods = VolumeSpan := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro a ⟨d,hd,D,hi,rfl,N,hN,hr,hf⟩
    rw [signed_volume D hi]
    have hn : ∀ x, |D.neg.f x| ≤ (N:ℝ) := by simpa [Data.f_neg] using hf
    exact VolumeSpan.sub_mem (bounded_volume (Nat.succ_pos d) hN (graph_box hr hf))
      (bounded_volume (Nat.succ_pos d) hN (graph_box (D := D.neg) hr hn))
  · exact Submodule.span_le.mpr fun _ h => Submodule.subset_span (cube_bounded h)

theorem volume_le_periods : VolumeSpan ≤ Periods := by
  rw [← bounded_eq]
  apply Submodule.span_le.mpr
  rintro a ⟨d,hd,D,hi,he,_⟩
  exact Submodule.subset_span (show Integral a from ⟨d,hd,D,hi,he⟩)

/-- The compactification question for a single finite-volume sign set.
The conclusion uses the volume of one cube set and a positive integer scale. -/
def Compactification : Prop :=
  ∀ a : ℝ, FiniteVolume a → ∃ n : ℕ, 0 < n ∧ CubeVolume (a / n)

theorem periods_iff_compactification : Periods = VolumeSpan ↔ Compactification := by
  constructor
  · intro h a ha
    have hm : a ∈ VolumeSpan := h ▸ (show a ∈ Periods from
      Submodule.subset_span (finite_is_integral ha))
    have hpos : 0 ≤ a := by
      obtain ⟨_,_,s,_,rfl⟩ := ha
      exact integral_nonneg (fun _ => (bit_bounds _).1)
    obtain ⟨n,hn⟩ := exists_nat_gt a
    have hnp : (0:ℝ) < n := hpos.trans_lt hn
    refine ⟨n,by exact_mod_cast hnp,(cube_volume_iff ⟨by positivity,
      (div_le_iff₀ hnp).mpr (by simpa using hn.le)⟩).mpr ?_⟩
    simpa [Rat.smul_def,div_eq_inv_mul] using VolumeSpan.smul_mem (n:ℚ)⁻¹ hm
  · intro h
    apply le_antisymm _ volume_le_periods
    rw [periods_eq_volumes]
    apply Submodule.span_le.mpr
    intro a ha
    obtain ⟨n,hn,hs⟩ := h a ha
    have hc : a / (n:ℝ) ∈ VolumeSpan := Submodule.subset_span hs
    have hm := VolumeSpan.smul_mem (n:ℚ) hc
    rw [Rat.smul_def,Rat.cast_natCast,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at hm
    exact hm

end PrimePeriods.KZ
end

namespace PrimePeriods

theorem bounded_rational_classification (hyp : PrimitiveEstimate) (a : ℝ)
    (ha : a ∈ Set.Icc (0:ℝ) 1) :
    (a ∈ KZ.BoundedPeriods ↔ ∃ R : Rule .ordinary, Density R a) ∧
    (a ∈ KZ.BoundedPeriods ↔ ∃ R : Rule .ordinary, AllDensities R a ∧ PowerSaving R) ∧
    (a ∈ KZ.BoundedPeriods ↔ ∃ R : Rule .ordinary, EulerExponent R a) := by
  rw [KZ.bounded_eq]
  exact ordinary_classification hyp a ha

theorem general_rational_classification (hyp : PrimitiveEstimate) (hc : KZ.Compactification)
    (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    (a ∈ KZ.Periods ↔ ∃ R : Rule .ordinary, Density R a) ∧
    (a ∈ KZ.Periods ↔ ∃ R : Rule .ordinary, AllDensities R a ∧ PowerSaving R) ∧
    (a ∈ KZ.Periods ↔ ∃ R : Rule .ordinary, EulerExponent R a) := by
  rw [KZ.periods_iff_compactification.mpr hc]
  exact ordinary_classification hyp a ha

end PrimePeriods

/-!
# Compiling polynomial signs to straight-line integer programs

The inputs are a common positive denominator J and the numerators
of the point. Division never occurs inside a polynomial program.
-/
namespace PrimePeriods.Machine
open Grid
variable {d J : ℕ}

inductive Expr (d : ℕ)
  | lit (z : ℤ)
  | scale
  | coord (i : Fin d)
  | add (p q : Expr d)
  | mul (p q : Expr d)
  | quo (p q : Expr d)
  | rem (p q : Expr d)

def Expr.run (J : ℕ) (v : Fin d → ℕ) : Expr d → ℤ
  | .lit z => z
  | .scale => J
  | .coord i => v i
  | .add p q => p.run J v + q.run J v
  | .mul p q => p.run J v * q.run J v
  | .quo p q => p.run J v / q.run J v
  | .rem p q => p.run J v % q.run J v

def Expr.weight : Expr d → ℕ
  | .lit z => z.natAbs + 1
  | .scale | .coord _ => 1
  | .add p q | .mul p q | .quo p q | .rem p q => p.weight + q.weight + 1

lemma Expr.positive (p : Expr d) : 0 < p.weight := by
  cases p <;> simp [weight]

structure Fraction (d : ℕ) where
  num : Expr d
  den : Expr d

def compilePoly : Poly d → Fraction d
  | .const z => ⟨.lit z,.lit 1⟩
  | .coord i => ⟨.coord i,.scale⟩
  | .last => ⟨.lit 0,.lit 1⟩
  | .add p q =>
    let a := compilePoly p
    let b := compilePoly q
    ⟨.add (.mul a.num b.den) (.mul b.num a.den),.mul a.den b.den⟩
  | .mul p q =>
    let a := compilePoly p
    let b := compilePoly q
    ⟨.mul a.num b.num,.mul a.den b.den⟩

noncomputable def point (J : ℕ) (v : Fin d → ℕ) : Point d := fun i => (v i:ℝ) / J

theorem poly_correct (hJ : 0 < J) (v : Fin d → ℕ) (p : Poly d) :
    0 < (compilePoly p).den.run J v ∧
    ((compilePoly p).num.run J v : ℝ) =
      ((compilePoly p).den.run J v : ℝ) * p.eval (point J v) 0 := by
  induction p with
  | const z => simp [compilePoly,Expr.run,Poly.eval]
  | last => simp [compilePoly,Expr.run,Poly.eval]
  | coord i =>
    simp [compilePoly,Expr.run,point,Poly.eval,hJ,
      mul_div_cancel₀ _ (show (J:ℝ) ≠ 0 by positivity)]
  | add p q hp hq =>
    simp only [compilePoly,Expr.run,Poly.eval,Int.cast_add,Int.cast_mul,hp.2,hq.2]
    exact ⟨mul_pos hp.1 hq.1,by ring⟩
  | mul p q hp hq =>
    simp only [compilePoly,Expr.run,Poly.eval,Int.cast_mul,hp.2,hq.2]
    exact ⟨mul_pos hp.1 hq.1,by ring⟩

inductive Program (d : ℕ)
  | pos (p : Expr d)
  | neg (s : Program d)
  | both (s t : Program d)

def Program.run (J : ℕ) (v : Fin d → ℕ) : Program d → Bool
  | .pos p => decide (0 < p.run J v)
  | .neg s => !(s.run J v)
  | .both s t => s.run J v && t.run J v

def translate : Test d → Program d
  | .pos p => .pos (compilePoly p).num
  | .neg t => .neg (translate t)
  | .both s t => .both (translate s) (translate t)

theorem correct (hJ : 0 < J) (v : Fin d → ℕ) (s : Test d) :
    (translate s).run J v = s.run (point J v) 0 := by
  induction s with
  | pos p =>
    obtain ⟨ha,hb⟩ := poly_correct hJ v p
    simp only [translate,Program.run,Test.run]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq,← Int.cast_pos (R := ℝ),hb,
      mul_pos_iff_of_pos_left (Int.cast_pos.mpr ha)]
  | neg _ ih => simp [translate,Program.run,Test.run,ih]
  | both _ _ ht hu => simp [translate,Program.run,Test.run,ht,hu]

end PrimePeriods.Machine

/-!
# Uniform bounds on all intermediate integer values
-/
namespace PrimePeriods.Machine
variable {d J B : ℕ} {v : Fin d → ℕ}

lemma Expr.children (hB : 2 ≤ B) (a b : ℕ) :
    B^a + B^b ≤ B^(a+b+1) := by
  have ha := Nat.pow_le_pow_right (by omega : 0 < B) (Nat.le_add_right a b)
  have hb := Nat.pow_le_pow_right (by omega : 0 < B) (Nat.le_add_left b a)
  rw [pow_succ]
  exact (add_le_add ha hb).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hB)

theorem Expr.height (hB : 2 ≤ B) (hJ : J ≤ B) (hv : ∀ i, v i ≤ B) (p : Expr d) :
    (p.run J v).natAbs ≤ B^p.weight := by
  induction p with
  | lit z =>
    exact (@Nat.lt_two_pow_self z.natAbs).le.trans ((Nat.pow_le_pow_right (by decide)
      (Nat.le_succ _)).trans (Nat.pow_le_pow_left hB _))
  | coord i => simpa [run,weight] using hv i
  | scale => simpa [run,weight] using hJ
  | add p q hp hq =>
    exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add hp hq).trans (children hB _ _))
  | mul p q hp hq =>
    rw [run,weight,Int.natAbs_mul]
    refine (Nat.mul_le_mul hp hq).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  | quo p q hp _ =>
    exact (Int.natAbs_ediv_le_natAbs _ _).trans (hp.trans
      (Nat.pow_le_pow_right (by omega) (by simp only [weight]; omega)))
  | rem p q hp hq =>
    rw [run,weight]
    refine le_trans (b := B^p.weight + B^q.weight) ?_ (children hB _ _)
    by_cases h : q.run J v = 0
    · simp [h]; omega
    rw [Int.natAbs_emod _ h]
    have hlt := Nat.mod_lt (p.run J v).natAbs (Int.natAbs_pos.mpr h)
    split <;> omega

/-- The gap from zero is effective even in a dimension-dependent
family of rational grids. -/
theorem magnitude (hB : 2 ≤ B) (hJ : 0 < J) (hJB : J ≤ B) (hv : ∀ i, v i ≤ B)
    (p : Poly d) (N : ℕ) (hn : (compilePoly p).num.weight ≤ N)
    (hd : (compilePoly p).den.weight ≤ N) :
    |p.eval (point J v) 0| ≤ (B:ℝ)^N ∧
    (p.eval (point J v) 0 ≠ 0 → 1 ≤ (B:ℝ)^N * |p.eval (point J v) 0|) := by
  have hu (e : Expr d) (he : e.weight ≤ N) : |(e.run J v:ℝ)| ≤ (B:ℝ)^N := by
    have h := (Expr.height hB hJB hv e).trans (Nat.pow_le_pow_right (by omega) he)
    exact_mod_cast (show |e.run J v| ≤ (B:ℤ)^N from by
      rw [← Int.natCast_natAbs]; exact_mod_cast h)
  obtain ⟨hp,he⟩ := poly_correct hJ v p
  have h1 : (1:ℝ) ≤ ((compilePoly p).den.run J v:ℝ) := by
    exact_mod_cast (show 1 ≤ (compilePoly p).den.run J v by omega)
  have hn' := hu _ hn
  have hd' := hu _ hd
  rw [he,abs_mul,abs_of_pos (zero_lt_one.trans_le h1)] at hn'
  rw [abs_of_pos (zero_lt_one.trans_le h1)] at hd'
  refine ⟨(le_mul_of_one_le_left (abs_nonneg _) h1).trans hn',fun h => ?_⟩
  have hne : (compilePoly p).num.run J v ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero] at he
    exact (mul_ne_zero (zero_lt_one.trans_le h1).ne' h) he.symm
  have hl : (1:ℝ) ≤ |((compilePoly p).num.run J v:ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  rw [he,abs_mul,abs_of_pos (zero_lt_one.trans_le h1)] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right hd' (abs_nonneg _))

end PrimePeriods.Machine

/-!
# A polynomial height bound on the rational grid

Write a sign polynomial as a univariate polynomial in the endpoint
variable. Its coefficients are themselves sign-language polynomials.
This proof covers specializations where the degree drops.
-/
noncomputable section
namespace PrimePeriods.Vertical
open Polynomial Finset Machine
open scoped Classical
variable {d : ℕ}

def line (x : Point d) : Poly d → ℝ[X]
  | .const z => C (z:ℝ)
  | .last => X
  | .coord j => C (x j)
  | .add a b => line x a + line x b
  | .mul a b => line x a * line x b

def degree : Poly d → ℕ
  | .const _ | .coord _ => 0
  | .last => 1
  | .add a b => max (degree a) (degree b)
  | .mul a b => degree a + degree b

lemma eval_line (x : Point d) (p : Poly d) (t : ℝ) :
    (line x p).eval t = p.eval x t := by
  induction p <;> simp [line,Poly.eval, *]

lemma degree_line (x : Point d) (p : Poly d) :
    (line x p).natDegree ≤ degree p := by
  induction p with
  | const _ | last | coord _ => simp [line,degree]
  | add p q hp hq => exact (natDegree_add_le _ _).trans (max_le_max hp hq)
  | mul p q hp hq => exact natDegree_mul_le.trans (Nat.add_le_add hp hq)

lemma sum_poly {ι : Type} (S : Finset ι) (f : ι → Point d → ℝ)
    (h : ∀ i, ∃ p : Poly d, ∀ x, p.eval x 0 = f i x) :
    ∃ p : Poly d, ∀ x, p.eval x 0 = ∑ i ∈ S, f i x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨.const 0,by simp [Poly.eval]⟩
  | @insert i S hi ih =>
    obtain ⟨a,ha⟩ := h i
    obtain ⟨b,hb⟩ := ih
    exact ⟨.add a b,by simp [Poly.eval,ha,hb,hi]⟩

lemma coeff_poly (p : Poly d) (i : ℕ) :
    ∃ q : Poly d, ∀ x, q.eval x 0 = (line x p).coeff i := by
  induction p generalizing i with
  | const z =>
    by_cases h : i = 0
    · exact ⟨.const z,by simp [line,Poly.eval,h]⟩
    · exact ⟨.const 0,fun _ => by simp only [line,Poly.eval,coeff_C,if_neg h,Int.cast_zero]⟩
  | last =>
    by_cases h : 1 = i
    · exact ⟨.const 1,by simp [line,Poly.eval,coeff_X,h]⟩
    · exact ⟨.const 0,by simp [line,Poly.eval,coeff_X,h]⟩
  | coord j =>
    by_cases h : i = 0
    · exact ⟨.coord j,by simp [line,Poly.eval,h]⟩
    · exact ⟨.const 0,fun _ => by simp only [line,Poly.eval,coeff_C,if_neg h,Int.cast_zero]⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp i
    obtain ⟨b,hb⟩ := hq i
    exact ⟨.add a b,by simp [line,Poly.eval,ha,hb]⟩
  | mul p q hp hq =>
    simp only [line,coeff_mul]
    refine sum_poly (antidiagonal i)
      (fun j x => (line x p).coeff j.1 * (line x q).coeff j.2) ?_
    intro j
    obtain ⟨a,ha⟩ := hp j.1
    obtain ⟨b,hb⟩ := hq j.2
    exact ⟨.mul a b,by simp [Poly.eval,ha,hb]⟩

theorem coeff_height (p : Poly d) :
    ∃ N : ℕ, ∀ (J : ℕ), 2 ≤ J → ∀ v : Fin d → ℕ, (∀ i, v i ≤ J) →
      ∀ i ≤ degree p, let a := (line (point J v) p).coeff i
        |a| ≤ (J:ℝ)^N ∧ (a ≠ 0 → 1 ≤ (J:ℝ)^N * |a|) := by
  choose q hq using coeff_poly p
  let f (i : ℕ) := max (compilePoly (q i)).num.weight (compilePoly (q i)).den.weight
  refine ⟨(range (degree p+1)).sup f,?_⟩
  intro J hJ v hv i hi
  dsimp only
  rw [← hq]
  have hb := Finset.le_sup (f := f) (show i ∈ range (degree p+1) by rw [mem_range]; omega)
  exact magnitude hJ (by omega) le_rfl hv _ _ ((le_max_left _ _).trans hb) ((le_max_right _ _).trans hb)

lemma root_estimate (p : ℝ[X]) (hp : p ≠ 0) {D : ℕ} (hD : p.natDegree ≤ D)
    {R : ℝ} (hR : 0 ≤ R) (h : ∀ i ≤ D, |p.coeff i| ≤ R ∧
      (p.coeff i ≠ 0 → 1 ≤ R * |p.coeff i|)) {t : ℝ} (ht : 1 ≤ t) (he : p.eval t = 0) :
    t ≤ D * R^2 := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  let n := p.natDegree
  have hl := (h n hD).2 (leadingCoeff_ne_zero.mpr hp)
  rw [eval_eq_sum_range,sum_range_succ] at he
  have he' : p.coeff n * t^n = - ∑ i ∈ range n, p.coeff i * t^i :=
    eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he)
  have he'' : |p.coeff n| * t^n * t ≤ (D:ℝ) * (R*t^n) := by
    rw [show |p.coeff n| * t^n = |p.coeff n * t^n| by rw [abs_mul,abs_of_pos (pow_pos ht0 n)],he',abs_neg]
    refine le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) ht0.le) ?_
    rw [sum_mul]
    refine le_trans (b := ∑ _i ∈ range n, R*t^n) ?_ ?_
    · apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      rw [abs_mul,abs_of_pos (pow_pos ht0 _),mul_assoc,← pow_succ]
      exact mul_le_mul (h i (hi'.le.trans hD)).1 (pow_le_pow_right₀ ht hi')
        (by positivity) hR
    · rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ D by exact_mod_cast hD) (by positivity)
  have hb := mul_le_mul_of_nonneg_left he'' hR
  apply le_of_mul_le_mul_right _ (pow_pos ht0 n)
  calc
    _ ≤ (R * |p.coeff n|) * (t * t^n) := le_mul_of_one_le_left (by positivity) hl
    _ = R * (|p.coeff n| * t^n * t) := by ring
    _ ≤ _ := hb
    _ = _ := by ring

end PrimePeriods.Vertical
end

/-!
# Stabilization of vertical signs on rational grids

A finite endpoint at a grid point cannot exceed a fixed power of the
denominator. All polynomials are allowed to specialize to zero.
-/
noncomputable section
namespace PrimePeriods.Vertical
open Polynomial Finset Machine Grid
open scoped Classical
variable {d : ℕ}

lemma poly_stable (p : Poly d) :
    ∃ L : ℕ, 0 < L ∧ ∀ J : ℕ, 2 ≤ J → ∀ v : Fin d → ℕ, (∀ i, v i ≤ J) →
    ∀ a b : ℝ, (J:ℝ)^L ≤ a → a ≤ b →
    (0 < p.eval (point J v) a ↔ 0 < p.eval (point J v) b) := by
  obtain ⟨N,hN⟩ := coeff_height p
  let L := degree p + N*2 + 1
  refine ⟨L,by unfold L; omega,?_⟩
  intro J hJ v hv a b ha hab
  have hj : (1:ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  let r := line (point J v) p
  have hn : (degree p:ℝ) < (J:ℝ)^degree p := by
    exact_mod_cast (@Nat.lt_two_pow_self (degree p)).trans_le (Nat.pow_le_pow_left hJ _)
  have he : (degree p:ℝ) * ((J:ℝ)^N)^2 < (J:ℝ)^L := by
    refine lt_of_lt_of_le ?_ (pow_le_pow_right₀ hj (Nat.le_succ (degree p+N*2)))
    rw [pow_add,pow_mul]
    exact mul_lt_mul_of_pos_right hn (by positivity)
  have noRoot : ¬∃ t ∈ r.roots.toFinset, t ∈ Set.Icc a b := by
    rintro ⟨t,ht,ht',_⟩
    have hr : r ≠ 0 := by intro h; simp [h] at ht
    have ht1 := (one_le_pow₀ (n := L) hj).trans (ha.trans ht')
    have hrt : r.eval t = 0 := (mem_roots hr).mp (Multiset.mem_toFinset.mp ht)
    exact (not_lt.mpr (ha.trans ht')) ((root_estimate r hr (degree_line _ _)
      (by positivity) (hN J hJ v hv) ht1 hrt).trans_lt he)
  rw [← eval_line,← eval_line]
  have h1 : a ∈ Set.Icc a b := ⟨le_rfl,hab⟩
  have h2 : b ∈ Set.Icc a b := ⟨hab,le_rfl⟩
  exact ⟨fun h => by_contra fun nh => noRoot (sign_crossing r h2 h1 (le_of_not_gt nh) h),
    fun h => by_contra fun nh => noRoot (sign_crossing r h1 h2 (le_of_not_gt nh) h)⟩

lemma test_stable (s : Test d) :
    ∃ L : ℕ, 0 < L ∧ ∀ J : ℕ, 2 ≤ J → ∀ v : Fin d → ℕ, (∀ i, v i ≤ J) →
    ∀ a b : ℝ, (J:ℝ)^L ≤ a → a ≤ b →
    s.run (point J v) a = s.run (point J v) b := by
  induction s with
  | pos p =>
    obtain ⟨L,hL,h⟩ := poly_stable p
    refine ⟨L,hL,fun J hJ v hv a b ha hb => ?_⟩
    exact Bool.eq_iff_iff.mpr (by simp [Test.run,h J hJ v hv a b ha hb])
  | neg _ ih =>
    obtain ⟨L,hL,h⟩ := ih
    exact ⟨L,hL,fun J hJ v hv a b ha hb => by simp [Test.run,h J hJ v hv a b ha hb]⟩
  | both _ _ ht hu =>
    obtain ⟨L,hL,h⟩ := ht
    obtain ⟨M,_,g⟩ := hu
    refine ⟨max L M,hL.trans_le (le_max_left _ _),?_⟩
    intro J hJ v hv a b ha hb
    have hj : (1:ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
    rw [Test.run,Test.run,
      h J hJ v hv a b ((pow_le_pow_right₀ hj (le_max_left _ _)).trans ha) hb,
      g J hJ v hv a b ((pow_le_pow_right₀ hj (le_max_right _ _)).trans ha) hb]

theorem endpoint_height {s : Test d} (hs : s.interval) :
    ∃ L : ℕ, 0 < L ∧ ∀ J : ℕ, 2 ≤ J → ∀ v : Index d J,
      s.endpoint (sample v 0) ≤ (J:ℝ)^L := by
  obtain ⟨L,hL,h⟩ := test_stable s
  refine ⟨L,hL,?_⟩
  intro J hJ v
  let u := fun i => (v i).val
  have hv : ∀ i, u i ≤ J := fun i => (v i).isLt.le
  have h0 : sample v 0 = point J u := by ext i; simp [sample,point,u]
  have hx : point J u ∈ cube d := by
    constructor <;> intro i
    · change 0 ≤ (u i:ℝ)/J
      positivity
    · change (u i:ℝ)/J ≤ 1
      rw [div_le_iff₀ (by positivity : 0 < (J:ℝ)),one_mul]
      exact_mod_cast hv i
  rw [h0]
  obtain ⟨hn,hc⟩ := hs _ hx
  by_contra! hlt
  have hp := (hc _ (by positivity : 0 ≤ (J:ℝ)^L)).mpr hlt
  rw [h J hJ u hv _ _ le_rfl hlt.le,hc _ hn] at hp
  exact (lt_irrefl _) hp

end PrimePeriods.Vertical
end

/-!
# Power decay for unbounded endpoints, equation (11)

At the coarse grid of denominator J the exceptional set is empty
above J^L. Its volume is bounded by the sign discrepancy on that grid.
This avoids any regularity assumption on the graph of the endpoint.
-/
noncomputable section
namespace PrimePeriods.Vertical
open MeasureTheory Grid Filter
open scoped Classical
variable {d : ℕ}

def freezePoly (n : ℕ) : Poly d → Poly d
  | .const z => .const z
  | .coord j => .coord j
  | .last => .const n
  | .add p q => .add (freezePoly n p) (freezePoly n q)
  | .mul p q => .mul (freezePoly n p) (freezePoly n q)

def freeze (n : ℕ) : Test d → Test d
  | .pos p => .pos (freezePoly n p)
  | .neg t => .neg (freeze n t)
  | .both s t => .both (freeze n s) (freeze n t)

lemma freeze_eval (n : ℕ) (p : Poly d) (x : Point d) :
    (freezePoly n p).eval x 0 = p.eval x n := by
  induction p <;> simp [freezePoly,Poly.eval, *]

lemma freeze_run (n : ℕ) (s : Test d) (x : Point d) :
    (freeze n s).run x 0 = s.run x n := by
  induction s <;> simp [freeze,Test.run,freeze_eval, *]

lemma freeze_degree (n : ℕ) (p : Poly d) :
    (freezePoly n p).degreeBound = p.degreeBound := by
  induction p <;> simp [freezePoly,Poly.degreeBound, *]

lemma freeze_size (n : ℕ) (s : Test d) :
    (freeze n s).complexity = s.complexity := by
  induction s <;> simp [freeze,Test.complexity,freeze_degree, *]

lemma grid_mem {J : ℕ} (hJ : 0 < J) (v : Index d J) {x : Point d} (hx : x ∈ cube d) :
    sample v x ∈ cube d := by
  constructor <;> intro i
  · have hi : 0 ≤ x i := hx.1 i
    change 0 ≤ ((v i).val + x i) / J
    positivity
  · change ((v i).val + x i) / (J:ℝ) ≤ 1
    rw [div_le_iff₀ (by positivity : 0 < (J:ℝ)),one_mul]
    have h : ((v i).val:ℝ) + 1 ≤ J := by exact_mod_cast (show (v i).val + 1 ≤ J from (v i).isLt)
    linarith [show x i ≤ 1 from hx.2 i]

lemma zero_mem (d : ℕ) : (0 : Point d) ∈ cube d := ⟨le_rfl,fun _ => (zero_le_one : (0:ℝ) ≤ 1)⟩

def tailSet (s : Test d) (t : ℝ) := cube d ∩ {x | t < s.endpoint x}

lemma tail_eq {s : Test d} (hs : s.interval) (n : ℕ) :
    volume.real (tailSet s n) = signVolume (freeze n s) := by
  unfold signVolume
  congr 1
  ext x
  simp only [tailSet,Set.mem_inter_iff,Set.mem_setOf_eq,freeze_run]
  exact and_congr_right fun hx => ((hs x hx).2 n (by positivity)).symm

lemma tail_grid {s : Test d} (hs : s.interval) :
    ∃ L : ℕ, 0 < L ∧ ∀ J : ℕ, 2 ≤ J →
      volume.real (tailSet s ((J:ℝ)^L)) ≤ (d:ℝ)*(2*s.complexity)/J := by
  obtain ⟨L,hL,h⟩ := endpoint_height hs
  refine ⟨L,hL,?_⟩
  intro J hJ
  have hj : 0 < J := by omega
  have ht := sign_rate (freeze (J^L) s) J hj 0 (zero_mem d)
  have he (v : Index d J) : indicator (freeze (J^L) s) (sample v 0) = 0 := by
    have hc := (hs _ (grid_mem hj v (zero_mem d))).2 (J^L:ℕ) (by positivity)
    have hn : ¬ s.run (sample v 0) ((J^L:ℕ):ℝ) = true :=
      mt hc.mp (not_lt.mpr (by rw [Nat.cast_pow]; exact h J hJ v))
    simp only [indicator,bit,freeze_run,if_neg hn]
  have ha : average J (indicator (freeze (J^L) s)) 0 = 0 := by
    change (∑ v : Index d J, indicator (freeze (J^L) s) (sample v 0)) / (J:ℝ)^d = 0
    rw [Finset.sum_eq_zero (fun v _ => he v),zero_div]
  rw [ha,zero_sub,abs_neg,freeze_size,← signVolume_eq,← tail_eq hs,Nat.cast_pow] at ht
  exact (le_abs_self _).trans ht

/-- Explicit decay for all sufficiently large real cutoffs. -/
theorem phase_tail {s : Test d} (hs : s.interval) :
    ∃ L : ℕ, 0 < L ∧ ∀ T : ℝ, (2:ℝ)^L ≤ T →
      volume.real (tailSet s T) ≤ (4*d*s.complexity:ℝ) * T ^ (- (L:ℝ)⁻¹) := by
  obtain ⟨L,hL,h⟩ := tail_grid hs
  refine ⟨L,hL,?_⟩
  intro T hT
  have ht : 0 < T := (by positivity : 0 < (2:ℝ)^L).trans_le hT
  let R := T ^ (L:ℝ)⁻¹
  have hr : R^L = T := Real.rpow_inv_natCast_pow ht.le hL.ne'
  have hrp : 0 < R := by unfold R; positivity
  have hr2 : 2 ≤ R := by
    by_contra! hh
    have hl : R^L < (2:ℝ)^L := pow_lt_pow_left₀ hh hrp.le hL.ne'
    exact (not_lt.mpr hT) (hr.symm.trans_lt hl)
  let J := ⌊R⌋₊
  have hj : 2 ≤ J := Nat.le_floor (by norm_num; exact hr2)
  have hj1 : (2:ℝ) ≤ J := by exact_mod_cast hj
  have hsub : tailSet s T ⊆ tailSet s ((J:ℝ)^L) := by
    intro x hx
    exact ⟨hx.1,lt_of_le_of_lt ((pow_le_pow_left₀ (Nat.cast_nonneg J)
      (Nat.floor_le hrp.le) L).trans_eq hr) hx.2⟩
  have hm := measureReal_mono (μ := volume) hsub
    ((measure_mono Set.inter_subset_left).trans_lt (cube_finite d)).ne
  refine hm.trans ((h J hj).trans ?_)
  rw [Real.rpow_neg ht.le,← div_eq_mul_inv]
  change _ ≤ _ / R
  rw [div_le_div_iff₀ (by positivity : 0 < (J:ℝ)) hrp]
  have hb : R ≤ 2 * (J:ℝ) := by linarith [show R < (J:ℝ)+1 from Nat.lt_floor_add_one R]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (d:ℝ)*(2*s.complexity))).trans_eq
    (by ring)

end PrimePeriods.Vertical
end

/-!
# Instruction traces and a bit-cost semantics

Each instruction writes one signed integer. Boolean registers hold zero
or one. The trace lists all writes for a single evaluation. Local storage
can be reused in the next iteration. Time is charged by the square of
the register width plus a constant per instruction. This is a fixed
integer-register cost model with no real primitives.
-/
namespace PrimePeriods.Machine
variable {d B J : ℕ} {v : Fin d → ℕ}

def Expr.trace (J : ℕ) (v : Fin d → ℕ) (p : Expr d) : List ℤ :=
  p.run J v :: match p with
    | .lit _ | .scale | .coord _ => []
    | .add a b | .mul a b | .quo a b | .rem a b => a.trace J v ++ b.trace J v

lemma Expr.trace_length (J : ℕ) (v : Fin d → ℕ) (p : Expr d) :
    (p.trace J v).length ≤ p.weight := by
  induction p <;> simp only [trace,List.length_cons,List.length_append,List.length_nil,weight] <;> omega

lemma Expr.trace_height (hB : 2 ≤ B) (hJ : J ≤ B) (hv : ∀ i, v i ≤ B)
    (p : Expr d) (z : ℤ) (hz : z ∈ p.trace J v) : z.natAbs ≤ B^p.weight := by
  have h (a : Expr d) : (a.run J v).natAbs ≤ B^a.weight := height hB hJ hv a
  induction p <;> rw [trace,List.mem_cons] at hz <;> rcases hz with rfl|hz
  all_goals try exact h _
  all_goals try contradiction
  case lit.inl => exact h (.lit z)
  all_goals
    rename_i a b ha hb'
    rcases List.mem_append.mp hz with hz|hz
    · exact (ha hz).trans (Nat.pow_le_pow_right (by omega) (by simp only [weight]; omega))
    · exact (hb' hz).trans (Nat.pow_le_pow_right (by omega) (by simp only [weight]; omega))

def Program.weight : Program d → ℕ
  | .pos p => p.weight + 1
  | .neg t => t.weight + 1
  | .both t u => t.weight + u.weight + 1

def Program.trace (J : ℕ) (v : Fin d → ℕ) (p : Program d) : List ℤ :=
  (if p.run J v then (1:ℤ) else 0) :: match p with
    | .pos a => a.trace J v
    | .neg a => a.trace J v
    | .both a b => a.trace J v ++ b.trace J v

lemma Program.trace_length (J : ℕ) (v : Fin d → ℕ) (p : Program d) :
    (p.trace J v).length ≤ p.weight := by
  induction p with
  | pos e => simpa only [trace,List.length_cons,weight] using Nat.succ_le_succ (e.trace_length J v)
  | neg a ha => simpa only [trace,List.length_cons,weight] using Nat.succ_le_succ ha
  | both a b ha hb =>
    simpa only [trace,List.length_cons,List.length_append,weight] using
      Nat.succ_le_succ (Nat.add_le_add ha hb)

lemma Program.trace_height (hB : 2 ≤ B) (hJ : J ≤ B) (hv : ∀ i, v i ≤ B)
    (p : Program d) (z : ℤ) (hz : z ∈ p.trace J v) : z.natAbs ≤ B^p.weight := by
  have hb (b : Bool) (n : ℕ) : (if b then (1:ℤ) else 0).natAbs ≤ B^n := by
    have := Nat.one_le_pow n B (by omega)
    cases b <;> simp [this]
  induction p with
  | pos e =>
    rw [trace,List.mem_cons] at hz
    rcases hz with rfl|hz
    · exact hb _ _
    exact (Expr.trace_height hB hJ hv e z hz).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  | neg a ha =>
    rw [trace,List.mem_cons] at hz
    rcases hz with rfl|hz
    · exact hb _ _
    exact (ha hz).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  | both a b ha hb' =>
    rw [trace,List.mem_cons] at hz
    rcases hz with rfl|hz
    · exact hb _ _
    rcases List.mem_append.mp hz with hz|hz
    · exact (ha hz).trans (Nat.pow_le_pow_right (by omega) (by simp only [weight]; omega))
    · exact (hb' hz).trans (Nat.pow_le_pow_right (by omega) (by simp only [weight]; omega))

end PrimePeriods.Machine

/-!
# Single-counter streaming on the grid

Program input zero is the counter. Each coordinate is extracted by
division by a fixed power of the scale, then taking a remainder.
The only state carried between iterations is the index and the tally.
-/
namespace PrimePeriods.Machine
open Grid Finset Names
variable {d J : ℕ}

def radix : ℕ → Expr 1
  | 0 => .lit 1
  | n+1 => .mul (radix n) .scale

lemma radix_correct (n J a : ℕ) :
    (radix n).run J (fun _ => a) = (J:ℤ)^n := by
  induction n <;> simp [radix,Expr.run,pow_succ, *]

def indexExpr : Expr d → Expr 1
  | .lit z => .lit z
  | .scale => .scale
  | .coord i => .rem (.quo (.coord 0) (radix i.val)) .scale
  | .add a b => .add (indexExpr a) (indexExpr b)
  | .mul a b => .mul (indexExpr a) (indexExpr b)
  | .quo a b => .quo (indexExpr a) (indexExpr b)
  | .rem a b => .rem (indexExpr a) (indexExpr b)

def indexProgram : Program d → Program 1
  | .pos p => .pos (indexExpr p)
  | .neg t => .neg (indexProgram t)
  | .both s t => .both (indexProgram s) (indexProgram t)

lemma expr_index (p : Expr d) (a : Fin (J^d)) :
    (indexExpr p).run J (fun _ => a.val) =
      p.run J (fun i => (finFunctionFinEquiv.symm a i).val) := by
  induction p with
  | coord i =>
    simp only [indexExpr,Expr.run,radix_correct,finFunctionFinEquiv_symm_apply_val,
      Int.natCast_emod,Int.natCast_ediv,Nat.cast_pow]
  | _ => simp only [indexExpr,Expr.run, *]

lemma program_index (s : Program d) (a : Fin (J^d)) :
    (indexProgram s).run J (fun _ => a.val) =
      s.run J (fun i => (finFunctionFinEquiv.symm a i).val) := by
  induction s <;> simp only [indexProgram,Program.run,expr_index, *]

def kernel (s : Test d) := indexProgram (translate s)

theorem kernel_correct (s : Test d) (hJ : 0 < J) (a : Fin (J^d)) :
    (kernel s).run J (fun _ => a.val) = s.run (sample (finFunctionFinEquiv.symm a) 0) 0 := by
  rw [kernel,program_index,correct hJ]
  have hp (v : Index d J) : point J (fun i => (v i).val) = sample v 0 := by
    ext i
    simp [point,sample]
  rw [hp]

def increment (p : Program 1) (J a : ℕ) := bif p.run J (fun _ => a) then 1 else 0

def loop (p : Program 1) (J : ℕ) : ℕ → ℕ
  | 0 => 0
  | a+1 => loop p J a + increment p J a

lemma loop_le (p : Program 1) (J a : ℕ) : loop p J a ≤ a := by
  induction a with
  | zero => exact le_rfl
  | succ a ih =>
    rw [loop,increment]
    cases p.run J (fun _ => a) <;> simp only [cond_true,cond_false] <;> omega

lemma loop_sum (p : Program 1) (J a : ℕ) :
    loop p J a = ∑ i ∈ range a, increment p J i := by
  induction a <;> simp [loop,sum_range_succ, *]

def ordinaryProgram (d i : ℕ) := kernel ((Syntax.test d).run i)

theorem loop_correct (d i : ℕ) (hJ : 0 < J) :
    loop (ordinaryProgram d i) J (J^(d+1)) = Syntax.count d J i := by
  rw [loop_sum,Syntax.count]
  apply sum_congr rfl
  intro a ha
  have hh := kernel_correct ((Syntax.test d).run i) hJ (⟨a,mem_range.mp ha⟩ : Fin (J^(d+1)))
  rw [← Syntax.logic_correct d hJ _ i] at hh
  unfold increment ordinaryProgram
  rw [show (kernel ((Syntax.test d).run i)).run J (fun _ => a) =
    (Syntax.logic d J a).run i from hh]

structure Layout where
  dim : ℕ
  code : ℕ
  whole : ℤ

namespace Layout
variable (L : Layout)

def scale (n : ℕ) := Syntax.size L.dim L.code n
def passes (n : ℕ) := (L.scale n)^(L.dim+1)
def program := ordinaryProgram L.dim L.code
def hits (n : ℕ) := loop L.program (L.scale n) (L.passes n)
def numerator (n : ℕ) : ℤ := L.whole * L.passes n + L.hits n
def output (n : ℕ) : ℚ := (L.numerator n : ℚ) / L.passes n

lemma positive (n : ℕ) : 0 < L.scale n := by unfold scale Syntax.size; positivity

theorem error (n : ℕ) :
    |(L.output n:ℝ) - ((L.whole:ℝ) + signVolume ((Syntax.test L.dim).run L.code))| ≤
      (eps n:ℝ) := by
  have h := Syntax.approximation L.dim L.code n
  have hd : (L.passes n:ℝ) ≠ 0 := by
    exact_mod_cast (pow_pos (L.positive n) (L.dim+1)).ne'
  have he : L.hits n = Syntax.count L.dim (L.scale n) L.code :=
    loop_correct _ _ (L.positive n)
  have hpos : 0 < Syntax.size L.dim L.code n := L.positive n
  rw [Syntax.approx,Syntax.decode_fraction _ (pow_pos hpos (L.dim+1))] at h
  push_cast at h
  rw [output,numerator,he]
  push_cast
  rw [add_div,mul_div_cancel_right₀ _ hd,add_sub_add_left_eq_sub]
  unfold passes
  push_cast
  exact h

end Layout
end PrimePeriods.Machine

/-!
# Bit costs of the ordinary streaming algorithm

Registers store signed integers of magnitude ≤ 2^w, using w+2
bits. A word operation, including quotient, remainder and binary shift,
costs (w+2)^2. The static budget counts every instruction of both
branches. Radix powers are generated by repeated multiplication.
The one-time load, tally, comparison and final rational output have
reserved registers. No list of grid points is kept by the algorithm.
-/
namespace PrimePeriods.Machine
open Names
namespace Layout
variable (L : Layout)

def factor := (L.dim+1) * (2 * Syntax.complexity.run L.code) + 1
def registers := L.program.weight + L.dim + 16
def time (n w : ℕ) := (L.passes n + 1) * L.registers * (w+2)^2
def space (w : ℕ) := L.registers * (w+2)

/-- The input, shifted unit, scale, loop limit, final multiplication,
output and every register in every iteration fit into the chosen width. -/
def Fits (n w : ℕ) : Prop :=
  n+1 ≤ 2^w ∧ 2^(n+1) ≤ 2^w ∧ L.factor ≤ 2^w ∧
  L.scale n ≤ 2^w ∧ L.passes n ≤ 2^w ∧
  L.whole.natAbs ≤ 2^w ∧ L.whole.natAbs * L.passes n ≤ 2^w ∧
  (L.numerator n).natAbs ≤ 2^w ∧
  (∀ a ≤ L.passes n, loop L.program (L.scale n) a ≤ 2^w) ∧
  (∀ a < L.passes n,
    let trace := L.program.trace (L.scale n) (fun _ => a)
    trace.length + L.dim + 16 ≤ L.registers ∧ ∀ z ∈ trace, z.natAbs ≤ 2^w)

def exponent := (L.factor+1) * (L.dim+1)

lemma scale_form (n : ℕ) : L.scale n = L.factor * 2^(n+1) := rfl
lemma scale_two (n : ℕ) : 2 ≤ L.scale n := by
  rw [scale_form]
  have h : 0 < L.factor := Nat.succ_pos _
  exact (show 2 ≤ 2^(n+1) from (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ n+1 by omega))).trans (Nat.le_mul_of_pos_left _ h)

lemma scale_le (n : ℕ) : L.scale n ≤ L.passes n :=
  (show (L.scale n)^1 ≤ (L.scale n)^(L.dim+1) from
    Nat.pow_le_pow_right (L.positive n) (by omega)) |>.trans' (by simp)

lemma passes_le (n : ℕ) : L.passes n ≤ 2^(L.exponent*(n+1)) := by
  have ha : L.scale n ≤ 2^((L.factor+1)*(n+1)) := by
    rw [scale_form,add_mul,one_mul,pow_add 2 (L.factor*(n+1))]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))
  rw [exponent,show (L.factor+1)*(L.dim+1)*(n+1) = ((L.factor+1)*(n+1))*(L.dim+1) by ring,pow_mul]
  exact Nat.pow_le_pow_left ha _

def overhead := (L.whole.natAbs+2) + L.exponent + L.exponent * L.program.weight + 1

theorem fits (n : ℕ) : L.Fits n (L.overhead * (n+1)) := by
  let w := L.overhead * (n+1)
  have he : L.exponent * (n+1) ≤ w := by
    unfold w overhead
    exact Nat.mul_le_mul_right _ (by omega)
  have hp := L.passes_le n
  have hpw := hp.trans (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  have hsw := (L.scale_le n).trans hpw
  have hq : (L.whole.natAbs+1)*L.passes n ≤ 2^w := by
    refine (Nat.mul_le_mul (Nat.lt_two_pow_self.le) hp).trans ?_
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have h : L.whole.natAbs+1 ≤ (L.whole.natAbs+2)*(n+1) :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    unfold w overhead
    simp only [add_mul]
    rw [add_mul] at h
    omega
  have hwhole : L.whole.natAbs ≤ 2^w := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (le_trans (show L.whole.natAbs ≤ L.overhead by
      unfold overhead; omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))
  have hw : 2^(n+1) ≤ 2^w :=
    (Nat.le_mul_of_pos_left _ (show 0 < L.factor from Nat.succ_pos _)).trans hsw
  refine ⟨Nat.lt_two_pow_self.le.trans hw,hw,?_,hsw,hpw,hwhole,?_,?_,?_,?_⟩
  · exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^(n+1))).trans hsw
  · exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hq
  · rw [numerator]
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    rw [add_mul,one_mul] at hq
    exact (Nat.add_le_add_left (loop_le _ _ _) _).trans hq
  · exact fun a ha => (loop_le _ _ _).trans (ha.trans hpw)
  · intro a ha
    refine ⟨Nat.add_le_add_right (Nat.add_le_add_right (L.program.trace_length _ _) _) _,?_⟩
    intro z hz
    have hh := Program.trace_height ((L.scale_two n).trans (L.scale_le n))
      (L.scale_le n) (fun _ : Fin 1 => ha.le) L.program z hz
    refine (hh.trans (Nat.pow_le_pow_left hp _)).trans ?_
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    rw [show L.exponent*(n+1)*L.program.weight = L.exponent*L.program.weight*(n+1) by ring]
    exact Nat.mul_le_mul_right _ (by unfold overhead; omega)

end Layout
end PrimePeriods.Machine

/-!
# Complexity of each ordinary volume

The layout is fixed once the real is fixed. Time and space use the same
linear word-width choice at every precision.
-/
namespace PrimePeriods.Machine
open Names

def Fast (x : ℝ) : Prop :=
  ∃ (L : Layout) (W C : ℕ), ∀ n : ℕ,
    |(L.output n:ℝ) - x| ≤ (eps n:ℝ) ∧
    L.Fits n (W*(n+1)) ∧ L.time n (W*(n+1)) ≤ 2^(C*(n+1)) ∧
      L.space (W*(n+1)) ≤ C*(n+1)

theorem layout_fast (L : Layout) :
    Fast ((L.whole:ℝ) + signVolume ((Syntax.test L.dim).run L.code)) := by
  let W := L.overhead
  let C := (L.exponent+1) + L.registers + (W+2)*2 + L.registers*(W+2)
  refine ⟨L,W,C,fun n => ⟨L.error n,L.fits n,?_,?_⟩⟩
  · have hl : L.passes n + 1 ≤ 2^((L.exponent+1)*(n+1)) := by
      rw [add_mul,one_mul,pow_add 2 (L.exponent*(n+1))]
      have h := L.passes_le n
      have hh : 1 ≤ 2^(L.exponent*(n+1)) := Nat.one_le_pow _ _ (by decide)
      have hr : 2 ≤ 2^(n+1) := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 1 ≤ n+1 by omega)
      exact le_trans (by omega : L.passes n + 1 ≤ 2^(L.exponent*(n+1))*2)
        (Nat.mul_le_mul_left _ hr)
    have hw : W*(n+1)+2 ≤ (W+2)*(n+1) := by rw [add_mul]; omega
    refine (Nat.mul_le_mul (Nat.mul_le_mul hl (@Nat.lt_two_pow_self L.registers).le)
      (Nat.pow_le_pow_left (hw.trans Nat.lt_two_pow_self.le) 2)).trans ?_
    rw [← pow_mul,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have hr := Nat.le_mul_of_pos_right L.registers (Nat.succ_pos n)
    have hC : C*(n+1) = ((L.exponent+1)*(n+1)+L.registers*(n+1)) +
        (W+2)*(n+1)*2 + L.registers*(W+2)*(n+1) := by unfold C; ring
    rw [hC]
    exact (Nat.add_le_add_right (Nat.add_le_add_left hr _) _).trans (Nat.le_add_right _ _)
  · unfold Layout.space
    have hw : W*(n+1)+2 ≤ (W+2)*(n+1) := by rw [add_mul]; omega
    refine (Nat.mul_le_mul_left _ hw).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold C; omega)

theorem ordinary_fast {x : ℝ} (hx : x ∈ VolumeSpan) : Fast x := by
  obtain ⟨j,rfl⟩ := (Syntax.target_range x).mp hx
  exact layout_fast ⟨j.unpair.2.unpair.1,j.unpair.2.unpair.2,Syntax.integer j.unpair.1⟩

theorem bounded_fast {x : ℝ} (hx : x ∈ KZ.BoundedPeriods) : Fast x :=
  ordinary_fast (KZ.bounded_eq ▸ hx)

theorem period_fast (hc : KZ.Compactification) {x : ℝ} (hx : x ∈ KZ.Periods) : Fast x :=
  ordinary_fast (KZ.periods_iff_compactification.mpr hc ▸ hx)

end PrimePeriods.Machine

#print axioms PrimePeriods.KZ.graph_integral
#print axioms PrimePeriods.KZ.integral_is_difference
#print axioms PrimePeriods.KZ.periods_eq_volumes
#print axioms PrimePeriods.KZ.bounded_eq
#print axioms PrimePeriods.KZ.volume_le_periods
#print axioms PrimePeriods.KZ.periods_iff_compactification
#print axioms PrimePeriods.bounded_rational_classification
#print axioms PrimePeriods.general_rational_classification
#print axioms PrimePeriods.Machine.correct
#print axioms PrimePeriods.Machine.magnitude
#print axioms PrimePeriods.Vertical.endpoint_height
#print axioms PrimePeriods.Vertical.tail_grid
#print axioms PrimePeriods.Vertical.phase_tail
#print axioms PrimePeriods.Machine.kernel_correct
#print axioms PrimePeriods.Machine.Layout.error
#print axioms PrimePeriods.Machine.Layout.fits
#print axioms PrimePeriods.Machine.ordinary_fast
#print axioms PrimePeriods.Machine.bounded_fast
#print axioms PrimePeriods.Machine.period_fast
