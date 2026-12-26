module

public import TameHeight
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
For a semialgebraic exponent with absolutely convergent exponential on S,
the sublevel volumes decay exponentially on the left. Semialgebraicity
then makes some entire left tail null. Integrating over the remaining
layers keeps the oscillating factor unchanged.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Layers
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Filter Rearrange
open scoped Classical ENNReal
variable {d : ℕ} {S : Set (Point d)} {a : Point d → ℝ}

def sub (S : Set (Point d)) (a : Point d → ℝ) (t : ℝ) := {x | a x < t} ∩ S

lemma sub_mono (S : Set (Point d)) (a : Point d → ℝ) : Monotone (sub S a) :=
  fun _ _ h _ hx => ⟨lt_of_lt_of_le hx.1 h,hx.2⟩

lemma sub_tame (hs : SA ∅ (fun x => x ∈ S)) (ha : SA ∅ a) : Tame (sub S a) := by
  let f : SAMap (Point d) Prop := ⟨_,hs⟩
  change SA ∅ (fun z : Point d × ℝ => a z.1 < z.2 ∧ f z.1)
  sadef

lemma sub_estimate (hs : SA ∅ (fun x => x ∈ S)) (ha : SA ∅ a)
    (hi : IntegrableOn (fun x => Real.exp (-a x)) S) (t : ℝ) :
    volume (sub S a t) ≠ ⊤ ∧
    volume.real (sub S a t) ≤ (∫ x in S, Real.exp (-a x)) * Real.exp t := by
  let D := sub S a t
  have hm := (sub_tame hs ha).meas t
  have hd : D ⊆ S := inter_subset_right
  have he (x : Point d) (hx : x ∈ D) : 1 ≤ Real.exp (-a x) * Real.exp t := by
    rw [← Real.exp_add,Real.one_le_exp_iff]
    linarith [show a x < t from hx.1]
  have hi' : IntegrableOn (fun x => Real.exp (-a x) * Real.exp t) D :=
    (hi.mono_set hd).mul_const _
  have hone : IntegrableOn (fun _ => (1:ℝ)) D := by
    apply hi'.mono' measurable_const.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hm] with x hx
    simpa using he x hx
  refine ⟨?_,?_⟩
  · have hh := (integrableOn_const_iff (C := (1:ℝ))).mp hone
    simpa [lt_top_iff_ne_top] using hh
  have hh := setIntegral_mono_on hone hi' hm he
  rw [setIntegral_const,smul_eq_mul,mul_one,integral_mul_const] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (setIntegral_mono_set hi (Eventually.of_forall fun x => (Real.exp_pos _).le)
      (Eventually.of_forall fun _ h => hd h)) (Real.exp_pos _).le)

theorem finite_layers (hs : SA ∅ (fun x => x ∈ S)) (ha : SA ∅ a)
    (hi : IntegrableOn (fun x => Real.exp (-a x)) S) :
    ∃ H : ℕ, volume (sub S a (-(H:ℝ))) = 0 ∧
      ∃ D : ℝ → Set (Point d), Tame D ∧ Monotone D ∧ (∀ t, Lower (D t)) ∧
        (∀ t, volume (D t) ≠ ⊤) ∧ Labeled (fun t => sub S a (t-H)) D := by
  obtain ⟨E,hE,hv,hm,hl⟩ :=
    labeled (sub_tame hs ha) (fun t => (sub_estimate hs ha hi t).1)
  have he (t : ℝ) := hv.volume_eq t
  have hf (t : ℝ) : volume (E t) ≠ ⊤ := by rw [he]; exact (sub_estimate hs ha hi t).1
  obtain ⟨H,hH⟩ := vanishing hE hl hf (∫ x in S, Real.exp (-a x)) (by
    intro t
    rw [measureReal_def,he]
    exact (sub_estimate hs ha hi t).2)
  refine ⟨H,by rw [← he,hH,measure_empty],fun t => E (t-H),?_,?_,
    fun _ => hl _,fun _ => hf _,?_⟩
  · have h := SA.comp hE (show SA ∅ (fun z : Point d × ℝ => (z.1,z.2-H)) by sadef)
    exact h
  · exact fun _ _ h => hm (sub_mono S a) (sub_le_sub_right h _)
  · obtain ⟨g,hg⟩ := hv
    exact ⟨⟨fun z => g (z.1,z.2-H),by sadef⟩,fun t => hg (t-H)⟩

def kernel (H b t : ℝ) := if b < t-H then Real.exp (H-t) else 0

lemma kernel_formula (H b : ℝ) : kernel H b =
    (Ioi (b+H)).indicator (fun t => Real.exp H * Real.exp (-t)) := by
  ext t
  simp [kernel,Set.indicator,sub_eq_add_neg,Real.exp_add]

lemma kernel_integral (H b : ℝ) : (∫ t, kernel H b t) = Real.exp (-b) := by
  rw [kernel_formula,integral_indicator measurableSet_Ioi,integral_const_mul,
    integral_exp_neg_Ioi,← Real.exp_add]
  congr 1
  ring

lemma kernel_integrable (H b : ℝ) : Integrable (kernel H b) := by
  rw [kernel_formula,integrable_indicator_iff measurableSet_Ioi]
  exact (integrableOn_exp_neg_Ioi _).const_mul _

lemma kernel_prod (ha : Measurable a) (hi : IntegrableOn (fun x => Real.exp (-a x)) S)
    (H : ℝ) : Integrable (fun z : Point d × ℝ => kernel H (a z.1) z.2)
      ((volume.restrict S).prod volume) := by
  have hm : Measurable (fun z : Point d × ℝ => kernel H (a z.1) z.2) := by
    unfold kernel
    exact Measurable.ite (measurableSet_lt (ha.comp measurable_fst)
      (measurable_snd.sub measurable_const)) (measurable_const.sub measurable_snd).exp measurable_const
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun x => kernel_integrable H (a x),?_⟩
  have he (x : Point d) (t : ℝ) : ‖kernel H (a x) t‖ = kernel H (a x) t := by
    apply Real.norm_of_nonneg
    unfold kernel
    split <;> positivity
  simp_rw [he,kernel_integral]
  exact hi

theorem layer_formula (ha : Measurable a) (hi : IntegrableOn (fun x => Real.exp (-a x)) S)
    {H : ℝ} (hH : volume (sub S a (-H)) = 0) {g : Point d → ℝ}
    (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1) :
    (∫ x in S, Real.exp (-a x) * g x) =
    ∫ t in Ioi (0:ℝ), Real.exp (H-t) * ∫ x in sub S a (t-H), g x := by
  let F (z : Point d × ℝ) := g z.1 * kernel H (a z.1) z.2
  have hF : Integrable F ((volume.restrict S).prod volume) :=
    (kernel_prod ha hi H).bdd_mul (hg.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => hb z.1)
  have hr (x : Point d) : (∫ t, F (x,t)) = Real.exp (-a x) * g x := by
    dsimp only [F]
    rw [integral_const_mul,kernel_integral,mul_comm]
  have hl (t : ℝ) : (∫ x in S, F (x,t)) = Real.exp (H-t) * ∫ x in sub S a (t-H), g x := by
    let B := {x | a x < t-H}
    have hm : MeasurableSet B := measurableSet_lt ha measurable_const
    have he : (fun x => F (x,t)) = B.indicator (fun x => Real.exp (H-t) * g x) := by
      ext x
      simp only [F,kernel,B,Set.indicator,mem_ofPred_eq]
      split <;> ring
    rw [he,integral_indicator hm,Measure.restrict_restrict hm,integral_const_mul]
    rfl
  calc
    _ = ∫ z, F z ∂((volume.restrict S).prod volume) := by
      rw [integral_prod F hF]
      simp_rw [hr]
    _ = _ := by
      rw [integral_prod_symm F hF,← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards with t
      rw [hl]
      by_cases ht : t ∈ Ioi (0:ℝ)
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht]
        have hn : volume (sub S a (t-H)) = 0 := measure_mono_null
          (sub_mono S a (by linarith [not_lt.mp (show ¬0 < t from ht)] : t-H ≤ -H)) hH
        rw [Measure.restrict_eq_zero.mpr hn,integral_zero_measure,mul_zero]
end PrimePeriods.Layers
#print axioms PrimePeriods.Layers.finite_layers
#print axioms PrimePeriods.Layers.layer_formula
