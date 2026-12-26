module

public import ProperPeriods

@[expose] public section

/-!
Integration over a semialgebraic set with interval fibers. The ambient
space throughout is the one used by the period definitions, with a final
coordinate appended for each auxiliary integral.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Regular
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Filter Rearrange CubeForms
open scoped Classical ENNReal
variable {d : ℕ}

def cylinder (S : Set (Point d)) (I : Point d → Set ℝ) : Set (Point (d+1)) :=
  {z | drop z ∈ S ∧ z (Fin.last d) ∈ I (drop z)}

lemma fubini {S : Set (Point d)} {I : Point d → Set ℝ}
    (hs : MeasurableSet S) (hi : ∀ x, MeasurableSet (I x))
    (hc : MeasurableSet (cylinder S I)) {g : Point (d+1) → ℝ}
    (hg : Measurable g) (hp : ∀ z, 0 ≤ g z)
    (h₁ : ∀ x ∈ S, IntegrableOn (fun t => g (join t x)) (I x))
    (h₂ : IntegrableOn (fun x => ∫ t in I x, g (join t x)) S)
    {w : Point (d+1) → ℝ} (hw : Measurable w) (hb : ∀ z, ‖w z‖ ≤ 1) :
    IntegrableOn g (cylinder S I) ∧
    (∫ z in cylinder S I, g z * w z) = ∫ x in S, ∫ t in I x, g (join t x) * w (join t x) := by
  let e : Point (d+1) ≃ᵐ ℝ × Point d :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last d)
  have he (z : Point (d+1)) : e z = (z (Fin.last d),drop z) := by
    change (z (Fin.last d),fun i => z ((Fin.last d).succAbove i)) = _
    rw [Fin.succAbove_last]
    rfl
  have he' (t : ℝ) (x : Point d) : e.symm (t,x) = join t x := by
    apply e.injective
    rw [e.apply_symm_apply,he,join_last,drop_join]
  have hm : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last d)
  let F (f : Point (d+1) → ℝ) (z : ℝ × Point d) := (cylinder S I).indicator f (e.symm z)
  have hsli (f : Point (d+1) → ℝ) (x : Point d) :
      (fun t => F f (t,x)) =
        if x ∈ S then (I x).indicator (fun t => f (join t x)) else fun _ => 0 := by
    funext t
    by_cases h : x ∈ S <;> simp [F,Set.indicator,cylinder,h,he',drop_join,join_last]
  have hval (f : Point (d+1) → ℝ) (x : Point d) :
      (∫ t, F f (t,x)) = S.indicator (fun x => ∫ t in I x, f (join t x)) x := by
    rw [hsli]
    by_cases h : x ∈ S
    · rw [ite_eq_left h,indicator_of_mem h,integral_indicator (hi x)]
    · rw [ite_eq_right h,indicator_of_notMem h,integral_zero]
  have hf : Integrable (F g) (volume.prod volume) := by
    have hg' : Measurable (F g) := (hg.indicator hc).comp e.symm.measurable
    refine (integrable_prod_iff' hg'.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · apply Eventually.of_forall
      intro x
      rw [hsli]
      split
      · exact (h₁ _ ‹_›).integrable_indicator (hi x)
      · exact integrable_zero _ _ _
    · have hnorm (x : Point d) (t : ℝ) : ‖F g (t,x)‖ = F g (t,x) :=
        Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => hp _) _)
      simp_rw [hnorm,hval]
      exact h₂.integrable_indicator hs
  have heq (f : Point (d+1) → ℝ) : F f ∘ e = (cylinder S I).indicator f := by
    ext x; simp [F]
  have hg' : IntegrableOn g (cylinder S I) := by
    rw [← integrable_indicator_iff hc,← heq,hm.integrable_comp_emb e.measurableEmbedding,
      Measure.volume_eq_prod]
    exact hf
  have hi' : IntegrableOn (fun z => g z * w z) (cylinder S I) :=
    (hg'.bdd_mul hw.aestronglyMeasurable (Eventually.of_forall hb)).congr
      (Eventually.of_forall fun _ => mul_comm ..)
  rw [← integrable_indicator_iff hc,← heq,hm.integrable_comp_emb e.measurableEmbedding,
    Measure.volume_eq_prod] at hi'
  refine ⟨hg',?_⟩
  rw [← integral_indicator hc,← heq,Function.comp_def,hm.integral_comp',
    Measure.volume_eq_prod,integral_prod_symm _ hi']
  simp_rw [hval]
  rw [integral_indicator hs]

lemma tail_exp (a H : ℝ) :
    (∫ t in Ioi a, Real.exp (H-t)) = Real.exp (H-a) := by
  simp_rw [sub_eq_add_neg,Real.exp_add]
  rw [integral_const_mul,integral_exp_neg_Ioi]

lemma tail_integrable (a H : ℝ) : IntegrableOn (fun t => Real.exp (H-t)) (Ioi a) := by
  simp_rw [sub_eq_add_neg,Real.exp_add]
  exact (integrableOn_exp_neg_Ioi a).const_mul _

lemma drop_meas : Measurable (drop (d := d)) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

end PrimePeriods.Regular
#print axioms PrimePeriods.Regular.fubini
