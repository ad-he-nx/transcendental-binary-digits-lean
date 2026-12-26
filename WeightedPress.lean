module

public import Quantile

@[expose] public section

/-!
Preserving labels during compression. The inverse need only preserve the
restricted measure. A fiber of infinite length may have no quantile, but
those fibers form a null set of transverse parameters by Tonelli.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Rearrange
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory
open scoped Classical ENNReal
variable {d : ℕ}

def undo (D : Set (Point d)) (i : Fin d) (x : Point d) : Point d :=
  Function.update x i (quant (fiber D x i) (x i))

lemma undo_step (D : Set (Point d)) (x : Point d) (i : Fin d) (t : ℝ) :
    undo D i (Function.update x i t) = Function.update x i (quant (fiber D x i) t) := by
  simp [undo,fiber,Function.update_idem]

lemma slice_update (x : Point d) (i : Fin d) : Measurable (fun t : ℝ => Function.update x i t) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases hj : j = i
  · subst j; simp only [Function.update_self]; exact measurable_id
  · simp only [Function.update_of_ne hj]; exact measurable_const

lemma map_section {D B : Set (Point d)} {i : Fin d} (hd : MeasurableSet D)
    (hu : Measurable (undo D i)) (hb : MeasurableSet B) (x : Point d)
    (hf : volume (fiber D x i) ≠ ⊤) :
    volume (fiber ((undo D i ⁻¹' B) ∩ press D i) x i) = volume (fiber (B ∩ D) x i) := by
  have hq : Measurable (quant (fiber D x i)) := by
    simpa only [Function.comp_def,undo_step,Function.update_self] using
      (measurable_pi_apply i).comp (hu.comp (slice_update x i))
  have he := congrArg (fun μ : Measure ℝ => μ (fiber B x i))
    (quant_map (fiber_measurable hd x i) hf hq)
  rw [Measure.map_apply hq (fiber_measurable hb x i),
    Measure.restrict_apply ((fiber_measurable hb x i).preimage hq),
    Measure.restrict_apply (fiber_measurable hb x i)] at he
  have eq : fiber ((undo D i ⁻¹' B) ∩ press D i) x i =
      (quant (fiber D x i) ⁻¹' fiber B x i) ∩ interval (fiber D x i) := by
    ext t
    simp [fiber,undo_step,press,interval,Function.update_idem]
  rw [eq]
  exact he

lemma integrate_sections {n : ℕ} (i : Fin (n+1)) :
    ∃ c : Point n → Point (n+1), ∀ A : Set (Point (n+1)), MeasurableSet A →
      volume A = ∫⁻ u, volume (fiber A (c u) i) ∧
        Measurable (fun u => volume (fiber A (c u) i)) := by
  let e : Point (n+1) ≃ᵐ ℝ × Point n := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  have hm : MeasurePreserving e.symm (volume.prod volume) volume := by
    rw [← Measure.volume_eq_prod]
    exact MeasurePreserving.symm e (volume_preserving_piFinSuccAbove (fun _ => ℝ) i)
  let c (u : Point n) := e.symm (0,u)
  have he (z : ℝ) (u : Point n) : e.symm (z,u) = Function.update (c u) i z := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply Prod.ext
    · change z = Function.update (c u) i z i
      rw [Function.update_self]
    · funext j
      change u j = Function.update (c u) i z (i.succAbove j)
      rw [Function.update_of_ne (i.succAbove_ne j)]
      exact congrArg (fun w : ℝ × Point n => w.2 j) (e.apply_symm_apply (0,u)).symm
  refine ⟨c,fun A hA => ?_⟩
  have h' := hA.preimage e.symm.measurable
  have eq (u : Point n) : (fun x => (x,u)) ⁻¹' (e.symm ⁻¹' A) = fiber A (c u) i := by
    ext z
    exact iff_of_eq (congrArg (fun x => x ∈ A) (he z u))
  rw [← hm.measure_preimage hA.nullMeasurableSet,Measure.prod_apply_symm h']
  simp_rw [← eq]
  exact ⟨trivial,measurable_measure_prodMk_right h'⟩

theorem undo_preserves {D : Set (Point d)} {i : Fin d} (hd : MeasurableSet D)
    (hp : MeasurableSet (press D i)) (hu : Measurable (undo D i)) (hf : volume D ≠ ⊤) :
    MeasurePreserving (undo D i) (volume.restrict (press D i)) (volume.restrict D) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨c,hc⟩ := integrate_sections i
    rw [(hc D hd).1] at hf
    refine ⟨hu,Measure.ext fun B hb => ?_⟩
    rw [Measure.map_apply hu hb,Measure.restrict_apply (hb.preimage hu),
      Measure.restrict_apply hb,(hc _ ((hb.preimage hu).inter hp)).1,(hc _ (hb.inter hd)).1]
    apply lintegral_congr_ae
    filter_upwards [ae_lt_top (hc D hd).2 hf] with u hu'
    exact map_section hd hu hb _ hu'.ne

end PrimePeriods.Rearrange
#print axioms PrimePeriods.Rearrange.undo_preserves
