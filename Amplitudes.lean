module

public import LayerPeriod

@[expose] public section

/-!
Absorb arbitrary real amplitudes by an extra integration coordinate.
No global bound on the amplitude or exponent is needed. The integrability
hypothesis uses the absolute value before taking an oscillatory component.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Layers
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Filter Rearrange CubeForms
open scoped Classical ENNReal
variable {d : ℕ} {C : Family}

def under (w : Point d → ℝ) :=
  {z : Point (d+1) | z (Fin.last d) ∈ Ico 0 (w (drop z))}

lemma under_sa {w : Point d → ℝ} (hw : SA ∅ w) : SA ∅ (fun z => z ∈ under w) := by
  change SA ∅ (fun z : Point (d+1) => 0 ≤ z (Fin.last d) ∧ z (Fin.last d) < w (drop z))
  unfold drop
  sadef

lemma under_integral {w g : Point d → ℝ} (hw : SA ∅ w) (hp : ∀ x, 0 ≤ w x)
    (hg : Measurable g) (hi : Integrable (fun x => w x * g x)) :
    IntegrableOn (fun z => g (drop z)) (under w) ∧
    (∫ z in under w, g (drop z)) = ∫ x, w x * g x := by
  let e : Point (d+1) ≃ᵐ ℝ × Point d :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last d)
  have he (z : Point (d+1)) : e z = (z (Fin.last d),drop z) := by
    change (z (Fin.last d),fun i => z ((Fin.last d).succAbove i)) = _
    rw [Fin.succAbove_last]
    rfl
  have hm : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last d)
  let F (z : ℝ × Point d) := (Ico 0 (w z.2)).indicator (fun _ => g z.2) z.1
  have hme : Measurable F := by
    have h : MeasurableSet {z : ℝ × Point d | z.1 ∈ Ico 0 (w z.2)} :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst ((measurable_scalar hw).comp measurable_snd))
    exact (hg.comp measurable_snd).indicator h
  have norm (x : Point d) : (∫ t, ‖F (t,x)‖) = ‖w x * g x‖ := by
    have hh : (fun t => ‖F (t,x)‖) =
        (Ico (0:ℝ) (w x)).indicator (fun _ => ‖g x‖) := by
      ext t
      simp only [F,Set.indicator]
      split <;> simp
    rw [hh,integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul,
      Measure.real,Real.volume_Ico,sub_zero,ENNReal.toReal_ofReal (hp x),
      norm_mul,Real.norm_of_nonneg (hp x)]
  have hi' : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff' hme.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact Eventually.of_forall fun x =>
        (integrableOn_const (μ := volume) (s := Ico 0 (w x)) (C := g x) measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico
    · simp_rw [norm]
      exact hi.norm
  have eq : F ∘ e = (under w).indicator (fun z => g (drop z)) := by
    ext z
    simp only [Function.comp_apply,F,he,Set.indicator,under,mem_ofPred_eq]
    congr 1
  have hs := Rearrange.measurable (under_sa hw)
  rw [← integrable_indicator_iff hs,← integral_indicator hs,← eq,
    hm.integrable_comp_emb e.measurableEmbedding,Function.comp_def,hm.integral_comp' F,
    Measure.volume_eq_prod,integral_prod_symm _ hi']
  refine ⟨hi',?_⟩
  apply integral_congr_ae
  filter_upwards with x
  change (∫ t, (Ico 0 (w x)).indicator (fun _ => g x) t) = w x * g x
  rw [integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul,Measure.real,
    Real.volume_Ico,sub_zero,ENNReal.toReal_ofReal (hp x)]

lemma positive_amplitude (hc : C ≠ .ordinary)
    (w a b : SAMap (Point d) ℝ) (imag : Bool) (B : ℕ)
    (hp : ∀ x, 0 ≤ w x)
    (hb : C = .bounded → ∀ x, 0 < w x → |b x| ≤ B)
    (hi : Integrable (fun x => w x * Real.exp (-a x))) :
    Period C (∫ x, w x * (Real.exp (-a x) * osc imag (b x))) := by
  have ha : Measurable (fun x => Real.exp (-a x)) := (measurable_scalar a.sa).neg.exp
  have hm := (under_integral w.sa hp ha hi).1
  have hosc : Measurable (fun x => osc imag (b x)) :=
    (osc_meas imag).comp (measurable_scalar b.sa)
  have hii : Integrable (fun x => w x * (Real.exp (-a x) * osc imag (b x))) := by
    have h := hi.bdd_mul hosc.aestronglyMeasurable (Eventually.of_forall fun x => osc_bound imag (b x))
    exact h.congr (Eventually.of_forall fun x => by dsimp only; ring)
  rw [← (under_integral (g := fun x => Real.exp (-a x) * osc imag (b x)) w.sa hp (ha.mul hosc) hii).2]
  let a' : SAMap (Point (d+1)) ℝ := ⟨fun z => a (drop z),by unfold drop; sadef⟩
  let b' : SAMap (Point (d+1)) ℝ := ⟨fun z => b (drop z),by unfold drop; sadef⟩
  exact phase_piece hc (under_sa w.sa) a' b' imag B (fun e _ hz => hb e _ (hz.1.trans_lt hz.2)) hm

lemma signed_amplitude (hc : C ≠ .ordinary)
    (w a b : SAMap (Point d) ℝ) (imag : Bool) (B : ℕ)
    (hb : C = .bounded → ∀ x, w x ≠ 0 → |b x| ≤ B)
    (hi : Integrable (fun x => |w x| * Real.exp (-a x))) :
    Period C (∫ x, w x * (Real.exp (-a x) * osc imag (b x))) := by
  let p : SAMap (Point d) ℝ := ⟨fun x => max (w x) 0,by sadef⟩
  let n : SAMap (Point d) ℝ := ⟨fun x => max (-w x) 0,by sadef⟩
  let g (x : Point d) := Real.exp (-a x) * osc imag (b x)
  have ha : Measurable (fun x => Real.exp (-a x)) := (measurable_scalar a.sa).neg.exp
  have lift_part (u : SAMap (Point d) ℝ) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ |w x|) :
      Period C (∫ x, u x * g x) ∧ Integrable (fun x => u x * g x) := by
    have hi' : Integrable (fun x => u x * Real.exp (-a x)) := by
      apply hi.mono' ((measurable_scalar u.sa).mul ha).aestronglyMeasurable
      filter_upwards with x
      dsimp only [Pi.mul_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (hu x).1 (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right (hu x).2 (Real.exp_pos _).le
    refine ⟨positive_amplitude hc u a b imag B (fun x => (hu x).1)
      (fun e x hx => hb e x (abs_pos.mp (hx.trans_le (hu x).2))) hi',?_⟩
    have hosc : Measurable (fun x => osc imag (b x)) :=
      (osc_meas imag).comp (measurable_scalar b.sa)
    exact (hi'.bdd_mul hosc.aestronglyMeasurable (Eventually.of_forall fun x =>
      osc_bound imag (b x))).congr (Eventually.of_forall fun x => by dsimp only [g]; ring)
  obtain ⟨hp,hp'⟩ := lift_part p (fun x =>
    ⟨le_max_right ..,max_le (le_abs_self _) (abs_nonneg _)⟩)
  obtain ⟨hn,hn'⟩ := lift_part n (fun x =>
    ⟨le_max_right ..,max_le (neg_le_abs _) (abs_nonneg _)⟩)
  have he (x : Point d) : w x = p x - n x := by
    dsimp only [p,n]
    rcases le_total 0 (w x) with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
  have h := hp.add hn.neg
  rw [← sub_eq_add_neg,← integral_sub hp' hn'] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards with x
  rw [he x,sub_mul]
end PrimePeriods.Layers
#print axioms PrimePeriods.Layers.signed_amplitude
