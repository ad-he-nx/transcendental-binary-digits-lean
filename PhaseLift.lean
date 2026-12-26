module

public import DampingTail

@[expose] public section

/-!
Absorb a bounded nonnegative phase into a finite interval. Integrating
cosine gives sine, and integrating sine gives one minus cosine.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Regular
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Filter Rearrange CubeForms
open scoped Classical ENNReal
variable {d : ℕ} {S : Set (Point d)}

lemma interval_sa (hs : SA ∅ (fun x => x ∈ S)) (b : SAMap (Point d) ℝ) :
    SA ∅ (fun z => z ∈ cylinder S (fun x => Ico 0 (b x))) := by
  let s : SAMap (Point d) Prop := ⟨_,hs⟩
  change SA ∅ (fun z : Point (d+1) => s (drop z) ∧ 0 ≤ z (Fin.last d) ∧ z (Fin.last d) < b (drop z))
  unfold drop; sadef

lemma integrate_phase (hs : SA ∅ (fun x => x ∈ S)) (a b : SAMap (Point d) ℝ)
    (H B m : ℕ) (imag : Bool)
    (hb : ∀ x ∈ S, 0 ≤ a x ∧ 0 ≤ b x ∧ b x ≤ B ∧ ∀ j, |x j| ≤ B + (1+a x)^m)
    (hi : IntegrableOn (fun x => Real.exp (H-a x)) S) :
    (∫ x in S, Real.exp (H-a x) * ∫ t in Ico (0:ℝ) (b x), osc imag t) ∈ ProperPeriods := by
  let l := Fin.last d
  let I (x : Point d) := Ico 0 (b x)
  let A := cylinder S I
  let g (z : Point (d+1)) := Real.exp (H-a (drop z))
  let w (z : Point (d+1)) := osc imag (z l)
  have ha := interval_sa hs b
  have hm := Rearrange.measurable hs
  have he (x : Point d) (hx : x ∈ S) :
      (∫ t in I x, g (join t x)) = b x * Real.exp (H-a x) := by
    simp only [g,I,drop_join]
    rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ico,sub_zero,
      ENNReal.toReal_ofReal (hb x hx).2.1]
  have hi' : IntegrableOn (fun x => ∫ t in I x, g (join t x)) S := by
    have hh : ∀ᵐ x ∂volume.restrict S, ‖b x‖ ≤ (B:ℝ) := by
      filter_upwards [ae_restrict_mem hm] with x hx
      rw [Real.norm_of_nonneg (hb x hx).2.1]
      exact (hb x hx).2.2.1
    refine (hi.bdd_mul (measurable_scalar b.sa).aestronglyMeasurable hh).congr ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    exact (he x hx).symm
  obtain ⟨hg,h⟩ := fubini hm (fun _ => measurableSet_Ico)
    (Rearrange.measurable ha) (g := g)
    ((measurable_const.sub ((measurable_scalar a.sa).comp drop_meas)).exp)
    (fun _ => (Real.exp_pos _).le)
    (fun x _ => by simp only [g,drop_join]; exact integrableOn_const measure_Ico_lt_top.ne)
    hi' (w := w) ((osc_meas imag).comp (measurable_pi_apply l)) (fun _ => osc_bound ..)
  change (∫ z in A, g z * w z) = ∫ x in S, ∫ t in I x, g (join t x) * w (join t x) at h
  have he' (x : Point d) : (∫ t in I x, g (join t x) * w (join t x)) =
      Real.exp (H-a x) * ∫ t in Ico (0:ℝ) (b x), osc imag t := by
    simp only [g,w,l,I,drop_join,join_last,integral_const_mul]
  simp_rw [he'] at h
  rw [← h]
  let a' : SAMap (Point (d+1)) ℝ := ⟨fun z => a (drop z),by unfold drop; sadef⟩
  apply tail ha a' (b := fun z => z l) (Or.inr ⟨l,rfl⟩) H B m imag _ hg
  intro z hz
  obtain ⟨h₁,_,h₂,h₃⟩ := hb _ hz.1
  have hh : |z l| ≤ B := by rw [abs_of_nonneg hz.2.1]; exact hz.2.2.le.trans h₂
  exact ⟨h₁,hh,extend_box h₃ (hh.trans (le_add_of_nonneg_right (pow_nonneg (by linarith) _)))⟩

theorem bounded_phase (hs : SA ∅ (fun x => x ∈ S)) (a b : SAMap (Point d) ℝ)
    (H B m : ℕ) (imag : Bool)
    (hb : ∀ x ∈ S, 0 ≤ a x ∧ 0 ≤ b x ∧ b x ≤ B ∧ ∀ j, |x j| ≤ B + (1+a x)^m)
    (hi : IntegrableOn (fun x => Real.exp (H-a x)) S) :
    (∫ x in S, Real.exp (H-a x) * osc imag (b x)) ∈ ProperPeriods := by
  have hm := Rearrange.measurable hs
  cases imag
  · have h₁ := tail hs a (b := fun _ => 0) (Or.inl rfl) H B m false (by
      intro x hx
      exact ⟨(hb x hx).1,by simp,(hb x hx).2.2.2⟩) hi
    simp only [osc,Bool.false_eq_true,ite_false,Real.cos_zero,mul_one] at h₁
    have h₂ := integrate_phase hs a b H B m true hb hi
    have hn : (∫ x in S, Real.exp (H-a x) * ∫ t in Ico (0:ℝ) (b x), osc true t) =
        ∫ x in S, Real.exp (H-a x) - Real.exp (H-a x) * osc false (b x) := by
      apply setIntegral_congr_fun hm
      intro x hx
      simp only [osc,ite_true,Bool.false_eq_true,ite_false]
      rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (hb x hx).2.1,
        integral_sin,Real.cos_zero,mul_sub,mul_one]
    have hc : IntegrableOn (fun x => Real.exp (H-a x) * osc false (b x)) S := by
      have hh := (osc_meas false).comp (measurable_scalar b.sa)
      exact (hi.bdd_mul hh.aestronglyMeasurable (Eventually.of_forall fun x =>
        osc_bound false (b x))).congr (Eventually.of_forall fun _ => mul_comm ..)
    rw [hn,integral_sub hi hc] at h₂
    simpa only [sub_sub_cancel] using ProperPeriods.sub_mem h₁ h₂
  · have h := integrate_phase hs a b H B m false hb hi
    convert h using 1
    apply setIntegral_congr_fun hm
    intro x hx
    simp only [osc,ite_true,Bool.false_eq_true,ite_false]
    rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (hb x hx).2.1,
      integral_cos,Real.sin_zero,sub_zero]

end PrimePeriods.Regular
#print axioms PrimePeriods.Regular.bounded_phase
