module

public import CubeCalculus
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

/-!
Two changes of variables for the layer integral. The outer variable
runs over the open unit interval and the inner variables run over a
fixed cube. The degree of the inner chart is independent of the level.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Layers
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Filter Rearrange CubeForms
open scoped Classical ENNReal
variable {d N : ℕ} {C : Family}

lemma v_integral (g : ℝ → ℝ) :
    (∫ t in Ioi (0:ℝ), g t) = ∫ r in Ioo (0:ℝ) 1, (1+v r)^2 * g (v r) := by
  have hd (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
      HasDerivWithinAt v ((1+v r)^2) (Ioo (0:ℝ) 1) r := by
    have hh := derivative 1 hr
    rw [show Rearrange.line 1 = v from funext (fun _ => pow_one _)] at hh
    simp [Rearrange.slope] at hh
    exact hh.hasDerivWithinAt
  have he : v '' Ioo (0:ℝ) 1 = Ioi 0 := by
    apply Subset.antisymm
    · rintro _ ⟨r,hr,rfl⟩
      exact v_pos hr
    · intro t ht
      obtain ⟨r,hr,he⟩ := onto (N := 1) Nat.one_pos (show 0 < t from ht)
      exact ⟨r,hr,by simpa [Rearrange.line] using he⟩
  have hinj : InjOn v (Ioo (0:ℝ) 1) := by
    simpa only [show Rearrange.line 1 = v from funext (fun _ => pow_one _)] using inj (N := 1) Nat.one_pos
  rw [← he,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]
  simp only [abs_of_nonneg (sq_nonneg (_:ℝ)),smul_eq_mul]

lemma inner_integral {D E : Set (Point d)} {f : Point d → Point d}
    (hl : Lower E) (hp : MeasurePreserving f
      (volume.restrict E) (volume.restrict D)) (hN : 0 < N)
    (ht : MeasurableSet (pull N E)) {g : Point d → ℝ} (hg : Measurable g) :
    (∫ x in D, g x) = ∫ x in cube d,
      if x ∈ pull N E then jac N x * g (f (chart N x)) else 0 := by
  have hi : pull N E ⊆ cube d := fun _ h => ⟨fun i => (h.1 i).1.le,fun i => (h.1 i).2.le⟩
  have hmap : (∫ x in D, g x) = ∫ x in E, g (f x) := by
    rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable]
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume ht
    chart_deriv (chart_inj hN) (fun x => g (f x))
  rw [Rearrange.image hN hl] at h
  have he : (fun x => if x ∈ pull N E then jac N x * g (f (chart N x)) else 0) =
      (pull N E).indicator (fun x => jac N x * g (f (chart N x))) := rfl
  rw [hmap,h,he,setIntegral_indicator ht,inter_eq_self_of_subset_right hi]
  apply setIntegral_congr_fun ht
  intro x hx
  dsimp only
  rw [det_tangent,abs_of_pos (jac_pos hN hx.1),smul_eq_mul]

lemma pull_tame {D : ℝ → Set (Point d)} (h : Tame D) (N : ℕ) :
    Tame (fun t => pull N (D t)) := by
  let f : SAMap (Point d × ℝ) Prop := ⟨_,h⟩
  change SA ∅ (fun z : Point d × ℝ => (∀ i, 0 < z.1 i ∧ z.1 i < 1) ∧
    f (fun i => (z.1 i / (1-z.1 i))^N,z.2))
  sadef

lemma to_cube (hc : C ≠ .ordinary) (w b : SAMap (Point d × ℝ) ℝ)
    (imag : Bool) (H M k B : ℕ) (hM : 0 < M)
    (hb : ∀ z, 0 ≤ b z ∧ (C = .bounded → b z ≤ B))
    (hw : ∀ x ∈ cube d, ∀ r ∈ Icc (0:ℝ) 1,
      0 ≤ w (x,r) ∧ w (x,r) ≤ (M:ℝ)*(1+v r)^k) :
    Period C (∫ r in Ioo (0:ℝ) 1, ∫ x in cube d, w (x,r) *
      (Real.exp (H-v r) * osc imag (b (x,r)))) := by
  let u : SAMap (Point (d+1)) (Point d × ℝ) :=
    ⟨fun z => (drop z,z (Fin.last d)),by unfold drop; sadef⟩
  let p : Piece (d+1) :=
    ⟨M,⟨fun z => w (u z) / M,by sadef⟩,
      ⟨fun z => v (z (Fin.last d)),by unfold v; sadef⟩,
      ⟨fun z => b (u z),by sadef⟩,H,imag⟩
  have hp : (0:ℝ) < M := by exact_mod_cast hM
  have ha : Admissible C p := by
    refine ⟨k,B,fun z hz => ?_⟩
    have hr : z (Fin.last d) ∈ Icc (0:ℝ) 1 := ⟨hz.1 _,hz.2 _⟩
    obtain ⟨h₁,h₂⟩ := hw _ (drop_mem hz) _ hr
    refine ⟨div_nonneg hr.1 (sub_nonneg.mpr hr.2),(hb _).1,div_nonneg h₁ hp.le,
      (div_le_iff₀ hp).mpr ?_,(hb _).2,fun e => (hc e).elim⟩
    rw [mul_comm]
    exact h₂
  refine ⟨d+1,[p],by simpa using ha,?_⟩
  rw [List.map_singleton,List.sum_singleton,split_value ha,setIntegral_congr_set Ioo_ae_eq_Icc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro r _
  apply setIntegral_congr_fun (show MeasurableSet (cube d) from measurableSet_Icc)
  intro x _
  simp only [factor_eq,p,u,drop_join,join_last,Rat.cast_natCast]
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne']

end PrimePeriods.Layers
#print axioms PrimePeriods.Layers.to_cube
