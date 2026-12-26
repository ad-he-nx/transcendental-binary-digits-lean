module

public import VerticalFubini

@[expose] public section

/-!
Absorb a nonnegative semialgebraic damping function into an upper ray.
On the new domain the real part of the exponent is an affine coordinate.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Regular
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Filter Rearrange CubeForms
open scoped Classical ENNReal
variable {d : ℕ} {S : Set (Point d)}

lemma tail_sa (hs : SA ∅ (fun x => x ∈ S)) (a : SAMap (Point d) ℝ) :
    SA ∅ (fun z => z ∈ cylinder S (fun x => Ioi (a x))) := by
  let s : SAMap (Point d) Prop := ⟨_,hs⟩
  change SA ∅ (fun z : Point (d+1) => s (drop z) ∧ a (drop z) < z (Fin.last d))
  unfold drop; sadef

lemma extend_box {z : Point (d+1)} {R : ℝ} (hd : ∀ i, |drop z i| ≤ R)
    (ht : |z (Fin.last d)| ≤ R) : ∀ j, |z j| ≤ R := by
  intro j
  exact Fin.lastCases ht hd j

theorem tail (hs : SA ∅ (fun x => x ∈ S)) (a : SAMap (Point d) ℝ)
    {b : Point d → ℝ} (hp : Phase b) (H B m : ℕ) (imag : Bool)
    (hb : ∀ x ∈ S, 0 ≤ a x ∧ |b x| ≤ B ∧ ∀ j, |x j| ≤ B + (1+a x)^m)
    (hi : IntegrableOn (fun x => Real.exp (H-a x)) S) :
    (∫ x in S, Real.exp (H-a x) * osc imag (b x)) ∈ ProperPeriods := by
  let l := Fin.last d
  let I (x : Point d) := Ioi (a x)
  let A := cylinder S I
  let g (z : Point (d+1)) := Real.exp (H-z l)
  let w (z : Point (d+1)) := osc imag (b (drop z))
  have ha := tail_sa hs a
  have he (x : Point d) : (∫ t in I x, g (join t x)) = Real.exp (H-a x) := by
    simp only [g,I,l,join_last,tail_exp]
  have hi' : IntegrableOn (fun x => ∫ t in I x, g (join t x)) S := by
    simp_rw [he]; exact hi
  obtain ⟨hg,h⟩ := fubini (Rearrange.measurable hs) (fun _ => measurableSet_Ioi)
    (Rearrange.measurable ha) (g := g)
    ((measurable_const.sub (measurable_pi_apply l)).exp) (fun _ => (Real.exp_pos _).le)
    (fun x _ => by simp only [g,l,join_last]; exact tail_integrable _ _) hi'
    (w := w) ((osc_meas imag).comp (hp.cont.measurable.comp drop_meas))
    (fun _ => osc_bound ..)
  have he' (x : Point d) :
      (∫ t in I x, g (join t x) * w (join t x)) = Real.exp (H-a x) * osc imag (b x) := by
    simp only [w,drop_join,integral_mul_const,he]
  change (∫ z in A, g z * w z) = ∫ x in S, ∫ t in I x, g (join t x) * w (join t x) at h
  simp_rw [he'] at h
  rw [← h]
  apply close_domain ha l H B (m+1) hp.drop imag _ hg
  intro z hz
  obtain ⟨h₁,h₂,h₃⟩ := hb _ hz.1
  have hh : a (drop z) < z l := hz.2
  have hz0 := h₁.trans hh.le
  have h1 : 1 ≤ 1 + z l := by linarith
  refine ⟨hz0,h₂,extend_box (fun i => (h₃ i).trans (add_le_add le_rfl ?_)) ?_⟩
  · exact (pow_le_pow_left₀ (by linarith) (add_le_add le_rfl hh.le) m).trans
      (pow_le_pow_right₀ h1 (Nat.le_succ m))
  · rw [abs_of_nonneg hz0]
    exact (show z l ≤ 1 + z l by linarith).trans
      ((le_self_pow₀ h1 (Nat.succ_ne_zero m)).trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))

end PrimePeriods.Regular
#print axioms PrimePeriods.Regular.tail
