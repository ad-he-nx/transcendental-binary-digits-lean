module

public import LayerChart

@[expose] public section

/-!
An exponential integral on an arbitrary semialgebraic set is a cube
period. The theorem needs only absolute convergence, in every dimension.
Its bounded-phase variant keeps the original uniform phase bound.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Layers
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Filter Rearrange CubeForms
open scoped Classical ENNReal
variable {d : ℕ} {S : Set (Point d)} {C : Family}

set_option maxHeartbeats 800000 in
theorem nonnegative_phase (hc : C ≠ .ordinary) (hs : SA ∅ (fun x => x ∈ S))
    (a b : SAMap (Point d) ℝ) (imag : Bool) (B : ℕ)
    (hb : ∀ x, 0 ≤ b x ∧ (C = .bounded → b x ≤ B))
    (hi : IntegrableOn (fun x => Real.exp (-a x)) S) :
    Period C (∫ x in S, Real.exp (-a x) * osc imag (b x)) := by
  obtain ⟨H,hH,D,hD,hm,hl,hf,g,hg⟩ := finite_layers hs a.sa hi
  obtain ⟨N,M,k,hN,hM,h⟩ := jac_uniform hD hl hf hm
  let R : SAMap (Point d × ℝ) Prop := ⟨_,pull_tame hD N⟩
  let w : SAMap (Point d × ℝ) ℝ :=
    ⟨fun z => (1+v z.2)^2 * (if R (z.1,v z.2) then jac N z.1 else 0),
      by unfold jac Rearrange.slope v; sadef⟩
  let β : SAMap (Point d × ℝ) ℝ :=
    ⟨fun z => b (g (chart N z.1,v z.2)),by unfold chart Rearrange.line v; sadef⟩
  have hw (x : Point d) (_hx : x ∈ cube d) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      0 ≤ w (x,r) ∧ w (x,r) ≤ (M:ℝ)*(1+v r)^(k+2) := by
    have hr' : 0 ≤ v r := div_nonneg hr.1 (sub_nonneg.mpr hr.2)
    change 0 ≤ (1+v r)^2 * (if R (x,v r) then jac N x else 0) ∧
      (1+v r)^2 * (if R (x,v r) then jac N x else 0) ≤ _
    by_cases hx : R (x,v r)
    · rw [ite_eq_left hx]
      have ht : x ∈ pull N (D (v r)) := hx
      refine ⟨mul_nonneg (sq_nonneg _) (jac_pos hN ht.1).le,?_⟩
      rw [pow_add,← mul_assoc,mul_comm ((1+v r)^2)]
      exact mul_le_mul_of_nonneg_right (h _ hr' x ht) (sq_nonneg _)
    · rw [ite_eq_right hx,mul_zero]
      exact ⟨le_rfl,by positivity⟩
  have hp := to_cube hc w β imag H M (k+2) B hM (fun _ => hb _) hw
  have hgb : Measurable (fun x => osc imag (b x)) :=
    (osc_meas imag).comp (measurable_scalar b.sa)
  rw [layer_formula (measurable_scalar a.sa) hi hH hgb (fun _ => osc_bound ..),v_integral]
  convert hp using 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r _
  have ht := inner_integral (hl (v r)) (hg (v r)) hN ((pull_tame hD N).meas _) hgb
  dsimp only
  rw [ht,← integral_const_mul,← integral_const_mul]
  apply setIntegral_congr_fun (show MeasurableSet (cube d) from measurableSet_Icc)
  intro x _
  dsimp only [w,β,R]
  split_ifs <;> ring

lemma phase_piece (hc : C ≠ .ordinary) (hs : SA ∅ (fun x => x ∈ S))
    (a b : SAMap (Point d) ℝ) (imag : Bool) (B : ℕ)
    (hb : C = .bounded → ∀ x ∈ S, |b x| ≤ B)
    (hi : IntegrableOn (fun x => Real.exp (-a x)) S) :
    Period C (∫ x in S, Real.exp (-a x) * osc imag (b x)) := by
  let T := {x | 0 ≤ b x}
  let s : SAMap (Point d) Prop := ⟨_,hs⟩
  have ht : SA ∅ (fun x : Point d => x ∈ T) := by
    change SA ∅ (fun x : Point d => 0 ≤ b x)
    sadef
  let t : SAMap (Point d) Prop := ⟨_,ht⟩
  let u : SAMap (Point d) ℝ := ⟨fun x => if s x then |b x| else 0,by sadef⟩
  have hu (x : Point d) : 0 ≤ u x ∧ (C = .bounded → u x ≤ B) := by
    change 0 ≤ (if s x then |b x| else 0) ∧ _
    by_cases hx : s x
    · simp only [u,ite_eq_left hx]
      exact ⟨abs_nonneg _,fun e => hb e _ hx⟩
    · simp only [u,ite_eq_right hx]; exact ⟨le_rfl,fun _ => Nat.cast_nonneg _⟩
  have hp := nonnegative_phase (S := S ∩ T) hc
    (show SA ∅ (fun x : Point d => s x ∧ t x) by sadef) a u imag B hu
    (hi.mono_set inter_subset_left)
  have hn := nonnegative_phase (S := S \ T) hc
    (show SA ∅ (fun x : Point d => s x ∧ ¬t x) by sadef) a u imag B hu
    (hi.mono_set sdiff_subset)
  have hm := Rearrange.measurable hs
  have ht' := Rearrange.measurable ht
  have hsum : S = (S ∩ T) ∪ (S \ T) := by ext x; simp
  have hg : Measurable (fun x => osc imag (b x)) := (osc_meas imag).comp (measurable_scalar b.sa)
  have hii : IntegrableOn (fun x => Real.exp (-a x) * osc imag (b x)) S := by
    simpa only [IntegrableOn,mul_comm] using hi.bdd_mul hg.aestronglyMeasurable
      (Eventually.of_forall fun x => osc_bound imag (b x))
  rw [hsum,setIntegral_union (by exact disjoint_left.mpr fun _ h h' => h'.2 h.2)
    (hm.diff ht') (hii.mono_set inter_subset_left) (hii.mono_set sdiff_subset)]
  apply Period.add
  · convert hp using 1
    apply setIntegral_congr_fun (hm.inter ht')
    intro x hx
    have hu' : u x = b x := by simp only [u,ite_eq_left (show s x from hx.1),abs_of_nonneg
      (show 0 ≤ b x from hx.2)]
    simp only [hu']
  · have he (x : Point d) (hx : x ∈ S \ T) : u x = -b x := by
      have hh : ¬0 ≤ b x := hx.2
      simp only [u,ite_eq_left (show s x from hx.1),abs_of_neg (not_le.mp hh)]
    cases imag
    · convert hn using 1
      apply setIntegral_congr_fun (hm.diff ht')
      intro x hx
      simp [osc,he x hx]
    · convert hn.neg using 1
      rw [← integral_neg]
      apply setIntegral_congr_fun (hm.diff ht')
      intro x hx
      simp [osc,he x hx]

end PrimePeriods.Layers
#print axioms PrimePeriods.Layers.nonnegative_phase
#print axioms PrimePeriods.Layers.phase_piece
