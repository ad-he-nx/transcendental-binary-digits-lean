module

public import AffineExponential

@[expose] public section

/-!
A semialgebraic set agrees with its closure and interior up to null sets.
For the polynomial zero-set lemma, take lines through a nonzero value.
Fubini supplies one nonzero dilation along which almost every point
has nonzero value. Inverting that affine map gives the claim.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Regular
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Filter Polynomial Rearrange
open scoped Classical ENNReal Topology
variable {d : ℕ}

def ray (a y : Point d) : Poly d → ℝ[X]
  | .const z => C (z:ℝ)
  | .coord j => C (a j) + X * C (y j)
  | .last => 0
  | .add p q => ray a y p + ray a y q
  | .mul p q => ray a y p * ray a y q

lemma eval_ray (a y : Point d) (p : Poly d) (t : ℝ) :
    (ray a y p).eval t = p.eval (a + t • y) 0 := by
  induction p <;> simp [ray,Poly.eval, *]; ring

lemma poly_continuous (p : Poly d) : Continuous (fun x => p.eval x 0) := by
  induction p with
  | const _ | last => exact continuous_const
  | coord j => exact continuous_apply _
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq

theorem poly_ae {p : Poly d} {a : Point d} (ha : p.eval a 0 ≠ 0) :
    ∀ᵐ x : Point d, p.eval x 0 ≠ 0 := by
  have hr (y : Point d) : ∀ᵐ t : ℝ, p.eval (a + t • y) 0 ≠ 0 := by
    have hn : ray a y p ≠ 0 := by
      intro h
      have hh := eval_ray a y p 0
      simp [h] at hh
      exact ha hh.symm
    rw [ae_iff]
    exact measure_mono_null (t := ↑(ray a y p).roots.toFinset)
      (fun t ht => Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr (by
        rw [Polynomial.IsRoot,eval_ray]; exact not_not.mp ht))) (Finset.measure_zero _ _)
  have hm : MeasurableSet {z : Point d × ℝ | p.eval (a + z.2 • z.1) 0 ≠ 0} :=
    (isOpen_ne_fun ((poly_continuous p).comp (show Continuous
      (fun z : Point d × ℝ => a + z.2 • z.1) by fun_prop)) continuous_const).measurableSet
  have he : ∀ᵐ t : ℝ, ∀ᵐ y : Point d, p.eval (a + t • y) 0 ≠ 0 :=
    (Measure.ae_ae_comm (p := fun y t => p.eval (a + t • y) 0 ≠ 0) hm).mp
      (Eventually.of_forall hr)
  have hn : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  obtain ⟨t,ht,ht'⟩ := (he.and hn).exists
  have hh := ((volume.quasiMeasurePreserving_smul (inv_ne_zero ht')).comp
    (quasiMeasurePreserving_add_right volume (-a))).ae ht
  simpa only [Function.comp_apply,smul_inv_smul₀ ht',add_left_comm a,add_neg_cancel,add_zero] using hh

lemma locally_constant (s : Test d) :
    ∀ᵐ x : Point d, ∀ᶠ y in 𝓝 x, s.run y 0 = s.run x 0 := by
  induction s with
  | pos p =>
    by_cases h : ∀ x, p.eval x 0 = 0
    · simp [Test.run,h]
    push Not at h
    obtain ⟨a,ha⟩ := h
    filter_upwards [poly_ae ha] with x hx
    rcases lt_or_gt_of_ne hx with h|h
    · filter_upwards [((poly_continuous p).continuousAt (x := x)).eventually (gt_mem_nhds h)]
        with y hy
      simp [Test.run,not_lt.mpr h.le,not_lt.mpr hy.le]
    · filter_upwards [((poly_continuous p).continuousAt (x := x)).eventually (lt_mem_nhds h)]
        with y hy
      simp [Test.run,h,hy]
  | neg s ih =>
    filter_upwards [ih] with x hx
    filter_upwards [hx] with y hy
    simp [Test.run,hy]
  | both s t ih jh =>
    filter_upwards [ih,jh] with x hx hx'
    filter_upwards [hx,hx'] with y hy hy'
    simp [Test.run,hy,hy']

theorem boundary {S : Set (Point d)} (hs : SA ∅ (fun x => x ∈ S)) :
    closure S =ᵐ[volume] interior S := by
  obtain ⟨s,rfl⟩ := test_exists hs
  filter_upwards [locally_constant s] with x hx
  refine ⟨fun h => ?_,fun h => subset_closure (interior_subset h)⟩
  obtain ⟨z,hz,hz'⟩ := ((mem_closure_iff_frequently.mp h).and_eventually hx).exists
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hx] with y hy
  exact hy.trans (hz'.symm.trans hz)

theorem ae_closure {S : Set (Point d)} (hs : SA ∅ (fun x => x ∈ S)) :
    closure S =ᵐ[volume] S := by
  filter_upwards [boundary hs] with x hx
  exact ⟨fun h => interior_subset (show x ∈ interior S from hx.mp h),fun h => subset_closure h⟩

theorem sa_closure {S : Set (Point d)} (hs : SA ∅ (fun x => x ∈ S)) :
    SA ∅ (fun x => x ∈ closure S) := by
  let f : SAMap (Point d) Prop := ⟨_,hs⟩
  apply SA.congr' (p := fun x : Point d => ∀ ε : ℝ, 0 < ε →
    ∃ y, f y ∧ ∀ i, |x i - y i| < ε) (by sadef)
  intro x
  rw [Metric.mem_closure_iff]
  have he (y : Point d) (ε : ℝ) (hε : 0 < ε) :
      dist x y < ε ↔ ∀ i, |x i - y i| < ε := by
    simpa only [Real.dist_eq] using (dist_pi_lt_iff hε (f := x) (g := y))
  exact forall_congr' fun ε => forall_congr' fun hε => exists_congr fun y =>
    and_congr_right fun _ => (he y ε hε).symm

end PrimePeriods.Regular
#print axioms PrimePeriods.Regular.boundary
#print axioms PrimePeriods.Regular.sa_closure
