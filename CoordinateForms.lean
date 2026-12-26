module

public import ProperReduction

@[expose] public section

/-!
The coefficient of a coordinate differential in an oriented chart is
a minor of the derivative matrix. Its semialgebraicity follows directly
from the epsilon-delta condition on each directional derivative.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Charted
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Filter
open scoped Classical ENNReal Topology
variable {d n : ℕ}

structure Chart (d n : ℕ) where
  U : Set (Point d)
  saU : SA ∅ (fun x => x ∈ U)
  openU : IsOpen U
  G : Set (Point n)
  saG : SA ∅ (fun x => x ∈ G)
  closedG : IsClosed G
  param : SAMap (Point d) (Point n)
  smooth : ContDiffOn ℝ 1 param U
  embedding : Topology.IsEmbedding (fun x : U => param x.val)
  regular : ∀ x ∈ U, Function.Injective (fderiv ℝ param x)
  dense : closure (param '' U) = G
  relative : ∃ V : Set (Point n), IsOpen V ∧ param '' U = V ∩ G

namespace Chart

variable (p : Chart d n)

lemma maps : MapsTo p.param p.U p.G := by
  intro x hx
  rw [← p.dense]
  exact subset_closure (mem_image_of_mem _ hx)

def basis (j : Fin d) : Point d := Pi.single j (1:ℝ)

def deriv (i : Fin n) (j : Fin d) (x : Point d) :=
  if x ∈ p.U then fderiv ℝ p.param x (basis j) i else 0

def minor (k : Fin d → Fin n) (x : Point d) :=
  (Matrix.of fun i j => p.deriv (k i) j x).det

lemma deriv_on (i : Fin n) (j : Fin d) {x : Point d} (hx : x ∈ p.U) :
    HasDerivAt (fun t : ℝ => p.param (x + t • basis j) i) (p.deriv i j x) 0 := by
  have ht := ((hasDerivAt_id' (0:ℝ)).smul_const (basis j)).const_add x
  have hd := (p.smooth.differentiableOn (by simp) x hx).differentiableAt
    (p.openU.mem_nhds hx)
  have he : x + (0:ℝ) • basis j = x := by simp
  have h := hd.hasFDerivAt
  have hf : HasFDerivAt p.param (fderiv ℝ p.param x) (x + (0:ℝ) • basis j) := by rwa [he]
  have hh := hf.comp_hasDerivAt (f := fun t => x + t • basis j) (0:ℝ) ht
  have hi := (hasFDerivAt_apply (𝕜 := ℝ) i (p.param (x + (0:ℝ) • basis j))).comp_hasDerivAt
    (f := fun t : ℝ => p.param (x+t • basis j)) (0:ℝ) hh
  simpa only [Function.comp_def,one_smul,deriv,ite_eq_left hx,
    ContinuousLinearMap.proj_apply] using hi

lemma sa_deriv (i : Fin n) (j : Fin d) : SA ∅ (p.deriv i j) := by
  let f : SAMap (Point d × ℝ) ℝ :=
    ⟨fun z => p.param (z.1 + z.2 • basis j) i,by
      have h : SA ∅ (fun z : Point d × ℝ => z.1 + z.2 • basis j) := by
        apply SA.pi
        intro k
        by_cases hk : k = j <;> simp only [basis,Pi.single_apply,Pi.add_apply,Pi.smul_apply,
          smul_eq_mul,hk,ite_true,ite_false] <;> sadef
      exact (p.param.sa.comp h).app i⟩
  let u : SAMap (Point d) Prop := ⟨_,p.saU⟩
  let A (x : Point d) (r : ℝ) := HasDerivAt (fun t => f (x,t)) r 0
  have hs : SA ∅ (fun z : Point d × ℝ => A z.1 z.2) := by
    simp only [A,hasDerivAt_iff_tendsto_slope_zero,Metric.tendsto_nhdsWithin_nhds,
      zero_add,mem_compl_iff,mem_singleton_iff,Real.dist_eq,sub_zero,smul_eq_mul]
    sadef
  let a : SAMap (Point d × ℝ) Prop := ⟨_,hs⟩
  apply SA.of_iff (fun x r => (u x ∧ a (x,r)) ∨ (¬u x ∧ r = 0)) (by sadef)
  intro x r
  by_cases h : u x
  · have hh : A x (p.deriv i j x) := p.deriv_on i j h
    simp only [h,true_and,not_true,false_and,or_false]
    exact ⟨fun e => e ▸ hh,fun h => hh.unique h⟩
  · have hx : x ∉ p.U := h
    simp [deriv,hx,h,eq_comm]

lemma sa_minor (k : Fin d → Fin n) : SA ∅ (p.minor k) := by
  let f (i j : Fin d) : SAMap (Point d) ℝ := ⟨_,p.sa_deriv (k i) j⟩
  have he (x : Point d) : p.minor k x =
      ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ):ℝ) * ∏ j, f (σ j) j x := by
    rw [minor,Matrix.det_apply']; rfl
  simp_rw [funext he]
  sadef

lemma on_chart (k : Fin d → Fin n) {x : Point d} (hx : x ∈ p.U) :
    p.minor k x = (Matrix.of fun i j => fderiv ℝ p.param x (basis j) (k i)).det := by
  simp [minor,deriv,hx]

def straight {S : Set (Point d)} (hs : SA ∅ (fun x => x ∈ S)) (hc : IsClosed S)
    (hr : S = closure (interior S)) : Chart d d where
  U := interior S
  saU := Regular.sa_interior hs
  openU := isOpen_interior
  G := S
  saG := hs
  closedG := hc
  param := ⟨id,by sadef⟩
  smooth := contDiff_id.contDiffOn
  embedding := Topology.IsEmbedding.subtypeVal
  regular := by
    intro x _
    change Function.Injective (fderiv ℝ id x)
    rw [fderiv_id]; exact Function.injective_id
  dense := by change closure (id '' interior S) = S; rw [image_id]; exact hr.symm
  relative := ⟨interior S,isOpen_interior,by
    change id '' interior S = _
    rw [image_id,inter_eq_self_of_subset_left interior_subset]⟩

lemma straight_minor {S : Set (Point d)} (hs : SA ∅ (fun x => x ∈ S)) (hc : IsClosed S)
    (hr : S = closure (interior S)) {x : Point d} (hx : x ∈ interior S) :
    (straight hs hc hr).minor id x = 1 := by
  rw [on_chart _ _ hx]
  have he : (Matrix.of fun i j => fderiv ℝ (id : Point d → Point d) x
      (basis j) i) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    simp [fderiv_id,basis,Pi.single_apply,Matrix.one_apply]
  exact (congrArg Matrix.det he).trans Matrix.det_one

end Chart
end PrimePeriods.Charted
#print axioms PrimePeriods.Charted.Chart.sa_minor
