module

public import RegularSheets
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

/-! A coordinate projection pulls an integrable function back against
the corresponding absolute minor. The critical locus contributes zero. -/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Charted.Chart
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Filter
open scoped Classical ENNReal Topology
variable {d n : ℕ} (p : Chart d n) (k : Fin d → Fin n)

def coords : SAMap (Point d) (Point d) :=
  ⟨fun x i => p.param x (k i),by apply SA.pi; intro i; exact p.param.sa.app _⟩

lemma cd {x : Point d} (hx : x ∈ p.U) : ContDiffAt ℝ 1 (p.coords k) x :=
  contDiffAt_pi.mpr fun i => (contDiffAt_apply ℝ (fun _ => ℝ) (k i) (p.param x)).comp x
    (p.smooth.contDiffAt (p.openU.mem_nhds hx))

lemma det {x : Point d} (hx : x ∈ p.U) :
    (fderiv ℝ (p.coords k) x).det = p.minor k x := by
  change LinearMap.det (fderiv ℝ (p.coords k) x).toLinearMap = _
  rw [on_chart _ _ hx, ← LinearMap.det_toMatrix' (fderiv ℝ (p.coords k) x).toLinearMap]
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply]
  have hc := ((p.cd k hx).differentiableAt (by simp)).hasFDerivAt
  have hp := ((p.smooth.contDiffAt (p.openU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have e := ((hasFDerivAt_apply (𝕜 := ℝ) i (p.coords k x)).comp x hc).unique
    ((hasFDerivAt_apply (𝕜 := ℝ) (k i) (p.param x)).comp x hp)
  exact congrArg (fun (g : Point d →L[ℝ] ℝ) => g (basis j)) e

lemma projected {h : Point d → ℝ} (hi : Integrable h) :
    IntegrableOn (fun x => |p.minor k x| * h (p.coords k x)) p.U := by
  let D := {x ∈ p.U | p.minor k x ≠ 0}
  have sub : D ⊆ p.U := fun _ hx => hx.1
  have hD : SA ∅ (fun x => x ∈ D) := by
    let a : SAMap (Point d) ℝ := ⟨_,p.sa_minor k⟩
    exact p.saU.and (show SA ∅ (fun x => a x ≠ 0) by sadef)
  have hm := Rearrange.measurable hD
  have hd (x) (hx : x ∈ D) : (fderiv ℝ (p.coords k) x).det ≠ 0 := by
    rw [p.det k hx.1]; exact hx.2
  have hh := integrable_sheets hD (p.coords k) (fun _ hx => p.cd _ hx.1) hd hi
  rw [← union_sdiff_cancel sub,integrableOn_union]
  refine ⟨hh.congr_fun (fun x hx => by simp only [p.det k hx.1]) hm,?_⟩
  apply integrableOn_zero.congr_fun _ (p.openU.measurableSet.diff hm)
  intro x hx
  have e : p.minor k x = 0 := Classical.byContradiction fun he => hx.2 ⟨hx.1,he⟩
  simp [e]

end PrimePeriods.Charted.Chart
#print axioms PrimePeriods.Charted.Chart.projected
