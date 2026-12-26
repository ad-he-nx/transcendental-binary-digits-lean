module

public import LowerGrowth
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-!
A bounded Jacobian over the inverse image of a rearranged set.
Use the same exponent N = 2Ld + 1 in every coordinate. In the Nth
power of the determinant, the factor P^(N-1) supplies exactly two
copies of P^L per coordinate.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Rearrange
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory
open scoped Classical ENNReal
variable {d N : ℕ} {D : Set (Point d)}

def v (t : ℝ) : ℝ := t / (1 - t)
def line (N : ℕ) (t : ℝ) := v t ^ N
def slope (N : ℕ) (t : ℝ) := (N:ℝ) * v t ^ (N-1) * (1 + v t)^2

lemma v_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < v t := div_pos ht.1 (sub_pos.mpr ht.2)

lemma derivative (N : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (line N) (slope N t) t := by
  have hd := (sub_pos.mpr ht.2).ne'
  have hv : HasDerivAt v ((1+v t)^2) t := by
    convert! (hasDerivAt_id' t).div ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)) hd using 1
    unfold v
    simp only [Pi.sub_apply]
    field_simp
    ring
  exact hv.pow N

lemma onto (hN : 0 < N) {y : ℝ} (hy : 0 < y) : ∃ t ∈ Ioo (0:ℝ) 1, line N t = y := by
  let r := y ^ (N:ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos hy _
  have hp : 0 < 1+r := by positivity
  have he : v (r/(1+r)) = r := by
    unfold v
    have hh : 1 - r / (1+r) = 1/(1+r) := by field_simp; ring
    rw [hh]
    field_simp
  refine ⟨r/(1+r),⟨div_pos hr hp,(div_lt_one hp).mpr (by linarith)⟩,?_⟩
  rw [line,he]
  exact Real.rpow_inv_natCast_pow hy.le hN.ne'

lemma inj (hN : 0 < N) : InjOn (line N) (Ioo (0:ℝ) 1) := by
  intro t ht u hu he
  have hv := (pow_left_inj₀ (v_pos ht).le (v_pos hu).le hN.ne').mp he
  have hh := (div_eq_div_iff (sub_pos.mpr ht.2).ne' (sub_pos.mpr hu.2).ne').mp hv
  linarith

def inside (d : ℕ) := {x : Point d | ∀ i, x i ∈ Ioo (0:ℝ) 1}
def chart (N : ℕ) (x : Point d) : Point d := fun i => line N (x i)
def jac (N : ℕ) (x : Point d) : ℝ := ∏ i, slope N (x i)
def tangent (N : ℕ) (x : Point d) : Point d →L[ℝ] Point d :=
  ContinuousLinearMap.pi fun i => slope N (x i) •
    (ContinuousLinearMap.proj i : Point d →L[ℝ] ℝ)
def pull (N : ℕ) (D : Set (Point d)) := {x | x ∈ inside d ∧ chart N x ∈ D}

lemma image (hN : 0 < N) (hl : Lower D) : chart N '' pull N D = D := by
  refine Set.Subset.antisymm (image_subset_iff.mpr fun _ h => h.2) ?_
  intro y hy
  choose x hx he using fun i => onto hN ((hl y hy).1 i)
  have he' : chart N x = y := funext he
  exact ⟨x,⟨hx,by rwa [he']⟩,he'⟩

lemma chart_inj (hN : 0 < N) : InjOn (chart N) (pull N D) := by
  intro x hx y hy he
  exact funext fun i => inj hN (hx.1 i) (hy.1 i) (congrFun he i)

lemma chart_deriv (x : Point d) (hx : x ∈ pull N D) :
    HasFDerivWithinAt (chart N) (tangent N x) (pull N D) x := by
  apply HasFDerivAt.hasFDerivWithinAt
  unfold chart tangent
  apply hasFDerivAt_pi.mpr
  intro i
  exact (derivative N (hx.1 i)).comp_hasFDerivAt (f := fun z : Point d => z i) x
    (hasFDerivAt_apply (𝕜 := ℝ) i x)

lemma det_tangent (N : ℕ) (x : Point d) : (tangent N x).det = jac N x := by
  have hm : LinearMap.toMatrix' (tangent N x).toLinearMap =
      Matrix.diagonal (fun i => slope N (x i)) := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    by_cases h : i = j
    · subst j; simp [tangent]
    · simp [tangent,h]
  change LinearMap.det (tangent N x).toLinearMap = _
  rw [← LinearMap.det_toMatrix',hm,Matrix.det_diagonal]
  rfl

lemma jac_pos (hN : 0 < N) {x : Point d} (hx : x ∈ inside d) : 0 < jac N x := by
  apply Finset.prod_pos
  intro i _
  have hp := v_pos (hx i)
  unfold slope
  positivity

lemma power_identity (x : Point d) (L : ℕ) (he : N-1 = L*2*d) :
    jac N x ^ N = ∏ i, (N:ℝ)^N * ((1+v (x i))^N * P (chart N x)^L)^2 := by
  simp only [jac,slope,chart,line,P,Finset.prod_mul_distrib,Finset.prod_pow,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,he,mul_pow]
  ring

lemma one_add_bound {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
    (1+r)^N ≤ 2^N * max 1 (r^N) := by
  rcases le_total r 1 with h|h
  · rw [max_eq_left (pow_le_one₀ hr h),mul_one]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · rw [max_eq_right (one_le_pow₀ h),← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem bounded_jac (hs : SA ∅ (fun x => x ∈ D)) (hl : Lower D) (hf : volume D ≠ ⊤) :
    ∃ N : ℕ, 0 < N ∧ ∃ M : ℕ, 0 < M ∧ ∀ x ∈ pull N D, jac N x ≤ M := by
  obtain ⟨L,hL,C,hC,h⟩ := growth hs hl hf
  let N := L*2*d+1
  have hN : 0 < N := Nat.succ_pos _
  let B : ℝ := (N:ℝ)^N * (2^N * C)^2
  obtain ⟨M,hM⟩ := exists_nat_gt (max 1 (B^d))
  have hm : (1:ℝ) ≤ M := (le_max_left ..).trans hM.le
  refine ⟨N,hN,M,by exact_mod_cast (zero_lt_one.trans_le hm),?_⟩
  intro x hx
  rcases le_total (jac N x) 1 with h1|h1
  · exact h1.trans hm
  refine (le_self_pow₀ h1 hN.ne').trans (le_trans ?_ ((le_max_right ..).trans hM.le))
  rw [power_identity x L (by unfold N; omega)]
  have he : B^d = ∏ _i : Fin d, B := by simp
  rw [he]
  apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  have hp := P_pos hl hx.2
  have hv := (v_pos (hx.1 i)).le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ 2^N * max 1 (chart N x i) * P (chart N x)^L :=
        mul_le_mul_of_nonneg_right (one_add_bound hv N) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h _ hx.2 i) (by positivity)

lemma sa_pull (N : ℕ) (hs : SA ∅ (fun x => x ∈ D)) : SA ∅ (fun x => x ∈ pull N D) := by
  let f : SAMap (Point d) Prop := ⟨_,hs⟩
  change SA ∅ (fun x : Point d => (∀ i, 0 < x i ∧ x i < 1) ∧
    f (fun i => (x i / (1-x i))^N))
  sadef

lemma integral (hN : 0 < N) (hs : SA ∅ (fun x => x ∈ D)) (hl : Lower D) :
    (∫ x in pull N D, jac N x) = volume.real D := by
  have hm := measurable (sa_pull N hs)
  have hh := integral_image_eq_integral_abs_det_fderiv_smul volume hm
    chart_deriv (chart_inj hN) (fun _ => (1:ℝ))
  rw [image hN hl,setIntegral_const,smul_eq_mul,mul_one] at hh
  rw [hh]
  apply setIntegral_congr_fun hm
  intro x hx
  change _ = |(tangent N x).det| • (1:ℝ)
  rw [det_tangent,abs_of_pos (jac_pos hN hx.1),smul_eq_mul,mul_one]

end PrimePeriods.Rearrange
#print axioms PrimePeriods.Rearrange.bounded_jac
#print axioms PrimePeriods.Rearrange.integral
