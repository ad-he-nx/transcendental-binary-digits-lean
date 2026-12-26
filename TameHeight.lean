module

public import LabeledSets
public import PowerChart

@[expose] public section

/-!
Two growth estimates for a family of lower sets. The first turns an
exponential upper bound on the negative tail into eventual emptiness.
The second gives a polynomial bound for a single change of variables
uniformly on all nonnegative levels.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Rearrange
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Filter
open scoped Classical ENNReal
variable {d : ℕ} {D : ℝ → Set (Point d)}

theorem vanishing (h : Tame D) (hl : ∀ t, Lower (D t)) (hf : ∀ t, volume (D t) ≠ ⊤)
    (C : ℝ) (hb : ∀ t : ℝ, volume.real (D t) ≤ C * Real.exp t) :
    ∃ H : ℕ, D (-(H:ℝ)) = ∅ := by
  let f : SAMap (Point d × ℝ) Prop := ⟨_,h⟩
  let A (z : Point 1 × ℝ) := ∃ x : Point d, f (x,-(1/z.1 0)) ∧ 1 ≤ P x * z.2
  obtain ⟨s,hs⟩ := Brackets.test_of_sa (p := A) (by unfold A P; sadef)
  obtain ⟨L,hL,hst⟩ := Vertical.test_stable s
  have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero L).comp
    tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at hh
  obtain ⟨J,hJ,hj⟩ := ((eventually_ge_atTop (2:ℕ)).and
    (hh.eventually (gt_mem_nhds zero_lt_one))).exists
  have hp : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  let z : Point 1 := Machine.point J fun _ => 1
  have hz : -(1/z 0) = -(J:ℝ) := by simp [z,Machine.point]
  refine ⟨J,eq_empty_iff_forall_notMem.mpr fun x hx => ?_⟩
  have hx' := P_pos (hl _) hx
  let r := max ((J:ℝ)^L) (1/P x)
  have he : s.run z ((J:ℝ)^L) = true := by
    have e := hst J hJ (fun _ => 1) (fun _ => by omega) _ r le_rfl (le_max_left ..)
    refine e.trans ((hs z r).mpr ⟨x,?_,?_⟩)
    · change x ∈ D (-(1/z 0))
      rwa [hz]
    · rw [mul_comm,← div_le_iff₀ hx']
      exact le_max_right ..
  obtain ⟨y,hy,hb'⟩ := (hs z _).mp he
  change y ∈ D (-(1/z 0)) at hy
  rw [hz] at hy
  have hh' := mul_le_mul_of_nonneg_right ((P_le (hl _) (hf _) hy).trans (hb _))
    (show 0 ≤ (J:ℝ)^L by positivity)
  change C * ((J:ℝ)^L * Real.exp (-(J:ℝ))) < 1 at hj
  exact hj.not_ge (by linarith [hb'.trans hh'])

theorem height_uniform (h : Tame D) (hl : ∀ t, Lower (D t)) (hf : ∀ t, volume (D t) ≠ ⊤) :
    ∃ L : ℕ, 0 < L ∧ ∀ J : ℕ, 2 ≤ J → ∀ x ∈ D J, 1/(J:ℝ) ≤ P x →
      ∀ i, x i < (J:ℝ)^L := by
  let f : SAMap (Point d × ℝ) Prop := ⟨_,h⟩
  let A (z : Point 1 × ℝ) := ∃ x : Point d, f (x,1/z.1 0) ∧ z.1 0 ≤ P x ∧ ∃ i, z.2 ≤ x i
  obtain ⟨s,hs⟩ := Brackets.test_of_sa (p := A) (by unfold A P; sadef)
  obtain ⟨L,hL,hst⟩ := Vertical.test_stable s
  refine ⟨L,hL,?_⟩
  intro J hJ x hx hpx i
  have hj : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  choose M hM using coord_bound (h.meas J) (hl J) (hf J) (one_div_pos.mpr hj)
  let z : Point 1 := Machine.point J fun _ => 1
  have hz : z 0 = 1/(J:ℝ) := by simp [z,Machine.point]
  have hz' : 1/z 0 = (J:ℝ) := by rw [hz,one_div_one_div]
  by_contra! hi
  let R := max ((J:ℝ)^L) (Finset.univ.sup' ⟨i,Finset.mem_univ _⟩ M)
  have hs' : s.run z R = true := by
    have e := hst J hJ (fun _ => 1) (fun _ => by omega) _ R le_rfl (le_max_left ..)
    refine e.symm.trans ((hs z _).mpr ⟨x,?_,?_,i,hi⟩)
    · change x ∈ D (1/z 0)
      rwa [hz']
    · exact hz.le.trans hpx
  obtain ⟨y,hy,hpy,j,hj⟩ := (hs z R).mp hs'
  change y ∈ D (1/z 0) at hy
  rw [hz'] at hy
  exact (hM j y hy (hz.ge.trans hpy)).not_ge ((Finset.le_sup' M (Finset.mem_univ j)).trans
    ((le_max_right ..).trans hj))

lemma denominator {t p : ℝ} (ht : 0 ≤ t) (hp : 0 < p) :
    ∃ J : ℕ, 2 ≤ J ∧ t ≤ J ∧ 1/(J:ℝ) ≤ p ∧ (J:ℝ) * min 1 p ≤ 4*(1+t) := by
  let J := ⌈t + 1/p⌉₊ + 2
  have hJ : 2 ≤ J := by unfold J; omega
  have hj : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have ha : t + 1/p ≤ (J:ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (show ⌈t+1/p⌉₊ ≤ J by unfold J; omega))
  have hb : (J:ℝ) ≤ t + 1/p + 3 := by
    unfold J
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ t + 1/p by positivity)]
  refine ⟨J,hJ,by linarith [one_div_pos.mpr hp],?_,?_⟩
  · rw [div_le_iff₀ hj,mul_comm,← div_le_iff₀ hp]
    linarith
  · have hm := mul_le_mul_of_nonneg_right hb (le_min zero_le_one hp.le)
    rw [add_mul,add_mul] at hm
    have h₁ := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) p) ht
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) p) (one_div_pos.mpr hp).le
    rw [div_mul_cancel₀ _ hp.ne'] at h₂
    linarith [min_le_left (1:ℝ) p]

theorem growth_uniform (h : Tame D) (hl : ∀ t, Lower (D t)) (hf : ∀ t, volume (D t) ≠ ⊤)
    (hm : Monotone D) :
    ∃ L K : ℕ, 0 < L ∧ ∀ t : ℝ, 0 ≤ t → ∀ x ∈ D t, ∀ i,
      max 1 (x i) * P x ^ L ≤ (4*(1+t))^K := by
  obtain ⟨L,hL,h⟩ := height_uniform h hl hf
  refine ⟨L,L+L*d*L,hL,?_⟩
  intro t ht x hx i
  have hp := P_pos (hl _) hx
  obtain ⟨J,hJ,hjt,hjp,hb⟩ := denominator ht hp
  have hj : (1:ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  have hb' : (1:ℝ) ≤ 4*(1+t) := by linarith
  have hh (j : Fin d) : max 1 (x j) ≤ (J:ℝ)^L :=
    max_le (one_le_pow₀ hj) (h J hJ x (hm hjt hx) hjp j).le
  rcases le_total (P x) 1 with hp' | hp'
  · rw [min_eq_right hp'] at hb
    calc
      _ ≤ (J:ℝ)^L * P x^L := mul_le_mul_of_nonneg_right (hh i) (by positivity)
      _ = ((J:ℝ)*P x)^L := (mul_pow ..).symm
      _ ≤ (4*(1+t))^L := pow_le_pow_left₀ (by positivity) hb _
      _ ≤ _ := pow_le_pow_right₀ hb' (Nat.le_add_right ..)
  · rw [min_eq_left hp',mul_one] at hb
    have hmax (j : Fin d) := (hh j).trans (pow_le_pow_left₀ (by positivity) hb _)
    have hP : P x ≤ (4*(1+t))^(L*d) := by
      rw [pow_mul]
      simpa only [P,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (Finset.prod_le_prod₀ (s := Finset.univ) (f := x) (g := fun _ => (4*(1+t))^L)
          (fun j _ => ((hl t x hx).1 j).le) (fun j _ => (le_max_right ..).trans (hmax j)))
    rw [pow_add,pow_mul _ (L*d)]
    exact mul_le_mul (hmax i) (pow_le_pow_left₀ hp.le hP _) (by positivity) (by positivity)

theorem jac_uniform (h : Tame D) (hl : ∀ t, Lower (D t)) (hf : ∀ t, volume (D t) ≠ ⊤)
    (hm : Monotone D) :
    ∃ N M k : ℕ, 0 < N ∧ 0 < M ∧ ∀ t : ℝ, 0 ≤ t → ∀ x ∈ pull N (D t),
      jac N x ≤ (M:ℝ)*(1+t)^k := by
  obtain ⟨L,K,hL,h⟩ := growth_uniform h hl hf hm
  let N := L*2*d+1
  have hN : 0 < N := Nat.succ_pos _
  let M := (N^N * (2^N * 4^K)^2)^d
  have hM : 0 < M := by unfold M; positivity
  refine ⟨N,M,K*2*d,hN,hM,?_⟩
  intro t ht x hx
  let B : ℝ := (N:ℝ)^N * (2^N * (4*(1+t))^K)^2
  rcases le_total (jac N x) 1 with h1|h1
  · exact h1.trans (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hM : (1:ℝ) ≤ M) (one_le_pow₀ (by linarith)))
  apply (le_self_pow₀ h1 hN.ne').trans
  rw [power_identity x L (by unfold N; omega)]
  have he : (M:ℝ) * (1+t)^(K*2*d) = ∏ _i : Fin d, B := by
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,M,B]
    push_cast
    rw [mul_pow (4:ℝ) (1+t)]
    ring
  rw [he]
  apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  have hp := P_pos (hl t) hx.2
  have hv := (v_pos (hx.1 i)).le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ 2^N * max 1 (chart N x i) * P (chart N x)^L :=
        mul_le_mul_of_nonneg_right (one_add_bound hv N) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h t ht _ hx.2 i) (by positivity)

end PrimePeriods.Rearrange
#print axioms PrimePeriods.Rearrange.vanishing
#print axioms PrimePeriods.Rearrange.jac_uniform
