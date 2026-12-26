module

public import SharpPhase

@[expose] public section

/-! The exponent one in Lemma 5 for ordinary and bounded phase rules.
The bound is uniform over shifts of the grid. -/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Quadrature
open Grid Vertical Certificate Rounding Term Filter
variable {d k J : ℕ}

def sharpError (u : Term d) := errorConst u + |(u.c:ℝ)| * (raised u).envelope

lemma sharpError_pos (u : Term d) : 0 ≤ sharpError u :=
  add_nonneg (error_nonneg _) (mul_nonneg (abs_nonneg _) (envelope_nonneg _))

lemma score_diff {u : Term d} (hu : u.valid .bounded) {x y : Point d}
    (hx : x ∈ cube d) (hy : y ∈ cube d) :
    |u.exactScore x - u.exactScore y| ≤
      boundTerm u * |cut u.region 0 x - cut u.region 0 y| +
      |(u.c:ℝ)| * sharpLip u * (|squash (u.A.endpoint x) - squash (u.A.endpoint y)| +
      |u.B.endpoint x - u.B.endpoint y|) := by
  let f (z : Point d) := value u (u.A.endpoint z) (u.B.endpoint z)
  have he : |u.mult x-u.mult y| = |(u.c:ℝ)| * |cut u.region 0 x - cut u.region 0 y| := by
    rw [mult,mult,← mul_sub,abs_mul]; rfl
  change |u.mult x * f x - u.mult y*f y| ≤ _
  refine (abs_sub_le _ (u.mult y*f x) _).trans ?_
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,he]
  apply add_le_add
  · rw [boundTerm,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bound u (hu.1 x hx).1 _) (abs_nonneg _)) (abs_nonneg _)
  · rw [mul_assoc]
    exact mul_le_mul (mult_le _ _) (sharp_lip u (hu.1 x hx).1 (hu.1 y hy).1 _ _)
      (abs_nonneg _) (abs_nonneg _)

lemma sharp_point {u : Term d} (hu : u.valid .bounded) {x : Point d} (hx : x ∈ cube d)
    (hM : 44 ≤ (2:ℝ)^k) (hH : (u.H:ℝ) ≤ (2:ℝ)^k)
    (hB : (u.phaseBound:ℝ)^2 ≤ (2:ℝ)^k) :
    |u.gridScore k x - u.exactScore x| ≤ sharpError u / (2:ℝ)^k := by
  have hb := (pow_le_pow_left₀ (hu.2.1 x hx).1 (hu.2.2 rfl x hx) 2).trans hB
  have ha := (hu.1 x hx).1
  by_cases hh : u.A.endpoint x ≤ (2:ℝ)^k
  · have hm : (2:ℝ)^k ≤ ((2:ℝ)^k)^3 := by
      simpa using pow_le_pow_right₀ (by linarith : 1 ≤ (2:ℝ)^k) (by decide : 1 ≤ 3)
    exact (kept hu true hx hM hH hh hb).trans (div_le_div₀
      (sharpError_pos u) (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (envelope_nonneg _)))
      (by positivity) hm)
  · have hg : u.gridScore k x = 0 := by
      simp only [gridScore,ite_eq_left (Or.inl (not_le.mp hh))]
    rw [hg,zero_sub,abs_neg]
    change |u.mult x * value u (u.A.endpoint x) (u.B.endpoint x)| ≤ _
    rw [raised_eq u ha,abs_mul,abs_div,abs_of_pos (by positivity : 0 < (1+u.A.endpoint x)^2),
      ← mul_div_assoc]
    have hn : (2:ℝ)^k ≤ (1+u.A.endpoint x)^2 := by nlinarith
    apply div_le_div₀ (sharpError_pos u) _ (by positivity) hn
    exact (mul_le_mul (mult_le _ _) (bound _ ha _) (abs_nonneg _) (abs_nonneg _)).trans
      (le_add_of_nonneg_left (error_nonneg _))

lemma bounded_dist {u : Term d} (hu : u.valid .bounded) (hJ : 0 < J) {x y : Point d}
    (hx : x ∈ cube d) (hy : y ∈ cube d) :
    distGrid J u.B.endpoint x y ≤ (u.phaseBound:ℝ) * (cost u.B / J) := by
  have hh := clip_dist hJ hu.2.1 (Nat.cast_nonneg (α := ℝ) u.phaseBound) hx hy
  have he (v : Index d J) (z : Point d) (hz : z ∈ cube d) :
      clip u.B u.phaseBound (sample v z) = u.B.endpoint (sample v z) :=
    min_eq_right (hu.2.2 rfl _ (grid_mem hJ v hz))
  unfold distGrid at *
  simp_rw [he _ _ hx,he _ _ hy] at hh
  exact hh

def Sharp (f : ℕ → Point d → ℝ) (g : Point d → ℝ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ k : ℕ in atTop, ∀ x ∈ cube d, ∀ y ∈ cube d,
    mean (fun v : Index d (2^k) => |f k (sample v x) - g (sample v y)|) ≤ K/(2:ℝ)^k

theorem sharp_term {u : Term d} (hu : u.valid .bounded) : Sharp u.gridScore u.exactScore := by
  let K := sharpError u + (boundTerm u * cost u.region + |(u.c:ℝ)| * sharpLip u *
    (cost u.A + (u.phaseBound:ℝ)*cost u.B))
  have hk : 0 ≤ K := add_nonneg (sharpError_pos _) (add_nonneg
    (mul_nonneg (bound_nonneg _) (cost_pos _)) (mul_nonneg
      (mul_nonneg (abs_nonneg _) (sharpLip_pos _)) (add_nonneg (cost_pos _)
        (mul_nonneg (Nat.cast_nonneg _) (cost_pos _)))))
  refine ⟨K+1,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop (44+u.H+u.phaseBound^2)] with k h
  have hp := @Nat.lt_two_pow_self k
  have hM : 44 ≤ (2:ℝ)^k := by exact_mod_cast (show 44 ≤ 2^k by omega)
  have hH : (u.H:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast (show u.H ≤ 2^k by omega)
  have hB : (u.phaseBound:ℝ)^2 ≤ (2:ℝ)^k := by exact_mod_cast (show u.phaseBound^2 ≤ 2^k by omega)
  have hJ : 0 < (2:ℕ)^k := by positivity
  intro x hx y hy
  have h₁ := cut_dist hJ u.region 0 hx hy
  have h₂ := squash_dist hJ hu.1 hx hy
  have h₃ := bounded_dist hu hJ hx hy
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h₁ h₂ h₃
  have hh (v : Index d (2^k)) := (abs_sub_le (u.gridScore k (sample v x))
    (u.exactScore (sample v x)) (u.exactScore (sample v y))).trans (add_le_add
      (sharp_point hu (grid_mem hJ v hx) hM hH hB) (score_diff hu (grid_mem hJ v hx) (grid_mem hJ v hy)))
  refine (mean_le hh).trans ?_
  rw [mean_add,mean_const hJ,mean_add,mean_mul,mean_mul,mean_add]
  refine (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left h₁ (bound_nonneg _))
    (mul_le_mul_of_nonneg_left (add_le_add h₂ h₃)
      (mul_nonneg (abs_nonneg _) (sharpLip_pos _))))).trans ?_
  apply le_trans _ (div_le_div_of_nonneg_right (show K ≤ K+1 by linarith) (by positivity))
  unfold K
  exact le_of_eq (by ring)

theorem sharp_list {ts : List (Term d)} (h : ∀ u ∈ ts, u.valid .bounded) :
    Sharp (approxList ts true) (score ts) := by
  induction ts with
  | nil =>
    refine ⟨1,by norm_num,Eventually.of_forall fun k x _ y _ => ?_⟩
    simp only [approxList,score,total,List.map_nil,List.sum_nil,sub_self,abs_zero,
      mean,Finset.sum_const_zero,zero_div]
    positivity
  | cons u ts ih =>
    obtain ⟨K,hk,h1⟩ := sharp_term (h u (by simp))
    obtain ⟨L,hl,h2⟩ := ih (fun v hv => h v (List.mem_cons_of_mem u hv))
    refine ⟨K+L,by positivity,?_⟩
    filter_upwards [h1,h2] with k ha hb
    intro x hx y hy
    rw [add_div]
    refine le_trans ?_ (add_le_add (ha x hx y hy) (hb x hx y hy))
    rw [← mean_add]
    apply mean_le
    intro v
    simp only [approxList,score,total,List.map_cons,List.sum_cons,add_sub_add_comm,computed,↓reduceIte]
    exact abs_add_le _ _

theorem sharp_acceptance {ts : List (Term d)} (h : Body.valid .bounded (.exponential ts)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ k : ℕ in atTop,
      |accepted ts k - integralValue ts| ≤ K/(2:ℝ)^k := by
  obtain ⟨K,hk,hc⟩ := sharp_list h.2.1
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [hc] with k he
  have hJ : 0 < (2:ℕ)^k := by positivity
  apply mean_integral h.2.1 hJ
  intro y hy
  let f := approxList ts true k
  change |Walsh.mean (fun w : Word ((d+1)*k) =>
      decide (midpoint w k d < f (fun i => midpoint w k i.val))) - _| ≤ _
  rw [binary_fraction]
  refine (mean_dist _ _).trans ?_
  have hd (v : Index d (2^k)) := fraction_error hJ (f (sample v (center d)))
    (range_sound h _ (grid_mem hJ v hy))
  refine (mean_le hd).trans ?_
  rw [mean_add,mean_const hJ,add_div,Nat.cast_pow,Nat.cast_ofNat]
  exact add_le_add (he _ (center_mem _) _ hy) le_rfl

end PrimePeriods.Quadrature

namespace PrimePeriods
open Quadrature Filter

theorem bounded_error (R : Rule .bounded) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ h : ℕ in atTop, |R.beta h - R.value| ≤ K/(2:ℝ)^(R.k h) := by
  obtain ⟨d,hd,b,hb⟩ := R
  cases b with
  | ordinary s => cases (show Family.bounded = .ordinary from hb)
  | constant b =>
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [eventually_ge_atTop (2*(d+1))] with h hh
    rw [beta_positive (⟨d,hd,.constant b,hb⟩ : Rule .bounded) (h := h)
      (show 0 < h / (2*(d+1)) from Nat.div_pos hh (by positivity))]
    simp only [Body.evaluate,Grid.mean_const,Rule.value,Body.value,sub_self,abs_zero]
    positivity
  | exponential ts =>
    obtain ⟨K,hK,he⟩ := sharp_acceptance hb
    obtain ⟨N,hN⟩ := eventually_atTop.1 he
    let R : Rule .bounded := ⟨d,hd,.exponential ts,hb⟩
    refine ⟨K,hK,?_⟩
    filter_upwards [eventually_ge_atTop ((N+1)*(2*(d+1)))] with j hj
    have hh : N+1 ≤ R.k j := (Nat.le_div_iff_mul_le (by positivity : 0 < 2*(d+1))).mpr hj
    change |R.beta j - R.value| ≤ _
    rw [beta_positive R (by omega)]
    exact hN _ (by omega : N ≤ R.k j)

theorem sharp_midpoint {C : Family} (hC : C ≠ .unrestricted) (R : Rule C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ h : ℕ in atTop, |R.beta h - R.value| ≤ K/(2:ℝ)^(R.k h) := by
  cases C with
  | unrestricted => exact (hC rfl).elim
  | bounded => exact bounded_error R
  | ordinary =>
    obtain ⟨K,hK,he⟩ := ordinary_error R
    refine ⟨K,hK,?_⟩
    filter_upwards [eventually_ge_atTop (2*(R.d+1))] with h hh
    exact he h (Nat.div_pos hh (by positivity))

end PrimePeriods
end
#print axioms PrimePeriods.sharp_midpoint
