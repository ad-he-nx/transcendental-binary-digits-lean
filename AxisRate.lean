module

public import AxisGeometry

@[expose] public section

/-!
Every code gives a primitive recursive rational sequence. The geometric
rate is needed only in the forward direction of the prefix theorem.
No modulus, integrability proof or convergence certificate occurs in
the finite input.
-/

set_option autoImplicit false
namespace PrimePeriods.UP

open Filter RationalGrid Grid Vertical Quadrature
open scoped Topology

theorem sample_primitive (e : Bool) (l : List Block) : PQ (sampleQ e l) := by
  induction l with
  | nil => exact PQ.const 0
  | cons u l ih => exact (evaluate_prim [u.term e] Primrec.id).add ih

noncomputable section

lemma block_error (e : Bool) (u : Block) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      |(evaluate [u.term e] n : ℝ) - u.mass e| ≤ K / (2:ℝ)^(2*n) := by
  have h : ∀ a ∈ [u.term e], a.valid .bounded := by simpa using u.valid e
  obtain ⟨K,hK,hh⟩ := sharp_list h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  refine ⟨K,hK,eventually_atTop.mpr ⟨N,?_⟩⟩
  intro n hn
  rw [evaluate_correct h,Block.mass,side]
  apply mean_integral h (by positivity : 0 < (2:ℕ)^(2*n))
  intro y hy
  exact (mean_dist (fun v : Index u.d (2^(2*n)) =>
    approxList [u.term e] true (2*n) (sample v 0)) _).trans
      (hN (2*n) (by omega) 0 (zero_mem _) y hy)

theorem sample_error (e : Bool) (l : List Block) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      |(sampleQ e l n : ℝ) - mass e l| ≤ K / (2:ℝ)^(2*n) := by
  induction l with
  | nil =>
    refine ⟨1,by norm_num,Eventually.of_forall fun n => ?_⟩
    simp [sampleQ,mass]
  | cons u l ih =>
    obtain ⟨K,hK,hu⟩ := block_error e u
    obtain ⟨L,hL,hl⟩ := ih
    refine ⟨K+L,by positivity,?_⟩
    filter_upwards [hu,hl] with n h₁ h₂
    change |((evaluate [u.term e] n + sampleQ e l n : ℚ) : ℝ) -
      (u.mass e + mass e l)| ≤ _
    rw [Rat.cast_add,add_sub_add_comm,add_div]
    exact (abs_add_le ..).trans (add_le_add h₁ h₂)

lemma pow_top : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

lemma converge {f : ℕ → ℝ} {a K : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, |f n - a| ≤ K / (2:ℝ)^n) :
    Tendsto f atTop (𝓝 a) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) h
    (tendsto_const_nhds.div_atTop pow_top)

theorem sample_limit (e : Bool) (l : List Block) :
    Tendsto (fun n => (sampleQ e l n:ℝ)) atTop (𝓝 (mass e l)) := by
  obtain ⟨K,hK,h⟩ := sample_error e l
  apply converge (K := K)
  filter_upwards [h] with n hn
  exact hn.trans (div_le_div_of_nonneg_left hK.le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega)))

/-- End-to-end rational grid theorem, including the converse for each
unrestricted formula. -/
theorem grid_iff (e : Bool) (x : ℝ) :
    x ∈ PeriodClass (mode e) ↔
      ∃ l : List Block, Tendsto (fun n => (sampleQ e l n:ℝ)) atTop (𝓝 x) := by
  rw [finite_formula]
  constructor
  · rintro ⟨l,rfl⟩
    exact ⟨l,sample_limit _ _⟩
  · rintro ⟨l,hl⟩
    exact ⟨l,tendsto_nhds_unique (sample_limit _ _) hl⟩

end

abbrev Witness := List Block × ℕ

/-- Only one integer prefix is read at each comparison. The second
component of the code is a fixed offset in the grid exponent. -/
def passes (e : Bool) (r : ℕ → ℤ) (w : Witness) (n : ℕ) : Prop :=
  |(r n : ℚ) - 2^n * sampleQ e w.1 (n+w.2)| ≤ 2

instance (e : Bool) (r : ℕ → ℤ) (w : Witness) (n : ℕ) :
    Decidable (passes e r w n) := by
  unfold passes
  infer_instance

def digitClass (e : Bool) (r : ℕ → ℤ) : Prop := ∃ w, ∀ n, passes e r w n

noncomputable section

def Tracks (x : ℝ) (r : ℕ → ℤ) : Prop :=
  ∀ n, |(r n:ℝ) - 2^n*x| ≤ 1

lemma floor_tracks (x : ℝ) : Tracks x (fun n => ⌊(2:ℝ)^n*x⌋) := by
  intro n
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one ((2:ℝ)^n*x)],
    by linarith [Int.floor_le ((2:ℝ)^n*x)]⟩

lemma passes_real (e : Bool) (r : ℕ → ℤ) (w : Witness) (n : ℕ) :
    passes e r w n ↔ |(r n : ℝ) - 2^n * (sampleQ e w.1 (n+w.2):ℝ)| ≤ 2 := by
  unfold passes
  rw [← Rat.cast_le (K := ℝ)]
  simp

/-- The factor 4 in the side length makes a single additive offset
sufficient, independent of the requested number of binary digits. -/
lemma offset (e : Bool) (l : List Block) :
    ∃ k : ℕ, ∀ n : ℕ, |(sampleQ e l (n+k) : ℝ) - mass e l| ≤ 1 / (2:ℝ)^n := by
  obtain ⟨K,hK,h⟩ := sample_error e l
  obtain ⟨k,hk,hb⟩ := (h.and (pow_top.eventually (eventually_ge_atTop K))) |>.exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨k+N,fun n => (hN _ (by omega : N ≤ n + (k+N))).trans ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ (2:ℝ)^k * 2^n := mul_le_mul_of_nonneg_right hb (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem digit_iff (e : Bool) {x : ℝ} {r : ℕ → ℤ} (h : Tracks x r) :
    digitClass e r ↔ x ∈ PeriodClass (mode e) := by
  constructor
  · rintro ⟨⟨l,k⟩,hl⟩
    have hc : Tendsto (fun n => (sampleQ e l (n+k):ℝ)) atTop (𝓝 x) := by
      apply converge (K := 3)
      refine Eventually.of_forall fun n => ?_
      have ht := (passes_real ..).mp (hl n)
      change |(r n:ℝ) - 2^n * (sampleQ e l (n+k):ℝ)| ≤ 2 at ht
      rw [le_div_iff₀ (by positivity),mul_comm,← abs_of_pos (show (0:ℝ) < 2^n by positivity),
        ← abs_mul,mul_sub]
      refine (abs_sub_le _ (r n:ℝ) _).trans ?_
      rw [abs_sub_comm _ (r n:ℝ)]
      exact (add_le_add ht (h n)).trans (by norm_num)
    have he := tendsto_nhds_unique ((sample_limit e l).comp (tendsto_add_atTop_nat k)) hc
    exact he ▸ mass_mem e l
  · intro hx
    obtain ⟨l,rfl⟩ := (finite_formula _ _).mp hx
    obtain ⟨k,hk⟩ := offset e l
    refine ⟨(l,k),fun n => (passes_real ..).mpr ?_⟩
    refine (abs_sub_le _ (2^n * mass e l) _).trans ?_
    have he := (le_div_iff₀ (by positivity : (0:ℝ) < 2^n)).mp (hk n)
    rw [mul_comm,← abs_of_pos (show (0:ℝ) < 2^n by positivity),← abs_mul,mul_sub,abs_sub_comm] at he
    exact (add_le_add (h n) he).trans (by norm_num)

end
end PrimePeriods.UP
#print axioms PrimePeriods.UP.grid_iff
#print axioms PrimePeriods.UP.digit_iff
