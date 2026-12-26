module

public import LowerSets

@[expose] public section

/-!
For a positive lower set D put P(x) = ∏ xᵢ. A box below x bounds P
by the volume. If P is bounded away from zero then x stays bounded,
since the half-size box at x cannot escape into a tail of small measure.
The polynomial sign stability theorem upgrades this to uniform power
bounds on xᵢ P(x)^L. No decomposition into smooth strata is required.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Rearrange
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Filter
open scoped Classical ENNReal
variable {d : ℕ} {D : Set (Point d)}

def P (x : Point d) : ℝ := ∏ i, x i

lemma P_pos (hl : Lower D) {x : Point d} (hx : x ∈ D) : 0 < P x :=
  Finset.prod_pos fun i _ => (hl x hx).1 i

lemma P_le (hl : Lower D) (hf : volume D ≠ ⊤) {x : Point d} (hx : x ∈ D) :
    P x ≤ volume.real D := by
  let B := Set.pi univ (fun i => Ioc (0:ℝ) (x i))
  have hs : B ⊆ D := fun y hy =>
    (hl x hx).2 y (fun i => (hy i trivial).1) (fun i => (hy i trivial).2)
  have he : volume.real B = P x := by
    simpa only [B,measureReal_def,P,sub_zero] using
      Real.volume_pi_Ioc_toReal (a := fun _ => 0) (b := x) (fun i => ((hl x hx).1 i).le)
  exact he ▸ measureReal_mono hs hf

lemma coord_bound (hm : MeasurableSet D) (hl : Lower D) (hf : volume D ≠ ⊤)
    {t : ℝ} (ht : 0 < t) (i : Fin d) : ∃ M : ℝ, ∀ x ∈ D, t ≤ P x → x i < M := by
  let A (n : ℕ) := D ∩ {y | (n:ℝ) < y i}
  have ha (n : ℕ) : MeasurableSet (A n) :=
    hm.inter (measurableSet_lt measurable_const (measurable_pi_apply i))
  have hd : Antitone A := by
    intro m n h y hy
    exact ⟨hy.1,lt_of_le_of_lt (by exact_mod_cast h : (m:ℝ) ≤ n) hy.2⟩
  have hn (n : ℕ) : volume (A n) ≠ ⊤ :=
    ne_top_of_le_ne_top hf (measure_mono inter_subset_left)
  have he : ⋂ n, A n = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x h
    obtain ⟨n,hx⟩ := exists_nat_gt (x i)
    exact hx.not_ge (mem_iInter.mp h n).2.le
  have htend := tendsto_measure_iInter_atTop (fun n => (ha n).nullMeasurableSet)
    hd ⟨0,hn 0⟩
  rw [he,measure_empty] at htend
  obtain ⟨n,hsmall⟩ := (htend.eventually (gt_mem_nhds
    (ENNReal.ofReal_pos.mpr (show 0 < t/2^d by positivity)))).exists
  refine ⟨2*(n:ℝ),?_⟩
  intro x hx ht'
  by_contra! h
  let B := Set.pi univ (fun j => Ioc (x j/2) (x j))
  have hb : B ⊆ A n := by
    intro y hy
    refine ⟨(hl x hx).2 y (fun j => ?_) (fun j => (hy j trivial).2),?_⟩
    · exact lt_trans (half_pos ((hl x hx).1 j)) (hy j trivial).1
    · exact lt_of_le_of_lt (by linarith : (n:ℝ) ≤ x i / 2) (hy i trivial).1
  have he' : volume.real B = P x/2^d := by
    have hh : (fun j => x j / 2) ≤ x :=
      fun j => (half_lt_self ((hl x hx).1 j)).le
    rw [measureReal_def,Real.volume_pi_Ioc_toReal hh]
    simp only [sub_half,P,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin]
  have hlt : volume.real (A n) < t / 2^d := by
    exact (ENNReal.toReal_lt_toReal (hn n) ENNReal.ofReal_ne_top).mpr hsmall |>.trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hh := (measureReal_mono hb (hn n)).trans_lt hlt
  rw [he'] at hh
  exact hh.not_ge (div_le_div_of_nonneg_right ht' (by positivity))

lemma height_test (hs : SA ∅ (fun x => x ∈ D)) :
    ∃ s : Test 1, ∀ z r, s.run z r = true ↔ ∃ x ∈ D, z 0 ≤ P x ∧ ∃ i, r ≤ x i := by
  let f : SAMap (Point d) Prop := ⟨_,hs⟩
  apply Brackets.test_of_sa (p := fun z : Point 1 × ℝ =>
    ∃ x : Point d, f x ∧ z.1 0 ≤ ∏ i, x i ∧ ∃ i, z.2 ≤ x i)
  sadef

theorem height (hs : SA ∅ (fun x => x ∈ D)) (hl : Lower D) (hf : volume D ≠ ⊤) :
    ∃ L : ℕ, 0 < L ∧ ∀ J : ℕ, 2 ≤ J → ∀ x ∈ D, 1/(J:ℝ) ≤ P x →
      ∀ i, x i < (J:ℝ)^L := by
  obtain ⟨s,h⟩ := height_test hs
  obtain ⟨L,hL,hst⟩ := Vertical.test_stable s
  refine ⟨L,hL,?_⟩
  intro J hJ x hx hpx i
  have hj : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  choose M hM using coord_bound (measurable hs) hl hf (one_div_pos.mpr hj)
  let z : Point 1 := Machine.point J fun _ => 1
  have hz : z 0 = 1/(J:ℝ) := by simp [z,Machine.point]
  by_contra! hi
  let R := max ((J:ℝ)^L) (Finset.univ.sup' ⟨i,Finset.mem_univ _⟩ M)
  have hs' : s.run z R = true := by
    rw [← hst J hJ (fun _ => 1) (fun _ => by omega) _ R le_rfl (le_max_left ..)]
    exact (h z _).mpr ⟨x,hx,by rwa [hz],i,hi⟩
  obtain ⟨y,hy,hpy,j,hj⟩ := (h z R).mp hs'
  rw [hz] at hpy
  exact (hM j y hy hpy).not_ge ((Finset.le_sup' M (Finset.mem_univ j)).trans
    ((le_max_right ..).trans hj))

theorem growth (hs : SA ∅ (fun x => x ∈ D)) (hl : Lower D) (hf : volume D ≠ ⊤) :
    ∃ L : ℕ, 0 < L ∧ ∃ C : ℝ, 0 < C ∧ ∀ x ∈ D, ∀ i,
      max 1 (x i) * P x ^ L ≤ C := by
  obtain ⟨L,hL,h⟩ := height hs hl hf
  have hD : 0 ≤ volume.real D := measureReal_nonneg
  refine ⟨L,hL,(1 + 3*volume.real D)^L,by positivity,?_⟩
  intro x hx i
  let J := ⌈1 / P x⌉₊ + 2
  have hJ : 2 ≤ J := by unfold J; omega
  have hj : (1:ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  have hj' : (0:ℝ) < J := zero_lt_one.trans_le hj
  have hp := P_pos hl hx
  have hb : 1 / P x ≤ (J:ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (show ⌈1 / P x⌉₊ ≤ J by unfold J; omega))
  have he : 1 / (J:ℝ) ≤ P x := by rwa [div_le_iff₀ hj',mul_comm,← div_le_iff₀ hp]
  have hh : max 1 (x i) ≤ (J:ℝ)^L := max_le (one_le_pow₀ hj) (h J hJ x hx he i).le
  have hu : (J:ℝ) * P x ≤ 1 + 3*volume.real D := by
    have ht : (⌈1/P x⌉₊:ℝ) < 1 / P x + 1 := Nat.ceil_lt_add_one (by positivity)
    have hu := mul_lt_mul_of_pos_right ht hp
    rw [add_mul,div_mul_cancel₀ _ hp.ne'] at hu
    unfold J
    push_cast
    linarith [P_le hl hf hx]
  calc
    _ ≤ (J:ℝ)^L * P x^L := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = ((J:ℝ)*P x)^L := (mul_pow ..).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hu L
end PrimePeriods.Rearrange
#print axioms PrimePeriods.Rearrange.growth
