module

public import CubeForms

@[expose] public section

/-!
Lengths of one-dimensional sections. On a bounded interval one may
split at the finitely many possible changes of sign. The strict lower
cut of the length can thus be written without any measure quantifiers.
The unrestricted cut also works for fibers of infinite length.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Rearrange
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Filter
open scoped Classical ENNReal
variable {d : ℕ}

def fiber (D : Set (Point d)) (x : Point d) (i : Fin d) : Set ℝ :=
  {z | Function.update x i z ∈ D}

def region (s : Test d) := {x | s.run x 0 = true}

lemma test_exists {D : Set (Point d)} (h : SA ∅ (fun x => x ∈ D)) :
    ∃ s : Test d, D = region s := by
  let f : SAMap (Point d) Prop := ⟨_,h⟩
  exact ⟨Brackets.cut f,Set.ext fun x => (Brackets.cut_run f x).symm⟩

lemma measurable {D : Set (Point d)} (h : SA ∅ (fun x => x ∈ D)) :
    MeasurableSet D := by
  obtain ⟨s,rfl⟩ := test_exists h
  exact Grid.sign_measurable s

lemma fiber_measurable {D : Set (Point d)} (h : MeasurableSet D) (x : Point d) (i : Fin d) :
    MeasurableSet (fiber D x i) := by
  have hc : Continuous (fun z : ℝ => Function.update x i z) := by
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · subst j; simp; exact continuous_id
    · simp [hj]; exact continuous_const
  exact h.preimage hc.measurable

def width (A : Set ℝ) (a b : ℝ) := volume.real (Ioo a b ∩ A)

lemma fin (A : Set ℝ) (a b : ℝ) : volume (Ioo a b ∩ A) ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono inter_subset_left) measure_Ioo_lt_top).ne

lemma split_width {A : Set ℝ} (h : MeasurableSet A) {a b c : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) : width A a b = width A a c + width A c b := by
  have hd : Disjoint (Ioo a c ∩ A) (Ioo c b ∩ A) :=
    Set.disjoint_left.mpr fun _ hl hr => (not_lt.mpr hl.1.2.le) hr.1.1
  unfold width
  rw [← measureReal_union hd (measurableSet_Ioo.inter h) (fin A a c) (fin A c b)]
  have he : ∀ᵐ z : ℝ, z ≠ c := by simp [ae_iff]
  apply measureReal_congr
  filter_upwards [he] with z hz
  simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_Ioo,eq_iff_iff]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    exact (lt_or_gt_of_ne hz).elim (fun l => Or.inl ⟨⟨h₁,l⟩,h₃⟩)
      fun r => Or.inr ⟨⟨r,h₂⟩,h₃⟩
  · rintro (⟨⟨h₁,h₂⟩,h₃⟩|⟨⟨h₁,h₂⟩,h₃⟩)
    · exact ⟨⟨h₁,h₂.trans_le hcb⟩,h₃⟩
    · exact ⟨⟨hac.trans_lt h₁,h₂⟩,h₃⟩

variable (s : Test d) (x : Point d) (i : Fin d)

def wide : ℕ → ℝ → ℝ → ℝ → Prop
  | 0,a,b,t => t < 0 ∨ (t < b-a ∧ ∀ z, a < z → z < b → s.run (Function.update x i z) 0 = true)
  | n+1,a,b,t => ∃ c : ℝ, a ≤ c ∧ c ≤ b ∧ ∃ u v : ℝ,
      t < u+v ∧ wide n a c u ∧ wide n c b v

lemma wide_sound {n : ℕ} {a b t : ℝ} (hab : a ≤ b) (h : wide s x i n a b t) :
    t < width (fiber (region s) x i) a b := by
  induction n generalizing a b t with
  | zero =>
    rw [wide] at h
    rcases h with h | ⟨ht,h⟩
    · exact h.trans_le measureReal_nonneg
    have hh : Ioo a b ⊆ fiber (region s) x i := fun z hz => h z hz.1 hz.2
    rwa [width,inter_eq_self_of_subset_left hh,Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr hab)]
  | succ n ih =>
    rw [wide] at h
    obtain ⟨c,hac,hcb,u,v,ht,hu,hv⟩ := h
    rw [split_width (fiber_measurable (D := region s) (Grid.sign_measurable s) x i) hac hcb]
    exact ht.trans (add_lt_add (ih hac hu) (ih hcb hv))

def active (a b : ℝ) := (s.cuts x i).filter (· ∈ Ioo a b)

lemma choose_split {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    (hn : (active s x i a b).card ≤ n+1) :
    ∃ c : ℝ, a ≤ c ∧ c ≤ b ∧ (active s x i a c).card ≤ n ∧
      (active s x i c b).card ≤ n := by
  by_cases h : (active s x i a b).Nonempty
  · obtain ⟨c,hc⟩ := h
    have hh := (Finset.mem_filter.mp hc).2
    refine ⟨c,hh.1.le,hh.2.le,?_,?_⟩
    · have hlt : active s x i a c ⊂ active s x i a b := by
        refine ⟨?_,fun h => ?_⟩
        · intro z hz
          obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hz,hz'.1,hz'.2.trans hh.2⟩
        · exact lt_irrefl _ (Finset.mem_filter.mp (h hc)).2.2
      exact Nat.le_of_lt_succ ((Finset.card_lt_card hlt).trans_le hn)
    · have hlt : active s x i c b ⊂ active s x i a b := by
        refine ⟨?_,fun h => ?_⟩
        · intro z hz
          obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hz,hh.1.trans hz'.1,hz'.2⟩
        · exact lt_irrefl _ (Finset.mem_filter.mp (h hc)).2.1
      exact Nat.le_of_lt_succ ((Finset.card_lt_card hlt).trans_le hn)
  · refine ⟨a,le_rfl,hab,by simp [active],?_⟩
    simp [Finset.not_nonempty_iff_eq_empty.mp h]

lemma wide_complete {n : ℕ} {a b t : ℝ} (hab : a ≤ b)
    (hn : (active s x i a b).card ≤ n) (ht : t < width (fiber (region s) x i) a b) :
    wide s x i n a b t := by
  induction n generalizing a b t with
  | zero =>
    rw [wide]
    by_cases ht' : t < 0
    · exact Or.inl ht'
    right
    have he : (Ioo a b ∩ fiber (region s) x i).Nonempty := by
      by_contra he
      simp [width,Set.not_nonempty_iff_eq_empty.mp he] at ht
      contradiction
    obtain ⟨u,hu,hu'⟩ := he
    have full : Ioo a b ⊆ fiber (region s) x i := by
      intro v hv
      change s.run (Function.update x i u) 0 = true at hu'
      change s.run (Function.update x i v) 0 = true
      by_contra hv'
      obtain ⟨r,hr,hr'⟩ := Test.crossing x i s
        (show u ∈ Icc (min u v) (max u v) from ⟨min_le_left ..,le_max_left ..⟩)
        ⟨min_le_right ..,le_max_right ..⟩ (fun e => hv' (e ▸ hu'))
      have hin : r ∈ active s x i a b := Finset.mem_filter.mpr ⟨hr,
        (lt_min hu.1 hv.1).trans_le hr'.1,hr'.2.trans_lt (max_lt hu.2 hv.2)⟩
      exact (Nat.not_lt_of_le hn) (Finset.card_pos.mpr ⟨r,hin⟩)
    rw [width,inter_eq_self_of_subset_left full,Real.volume_real_Ioo,
      max_eq_left (sub_nonneg.mpr hab)] at ht
    exact ⟨ht,fun z hz hz' => full ⟨hz,hz'⟩⟩
  | succ n ih =>
    obtain ⟨c,hac,hcb,hl,hr⟩ := choose_split s x i hab hn
    rw [split_width (fiber_measurable (D := region s) (Grid.sign_measurable s) x i) hac hcb] at ht
    obtain ⟨u,hu,hu'⟩ := exists_between (sub_lt_iff_lt_add.mpr ht)
    obtain ⟨v,hv,hv'⟩ := exists_between (sub_lt_iff_lt_add'.mpr (sub_lt_iff_lt_add.mp hu))
    rw [wide]
    exact ⟨c,hac,hcb,u,v,sub_lt_iff_lt_add'.mp hv,ih hac hl hu',ih hcb hr hv'⟩

theorem fiber_cut {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal t < volume (fiber (region s) x i) ↔
      ∃ a b : ℝ, a ≤ b ∧ wide s x i s.complexity a b t := by
  let A := fiber (region s) x i
  constructor
  · intro h
    let B (n : ℕ) := Ioo (-(n:ℝ)) n ∩ A
    have hm : Monotone B := by
      intro n m hnm
      have hh : (n:ℝ) ≤ m := by exact_mod_cast hnm
      exact inter_subset_inter_left _ (Ioo_subset_Ioo (neg_le_neg hh) hh)
    have he : ⋃ n, B n = A := by
      refine Set.Subset.antisymm (iUnion_subset fun _ => inter_subset_right) ?_
      intro z hz
      obtain ⟨n,hn⟩ := exists_nat_gt |z|
      exact mem_iUnion.mpr ⟨n,abs_lt.mp hn,hz⟩
    have hi := tendsto_measure_iUnion_atTop (μ := volume) hm
    rw [he] at hi
    obtain ⟨n,hn⟩ := (hi.eventually (lt_mem_nhds h)).exists
    have hab : -(n:ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨_,_,hab,wide_complete s x i hab ?_ ((ENNReal.ofReal_lt_iff_lt_toReal ht
      (fin A _ _)).mp hn)⟩
    exact (Finset.card_filter_le ..).trans (Test.card_cuts x i s)
  · rintro ⟨a,b,hab,hw⟩
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_iff_lt_toReal ht (fin A a b)).mpr
      (wide_sound s x i hab hw)) (measure_mono inter_subset_right)

lemma sa_update : SA ∅ (fun z : Point d × ℝ => Function.update z.1 i z.2) := by
  apply SA.pi
  intro j
  by_cases hj : j = i
  · subst j; simp only [Function.update_self]; sadef
  · simp only [Function.update_of_ne hj]; sadef

lemma sa_wide (n : ℕ) : SA ∅ (fun z : Point d × ℝ × ℝ × ℝ =>
    wide s z.1 i n z.2.1 z.2.2.1 z.2.2.2) := by
  induction n with
  | zero =>
    let f : SAMap (Point d × ℝ) (Point d) := ⟨_,sa_update i⟩
    let g : SAMap (Point d × ℝ) Prop := ⟨_,Brackets.sa_test s⟩
    change SA ∅ (fun z : Point d × ℝ × ℝ × ℝ =>
      z.2.2.2 < 0 ∨ (z.2.2.2 < z.2.2.1 - z.2.1 ∧ ∀ u : ℝ,
        z.2.1 < u → u < z.2.2.1 → g (f (z.1,u),0)))
    sadef
  | succ n ih =>
    let g : SAMap (Point d × ℝ × ℝ × ℝ) Prop := ⟨_,ih⟩
    change SA ∅ (fun z : Point d × ℝ × ℝ × ℝ =>
      ∃ c : ℝ, z.2.1 ≤ c ∧ c ≤ z.2.2.1 ∧ ∃ u v : ℝ,
      z.2.2.2 < u+v ∧ g (z.1,z.2.1,c,u) ∧ g (z.1,c,z.2.2.1,v))
    sadef

def press (D : Set (Point d)) (i : Fin d) : Set (Point d) :=
  {x | 0 < x i ∧ ENNReal.ofReal (x i) < volume (fiber D x i)}

lemma sa_press {D : Set (Point d)} (h : SA ∅ (fun x => x ∈ D)) :
    SA ∅ (fun x => x ∈ press D i) := by
  obtain ⟨s,rfl⟩ := test_exists h
  let g : SAMap (Point d × ℝ × ℝ × ℝ) Prop := ⟨_,sa_wide s i s.complexity⟩
  apply SA.congr' (p := fun x : Point d => 0 < x i ∧
    ∃ a b : ℝ, a ≤ b ∧ g (x,a,b,x i)) (by sadef)
  intro x
  exact and_congr_right fun ht => (fiber_cut s x i ht.le).symm

end PrimePeriods.Rearrange
