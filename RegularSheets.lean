module

public import NaivePeriods

@[expose] public section

/-! Uniformly finite sheets of a semialgebraic local diffeomorphism.
Each regular fiber is discrete and countable. Its projections must lie
among finitely many polynomial cuts. Recording the ranks of the coordinates
gives a finite measurable partition on which the projection is injective. -/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Charted
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Filter Grid
open scoped Classical ENNReal Topology
variable {d : ℕ}

lemma regular_countable {D : Set (Point d)} {g : Point d → Point d}
    (hg : ∀ x ∈ D, ContDiffAt ℝ 1 g x) (hd : ∀ x ∈ D, (fderiv ℝ g x).det ≠ 0)
    (y : Point d) : {x ∈ D | g x = y}.Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro x ⟨hx,rfl⟩
  let e := (fderiv ℝ g x).toContinuousLinearEquivOfDetNeZero (hd x hx)
  have he : HasStrictFDerivAt g (e : Point d →L[ℝ] Point d) x :=
    (hg x hx).hasStrictFDerivAt_fderiv (by simp)
  let h := he.toOpenPartialHomeomorph g
  have hm : x ∈ h.source := he.mem_toOpenPartialHomeomorph_source
  refine ⟨h.source,h.open_source,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hm,hx,rfl⟩)⟩
  rintro z ⟨hz,_,he⟩
  exact h.injOn hz hm he

lemma countable_cuts (s : Test d) (y : Point d)
    (h : {t : ℝ | s.run y t = true}.Countable) :
    {t : ℝ | s.run y t = true} ⊆
      (↑((extend s).cuts (Fin.snoc (α := fun _ => ℝ) y 0) (Fin.last d)) : Set ℝ) := by
  let x := Fin.snoc (α := fun _ => ℝ) y 0
  let A : Set ℝ := ↑((extend s).cuts x (Fin.last d))
  have he (t : ℝ) : (extend s).run (Function.update x (Fin.last d) t) 0 = s.run y t := by
    rw [extend_run]
    simp [x,Function.update_of_ne,Fin.castSucc_ne_last]
  intro t ht
  change s.run y t = true at ht
  change t ∈ A
  by_contra hn
  have hoc : IsOpen Aᶜ := (Finset.finite_toSet _).isClosed.isOpen_compl
  obtain ⟨ε,hε,hc⟩ := Metric.eventually_nhds_iff.mp (hoc.eventually_mem hn)
  have hi : Ioo t (t+ε) ⊆ {u : ℝ | s.run y u = true} := by
    intro u hu
    change s.run y u = true
    by_contra hh
    have hh' : (extend s).run (Function.update x (Fin.last d) t) 0 ≠
        (extend s).run (Function.update x (Fin.last d) u) 0 := by
      rw [he,he,ht]; exact Ne.symm hh
    obtain ⟨r,hr,hr'⟩ := (extend s).crossing x (Fin.last d)
      (left_mem_Icc.mpr hu.1.le) (right_mem_Icc.mpr hu.1.le) hh'
    have hrt : dist r t < ε := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr'.1)]
      linarith [hr'.2,hu.2]
    exact hc hrt hr
  have hz := (h.mono hi).measure_zero volume
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hz
  linarith

lemma card_formula (s : Set ℝ) (hs : s.Finite) (k : ℕ) :
    s.ncard = k ↔ ∃ z : Point k, (∀ i, z i ∈ s) ∧ (∀ i j, z i = z j → i = j) ∧
      ∀ t ∈ s, ∃ i, z i = t := by
  constructor
  · intro he
    let _ := hs.fintype
    let e : Fin k ≃ s := Fintype.equivOfCardEq (by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,he])
    refine ⟨fun i => (e i).val,fun _ => (e _).property,fun _ _ h => e.injective (Subtype.ext h),?_⟩
    exact fun t ht => ⟨e.symm ⟨t,ht⟩,by simp⟩
  · rintro ⟨z,hz,hi,ho⟩
    have he : s = range z := Subset.antisymm ho (range_subset_iff.mpr hz)
    rw [he,ncard_range_of_injective (show Function.Injective z from fun _ _ => hi _ _)]
    simp

def projection (D : Set (Point d)) (g : Point d → Point d) (i : Fin d)
    (y : Point d) (t : ℝ) := ∃ x ∈ D, g x = y ∧ x i = t

lemma finite_projection {D : Set (Point d)} (hD : SA ∅ (fun x => x ∈ D))
    (g : SAMap (Point d) (Point d)) (hc : ∀ y, {x ∈ D | g x = y}.Countable) (i : Fin d) :
    ∃ N : ℕ, ∀ y, {t | projection D g i y t}.Finite ∧ {t | projection D g i y t}.ncard ≤ N := by
  let u : SAMap (Point d) Prop := ⟨_,hD⟩
  have hh : SA ∅ (fun z : Point d × ℝ => projection D g i z.1 z.2) := by
    change SA ∅ (fun z : Point d × ℝ => ∃ x : Point d, u x ∧ g x = z.1 ∧ x i = z.2)
    sadef
  obtain ⟨s,hs⟩ := Brackets.test_of_sa hh
  refine ⟨(extend s).complexity,fun y => ?_⟩
  have he : {t | projection D g i y t} = {t : ℝ | s.run y t = true} :=
    Set.ext fun t => (hs y t).symm
  have hn : {t | projection D g i y t}.Countable := by
    apply ((hc y).image (fun x => x i)).mono
    rintro t ⟨x,hx,hg,rfl⟩
    exact ⟨x,⟨hx,hg⟩,rfl⟩
  rw [he] at hn ⊢
  have hu := countable_cuts s y hn
  exact ⟨(Finset.finite_toSet _).subset hu,
    (ncard_le_ncard hu).trans ((ncard_coe_finset _).le.trans ((extend s).card_cuts _ _))⟩

theorem sheets {D : Set (Point d)} (hD : SA ∅ (fun x => x ∈ D))
    (g : SAMap (Point d) (Point d))
    (hg : ∀ x ∈ D, ContDiffAt ℝ 1 g x) (hd : ∀ x ∈ D, (fderiv ℝ g x).det ≠ 0) :
    ∃ (N : Fin d → ℕ) (S : ((i : Fin d) → Fin (N i + 1)) → Set (Point d)),
      D = ⋃ j, S j ∧ ∀ j, S j ⊆ D ∧ MeasurableSet (S j) ∧ InjOn g (S j) := by
  choose N hN using finite_projection hD g (regular_countable hg hd)
  let A (i : Fin d) (x : Point d) := {t | projection D g i (g x) t ∧ t < x i}
  have sub (i : Fin d) (x : Point d) : A i x ⊆ {t | projection D g i (g x) t} := fun _ h => h.1
  have hf (i x) : (A i x).Finite := (hN i (g x)).1.subset (sub i x)
  let S (j : (i : Fin d) → Fin (N i + 1)) := {x ∈ D | ∀ i, (A i x).ncard = (j i).val}
  have hu (j) : S j ⊆ D := fun _ h => h.1
  refine ⟨N,S,Subset.antisymm ?_ (iUnion_subset hu),fun j => ⟨hu j,?_,?_⟩⟩
  · intro x hx
    apply mem_iUnion.mpr
    have hh (i : Fin d) : (A i x).ncard < N i + 1 := Nat.lt_succ_of_le
      ((ncard_le_ncard (sub i x) (hN i _).1).trans (hN i _).2)
    exact ⟨fun i => ⟨_,hh i⟩,hx,fun _ => rfl⟩
  · let u : SAMap (Point d) Prop := ⟨_,hD⟩
    have hr (i : Fin d) : SA ∅ (fun x => (A i x).ncard = (j i).val) := by
      let F : SAMap (Point d × ℝ) Prop := ⟨fun z => z.2 ∈ A i z.1,by
        change SA ∅ (fun z : Point d × ℝ =>
          (∃ w : Point d, u w ∧ g w = g z.1 ∧ w i = z.2) ∧ z.2 < z.1 i)
        sadef⟩
      change SA ∅ (fun x => (A i x).ncard = (j i).val)
      simp_rw [card_formula (A i _) (hf i _)]
      change SA ∅ (fun x : Point d => ∃ z : Point (j i).val, (∀ l, F (x,z l)) ∧
        (∀ l m, z l = z m → l = m) ∧ ∀ t, F (x,t) → ∃ l, z l = t)
      sadef
    apply Rearrange.measurable
    exact hD.and (SA.forall_finite hr)
  · have hh {x y : Point d} (hx : x ∈ S j) (hy : y ∈ S j) (he : g x = g y)
        (i : Fin d) : y i ≤ x i := by
      by_contra! h
      have hsub : A i x ⊂ A i y := by
        constructor
        · intro t ht
          exact ⟨he ▸ ht.1,ht.2.trans h⟩
        · intro ht
          have hm : x i ∈ A i y := ⟨⟨x,hx.1,he,rfl⟩,h⟩
          exact (lt_irrefl _) (ht hm).2
      have hn := ncard_lt_ncard hsub (hf i y)
      rw [hx.2,hy.2] at hn
      exact lt_irrefl _ hn
    exact fun _ hx _ hy he => funext fun i => le_antisymm (hh hy hx he.symm i) (hh hx hy he i)

lemma integrable_sheets {D : Set (Point d)} (hD : SA ∅ (fun x => x ∈ D))
    (g : SAMap (Point d) (Point d))
    (hg : ∀ x ∈ D, ContDiffAt ℝ 1 g x) (hd : ∀ x ∈ D, (fderiv ℝ g x).det ≠ 0)
    {h : Point d → ℝ} (hi : Integrable h) :
    IntegrableOn (fun x => |(fderiv ℝ g x).det| * h (g x)) D := by
  obtain ⟨N,S,he,hs⟩ := sheets hD g hg hd
  rw [he,integrableOn_finite_iUnion]
  intro j
  obtain ⟨hu,hm,hj⟩ := hs j
  have hh (x) (hx : x ∈ S j) : HasFDerivWithinAt g (fderiv ℝ g x) (S j) x :=
    ((hg x (hu hx)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm hh hj h).mp hi.integrableOn

end PrimePeriods.Charted
end
#print axioms PrimePeriods.Charted.integrable_sheets
