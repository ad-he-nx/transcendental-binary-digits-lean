module

public import RealCHH

@[expose] public section

/-!
Automatic construction of a finite oriented parametrization from local
coordinate graphs. No finite atlas is supplied. Relative boundaries are
removed after assigning each point to the first of finitely many candidate
sheets. Local semialgebraic boundary estimates ensure density.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.UP.CHH.Local
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Charted Grid Filter
open scoped Classical Topology
variable {d n m : ℕ}

abbrev Axes (d n : ℕ) := Fin d → Fin n
abbrev Mark (d n : ℕ) := Axes d n × Bool

def proj (k : Axes d n) : SAMap (Point n) (Point d) :=
  ⟨fun z j => z (k j),by sadef⟩

lemma proj_cont (k : Axes d n) : Continuous (proj k) := continuous_pi fun _ => continuous_apply _

/-- On a neighborhood of z the closed set is the graph of a function
over the selected coordinates. The local section can be extended by zero
outside this neighborhood. Neither a uniform radius nor a finite cover is
part of the local hypothesis. -/
structure Graph (G D : Set (Point n)) (k : Axes d n) (z : Point n) where
  W : Set (Point n)
  openW : IsOpen W
  memW : z ∈ W
  V : Set (Point d)
  openV : IsOpen V
  sectionMap : SAMap (Point d) (Point n)
  smooth : ContDiffOn ℝ 1 sectionMap V
  section_on : ∀ x ∈ V, sectionMap x ∈ D ∧ proj k (sectionMap x) = x
  recover : ∀ y ∈ G, y ∈ W → proj k y ∈ V ∧ sectionMap (proj k y) = y

/-- Positive and negative coordinate projection loci, relative to a
pseudo-orientation. The determinant test expresses compatibility where
two labeled coordinate systems overlap. -/
structure Locus (d n : ℕ) where
  G : Set (Point n)
  saG : SA ∅ (fun z => z ∈ G)
  closedG : IsClosed G
  D : Mark d n → Set (Point n)
  saD : ∀ i, SA ∅ (fun z => z ∈ D i)
  inside : ∀ i, D i ⊆ G
  graph : ∀ i z, z ∈ D i → Nonempty (Graph G (D i) i.1 z)
  compatible : ∀ i j z, z ∈ D i → z ∈ D j → ∀ e : Graph G (D i) i.1 z,
    let J := (fderiv ℝ (proj j.1 ∘ e.sectionMap) (proj i.1 z)).det
    if i.2 = j.2 then 0 < J else J < 0
  small : LowerDim d (G \ ⋃ i, D i)

variable (q : Locus d n)

lemma Locus.countable (i : Mark d n) (x : Point d) :
    {z ∈ q.D i | proj i.1 z = x}.Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro z ⟨hz,rfl⟩
  obtain ⟨e⟩ := q.graph i z hz
  refine ⟨e.W,e.openW,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨e.memW,hz,rfl⟩)⟩
  rintro y ⟨hy,hy',he⟩
  have h₁ := (e.recover y (q.inside i hy') hy).2
  have h₂ := (e.recover z (q.inside i hz) e.memW).2
  rw [he,h₂] at h₁
  exact h₁.symm

/-! The next two arguments extend the fiber ranks of RegularSheets.lean
to projections whose ambient and parameter dimensions may differ. -/
def projection (D : Set (Point n)) (g : Point n → Point d) (i : Fin n)
    (y : Point d) (t : ℝ) := ∃ x ∈ D, g x = y ∧ x i = t

lemma finite_projection {D : Set (Point n)} (hD : SA ∅ (fun x => x ∈ D))
    (g : SAMap (Point n) (Point d)) (hc : ∀ y, {x ∈ D | g x = y}.Countable) (i : Fin n) :
    ∃ N : ℕ, ∀ y, {t | projection D g i y t}.Finite ∧ {t | projection D g i y t}.ncard ≤ N := by
  let u : SAMap (Point n) Prop := ⟨_,hD⟩
  have hh : SA ∅ (fun z : Point d × ℝ => projection D g i z.1 z.2) := by
    change SA ∅ (fun z : Point d × ℝ => ∃ x : Point n, u x ∧ g x = z.1 ∧ x i = z.2)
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

theorem sheets {D : Set (Point n)} (hD : SA ∅ (fun x => x ∈ D))
    (g : SAMap (Point n) (Point d))
    (hc : ∀ y, {x ∈ D | g x = y}.Countable) :
    ∃ (N : Fin n → ℕ) (S : ((i : Fin n) → Fin (N i + 1)) → Set (Point n)),
      D = ⋃ j, S j ∧ ∀ j, S j ⊆ D ∧ SA ∅ (fun z => z ∈ S j) ∧ InjOn g (S j) := by
  choose N hN using finite_projection hD g hc
  let A (i : Fin n) (x : Point n) := {t | projection D g i (g x) t ∧ t < x i}
  have sub (i : Fin n) (x : Point n) : A i x ⊆ {t | projection D g i (g x) t} := fun _ h => h.1
  have hf (i x) : (A i x).Finite := (hN i (g x)).1.subset (sub i x)
  let S (j : (i : Fin n) → Fin (N i + 1)) := {x ∈ D | ∀ i, (A i x).ncard = (j i).val}
  have hu (j) : S j ⊆ D := fun _ h => h.1
  refine ⟨N,S,Subset.antisymm ?_ (iUnion_subset hu),fun j => ⟨hu j,?_,?_⟩⟩
  · intro x hx
    apply mem_iUnion.mpr
    have hh (i : Fin n) : (A i x).ncard < N i + 1 := Nat.lt_succ_of_le
      ((ncard_le_ncard (sub i x) (hN i _).1).trans (hN i _).2)
    exact ⟨fun i => ⟨_,hh i⟩,hx,fun _ => rfl⟩
  · let u : SAMap (Point n) Prop := ⟨_,hD⟩
    have hr (i : Fin n) : SA ∅ (fun x => (A i x).ncard = (j i).val) := by
      let F : SAMap (Point n × ℝ) Prop := ⟨fun z => z.2 ∈ A i z.1,by
        change SA ∅ (fun z : Point n × ℝ =>
          (∃ w : Point n, u w ∧ g w = g z.1 ∧ w i = z.2) ∧ z.2 < z.1 i)
        sadef⟩
      change SA ∅ (fun x => (A i x).ncard = (j i).val)
      simp_rw [card_formula (A i _) (hf i _)]
      change SA ∅ (fun x : Point n => ∃ z : Point (j i).val, (∀ l, F (x,z l)) ∧
        (∀ l m, z l = z m → l = m) ∧ ∀ t, F (x,t) → ∃ l, z l = t)
      sadef
    exact hD.and (SA.forall_finite hr)
  · have hh {x y : Point n} (hx : x ∈ S j) (hy : y ∈ S j) (he : g x = g y)
        (i : Fin n) : y i ≤ x i := by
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


/-- The selected sets are disjoint, but do not yet need to be open. -/
structure Partition (q : Locus d n) (m : ℕ) where
  mark : Fin m → Mark d n
  S : Fin m → Set (Point n)
  sa : ∀ i, SA ∅ (fun z => z ∈ S i)
  sub : ∀ i, S i ⊆ q.D (mark i)
  inj : ∀ i, InjOn (proj (mark i).1) (S i)
  disjoint : Pairwise (fun i j => Disjoint (S i) (S j))
  cover : (⋃ k, q.D k) ⊆ ⋃ i, S i

theorem finite_partition : ∃ m, Nonempty (Partition q m) := by
  choose N S h using fun i => sheets (q.saD i) (proj i.1) (q.countable i)
  let A := Σ i : Mark d n, (j : Fin n) → Fin (N i j + 1)
  let m := Fintype.card A
  let e : Fin m ≃ A := (Fintype.equivFin A).symm
  let D (i : Fin m) := S (e i).1 (e i).2
  have hd (i : Fin m) : SA ∅ (fun x => x ∈ D i) := ((h (e i).1).2 (e i).2).2.1
  let E (i : Fin m) := {x ∈ D i | ∀ j : Fin m, j < i → x ∉ D j}
  refine ⟨m,⟨⟨fun i => (e i).1,E,?_,?_,?_,?_,?_⟩⟩⟩
  · intro i
    apply (hd i).and
    apply SA.forall_finite
    intro j
    by_cases hj : j < i
    · simp only [hj,true_implies]
      exact (hd j).not
    · simp only [hj,false_implies]
      sadef
  · exact fun i x hx => ((h (e i).1).2 (e i).2).1 hx.1
  · exact fun i => (((h (e i).1).2 (e i).2).2.2).mono fun _ hx => hx.1
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne hij with h|h
    · exact hy.2 i h hx.1
    · exact hx.2 j h hy.1
  · intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    rw [(h k).1] at hk
    obtain ⟨j,hj⟩ := mem_iUnion.mp hk
    let B := Finset.univ.filter fun i => x ∈ D i
    have hB : B.Nonempty := by
      refine ⟨e.symm ⟨k,j⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      have he : D (e.symm ⟨k,j⟩) = S k j :=
        congrArg (fun a : A => S a.1 a.2) (e.apply_symm_apply ⟨k,j⟩)
      exact he.symm ▸ hj
    refine mem_iUnion.mpr ⟨B.min' hB,(Finset.mem_filter.mp (B.min'_mem hB)).2,?_⟩
    intro i hi hx
    exact (not_le_of_gt hi) (B.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩))

variable {q} (p : Partition q m)

def Partition.O (i : Fin m) := q.G \ closure (q.G \ p.S i)

lemma Partition.subO (i : Fin m) : p.O i ⊆ p.S i := by
  intro z hz
  by_contra hn
  exact hz.2 (subset_closure ⟨hz.1,hn⟩)

lemma Partition.saO (i : Fin m) : SA ∅ (fun x => x ∈ p.O i) :=
  q.saG.and (Regular.sa_closure (S := q.G \ p.S i) (q.saG.and (p.sa i).not)).not

lemma Partition.relO (i : Fin m) :
    ∃ V, IsOpen V ∧ p.O i = V ∩ q.G :=
  ⟨(closure (q.G \ p.S i))ᶜ, isClosed_closure.isOpen_compl, by ext x; exact and_comm⟩

/-- In a local graph the boundaries of all finite choices form a null set. -/
lemma Partition.local_ae {k : Mark d n} {z : Point n}
    (e : Graph q.G (q.D k) k.1 z) :
    ∀ᵐ x : Point d, x ∈ e.V → e.sectionMap x ∈ e.W →
      e.sectionMap x ∈ ⋃ i, p.O i := by
  have ha : ∀ᵐ x : Point d, ∀ i, x ∈ e.sectionMap ⁻¹' p.S i →
      x ∈ interior (e.sectionMap ⁻¹' p.S i) := by
    apply ae_all_iff.mpr
    intro i
    have hs : SA ∅ (fun x => x ∈ e.sectionMap ⁻¹' p.S i) := (p.sa i).comp e.sectionMap.sa
    filter_upwards [Regular.boundary hs] with x hx h
    exact hx.mp (subset_closure h)
  filter_upwards [ha] with x hx hv hw
  obtain ⟨hd,he⟩ := e.section_on x hv
  obtain ⟨i,hi⟩ := mem_iUnion.mp (p.cover (mem_iUnion.mpr ⟨k,hd⟩))
  refine mem_iUnion.mpr ⟨i,q.inside k hd,?_⟩
  intro hc
  have hh : proj k.1 (e.sectionMap x) ∈ interior (e.sectionMap ⁻¹' p.S i) :=
    he.symm ▸ hx i hi
  obtain ⟨w,⟨hw',hw''⟩,hG,hS⟩ := mem_closure_iff.mp hc
    (e.W ∩ proj k.1 ⁻¹' interior (e.sectionMap ⁻¹' p.S i))
    (e.openW.inter (isOpen_interior.preimage (proj_cont k.1))) ⟨hw,hh⟩
  have hs : proj k.1 w ∈ e.sectionMap ⁻¹' p.S i :=
    interior_subset (show proj k.1 w ∈ interior (e.sectionMap ⁻¹' p.S i) from hw'')
  change e.sectionMap (proj k.1 w) ∈ p.S i at hs
  exact hS ((e.recover w hG hw').2 ▸ hs)

theorem Partition.dense : (⋃ k, q.D k) ⊆ closure (⋃ i, p.O i) := by
  intro z hz
  obtain ⟨k,hk⟩ := mem_iUnion.mp hz
  obtain ⟨e⟩ := q.graph k z hk
  obtain ⟨hv,he⟩ := e.recover z (q.inside k hk) e.memW
  apply mem_closure_iff.mpr
  intro W hW hw
  have ht := e.smooth.contDiffAt (e.openV.mem_nhds hv)
  have hc : e.sectionMap ⁻¹' (W ∩ e.W) ∈ 𝓝 (proj k.1 z) :=
    ht.continuousAt.preimage_mem_nhds ((hW.inter e.openW).mem_nhds
      (by rw [he]; exact ⟨hw,e.memW⟩))
  obtain ⟨V,hV,hVo,hx⟩ := mem_nhds_iff.mp (inter_mem (e.openV.mem_nhds hv) hc)
  by_contra hn
  have hzero : volume V = 0 := by
    apply measure_mono_null _ (ae_iff.mp (p.local_ae e))
    intro x h
    obtain ⟨h₁,h₂,h₃⟩ := hV h
    exact fun h' => hn ⟨e.sectionMap x,h₂,h' h₁ h₃⟩
  exact (hVo.measure_pos volume ⟨_,hx⟩).ne' hzero

lemma Partition.lower : LowerDim d (q.G \ closure (⋃ i, p.O i)) := by
  intro k
  apply Set.eq_empty_of_subset_empty
  rw [← q.small k]
  exact interior_mono (image_mono (sdiff_subset_sdiff Subset.rfl p.dense))

variable (i : Fin m)

def Partition.U := proj (p.mark i).1 '' p.O i

lemma Partition.saU : SA ∅ (fun x => x ∈ p.U i) := by
  let S : SAMap (Point n) Prop := ⟨_,p.saO i⟩
  change SA ∅ (fun x => ∃ z, S z ∧ proj (p.mark i).1 z = x)
  sadef

def Partition.inv (x : Point d) : Point n :=
  if x ∈ p.U i then Function.invFunOn (proj (p.mark i).1) (p.O i) x else 0

lemma Partition.inverse {x : Point d} (hx : x ∈ p.U i) :
    p.inv i x ∈ p.O i ∧ proj (p.mark i).1 (p.inv i x) = x := by
  unfold Partition.inv
  rw [ite_eq_left hx]
  exact Function.invFunOn_pos hx

lemma Partition.unique {x : Point d} {z : Point n} (hz : z ∈ p.O i)
    (he : proj (p.mark i).1 z = x) : p.inv i x = z := by
  obtain ⟨h,h'⟩ := p.inverse i (x := x) ⟨z,hz,he⟩
  exact p.inj i (p.subO i h) (p.subO i hz) (h'.trans he.symm)

lemma Partition.sa_inv : SA ∅ (p.inv i) := by
  let S : SAMap (Point n) Prop := ⟨_,p.saO i⟩
  let U : SAMap (Point d) Prop := ⟨_,p.saU i⟩
  apply SA.of_iff (p := fun x z => (S z ∧ proj (p.mark i).1 z = x) ∨ (¬U x ∧ z = 0))
    (by sadef)
  intro x z
  constructor
  · intro hz
    subst z
    by_cases h : x ∈ p.U i
    · exact Or.inl (p.inverse i h)
    · exact Or.inr ⟨h,by rw [Partition.inv,ite_eq_right h]⟩
  · rintro (⟨hz,he⟩ | ⟨hn,rfl⟩)
    · exact p.unique i hz he
    · exact ite_eq_right hn

lemma Partition.local_inverse {x : Point d} (hx : x ∈ p.U i) :
    p.U i ∈ 𝓝 x ∧ ContDiffAt ℝ 1 (p.inv i) x := by
  obtain ⟨z,hz,rfl⟩ := hx
  have hd := p.sub i (p.subO i hz)
  obtain ⟨e⟩ := q.graph (p.mark i) z hd
  obtain ⟨hv,he⟩ := e.recover z (q.inside _ hd) e.memW
  obtain ⟨V,hV,hO⟩ := p.relO i
  have ht := e.smooth.contDiffAt (e.openV.mem_nhds hv)
  have hf : ∀ᶠ y in 𝓝 (proj (p.mark i).1 z), e.sectionMap y ∈ V :=
    ht.continuousAt.preimage_mem_nhds (hV.mem_nhds (by rw [he]; exact (hO ▸ hz : z ∈ V ∩ q.G).1))
  have hg : ∀ᶠ y in 𝓝 (proj (p.mark i).1 z),
      y ∈ p.U i ∧ p.inv i y = e.sectionMap y := by
    filter_upwards [hf,e.openV.mem_nhds hv] with y hy hy'
    obtain ⟨hy₁,hy₂⟩ := e.section_on y hy'
    have h : e.sectionMap y ∈ p.O i := by rw [hO]; exact ⟨hy,q.inside _ hy₁⟩
    exact ⟨⟨_,h,hy₂⟩,p.unique i h hy₂⟩
  exact ⟨hg.mono (fun _ h => h.1),ht.congr_of_eventuallyEq (hg.mono fun _ h => h.2)⟩

lemma Partition.openU : IsOpen (p.U i) :=
  isOpen_iff_mem_nhds.mpr fun _ h => (p.local_inverse i h).1

lemma Partition.smooth : ContDiffOn ℝ 1 (p.inv i) (p.U i) :=
  fun _ h => (p.local_inverse i h).2.contDiffWithinAt

lemma Partition.embedding :
    Topology.IsEmbedding (fun x : p.U i => p.inv i x.val) := by
  apply Topology.IsEmbedding.of_comp
    (continuousOn_iff_continuous_domRestrict.mp (p.smooth i).continuousOn)
    (proj_cont (p.mark i).1)
  have he : proj (p.mark i).1 ∘ (fun x : p.U i => p.inv i x.val) =
      fun x : p.U i => x.val := funext fun x => (p.inverse i x.property).2
  change Topology.IsEmbedding (proj (p.mark i).1 ∘ (fun x : p.U i => p.inv i x.val))
  rw [he]
  exact Topology.IsEmbedding.subtypeVal

lemma Partition.regular (x : Point d) (hx : x ∈ p.U i) :
    Function.Injective (fderiv ℝ (p.inv i) x) := by
  have hd := ((p.local_inverse i hx).2.differentiableAt (by simp)).hasFDerivAt
  have hg : Differentiable ℝ (proj (p.mark i).1) :=
    (contDiff_pi.mpr (fun j => (contDiff_apply ℝ (fun _ => ℝ) ((p.mark i).1 j) :
      ContDiff ℝ 1 (fun z : Point n => z ((p.mark i).1 j))))).differentiable one_ne_zero
  have h := (hg _).hasFDerivAt.comp x hd
  have he : proj (p.mark i).1 ∘ p.inv i =ᶠ[𝓝 x] id := by
    filter_upwards [(p.openU i).mem_nhds hx] with y hy
    exact (p.inverse i hy).2
  have hh := h.unique ((hasFDerivAt_id x).congr_of_eventuallyEq he)
  intro u v huv
  have hu := DFunLike.congr_fun hh u
  have hv := DFunLike.congr_fun hh v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
  rw [←hu,←hv,huv]

def Partition.patch : Patch d n where
  U := p.U i
  saU := p.saU i
  openU := p.openU i
  param := ⟨p.inv i,p.sa_inv i⟩
  smooth := p.smooth i
  embedding := p.embedding i
  regular := p.regular i

theorem Partition.image : (p.patch i).image = p.O i := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ h => (p.inverse i h).1) ?_
  intro z hz
  exact ⟨proj (p.mark i).1 z,⟨z,hz,rfl⟩,p.unique i hz rfl⟩

/-- A CHH input in real coordinates with only local regularity data. -/
structure Input (d n : ℕ) extends Locus d n where
  first : Form d n
  second : Form d n
  a : SAMap (Point n) ℝ
  b : SAMap (Point n) ℝ
  firstRegular : ∀ v ∈ first, RationalOn G v.coeff
  secondRegular : ∀ v ∈ second, RationalOn G v.coeff
  realRegular : RationalOn G a
  imagRegular : RationalOn G b
  proper : IsProperMap (fun x : G => exponent a b x.val)
  strip : ∃ r s : ℝ, ∀ x ∈ G, r < (exponent a b x).re ∧ |(exponent a b x).im| < s

namespace Input

variable (a : Input d n)

def realize (p : Partition a.toLocus m) : Integral d n m where
  G := a.G
  saG := a.saG
  closedG := a.closedG
  patch := p.patch
  relative := by
    intro i
    rw [p.image]
    exact p.relO i
  disjoint := by
    intro i j hij
    rw [p.image,p.image]
    exact (p.disjoint hij).mono (p.subO i) (p.subO j)
  remainder := by
    simp only [p.image]
    exact p.lower
  reversed := fun i => (p.mark i).2
  first := a.first
  second := a.second
  a := a.a
  b := a.b
  firstRegular := a.firstRegular
  secondRegular := a.secondRegular
  realRegular := a.realRegular
  imagRegular := a.imagRegular
  proper := a.proper
  strip := a.strip

/-- The number of pieces and the partition are obtained from the input. -/
def count := (finite_partition a.toLocus).choose

def partition : Partition a.toLocus a.count :=
  Classical.choice (finite_partition a.toLocus).choose_spec

def presentation : Integral d n a.count := a.realize a.partition

def value := a.presentation.value

theorem value_mem : a.value ∈ CHH.Values := ⟨d,n,a.count,a.presentation,rfl⟩

theorem parts : a.value.re ∈ PeriodClass .bounded ∧ a.value.im ∈ PeriodClass .bounded :=
  a.presentation.parts

theorem coverage :
    (⋃ k, a.D k) ⊆ closure (⋃ i, (a.presentation.patch i).image) := by
  change _ ⊆ closure (⋃ i, (a.partition.patch i).image)
  simp only [Partition.image]
  exact a.partition.dense

end Input
#print axioms PrimePeriods.UP.CHH.Local.finite_partition
#print axioms PrimePeriods.UP.CHH.Local.Input.parts
#print axioms PrimePeriods.UP.CHH.Local.Input.coverage

/-! ## Realizing arbitrary pairs from a local input

The packed real graphs have the same coordinate projection on their
regular parts. The automatic partition may separate them differently
from the original presentation, so equality of the integrals must be
checked after intersecting the two finite partitions.
-/
namespace Tagged
open Packing

variable {l : ℕ} (f : Fin m → Block d)
def key (d : ℕ) : Mark d (d+5) := (Fin.castAdd 5,false)
def active := ⋃ i, ((f i).patch i.val).image
def locus (k : Mark d (d+5)) := {z ∈ active f | k = key d}

lemma active_sa : SA ∅ (fun z => z ∈ active f) := by
  simp only [active,mem_iUnion]
  exact SA.exists_finite (fun i => ((f i).patch i.val).sa_image)

lemma active_sub : active f ⊆ domain f := by
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨i,subset_closure hi⟩

lemma all_active : (⋃ k, locus f k) = active f := by
  ext z
  exact ⟨fun h => by obtain ⟨k,hk⟩ := mem_iUnion.mp h; exact hk.1,
    fun h => mem_iUnion.mpr ⟨key d,h,rfl⟩⟩

theorem small : LowerDim d (domain f \ active f) := by
  intro k
  let g (i : Fin m) (x : Point d) : Point d := proj k ((f i).graph i.val x)
  let N (i : Fin m) := closure (f i).U \ (f i).U
  have hn (i : Fin m) : volume (N i) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp (Regular.ae_closure (f i).saU))
    intro x hx hh
    change (x ∈ closure (f i).U) ↔ (x ∈ (f i).U) at hh
    exact hx.2 (hh.mp hx.1)
  have hg (i : Fin m) : Differentiable ℝ (g i) := by
    have H : ContDiff ℝ 1 (proj k) := contDiff_pi.mpr fun j => contDiff_apply ℝ (fun _ => ℝ) (k j)
    exact (H.comp ((f i).graph_smooth i.val)).differentiable one_ne_zero
  have hnull : volume (⋃ i, g i '' N i) = 0 := measure_iUnion_null fun i =>
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hg i).differentiableOn (hn i)
  by_contra hv
  have hpos := isOpen_interior.measure_pos volume (Set.nonempty_iff_ne_empty.mpr hv)
  apply hpos.ne'
  apply measure_mono_null _ hnull
  intro z hz
  obtain ⟨y,⟨hy,hya⟩,rfl⟩ := interior_subset hz
  obtain ⟨i,x,hx,rfl⟩ := (mem_domain f).mp hy
  exact mem_iUnion.mpr ⟨i,x,⟨hx,fun h => hya (mem_iUnion.mpr ⟨i,x,h,rfl⟩)⟩,rfl⟩

lemma graph_at (i : Fin m) {W : Set (Point (d+5))} (hW : IsOpen W)
    (he : ((f i).patch i.val).image = W ∩ domain f)
    {z : Point (d+5)} (hz : z ∈ W) :
    Nonempty (Graph (domain f) (locus f (key d)) (key d).1 z) := by
  refine ⟨⟨W,hW,hz,(f i).U,(f i).openU,⟨(f i).graph i.val,(f i).graph_sa i.val⟩,
    ((f i).graph_smooth i.val).contDiffOn,?_,?_⟩⟩
  · intro x hx
    exact ⟨⟨mem_iUnion.mpr ⟨i,x,hx,rfl⟩,rfl⟩,(f i).base_graph i.val x⟩
  · intro y hy hw
    have hh : y ∈ ((f i).patch i.val).image := by rw [he]; exact ⟨hw,hy⟩
    obtain ⟨x,hx,rfl⟩ := hh
    change base ((f i).graph i.val x) ∈ (f i).U ∧
      (f i).graph i.val (base ((f i).graph i.val x)) = (f i).graph i.val x
    rw [Block.base_graph]
    exact ⟨hx,rfl⟩

def data : Input d (d+5) where
  G := domain f
  saG := domain_sa f
  closedG := domain_closed f
  D := locus f
  saD := by
    intro k
    by_cases h : k = key d
    · simpa only [locus,mem_ofPred_eq,h,and_true] using active_sa f
    · simp only [locus,mem_ofPred_eq,h,and_false]
      sadef
  inside := fun _ _ h => active_sub f h.1
  graph := by
    rintro k z ⟨hz,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    obtain ⟨W,hW,he⟩ := domain_relative f i
    exact graph_at f i hW he ((he ▸ hi : z ∈ W ∩ domain f).1)
  compatible := by
    rintro i j z ⟨hz,rfl⟩ ⟨_,rfl⟩ e
    have hv := (e.recover z (active_sub f hz) e.memW).1
    have he : proj (key d).1 ∘ e.sectionMap =ᶠ[𝓝 (proj (key d).1 z)] id := by
      filter_upwards [e.openV.mem_nhds hv] with y hy
      exact (e.section_on y hy).2
    simp [he.fderiv_eq]
    change 0 < LinearMap.det (LinearMap.id : Point d →ₗ[ℝ] Point d)
    simp
  small := by rw [all_active]; exact small f
  first := (assemble f).first
  second := (assemble f).second
  a := (assemble f).a
  b := (assemble f).b
  firstRegular := (assemble f).firstRegular
  secondRegular := (assemble f).secondRegular
  realRegular := (assemble f).realRegular
  imagRegular := (assemble f).imagRegular
  proper := (assemble f).proper
  strip := (assemble f).strip

variable (r : Partition (data f).toLocus l)

def region (i : Fin m) (j : Fin l) := (f i).U ∩ (f i).graph i.val ⁻¹' r.O j

lemma region_open (i : Fin m) (j : Fin l) : IsOpen (region f r i j) := by
  obtain ⟨V,hV,he⟩ := r.relO j
  have hh : region f r i j = (f i).U ∩ (f i).graph i.val ⁻¹' V := by
    ext x
    simp only [region,he,mem_inter_iff,mem_preimage]
    exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,
      active_sub f (mem_iUnion.mpr ⟨i,x,h.1,rfl⟩)⟩⟩
  rw [hh]
  exact (f i).openU.inter (hV.preimage ((f i).graph_smooth i.val).continuous)

lemma mark_eq {j : Fin l} {z : Point (d+5)} (hz : z ∈ r.O j) : r.mark j = key d :=
  (r.sub j (r.subO j hz)).2

lemma region_inv {i : Fin m} {j : Fin l} {x : Point d} (hx : x ∈ region f r i j) :
    x ∈ r.U j ∧ r.inv j x = (f i).graph i.val x := by
  have he : proj (r.mark j).1 ((f i).graph i.val x) = x := by
    rw [mark_eq f r hx.2]
    exact (f i).base_graph i.val x
  exact ⟨⟨_,hx.2,he⟩,r.unique j hx.2 he⟩

lemma column (j : Fin l) : r.U j = ⋃ i, region f r i j := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    have h : z ∈ active f := (r.sub j (r.subO j hz)).1
    obtain ⟨i,y,hy,he⟩ := mem_iUnion.mp h
    change (f i).graph i.val y = z at he
    subst z
    rw [mark_eq f r hz]
    change base ((f i).graph i.val y) ∈ _
    rw [Block.base_graph]
    exact mem_iUnion.mpr ⟨i,hy,hz⟩
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact (region_inv f r hi).1

lemma row (i : Fin m) : (f i).U =ᵐ[volume] ⋃ j, region f r i j := by
  obtain ⟨W,hW,he⟩ := domain_relative f i
  have H : ∀ᵐ x : Point d, x ∈ (f i).U → (f i).graph i.val x ∈ ⋃ j, r.O j := by
    by_cases h : (f i).U.Nonempty
    · obtain ⟨x,hx⟩ := h
      have hw : (f i).graph i.val x ∈ W :=
        ((show (f i).graph i.val x ∈ W ∩ domain f by rw [← he]; exact ⟨x,hx,rfl⟩)).1
      -- Use this very graph as the local section on its entire open base.
      let e : Graph (data f).G ((data f).D (key d)) (key d).1 ((f i).graph i.val x) :=
        ⟨W,hW,hw,(f i).U,(f i).openU,⟨(f i).graph i.val,(f i).graph_sa i.val⟩,
          ((f i).graph_smooth i.val).contDiffOn,
          fun y hy => ⟨⟨mem_iUnion.mpr ⟨i,y,hy,rfl⟩,rfl⟩,(f i).base_graph i.val y⟩,by
            intro z hz hWz
            have hh : z ∈ ((f i).patch i.val).image := by rw [he]; exact ⟨hWz,hz⟩
            obtain ⟨y,hy,rfl⟩ := hh
            change base ((f i).graph i.val y) ∈ (f i).U ∧
              (f i).graph i.val (base ((f i).graph i.val y)) = (f i).graph i.val y
            rw [Block.base_graph]
            exact ⟨hy,rfl⟩⟩
      filter_upwards [r.local_ae (k := key d) e] with y hy hY
      apply hy hY
      change (f i).graph i.val y ∈ W
      exact ((show (f i).graph i.val y ∈ W ∩ domain f by rw [← he]; exact ⟨y,hY,rfl⟩)).1
    · exact Eventually.of_forall fun x hx => (h ⟨x,hx⟩).elim
  filter_upwards [H] with x hx
  constructor
  · intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hx h)
    exact mem_iUnion.mpr ⟨j,h,hj⟩
  · intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact hj.1

lemma region_integrand {i : Fin m} {j : Fin l} {x : Point d} (hx : x ∈ region f r i j) :
    ((data f).realize r).integrand j x = (assemble f).integrand i x := by
  let c := ((data f).realize r).chart j
  have he : r.inv j =ᶠ[𝓝 x] (f i).graph i.val := by
    filter_upwards [(region_open f r i j).mem_nhds hx] with y hy
    exact (region_inv f r hy).2
  have hm : c.minor (Fin.castAdd 5) x = 1 := by
    rw [c.on_chart _ (region_inv f r hx).1]
    change Matrix.det (Matrix.of fun a b : Fin d =>
      fderiv ℝ (r.inv j) x (Chart.basis b) (Fin.castAdd 5 a)) = 1
    rw [he.fderiv_eq]
    exact (((assemble f).chart i).on_chart (Fin.castAdd 5) hx.1).symm.trans
      (assemble_minor f i x hx.1)
  have hc : c.param x = (f i).graph i.val x := he.eq_of_nhds
  change ((pullback c [⟨coord d 2,Fin.castAdd 5⟩] x : ℂ) +
      Complex.I * (pullback c [⟨coord d 3,Fin.castAdd 5⟩] x : ℂ)) *
    Complex.exp (-exponent (coord d 0) (coord d 1) (c.param x)) = _
  rw [assemble_integrand f i x hx.1]
  simp [pullback,hm,hc,Block.amplitude,Block.kernel,exponent]

lemma column_sum (j : Fin l) :
    (if ((data f).realize r).reversed j then -((data f).realize r).localValue j
      else ((data f).realize r).localValue j) =
    ∑ i, ∫ x in region f r i j, (assemble f).integrand i x := by
  have he : (if ((data f).realize r).reversed j then -((data f).realize r).localValue j
      else ((data f).realize r).localValue j) =
      ∫ x in r.U j, ((data f).realize r).integrand j x := by
    change (if (r.mark j).2 then -(∫ x in r.U j, ((data f).realize r).integrand j x)
      else (∫ x in r.U j, ((data f).realize r).integrand j x)) = _
    by_cases h : (r.U j).Nonempty
    · obtain ⟨x,hx⟩ := h
      rw [mark_eq f r (r.inverse j hx).1]
      rfl
    · simp [Set.not_nonempty_iff_eq_empty.mp h]
  rw [he,column f r j, integral_iUnion_fintype (fun i => (region_open f r i j).measurableSet)]
  · apply Finset.sum_congr rfl
    intro i _
    exact setIntegral_congr_fun (region_open f r i j).measurableSet fun _ h => region_integrand f r h
  · intro i k hik
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hik (graph_separate f ((region_inv f r hx).2.symm.trans (region_inv f r hy).2))
  · intro i
    exact (((data f).realize r).convergence j).mono_set fun _ hx => (region_inv f r hx).1

lemma row_sum (i : Fin m) : (assemble f).localValue i =
    ∑ j, ∫ x in region f r i j, (assemble f).integrand i x := by
  change (∫ x in (f i).U, (assemble f).integrand i x) = _
  rw [setIntegral_congr_set (row f r i)]
  apply integral_iUnion_fintype fun j => (region_open f r i j).measurableSet
  · intro j k hjk
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (r.disjoint hjk) (r.subO j hx.2) (r.subO k hy.2)
  · intro j
    exact ((assemble f).convergence i).mono_set fun _ hx => hx.1

theorem any_partition : ((data f).realize r).value = (assemble f).value := by
  unfold Integral.value
  simp_rw [column_sum f r]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (row_sum f r i).symm

theorem value : (data f).value = (assemble f).value := any_partition f (data f).partition

end Tagged

/-- Only per-point local data occur in this definition. -/
def Values : Set ℂ := {z | ∃ d n, ∃ a : Input d n, a.value = z}

theorem values_eq : Values = CHH.Values := by
  ext z
  constructor
  · rintro ⟨d,n,a,rfl⟩
    exact a.value_mem
  · intro h
    obtain ⟨d,m,f,rfl⟩ := (CHH.linear_iff z).mp h
    exact ⟨d,d+5,Tagged.data f,Tagged.value f⟩

theorem values_iff (z : ℂ) :
    z ∈ Values ↔ z.re ∈ PeriodClass .bounded ∧ z.im ∈ PeriodClass .bounded := by
  rw [values_eq,CHH.values_iff]

end PrimePeriods.UP.CHH.Local
#print axioms PrimePeriods.UP.CHH.Local.Tagged.any_partition
#print axioms PrimePeriods.UP.CHH.Local.values_iff
