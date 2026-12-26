module

public import GraphRefinement

@[expose] public section

/-!
The integral from a local CHH presentation is independent of every
finite sheet partition. Restrict both partitions to their common open
pieces in the support. In the two parameter domains these pieces are
related by a change of variables, with sign supplied by the orientation
condition on overlapping coordinate projections.
-/

set_option autoImplicit false
noncomputable section
namespace PrimePeriods.UP.CHH.Local
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Charted Filter
open scoped Classical Topology
variable {d n m l : ℕ}

namespace Partition

variable {q : Locus d n} (r : Partition q m) (s : Partition q l) (i : Fin m) (j : Fin l)

def overlap := r.U i ∩ r.inv i ⁻¹' s.O j

lemma overlap_open : IsOpen (r.overlap s i j) := by
  obtain ⟨V,hV,hO⟩ := s.relO j
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hh : r.inv i x ∈ V := ((hO ▸ hx.2 : r.inv i x ∈ V ∩ q.G)).1
  have hc := (r.local_inverse i hx.1).2.continuousAt
  filter_upwards [(r.openU i).mem_nhds hx.1,hc.preimage_mem_nhds (hV.mem_nhds hh)]
    with y hy hy'
  refine ⟨hy, ?_⟩
  rw [hO]
  exact ⟨hy',(r.inverse i hy).1.1⟩

lemma overlap_disjoint :
    Pairwise (fun a b => Disjoint (r.overlap s i a) (r.overlap s i b)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact Set.disjoint_left.mp (s.disjoint hab) (s.subO a hx.2) (s.subO b hy.2)

/-- A finite sheet restricted near any of its points is itself a local graph. -/
def graphAt {z : Point n} (hz : z ∈ r.O i) :
    Graph q.G (q.D (r.mark i)) (r.mark i).1 z where
  W := (closure (q.G \ r.S i))ᶜ
  openW := isClosed_closure.isOpen_compl
  memW := hz.2
  V := r.U i
  openV := r.openU i
  sectionMap := ⟨_,r.sa_inv i⟩
  smooth := r.smooth i
  section_on := fun _ h => ⟨r.sub i (r.subO i (r.inverse i h).1),(r.inverse i h).2⟩
  recover := fun y hy hw => ⟨⟨y,⟨hy,hw⟩,rfl⟩,r.unique i ⟨hy,hw⟩ rfl⟩

lemma overlap_ae : r.U i =ᵐ[volume] ⋃ j, r.overlap s i j := by
  by_cases h : (r.U i).Nonempty
  · obtain ⟨x,hx⟩ := h
    let e := r.graphAt i (r.inverse i hx).1
    filter_upwards [s.local_ae (k := r.mark i) e] with y hy
    constructor
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hy h (r.inverse i h).1.2)
      exact mem_iUnion.mpr ⟨j,h,hj⟩
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact hj.1
  · simp [overlap,Set.not_nonempty_iff_eq_empty.mp h]

def transition : Point d → Point d := proj (s.mark j).1 ∘ r.inv i

lemma inside {x : Point d} (hx : x ∈ r.overlap s i j) :
    r.transition s i j x ∈ s.U j := ⟨_,hx.2,rfl⟩

lemma transition_inv {x : Point d} (hx : x ∈ r.overlap s i j) :
    s.inv j (r.transition s i j x) = r.inv i x :=
  s.unique j hx.2 rfl

lemma transition_mem {x : Point d} (hx : x ∈ r.overlap s i j) :
    r.transition s i j x ∈ s.overlap r j i := by
  refine ⟨r.inside s i j hx,?_⟩
  change s.inv j (r.transition s i j x) ∈ r.O i
  rw [r.transition_inv s i j hx]
  exact (r.inverse i hx.1).1

lemma transition_left {x : Point d} (hx : x ∈ r.overlap s i j) :
    s.transition r j i (r.transition s i j x) = x := by
  change proj (r.mark i).1 (s.inv j (r.transition s i j x)) = x
  rw [r.transition_inv s i j hx]
  exact (r.inverse i hx.1).2

lemma transition_bij : BijOn (r.transition s i j) (r.overlap s i j) (s.overlap r j i) := by
  refine ⟨fun _ h => r.transition_mem s i j h,?_,?_⟩
  · intro x hx y hy he
    rw [← r.transition_left s i j hx,he,r.transition_left s i j hy]
  · intro x hx
    exact ⟨_,s.transition_mem r j i hx,s.transition_left r j i hx⟩

lemma derivative {x : Point d} (hx : x ∈ r.overlap s i j) :
    DifferentiableAt ℝ (r.transition s i j) x := by
  have H : ContDiff ℝ 1 (proj (s.mark j).1) :=
    contDiff_pi.mpr fun k => contDiff_apply ℝ (fun _ => ℝ) ((s.mark j).1 k)
  exact (H.differentiable one_ne_zero _).comp x
    ((r.local_inverse i hx.1).2.differentiableAt one_ne_zero)

lemma orientation {x : Point d} (hx : x ∈ r.overlap s i j) :
    let J := (fderiv ℝ (r.transition s i j) x).det
    if (r.mark i).2 = (s.mark j).2 then 0 < J else J < 0 := by
  have hh := (r.inverse i hx.1).1
  have h := q.compatible _ _ _ (r.sub i (r.subO i hh)) (s.sub j (s.subO j hx.2))
    (r.graphAt i hh)
  rw [(r.inverse i hx.1).2] at h
  exact h

end Partition

namespace Input
variable (a : Input d n) (r : Partition a.toLocus m) (s : Partition a.toLocus l)
    (i : Fin m) (j : Fin l)

def signed (x : Point d) : ℂ :=
  if (r.mark i).2 then -(a.realize r).integrand i x else (a.realize r).integrand i x

lemma integrable_signed : IntegrableOn (a.signed r i) (r.U i) := by
  have hh := (a.realize r).convergence i
  unfold signed
  cases (r.mark i).2
  · exact hh
  · exact hh.neg

lemma sum_signed : (a.realize r).value = ∑ i, ∫ x in r.U i, a.signed r i x := by
  apply Finset.sum_congr rfl
  intro k _
  change (if (r.mark k).2 then -∫ x in r.U k, (a.realize r).integrand k x
    else ∫ x in r.U k, (a.realize r).integrand k x) = _
  unfold signed
  cases (r.mark k).2 <;> simp [integral_neg]

lemma split_signed : (∫ x in r.U i, a.signed r i x) =
    ∑ j, ∫ x in r.overlap s i j, a.signed r i x := by
  rw [setIntegral_congr_set (r.overlap_ae s i)]
  exact integral_iUnion_fintype (fun k => (r.overlap_open s i k).measurableSet)
    (r.overlap_disjoint s i) (fun k => (a.integrable_signed r i).mono_set inter_subset_left)


lemma integrand_transfer {x : Point d} (hx : x ∈ r.overlap s i j) :
    (a.realize r).integrand i x =
      (fderiv ℝ (r.transition s i j) x).det •
        (a.realize s).integrand j (r.transition s i j x) := by
  have he : ((a.realize r).chart i).param =ᶠ[𝓝 x]
      ((a.realize s).chart j).param ∘ r.transition s i j := by
    filter_upwards [(r.overlap_open s i j).mem_nhds hx] with y hy
    exact (r.transition_inv s i j hy).symm
  have hp := fun ω => pullback_change _ _ ω hx.1 (r.inside s i j hx) (r.derivative s i j hx) he
  let c := (a.realize r).chart i
  let e := (a.realize s).chart j
  let y := r.transition s i j x
  change ((pullback c a.first x : ℂ) + Complex.I * (pullback c a.second x : ℂ)) *
    Complex.exp (-exponent a.a a.b (r.inv i x)) =
    (fderiv ℝ (r.transition s i j) x).det •
      (((pullback e a.first y : ℂ) + Complex.I * (pullback e a.second y : ℂ)) *
        Complex.exp (-exponent a.a a.b (s.inv j y)))
  unfold c e y
  rw [hp a.first,hp a.second,r.transition_inv s i j hx,Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_mul]
  ring

lemma signed_transfer {x : Point d} (hx : x ∈ r.overlap s i j) :
    a.signed r i x = |(fderiv ℝ (r.transition s i j) x).det| •
      a.signed s j (r.transition s i j x) := by
  have ho := r.orientation s i j hx
  unfold signed
  rw [a.integrand_transfer r s i j hx]
  cases hr : (r.mark i).2 <;> cases hs : (s.mark j).2 <;>
    simp [hr,hs] at ho <;> simp [abs_of_pos,abs_of_neg,ho]

lemma transfer : (∫ x in r.overlap s i j, a.signed r i x) =
    ∫ y in s.overlap r j i, a.signed s j y := by
  have h := r.transition_bij s i j
  have hm := (r.overlap_open s i j).measurableSet
  have hd : ∀ x ∈ r.overlap s i j, HasFDerivWithinAt (r.transition s i j)
      (fderiv ℝ (r.transition s i j) x) (r.overlap s i j) x :=
    fun _ hx => (r.derivative s i j hx).hasFDerivAt.hasFDerivWithinAt
  rw [← h.image_eq,integral_image_eq_integral_abs_det_fderiv_smul volume hm hd h.injOn]
  exact setIntegral_congr_fun hm fun _ hx => a.signed_transfer r s i j hx

theorem independent : (a.realize r).value = (a.realize s).value := by
  rw [a.sum_signed,a.sum_signed]
  simp_rw [a.split_signed r s]
  simp_rw [a.split_signed s r]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => a.transfer r s i j

theorem realize_value : (a.realize r).value = a.value :=
  a.independent r a.partition

end Input

/-! ## The exact exceptional set

For each projection the image of the omitted set is null. The portion
outside the signed loci is null by the semialgebraic dimension assumption.
Inside the loci this follows by applying differentiable maps to the null
sets in the local parameter spaces and extracting a countable subcover.
-/
namespace Partition

variable {q : Locus d n} (r : Partition q m)

lemma outside_null (q : Locus d n) (k : Axes d n) :
    volume (proj k '' (q.G \ ⋃ i, q.D i)) = 0 := by
  let D : SAMap (Point n) Prop := ⟨fun z => z ∈ q.G \ ⋃ i, q.D i,
    q.saG.and (by simp only [mem_iUnion]; exact (SA.exists_finite q.saD).not)⟩
  have hs : SA ∅ (fun x => x ∈ proj k '' (q.G \ ⋃ i, q.D i)) := by
    change SA ∅ (fun x => ∃ z, D z ∧ proj k z = x)
    sadef
  have he : interior (proj k '' (q.G \ ⋃ i, q.D i)) = ∅ := q.small k
  have hh := Regular.boundary hs
  rw [he] at hh
  exact measure_mono_null subset_closure ((measure_congr hh).trans measure_empty)

lemma projected_local_null (k : Axes d n) {i : Mark d n} {z : Point n}
    (e : Graph q.G (q.D i) i.1 z) :
    volume (proj k '' (e.W ∩ (q.G \ ⋃ j, r.O j))) = 0 := by
  let N := {x ∈ e.V | e.sectionMap x ∈ e.W ∧ e.sectionMap x ∉ ⋃ j, r.O j}
  have hn : volume N = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp (r.local_ae e))
    exact fun _ hx h => hx.2.2 (h hx.1 hx.2.1)
  have hc : ContDiff ℝ 1 (proj k) := contDiff_pi.mpr fun j => contDiff_apply ℝ (fun _ => ℝ) (k j)
  have hd : DifferentiableOn ℝ (proj k ∘ e.sectionMap) N :=
    (hc.comp_contDiffOn e.smooth).differentiableOn one_ne_zero |>.mono (fun _ hx => hx.1)
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hn)
  rintro _ ⟨w,⟨hw,hG,hout⟩,rfl⟩
  obtain ⟨hx,he⟩ := e.recover w hG hw
  refine ⟨proj i.1 w,⟨hx,?_,?_⟩,?_⟩
  · rwa [he]
  · rwa [he]
  · exact congrArg (proj k) he

theorem omitted_null (k : Axes d n) :
    volume (proj k '' (q.G \ ⋃ j, r.O j)) = 0 := by
  let D := ⋃ i, q.D i
  have local_result (z : D) : ∃ W : Set (Point n), IsOpen W ∧ z.val ∈ W ∧
      volume (proj k '' (W ∩ (q.G \ ⋃ j, r.O j))) = 0 := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp z.property
    obtain ⟨e⟩ := q.graph i z.val hi
    exact ⟨e.W,e.openW,e.memW,r.projected_local_null k e⟩
  choose W hW hw hn using local_result
  have hu : D ⊆ ⋃ z, W z := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hw _⟩
  obtain ⟨T,ht,hcov⟩ := (HereditarilyLindelofSpace.isLindelof D).elim_countable_subcover W hW hu
  have hz : volume (⋃ z ∈ T, proj k '' (W z ∩ (q.G \ ⋃ j, r.O j))) = 0 :=
    (measure_biUnion_null_iff ht).mpr (fun z _ => hn z)
  apply measure_mono_null _ (measure_union_null (outside_null q k) hz)
  rintro _ ⟨w,hw',rfl⟩
  by_cases h : w ∈ D
  · obtain ⟨z,hz',hW'⟩ := mem_iUnion₂.mp (hcov h)
    exact Or.inr (mem_iUnion₂.mpr ⟨z,hz',w,⟨hW',hw'⟩,rfl⟩)
  · exact Or.inl ⟨w,⟨hw'.1,h⟩,rfl⟩

theorem omitted_small : LowerDim d (q.G \ ⋃ j, r.O j) := by
  intro k
  by_contra hn
  have hpos := isOpen_interior.measure_pos volume (Set.nonempty_iff_ne_empty.mpr hn)
  exact hpos.ne' (measure_mono_null interior_subset (r.omitted_null k))

end Partition

theorem Input.exact_coverage (a : Input d n) :
    LowerDim d (a.G \ ⋃ i, (a.presentation.patch i).image) := by
  change LowerDim d (a.G \ ⋃ i, (a.partition.patch i).image)
  simp only [Partition.image]
  exact a.partition.omitted_small


/-! ## Changes of signed projection loci

Two systems of signed coordinate projections on the same oriented locus
can be used together if their transition determinants have the prescribed
signs. Enlarge both to their union. Each existing partition remains a
partition of the union, with precisely the same integral.
-/
namespace Input

variable {a b : Input d n}

/-- Agreement of the ambient integral data. -/
structure SameData (a b : Input d n) : Prop where
  domain : a.G = b.G
  first : a.first = b.first
  second : a.second = b.second
  damping : a.a = b.a
  phase : a.b = b.b

/-- Compatibility is expressed on the union of the signed coordinate
loci. Only coordinate derivatives, not any integral values, are compared. -/
def Compatible (a b : Input d n) :=
  ∀ i j z, z ∈ a.D i ∪ b.D i → z ∈ a.D j ∪ b.D j →
    ∀ e : Graph a.G (a.D i ∪ b.D i) i.1 z,
    let J := (fderiv ℝ (proj j.1 ∘ e.sectionMap) (proj i.1 z)).det
    if i.2 = j.2 then 0 < J else J < 0

def combine (h : SameData a b) (ho : Compatible a b) : Input d n where
  G := a.G
  saG := a.saG
  closedG := a.closedG
  D := fun i => a.D i ∪ b.D i
  saD := fun i => (a.saD i).or (b.saD i)
  inside := fun i => union_subset (a.inside i) ((b.inside i).trans h.domain.ge)
  graph := by
    intro i z hz
    rcases hz with ha|hb
    · obtain ⟨e⟩ := a.graph i z ha
      exact ⟨⟨e.W,e.openW,e.memW,e.V,e.openV,e.sectionMap,e.smooth,
        fun x hx => ⟨Or.inl (e.section_on x hx).1,(e.section_on x hx).2⟩,e.recover⟩⟩
    · obtain ⟨e⟩ := b.graph i z hb
      exact ⟨⟨e.W,e.openW,e.memW,e.V,e.openV,e.sectionMap,e.smooth,
        fun x hx => ⟨Or.inr (e.section_on x hx).1,(e.section_on x hx).2⟩,
        fun y hy => e.recover y (h.domain ▸ hy)⟩⟩
  compatible := ho
  small := by
    intro k
    apply Set.eq_empty_of_subset_empty
    rw [← a.small k]
    exact interior_mono (image_mono (sdiff_subset_sdiff Subset.rfl (iUnion_mono fun _ =>
      subset_union_left)))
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

def transport (sub : ∀ i, a.D i ⊆ b.D i) (cover : (⋃ i, b.D i) ⊆ ⋃ i, a.D i)
    (r : Partition a.toLocus m) : Partition b.toLocus m where
  mark := r.mark
  S := r.S
  sa := r.sa
  sub := fun i => (r.sub i).trans (sub _)
  inj := r.inj
  disjoint := r.disjoint
  cover := cover.trans r.cover

lemma value_of_extension (h : SameData a b) (sub : ∀ i, a.D i ⊆ b.D i)
    (cover : (⋃ i, b.D i) ⊆ ⋃ i, a.D i) : a.value = b.value := by
  let r := a.partition
  let s := transport (a := a) (b := b) sub cover r
  rw [← b.realize_value s]
  change (a.realize r).value = _
  suffices (a.realize r) = (b.realize s) by rw [this]
  unfold s r
  generalize a.partition = p
  rcases a with ⟨⟨G,saG,cG,D,saD,inside,graph,compatible,small⟩,ω,η,u,v,hω,hη,hu,hv,hp,hs⟩
  rcases b with ⟨⟨G',saG',cG',D',saD',inside',graph',compatible',small'⟩,ω',η',u',v',hω',hη',hu',hv',hp',hs'⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  dsimp only at h₁ h₂ h₃ h₄ h₅
  subst G' ω' η' u' v'
  rfl

theorem same_orientation (h : SameData a b) (ho : Compatible a b)
    (active : (⋃ i, a.D i) = ⋃ i, b.D i) : a.value = b.value := by
  let c := combine h ho
  have hc : (⋃ i, c.D i) ⊆ ⋃ i, a.D i := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rcases hi with h₁|h₂
    · exact mem_iUnion.mpr ⟨i,h₁⟩
    · rw [active]
      exact mem_iUnion.mpr ⟨i,h₂⟩
  have ha : SameData a c := ⟨rfl,rfl,rfl,rfl,rfl⟩
  have hb : SameData b c :=
    ⟨h.domain.symm,h.first.symm,h.second.symm,h.damping.symm,h.phase.symm⟩
  exact (value_of_extension ha (fun _ => subset_union_left) hc).trans
    (value_of_extension hb (fun _ => subset_union_right) (hc.trans active.le)).symm


/-! ## Equivalence of pseudo-orientations on different open loci

Extend a partition to a larger set of marked points by using extra
sheets only over the old exceptional set. Its projected measure is zero,
so every extra open parameter domain is empty.
-/

def extendPartition (sub : ∀ i, a.D i ⊆ b.D i)
    (r : Partition a.toLocus m) (s : Partition b.toLocus l) : Partition b.toLocus (m+l) where
  mark := Fin.append r.mark s.mark
  S := Fin.append r.S (fun j => s.S j \ ⋃ k, a.D k)
  sa := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact r.sa j
    · simp only [Fin.append_right]
      exact (s.sa j).and (by simp only [mem_iUnion]; exact (SA.exists_finite a.saD).not)
  sub := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact (r.sub j).trans (sub _)
    · simp only [Fin.append_right]
      exact sdiff_subset.trans (s.sub j)
  inj := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact r.inj j
    · simp only [Fin.append_right]
      exact (s.inj j).mono sdiff_subset
  disjoint := by
    have hc (i : Fin m) (j : Fin l) : Disjoint (r.S i) (s.S j \ ⋃ k, a.D k) := by
      apply Set.disjoint_left.mpr
      exact fun _ hx hy => hy.2 (mem_iUnion.mpr ⟨_,r.sub i hx⟩)
    intro i j
    refine Fin.addCases (fun u => ?_) (fun u => ?_) i <;>
      refine Fin.addCases (fun v => ?_) (fun v => ?_) j <;>
      simp only [Fin.append_left,Fin.append_right]
    · exact fun h => r.disjoint (fun e => h (congrArg (Fin.castAdd l) e))
    · exact fun _ => hc u v
    · exact fun _ => (hc v u).symm
    · intro h
      exact (s.disjoint (fun e : u = v => h (congrArg (Fin.natAdd m) e))).mono
        sdiff_subset sdiff_subset
  cover := by
    intro z hz
    by_cases h : z ∈ ⋃ i, a.D i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (r.cover h)
      exact mem_iUnion.mpr ⟨Fin.castAdd l i,by rw [Fin.append_left]; exact hi⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp (s.cover hz)
      exact mem_iUnion.mpr ⟨Fin.natAdd m j,by rw [Fin.append_right]; exact ⟨hj,h⟩⟩

private lemma charts_eq {c e : Chart d n} (hu : c.U = e.U)
    (hg : c.G = e.G) (hp : c.param.toFun = e.param.toFun) : c = e := by
  rcases c with ⟨U,_,_,G,_,_,⟨f,_⟩,_,_,_,_,_⟩
  rcases e with ⟨V,_,_,H,_,_,⟨g,_⟩,_,_,_,_,_⟩
  dsimp only at hu hg hp
  subst V H g
  rfl

lemma equal_piece (h : SameData a b) (r : Partition a.toLocus m) (s : Partition b.toLocus l)
    (i : Fin m) (j : Fin l) (hk : r.mark i = s.mark j) (hs : r.S i = s.S j) :
    (∫ x in r.U i, a.signed r i x) = ∫ x in s.U j, b.signed s j x := by
  have ho : r.O i = s.O j := by unfold Partition.O; rw [hs,h.domain]
  have hu : r.U i = s.U j := by unfold Partition.U; rw [hk,ho]
  have hp : r.inv i = s.inv j := by
    funext x
    unfold Partition.inv
    rw [hu,hk,ho]
  have hc : (a.realize r).chart i = (b.realize s).chart j := by
    apply charts_eq hu _ hp
    change closure (r.patch i).image = closure (s.patch j).image
    rw [r.image,s.image,ho]
  rw [hu]
  apply setIntegral_congr_fun (s.openU j).measurableSet
  intro x _
  have hx : (a.realize r).integrand i x = (b.realize s).integrand j x := by
    unfold Integral.integrand
    rw [hc]
    change ((pullback _ a.first x : ℂ) + Complex.I * (pullback _ a.second x : ℂ)) *
      Complex.exp (-exponent a.a a.b (r.inv i x)) =
      ((pullback _ b.first x : ℂ) + Complex.I * (pullback _ b.second x : ℂ)) *
      Complex.exp (-exponent b.a b.b (s.inv j x))
    rw [h.first,h.second,h.damping,h.phase,hp]
  unfold signed
  rw [hk,hx]

lemma exceptional_empty (h : SameData a b) (s : Partition b.toLocus l) (j : Fin l)
    (hmiss : ∀ z ∈ s.S j, z ∉ ⋃ i, a.D i) : s.U j = ∅ := by
  by_contra hn
  have hv := (s.openU j).measure_pos volume (Set.nonempty_iff_ne_empty.mpr hn)
  apply hv.ne'
  apply measure_mono_null _ (Partition.outside_null a.toLocus (s.mark j).1)
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,⟨h.domain.ge hz.1,hmiss z (s.subO j hz)⟩,rfl⟩

lemma value_of_larger_locus (h : SameData a b) (sub : ∀ k, a.D k ⊆ b.D k) :
    a.value = b.value := by
  let r := a.partition
  let s := b.partition
  let t := extendPartition (a := a) (b := b) sub r s
  rw [← a.realize_value r,← b.realize_value t,a.sum_signed,b.sum_signed,Fin.sum_univ_add]
  have hzero (j : Fin b.count) : t.U (Fin.natAdd a.count j) = ∅ := by
    apply exceptional_empty h
    intro z hz
    change z ∈ Fin.append r.S (fun i => s.S i \ ⋃ k, a.D k) (Fin.natAdd a.count j) at hz
    rw [Fin.append_right] at hz
    exact hz.2
  simp_rw [hzero,setIntegral_empty,Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  exact equal_piece h r t i (Fin.castAdd b.count i)
    (Fin.append_left r.mark s.mark i).symm
    (Fin.append_left r.S (fun j => s.S j \ ⋃ k, a.D k) i).symm

/-- Only compatibility of the signs on overlaps is required. The domains
of definition of the two systems of orientation marks may differ. -/
theorem equivalent_orientation (h : SameData a b) (ho : Compatible a b) :
    a.value = b.value := by
  let c := combine h ho
  have ha : SameData a c := ⟨rfl,rfl,rfl,rfl,rfl⟩
  have hb : SameData b c :=
    ⟨h.domain.symm,h.first.symm,h.second.symm,h.damping.symm,h.phase.symm⟩
  exact (value_of_larger_locus ha (fun _ => subset_union_left)).trans
    (value_of_larger_locus hb (fun _ => subset_union_right)).symm

end Input
end PrimePeriods.UP.CHH.Local
#print axioms PrimePeriods.UP.CHH.Local.Input.independent
#print axioms PrimePeriods.UP.CHH.Local.Input.realize_value
#print axioms PrimePeriods.UP.CHH.Local.Input.exact_coverage
#print axioms PrimePeriods.UP.CHH.Local.Input.same_orientation
#print axioms PrimePeriods.UP.CHH.Local.Input.equivalent_orientation
