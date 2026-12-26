module

public import LocalCHH

@[expose] public section

/-!
The local graph criterion only needs ordinary continuously differentiable
sections. Restricting the ambient neighborhood to a rational box recovers
the graph of a semialgebraic section directly from the ambient set.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.UP.CHH.Local
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Charted Grid Filter
open scoped Classical Topology
variable {d n : ℕ}

/-- An ambient open semialgebraic neighborhood with no real parameters. -/
theorem rational_box {W : Set (Point n)} (hW : IsOpen W) {z : Point n} (hz : z ∈ W) :
    ∃ B : Set (Point n), IsOpen B ∧ z ∈ B ∧ B ⊆ W ∧ SA ∅ (fun y => y ∈ B) := by
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hW z hz
  choose a ha h₁ using fun i => exists_rat_btwn (sub_lt_self (z i) hr)
  choose b h₂ hb using fun i => exists_rat_btwn (lt_add_of_pos_right (z i) hr)
  let B : Set (Point n) := {y | ∀ i, (a i : ℝ) < y i ∧ y i < (b i : ℝ)}
  refine ⟨B,?_,fun i => ⟨h₁ i,h₂ i⟩,?_,?_⟩
  · rw [show B = ⋂ i, (fun y : Point n => y i) ⁻¹' Ioo (a i : ℝ) (b i : ℝ) by
      ext y; simp [B]]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  · intro y hy
    apply hB
    rw [Metric.mem_ball,dist_pi_lt_iff hr]
    intro i
    rw [Real.dist_eq,abs_lt]
    obtain ⟨h₃,h₄⟩ := hy i
    constructor <;> linarith [ha i,hb i]
  · change SA ∅ (fun y : Point n => ∀ i, (a i : ℝ) < y i ∧ y i < (b i : ℝ))
    sadef

/-- A local coordinate section without any definability assumption. -/
structure SmoothGraph (G D : Set (Point n)) (k : Axes d n) (z : Point n) where
  W : Set (Point n)
  openW : IsOpen W
  memW : z ∈ W
  V : Set (Point d)
  openV : IsOpen V
  sectionMap : Point d → Point n
  smooth : ContDiffOn ℝ 1 sectionMap V
  section_on : ∀ x ∈ V, sectionMap x ∈ D ∧ proj k (sectionMap x) = x
  recover : ∀ y ∈ G, y ∈ W → proj k y ∈ V ∧ sectionMap (proj k y) = y

variable {G D : Set (Point n)} {k : Axes d n} {z : Point n}

def Graph.forget (e : Graph G D k z) : SmoothGraph G D k z :=
  ⟨e.W,e.openW,e.memW,e.V,e.openV,e.sectionMap,e.smooth,e.section_on,e.recover⟩

namespace SmoothGraph

/-- The extension is zero off the projected piece. On the piece the graph
is cut out by membership in the ambient set and the projection equation. -/
theorem refine_graph (e : SmoothGraph G D k z) (saG : SA ∅ (fun y => y ∈ G))
    (hD : D ⊆ G) :
    ∃ f : Graph G D k z, f.W ⊆ e.W ∧ f.V ⊆ e.V ∧ EqOn f.sectionMap e.sectionMap f.V := by
  obtain ⟨B,ho,hz,hB,saB⟩ := rational_box e.openW e.memW
  let U := e.V ∩ e.sectionMap ⁻¹' B
  have openU : IsOpen U := e.smooth.continuousOn.isOpen_inter_preimage e.openV ho
  have hU (x : Point d) : x ∈ U ↔ ∃ y ∈ G ∩ B, proj k y = x := by
    constructor
    · rintro ⟨hx,h⟩
      obtain ⟨hd,hp⟩ := e.section_on x hx
      exact ⟨_,⟨hD hd,h⟩,hp⟩
    · rintro ⟨y,⟨hy,hb⟩,rfl⟩
      obtain ⟨hv,he⟩ := e.recover y hy (hB hb)
      exact ⟨hv,show e.sectionMap (proj k y) ∈ B from he.symm ▸ hb⟩
  let S : SAMap (Point n) Prop := ⟨fun y => y ∈ G ∩ B,saG.and saB⟩
  have saU : SA ∅ (fun x => x ∈ U) := by
    simp_rw [hU]
    change SA ∅ (fun x => ∃ y, S y ∧ proj k y = x)
    sadef
  let A : SAMap (Point d) Prop := ⟨_,saU⟩
  let g (x : Point d) := if x ∈ U then e.sectionMap x else 0
  have hg : EqOn g e.sectionMap U := fun _ h => ite_eq_left h
  have hs : SA ∅ g := by
    apply SA.of_iff (p := fun x y => (S y ∧ proj k y = x) ∨ (¬A x ∧ y = 0)) (by sadef)
    intro x y
    constructor
    · intro he
      subst y
      by_cases h : x ∈ U
      · rw [hg h]
        obtain ⟨hd,hp⟩ := e.section_on x h.1
        exact Or.inl ⟨⟨hD hd,h.2⟩,hp⟩
      · exact Or.inr ⟨h,ite_eq_right h⟩
    · rintro (⟨⟨hy,hb⟩,rfl⟩ | ⟨hn,rfl⟩)
      · exact (hg ((hU _).mpr ⟨_,⟨hy,hb⟩,rfl⟩)).trans (e.recover _ hy (hB hb)).2
      · exact ite_eq_right hn
  refine ⟨⟨B,ho,hz,U,openU,⟨g,hs⟩,?_,?_,?_⟩,hB,inter_subset_left,hg⟩
  · exact (e.smooth.mono (show U ⊆ e.V from inter_subset_left)).congr hg
  · intro x hx
    change g x ∈ D ∧ proj k (g x) = x
    rw [hg hx]
    exact e.section_on _ hx.1
  · intro y hy hb
    have hu := (hU _).mpr ⟨_,⟨hy,hb⟩,rfl⟩
    exact ⟨hu,(hg hu).trans (e.recover y hy (hB hb)).2⟩

/-- Sections over the same coordinates agree near the base point. -/
theorem germ (e f : SmoothGraph G D k z) (hD : D ⊆ G) (hz : z ∈ G) :
    e.sectionMap =ᶠ[𝓝 (proj k z)] f.sectionMap := by
  obtain ⟨hv,he⟩ := f.recover z hz f.memW
  have hc := (f.smooth.contDiffAt (f.openV.mem_nhds hv)).continuousAt
  have hw := hc.preimage_mem_nhds (e.openW.mem_nhds (he.symm ▸ e.memW))
  filter_upwards [f.openV.mem_nhds hv,hw] with x hx hx'
  obtain ⟨hd,hp⟩ := f.section_on x hx
  have he' := (e.recover _ (hD hd) hx').2
  rwa [hp] at he'

end SmoothGraph

/-- All minors of a pulled-back differential form acquire the same
determinant under a local change of parameters. -/
theorem pullback_change (a b : Charted.Chart d n) (ω : Charted.Form d n)
    {x : Point d} {g : Point d → Point d} (hx : x ∈ a.U) (hy : g x ∈ b.U)
    (hg : DifferentiableAt ℝ g x) (he : a.param =ᶠ[𝓝 x] b.param ∘ g) :
    Charted.pullback a ω x = Charted.pullback b ω (g x) * (fderiv ℝ g x).det := by
  have hm (l : Fin d → Fin n) : a.minor l x = b.minor l (g x) * (fderiv ℝ g x).det := by
    have hc : a.coords l =ᶠ[𝓝 x] b.coords l ∘ g := by
      filter_upwards [he] with y h
      exact congrArg (fun z : Point n => fun i => z (l i)) h
    rw [← a.det l hx,← b.det l hy,hc.fderiv_eq,
      fderiv_comp x ((b.cd l hy).differentiableAt one_ne_zero) hg]
    exact LinearMap.det_comp _ _
  have hp : a.param x = b.param (g x) := he.eq_of_nhds
  induction ω with
  | nil => simp [pullback]
  | cons w ω ih =>
    change w.coeff (a.param x) * a.minor w.k x + pullback a ω x =
      (w.coeff (b.param (g x)) * b.minor w.k (g x) + pullback b ω (g x)) * (fderiv ℝ g x).det
    rw [hm,hp,ih,add_mul,mul_assoc]

/-- For each marked point the determinant condition is checked on a
single ordinary C¹ section. Other local sections have the same germ. -/
structure SmoothLocus (d n : ℕ) where
  G : Set (Point n)
  saG : SA ∅ (fun z => z ∈ G)
  closedG : IsClosed G
  D : Mark d n → Set (Point n)
  saD : ∀ i, SA ∅ (fun z => z ∈ D i)
  inside : ∀ i, D i ⊆ G
  regular : ∀ i z, z ∈ D i → ∃ e : SmoothGraph G (D i) i.1 z,
    ∀ j, z ∈ D j →
    let J := (fderiv ℝ (proj j.1 ∘ e.sectionMap) (proj i.1 z)).det
    if i.2 = j.2 then 0 < J else J < 0
  small : LowerDim d (G \ ⋃ i, D i)

def SmoothLocus.toLocus (q : SmoothLocus d n) : Locus d n where
  G := q.G
  saG := q.saG
  closedG := q.closedG
  D := q.D
  saD := q.saD
  inside := q.inside
  graph := by
    intro i z hz
    obtain ⟨e,_⟩ := q.regular i z hz
    obtain ⟨f,_⟩ := e.refine_graph q.saG (q.inside i)
    exact ⟨f⟩
  compatible := by
    intro i j z hi hj f
    obtain ⟨e,he⟩ := q.regular i z hi
    have hg := e.germ f.forget (q.inside i) (q.inside i hi)
    have hp : proj j.1 ∘ e.sectionMap =ᶠ[𝓝 (proj i.1 z)] proj j.1 ∘ f.sectionMap := by
      filter_upwards [hg] with x hx
      exact congrArg (proj j.1) hx
    dsimp only
    rw [← hp.fderiv_eq]
    exact he j hj
  small := q.small

def Locus.forget (q : Locus d n) : SmoothLocus d n where
  G := q.G
  saG := q.saG
  closedG := q.closedG
  D := q.D
  saD := q.saD
  inside := q.inside
  regular := by
    intro i z hi
    obtain ⟨e⟩ := q.graph i z hi
    exact ⟨e.forget,fun j hj => q.compatible i j z hi hj e⟩
  small := q.small

/-- The oriented locus data agree exactly, since the local chart
existence and compatibility fields are propositions. -/
def smoothLocusEquiv (d n : ℕ) : SmoothLocus d n ≃ Locus d n where
  toFun := SmoothLocus.toLocus
  invFun := Locus.forget
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Local integral data with no prior definability of the sections. -/
structure SmoothInput (d n : ℕ) extends SmoothLocus d n where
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

def SmoothInput.toInput (q : SmoothInput d n) : Input d n :=
  ⟨q.toSmoothLocus.toLocus,q.first,q.second,q.a,q.b,q.firstRegular,q.secondRegular,
    q.realRegular,q.imagRegular,q.proper,q.strip⟩

def Input.forget (q : Input d n) : SmoothInput d n :=
  ⟨q.toLocus.forget,q.first,q.second,q.a,q.b,q.firstRegular,q.secondRegular,
    q.realRegular,q.imagRegular,q.proper,q.strip⟩

def smoothInputEquiv (d n : ℕ) : SmoothInput d n ≃ Input d n where
  toFun := SmoothInput.toInput
  invFun := Input.forget
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

namespace SmoothInput

variable (q : SmoothInput d n)

def value : ℂ := q.toInput.value

@[simp] theorem value_forget (a : Input d n) : a.forget.value = a.value := rfl

theorem value_mem : q.value ∈ CHH.Values := q.toInput.value_mem

theorem parts : q.value.re ∈ PeriodClass .bounded ∧ q.value.im ∈ PeriodClass .bounded :=
  q.toInput.parts

theorem coverage :
    (⋃ k, q.D k) ⊆ closure (⋃ i, (q.toInput.presentation.patch i).image) :=
  q.toInput.coverage

end SmoothInput

def SmoothValues : Set ℂ := {z | ∃ d n, ∃ q : SmoothInput d n, q.value = z}

theorem smoothValues_eq : SmoothValues = Values := by
  ext z
  constructor
  · rintro ⟨d,n,q,rfl⟩
    exact ⟨d,n,q.toInput,rfl⟩
  · rintro ⟨d,n,q,rfl⟩
    exact ⟨d,n,q.forget,rfl⟩

theorem smoothValues_iff (z : ℂ) :
    z ∈ SmoothValues ↔ z.re ∈ PeriodClass .bounded ∧ z.im ∈ PeriodClass .bounded := by
  rw [smoothValues_eq,values_iff]

end PrimePeriods.UP.CHH.Local
#print axioms PrimePeriods.UP.CHH.Local.SmoothGraph.refine_graph
#print axioms PrimePeriods.UP.CHH.Local.pullback_change
#print axioms PrimePeriods.UP.CHH.Local.smoothInputEquiv
#print axioms PrimePeriods.UP.CHH.Local.SmoothInput.parts
#print axioms PrimePeriods.UP.CHH.Local.smoothValues_iff
