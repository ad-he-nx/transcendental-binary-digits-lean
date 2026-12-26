module

public import FullOrdinary
public import FullEnvelope
public import NaiveComplex
public import PeriodDigits

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace BinaryPeriods
open PrimePeriods PrimePeriods.UP PrimePeriods.UP.CHH
open OAI.NumberTheory.Transcendence.Geo Set MeasureTheory
open scoped Classical
variable {d n m : ℕ}

/-- An ordinary period has a rational integral for each component. -/
def ordinary (z : ℂ) : Prop := KZ.Integral z.re ∧ KZ.Integral z.im

/-- A choice of d coordinate axes with a sign for the orientation. -/
abbrev Mark (d n : ℕ) := (Fin d → Fin n) × Bool

/-- Projection to a chosen list of coordinates. -/
def project (k : Fin d → Fin n) (z : Point n) : Point d := fun j => z (k j)

/-- Near z the support G is a continuously differentiable graph over the chosen axes. -/
structure Sheet (G D : Set (Point n)) (k : Fin d → Fin n) (z : Point n) where
  W : Set (Point n)
  openW : IsOpen W
  memW : z ∈ W
  V : Set (Point d)
  openV : IsOpen V
  sectionMap : Point d → Point n
  smooth : ContDiffOn ℝ 1 sectionMap V
  section_on : ∀ x ∈ V, sectionMap x ∈ D ∧ project k (sectionMap x) = x
  recover : ∀ y ∈ G, y ∈ W → project k y ∈ V ∧ sectionMap (project k y) = y

/-- A closed semialgebraic support with compatible signed coordinate charts
off a lower-dimensional set. The proper exponent and the coefficients of
the form are locally regular. The last fields partition the marked locus
into finitely many disjoint pieces with injective coordinate projections. -/
structure Presentation (d n m : ℕ) where
  G : Set (Point n)
  saG : SA ∅ (fun z => z ∈ G)
  closedG : IsClosed G
  D : Mark d n → Set (Point n)
  saD : ∀ i, SA ∅ (fun z => z ∈ D i)
  inside : ∀ i, D i ⊆ G
  regular : ∀ i z, z ∈ D i → ∃ e : Sheet G (D i) i.1 z,
    ∀ j, z ∈ D j →
    let J := (fderiv ℝ (project j.1 ∘ e.sectionMap) (project i.1 z)).det
    if i.2 = j.2 then 0 < J else J < 0
  small : LowerDim d (G \ ⋃ i, D i)
  f : Point n → ℂ
  ω : ComplexForm d n
  expRegular : LocallyComplexRegular G f
  formRegular : ∀ v ∈ ω, LocallyComplexRegular G v.coeff
  proper : IsProperMap (fun x : G => f x.val)
  strip : ∃ r s : ℝ, ∀ x ∈ G, r < (f x).re ∧ |(f x).im| < s
  mark : Fin m → Mark d n
  S : Fin m → Set (Point n)
  sa : ∀ i, SA ∅ (fun z => z ∈ S i)
  sub : ∀ i, S i ⊆ D (mark i)
  inj : ∀ i, InjOn (project (mark i).1) (S i)
  disjoint : Pairwise (fun i j => Disjoint (S i) (S j))
  cover : (⋃ k, D k) ⊆ ⋃ i, S i

namespace Presentation

variable (q : Presentation d n m) (i : Fin m)

/-- Interior of piece i relative to the support. -/
def piece := q.G \ closure (q.G \ q.S i)

/-- The domain of integration in the selected coordinates. -/
def domain := project (q.mark i).1 '' q.piece i

/-- The inverse projection on this piece, extended by zero. -/
def inverse (x : Point d) : Point n :=
  if x ∈ q.domain i then Function.invFunOn (project (q.mark i).1) (q.piece i) x else 0

/-- Pull back the form and multiply by the exponential of the negative exponent. -/
def density (x : Point d) : ℂ :=
  pullC q.ω (q.inverse i x)
    (fun k j => fderiv ℝ (q.inverse i) x (Pi.single j (1 : ℝ)) k) *
    Complex.exp (-q.f (q.inverse i x))

/-- The oriented sum of the chart integrals. -/
def value : ℂ :=
  ∑ j, if (q.mark j).2 then -(∫ x in q.domain j, q.density j x)
       else ∫ x in q.domain j, q.density j x

end Presentation

/-- A naive exponential period in real coordinates, with absolute convergence
on every piece and a bounded imaginary part of the exponent. -/
def exponential (z : ℂ) : Prop :=
  ∃ d n m, ∃ q : Presentation d n m,
    (∀ i, IntegrableOn (q.density i) (q.domain i)) ∧ q.value = z

/-- Forget the partition, retaining the smooth signed charts and the integrand. -/
def Presentation.naive (q : Presentation d n m) : CHH.Naive d n where
  G := q.G
  saG := q.saG
  closedG := q.closedG
  D := q.D
  saD := q.saD
  inside := q.inside
  regular := by
    intro i z hz
    obtain ⟨e, he⟩ := q.regular i z hz
    exact ⟨⟨e.W, e.openW, e.memW, e.V, e.openV, e.sectionMap, e.smooth,
      e.section_on, e.recover⟩, he⟩
  small := q.small
  f := q.f
  ω := q.ω
  expRegular := q.expRegular
  formRegular := q.formRegular
  proper := q.proper
  strip := q.strip

/-- Recover the given partition on the signed locus. -/
def Presentation.partition (q : Presentation d n m) : Local.Partition q.naive.locus m :=
  ⟨q.mark, q.S, q.sa, q.sub, q.inj, q.disjoint, q.cover⟩

/-- Attach any finite compatible partition to the naive data. -/
def attach (q : CHH.Naive d n) (p : Local.Partition q.locus m) : Presentation d n m where
  G := q.G
  saG := q.saG
  closedG := q.closedG
  D := q.D
  saD := q.saD
  inside := q.inside
  regular := by
    intro i z hz
    obtain ⟨e, he⟩ := q.regular i z hz
    exact ⟨⟨e.W, e.openW, e.memW, e.V, e.openV, e.sectionMap, e.smooth,
      e.section_on, e.recover⟩, he⟩
  small := q.small
  f := q.f
  ω := q.ω
  expRegular := q.expRegular
  formRegular := q.formRegular
  proper := q.proper
  strip := q.strip
  mark := p.mark
  S := p.S
  sa := p.sa
  sub := p.sub
  inj := p.inj
  disjoint := p.disjoint
  cover := p.cover

/-- The integral is independent of the partition. All pieces are integrable. -/
theorem exponential_iff (z : ℂ) : exponential z ↔ z ∈ CHH.Values := by
  rw [← CHH.naive_eq]
  constructor
  · rintro ⟨d,n,m,q,_,rfl⟩
    refine ⟨d,n,q.naive,?_⟩
    exact q.naive.independent
      (Classical.choice (Local.finite_partition q.naive.locus).choose_spec) q.partition
  · rintro ⟨d,n,q,rfl⟩
    obtain ⟨m,⟨p⟩⟩ := Local.finite_partition q.locus
    refine ⟨d,n,m,attach q p,fun i => q.convergence p i,?_⟩
    exact q.independent p (Classical.choice (Local.finite_partition q.locus).choose_spec)

end BinaryPeriods
end

/-! ## Statements for comparison -/

namespace BinaryPeriods
open PrimePeriods PrimePeriods.UP
open OAI.NumberTheory.Transcendence.Geo Set MeasureTheory Filter
open scoped Topology

/-- False selects ordinary periods and true selects the bounded-phase exponential class. -/
def belongs (e : Bool) (z : ℂ) : Prop := if e then exponential z else ordinary z

theorem belongs_iff (e : Bool) (z : ℂ) : belongs e z ↔ member e z := by
  cases e
  · exact Iff.rfl
  · exact exponential_iff z

/-- Theorem 1 (1). Both moments use one compact body of unit volume. -/
theorem ordinary_moments (z : ℂ) :
    ordinary z ↔
      ∃ d : ℕ, 1 ≤ d ∧ ∃ S : Set (Point (d+2)), S ⊆ FullOrdinary.Q (d+2) ∧
        SA ∅ (fun x => x ∈ S) ∧ IsCompact S ∧ S = closure (interior S) ∧
        (interior S).Nonempty ∧ volume S = 1 ∧
        (∫ x in S, (x (Fin.last d).castSucc : ℂ) + Complex.I * (x (Fin.last (d+1)) : ℂ)) = z :=
  fullOrdinary_box_fixed_iff z

open Full Full.Envelope

/-- Theorem 1 (2). The kernel is fixed and only the dimension and set vary. -/
theorem exponential_kernel (z : ℂ) :
    exponential z ↔ ∃ d : ℕ, ∃ G : Set (Point (d+3)), SA ∅ (fun x => x ∈ G) ∧
      G ⊆ H d ∧ IsClosed G ∧ (interior G).Nonempty ∧ G = closure (interior G) ∧
      IsProperMap (fun x : G => phase x.val) ∧
      (∃ r t : ℝ, ∀ x ∈ G, r < (phase x).re ∧ |(phase x).im| < t) ∧
      IntegrableOn kernel G ∧ (∫ x in G, kernel x) = z :=
  (exponential_iff z).trans (Full.Envelope.full_dimension z)

/-- Proposition 5. Each component is a finite sum of block integrals. -/
theorem block_integrals (e : Bool) (z : ℂ) :
    belongs e z ↔ (∃ l : List Block, mass e l = z.re) ∧ (∃ k : List Block, mass e k = z.im) :=
  (belongs_iff e z).trans ((member_iff e z).trans
    (and_congr (finite_formula e z.re) (finite_formula e z.im)))

/-- Lemma 6. The error constant and the starting level may depend on the block list. -/
theorem grid_rate (e : Bool) (l : List Block) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      |(sampleQ e l n : ℝ) - mass e l| ≤ K / (2 : ℝ)^(2*n) :=
  sample_error e l

/-- Equation (10). A limit of two rational grid sums characterizes membership. -/
theorem rational_grids (e : Bool) (z : ℂ) :
    belongs e z ↔ ∃ l k : List Block, Tendsto (fun n =>
      (sampleQ e l n : ℂ) + (sampleQ e k n : ℂ) * Complex.I) atTop (𝓝 z) :=
  (belongs_iff e z).trans (grid_equivalence e z)

/-- Theorem 7. Both counters are nondecreasing on arbitrary input streams. -/
theorem monotonicity (r i : ℕ → ℤ) :
    Monotone (transCounter r i) ∧ ∀ e : Bool, Monotone (periodCounter e r i) :=
  ⟨transCounter_mono r i, fun e => periodCounter_mono e r i⟩

/-- Theorem 7. Stage h depends only on the two prefixes through index h. -/
theorem finite_prefix {r i r' i' : ℕ → ℤ} {h : ℕ}
    (hr : ∀ k, k ≤ h → r k = r' k) (hi : ∀ k, k ≤ h → i k = i' k) :
    transCounter r i h = transCounter r' i' h ∧
      ∀ e : Bool, periodCounter e r i h = periodCounter e r' i' h :=
  ⟨transCounter_congr (fun k _ hk => hr k hk) (fun k _ hk => hi k hk),
    fun e => periodCounter_congr e (fun k hk => hr k hk.le) (fun k hk => hi k hk.le)⟩

/-- The polynomial counter tends to infinity exactly for transcendental numbers. -/
theorem transcendence (z : ℂ) :
    Tendsto (transCounter (reDigit z) (imDigit z)) atTop atTop ↔ Transcendental ℚ z :=
  transCounter_iff z

/-- The period counter is bounded exactly for members of the selected class. -/
theorem period_membership (e : Bool) (z : ℂ) :
    (∃ B, ∀ h, periodCounter e (reDigit z) (imDigit z) h ≤ B) ↔ belongs e z :=
  (bounded_iff e z (floor_tracks _) (floor_tracks _)).trans (belongs_iff e z).symm

/-- Theorem 7. Binary criterion for transcendental ordinary periods. -/
theorem ordinary_digits (z : ℂ) :
    (Transcendental ℚ z ∧ ordinary z) ↔
      Tendsto (transCounter (reDigit z) (imDigit z)) atTop atTop ∧
      ∃ B, ∀ h, periodCounter false (reDigit z) (imDigit z) h ≤ B :=
  and_congr (transcendence z).symm (period_membership false z).symm

/-- Theorem 7. Binary criterion for transcendental exponential periods. -/
theorem exponential_digits (z : ℂ) :
    (Transcendental ℚ z ∧ exponential z) ↔
      Tendsto (transCounter (reDigit z) (imDigit z)) atTop atTop ∧
      ∃ B, ∀ h, periodCounter true (reDigit z) (imDigit z) h ≤ B :=
  and_congr (transcendence z).symm (period_membership true z).symm

end BinaryPeriods
