module

public import FormReduction
public import LocalIndependence
public import LocalRegular

@[expose] public section

/-!
# Naive exponential integrals in real coordinates

The ambient complex coordinates can be split into pairs of real coordinates
as in CHH, Lemma 5.7. Wedges of differentials of algebraic linear forms
include the actual complex coordinates. Both regularity conditions are local.
A finite partition, its integral and absolute convergence are derived.
-/

set_option autoImplicit false
noncomputable section
namespace PrimePeriods.UP.CHH
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Charted Local
open scoped Classical
variable {d n m l : ℕ}

/-- A pseudo-oriented support is specified by its signed local coordinate
projections and the lower-dimensional exception. No global parametrization
or prior definability of its local inverses is supplied. -/
structure Naive (d n : ℕ) extends SmoothLocus d n where
  f : Point n → ℂ
  ω : ComplexForm d n
  expRegular : LocallyComplexRegular G f
  formRegular : ∀ v ∈ ω, LocallyComplexRegular G v.coeff
  proper : IsProperMap (fun x : G => f x.val)
  strip : ∃ r s : ℝ, ∀ x ∈ G, r < (f x).re ∧ |(f x).im| < s

namespace Naive

variable (q : Naive d n)

abbrev locus := q.toSmoothLocus.toLocus

/-- Each column is the derivative along a coordinate vector on the
parameter domain. No real or imaginary parts of the form occur here. -/
def density (p : Partition q.locus m) (i : Fin m) (x : Point d) : ℂ :=
  pullC q.ω (p.inv i x) (fun k j => fderiv ℝ (p.inv i) x (Chart.basis j) k) *
    Complex.exp (-q.f (p.inv i x))

def integrate (p : Partition q.locus m) : ℂ :=
  ∑ i, if (p.mark i).2 then -(∫ x in p.U i, q.density p i x)
       else ∫ x in p.U i, q.density p i x

def value : ℂ :=
  q.integrate (Classical.choice (finite_partition q.locus).choose_spec)

structure Split where
  u : Form d n
  v : Form d n
  a : SAMap (Point n) ℝ
  b : SAMap (Point n) ℝ
  hu : regularForm q.G u
  hv : regularForm q.G v
  ha : RationalOn q.G a
  hb : RationalOn q.G b
  e : EqOn (exponent a b) q.f q.G
  rep : Represents q.G q.ω u v

lemma exists_split : Nonempty q.Split := by
  obtain ⟨a,b,ha,hb,h⟩ := reduce_exponent (locallyComplexRegular_iff.mp q.expRegular)
  obtain ⟨u,v,hu,hv,he⟩ := reduce_form (G := q.G) (ω := q.ω)
    (fun w hw => locallyComplexRegular_iff.mp (q.formRegular w hw))
  exact ⟨u,v,a,b,hu,hv,ha,hb,h,he⟩

variable {q} (s : q.Split)

def Split.input : Input d n where
  toLocus := q.locus
  first := s.u
  second := s.v
  a := s.a
  b := s.b
  firstRegular := s.hu
  secondRegular := s.hv
  realRegular := s.ha
  imagRegular := s.hb
  proper := by
    have hh : (fun x : q.G => exponent s.a s.b x.val) = (fun x : q.G => q.f x.val) :=
      funext fun x => s.e x.property
    change IsProperMap (fun x : q.G => exponent s.a s.b x.val)
    rw [hh]; exact q.proper
  strip := by
    obtain ⟨r,t,h⟩ := q.strip
    exact ⟨r,t,fun x hx => by rw [s.e hx]; exact h x hx⟩

lemma Split.agree (p : Partition q.locus m) (i : Fin m) :
    EqOn (q.density p i) ((s.input.realize p).integrand i) (p.U i) := by
  intro x hx
  have hz : p.inv i x ∈ q.G := (p.inverse i hx).1.1
  let c := (s.input.realize p).chart i
  have hh : (fun k j => fderiv ℝ (p.inv i) x (Chart.basis j) k) =
      fun k j => c.deriv k j x := by
    funext k j
    exact (ite_eq_left (show x ∈ c.U from hx)).symm
  unfold density
  rw [s.rep _ hz,← s.e hz,hh]
  rfl

lemma Split.integral (p : Partition q.locus m) :
    q.integrate p = s.input.value := by
  rw [← s.input.realize_value p]
  unfold integrate Integral.value
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (∫ x in p.U i, q.density p i x) = (s.input.realize p).localValue i :=
    setIntegral_congr_fun (p.openU i).measurableSet (s.agree p i)
  rw [h]; rfl

lemma Split.value : q.value = s.input.value := s.integral _

variable (q)

theorem convergence (p : Partition q.locus m) (i : Fin m) :
    IntegrableOn (q.density p i) (p.U i) := by
  obtain ⟨s⟩ := q.exists_split
  exact ((s.input.realize p).convergence i).congr_fun (s.agree p i).symm
    (p.openU i).measurableSet

theorem independent (p : Partition q.locus m) (r : Partition q.locus l) :
    q.integrate p = q.integrate r := by
  obtain ⟨s⟩ := q.exists_split
  exact (s.integral p).trans (s.integral r).symm

theorem parts : q.value.re ∈ PeriodClass .bounded ∧ q.value.im ∈ PeriodClass .bounded := by
  obtain ⟨s⟩ := q.exists_split
  rw [s.value]
  exact s.input.parts

def ofRealData (r : Input d n) : Naive d n where
  toSmoothLocus := r.toLocus.forget
  f := exponent r.a r.b
  ω := join r.first r.second
  expRegular := locallyComplexRegular_iff.mpr (regular_exponent r.realRegular r.imagRegular)
  formRegular := fun w hw => locallyComplexRegular_iff.mpr
    (join_regular r.firstRegular r.secondRegular w hw)
  proper := r.proper
  strip := r.strip

theorem ofRealData_value (r : Input d n) : (ofRealData r).value = r.value := by
  let t : (ofRealData r).Split :=
    ⟨r.first,r.second,r.a,r.b,r.firstRegular,r.secondRegular,r.realRegular,r.imagRegular,
      fun _ _ => rfl,join_rep _ _⟩
  exact t.value

end Naive

def NaiveValues : Set ℂ := {z | ∃ d n, ∃ q : Naive d n, q.value = z}

theorem naive_iff (z : ℂ) :
    z ∈ NaiveValues ↔ z.re ∈ PeriodClass .bounded ∧ z.im ∈ PeriodClass .bounded := by
  constructor
  · rintro ⟨d,n,q,rfl⟩
    exact q.parts
  intro h
  obtain ⟨d,n,r,rfl⟩ := (Local.values_iff z).mpr h
  exact ⟨d,n,Naive.ofRealData r,Naive.ofRealData_value r⟩

theorem naive_eq : NaiveValues = Values := Set.ext fun z => (naive_iff z).trans (values_iff z).symm

end PrimePeriods.UP.CHH
#print axioms PrimePeriods.UP.CHH.Naive.convergence
#print axioms PrimePeriods.UP.CHH.Naive.independent
#print axioms PrimePeriods.UP.CHH.naive_iff
