module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Rat.Encodable
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Data.Nat.Pairing

/-!
# Transcendental numbers and their binary digits

Theorems 1 and 7, with the rational grids of Section 5. The declarations
for comparison are grouped at the end. The real-coordinate definition of
a naive exponential period includes a strict bound on the imaginary part.

The first-order definitions of semialgebraicity below are from OpenAI math,
Geo/SA/Defs.lean, under Apache 2.0. See THIRD-PARTY-NOTICES.txt.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace OAI.NumberTheory.Transcendence.Geo

/-- Designate any collection of real coordinates on `X`, even an infinite family.
These will be used for defining semialgebraicity on X. -/
class SACoord (X : Type*) where
  /-- Predicate marking the designated coordinates. -/
  isCoord : (X → ℝ) → Prop

open SACoord

variable {X Y : Type*} [SACoord X] [SACoord Y]

instance : SACoord ℝ := ⟨fun f => f = id⟩

instance : SACoord (X × Y) where
  isCoord f :=
    (∃ g, isCoord g ∧ f = g ∘ Prod.fst) ∨
    ∃ g, isCoord g ∧ f = g ∘ Prod.snd

instance (p : X → Prop) : SACoord (Subtype p) where
  isCoord f := ∃ g, isCoord g ∧ f = g ∘ Subtype.val

instance {ι : Type*} {X : ι → Type*} [∀ i, SACoord (X i)] : SACoord (∀ i, X i) where
  isCoord f := ∃ i g, isCoord g ∧ f = g ∘ (fun x => x i)

open Classical in
instance : SACoord Prop := ⟨fun f => f = fun p => if p then 1 else 0⟩

namespace SA

/-- Atomic formulas with three arguments, including dummy variables. -/
inductive Atomic (k : Set ℝ) : (ℝ → ℝ → ℝ → Prop) → Prop where
  | eq : Atomic k (fun x y _ => x = y)
  | lt : Atomic k (fun x y _ => x < y)
  | add : Atomic k (fun x y z => x + y = z)
  | mul : Atomic k (fun x y z => x * y = z)
  | zero : Atomic k (fun x _ _ => x = 0)
  | one : Atomic k (fun x _ _ => x = 1)
  | param (t : ℝ) (h : t ∈ k) : Atomic k (fun x _ _ => x = t)

/-- Predicates given by real first-order formulas in finitely many
coordinates. -/
inductive Raw (k : Set ℝ) : {X : Type u} → [SACoord X] → (X → Prop) → Prop where
  | atom {X : Type u} [SACoord X] {r : ℝ → ℝ → ℝ → Prop} {a b c : X → ℝ} :
      Atomic k r → isCoord a → isCoord b → isCoord c →
      Raw k (fun x => r (a x) (b x) (c x))
  | and {X : Type u} [SACoord X] {p q : X → Prop} :
      Raw k p → Raw k q → Raw k (fun x => p x ∧ q x)
  | not {X : Type u} [SACoord X] {p : X → Prop} :
      Raw k p → Raw k (fun x => ¬p x)
  | ex {X : Type u} [SACoord X] {p : X × ℝ → Prop} :
      Raw k p → Raw k (fun x => ∃ y, p (x,y))

end SA

/-- Semialgebraic over `k`. Each designated output coordinate is given
as a function of finitely many input coordinates, definable in the ordered
real field with parameters in `k`.

Taking `k = ∅` describes semialgebraicity over the real algebraic numbers.

For a semialgebraic subset `s` write `SA k (fun x => x ∈ s)`. -/
structure SA (k : Set ℝ) (f : X → Y) : Prop where
  coord : ∀ ⦃c⦄, isCoord c →
    SA.Raw k (fun p : X × ℝ => c (f p.1) = p.2)

end OAI.NumberTheory.Transcendence.Geo

/-! ## Polynomial signs and ordinary periods -/

namespace PrimePeriods

/-- Real space in dimension d. -/
abbrev Point (d : ℕ) := Fin d → ℝ

/-- Integer polynomial expressions, with an extra variable t. -/
inductive Poly (d : ℕ) where
  | const : ℤ → Poly d
  | coord : Fin d → Poly d
  | last : Poly d
  | add : Poly d → Poly d → Poly d
  | mul : Poly d → Poly d → Poly d

variable {d : ℕ}

/-- Evaluate at the coordinate vector x and extra coordinate t. -/
def Poly.eval (x : Point d) (t : ℝ) : Poly d → ℝ
  | .const z => z
  | .coord j => x j
  | .last => t
  | .add a b => eval x t a + eval x t b
  | .mul a b => eval x t a * eval x t b

/-- Strict positivity, negation, and conjunction suffice for all sign tests. -/
inductive Test (d : ℕ) where
  | pos : Poly d → Test d
  | neg : Test d → Test d
  | both : Test d → Test d → Test d

/-- Truth value of the Boolean sign formula at (x,t). -/
noncomputable def Test.run (x : Point d) (t : ℝ) : Test d → Bool
  | .pos p => decide (0 < p.eval x t)
  | .neg a => !(run x t a)
  | .both a b => run x t a && run x t b

/-- Optional Taylor parameters in the general grid syntax, unused by these blocks. -/
structure Taylor where
  T : ℕ
  N : ℕ
  positive : 1 ≤ T

/-- A weighted gate with two endpoint tests and the parameters of the grid approximation. -/
structure Term (d : ℕ) where
  c : ℚ
  region : Test d
  m : ℕ
  H : ℕ
  A : Test d
  B : Test d
  imag : Bool
  precision : Option Taylor
  phaseBound : ℕ

noncomputable section
open MeasureTheory

/-- Indicator of a Boolean condition. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

/-- Closed unit cube. -/
def cube (d : ℕ) : Set (Point d) := Set.Icc 0 (fun _ => 1)

/-- Upper endpoint of the nonnegative slice, or zero for an empty slice. -/
def Test.endpoint (s : Test d) (x : Point d) : ℝ :=
  sSup (insert 0 {t : ℝ | 0 ≤ t ∧ s.run x t = true})

namespace Term

variable (u : Term d)

/-- Select sine or cosine via the corresponding component. -/
def component (z : ℂ) : ℝ := if u.imag then z.im else z.re

/-- Real weight of a point in the gate. -/
def mult (x : Point d) : ℝ := u.c * bit (u.region.run x 0)

/-- Complex exponent with offset H and endpoints a and b. -/
def z (a b : ℝ) : ℂ := (u.H : ℂ) - a + Complex.I * b

/-- Exact integrand before truncation and rounding. -/
def exactScore (x : Point d) : ℝ :=
  let a := u.A.endpoint x
  let b := u.B.endpoint x
  u.mult x * ((1+a)^u.m * u.component (Complex.exp (u.z a b)))

end Term

/-- Sum a function over the list of terms. -/
def total (ts : List (Term d)) (f : Term d → ℝ) : ℝ := (ts.map f).sum

/-- Combined integrand of the list. -/
def score (ts : List (Term d)) (x : Point d) : ℝ := total ts fun u => u.exactScore x
/-- Integral of the list over the unit cube. -/
def integralValue (ts : List (Term d)) : ℝ := ∫ x in cube d, score ts x

end

namespace Grid

/-- The identically false test. -/
def blank (d : ℕ) : Test d := .pos (.const 0)

/-- An ordinary gate with weight q and trivial phase. -/
def asTerm (q : ℚ) (s : Test d) : Term d :=
  ⟨q,s,0,0,blank d,blank d,false,none,0⟩

end Grid

noncomputable section
namespace KZ
open MeasureTheory

/-- A rational function without poles on a region specified by polynomial signs. -/
structure Data (d : ℕ) where
  region : Test d
  p : Poly d
  q : Poly d
  regular : ∀ x : Point d, region.run x 0 = true → q.eval x 0 ≠ 0

/-- The quotient on the region, extended by zero. -/
def Data.f (D : Data d) (x : Point d) :=
  if D.region.run x 0 then D.p.eval x 0 / D.q.eval x 0 else (0:ℝ)

/-- A real number represented by one absolutely convergent rational integral. -/
def Integral (a : ℝ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∃ D : Data d, Integrable D.f ∧ (∫ x, D.f x) = a

end KZ
end
end PrimePeriods

/-! ## Real-coordinate data for exponential periods -/

noncomputable section

namespace PrimePeriods.UP
open Set MeasureTheory

variable {d n : ℕ}

namespace CHH

open MvPolynomial

/-- Polynomials with algebraic complex coefficients. -/
abbrev ComplexPoly (n : ℕ) := MvPolynomial (Fin n) (algebraicClosure ℚ ℂ)

/-- Evaluate at a real vector. -/
def cev (x : Point n) (p : ComplexPoly n) : ℂ :=
  eval₂ (algebraMap (algebraicClosure ℚ ℂ) ℂ) (fun j => (x j : ℂ)) p

/-- A rational expression with nonvanishing denominator on the support. -/
def ComplexRegular (G : Set (Point n)) (f : Point n → ℂ) : Prop :=
  ∃ p q : ComplexPoly n, ∀ x ∈ G, cev x q ≠ 0 ∧ f x = cev x p / cev x q

/-- A local quotient formula on a principal open neighborhood of every
point, where the neighborhood is relative to the given subset. -/
def LocallyComplexRegular (G : Set (Point n)) (f : Point n → ℂ) : Prop :=
  ∀ x ∈ G, ∃ r : ComplexPoly n, cev x r ≠ 0 ∧
    ComplexRegular (G ∩ {y | cev y r ≠ 0}) f

/-- Algebraic numbers in the complex field. -/
abbrev K := algebraicClosure ℚ ℂ
/-- Coefficients of a list of algebraic linear forms. -/
abbrev Rows (d n : ℕ) := Fin d → Fin n → K

/-- Jacobian determinant after applying the linear forms. -/
def detC (A : Rows d n) (D : Fin n → Fin d → ℝ) : ℂ :=
  (Matrix.of fun i j => ∑ k, (A i k : ℂ) * (D k j : ℂ)).det

/-- One wedge of linear differentials with a variable coefficient. -/
structure ComplexWedge (d n : ℕ) where
  coeff : Point n → ℂ
  rows : Rows d n

/-- A sum of wedges of degree d. -/
abbrev ComplexForm (d n : ℕ) := List (ComplexWedge d n)

/-- Pull back the form using the derivative matrix D. -/
def pullC (ω : ComplexForm d n) (z : Point n) (D : Fin n → Fin d → ℝ) : ℂ :=
  (ω.map fun v => v.coeff z * detC v.rows D).sum

/-- The semialgebraic dimension test for a remainder of dimension less
than d. No projection onto d coordinate axes contains an open set. -/
def LowerDim (d : ℕ) (S : Set (Point n)) : Prop :=
  ∀ k : Fin d → Fin n, interior ((fun y : Point n => fun j => y (k j)) '' S) = ∅

end CHH

namespace Full

/-- Real exponent coordinate. -/
def s (d : ℕ) : Fin (d+3) := Fin.last (d+2)
/-- Oscillatory coordinate. -/
def v (d : ℕ) : Fin (d+3) := (Fin.last (d+1)).castSucc

/-- The fixed kernel exp(−s + iv). -/
def kernel (z : Point (d+3)) : ℂ :=
  Complex.exp (-(z (s d) : ℂ) + Complex.I*z (v d))

/-- The negative logarithm used to specify the kernel. -/
def phase (z : Point (d+3)) : ℂ := (z (s d) : ℂ) - Complex.I * z (v d)

namespace Envelope

/-- Auxiliary version with a bound N that can be larger than d+3.
Bounding every coordinate, including s and v, gives the same set when
N is positive. -/
def box (d N : ℕ) : Set (Point (d+3)) :=
  {z | -(N:ℝ) ≤ z (s d) ∧ |z (v d)| ≤ N ∧
    ∀ j, |z j| ≤ (N:ℝ) * (1 + z (s d) + N)^N}

/-- The envelope H in ambient dimension d+3. -/
def H (d : ℕ) : Set (Point (d+3)) := box d (d+3)

end Envelope

end Full

namespace FullOrdinary

/-- The box is fixed by the ambient dimension alone. -/
def Q (d : ℕ) : Set (Point d) := Icc (fun _ => -(d:ℝ)) (fun _ => (d:ℝ))

end FullOrdinary

end PrimePeriods.UP
end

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

end BinaryPeriods
end

/-! ## Rational grid evaluation -/

namespace PrimePeriods
namespace RationalGrid
variable {d : ℕ}

/-- A rational grid point. -/
abbrev Vec (d : ℕ) := Fin d → ℚ

/-- Sum two polynomials stored by increasing powers. -/
def plus : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::plus p q

/-- Convolution of two coefficient lists. -/
def times : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a::p, q => plus (q.map (a*·)) (0::times p q)

/-- Expand at t = r − ε, in ascending powers of ε. -/
def expand (x : Vec d) (r : ℚ) : Poly d → List ℚ
  | .const z => [z]
  | .coord j => [x j]
  | .last => [r,-1]
  | .add p q => plus (expand x r p) (expand x r q)
  | .mul p q => times (expand x r p) (expand x r q)

/-- Sign for sufficiently small positive ε. -/
def positive : List ℚ → Bool
  | [] => false
  | a::p => if a = 0 then positive p else decide (0 < a)

/-- Evaluate the test just below r, including at a cut endpoint. -/
def leftTest (x : Vec d) (r : ℚ) : Test d → Bool
  | .pos p => positive (expand x r p)
  | .neg t => !(leftTest x r t)
  | .both t u => leftTest x r t && leftTest x r u

/-- Binary search for the largest accepted index, with fallback zero. -/
def search (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, a => a
  | b+1, a =>
    let m := a + 2^b
    search f b (if f m then m else a)

/-- Approximate the endpoint from below at resolution 1/L. -/
def snap (s : Test d) (x : Vec d) (L : ℚ) (b : ℕ) : ℚ :=
  (search (fun j => leftTest x (j/L) s) b 0 : ℚ) / L

/-- Rational evaluation of the polynomial. -/
def evalQ (x : Vec d) (r : ℚ) : Poly d → ℚ
  | .const z => z
  | .coord j => x j
  | .last => r
  | .add p q => evalQ x r p + evalQ x r q
  | .mul p q => evalQ x r p * evalQ x r q

/-- Rational sign test. -/
def runQ (x : Vec d) (r : ℚ) : Test d → Bool
  | .pos p => decide (0 < evalQ x r p)
  | .neg t => !(runQ x r t)
  | .both t u => runQ x r t && runQ x r u

/-- A Gaussian rational, as real and imaginary parts. -/
abbrev Pair := ℚ × ℚ

/-- Round down to the nearest multiple of 1/L. -/
def roundQ (L x : ℚ) := (⌊L*x⌋ : ℚ)/L

/-- Complex squaring with both components rounded down at scale L⁴. -/
def squareQ (L : ℚ) (w : Pair) : Pair :=
  (roundQ (L^4) (w.1*w.1 - w.2*w.2),roundQ (L^4) (w.1*w.2 + w.2*w.1))

/-- Initial value for the repeated-squaring exponential approximation. -/
def start (H : ℕ) (L a b : ℚ) : Pair := (1 + (H-a)/L,b/L)

/-- Perform t rounded squarings. -/
def power (H t : ℕ) (L a b : ℚ) : Pair :=
  (squareQ L)^[t] (start H L a b)

/-- Choose the real or imaginary component. -/
def part (u : Term d) (w : Pair) : ℚ := if u.imag then w.2 else w.1

/-- The coefficient inside the gate and zero outside. -/
def multQ (u : Term d) (x : Vec d) : ℚ := if runQ x 0 u.region then u.c else 0

/-- Truncate the radial and angular ranges and evaluate the weighted kernel. -/
def evalTerm (u : Term d) (j : ℕ) (x : Vec d) : ℚ :=
  let k := 2*j
  let M := (2:ℚ)^k
  if runQ x M u.A || runQ x ((2:ℚ)^j) u.B then 0 else
    let L := M^(u.m+5)
    let t := k*(u.m+5)
    let a := snap u.A x L (t+k+1)
    let b := snap u.B x L (t+k+1)
    multQ u x * ((1+a)^u.m * part u (power u.H t L a b))

/-- The sum of the contributions at one grid point. -/
def evalList (ts : List (Term d)) (j : ℕ) (x : Vec d) : ℚ :=
  (ts.map (fun u => evalTerm u j x)).sum

/-- Decode the base-J digits of a grid address and scale by 1/J. -/
def digits (d J a : ℕ) : Vec d := fun i => ((a / J^i.val % J : ℕ) : ℚ) / J

/-- Add the terms with indices below the cutoff to the initial value. -/
def accumulate (f : ℕ → ℚ) : ℕ → ℚ → ℚ
  | 0, z => z
  | a+1, z => accumulate f a (z + f a)

/-- Subdivisions per coordinate at level j. -/
def side (j : ℕ) := 2^(2*j)
/-- Uniform average over all grid addresses. -/
def evaluate (ts : List (Term d)) (j : ℕ) : ℚ :=
  let J := side j
  accumulate (fun a => evalList ts j (digits d J a)) (J^d) 0 / (J:ℚ)^d

end RationalGrid

/-!
### Coding the syntax

The construction below makes the encodings of the two inductive types
explicit. It follows the constructor numbering and tree coding in Mathlib's
Tactic/DeriveEncodable.lean (Kyle Miller, 2024, Apache 2.0). The pairing
and decoding definitions are adapted here with public names.
-/

namespace SyntaxCode

/-- A natural number or an ordered pair of syntax trees. -/
inductive Tree where
  | nat (n : ℕ)
  | cons (a b : Tree)

/-- Number a leaf with tag zero and a branch with the left code plus one. -/
def Tree.code : Tree → ℕ
  | .nat n => Nat.pair 0 n
  | .cons a b => Nat.pair (a.code + 1) b.code

lemma smaller {n : ℕ} (h : n.unpair.1 ≠ 0) : n.unpair.2 < n := by
  obtain ⟨⟨a, b⟩, rfl⟩ := Nat.pairEquiv.surjective n
  simp only [Nat.pairEquiv_apply, Function.uncurry_apply_pair, Nat.unpair_pair] at *
  unfold Nat.pair
  have := Nat.le_mul_self a
  have := Nat.le_mul_self b
  split <;> lia

/-- Invert the pairing, recursing on strictly smaller codes. -/
def Tree.read (n : ℕ) : Tree :=
  let p := n.unpair
  if h : p.1 = 0 then .nat p.2 else
    have : p.1 ≤ n := Nat.unpair_left_le n
    have := Nat.unpair_lt (by lia : 1 ≤ n)
    have := smaller h
    .cons (read (p.1 - 1)) (read p.2)

instance : Encodable Tree := Encodable.ofLeftInverse Tree.code Tree.read (by
  intro t
  induction t with
  | nat n => unfold Tree.code Tree.read; simp
  | cons a b ha hb => unfold Tree.code Tree.read; simp [ha, hb])

variable {d : ℕ}

/-- Constructor tags 0 to 4 code constants, coordinates, t, sums and products. -/
def polyTree : Poly d → Tree
  | .const z => .cons (.nat 0) (.cons (.nat (Encodable.encode z)) (.nat 0))
  | .coord j => .cons (.nat 1) (.cons (.nat (Encodable.encode j)) (.nat 0))
  | .last => .cons (.nat 2) (.nat 0)
  | .add a b => .cons (.nat 3) (.cons (polyTree a) (.cons (polyTree b) (.nat 0)))
  | .mul a b => .cons (.nat 4) (.cons (polyTree a) (.cons (polyTree b) (.nat 0)))

/-- Reject malformed constructor trees and out-of-range indices. -/
def readPoly : Tree → Option (Poly d)
  | .cons (.nat 0) (.cons (.nat z) (.nat 0)) => .const <$> Encodable.decode z
  | .cons (.nat 1) (.cons (.nat j) (.nat 0)) => .coord <$> Encodable.decode j
  | .cons (.nat 2) (.nat 0) => some .last
  | .cons (.nat 3) (.cons a (.cons b (.nat 0))) => .add <$> readPoly a <*> readPoly b
  | .cons (.nat 4) (.cons a (.cons b (.nat 0))) => .mul <$> readPoly a <*> readPoly b
  | _ => none

instance : Encodable (Poly d) := Encodable.ofLeftInjection polyTree readPoly (by
  intro p
  induction p <;> simp only [polyTree, readPoly, Encodable.encodek, *] <;> rfl)

/-- Tags 0, 1 and 2 code positivity, negation and conjunction. -/
def testTree : Test d → Tree
  | .pos p => .cons (.nat 0) (.cons (.nat (Encodable.encode p)) (.nat 0))
  | .neg t => .cons (.nat 1) (.cons (testTree t) (.nat 0))
  | .both t u => .cons (.nat 2) (.cons (testTree t) (.cons (testTree u) (.nat 0)))

/-- Decode a Boolean formula in the prescribed dimension. -/
def readTest : Tree → Option (Test d)
  | .cons (.nat 0) (.cons (.nat p) (.nat 0)) => .pos <$> Encodable.decode p
  | .cons (.nat 1) (.cons t (.nat 0)) => .neg <$> readTest t
  | .cons (.nat 2) (.cons t (.cons u (.nat 0))) => .both <$> readTest t <*> readTest u
  | _ => none

instance : Encodable (Test d) := Encodable.ofLeftInjection testTree readTest (by
  intro t
  induction t <;> simp [testTree, readTest, Encodable.encodek, *])

end SyntaxCode

namespace UP
open Grid RationalGrid
variable {d : ℕ}

/-- On the cube the strict cut in t is t < r/(1-r), with value 0 at r=1. -/
def radial (i : Fin d) : Test d :=
  let a := Poly.coord i
  let b := Poly.add (.const 1) (.mul (.const (-1)) a)
  .both (.pos b) (.pos (.add a (.mul (.const (-1)) (.mul .last b))))

/-- The upper endpoint is B times the chosen coordinate. -/
def angular (i : Fin d) (B : ℕ) : Test d :=
  .pos (.add (.mul (.const B) (.coord i)) (.mul (.const (-1)) .last))

/-- The gate can be any finite Boolean formula in integer polynomial signs.
A coefficient is rational, implemented by a signed numerator and positive
denominator. All fields besides the gate and coefficient are ignored in
ordinary mode. -/
structure Block where
  d : ℕ
  gate : Test d
  c : ℚ
  m : ℕ
  H : ℕ
  B : ℕ
  ray : Fin d
  angle : Fin d
  sine : Bool

/-- Convert a block to a grid term in ordinary or exponential mode. -/
def Block.term (u : Block) (e : Bool) : Term u.d :=
  if e then
    ⟨u.c,u.gate,u.m,u.H,radial u.ray,angular u.angle u.B,u.sine,none,u.B⟩
  else asTerm u.c u.gate

/-- A rational sum over dyadic grids of side 4^j. Evaluation uses only
finite integer and rational operations, including the boundary tests. -/
def sampleQ (e : Bool) (l : List Block) (j : ℕ) : ℚ :=
  (l.map (fun u => evaluate [u.term e] j)).sum

noncomputable section

/-- Value of a single block integral. -/
def Block.mass (u : Block) (e : Bool) := integralValue [u.term e]

/-- Sum of the block integrals in one component. -/
def mass (e : Bool) (l : List Block) : ℝ := (l.map (fun u => u.mass e)).sum

end

/-- Dependent tuple used for coding the dimension and the remaining data. -/
abbrev BlockData :=
  Σ d : ℕ, ((Test d × ℚ) × (ℕ × ℕ)) × ((ℕ × Fin d) × (Fin d × Bool))

/-- Pack a block into a tuple. -/
def Block.pack (b : Block) : BlockData :=
  ⟨b.d, ((b.gate, b.c), (b.m, b.H)), ((b.B, b.ray), (b.angle, b.sine))⟩

/-- Decode the dimension and fields of a block tuple. -/
def Block.unpack : BlockData → Block
  | ⟨d, ((gate, c), (m, H)), ((B, ray), (angle, sine))⟩ =>
    ⟨d, gate, c, m, H, B, ray, angle, sine⟩

instance : Encodable Block :=
  Encodable.ofLeftInverse Block.pack Block.unpack (by intro b; cases b; rfl)

/-! ## Finite searches on binary prefixes -/

open Finset
section FiniteSearch

variable {α : Type*} [Encodable α] (T : α → ℕ → Prop) [∀ a n, Decidable (T a n)]

/-- A valid code survives if its first h comparisons all succeed. -/
def eligible (h k : ℕ) : Prop :=
  match Encodable.decode (α := α) k with
  | none => False
  | some a => ∀ n ∈ range h, T a n

instance (h k : ℕ) : Decidable (eligible T h k) := by
  unfold eligible
  cases Encodable.decode (α := α) k <;> infer_instance

/-- Surviving codes below h, with h as a fallback. -/
def candidates (h : ℕ) :=
  insert h ((range h).filter (eligible T h))

lemma candidates_ne (h : ℕ) : (candidates T h).Nonempty :=
  ⟨h, mem_insert_self _ _⟩

/-- All searches at stage h are finite, even if there is no valid code at all. -/
def prefixCounter (h : ℕ) : ℕ :=
  (candidates T h).min' (candidates_ne T h)

end FiniteSearch

/-- Signed binary prefix of the real part, rounded toward negative infinity. -/
noncomputable def reDigit (z : ℂ) (m : ℕ) : ℤ := ⌊(2 : ℝ)^m * z.re⌋
/-- Signed binary prefix of the imaginary part, rounded toward negative infinity. -/
noncomputable def imDigit (z : ℂ) (m : ℕ) : ℤ := ⌊(2 : ℝ)^m * z.im⌋

namespace TransTest

/-- The two rational coordinates of the point determined by the prefixes. -/
def point (r i : ℕ → ℤ) (m : ℕ) : ℚ × ℚ :=
  ((r m : ℚ) / 2^m, (i m : ℚ) / 2^m)

/-- Powers of a Gaussian rational as pairs of rational numbers. -/
def pairPow (w : ℚ × ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | j + 1 =>
    let v := pairPow w j
    (v.1 * w.1 - v.2 * w.2, v.1 * w.2 + v.2 * w.1)

/-- Common radius for the number and its approximants, from the first prefixes. -/
def radius (r i : ℕ → ℤ) : ℚ := 4 + |(r 1 : ℚ)| + |(i 1 : ℚ)|

end TransTest

namespace PolyCode

open TransTest

/-- A list stores coefficients in ascending order, with zeros allowed at the end. -/
def coeff (a : List ℤ) (j : ℕ) : ℤ := a[j]?.getD 0

/-- Every coefficient is zero. -/
def allZero (a : List ℤ) : Prop :=
  ∀ j ∈ range a.length, coeff a j = 0

instance (a : List ℤ) : Decidable (allZero a) := by
  unfold allZero
  infer_instance

/-- Sum a function of the coefficient and its index. -/
def sumCode (a : List ℤ) (f : ℕ → ℤ → ℚ) : ℚ :=
  ∑ j ∈ range a.length, f j (coeff a j)

/-- An integer polynomial evaluated at a Gaussian rational. -/
def value (a : List ℤ) (w : ℚ × ℚ) : ℚ × ℚ :=
  (sumCode a (fun j c => (c : ℚ) * (pairPow w j).1),
   sumCode a (fun j c => (c : ℚ) * (pairPow w j).2))

/-- Upper bound on the derivative norm inside the radius L. -/
def slope (a : List ℤ) (L : ℚ) : ℚ :=
  sumCode a (fun j c => (j : ℚ) * |(c : ℚ)| * L ^ (j-1))

/-- Discard the zero code or certify nonvanishing by the strict error inequality. -/
def evidence (r i : ℕ → ℤ) (a : List ℤ) (n : ℕ) : Prop :=
  let v := value a (point r i (n+1))
  allZero a ∨ (2 / (2 : ℚ)^(n+1) * slope a (radius r i))^2 < v.1^2 + v.2^2

instance (r i : ℕ → ℤ) (a : List ℤ) (n : ℕ) : Decidable (evidence r i a n) := by
  unfold evidence
  infer_instance

end PolyCode

/-- Count the initial polynomial codes for which nonvanishing has already
been certified (or which are invalid or zero), capped at stage h. -/
def transCounter (r i : ℕ → ℤ) : ℕ → ℕ :=
  prefixCounter (fun a n => ¬ PolyCode.evidence r i a n)

/-- A list of blocks and a fixed nonnegative shift in grid level. -/
abbrev Witness := List Block × ℕ

/-- Only one integer prefix is read at each comparison. The second
component of the code is a fixed offset in the grid exponent. -/
def passes (e : Bool) (r : ℕ → ℤ) (w : Witness) (n : ℕ) : Prop :=
  |(r n : ℚ) - 2^n * sampleQ e w.1 (n+w.2)| ≤ 2

instance (e : Bool) (r : ℕ → ℤ) (w : Witness) (n : ℕ) :
    Decidable (passes e r w n) := by
  unfold passes
  infer_instance

/-- Independent witnesses for the two components. -/
abbrev Code := Witness × Witness

/-- Require both prefix comparisons at index n. -/
def compareAt (e : Bool) (r i : ℕ → ℤ) (w : Code) (n : ℕ) : Prop :=
  passes e r w.1 n ∧ passes e i w.2 n

instance (e : Bool) (r i : ℕ → ℤ) (w : Code) (n : ℕ) :
    Decidable (compareAt e r i w n) := by unfold compareAt; infer_instance

/-- Least surviving period code up to the stage cutoff. -/
def periodCounter (e : Bool) (r i : ℕ → ℤ) : ℕ → ℕ :=
  prefixCounter (compareAt e r i)

end UP
end PrimePeriods

/-! ## Statements for comparison -/

namespace BinaryPeriods
open PrimePeriods PrimePeriods.UP
open OAI.NumberTheory.Transcendence.Geo Set MeasureTheory Filter
open scoped Topology

/-- False selects ordinary periods and true selects the bounded-phase exponential class. -/
def belongs (e : Bool) (z : ℂ) : Prop := if e then exponential z else ordinary z

/-- Theorem 1 (1). Both moments use one compact body of unit volume. -/
theorem ordinary_moments (z : ℂ) :
    ordinary z ↔
      ∃ d : ℕ, 1 ≤ d ∧ ∃ S : Set (Point (d+2)), S ⊆ FullOrdinary.Q (d+2) ∧
        SA ∅ (fun x => x ∈ S) ∧ IsCompact S ∧ S = closure (interior S) ∧
        (interior S).Nonempty ∧ volume S = 1 ∧
        (∫ x in S, (x (Fin.last d).castSucc : ℂ) + Complex.I * (x (Fin.last (d+1)) : ℂ)) = z := by sorry

open Full Full.Envelope

/-- Theorem 1 (2). The kernel is fixed and only the dimension and set vary. -/
theorem exponential_kernel (z : ℂ) :
    exponential z ↔ ∃ d : ℕ, ∃ G : Set (Point (d+3)), SA ∅ (fun x => x ∈ G) ∧
      G ⊆ H d ∧ IsClosed G ∧ (interior G).Nonempty ∧ G = closure (interior G) ∧
      IsProperMap (fun x : G => phase x.val) ∧
      (∃ r t : ℝ, ∀ x ∈ G, r < (phase x).re ∧ |(phase x).im| < t) ∧
      IntegrableOn kernel G ∧ (∫ x in G, kernel x) = z := by sorry

/-- Proposition 5. Each component is a finite sum of block integrals. -/
theorem block_integrals (e : Bool) (z : ℂ) :
    belongs e z ↔ (∃ l : List Block, mass e l = z.re) ∧ (∃ k : List Block, mass e k = z.im) := by sorry

/-- Lemma 6. The error constant and the starting level may depend on the block list. -/
theorem grid_rate (e : Bool) (l : List Block) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      |(sampleQ e l n : ℝ) - mass e l| ≤ K / (2 : ℝ)^(2*n) := by sorry

/-- Equation (10). A limit of two rational grid sums characterizes membership. -/
theorem rational_grids (e : Bool) (z : ℂ) :
    belongs e z ↔ ∃ l k : List Block, Tendsto (fun n =>
      (sampleQ e l n : ℂ) + (sampleQ e k n : ℂ) * Complex.I) atTop (𝓝 z) := by sorry

/-- Theorem 7. Both counters are nondecreasing on arbitrary input streams. -/
theorem monotonicity (r i : ℕ → ℤ) :
    Monotone (transCounter r i) ∧ ∀ e : Bool, Monotone (periodCounter e r i) := by sorry

/-- Theorem 7. Stage h depends only on the two prefixes through index h. -/
theorem finite_prefix {r i r' i' : ℕ → ℤ} {h : ℕ}
    (hr : ∀ k, k ≤ h → r k = r' k) (hi : ∀ k, k ≤ h → i k = i' k) :
    transCounter r i h = transCounter r' i' h ∧
      ∀ e : Bool, periodCounter e r i h = periodCounter e r' i' h := by sorry

/-- The polynomial counter tends to infinity exactly for transcendental numbers. -/
theorem transcendence (z : ℂ) :
    Tendsto (transCounter (reDigit z) (imDigit z)) atTop atTop ↔ Transcendental ℚ z := by sorry

/-- The period counter is bounded exactly for members of the selected class. -/
theorem period_membership (e : Bool) (z : ℂ) :
    (∃ B, ∀ h, periodCounter e (reDigit z) (imDigit z) h ≤ B) ↔ belongs e z := by sorry

/-- Theorem 7. Binary criterion for transcendental ordinary periods. -/
theorem ordinary_digits (z : ℂ) :
    (Transcendental ℚ z ∧ ordinary z) ↔
      Tendsto (transCounter (reDigit z) (imDigit z)) atTop atTop ∧
      ∃ B, ∀ h, periodCounter false (reDigit z) (imDigit z) h ≤ B := by sorry

/-- Theorem 7. Binary criterion for transcendental exponential periods. -/
theorem exponential_digits (z : ℂ) :
    (Transcendental ℚ z ∧ exponential z) ↔
      Tendsto (transCounter (reDigit z) (imDigit z)) atTop atTop ∧
      ∃ B, ∀ h, periodCounter true (reDigit z) (imDigit z) h ≤ B := by sorry

end BinaryPeriods
