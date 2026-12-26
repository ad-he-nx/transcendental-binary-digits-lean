module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Computability.PartrecCode
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.LinearCombination
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Prime periods

A conditional formalization of parts of Adam Henriksson's
“Periods as densities of primes and the complexity of membership”,
v1, 8 December 2026. Lean 4.19.0 with Mathlib v4.19.0.

## Entry points

* `PrimePeriods.ordinary_classification` proves all three equivalences for
  the rational span of unit-cube sign volumes. Its only mathematical
  hypothesis beyond α ∈ [0,1] is `PrimitiveEstimate`, the primitive
  nonprincipal case of equation (12).
* `PrimePeriods.ordinary_rule` proves the three conclusions simultaneously
  for every fixed ordinary rule, with the same analytic hypothesis.
* `PrimePeriods.cube_volume_iff`, `ordinary_averaging`,
  `ordinary_midpoint` and `ordinary_approximation` use no prime hypotheses.
* `PrimePeriods.theorem1` handles the three families. It takes the
  identification of the period class with its list normal form at α,
  plus the two geometric inputs for exponential families only.
* `PrimePeriods.PrimitiveEstimate.consequences` derives the earlier
  arithmetic inputs using a binomial estimate, orthogonality, discrete
  partial summation, reciprocity and an explicit nonprincipal twist.
* `PrimePeriods.ordinary_complete` proves Σ⁰₂-completeness on fast names
  with outputs in the open unit interval. The enumeration is explicit
  and primitive recursive. No analytic or computability input is assumed.
* `PrimePeriods.algebraic_mem` and `pi_mem` prove inclusion of all real
  algebraic numbers and of π. `ordinary_transcendental_iff` gives the
  precise seed condition for hardness with a transcendence promise.
* `PrimePeriods.list_separation` and `list_completeness` specialize the
  reduction to all three list models. See their hypotheses on π and
  the remaining exponential enumerations or enclosures.
* `PrimePeriods.theorem2` and `from_enclosures` prove the promised Σ⁰₂
  bounds under the stated effective and class assumptions. The reduction
  `Diagonal.hard` produces actual program codes by a primitive recursive map.

The derivation of (12) from cyclotomic ERH, the general period
identifications, the two exponential geometry lemmas, effective
enclosures for exponential lists and machine-cost bounds remain external.
The final commands report the kernel dependencies of the main results.
-/

set_option autoImplicit false

/-!
# The finite argument in §7, equation (13)

Identify each bit string with the set of its one bits. All normalizations
are explicit. The set of coordinates can have cardinality zero.
-/

noncomputable section
namespace PrimePeriods
open Finset

abbrev Word (r : ℕ) := Finset (Fin r)

def bit (b : Bool) : ℝ := if b then 1 else 0

lemma bit_bounds (b : Bool) : 0 ≤ bit b ∧ bit b ≤ 1 := by cases b <;> simp [bit]

namespace Walsh
variable {r : ℕ}

def sign (x : Word r) (j : Fin r) : ℝ := if j ∈ x then 1 else -1
def basis (J x : Word r) : ℝ := ∏ j ∈ J, sign x j

def mean (f : Word r → Bool) : ℝ :=
  (∑ x, bit (f x)) / 2 ^ r

def coeff (f : Word r → Bool) (J : Word r) : ℝ :=
  (∑ x, bit (f x) * basis J x) / 2 ^ r

@[simp] theorem coeff_empty (f : Word r → Bool) : coeff f ∅ = mean f := by
  simp [coeff, basis, mean]

theorem mean_bounds (f : Word r → Bool) : 0 ≤ mean f ∧ mean f ≤ 1 := by
  unfold mean
  constructor
  · exact div_nonneg (sum_nonneg fun x _ => (bit_bounds _).1) (by positivity)
  · rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^r), one_mul]
    calc
      _ ≤ ∑ _x : Word r, (1 : ℝ) := sum_le_sum fun x _ => (bit_bounds _).2
      _ = _ := by simp [Word, Fintype.card_finset]

/-- Summing all monomials factors into a product of one-bit kernels. -/
theorem orthogonality (x y : Word r) :
    ∑ J, basis J x * basis J y = if x = y then (2:ℝ)^r else 0 := by
  have hp : (univ : Finset (Fin r)).powerset = univ := by ext; simp
  simp only [basis, ← prod_mul_distrib]
  rw [← hp, ← prod_one_add]
  by_cases he : x = y
  · subst y
    have hs (j : Fin r) : 1 + sign x j * sign x j = 2 := by
      unfold sign
      split <;> norm_num
    simp [hs]
  · rw [if_neg he]
    obtain ⟨j,hj⟩ : ∃ j, ¬ (j ∈ x ↔ j ∈ y) := by
      by_contra! h
      exact he (Finset.ext h)
    apply prod_eq_zero (mem_univ j)
    unfold sign
    split_ifs <;> first | norm_num; done | tauto

theorem inversion (f : Word r → Bool) (x : Word r) :
    ∑ J, coeff f J * basis J x = bit (f x) := by
  simp only [coeff, div_mul_eq_mul_div, ← sum_div, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, orthogonality]
  simp [mul_ite, mul_div_cancel_right₀]

/-- Parseval for an indicator. -/
theorem energy (f : Word r → Bool) : ∑ J, (coeff f J)^2 = mean f := by
  calc
    _ = (∑ J, ∑ x, bit (f x) * (coeff f J * basis J x)) / 2 ^ r := by
      rw [sum_div]
      refine sum_congr rfl fun J _ => ?_
      simp_rw [← mul_assoc, mul_comm _ (coeff f J), mul_assoc, ← mul_sum]
      rw [sq, mul_div_assoc]
      rfl
    _ = _ := by
      rw [sum_comm]
      simp_rw [← mul_sum, inversion]
      unfold mean
      congr 1
      refine sum_congr rfl fun x _ => ?_
      cases f x <;> simp [bit]

theorem l1_sq (f : Word r → Bool) : (∑ J, |coeff f J|)^2 ≤ (2:ℝ)^r := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Word r))
    (fun _ => (1:ℝ)) (fun J => |coeff f J|)
  simp only [one_mul, one_pow, sq_abs, energy, sum_const, card_univ, nsmul_eq_mul,
    mul_one] at h
  have hc : (Fintype.card (Word r) : ℝ) = 2 ^ r := by simp [Word, Fintype.card_finset]
  rw [hc] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) (mean_bounds f).2)

/-- A convenient rational majorant for the square-root loss when 2r ≤ h. -/
theorem l1_bound (f : Word r → Bool) {h : ℕ} (hr : 2*r ≤ h) :
    ∑ J, |coeff f J| ≤ (6/5:ℝ)^h := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (l1_sq f).trans ?_
  calc
    _ ≤ ((6/5:ℝ)^4)^r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (6/5:ℝ)^(4*r) := (pow_mul _ _ _).symm
    _ ≤ (6/5:ℝ)^(h*2) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = _ := pow_mul _ _ _

theorem centered (f : Word r → Bool) (x : Word r) :
    bit (f x) - mean f = ∑ J ∈ univ.erase ∅, coeff f J * basis J x := by
  rw [sum_erase_eq_sub (mem_univ _), inversion, coeff_empty]
  simp [basis]

/-- The nonconstant correlations may carry arbitrary complex weights. -/
theorem discrepancy {ι : Type*} (P : Finset ι) (w : ι → ℂ) (x : ι → Word r)
    (f : Word r → Bool) {h : ℕ} (hr : 2*r ≤ h) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ J : Word r, J ≠ ∅ → ‖∑ p ∈ P, (basis J (x p) : ℂ) * w p‖ ≤ B) :
    ‖∑ p ∈ P, ((bit (f (x p)) - mean f : ℝ) : ℂ) * w p‖ ≤ (6/5:ℝ)^h * B := by
  simp_rw [centered, Complex.ofReal_sum, sum_mul, Complex.ofReal_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum]
  refine (norm_sum_le _ _).trans ?_
  have hsum : ∑ J ∈ univ.erase ∅, |coeff f J| ≤ (6/5:ℝ)^h := by
    refine le_trans ?_ (l1_bound f hr)
    rw [sum_erase_eq_sub (mem_univ _)]
    exact sub_le_self _ (abs_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum hB)
  rw [sum_mul]
  refine sum_le_sum fun J hJ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hc J (mem_erase.mp hJ).1) (abs_nonneg _)

end Walsh
end PrimePeriods
end

/-!
# Finite data and their semantics (§§2–3)

Coordinates are numbered from zero, the extra coordinate has index d.
The semantics uses real floors and an endpoint defined by the supremum of
its interval. It does not purport to implement quantifier elimination.
-/

noncomputable section
namespace PrimePeriods
open Finset MeasureTheory
open scoped Classical

inductive Family where
  | ordinary | bounded | unrestricted
  deriving DecidableEq

abbrev Point (d : ℕ) := Fin d → ℝ
def cube (d : ℕ) : Set (Point d) := Set.Icc 0 (fun _ => 1)

/-- Integer polynomial expressions, with an extra variable t. -/
inductive Poly (d : ℕ) where
  | const : ℤ → Poly d
  | coord : Fin d → Poly d
  | last : Poly d
  | add : Poly d → Poly d → Poly d
  | mul : Poly d → Poly d → Poly d

variable {d : ℕ}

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

def Test.run (x : Point d) (t : ℝ) : Test d → Bool
  | .pos p => decide (0 < p.eval x t)
  | .neg a => !(run x t a)
  | .both a b => run x t a && run x t b

def Test.endpoint (s : Test d) (x : Point d) : ℝ :=
  sSup (insert 0 {t : ℝ | 0 ≤ t ∧ s.run x t = true})

def Test.interval (s : Test d) : Prop :=
  ∀ x ∈ cube d, 0 ≤ s.endpoint x ∧
    ∀ t : ℝ, 0 ≤ t → (s.run x t = true ↔ t < s.endpoint x)

structure Taylor where
  T : ℕ
  N : ℕ
  positive : 1 ≤ T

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

namespace Term
variable (u : Term d)

def component (z : ℂ) : ℝ := if u.imag then z.im else z.re

def mult (x : Point d) : ℝ := u.c * bit (u.region.run x 0)

def z (a b : ℝ) : ℂ := (u.H : ℂ) - a + Complex.I * b

def exactScore (x : Point d) : ℝ :=
  let a := u.A.endpoint x
  let b := u.B.endpoint x
  u.mult x * ((1+a)^u.m * u.component (Complex.exp (u.z a b)))

def envelope : ℝ :=
  (3:ℝ)^u.H * ∑ j ∈ range (u.m+1), (Nat.choose u.m j : ℝ) * Nat.factorial j

/-- The two ends of the unsigned interval in the range certificate. -/
def enclosure (x : Point d) : ℝ × ℝ :=
  let a := u.A.endpoint x
  let b := u.B.endpoint x
  let fallback := (-u.envelope, u.envelope)
  match u.precision with
  | none => fallback
  | some v =>
    if a ≤ v.T ∧ b ≤ v.T then
      let k := u.H + 2*v.T
      let err := (3:ℝ)^k * (k:ℝ)^(v.N+1) / Nat.factorial (v.N+1)
      let y := u.component (∑ j ∈ range (v.N+1), (u.z a b)^j / Nat.factorial j)
      (max (-u.envelope) ((1+a)^u.m * (y-err)),
       min u.envelope ((1+a)^u.m * (y+err)))
    else fallback

def lo (x : Point d) : ℝ :=
  let e := u.enclosure x
  min (u.mult x * e.1) (u.mult x * e.2)

def hi (x : Point d) : ℝ :=
  let e := u.enclosure x
  max (u.mult x * e.1) (u.mult x * e.2)

def valid (C : Family) : Prop :=
  u.A.interval ∧ u.B.interval ∧
  (C = .bounded → ∀ x ∈ cube d, u.B.endpoint x ≤ u.phaseBound)

def down (L x : ℝ) : ℝ := (⌊L*x⌋ : ℝ) / L

def roundedSquare (L : ℝ) (w : ℂ) : ℂ :=
  let v := w^2
  ⟨down (L^4) v.re, down (L^4) v.im⟩

/-- At scale M = 2^k, log₂ L = k(m+5). -/
def gridScore (k : ℕ) (x : Point d) : ℝ :=
  let M := (2:ℝ)^k
  let a₀ := u.A.endpoint x
  let b₀ := u.B.endpoint x
  if M < a₀ ∨ M < b₀^2 then 0 else
    let L := M^(u.m+5)
    let a := down L a₀
    let b := down L b₀
    let w := 1 + u.z a b / L
    let v := (roundedSquare L)^[k*(u.m+5)] w
    u.mult x * ((1+a)^u.m * u.component v)

end Term

def total (ts : List (Term d)) (f : Term d → ℝ) : ℝ := (ts.map f).sum

inductive Body (d : ℕ) where
  | ordinary : Test d → Body d
  | exponential : List (Term d) → Body d
  | constant : Bool → Body d

def Body.valid (C : Family) : Body d → Prop
  | .ordinary _ => C = .ordinary
  | .constant _ => True
  | .exponential ts =>
      C ≠ .ordinary ∧ (∀ u ∈ ts, u.valid C) ∧
      ∀ x ∈ cube d, 0 ≤ total ts (fun u => u.lo x) ∧ total ts (fun u => u.hi x) ≤ 1

def Body.value : Body d → ℝ
  | .ordinary s => ∫ x in cube d, ∫ y in Set.Icc (0:ℝ) 1, bit (s.run x y)
  | .exponential ts => ∫ x in cube d, total ts (fun u => u.exactScore x)
  | .constant b => bit b

/-- Big-endian binary decoding followed by a half-cell shift. -/
def midpoint {r : ℕ} (word : Word r) (k i : ℕ) : ℝ :=
  let u := ∑ j ∈ range k, if ∃ b ∈ word, b.val = i*k+j then (2:ℕ)^(k-1-j) else 0
  ((u : ℝ) + 1/2) / 2^k

def Body.evaluate (k : ℕ) (x : Point d) (y : ℝ) : Body d → Bool
  | .ordinary s => s.run x y
  | .constant b => b
  | .exponential ts => decide (y < total ts (fun u => u.gridScore k x))

structure Rule (C : Family) where
  d : ℕ
  positive : 1 ≤ d
  body : Body d
  valid : body.valid C

namespace Rule
variable {C : Family} (R : Rule C)

def value : ℝ := R.body.value
def k (h : ℕ) : ℕ := h / (2*(R.d+1))
def width (h : ℕ) : ℕ := (R.d+1) * R.k h

lemma width_bound (h : ℕ) : 2 * R.width h ≤ h := by
  unfold width k
  rw [← mul_assoc]
  exact Nat.mul_div_le _ _

def test (h : ℕ) (x : Word (R.width h)) : Bool :=
  if R.k h = 0 then false else
  R.body.evaluate (R.k h) (fun i => midpoint x (R.k h) i.val) (midpoint x (R.k h) R.d)

def beta (h : ℕ) : ℝ := Walsh.mean (R.test h)

end Rule

/-- Example in §3. The last coordinate is y. -/
def quarterDisc : Rule .ordinary where
  d := 1
  positive := by decide
  body := .ordinary (.pos (.add (.const 1) (.mul (.const (-1))
    (.add (.mul (.coord 0) (.coord 0)) (.mul .last .last)))))
  valid := rfl

end PrimePeriods
end

/-!
# The prime input and the arithmetic hypotheses

The analytic estimate below is stated for products of *unprocessed* Jacobi
symbols. It quantifies over dimensions and characters, independently of any
rule, period or target density. The bound (3/2)^h leaves room for powers of
h multiplying the square-root error in (12).
-/

noncomputable section
namespace PrimePeriods
open Finset Filter
open scoped Topology Classical

def primes (X : ℕ) := (range (X+1)).filter Nat.Prime
def block (h X : ℕ) := (primes X).filter fun p => Nat.log 2 p = h
def progression (q a : ℕ) (s : Finset ℕ) := s.filter fun p => p % q = a % q
def apWeight (q a p : ℕ) : ℂ := if p % q = a % q then 1 else 0
def logWeight {q : ℕ} (χ : DirichletCharacter ℂ q) (p : ℕ) : ℂ :=
  χ (p : ZMod q) * (Real.log p : ℂ)

def Weight (q : ℕ) (w : ℕ → ℂ) : Prop :=
  (∃ χ : DirichletCharacter ℂ q, w = logWeight χ) ∨
  (∃ a : ℕ, Nat.Coprime a q ∧ w = apWeight q a) ∨
  (∃ χ : DirichletCharacter ℂ q, w = fun p : ℕ => χ (p : ZMod q))

/-- The nth prime uses zero-based indexing, so index one is the first odd prime. -/
def D (h j : ℕ) : ℕ :=
  ∏ i ∈ range (h^2), Nat.nth Nat.Prime (j*h^2+i+1)

def digits (h r p : ℕ) : Word r :=
  univ.filter fun j => jacobiSym (D h j.val) p = 1

def Good (h r p : ℕ) : Prop := p ≠ 2 ∧ ∀ j : Fin r, ¬p ∣ D h j.val

def Rule.accept {C : Family} (R : Rule C) (p : ℕ) : Bool :=
  let h := Nat.log 2 p
  if Good h (R.width h) p then R.test h (digits h (R.width h) p) else false

def Rule.selected {C : Family} (R : Rule C) : Set ℕ :=
  {p | p.Prime ∧ R.accept p = true}

/-- The conditional prime estimate used in this development. The AP version
incorporates character orthogonality and removal of the logarithmic weight.
The deduction from the cyclotomic zero hypothesis is external. -/
def QuadraticEstimate : Prop :=
  ∀ A : ℕ, ∀ᶠ h : ℕ in atTop, ∀ (X q r : ℕ), 0 < q → q ≤ 2^(A*h) → 2*r ≤ h →
    ∀ w : ℕ → ℂ, Weight q w → ∀ J : Word r, J ≠ ∅ →
    ‖∑ p ∈ block h X, (∏ j ∈ J, (jacobiSym (D h j.val) p : ℂ)) * w p‖ ≤ (3/2:ℝ)^h

/-- Only a lower bound from the prime number theorem in fixed progressions is needed. -/
def PrimeSupply : Prop :=
  ∀ q a : ℕ, 0 < q → Nat.Coprime a q → ∀ u : ℝ, 1 < u → u < 2 →
  ∀ᶠ h : ℕ in atTop,
    u^h ≤ ((progression q a ((range (2^h)).filter Nat.Prime)).card : ℝ)

lemma block_data {p h X : ℕ} (hp : p ∈ block h X) :
    p.Prime ∧ Nat.log 2 p = h ∧ 2^h ≤ p ∧ p < 2^(h+1) := by
  obtain ⟨hp',rfl⟩ := mem_filter.mp hp
  have hpr : p.Prime := (mem_filter.mp hp').2
  exact ⟨hpr, rfl, Nat.pow_log_le_self _ hpr.ne_zero, Nat.lt_pow_succ_log_self (by decide) _⟩

lemma supply_many (S : PrimeSupply) :
    ∀ᶠ h : ℕ in atTop, h^3 < Nat.count Nat.Prime (2^h) := by
  have hh := S 1 0 (by decide) (by decide) (3/2) (by norm_num) (by norm_num)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 3 (show (1:ℝ) < 3/2 by norm_num)
  filter_upwards [hh, ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with h h1 h2
  rw [div_lt_iff₀ (by positivity : 0 < (3/2:ℝ)^h), one_mul] at h2
  have hcard := card_le_card (filter_subset (fun p : ℕ => p % 1 = 0 % 1) ((range (2^h)).filter Nat.Prime))
  rw [Nat.count_eq_card_filter_range]
  exact_mod_cast (h2.trans_le h1).trans_le (Nat.cast_le.mpr hcard)

/-- On all sufficiently large blocks every component prime is smaller than p. -/
lemma good_eventually (S : PrimeSupply) :
    ∀ᶠ h : ℕ in atTop, ∀ r X : ℕ, 2*r ≤ h → ∀ p ∈ block h X, Good h r p := by
  filter_upwards [supply_many S, eventually_ge_atTop 2] with h hh h2
  intro r X hr p hp
  obtain ⟨hpr,hl,hlo,_⟩ := block_data hp
  constructor
  · intro he
    rw [he, show Nat.log 2 2 = 1 by exact Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)] at hl
    omega
  · intro j hd
    obtain ⟨i,hi,hd'⟩ := (hpr.prime.dvd_finsetProd_iff _).mp hd
    have hlti := mem_range.mp hi
    have hj : j.val + 1 ≤ h := by have := j.isLt; omega
    have hidx : j.val*h^2 + i + 1 ≤ h^3 := by
      calc
        _ ≤ (j.val+1)*h^2 := by rw [add_mul, one_mul]; omega
        _ ≤ h*h^2 := Nat.mul_le_mul_right _ hj
        _ = _ := by ring
    have hn := Nat.nth_lt_of_lt_count (hidx.trans_lt hh)
    exact not_le_of_gt (hn.trans_le hlo) (Nat.le_of_dvd (Nat.prime_nth_prime _).pos hd')

lemma basis_digits {h r p : ℕ} (hp : p.Prime) (hg : Good h r p) (J : Word r) :
    (Walsh.basis J (digits h r p) : ℂ) =
      ∏ j ∈ J, (jacobiSym (D h j.val) p : ℂ) := by
  rw [Walsh.basis, Complex.ofReal_prod]
  refine prod_congr rfl fun j _ => ?_
  have hcop := (hp.coprime_iff_not_dvd.mpr (hg.2 j)).symm
  have hc : Int.gcd (D h j.val : ℤ) (p:ℤ) = 1 := hcop
  rcases jacobiSym.eq_one_or_neg_one hc with h1 | h1 <;>
    norm_num [Walsh.sign, digits, h1]

lemma weight_bound {q : ℕ} {w : ℕ → ℂ} (hw : Weight q w)
    {p h X : ℕ} (hp : p ∈ block h X) : ‖w p‖ ≤ (h:ℝ)+1 := by
  rcases hw with ⟨χ,rfl⟩ | ⟨a,_,rfl⟩ | ⟨χ,rfl⟩
  · obtain ⟨hpr,_,_,hu⟩ := block_data hp
    have h1 : (1:ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
    have h2 : (p:ℝ) ≤ (2:ℝ)^(h+1) := by exact_mod_cast hu.le
    rw [logWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h1)]
    calc
      _ ≤ Real.log p := mul_le_of_le_one_left (Real.log_nonneg h1) (χ.norm_le_one _)
      _ ≤ Real.log ((2:ℝ)^(h+1)) := Real.log_le_log (by linarith) h2
      _ = ((h:ℝ)+1) * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])
  · unfold apWeight
    split <;> simp
    positivity
  · exact (χ.norm_le_one _).trans (by simp)

lemma mass_bound {q : ℕ} {w : ℕ → ℂ} (hw : Weight q w) (h X : ℕ) :
    ∑ p ∈ block h X, ‖w p‖ ≤ 2*((h:ℝ)+1)*2^h := by
  have hsub : block h X ⊆ range (2^(h+1)) := fun _ hp => mem_range.mpr (block_data hp).2.2.2
  have hc : ((block h X).card : ℝ) ≤ (2:ℝ)^(h+1) := by
    have h' := card_le_card hsub
    rw [card_range] at h'
    exact_mod_cast h'
  calc
    _ ≤ ∑ _p ∈ block h X, ((h:ℝ)+1) := sum_le_sum fun _ hp => weight_bound hw hp
    _ = ((block h X).card : ℝ) * (h+1:ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2:ℝ)^(h+1) * (h+1:ℝ) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

end PrimePeriods
end

/-!
# From midpoint accuracy to prime discrepancy

Bounds are uniform for every integer A. The saving exponent is chosen
*before* A. Using a slightly smaller exponent absorbs polynomial losses.
-/

noncomputable section
namespace PrimePeriods
open Finset Filter
open scoped Topology Classical

variable {C : Family} {R : Rule C}

/-- Lemma 5 in dyadic form, allowing a slightly smaller exponent to
absorb the implicit constant and the floor in k. -/
def GridBound (R : Rule C) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ᶠ h : ℕ in atTop, |R.beta h - R.value| ≤ γ^h

theorem GridBound.tendsto (g : GridBound R) :
    Tendsto R.beta atTop (𝓝 R.value) := by
  obtain ⟨γ,hγ,hu,h⟩ := g
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) h
    (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.le hu)

theorem GridBound.range (g : GridBound R) : R.value ∈ Set.Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto g.tendsto (Eventually.of_forall fun _ => Walsh.mean_bounds _)

def errorSum (R : Rule C) (a : ℝ) (s : Finset ℕ) (w : ℕ → ℂ) : ℂ :=
  ∑ p ∈ s, ((bit (R.accept p) - a : ℝ) : ℂ) * w p

lemma errorSum_trivial {q : ℕ} {w : ℕ → ℂ} (hw : Weight q w)
    (g : GridBound R) (h X : ℕ) :
    ‖errorSum R R.value (block h X) w‖ ≤ 2*((h:ℝ)+1)*2^h := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (mass_bound hw h X))
  refine sum_le_sum fun p _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_of_le_one_left (norm_nonneg _)
  have ⟨ha,hb⟩ := g.range
  have ⟨hc,hd⟩ := bit_bounds (R.accept p)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma errorSum_change {q h X : ℕ} {w : ℕ → ℂ} (hw : Weight q w)
    {a b : ℝ} (R : Rule C) :
    ‖errorSum R a (block h X) w‖ ≤
      ‖errorSum R b (block h X) w‖ + |b-a| * (2*((h:ℝ)+1)*2^h) := by
  have he : errorSum R a (block h X) w =
      errorSum R b (block h X) w + ((b-a : ℝ) : ℂ) * (∑ p ∈ block h X, w p) := by
    unfold errorSum
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    push_cast
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (mass_bound hw h X)) (abs_nonneg _)

/-- The nonconstant part costs at most (9/5)^h. -/
theorem centered_block (S : PrimeSupply) (Q : QuadraticEstimate) (R : Rule C) (A : ℕ) :
    ∀ᶠ h : ℕ in atTop, ∀ X q : ℕ, 0 < q → q ≤ 2^(A*h) →
    ∀ w : ℕ → ℂ, Weight q w →
      ‖errorSum R (R.beta h) (block h X) w‖ ≤ (9/5:ℝ)^h := by
  filter_upwards [good_eventually S, Q A] with h hg hq
  intro X q hpos hle w hw
  have good := hg _ X (R.width_bound h)
  have he : errorSum R (R.beta h) (block h X) w =
      ∑ p ∈ block h X, ((bit (R.test h (digits h (R.width h) p)) -
        Walsh.mean (R.test h) : ℝ) : ℂ) * w p := by
    refine sum_congr rfl fun p hp => ?_
    unfold Rule.accept
    dsimp only
    rw [(block_data hp).2.1, if_pos (good p hp)]
    rfl
  rw [he, show (9/5:ℝ) = 6/5 * (3/2) by norm_num, mul_pow]
  apply Walsh.discrepancy _ _ _ _ (R.width_bound h) (by positivity)
  intro J hJ
  refine le_trans (le_of_eq ?_) (hq X q _ hpos hle (R.width_bound h) w hw J hJ)
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [basis_digits (block_data hp).1 (good p hp)]

/-- A common exponential base, independent of the growth allowance A. -/
theorem local_estimate (S : PrimeSupply) (Q : QuadraticEstimate) (g : GridBound R) :
    ∃ ρ : ℝ, 9/5 ≤ ρ ∧ ρ < 2 ∧ ∀ A : ℕ, ∀ᶠ h : ℕ in atTop,
      ∀ X q : ℕ, 0 < q → q ≤ 2^(A*h) → ∀ w : ℕ → ℂ, Weight q w →
      ‖errorSum R R.value (block h X) w‖ ≤ 3*((h:ℝ)+1)*ρ^h := by
  obtain ⟨γ,hγ,hu,hgrid⟩ := g
  let ρ := max (9/5:ℝ) (2*γ)
  have hl : 9/5 ≤ ρ := le_max_left _ _
  have hr : 2*γ ≤ ρ := le_max_right _ _
  refine ⟨ρ, hl, max_lt (by norm_num) (by linarith), fun A => ?_⟩
  filter_upwards [centered_block S Q R A, hgrid] with h hc hb
  intro X q hq hle w hw
  refine (errorSum_change (b := R.beta h) hw R).trans ?_
  have h1 := (hc X q hq hle w hw).trans (pow_le_pow_left₀ (by norm_num) hl h)
  have h2 := mul_le_mul_of_nonneg_right hb (show 0 ≤ 2*((h:ℝ)+1)*2^h by positivity)
  have h3 := pow_le_pow_left₀ (by positivity : 0 ≤ 2*γ) hr h
  have hrp : 0 < ρ := by linarith
  calc
    _ ≤ ρ^h + γ^h * (2*((h:ℝ)+1)*2^h) := add_le_add h1 h2
    _ = ρ^h + 2*((h:ℝ)+1)*(2*γ)^h := by rw [mul_pow]; ring
    _ ≤ ρ^h + 2*((h:ℝ)+1)*ρ^h := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (pow_nonneg hrp.le h)]

lemma log_tends : Tendsto (Nat.log 2) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (2^n)] with X hX
  exact Nat.le_log_of_pow_le (by decide) hX

lemma small_scale {ρ : ℝ} (hl : 9/5 ≤ ρ) {h H : ℕ} (hh : 2*h ≤ H) :
    (2:ℝ)^h ≤ ρ^H := by
  calc
    _ ≤ (ρ^2)^h := pow_le_pow_left₀ (by norm_num) (by nlinarith) h
    _ = ρ^(2*h) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hh

lemma adjust_modulus {X A h q : ℕ} (hq : q ≤ X^A) (hh : Nat.log 2 X < 2*h) :
    q ≤ 2^((2*A)*h) := by
  calc
    _ ≤ X^A := hq
    _ ≤ (2^(2*h))^A := Nat.pow_le_pow_left (Nat.lt_pow_of_log_lt (by decide) hh).le A
    _ = _ := by rw [← pow_mul]; ring_nf

theorem global_estimate (S : PrimeSupply) (Q : QuadraticEstimate) (g : GridBound R) :
    ∃ ρ : ℝ, 1 < ρ ∧ ρ < 2 ∧ ∀ A : ℕ, ∀ᶠ X : ℕ in atTop,
      ∀ q : ℕ, 0 < q → q ≤ X^A → ∀ w : ℕ → ℂ, Weight q w →
      ‖errorSum R R.value (primes X) w‖ ≤
        3*((Nat.log 2 X:ℝ)+1)^2 * ρ^(Nat.log 2 X) := by
  obtain ⟨ρ,hl,hu,hρ⟩ := local_estimate S Q g
  have hρ1 : 1 < ρ := by linarith
  refine ⟨ρ,hρ1,hu,fun A => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hρ (2*A))
  filter_upwards [log_tends.eventually (eventually_ge_atTop (2*N))] with X hX
  intro q hq hle w hw
  let H := Nat.log 2 X
  have hbig : 2*N ≤ H := hX
  have hblock (h : ℕ) (hh : h ∈ range (H+1)) :
      ‖errorSum R R.value (block h X) w‖ ≤ 3*((H:ℝ)+1)*ρ^H := by
    have hh' : h ≤ H := Nat.le_of_lt_succ (mem_range.mp hh)
    have hpos : 0 < ρ := by linarith
    by_cases hsmall : 2*h ≤ H
    · refine (errorSum_trivial hw g h X).trans ?_
      have hc : 2*((h:ℝ)+1) ≤ 3*((H:ℝ)+1) := by
        have hcast : (h:ℝ) ≤ H := by exact_mod_cast hh'
        linarith
      exact mul_le_mul hc (small_scale hl hsmall) (by positivity) (by positivity)
    · have hq' := adjust_modulus hle (lt_of_not_ge hsmall)
      refine (hN h (by omega) X q hq hq' w hw).trans ?_
      gcongr
      exact hρ1.le
  have hmem : ∀ p ∈ primes X, Nat.log 2 p ∈ range (H+1) := by
    intro p hp
    have hpX := mem_range.mp (mem_filter.mp hp).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_of_lt_succ hpX)))
  have he : (∑ h ∈ range (H+1), errorSum R R.value (block h X) w) =
      errorSum R R.value (primes X) w :=
    sum_fiberwise_of_maps_to hmem _
  rw [← he]
  calc
    _ ≤ ∑ h ∈ range (H+1), ‖errorSum R R.value (block h X) w‖ := norm_sum_le _ _
    _ ≤ ∑ _h ∈ range (H+1), 3*((H:ℝ)+1)*ρ^H := sum_le_sum hblock
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range]; push_cast; dsimp [H]; ring

/-- Absorb the quadratic polynomial into a slightly larger base. -/
lemma polynomial_slack {ρ σ : ℝ} (hr : 0 < ρ) (hs : ρ < σ) :
    ∀ᶠ n : ℕ in atTop, 3*((n:ℝ)+1)^2 * ρ^n ≤ σ^n := by
  have hσ := hr.trans hs
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (show 0 ≤ ρ/σ by positivity) ((div_lt_one hσ).mpr hs)
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/12 by norm_num)),
    eventually_ge_atTop 1] with n hn hn1
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  rw [div_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)] at hn
  have hm : 3*((n:ℝ)+1)^2 ≤ 12*(n:ℝ)^2 := by nlinarith
  exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ ρ^n)).trans (by linarith)

def UniformSaving (R : Rule C) (σ : ℝ) : Prop :=
  ∀ A : ℕ, ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ X^A →
    ∀ w : ℕ → ℂ, Weight q w → ‖errorSum R R.value (primes X) w‖ ≤ σ^(Nat.log 2 X)

theorem dyadic_saving (S : PrimeSupply) (Q : QuadraticEstimate) (g : GridBound R) :
    ∃ σ : ℝ, 1 < σ ∧ σ < 2 ∧ UniformSaving R σ := by
  obtain ⟨ρ,hl,hu,he⟩ := global_estimate S Q g
  obtain ⟨σ,hs,ht⟩ := exists_between hu
  refine ⟨σ,hl.trans hs,ht,fun A => ?_⟩
  filter_upwards [he A, log_tends.eventually (polynomial_slack (by linarith : 0 < ρ) hs)]
    with X hX hx
  exact fun q hq hle w hw => (hX q hq hle w hw).trans hx

/-- Equation (1), with a real exponent A and a saving independent of A. -/
def PowerSaving (R : Rule C) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ A : ℝ, 0 < A → ∀ᶠ X : ℕ in atTop,
    ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (X:ℝ)^A → ∀ χ : DirichletCharacter ℂ q,
      ‖errorSum R R.value (primes X) (logWeight χ)‖ ≤ (X:ℝ)^((1:ℝ)-δ)

theorem power_saving (S : PrimeSupply) (Q : QuadraticEstimate) (g : GridBound R) :
    PowerSaving R := by
  obtain ⟨σ,hl,hu,he⟩ := dyadic_saving S Q g
  have h2 : (1:ℝ) < 2 := by norm_num
  have hs : 0 < σ := by linarith
  have hl' := Real.logb_pos h2 hl
  have hu' := Real.logb_lt_logb h2 hs hu
  rw [Real.logb_self_eq_one h2] at hu'
  refine ⟨1-Real.logb 2 σ, by linarith, by linarith, fun A _ => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt A
  filter_upwards [he n, eventually_ge_atTop 1] with X hX hx
  intro q hq hbound χ
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hb := hbound.trans (Real.rpow_le_rpow_of_exponent_le hx' hn.le)
  rw [Real.rpow_natCast] at hb
  refine (hX q hq (by exact_mod_cast hb) _ (.inl ⟨χ,rfl⟩)).trans ?_
  rw [sub_sub_cancel]
  have hpow : (2:ℝ)^Nat.log 2 X ≤ X := by
    exact_mod_cast Nat.pow_log_le_self 2 (show X ≠ 0 by omega)
  calc
    _ = ((2:ℝ)^Nat.log 2 X) ^ Real.logb 2 σ := by
      rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hs]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hpow hl'.le

end PrimePeriods
end

/-!
# The classification, conditional on the arithmetic and geometric inputs

Density uses ordinary, unweighted counts. A zero denominator at an initial
cutoff is harmless because we prove eventual positivity.
-/

noncomputable section
namespace PrimePeriods
open Finset Filter
open scoped Topology Classical

variable {C : Family} {R : Rule C}

def denom (q a X : ℕ) : ℝ := ((progression q a (primes X)).card : ℝ)

def numerator (R : Rule C) (q a X : ℕ) : ℝ :=
  (((progression q a (primes X)).filter fun p => R.accept p = true).card : ℝ)

def DensityIn (R : Rule C) (q a : ℕ) (α : ℝ) : Prop :=
  Tendsto (fun X => numerator R q a X / denom q a X) atTop (𝓝 α)

def Density (R : Rule C) (α : ℝ) := DensityIn R 1 0 α

def AllDensities (R : Rule C) (α : ℝ) : Prop :=
  ∀ q a : ℕ, 0 < q → Nat.Coprime a q → DensityIn R q a α

lemma all_to_density {α : ℝ} (ha : AllDensities R α) : Density R α :=
  ha 1 0 (by decide) (by decide)

theorem density_unique {x y : ℝ} (hx : Density R x) (hy : Density R y) : x = y :=
  tendsto_nhds_unique hx hy

lemma ap_error (R : Rule C) (q a X : ℕ) :
    ‖errorSum R R.value (primes X) (apWeight q a)‖ =
      |numerator R q a X - R.value * denom q a X| := by
  let s := progression q a (primes X)
  have hc : ∑ p ∈ s, bit (R.accept p) = numerator R q a X := by
    unfold numerator
    rw [← sum_boole]
    rfl
  have he : errorSum R R.value (primes X) (apWeight q a) =
      ((∑ p ∈ s, (bit (R.accept p) - R.value) : ℝ) : ℂ) := by
    unfold errorSum
    dsimp [s, progression]
    rw [sum_filter, Complex.ofReal_sum]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : p % q = a % q <;> simp [apWeight, h]
  rw [he, Complex.norm_real, Real.norm_eq_abs, sum_sub_distrib, hc, sum_const,
    nsmul_eq_mul, mul_comm _ R.value]
  rfl

lemma lower_count (S : PrimeSupply) {q a : ℕ} (hq : 0 < q) (ha : Nat.Coprime a q)
    {u : ℝ} (hu : 1 < u) (hu' : u < 2) :
    ∀ᶠ X : ℕ in atTop, u^(Nat.log 2 X) ≤ denom q a X := by
  filter_upwards [log_tends.eventually (S q a hq ha u hu hu'), eventually_ge_atTop 1] with X hc hX
  refine hc.trans ?_
  unfold denom
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hp',hap⟩ := mem_filter.mp hp
  obtain ⟨hpr,hprime⟩ := mem_filter.mp hp'
  have hlt := (mem_range.mp hpr).trans_le (Nat.pow_log_le_self 2 (show X ≠ 0 by omega))
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hprime⟩,hap⟩

theorem densities (S : PrimeSupply) (Q : QuadraticEstimate) (g : GridBound R) :
    AllDensities R R.value := by
  intro q a hq ha
  obtain ⟨σ,hl,hu,he⟩ := dyadic_saving S Q g
  obtain ⟨u,hs,ht⟩ := exists_between hu
  have hs0 : 0 < σ := by linarith
  have hu0 := hs0.trans hs
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ σ/u by positivity) ((div_lt_one hu0).mpr hs)).comp log_tends
  unfold DensityIn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
  filter_upwards [he 1, lower_count S hq ha (hl.trans hs) ht, eventually_ge_atTop q]
    with X hX hd hx
  have hab := hX q hq (by simpa using hx) _ (.inr (.inl ⟨a,ha,rfl⟩))
  rw [ap_error] at hab
  have hd0 : 0 < denom q a X := (pow_pos hu0 _).trans_le hd
  rw [Real.norm_eq_abs, div_sub' hd0.ne', abs_div, abs_of_pos hd0]
  simp only [Function.comp_apply, div_pow]
  rw [mul_comm (denom q a X) R.value]
  exact div_le_div₀ (by positivity) hab (by positivity) hd

/-- The geometric work left to identify a mathematical class of periods.
No prime selector, character, prime density or prime limit occurs in either field. -/
structure Geometry (C : Family) (P : ℝ → Prop) : Prop where
  representation : ∀ α ∈ Set.Icc (0:ℝ) 1, P α ↔ ∃ R : Rule C, R.value = α
  grid : ∀ R : Rule C, GridBound R

/-- The density assertion of Theorem 1. Specialize C to ordinary, bounded
or unrestricted and supply the corresponding real period predicate P. -/
theorem classification {P : ℝ → Prop} (G : Geometry C P)
    (S : PrimeSupply) (Q : QuadraticEstimate) {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1) :
    P α ↔ ∃ R : Rule C, Density R α := by
  rw [G.representation α hα]
  constructor
  · rintro ⟨R,rfl⟩
    exact ⟨R, all_to_density (densities S Q (G.grid R))⟩
  · rintro ⟨R,hR⟩
    exact ⟨R, density_unique (all_to_density (densities S Q (G.grid R))) hR⟩

theorem classification_strong {P : ℝ → Prop} (G : Geometry C P)
    (S : PrimeSupply) (Q : QuadraticEstimate) {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1) :
    P α ↔ ∃ R : Rule C, AllDensities R α ∧ PowerSaving R := by
  constructor
  · intro h
    obtain ⟨R,rfl⟩ := (G.representation α hα).mp h
    exact ⟨R, densities S Q (G.grid R), power_saving S Q (G.grid R)⟩
  · rintro ⟨R,ha,_⟩
    exact (classification G S Q hα).mpr ⟨R,all_to_density ha⟩

end PrimePeriods
end

/-!
# A rule-independent form of the prime hypothesis

The estimate below only concerns a single arbitrary odd squarefree integer
m, a modulus q < m, and a twisted prime sum. In particular it says nothing
about the blocks D, the digit tests, the period classes, or any density.
-/
noncomputable section
namespace PrimePeriods
open Finset Filter
open scoped Topology Classical

/-- A square-root estimate with any fixed polynomial loss in h.
For h ≥ 1 and m ≤ 2^(h^4) this is the form needed from §7. This covers
weighted and unweighted character sums, as well as unweighted
progression sums. This is an analytic hypothesis, not a definition of ERH. -/
def JacobiPNT : Prop :=
  ∃ (B : ℝ) (k : ℕ), 0 < B ∧ ∀ᶠ h : ℕ in atTop,
    ∀ X q m : ℕ, 0 < q → q < m → m ≤ 2^(h^4) → Odd m → Squarefree m →
    ∀ w : ℕ → ℂ, Weight q w →
      ‖∑ p ∈ block h X, (jacobiSym (m:ℤ) p : ℂ) * w p‖ ≤
        B * (h:ℝ)^k * (Real.sqrt 2)^h

lemma sqfree_product {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hp : ∀ i ∈ s, (f i).Prime) (hi : Set.InjOn f s) :
    Squarefree (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hp' : ∀ i ∈ s, (f i).Prime := fun i h => hp i (mem_insert_of_mem h)
    have hpa := hp a (mem_insert_self _ _)
    rw [prod_insert ha, Nat.squarefree_mul_iff]
    refine ⟨Nat.coprime_prod_right_iff.mpr ?_, hpa.prime.squarefree,
      ih hp' (hi.mono (by intro i h; exact mem_insert_of_mem h))⟩
    intro i h
    apply (Nat.coprime_primes hpa (hp' i h)).mpr
    intro he
    have e : a = i := hi (mem_insert_self _ _) (mem_insert_of_mem h) he
    exact ha (e.symm ▸ h)

def atom {r : ℕ} (h : ℕ) (u : Fin r × ℕ) :=
  Nat.nth Nat.Prime (u.1.val*h^2+u.2+1)

lemma atom_injective {h r : ℕ} (J : Word r) :
    Set.InjOn (atom (r := r) h) (↑(J ×ˢ range (h^2) : Finset (Fin r × ℕ))) := by
  rintro ⟨j,i⟩ hji ⟨k,l⟩ hkl he
  have hi := mem_range.mp (mem_product.mp hji).2
  have hl := mem_range.mp (mem_product.mp hkl).2
  have hpos : 0 < h^2 := by omega
  have hh : j.val*h^2+i = k.val*h^2+l :=
    Nat.add_right_cancel ((Nat.nth_strictMono Nat.infinite_setOf_prime).injective he)
  have hil := congrArg (fun n => n % (h^2)) hh

  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hl] at hil
  change i = l at hil
  subst l
  exact Prod.ext (Fin.ext (Nat.mul_right_cancel hpos (Nat.add_right_cancel hh))) rfl

/-- Distinct block coordinates give a squarefree product, with lower and
upper bounds strong enough to rule out cancellation by the small modulus. -/
theorem product_data {h r : ℕ} (hr : 2*r ≤ h)
    (hmany : h^3 < Nat.count Nat.Prime (2^h)) (J : Word r) (hne : J ≠ ∅) :
    let m := ∏ j ∈ J, D h j.val
    Odd m ∧ Squarefree m ∧ 2^(h^2) ≤ m ∧ m ≤ 2^(h^4) := by
  let s := J ×ˢ range (h^2)
  have he : (∏ j ∈ J, D h j.val) = ∏ u ∈ s, atom h u := by
    rw [show s = J ×ˢ range (h^2) from rfl, prod_product]
    rfl
  dsimp only
  rw [he]
  have hp (u : Fin r × ℕ) : (atom h u).Prime := Nat.prime_nth_prime _
  have hlo (u : Fin r × ℕ) : 3 ≤ atom h u := by
    unfold atom
    exact le_trans (by omega) (Nat.add_two_le_nth_prime _)
  have hhi (u : Fin r × ℕ) (hu : u ∈ s) : atom h u ≤ 2^h := by
    have hi := mem_range.mp (mem_product.mp hu).2
    have hj : u.1.val + 1 ≤ h := by have := u.1.isLt; omega
    apply le_of_lt
    apply Nat.nth_lt_of_lt_count
    refine lt_of_le_of_lt ?_ hmany
    calc
      _ ≤ (u.1.val+1)*h^2 := by rw [add_mul, one_mul]; omega
      _ ≤ h*h^2 := Nat.mul_le_mul_right _ hj
      _ = _ := by ring
  have hc : s.card = J.card * h^2 := by simp [s]
  refine ⟨Nat.coprime_two_left.mp (Nat.coprime_prod_right_iff.mpr ?_),
    sqfree_product _ _ (fun u _ => hp u) (atom_injective J), ?_, ?_⟩
  · intro u _
    exact (Nat.coprime_primes Nat.prime_two (hp u)).mpr (by have := hlo u; omega)
  · have hj : 1 ≤ J.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
    calc
      _ ≤ (2:ℕ)^s.card := by
        apply Nat.pow_le_pow_right (by decide)
        rw [hc]
        simpa using Nat.mul_le_mul_right (h^2) hj
      _ = ∏ _u ∈ s, (2:ℕ) := (prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun u _ => le_trans (by decide) (hlo u)
  · have hj : J.card ≤ h := by
      have hh := card_le_univ J
      rw [Fintype.card_fin] at hh
      omega
    calc
      _ ≤ ∏ _u ∈ s, (2:ℕ)^h := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) hhi
      _ = 2^(h*(J.card*h^2)) := by rw [prod_const, ← pow_mul, hc]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        calc
          _ ≤ h*(h*h^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hj)
          _ = _ := by ring

lemma jacobi_prod {r : ℕ} (h p : ℕ) (J : Word r) :
    (∏ j ∈ J, (jacobiSym (D h j.val) p : ℂ)) =
      (jacobiSym ((∏ j ∈ J, D h j.val : ℕ) : ℤ) p : ℂ) := by
  induction J using Finset.induction_on with
  | empty => simp [jacobiSym.one_left]
  | @insert a t ha ih =>
    rw [prod_insert ha, prod_insert ha, ih, Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]

theorem quadratic_of_jacobi (S : PrimeSupply) (Jp : JacobiPNT) : QuadraticEstimate := by
  obtain ⟨B,k,hB,he⟩ := Jp
  have hs : Real.sqrt 2 < 3/2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one k
    (by positivity : 0 ≤ Real.sqrt 2 / (3/2)) ((div_lt_one (by norm_num)).mpr hs)).const_mul B
  rw [mul_zero] at ht
  intro A
  filter_upwards [he, supply_many S, eventually_gt_atTop A,
    ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with h hh hmany ha hb
  intro X q r hq hle hr w hw J hne
  obtain ⟨ho,hf,hlo,hhi⟩ := product_data hr hmany J hne
  have hstep : A*h < h^2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right ha (by omega)
  have hlt := (hle.trans_lt (Nat.pow_lt_pow_right (by decide) hstep)).trans_le hlo
  simp_rw [jacobi_prod]
  refine (hh X q _ hq hlt hhi ho hf w hw).trans ?_
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_one (by positivity)] at hb
  simpa only [mul_assoc] using hb.le

/-- The entry point using only the general Jacobi estimate on the analytic side,
together with prime supply and the two deterministic geometric inputs. -/
theorem prime_periods {C : Family} {P : ℝ → Prop} (G : Geometry C P)
    (S : PrimeSupply) (Jp : JacobiPNT) {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1) :
    (P α ↔ ∃ R : Rule C, Density R α) ∧
    (P α ↔ ∃ R : Rule C, AllDensities R α ∧ PowerSaving R) := by
  have Q := quadratic_of_jacobi S Jp
  exact ⟨classification G S Q hα, classification_strong G S Q hα⟩

end PrimePeriods
end

/-!
# Partial summation in a half-plane

Ordered sums need not be absolutely summable there. Instead we apply
the Weierstrass theorem to the series after summation by parts.
-/

noncomputable section
namespace PrimePeriods.Abel
open Finset Filter
open scoped Topology

def half (c : ℝ) : Set ℂ := {s | c < s.re}
lemma open_half (c : ℝ) : IsOpen (half c) := isOpen_lt continuous_const Complex.continuous_re

def partialSum (a : ℕ → ℂ) (n : ℕ) := ∑ m ∈ range (n+1), a m
def factor (n : ℕ) (s : ℂ) : ℂ := (n : ℂ)^(-s)
def term (a : ℕ → ℂ) (n : ℕ) (s : ℂ) :=
  partialSum a n * (factor n s - factor (n+1) s)
def series (a : ℕ → ℂ) (s : ℂ) := ∑' n, term a n s

lemma by_parts (a : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    ∑ n ∈ range (N+1), a n * factor n s =
      (∑ n ∈ range N, term a n s) + partialSum a N * factor N s := by
  induction N with
  | zero => simp [partialSum]
  | succ N ih =>
    have hs : partialSum a (N+1) = partialSum a N + a (N+1) := by
      unfold partialSum
      rw [sum_range_succ]
    rw [sum_range_succ, ih, sum_range_succ, term, hs]
    ring

variable {c t : ℝ} {a : ℕ → ℂ} {s : ℂ}

lemma ne_zero (hc : 0 < c) (hs : s ∈ half c) : s ≠ 0 := by
  have hh : c < s.re := hs
  intro he
  rw [he,Complex.zero_re] at hh
  linarith

lemma hol_factor (hc : 0 < c) (n : ℕ) : DifferentiableOn ℂ (factor n) (half c) :=
  differentiableOn_id.neg.const_cpow (.inr fun _ hs => neg_ne_zero.mpr (ne_zero hc hs))

lemma norm_factor {n : ℕ} (hn : 0 < n) (s : ℂ) :
    ‖factor n s‖ = (n:ℝ)^(-s.re) := by
  rw [factor, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]

lemma difference (hc : 0 < c) (hs : s ∈ half c) {n : ℕ} (hn : 0 < n) :
    ‖factor n s - factor (n+1) s‖ ≤ ‖s‖ * (n:ℝ)^(-c-1) := by
  let f (x : ℝ) := (x : ℂ)^(-s)
  let df (x : ℝ) := (-s)*(x:ℂ)^(-s-1)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hd : ∀ x ∈ Set.Ici (n:ℝ), HasDerivWithinAt f (df x) (Set.Ici (n:ℝ)) x := by
    intro x hx
    exact (hasDerivAt_ofReal_cpow_const (hn0.trans_le hx).ne'
      (neg_ne_zero.mpr (ne_zero hc hs))).hasDerivWithinAt
  have hb : ∀ x ∈ Set.Ici (n:ℝ), ‖df x‖ ≤ ‖s‖ * (n:ℝ)^(-c-1) := by
    intro x hx
    have hre : c < s.re := hs
    have hnx : (n:ℝ) ≤ x := hx
    rw [show df x = _ from rfl, norm_mul, norm_neg,
      Complex.norm_cpow_eq_rpow_re_of_pos (hn0.trans_le hnx),
      Complex.sub_re, Complex.neg_re, Complex.one_re]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (Real.rpow_le_rpow_of_nonpos hn0 hnx (by linarith : -s.re-1 ≤ 0)).trans
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Ici _)
    (show (n:ℝ)+1 ∈ Set.Ici (n:ℝ) by simp) (Set.self_mem_Ici)
  simpa [f,factor, Real.norm_eq_abs] using h

/-- An asymptotic upper bound for the coefficient partial sums. -/
def Growth (a : ℕ → ℂ) (t : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ‖partialSum a n‖ ≤ (n:ℝ)^t

lemma majorant (ha : Growth a t) (ht : t < c) (M : ℝ) :
    Summable fun n : ℕ => ‖partialSum a n‖ * M * (n:ℝ)^(-c-1) := by
  have hm := (Real.summable_nat_rpow.mpr (show t+(-c-1) < -1 by linarith)).mul_right |M|
  apply Summable.of_norm_bounded_eventually hm
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ha, eventually_gt_atTop 0] with n hh hn
  have hn' : 0 < (n:ℝ) := by positivity
  simp only [norm_mul, norm_norm, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hn' (-c-1)), Real.rpow_add hn']
  rw [mul_right_comm _ |M|, abs_of_nonneg (norm_nonneg _)]
  gcongr

lemma term_bound (hz : a 0 = 0) (hc : 0 < c) (hs : s ∈ half c)
    {M : ℝ} (hM : ‖s‖ ≤ M) (n : ℕ) :
    ‖term a n s‖ ≤ ‖partialSum a n‖ * M * (n:ℝ)^(-c-1) := by
  by_cases hn : n = 0
  · simp [hn,term,partialSum,hz]
  rw [term, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((difference hc hs (Nat.pos_of_ne_zero hn)).trans
    (mul_le_mul_of_nonneg_right hM (by positivity))) (norm_nonneg _)

lemma hol_series (hz : a 0 = 0) (ha : Growth a t) (ht : t < c) (hc : 0 < c) :
    DifferentiableOn ℂ (series a) (half c) := by
  intro s hs
  let V := half c ∩ {z : ℂ | ‖z‖ < ‖s‖+1}
  have ho : IsOpen V := (open_half c).inter (isOpen_lt continuous_norm continuous_const)
  have hm : s ∈ V := ⟨hs, by simp⟩
  have hd : DifferentiableOn ℂ (series a) V := by
    refine Complex.differentiableOn_tsum_of_summable_norm (F := term a)
      (majorant ha ht (‖s‖+1)) ?_ ho ?_
    · intro n
      exact ((differentiableOn_const (partialSum a n)).mul ((hol_factor hc n).sub (hol_factor hc (n+1)))).mono
        Set.inter_subset_left
    · intro n w hw
      exact term_bound hz hc hw.1 (le_of_lt hw.2) n
  exact (hd.differentiableAt (ho.mem_nhds hm)).differentiableWithinAt

theorem limit (hz : a 0 = 0) (ha : Growth a t) (ht : t < c) (hc : 0 < c)
    (hs : s ∈ half c) :
    Tendsto (fun N => ∑ n ∈ range (N+1), a n * factor n s) atTop (𝓝 (series a s)) := by
  have hre : c < s.re := hs
  have hsmall : Tendsto (fun n => partialSum a n * factor n s) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hl := (tendsto_rpow_neg_atTop (show 0 < s.re-t by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hl
    filter_upwards [ha, eventually_gt_atTop 0] with n hn hn0
    simp only [Function.comp_apply, norm_mul, norm_factor hn0]
    rw [show -(s.re-t) = t + -s.re by ring, Real.rpow_add (by positivity)]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  have hh : Summable fun n => term a n s :=
    .of_norm_bounded (majorant ha ht ‖s‖) (term_bound hz hc hs le_rfl)
  simp_rw [by_parts]
  simpa only [add_zero,series] using hh.hasSum.tendsto_sum_nat.add hsmall

end PrimePeriods.Abel
end

/-!
# Equation (2) with the branch specified in the paper

The finite product is written as the exponential of its finite logarithm.
The logarithm of each local factor is identified with its power series.
-/

noncomputable section
namespace PrimePeriods
open Finset Filter Abel
open scoped Topology Classical
variable {C : Family} {R : Rule C} {q : ℕ}

namespace Euler

def localArg (χ : DirichletCharacter ℂ q) (p : ℕ) (s : ℂ) : ℂ :=
  χ (p : ZMod q) * factor p s

def localLog (χ : DirichletCharacter ℂ q) (p : ℕ) (s : ℂ) : ℂ :=
  -Complex.log (1 - localArg χ p s)

/-- The exponent in (2) is α minus the indicator. The minus sign
is incorporated in localLog. -/
def logProduct (R : Rule C) (α : ℝ) (χ : DirichletCharacter ℂ q) (s : ℂ) (X : ℕ) : ℂ :=
  ∑ p ∈ primes X, ((bit (R.accept p) - α : ℝ) : ℂ) * localLog χ p s

def finiteProduct (R : Rule C) (α : ℝ) (χ : DirichletCharacter ℂ q) (s : ℂ) (X : ℕ) : ℂ :=
  Complex.exp (logProduct R α χ s X)

def coefficient (R : Rule C) (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if n.Prime then ((bit (R.accept n) - R.value : ℝ) : ℂ) * χ (n : ZMod q) else 0

def higher (R : Rule C) (χ : DirichletCharacter ℂ q) (p : ℕ) (s : ℂ) : ℂ :=
  if p.Prime then ((bit (R.accept p) - R.value : ℝ) : ℂ) *
    (localLog χ p s - localArg χ p s) else 0

variable {c t : ℝ} {s : ℂ} {p : ℕ}

lemma arg_bound (χ : DirichletCharacter ℂ q) (hp : p.Prime) (hs : s ∈ half c) :
    ‖localArg χ p s‖ ≤ (p:ℝ)^(-c) := by
  have hre : c < s.re := hs
  rw [localArg, norm_mul, norm_factor hp.pos]
  refine (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) (by linarith)

lemma arg_uniform (χ : DirichletCharacter ℂ q) (hp : p.Prime) (hc : 0 < c)
    (hs : s ∈ half c) : ‖localArg χ p s‖ ≤ (2:ℝ)^(-c) :=
  (arg_bound χ hp hs).trans
    (Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le) (by linarith))

lemma arg_lt_one (χ : DirichletCharacter ℂ q) (hp : p.Prime) (hc : 0 < c)
    (hs : s ∈ half c) : ‖localArg χ p s‖ < 1 :=
  (arg_uniform χ hp hc hs).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

theorem log_branch (χ : DirichletCharacter ℂ q) (hp : p.Prime) (hs : 0 < s.re) :
    HasSum (fun n : ℕ => localArg χ p s ^ n / (n:ℂ)) (localLog χ p s) :=
  Complex.hasSum_taylorSeries_neg_log
    (arg_lt_one χ hp (show 0 < s.re/2 by linarith) (show s ∈ half (s.re/2) from by
      change s.re/2 < s.re; linarith))

lemma hol_higher (R : Rule C) (χ : DirichletCharacter ℂ q) (hc : 0 < c) (n : ℕ) :
    DifferentiableOn ℂ (higher R χ n) (half c) := by
  change DifferentiableOn ℂ (fun s => higher R χ n s) (half c)
  by_cases hn : n.Prime
  · have hd : DifferentiableOn ℂ (localArg χ n) (half c) :=
      (differentiableOn_const _).mul (hol_factor hc n)
    have hl : DifferentiableOn ℂ (localLog χ n) (half c) := by
      refine (((differentiableOn_const (1:ℂ)).sub hd).clog ?_).neg
      intro z hz
      rw [sub_eq_add_neg]
      exact Complex.mem_slitPlane_of_norm_lt_one (by rw [Pi.neg_apply, norm_neg]; exact arg_lt_one χ hn hc hz)
    simp only [higher,if_pos hn]
    exact (differentiableOn_const _).mul (hl.sub hd)
  · simp only [higher,if_neg hn]
    exact differentiableOn_const _

def major (c : ℝ) (n : ℕ) := (n:ℝ)^(-c*2) * (1-(2:ℝ)^(-c))⁻¹ / 2

lemma major_sum (hc : 1/2 < c) : Summable (major c) :=
  ((Real.summable_nat_rpow.mpr (show -c*2 < -1 by linarith)).mul_right _).div_const _

lemma higher_bound (g : GridBound R) (χ : DirichletCharacter ℂ q) (hc : 0 < c)
    (n : ℕ) (w : ℂ) (hw : w ∈ half c) : ‖higher R χ n w‖ ≤ major c n := by
  have hc' : (2:ℝ)^(-c) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hc0 := sub_pos.mpr hc'
  unfold higher major
  split
  · rename_i hn
    have hu := arg_uniform χ hn hc hw
    have ht := arg_bound χ hn hw
    have h1 := arg_lt_one χ hn hc hw
    have hcoef : |bit (R.accept n) - R.value| ≤ 1 := by
      have ⟨hl,hr⟩ := g.range
      have ⟨h0,h2⟩ := bit_bounds (R.accept n)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [norm_mul, Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans ?_
    have hlog := Complex.norm_log_one_add_sub_self_le
      (show ‖-localArg χ n w‖ < 1 by rw [norm_neg]; exact h1)
    rw [norm_neg, ← sub_eq_add_neg] at hlog
    have he : localLog χ n w - localArg χ n w =
        -(Complex.log (1-localArg χ n w) - -localArg χ n w) := by unfold localLog; ring
    rw [he, norm_neg]
    refine hlog.trans ?_
    rw [show -c * (2:ℝ) = -c * ((2:ℕ):ℝ) by norm_num,
      Real.rpow_mul_natCast (by positivity)]
    have hi := inv_anti₀ hc0 (sub_le_sub_left hu 1)
    gcongr

  · rw [norm_zero]
    positivity

lemma higher_series (g : GridBound R) (χ : DirichletCharacter ℂ q) (hc : 1/2 < c) :
    DifferentiableOn ℂ (fun s => ∑' n, higher R χ n s) (half c) :=
  Complex.differentiableOn_tsum_of_summable_norm (major_sum hc)
    (hol_higher R χ (by linarith)) (open_half c) (higher_bound g χ (by linarith))

lemma log_split (R : Rule C) (χ : DirichletCharacter ℂ q) (s : ℂ) (X : ℕ) :
    logProduct R R.value χ s X = (∑ n ∈ range (X+1), coefficient R χ n * factor n s) +
      (∑ n ∈ range (X+1), higher R χ n s) := by
  rw [logProduct,primes,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : n.Prime <;> simp [coefficient, higher, hn, localArg]
  ring

def extension (R : Rule C) (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  Complex.exp (series (coefficient R χ) s + ∑' n, higher R χ n s)

lemma coefficient_zero (R : Rule C) (χ : DirichletCharacter ℂ q) :
    coefficient R χ 0 = 0 := by simp [coefficient, Nat.not_prime_zero]

lemma extension_hol (χ : DirichletCharacter ℂ q) (g : GridBound R)
    (hg : Growth (coefficient R χ) t) (ht : t < c) (hc : 1/2 < c) :
    DifferentiableOn ℂ (extension R χ) (half c) :=
  ((hol_series (coefficient_zero R χ) hg ht (by linarith)).add (higher_series g χ hc)).cexp

lemma extension_limit (χ : DirichletCharacter ℂ q) (g : GridBound R)
    (hg : Growth (coefficient R χ) t) (ht : t < c) (hc : 1/2 < c) (hs : s ∈ half c) :
    Tendsto (finiteProduct R R.value χ s) atTop (𝓝 (extension R χ s)) := by
  have hf := Abel.limit (coefficient_zero R χ) hg ht (by linarith) hs
  have hh : Summable (fun n => higher R χ n s) :=
    .of_norm_bounded (major_sum hc) (fun n => higher_bound g χ (by linarith) n s hs)
  have hh' := hh.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  unfold finiteProduct extension
  simp_rw [log_split]
  exact Complex.continuous_exp.continuousAt.tendsto.comp (hf.add hh')

lemma growth_all (S : PrimeSupply) (Q : QuadraticEstimate) (g : GridBound R) :
    ∃ t : ℝ, t < 1 ∧ ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q,
      Growth (coefficient R χ) t := by
  obtain ⟨σ,hl,hu,he⟩ := dyadic_saving S Q g
  have h2 : (1:ℝ) < 2 := by norm_num
  have hs : 0 < σ := by linarith
  have hl' := Real.logb_pos h2 hl
  have hu' := Real.logb_lt_logb h2 hs hu
  rw [Real.logb_self_eq_one h2] at hu'
  refine ⟨Real.logb 2 σ,hu',fun q hq χ => ?_⟩
  filter_upwards [he 1,eventually_ge_atTop q] with X hX hx
  have hb := hX q hq (by simpa using hx) _ (.inr (.inr ⟨χ,rfl⟩))
  rw [errorSum,primes,sum_filter] at hb
  unfold partialSum coefficient
  refine hb.trans ?_
  have hpow : (2:ℝ)^Nat.log 2 X ≤ X := by
    exact_mod_cast Nat.pow_log_le_self 2 (show X ≠ 0 by omega)
  calc
    _ = ((2:ℝ)^Nat.log 2 X) ^ Real.logb 2 σ := by
      rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hs]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hpow hl'.le

end Euler

/-- A common zero-free holomorphic half-plane for every character, with
agreement with the ordered Euler product to the right of one. -/
def EulerExponent (R : Rule C) (α : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q,
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (half (1-δ)) ∧
      (∀ s ∈ half (1-δ), F s ≠ 0) ∧
      ∀ s : ℂ, 1 < s.re → Tendsto (Euler.finiteProduct R α χ s) atTop (𝓝 (F s))

theorem euler_exponent (S : PrimeSupply) (Q : QuadraticEstimate) (g : GridBound R) :
    EulerExponent R R.value := by
  obtain ⟨t,ht,ha⟩ := Euler.growth_all S Q g
  obtain ⟨c,hc,hc'⟩ := exists_between (max_lt ht (show (1:ℝ)/2 < 1 by norm_num))
  have ⟨h1,h2⟩ := max_lt_iff.mp hc
  refine ⟨1-c,by linarith,fun q hq χ => ?_⟩
  rw [sub_sub_cancel]
  exact ⟨Euler.extension R χ,Euler.extension_hol χ g (ha q hq χ) h1 h2,
    fun _ _ => Complex.exp_ne_zero _, fun _ hs =>
      Euler.extension_limit χ g (ha q hq χ) h1 h2 (hc'.trans hs)⟩

end PrimePeriods
end

/-!
# Uniqueness of the exponent

Use the trivial character and compare real logarithms of norms. A second
exponent would bound all finite sums of reciprocal primes. This avoids
needing a separate theorem about the pole of zeta.
-/

noncomputable section
namespace PrimePeriods
open Finset Filter Abel
open scoped Topology Classical
variable {C : Family} {R : Rule C} {a b : ℝ}

namespace Euler

abbrev trivialChar : DirichletCharacter ℂ 1 := 1

lemma local_lower {p : ℕ} (hp : p.Prime) {x : ℝ} (hx : 1 < x) :
    (p:ℝ)^(-x) ≤ (localLog trivialChar p (x:ℂ)).re := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : 0 < (p:ℝ) := by linarith
  have hlt : (p:ℝ)^(-x) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have he : localArg trivialChar p (x:ℂ) = (((p:ℝ)^(-x) : ℝ) : ℂ) := by
    rw [localArg, Subsingleton.elim (p : ZMod 1) 1, map_one, one_mul,
        Complex.ofReal_cpow hp0.le, Complex.ofReal_neg, Complex.ofReal_natCast, factor]
  rw [localLog, he, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_log (sub_nonneg.mpr hlt.le), Complex.neg_re, Complex.ofReal_re]
  linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hlt)]

lemma compare_finite (R : Rule C) {x : ℝ} (hx : 1 < x) (hab : a < b) (N X : ℕ)
    (hNX : N ≤ X) :
    (b-a) * (∑ p ∈ primes N, (p:ℝ)^(-x)) ≤
      Real.log ‖finiteProduct R a trivialChar x X‖ -
      Real.log ‖finiteProduct R b trivialChar x X‖ := by
  have hsub : primes N ⊆ primes X := by
    intro p hp
    obtain ⟨hl,hr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hl).trans_le (Nat.succ_le_succ hNX)),hr⟩
  have hs : (∑ p ∈ primes N, (p:ℝ)^(-x)) ≤ ∑ p ∈ primes X, (p:ℝ)^(-x) :=
    sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
  refine (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hab.le)).trans ?_
  simp only [finiteProduct, Complex.norm_exp, Real.log_exp, logProduct, Complex.re_sum,
    ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun p hp => ?_
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h := mul_le_mul_of_nonneg_left (local_lower (mem_filter.mp hp).2 hx) (sub_nonneg.mpr hab.le)
  linarith

lemma real_trace (h : EulerExponent R a) :
    ∃ F : ℝ → ℝ, ContinuousAt F 1 ∧ ∀ x : ℝ, 1 < x →
      Tendsto (fun X => Real.log ‖finiteProduct R a trivialChar x X‖) atTop (𝓝 (F x)) := by
  obtain ⟨δ,hδ,hex⟩ := h
  obtain ⟨f,hd,hn,hf⟩ := hex 1 (by decide) trivialChar
  have h1 : (1:ℂ) ∈ half (1-δ) := by change 1-δ < (1:ℂ).re; simp; linarith
  have hcont : ContinuousAt f 1 := hd.continuousOn.continuousAt ((open_half _).mem_nhds h1)
  refine ⟨fun x => Real.log ‖f (x:ℂ)‖,?_,?_⟩
  · have hcont' : ContinuousAt (fun x : ℝ => f (x:ℂ)) 1 := by
      exact ContinuousAt.comp (f := Complex.ofReal) (g := f) (by simpa using hcont)
        Complex.continuous_ofReal.continuousAt
    exact hcont'.norm.log (norm_ne_zero_iff.mpr (by simpa using hn 1 h1))
  · intro x hx
    have hm : (x:ℂ) ∈ half (1-δ) := by change 1-δ < x; linarith
    exact (hf (x:ℂ) hx).norm.log (norm_ne_zero_iff.mpr (hn _ hm))

theorem not_lt (ha : EulerExponent R a) (hb : EulerExponent R b) (hab : a < b) : False := by
  obtain ⟨F,hF,hFa⟩ := real_trace ha
  obtain ⟨G,hG,hGb⟩ := real_trace hb
  have hbound (N : ℕ) : (b-a) * (∑ p ∈ primes N, (p:ℝ)⁻¹) ≤ F 1 - G 1 := by
    have hcont : Continuous (fun x : ℝ => ∑ p ∈ primes N, (p:ℝ)^(-x)) := by
      refine continuous_finsetSum _ fun p hp => ?_
      have hpos : 0 < p := (mem_filter.mp hp).2.pos
      exact (Real.continuous_const_rpow (by positivity : (p:ℝ) ≠ 0)).comp continuous_neg
    have hl : Tendsto (fun x : ℝ => (b-a) * (∑ p ∈ primes N, (p:ℝ)^(-x)))
        (𝓝[>] 1) (𝓝 ((b-a)*(∑ p ∈ primes N, (p:ℝ)⁻¹))) := by
      simpa only [Real.rpow_neg_one] using
        (hcont.continuousAt.tendsto (x := (1:ℝ)) |>.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 1))).const_mul (b-a)
    refine le_of_tendsto_of_tendsto hl
      ((hF.sub hG).tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    refine le_of_tendsto_of_tendsto tendsto_const_nhds ((hFa x hx).sub (hGb x hx)) ?_
    filter_upwards [eventually_ge_atTop N] with X hX
    exact compare_finite R hx hab N X hX
  apply not_summable_one_div_on_primes
  refine summable_of_sum_range_le (c := (F 1-G 1)/(b-a)) ?_ ?_
  · intro n
    exact Set.indicator_nonneg (fun _ _ => by positivity) n
  · intro N
    have hsub : (range N).filter Nat.Prime ⊆ primes N := by
      intro p hp
      obtain ⟨hl,hr⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hl)),hr⟩
    have hle : (∑ p ∈ (range N).filter Nat.Prime, (p:ℝ)⁻¹) ≤ ∑ p ∈ primes N, (p:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    have hle' := hle.trans ((le_div_iff₀' (sub_pos.mpr hab)).mpr (hbound N))
    simpa [sum_filter, Set.indicator, one_div] using hle'

end Euler

theorem euler_unique (ha : EulerExponent R a) (hb : EulerExponent R b) : a = b :=
  le_antisymm (le_of_not_gt (Euler.not_lt hb ha)) (le_of_not_gt (Euler.not_lt ha hb))

theorem euler_classification {P : ℝ → Prop} (G : Geometry C P)
    (S : PrimeSupply) (Jp : JacobiPNT) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    P a ↔ ∃ R : Rule C, EulerExponent R a := by
  have Q := quadratic_of_jacobi S Jp
  rw [G.representation a ha]
  constructor
  · rintro ⟨R,rfl⟩
    exact ⟨R,euler_exponent S Q (G.grid R)⟩
  · rintro ⟨R,hR⟩
    exact ⟨R,euler_unique (euler_exponent S Q (G.grid R)) hR⟩

end PrimePeriods
end

/-!
# Compiling an ordinary signed list to one sign test

For a term with A=B=H=0 there is only one possible nonzero contribution
on its region. Recursion over the list accumulates a rational threshold.
At a leaf we clear its positive denominator, producing an integer polynomial.
-/

noncomputable section
namespace PrimePeriods
open MeasureTheory
open scoped Classical

variable {d : ℕ}

def Poly.atZero : Poly d → Poly d
  | .const z => .const z
  | .coord j => .coord j
  | .last => .const 0
  | .add a b => .add a.atZero b.atZero
  | .mul a b => .mul a.atZero b.atZero

@[simp] lemma Poly.eval_atZero (x : Point d) (y : ℝ) (p : Poly d) :
    p.atZero.eval x y = p.eval x 0 := by
  induction p <;> simp [atZero,eval, *]

def Test.atZero : Test d → Test d
  | .pos p => .pos p.atZero
  | .neg a => .neg a.atZero
  | .both a b => .both a.atZero b.atZero

@[simp] lemma Test.run_atZero (x : Point d) (y : ℝ) (p : Test d) :
    p.atZero.run x y = p.run x 0 := by
  induction p <;> simp [atZero,run, *]

def Test.branch (c t e : Test d) : Test d :=
  .neg (.both (.neg (.both c t)) (.neg (.both (.neg c) e)))

lemma Test.run_branch (x : Point d) (y : ℝ) (c t e : Test d) :
    (c.branch t e).run x y = if c.run x y then t.run x y else e.run x y := by
  cases h : c.run x y <;> simp [branch,run,h]

def Test.threshold (q : ℚ) : Test d :=
  .pos (.add (.const q.num) (.mul (.const (-(q.den:ℤ))) .last))

lemma Test.run_threshold (x : Point d) (y : ℝ) (q : ℚ) :
    (Test.threshold q).run x y = true ↔ y < (q:ℝ) := by
  have hd : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  simp only [threshold,run,Poly.eval,decide_eq_true_eq, Int.cast_neg,Int.cast_natCast]
  rw [Rat.cast_def, lt_div_iff₀ hd]
  constructor <;> intro h <;> linarith

def Term.ordinary (u : Term d) : Prop :=
  u.H = 0 ∧ ∀ x ∈ cube d, u.A.endpoint x = 0 ∧ u.B.endpoint x = 0

def Term.coefficient (u : Term d) : ℚ := if u.imag then 0 else u.c

lemma Term.ordinary_score {u : Term d} (h : u.ordinary) {x : Point d} (hx : x ∈ cube d) :
    u.exactScore x = if u.region.run x 0 then (u.coefficient : ℝ) else 0 := by
  obtain ⟨ha,hb⟩ := h.2 x hx
  cases hi : u.imag <;> cases hr : u.region.run x 0 <;>
    simp [exactScore, mult,ha,hb,z,h.1,component,hi,hr,bit,coefficient]

def score (ts : List (Term d)) (x : Point d) : ℝ := total ts fun u => u.exactScore x
def integralValue (ts : List (Term d)) : ℝ := ∫ x in cube d, score ts x

def compile : List (Term d) → ℚ → Test d
  | [], q => Test.threshold q
  | u::ts, q => u.region.atZero.branch (compile ts (q+u.coefficient)) (compile ts q)

theorem compile_correct (ts : List (Term d)) (ho : ∀ u ∈ ts, u.ordinary)
    {x : Point d} (hx : x ∈ cube d) (y : ℝ) (q : ℚ) :
    (compile ts q).run x y = true ↔ y < (q:ℝ) + score ts x := by
  induction ts generalizing q with
  | nil => simp [compile,Test.run_threshold,score,total]
  | cons u ts ih =>
    have hts : ∀ v ∈ ts, v.ordinary := fun v hv => ho v (List.mem_cons_of_mem u hv)
    have hu := Term.ordinary_score (ho u (by simp)) hx
    have he : score (u::ts) x = u.exactScore x + score ts x := by simp [score,total]
    rw [compile, Test.run_branch,Test.run_atZero,he,hu]
    cases hr : u.region.run x 0 <;> simp [ih hts,add_assoc]

lemma subgraph_length {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) (f : ℝ → Bool)
    (hf : ∀ y, f y = true ↔ y < b) :
    (∫ y in Set.Icc (0:ℝ) 1, bit (f y)) = b := by
  have hh : Set.Ico (0:ℝ) b ⊆ Set.Icc 0 1 :=
    fun _ hy => ⟨hy.1,hy.2.le.trans hb.2⟩
  have he : Set.EqOn (fun y => bit (f y))
      ((Set.Ico (0:ℝ) b).indicator (fun _ => (1:ℝ))) (Set.Icc 0 1) := by
    intro y hy
    simp [bit,hf,Set.indicator,hy.1]
  rw [setIntegral_congr_fun measurableSet_Icc he, setIntegral_indicator measurableSet_Ico,
    Set.inter_eq_self_of_subset_right hh, setIntegral_const, Measure.real, Real.volume_Ico,
    sub_zero, ENNReal.toReal_ofReal hb.1, smul_eq_mul, mul_one]

theorem compiled_volume (ts : List (Term d)) (ho : ∀ u ∈ ts, u.ordinary)
    (hb : ∀ x ∈ cube d, score ts x ∈ Set.Icc (0:ℝ) 1) :
    (Body.ordinary (compile ts 0)).value = integralValue ts := by
  unfold Body.value integralValue
  apply setIntegral_congr_fun (show MeasurableSet (cube d) from measurableSet_Icc)
  intro x hx
  apply subgraph_length (hb _ hx)
  intro y
  simpa using compile_correct ts ho hx y 0

end PrimePeriods
end

/-!
# Separating the deterministic and arithmetic inputs

ListPeriod is a concrete normal form, motivated by Lemma 4, with no range
certificates. It includes ordinary sign volumes and the two endpoint
constants directly. Identifying this with the original mathematical
definitions of periods is an external normal-form theorem.
-/

noncomputable section
namespace PrimePeriods
open Finset Filter MeasureTheory
open scoped Topology Classical
variable {C : Family} {d : ℕ}

def RawList (C : Family) (ts : List (Term d)) : Prop :=
  ∀ u ∈ ts, u.valid C ∧ (C = .ordinary → u.ordinary)

def RawBody (C : Family) : Body d → Prop
  | .ordinary _ => C = .ordinary
  | .constant _ => True
  | .exponential ts => RawList C ts

def ListPeriod (C : Family) (α : ℝ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∃ F : Body d, RawBody C F ∧ F.value = α

theorem rule_is_list (R : Rule C) : ListPeriod C R.value := by
  refine ⟨R.d,R.positive,R.body,?_,rfl⟩
  have h := R.valid
  cases he : R.body with
  | ordinary t => rw [he] at h; exact h
  | constant _ => trivial
  | exponential ts =>
    rw [he] at h
    exact fun u hu => ⟨h.2.1 u hu,fun ho => (h.1 ho).elim⟩

def lower (C : Family) (ts : List (Term d)) (x : Point d) : ℝ :=
  if C = .ordinary then score ts x else total ts (fun u => u.lo x)

def upper (C : Family) (ts : List (Term d)) (x : Point d) : ℝ :=
  if C = .ordinary then score ts x else total ts (fun u => u.hi x)

theorem certify (hd : 1 ≤ d) {ts : List (Term d)} (hr : RawList C ts)
    (h : ∀ x ∈ cube d, 0 ≤ lower C ts x ∧ upper C ts x ≤ 1) :
    ∃ R : Rule C, R.value = integralValue ts := by
  by_cases ho : C = .ordinary
  · subst C
    have hts : ∀ u ∈ ts, u.ordinary := fun u hu => (hr u hu).2 rfl
    have hb : ∀ x ∈ cube d, score ts x ∈ Set.Icc (0:ℝ) 1 := by
      simpa [lower,upper, Set.mem_Icc] using h
    exact ⟨⟨d,hd,.ordinary (compile ts 0),rfl⟩,compiled_volume ts hts hb⟩
  · have hv : Body.valid C (.exponential ts) := by
      refine ⟨ho,fun u hu => (hr u hu).1,?_⟩
      simpa [lower,upper,ho] using h
    exact ⟨⟨d,hd,.exponential ts,hv⟩,rfl⟩

/-- All J^d translates of the scaled unit cube. -/
def average (J : ℕ) (f : Point d → ℝ) (x : Point d) : ℝ :=
  (∑ v : Fin d → Fin J, f (fun i => ((v i).val + x i) / J)) / (J:ℝ)^d

def UniformAverage (f : Point d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop, ∀ x ∈ cube d,
    |average J f x - (∫ y in cube d, f y)| < ε

/-- The outstanding parts of §5. Choose two integrable bounds whose
integrals have strict margins. Their averages converge uniformly, and
rational affine copies can be expressed by raw lists with matching
integral and certificate bounds. No range condition on the copies is assumed. -/
def Averaging (C : Family) : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ ts : List (Term d), RawList C ts →
  integralValue ts ∈ Set.Ioo (0:ℝ) 1 →
  ∃ L U : Point d → ℝ,
    0 < (∫ x in cube d, L x) ∧ (∫ x in cube d, U x) < 1 ∧
    UniformAverage L ∧ UniformAverage U ∧
    ∀ J : ℕ, 0 < J → ∃ vs : List (Term d), RawList C vs ∧
      integralValue vs = integralValue ts ∧
      ∀ x ∈ cube d, average J L x ≤ lower C vs x ∧ upper C vs x ≤ average J U x

theorem averaged_rule (A : Averaging C) (hd : 1 ≤ d) {ts : List (Term d)}
    (hr : RawList C ts) (hv : integralValue ts ∈ Set.Ioo (0:ℝ) 1) :
    ∃ R : Rule C, R.value = integralValue ts := by
  obtain ⟨L,U,hl,hu,hL,hU,hcopy⟩ := A d hd ts hr hv
  obtain ⟨J,hJ,h1,h2⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((hL _ hl).and (hU _ (sub_pos.mpr hu)))).exists
  obtain ⟨vs,hvs,he,hb⟩ := hcopy J hJ
  have hbounds : ∀ x ∈ cube d, 0 ≤ lower C vs x ∧ upper C vs x ≤ 1 := by
    intro x hx
    obtain ⟨hlo,hhi⟩ := hb x hx
    have hxl := (abs_lt.mp (h1 x hx)).1
    have hxu := (abs_lt.mp (h2 x hx)).2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨R,hR⟩ := certify hd hvs hbounds
  exact ⟨R,hR.trans he⟩

def constantRule (C : Family) (b : Bool) : Rule C := ⟨1,by decide,.constant b,trivial⟩

theorem normal_form (A : Averaging C) (α : ℝ) (ha : α ∈ Set.Icc (0:ℝ) 1) :
    ListPeriod C α ↔ ∃ R : Rule C, R.value = α := by
  constructor
  · intro hm
    rcases ha.1.eq_or_lt with he | h0
    · exact ⟨constantRule C false,he⟩
    rcases ha.2.eq_or_lt with he | h1
    · exact ⟨constantRule C true,he.symm⟩
    obtain ⟨d,hd,F,hF,rfl⟩ := hm
    cases F with
    | constant b => exact ⟨constantRule C b,rfl⟩
    | ordinary t => exact ⟨⟨d,hd,.ordinary t,hF⟩,rfl⟩
    | exponential ts => exact averaged_rule A hd (ts := ts) hF ⟨h0,h1⟩
  · rintro ⟨R,rfl⟩
    exact rule_is_list R

/-- Equation (10), in terms of M = 2^k, with an explicit constant. -/
def MidpointEstimate (C : Family) : Prop :=
  ∀ R : Rule C, ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ᶠ h : ℕ in atTop,
    |R.beta h - R.value| ≤ K * ((2:ℝ)^(R.k h))^(-η)

theorem grid_of_midpoints (M : MidpointEstimate C) (R : Rule C) : GridBound R := by
  obtain ⟨K,η,hK,hη,he⟩ := M R
  let w := 2*(R.d+1)
  have hw : 0 < w := by unfold w; omega
  have hw' : 0 < (2:ℝ)*w := by positivity
  let u := (2:ℝ)^(-η/(2*(w:ℝ)))
  have hu : 0 < u := Real.rpow_pos_of_pos (by norm_num) _
  have hu1 : u < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by linarith) hw')
  obtain ⟨γ,hγ,hγ'⟩ := exists_between hu1
  have hγ0 := hu.trans hγ
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ u/γ) ((div_lt_one hγ0).mpr hγ)).const_mul K
  rw [mul_zero] at ht
  refine ⟨γ,hγ0,hγ',?_⟩
  filter_upwards [he, eventually_ge_atTop (2*w), ht.eventually_lt_const zero_lt_one]
    with h hh hlarge hsmall
  have hexp : h ≤ (2*w)*R.k h := by
    have hlt := Nat.lt_mul_div_succ h hw
    change h ≤ 2*w*(h/w)
    rw [mul_add,mul_one] at hlt
    rw [mul_assoc]
    omega
  have eqpow : ((2:ℝ)^(R.k h))^(-η) = u^((2*w)*R.k h) := by
    unfold u
    rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
    congr 1
    push_cast
    field_simp

  rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)] at hsmall
  rw [eqpow] at hh
  exact (hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.le hu1.le hexp) hK.le)).trans
    hsmall.le

/-- The classification for the concrete integral normal form. -/
theorem list_periods (A : Averaging C) (M : MidpointEstimate C)
    (S : PrimeSupply) (Jp : JacobiPNT) (α : ℝ) (ha : α ∈ Set.Icc (0:ℝ) 1) :
    (ListPeriod C α ↔ ∃ R : Rule C, Density R α) ∧
    (ListPeriod C α ↔ ∃ R : Rule C, AllDensities R α ∧ PowerSaving R) ∧
    (ListPeriod C α ↔ ∃ R : Rule C, EulerExponent R α) := by
  have G : Geometry C (ListPeriod C) := ⟨normal_form A,grid_of_midpoints M⟩
  have h := prime_periods G S Jp ha
  exact ⟨h.1,h.2,euler_classification G S Jp ha⟩

/-- Theorem 1 for any mathematical class identified with §4's normal form.
The list identification is the explicit point of contact with the traditional
definitions of ordinary, bounded-phase and unrestricted periods. -/
theorem theorem1_of_inputs {P : ℝ → Prop} (lemma4 : ∀ x, P x ↔ ListPeriod C x)
    (section5 : Averaging C) (lemma5 : MidpointEstimate C)
    (supply : PrimeSupply) (jacobi : JacobiPNT)
    (α : ℝ) (ha : α ∈ Set.Icc (0:ℝ) 1) :
    (P α ↔ ∃ R : Rule C, Density R α) ∧
    (P α ↔ ∃ R : Rule C, AllDensities R α ∧ PowerSaving R) ∧
    (P α ↔ ∃ R : Rule C, EulerExponent R α) := by
  rw [lemma4 α]
  exact list_periods section5 lemma5 supply jacobi α ha

end PrimePeriods
end

/-!
# Fast Cauchy names and the bounded comparison in §8

This file is independent of every prime and geometry hypothesis.
We index precision by n = 0,1,... using the paper's precision n+1.
-/

namespace PrimePeriods.Names
open Filter Nat.Partrec
open scoped Topology

/-- An output encodes the rational (a-b)/(d+1). -/
def decode (m : ℕ) : ℚ :=
  ((m.unpair.1.unpair.1 : ℚ) - m.unpair.1.unpair.2) / ((m.unpair.2 : ℚ)+1)

def eps (n : ℕ) : ℚ := (1/2:ℚ)^(n+1)

def IsName (c : Code) (input : ℕ → ℕ) (x : ℝ) : Prop :=
  ∀ n, ∃ v, v ∈ c.eval (input n) ∧ |(decode v : ℝ) - x| ≤ (eps n : ℝ)

def Enumerates (c : Code) (P : ℝ → Prop) : Prop :=
  ∃ y : ℕ → ℝ, (∀ j, IsName c (Nat.pair j) (y j)) ∧ ∀ x, P x ↔ ∃ j, y j = x

/-- A total Boolean predicate even on nonpromised program codes. The last
argument pairs precision and fuel, so there is just one universal index. -/
def compareAt (c e : Code) (j r : ℕ) : Bool :=
  let n := r.unpair.1
  let t := r.unpair.2
  match Code.evaln t c n, Code.evaln t e (Nat.pair j n) with
  | some u, some v => decide (|decode u - decode v| ≤ 2 * eps n)
  | _, _ => true

lemma close_iff (c e : Code) (j : ℕ) :
    (∀ r, compareAt c e j r = true) ↔
    ∀ n u v, u ∈ c.eval n → v ∈ e.eval (Nat.pair j n) →
      |decode u - decode v| ≤ 2 * eps n := by
  constructor
  · intro h n u v hu hv
    obtain ⟨k,hk⟩ := Code.evaln_complete.mp hu
    obtain ⟨l,hl⟩ := Code.evaln_complete.mp hv
    have hu' : Code.evaln (max k l) c n = some u := Code.evaln_mono (le_max_left _ _) hk
    have hv' : Code.evaln (max k l) e (Nat.pair j n) = some v :=
      Code.evaln_mono (le_max_right _ _) hl
    simpa [compareAt, Nat.unpair_pair, hu', hv'] using h (Nat.pair n (max k l))
  · intro h r
    simp only [compareAt]
    split
    · rename_i u v hu hv
      exact decide_eq_true (h _ u v (Code.evaln_sound hu) (Code.evaln_sound hv))
    · rfl

lemma eps_limit : Tendsto (fun n => (eps n : ℝ)) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simpa [eps, pow_succ] using ht.mul_const (1/2:ℝ)

/-- The factor 2 in (14) is enough in both directions. -/
theorem eq_iff_compare {c e : Code} {j : ℕ} {x y : ℝ}
    (hx : IsName c id x) (hy : IsName e (Nat.pair j) y) :
    x = y ↔ ∀ r, compareAt c e j r = true := by
  rw [close_iff]
  constructor
  · rintro rfl n u v hu hv
    obtain ⟨u',hu',hu0⟩ := hx n
    obtain ⟨v',hv',hv0⟩ := hy n
    have huv := Part.mem_unique hu hu'
    have hvv := Part.mem_unique hv hv'
    subst u'
    subst v'
    have h : |(decode u : ℝ) - decode v| ≤ 2 * (eps n : ℝ) := by
      have ha := abs_le.mp hu0
      have hb := abs_le.mp hv0
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact_mod_cast h
  · intro h
    have bound (n : ℕ) : |x - y| ≤ 4 * (eps n : ℝ) := by
      obtain ⟨u,hu,hu0⟩ := hx n
      obtain ⟨v,hv,hv0⟩ := hy n
      have h' : |(decode u : ℝ) - decode v| ≤ 2 * (eps n : ℝ) := by
        exact_mod_cast h n u v hu hv
      have ha := abs_le.mp hu0
      have hb := abs_le.mp hv0
      have hc := abs_le.mp h'
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hz : |x - y| ≤ 4 * (0:ℝ) :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds (eps_limit.const_mul 4) bound
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hz))

/-- The promised Σ⁰₂ upper-bound formula with two quantifiers over naturals. -/
theorem membership_iff {P : ℝ → Prop} {c e : Code} {x : ℝ}
    (he : Enumerates e P) (hx : IsName c id x) :
    P x ↔ ∃ j : ℕ, ∀ r : ℕ, compareAt c e j r = true := by
  obtain ⟨y,hy,hP⟩ := he
  rw [hP]
  exact exists_congr fun j => eq_comm.trans (eq_iff_compare hx (hy j))

end PrimePeriods.Names

/-!
# Effectivity of the membership test

Clear the positive denominators in the comparison. This allows primitive
recursion over natural numbers even for codes that fail to name reals.
-/

namespace PrimePeriods.Names
open Nat.Partrec

def denom (u : ℕ) := u.unpair.2 + 1
def cross (u v n : ℕ) :=
  (u.unpair.1.unpair.1 * denom v + v.unpair.1.unpair.2 * denom u) * 2^n

private lemma cross_le (u v n : ℕ) :
    cross u v n ≤ cross v u n + denom u * denom v ↔ decode u - decode v ≤ 2 * eps n := by
  rw [← Nat.cast_le (α := ℚ)]
  simp only [cross, denom, decode, eps, pow_succ, one_div, inv_pow]
  push_cast
  have hu : 0 < (u.unpair.2 : ℚ) + 1 := by positivity
  have hv : 0 < (v.unpair.2 : ℚ) + 1 := by positivity
  field_simp

  constructor <;> intro h <;> linarith

variable {α : Type} [Primcodable α] {u v n : α → ℕ}

private lemma prim_denom (hu : Primrec u) : Primrec (fun a => denom (u a)) :=
  Primrec.succ.comp (Primrec.snd.comp (Primrec.unpair.comp hu))

private lemma prim_cross (hu : Primrec u) (hv : Primrec v) (hn : Primrec n) :
    Primrec (fun a => cross (u a) (v a) (n a)) := by
  have hp := Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp hu)))
  have hm := Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp hv)))
  exact Primrec.nat_mul.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp hp (prim_denom hv)) (Primrec.nat_mul.comp hm (prim_denom hu)))
    ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (Primrec.const 2) hn)

private lemma prim_bound (hu : Primrec u) (hv : Primrec v) (hn : Primrec n) :
    PrimrecPred (fun a => decode (u a) - decode (v a) ≤ 2 * eps (n a)) :=
  (Primrec.nat_le.comp (prim_cross hu hv hn)
    (Primrec.nat_add.comp (prim_cross hv hu hn)
      (Primrec.nat_mul.comp (prim_denom hu) (prim_denom hv)))).of_eq
    (fun _ => cross_le _ _ _)

/-- The matrix of the ∃∀ formula in `membership_iff` is primitive recursive,
uniformly in the input code, the row of the enumeration and the test index. -/
theorem matrix_primrec (e : Code) :
    PrimrecPred (fun a : Code × ℕ × ℕ => compareAt a.1 e a.2.1 a.2.2 = true) := by
  let n (a : Code × ℕ × ℕ) := a.2.2.unpair.1
  let t (a : Code × ℕ × ℕ) := a.2.2.unpair.2
  let u (a : Code × ℕ × ℕ) := Code.evaln (t a) a.1 (n a)
  let v (a : Code × ℕ × ℕ) := Code.evaln (t a) e (Nat.pair a.2.1 (n a))
  have hn : Primrec n := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))
  have ht : Primrec t := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))
  have hu : Primrec u := Code.primrec_evaln.comp ((ht.pair Primrec.fst).pair hn)
  have hv : Primrec v := Code.primrec_evaln.comp ((ht.pair (Primrec.const e)).pair
    (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) hn))
  have hu' := Primrec.option_getD.comp hu (Primrec.const 0)
  have hv' := Primrec.option_getD.comp hv (Primrec.const 0)
  refine ((Primrec.eq.comp hu (Primrec.const none)).or
    ((Primrec.eq.comp hv (Primrec.const none)).or
    ((prim_bound hu' hv' hn).and (prim_bound hv' hu' hn)))).of_eq ?_
  intro a
  unfold compareAt
  dsimp only [n,t,u,v]
  cases Code.evaln a.2.2.unpair.2 a.1 a.2.2.unpair.1 <;>
    cases Code.evaln a.2.2.unpair.2 e (Nat.pair a.2.1 a.2.2.unpair.1) <;>
    simp [abs_sub_le_iff]

end PrimePeriods.Names

/-!
# A finite-search schedule for the diagonal argument (§9)

Directly test whether all candidate witnesses up through j have acquired
counterexamples. This avoids encoding a separate enumerator for FIN.
Only one index can be processed per stage. This is a logical reduction,
with no running-time claim for the calls to the supplied predicate.
-/
namespace PrimePeriods.Diagonal
open Filter Finset

abbrev Relation := ℕ → ℕ → Bool
def Positive (R : Relation) : Prop := ∃ i, ∀ t, R i t = true

/-- Zero-based stage n represents stage n+1 of the paper. -/
def ready (R : Relation) (clock : ℕ → ℕ) (j n : ℕ) : Bool :=
  decide (clock j ≤ Nat.log 2 (n+3)) &&
    (List.range (j+1)).all fun i => (List.range (n+1)).any fun t => !(R i t)

theorem ready_iff {R : Relation} {clock : ℕ → ℕ} {j n : ℕ} :
    ready R clock j n = true ↔ clock j ≤ Nat.log 2 (n+3) ∧
       ∀ i ≤ j, ∃ t ≤ n, R i t ≠ true := by
  simp [ready, List.all_eq_true, List.any_eq_true, Nat.lt_succ_iff]

def index (R : Relation) (clock : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let j := index R clock n
    if ready R clock j n then j+1 else j

def acts (R : Relation) (clock : ℕ → ℕ) (n : ℕ) : Bool :=
  ready R clock (index R clock n) n

variable {R : Relation} {clock : ℕ → ℕ}

lemma index_succ (R : Relation) (clock : ℕ → ℕ) (n : ℕ) :
    index R clock (n+1) =
      if acts R clock n then index R clock n + 1 else index R clock n := by
  rw [index]; rfl

lemma index_mono (R : Relation) (clock : ℕ → ℕ) : Monotone (index R clock) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [index_succ]
  split <;> omega

theorem stops (h : Positive R) (clock : ℕ → ℕ) :
    ∃ N, ∀ n ≥ N, acts R clock n = false := by
  obtain ⟨i,hi⟩ := h
  have hb : ∀ n, index R clock n ≤ i := by
    intro n
    induction n with
    | zero => simp [index]
    | succ n ih =>
      rw [index_succ]
      split
      · rename_i hn
        have hne : ¬ i ≤ index R clock n := by
          intro hle
          obtain ⟨t,_,ht⟩ := (ready_iff.mp hn).2 i hle
          exact ht (hi t)
        omega
      · exact ih
  have hbd : BddAbove (Set.range (index R clock)) := by
    refine ⟨i,?_⟩
    rintro _ ⟨n,rfl⟩
    exact hb n
  obtain ⟨N,hN⟩ := Nat.sSup_mem (Set.range_nonempty (index R clock)) hbd
  refine ⟨N, fun n hn => ?_⟩
  have hm := index_mono R clock hn
  have hmax := le_csSup hbd (Set.mem_range_self (f := index R clock) (n+1))
  rw [← hN, index_succ] at hmax
  cases hstep : acts R clock n with
  | false => rfl
  | true => rw [if_pos hstep] at hmax; omega

lemma ready_eventually (h : ¬Positive R) (clock : ℕ → ℕ) (j : ℕ) :
    ∀ᶠ n in atTop, ready R clock j n = true := by
  have hall : ∀ᶠ n in atTop, ∀ i ∈ range (j+1), ∃ t ≤ n, R i t ≠ true := by
    apply (eventually_all_finset _).mpr
    intro i _
    have hex : ∃ t, R i t ≠ true := by
      by_contra! hno
      exact h ⟨i,hno⟩
    obtain ⟨t,ht⟩ := hex
    filter_upwards [eventually_ge_atTop t] with n hn
    exact ⟨t,hn,ht⟩
  filter_upwards [hall, eventually_ge_atTop (2^(clock j))] with n hn hpow
  apply ready_iff.mpr
  exact ⟨Nat.le_log_of_pow_le (by decide) (by omega),
    fun i hi => hn i (mem_range.mpr (by omega))⟩

theorem processes_all (h : ¬Positive R) (clock : ℕ → ℕ) (j : ℕ) :
    ∃ n, index R clock n = j ∧ acts R clock n = true := by
  induction j with
  | zero =>
    by_contra! hno
    have hz : ∀ n, index R clock n = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [index_succ, if_neg (by simpa using hno n ih), ih]
    obtain ⟨n,hn⟩ := (ready_eventually h clock 0).exists
    have ha : acts R clock n = true := by simpa [acts,hz] using hn
    exact (by simpa [ha] using hno n (hz n) : False)
  | succ j ih =>
    obtain ⟨m,hm,ha⟩ := ih
    have hs : index R clock (m+1) = j+1 := by rw [index_succ, if_pos ha, hm]
    by_contra! hno
    have he : ∀ n ≥ m+1, index R clock n = j+1 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hs
      | succ n _ ih => rw [index_succ, if_neg (by simpa using hno n ih), ih]
    obtain ⟨n,hn,hn'⟩ :=
      ((ready_eventually h clock (j+1)).and (eventually_ge_atTop (m+1))).exists
    have ha' : acts R clock n = true := by simpa [acts,he n hn'] using hn
    exact (by simpa [ha'] using hno n (he n hn') : False)

end PrimePeriods.Diagonal

/-!
# The quantitative diagonal construction

The only data used to produce rational output are the Boolean relation,
a clock, rational approximations to a seed, and a table of rational outputs.
Invalid rows of the table require no test. A covering hypothesis is used
only in the proof of the negative case.
-/

namespace PrimePeriods.Diagonal
open Filter
open scoped Topology

/-- At stage n+1 the motion has size 2^(-4n-8), and the requested
approximations have error at most a sixteenth of this motion. -/
def step (n : ℕ) : ℚ := (1/256:ℚ) * (1/16:ℚ)^n

def offset (R : Relation) (clock : ℕ → ℕ) (b : ℕ → ℚ) (z : ℕ → ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 =>
    let q := offset R clock b z n
    if acts R clock n then
      if b n + q < z (index R clock n) n then q - step n else q + step n
    else q

def output (R : Relation) (clock : ℕ → ℕ) (b : ℕ → ℚ) (z : ℕ → ℕ → ℚ) (n : ℕ) : ℚ :=
  b n + offset R clock b z n

noncomputable section
variable (R : Relation) (clock : ℕ → ℕ) (b : ℕ → ℚ) (z : ℕ → ℕ → ℚ) (s : ℝ)

/-- The real point after n stages. -/
def point (n : ℕ) : ℝ := s + (offset R clock b z n : ℝ)

def Accurate (b : ℕ → ℚ) (s : ℝ) : Prop :=
  ∀ n : ℕ, |(b n : ℝ)-s| ≤ (step n : ℝ)/16

def Covers (z : ℕ → ℕ → ℚ) (W : ℝ → Prop) : Prop :=
  ∀ x ∈ Set.Ioo (0:ℝ) 1, W x → ∃ j, Accurate (z j) x

lemma step_real (n : ℕ) : (step n : ℝ) = (1/256:ℝ) * (1/16:ℝ)^n := by
  simp [step]

lemma positive_step (n : ℕ) : (0:ℝ) < step n := by rw [step_real]; positivity

theorem jump (n : ℕ) :
    dist (point R clock b z s n) (point R clock b z s (n+1)) ≤
      (1/256:ℝ)*(1/16:ℝ)^n := by
  rw [← step_real]
  have hp := positive_step n
  unfold point
  rw [Real.dist_eq, offset]
  split_ifs <;> push_cast <;> apply abs_le.mpr <;> constructor <;> linarith

theorem converges : ∃ x, Tendsto (point R clock b z s) atTop (𝓝 x) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/16) (1/256) (by norm_num) (jump R clock b z s))

variable {R clock b z s} {x : ℝ}

lemma remainder (hx : Tendsto (point R clock b z s) atTop (𝓝 x)) (n : ℕ) :
    |point R clock b z s n - x| ≤ (step n : ℝ) * (16/15) := by
  have ht := dist_le_of_le_geometric_of_tendsto (1/16) (1/256)
    (by norm_num) (jump R clock b z s) hx n
  rw [Real.dist_eq, ← step_real] at ht
  exact ht.trans_eq (by ring)

lemma tail (hx : Tendsto (point R clock b z s) atTop (𝓝 x)) (n : ℕ) :
    |point R clock b z s (n+1) - x| ≤ (step n : ℝ) / 15 := by
  have ht := remainder hx (n+1)
  rw [step_real, pow_succ] at ht
  rw [step_real]
  linarith

theorem motion (hx : Tendsto (point R clock b z s) atTop (𝓝 x)) :
    |s - x| ≤ 1/240 := by
  have ht := remainder hx 0
  norm_num [point,offset,step] at ht
  exact ht

theorem fast_name (hx : Tendsto (point R clock b z s) atTop (𝓝 x)) (hb : Accurate b s)
    (n : ℕ) : |(output R clock b z n : ℝ) - x| ≤ (Names.eps n : ℝ) := by
  have ha := abs_le.mp (hb n)
  have ht := abs_le.mp (remainder hx n)
  have hs : (step n : ℝ) * 2 ≤ (Names.eps n : ℝ) := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/16)
      (by norm_num : (1:ℝ)/16 ≤ 1/2) n
    rw [step_real]
    unfold Names.eps
    push_cast
    rw [pow_succ]
    linarith [show (0:ℝ) ≤ (1/16:ℝ)^n by positivity]
  unfold point at ht
  unfold output
  push_cast
  have hp := positive_step n
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Either sign is legitimate at a tie. The chosen sign forces separation
even after both approximation errors and all possible future motion. -/
theorem avoids (hx : Tendsto (point R clock b z s) atTop (𝓝 x)) (hb : Accurate b s)
    {n : ℕ} (hn : acts R clock n = true) :
    ¬ Accurate (z (index R clock n)) x := by
  intro hz
  have hb' := abs_le.mp (hb n)
  have hz' := abs_le.mp (hz n)
  have hp := positive_step n
  have ht := tail hx n
  unfold point at ht
  rw [offset] at ht
  rw [if_pos hn] at ht
  split at ht
  · rename_i h
    have hh : (b n : ℝ) + (offset R clock b z n : ℝ) < (z (index R clock n) n : ℝ) := by
      exact_mod_cast h
    push_cast at ht
    linarith [abs_le.mp ht]
  · rename_i h
    have hh : (z (index R clock n) n : ℝ) ≤ (b n : ℝ) + (offset R clock b z n : ℝ) := by
      exact_mod_cast le_of_not_gt h
    push_cast at ht
    linarith [abs_le.mp ht]

theorem finite_shift (hx : Tendsto (point R clock b z s) atTop (𝓝 x)) (h : Positive R) :
    ∃ q : ℚ, x = s + q := by
  obtain ⟨N,hN⟩ := stops h clock
  have hq : ∀ n ≥ N, offset R clock b z n = offset R clock b z N := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [offset]
      rw [if_neg (by simp [hN n hn])]
      exact ih
  refine ⟨offset R clock b z N, tendsto_nhds_unique_of_eventuallyEq hx tendsto_const_nhds ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  simp [point, hq n hn]

theorem outside {W : ℝ → Prop} (hx : Tendsto (point R clock b z s) atTop (𝓝 x))
    (hb : Accurate b s) (hc : Covers z W) (hunit : x ∈ Set.Ioo (0:ℝ) 1)
    (h : ¬Positive R) : ¬ W x := by
  intro hw
  obtain ⟨j,hj⟩ := hc x hunit hw
  obtain ⟨n,he,ha⟩ := processes_all h clock j
  exact avoids hx hb ha (he.symm ▸ hj)

/-- The same rational sequence works for every target class C between P
and W. The hypotheses on the seed hold in the paper with s = π/4. -/
theorem reduction {P W : ℝ → Prop}
    (hs : 1/240 < s ∧ s < 1-1/240) (hst : Transcendental ℚ s)
    (hp : ∀ q : ℚ, P (s+q)) (halg : ∀ y : ℝ, IsAlgebraic ℚ y → W y)
    (hb : Accurate b s) (hc : Covers z W) (R : Relation) (clock : ℕ → ℕ) :
    ∃ x ∈ Set.Ioo (0:ℝ) 1, Transcendental ℚ x ∧
      (∀ n, |(output R clock b z n : ℝ) - x| ≤ (Names.eps n : ℝ)) ∧
      (Positive R → P x) ∧ (¬Positive R → ¬W x) ∧
      ∀ C : ℝ → Prop, (∀ y, P y → C y) → (∀ y, C y → W y) → (C x ↔ Positive R) := by
  obtain ⟨x,hx⟩ := converges R clock b z s
  have hm := abs_le.mp (motion hx)
  have hunit : x ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hneg := outside hx hb hc hunit
  have hpos : Positive R → P x := by
    intro h
    obtain ⟨q,hq⟩ := finite_shift hx h
    rw [hq]
    exact hp q
  refine ⟨x,hunit,?_,fast_name hx hb,hpos,hneg,?_⟩
  · by_cases h : Positive R
    · obtain ⟨q,hq⟩ := finite_shift hx h
      intro hxalg
      have ha : IsAlgebraic ℚ (q:ℝ) := by simpa using isAlgebraic_algebraMap (A := ℝ) q
      apply hst
      rw [hq] at hxalg
      simpa using hxalg.sub ha
    · exact fun ha => hneg h (halg x ha)
  · intro C hPC hCW
    exact ⟨fun hcx => by_contra fun nh => hneg nh (hCW x hcx), fun h => hPC x (hpos h)⟩

end
end PrimePeriods.Diagonal

/-!
# Computing the schedule

For unrestricted computability we can take the identically zero clock
and use a uniform enumeration directly. No bound on evaluation time is
required in this section.
-/

namespace PrimePeriods.Diagonal
open Computable

variable {α σ : Type} [Primcodable α] [Primcodable σ]

/-- Recursion with an external parameter, phrased using equations. -/
lemma comp_rec {F : α → ℕ → σ} {g : α → ℕ × σ → σ}
    (h0 : Computable fun a => F a 0) (hg : Computable₂ g)
    (hs : ∀ a n, F a (n+1) = g a (n,F a n)) : Computable₂ F := by
  let G (p : α × ℕ) (b : ℕ × σ) := g p.1 b
  have hG : Computable₂ G := (hg.comp (fst.comp fst) snd).to₂
  apply (Computable.nat_rec (h := G) snd (h0.comp fst) hG).of_eq
  rintro ⟨a,n⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    change g a (n, Nat.rec (F a 0) (fun i y => g a (i,y)) n) = F a (n+1)
    rw [hs]
    exact congrArg (fun y => g a (n,y)) ih

lemma all_range {f : α → ℕ → Bool} (hf : Computable₂ f) :
    Computable₂ (fun a n => (List.range n).all (f a)) := by
  apply comp_rec (g := fun a p => p.2 && f a p.1)
  · exact Computable.const true
  · exact (Primrec.and.to_comp.comp (snd.comp snd) (hf.comp fst (fst.comp snd))).to₂
  · intro a n
    simp [List.range_succ]

lemma any_range {f : α → ℕ → Bool} (hf : Computable₂ f) :
    Computable₂ (fun a n => (List.range n).any (f a)) := by
  apply comp_rec (g := fun a p => p.2 || f a p.1)
  · exact Computable.const false
  · exact (Primrec.or.to_comp.comp (snd.comp snd) (hf.comp fst (fst.comp snd))).to₂
  · intro a n
    simp [List.range_succ]

def freeClock (_ : ℕ) := 0

def Decides (R : ℕ → Relation) : Prop :=
  Computable (fun p : (ℕ × ℕ) × ℕ => R p.1.1 p.1.2 p.2)

variable {R : ℕ → Relation}

lemma comp_ready (hR : Decides R) :
    Computable (fun p : ℕ × ℕ × ℕ => ready (R p.1) freeClock p.2.1 p.2.2) := by
  unfold Decides at hR
  have hf : Computable₂ (fun p : ℕ × ℕ => fun t => !(R p.1 p.2 t)) := by
    unfold Computable₂
    exact Primrec.not.to_comp.comp hR
  have ha : Computable₂ (fun p : ℕ × ℕ => fun i =>
      (List.range (p.2+1)).any fun t => !(R p.1 i t)) := by
    unfold Computable₂
    have hp : Computable (fun p : (ℕ × ℕ) × ℕ => (p.1.1, p.2)) := (fst.comp fst).pair snd
    have hn : Computable (fun p : (ℕ × ℕ) × ℕ => p.1.2.succ) := succ.comp (snd.comp fst)
    have h := (any_range hf).comp hp hn
    exact h
  have hz : Computable (fun p : ℕ × ℕ × ℕ => (List.range (p.2.1+1)).all fun i =>
      (List.range (p.2.2+1)).any fun t => !(R p.1 i t)) :=
    by
      have hp : Computable (fun p : ℕ × ℕ × ℕ => (p.1, p.2.2)) := fst.pair (snd.comp snd)
      have hn : Computable (fun p : ℕ × ℕ × ℕ => p.2.1.succ) := succ.comp (fst.comp snd)
      have h := (all_range ha).comp hp hn
      exact h
  refine hz.of_eq ?_
  intro a
  simp [ready, freeClock]

lemma comp_index (hR : Decides R) :
    Computable₂ (fun e => index (R e) freeClock) := by
  apply comp_rec (g := fun e p =>
    bif ready (R e) freeClock p.2 p.1 then p.2+1 else p.2)
  · exact Computable.const 0
  · have hh := comp_ready hR
    have hp : Computable (fun p : ℕ × ℕ × ℕ => (p.1,p.2.2,p.2.1)) :=
      fst.pair ((snd.comp snd).pair (fst.comp snd))
    exact (Computable.cond (hh.comp hp)
      (succ.comp (snd.comp snd)) (snd.comp snd)).to₂
  · intro e n
    rw [index_succ, Bool.cond_eq_ite]
    rfl

lemma comp_acts (hR : Decides R) :
    Computable₂ (fun e => acts (R e) freeClock) :=
  ((comp_ready hR).comp (fst.pair (((comp_index hR).comp fst snd).pair snd))).to₂

end PrimePeriods.Diagonal

/-!
# Rational arithmetic on the output codes of §8

No fraction reduction is needed. A pair of unsigned numerators suffices
for a signed numerator. The third field stores the denominator minus one.
-/
namespace PrimePeriods.Names

def pos (u : ℕ) := u.unpair.1.unpair.1
def neg (u : ℕ) := u.unpair.1.unpair.2
def plus (u v : ℕ) :=
  Nat.pair (Nat.pair (pos u * denom v + pos v * denom u)
    (neg u * denom v + neg v * denom u)) (denom u * denom v - 1)

def less (u v : ℕ) := decide (cross u v 0 < cross v u 0)

def jumpCode (a b n : ℕ) := Nat.pair (Nat.pair a b) (256 * 16^n - 1)

lemma decode_zero : decode 0 = 0 := by simp [decode]

lemma decode_plus (u v : ℕ) : decode (plus u v) = decode u + decode v := by
  have hh : 1 ≤ denom u * denom v := Nat.one_le_iff_ne_zero.mpr (by unfold denom; positivity)
  simp only [decode, plus, Nat.unpair_pair]
  rw [← Nat.cast_one (R := ℚ), ← Nat.cast_add, Nat.sub_add_cancel hh]
  unfold pos neg denom
  push_cast
  field_simp
  ring

lemma less_iff (u v : ℕ) : less u v = true ↔ decode u < decode v := by
  unfold less
  rw [decide_eq_true_eq, ← Nat.cast_lt (α := ℚ)]
  simp only [cross, denom, decode, pow_zero, mul_one]
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

lemma decode_jump (a b n : ℕ) :
    decode (jumpCode a b n) = ((a:ℚ) - b) * Diagonal.step n := by
  have hh : 1 ≤ 256 * 16^n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  simp only [decode, jumpCode, Nat.unpair_pair]
  rw [← Nat.cast_one (R := ℚ), ← Nat.cast_add, Nat.sub_add_cancel hh]
  unfold Diagonal.step
  push_cast
  simp only [one_div, ← inv_pow, div_eq_mul_inv, mul_inv]
  ring

lemma prim_plus : Primrec₂ plus := by
  have hp : Primrec pos := Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hm : Primrec neg := Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hd : Primrec denom := prim_denom Primrec.id
  have h (f : ℕ → ℕ) (hf : Primrec f) :
      Primrec₂ (fun u v => f u * denom v + f v * denom u) := by
    exact Primrec.nat_add.comp
      (Primrec.nat_mul.comp (hf.comp Primrec.fst) (hd.comp Primrec.snd))
      (Primrec.nat_mul.comp (hf.comp Primrec.snd) (hd.comp Primrec.fst))
  exact Primrec₂.natPair.comp (Primrec₂.natPair.comp (h pos hp) (h neg hm))
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (hd.comp Primrec.fst) (hd.comp Primrec.snd))
    (Primrec.const 1))

lemma prim_less : Primrec₂ less := by
  have h : PrimrecPred (fun p : ℕ × ℕ => cross p.1 p.2 0 < cross p.2 p.1 0) :=
    Primrec.nat_lt.comp (prim_cross Primrec.fst Primrec.snd (Primrec.const 0))
      (prim_cross Primrec.snd Primrec.fst (Primrec.const 0))
  exact h.decide

lemma prim_jump (a b : ℕ) : Primrec (jumpCode a b) :=
  Primrec₂.natPair.comp (Primrec.const (Nat.pair a b)) (Primrec.nat_sub.comp
    (Primrec.nat_mul.comp (Primrec.const 256)
      ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (Primrec.const 16) Primrec.id))
    (Primrec.const 1))

end PrimePeriods.Names

/-!
# Compiling the diagonal approximation to actual program codes
-/

namespace PrimePeriods.Diagonal
open Names Computable Nat.Partrec

variable (R : ℕ → Relation) (b : ℕ → ℕ) (z : ℕ → ℕ → ℕ)

def nextCode (e n q : ℕ) : ℕ :=
  bif acts (R e) freeClock n then
    plus q (bif less (plus (b n) q) (z (index (R e) freeClock n) n)
      then jumpCode 0 1 n else jumpCode 1 0 n)
  else q

def shiftCode (e : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => nextCode R b z e n (shiftCode e n)

def resultCode (e n : ℕ) := plus (b n) (shiftCode R b z e n)

lemma decode_shift (e n : ℕ) :
    decode (shiftCode R b z e n) =
    offset (R e) freeClock (decode ∘ b) (fun j => decode ∘ z j) n := by
  induction n with
  | zero => exact decode_zero
  | succ n ih =>
    rw [shiftCode,nextCode,offset]
    simp only [Function.comp_apply, Bool.cond_eq_ite, less_iff, decode_plus, ih]
    split_ifs <;> simp [decode_plus, decode_jump, ih, sub_eq_add_neg]

lemma decode_result (e n : ℕ) :
    decode (resultCode R b z e n) =
    output (R e) freeClock (decode ∘ b) (fun j => decode ∘ z j) n := by
  rw [resultCode,decode_plus,decode_shift]
  rfl

variable {R b z}

theorem computable_result (hR : Decides R) (hb : Computable b) (hz : Computable₂ z) :
    Computable₂ (resultCode R b z) := by
  have hn : Computable (fun p : ℕ × ℕ × ℕ => p.2.1) := fst.comp snd
  have hq : Computable (fun p : ℕ × ℕ × ℕ => p.2.2) := snd.comp snd
  have ha := (comp_acts hR).comp fst hn
  have hi := (comp_index hR).comp fst hn
  have hlt := prim_less.to_comp.comp (prim_plus.to_comp.comp (hb.comp hn) hq) (hz.comp hi hn)
  have hstep := Computable.cond hlt
    ((prim_jump 0 1).to_comp.comp hn) ((prim_jump 1 0).to_comp.comp hn)
  have hnext : Computable₂ (fun e (p : ℕ × ℕ) => nextCode R b z e p.1 p.2) :=
    (Computable.cond ha (prim_plus.to_comp.comp hq hstep) hq).to₂
  have hshift : Computable₂ (shiftCode R b z) :=
    comp_rec (Computable.const 0) hnext (by intros; rfl)
  exact (prim_plus.to_comp.comp (hb.comp snd) (hshift.comp fst snd)).to₂

/-- Specializing a single two-input program gives a primitive recursive
map from problem instances to program codes for rational sequences. -/
theorem specialize {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) :
    ∃ c : ℕ → Code, Primrec c ∧ ∀ e n, (c e).eval n = Part.some (f e n) := by
  have h : Computable (Nat.unpaired f) :=
    hf.comp (fst.comp Computable.unpair) (snd.comp Computable.unpair)
  obtain ⟨k,hk⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h.partrec)
  refine ⟨k.curry, Code.primrec₂_curry.comp (Primrec.const k) Primrec.id, ?_⟩
  intro e n
  rw [Code.eval_curry,hk]
  change Part.some (Nat.unpaired f (Nat.pair e n)) = _
  simp [Nat.unpaired]

end PrimePeriods.Diagonal

/-!
# Promised Σ⁰₂-completeness from uniform enumerations

The upper and lower bounds use the same representation of programs,
rational outputs and fast names. The hardness result produces a primitive
recursive map on indices. There is no time bound on running the resulting
programs.
-/

namespace PrimePeriods.Diagonal
open Names Nat.Partrec

lemma precision (n : ℕ) : (eps (4*n+11) : ℝ) = (step n : ℝ)/16 := by
  rw [step_real]
  unfold eps
  push_cast
  rw [show 4*n+11+1 = 4*n+12 by omega, pow_add, pow_mul]
  norm_num
  ring

/-- A uniform enumeration supplies the rational table at the increased
precision required by diagonalization. -/
theorem table {w : Code} {W : ℝ → Prop} (hw : Enumerates w W) :
    ∃ z : ℕ → ℕ → ℕ, Computable₂ z ∧ ∀ x, W x → ∃ j, Accurate (decode ∘ z j) x := by
  obtain ⟨y,hy,hW⟩ := hw
  let z (j n : ℕ) : ℕ := Classical.choose (hy j (4*n+11))
  have hz (j n : ℕ) : z j n ∈ w.eval (Nat.pair j (4*n+11)) ∧
      |(decode (z j n) : ℝ) - y j| ≤ (eps (4*n+11) : ℝ) :=
    Classical.choose_spec (hy j (4*n+11))
  refine ⟨z, ?_, ?_⟩
  · have hn : Primrec (fun p : ℕ × ℕ => 4*p.2 + 11) :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd) (Primrec.const 11)
    have h := Code.eval_part.comp (Computable.const w)
      (Primrec₂.natPair.comp Primrec.fst hn).to_comp
    exact h.of_eq fun p => Part.eq_some_iff.mpr (hz p.1 p.2).1
  · intro x hx
    obtain ⟨j,rfl⟩ := (hW x).mp hx
    exact ⟨j, fun n => (hz j n).2.trans_eq (precision n)⟩

/-- For every computable Boolean matrix, the output code names a
transcendental real. Positive instances land in P, negative ones outside W. -/
theorem hard {P W : ℝ → Prop} {s : ℝ} {w : Code}
    (hw : Enumerates w W) (hs : 1/240 < s ∧ s < 1-1/240) (hst : Transcendental ℚ s)
    (hsw : W s) (hp : ∀ q : ℚ, P (s+q)) (halg : ∀ x : ℝ, IsAlgebraic ℚ x → W x)
    {R : ℕ → Relation} (hR : Decides R) :
    ∃ c : ℕ → Code, Primrec c ∧ ∀ e, ∃ x ∈ Set.Ioo (0:ℝ) 1,
      Transcendental ℚ x ∧ IsName (c e) id x ∧
      (Positive (R e) → P x) ∧ (¬Positive (R e) → ¬W x) ∧
      ∀ C : ℝ → Prop, (∀ y, P y → C y) → (∀ y, C y → W y) → (C x ↔ Positive (R e)) := by
  obtain ⟨z,hz,hcover⟩ := table hw
  obtain ⟨i,hi⟩ := hcover s hsw
  have hb : Computable (z i) := hz.comp (Computable.const i) Computable.id
  obtain ⟨c,hc,heval⟩ := specialize (computable_result hR hb hz)
  refine ⟨c,hc,?_⟩
  intro e
  have hcov : Covers (fun j => decode ∘ z j) W := fun x _ => hcover x
  obtain ⟨x,hx,ht,hfast,hsep⟩ := reduction hs hst hp halg hi hcov (R e) freeClock
  refine ⟨x,hx,ht,?_,hsep⟩
  intro n
  exact ⟨resultCode R (z i) z e n, Part.eq_some_iff.mp (heval e n),
    by rw [decode_result]; exact hfast n⟩

end PrimePeriods.Diagonal

namespace PrimePeriods
open Names Diagonal Nat.Partrec

/-- A primitive recursive matrix characterizes membership on every
program satisfying the fast-name promise. -/
def SigmaTwoOnNames (C : ℝ → Prop) : Prop :=
  ∃ M : Code × ℕ × ℕ → Bool, Primrec M ∧ ∀ (c : Code) (x : ℝ), IsName c id x →
    (C x ↔ ∃ j, ∀ t, M (c,j,t) = true)

/-- The reduction is uniform in e and lands inside the stronger promise. -/
def HardOnTranscendentals (C : ℝ → Prop) : Prop :=
  ∀ R : ℕ → Relation, Decides R →
    ∃ c : ℕ → Code, Primrec c ∧ ∀ e, ∃ x ∈ Set.Ioo (0:ℝ) 1,
      Transcendental ℚ x ∧ IsName (c e) id x ∧ (C x ↔ ∃ j, ∀ t, R e j t = true)

theorem upper_bound {C : ℝ → Prop} {u : Code} (h : Enumerates u C) : SigmaTwoOnNames C := by
  refine ⟨fun p => compareAt p.1 u p.2.1 p.2.2, ?_, fun _ _ => membership_iff h⟩
  have ht := matrix_primrec u

  exact ht.decide.of_eq fun _ => by simp

/-- The computability part of Theorem 2 conditional on the enumerations
and elementary class/seed properties. Independent of all prime estimates. -/
theorem theorem2 {P C W : ℝ → Prop} {u w : Code} {s : ℝ}
    (hc : Enumerates u C) (hw : Enumerates w W)
    (hPC : ∀ y, P y → C y) (hCW : ∀ y, C y → W y)
    (hs : 1/240 < s ∧ s < 1-1/240) (hst : Transcendental ℚ s)
    (hp : ∀ q : ℚ, P (s+q)) (halg : ∀ x : ℝ, IsAlgebraic ℚ x → W x) :
    SigmaTwoOnNames C ∧ HardOnTranscendentals C := by
  refine ⟨upper_bound hc, ?_⟩
  intro R hR
  have hsw := hCW s (hPC s (by simpa using hp 0))
  obtain ⟨c,hc',hr⟩ := hard hw hs hst hsw hp halg hR
  refine ⟨c,hc',?_⟩
  intro e
  obtain ⟨x,hx,ht,hn,_,_,hm⟩ := hr e
  exact ⟨x,hx,ht,hn,hm C hPC hCW⟩

end PrimePeriods

/-!
# Uniform names from decidable enclosures (§8)

The candidate i codes two rational endpoints and arbitrary auxiliary data,
such as a Taylor precision, a grid and a collection of rational box bounds.
The hypotheses on the checker separate semialgebraic decision and existence
of arbitrarily tight enclosures from effective search. No computable rate
of convergence is required.
-/

namespace PrimePeriods.Names
open Nat.Partrec

def lowCode (i : ℕ) := i.unpair.1.unpair.1
def highCode (i : ℕ) := i.unpair.1.unpair.2

def Enclosures (P : ℝ → Prop) : Prop :=
  ∃ (y : ℕ → ℝ) (check : ℕ → ℕ → Bool), (∀ x, P x ↔ ∃ j, y j = x) ∧
    Computable₂ check ∧
    (∀ j i, check j i = true →
      (decode (lowCode i) : ℝ) ≤ y j ∧ y j ≤ (decode (highCode i) : ℝ)) ∧
    (∀ j, ∀ ε : ℚ, 0 < ε → ∃ i, check j i = true ∧
      decode (highCode i) - decode (lowCode i) ≤ ε)

def narrow (i n : ℕ) := decide (decode (highCode i) - decode (lowCode i) ≤ 2 * eps (n+1))

lemma narrow_iff (i n : ℕ) :
    narrow i n = true ↔ decode (highCode i) - decode (lowCode i) ≤ eps n := by
  have he : 2 * eps (n+1) = eps n := by
    unfold eps
    rw [pow_succ (1/2:ℚ) (n+1)]
    ring
  simp [narrow,he]

def candidate (check : ℕ → ℕ → Bool) (a i : ℕ) : Option ℕ :=
  bif check a.unpair.1 i && narrow i a.unpair.2 then some (lowCode i) else none

lemma computable_candidate {check : ℕ → ℕ → Bool} (hc : Computable₂ check) :
    Computable₂ (candidate check) := by
  have hl : Primrec lowCode :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hu : Primrec highCode :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hj : Primrec (fun p : ℕ × ℕ => p.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have hn : Primrec (fun p : ℕ × ℕ => p.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have h : Primrec (fun p : ℕ × ℕ => narrow p.2 p.1.unpair.2) :=
    (prim_bound (hu.comp Primrec.snd) (hl.comp Primrec.snd) (Primrec.succ.comp hn)).decide
  have ok := Primrec.and.to_comp.comp (hc.comp hj.to_comp Computable.snd) h.to_comp
  exact (Computable.cond ok (Primrec.option_some.comp (hl.comp Primrec.snd)).to_comp
    (Computable.const none)).to₂

theorem enumeration {P : ℝ → Prop} (hyp : Enclosures P) :
    ∃ c : Code, Enumerates c P := by
  obtain ⟨y,check,hy,hc,hs,ht⟩ := hyp
  have h := Partrec.rfindOpt (computable_candidate hc)
  obtain ⟨c,he⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h)
  refine ⟨c,y,?_,hy⟩
  intro j n
  obtain ⟨i,hi,hgap⟩ := ht j (eps n) (by unfold eps; positivity)
  have hd : (Nat.rfindOpt (candidate check (Nat.pair j n))).Dom := by
    refine Nat.rfindOpt_dom.mpr ⟨i,lowCode i,?_⟩
    simp [candidate,hi,(narrow_iff i n).mpr hgap]
  rw [he]
  refine ⟨_,Part.get_mem hd,?_⟩
  generalize hv : (Nat.rfindOpt (candidate check (Nat.pair j n))).get hd = v
  obtain ⟨k,hk⟩ := Nat.rfindOpt_spec (hv ▸ Part.get_mem hd :
    v ∈ Nat.rfindOpt (candidate check (Nat.pair j n)))
  simp only [candidate, Nat.unpair_pair, Bool.cond_eq_ite, Bool.and_eq_true, narrow_iff] at hk
  split at hk
  · rename_i hpass
    obtain ⟨hl,hu⟩ := hs j k hpass.1
    have hg : (decode (highCode k) : ℝ) - decode (lowCode k) ≤ (eps n : ℝ) := by
      exact_mod_cast hpass.2
    have heq : v = lowCode k := by simpa [eq_comm] using hk
    rw [heq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp at hk

end PrimePeriods.Names

namespace PrimePeriods
open Names

/-- The uniform search and both promised complexity results together. -/
theorem from_enclosures {P C W : ℝ → Prop} {s : ℝ}
    (hc : Enclosures C) (hw : Enclosures W)
    (hPC : ∀ y, P y → C y) (hCW : ∀ y, C y → W y)
    (hs : 1/240 < s ∧ s < 1-1/240) (hst : Transcendental ℚ s)
    (hp : ∀ q : ℚ, P (s+q)) (halg : ∀ x : ℝ, IsAlgebraic ℚ x → W x) :
    (∃ u, Enumerates u C) ∧ SigmaTwoOnNames C ∧ HardOnTranscendentals C := by
  obtain ⟨u,hu⟩ := enumeration hc
  obtain ⟨w,hw'⟩ := enumeration hw
  exact ⟨⟨u,hu⟩,theorem2 hu hw' hPC hCW hs hst hp halg⟩

end PrimePeriods

/-!
# Approximating an individual period by counting successful words

The constant below can depend on the rule. The bound counts evaluations
and controls the dyadic denominator. It does not bound the cost of a
single evaluation or construct a machine for semialgebraic sign tests.
-/

namespace PrimePeriods
open Finset Filter
variable {C : Family} {R : Rule C}

noncomputable def Rule.count (R : Rule C) (h : ℕ) :=
  (univ.filter fun w => R.test h w = true).card

lemma count_eq (R : Rule C) (h : ℕ) :
    R.beta h = (R.count h : ℝ) / 2^(R.width h) := by
  simp [Rule.beta, Walsh.mean, bit, Rule.count, ← sum_filter]

theorem GridBound.approximations (g : GridBound R) :
    ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, let h := c*(n+1)
      Fintype.card (Word (R.width h)) ≤ 2^h ∧
      R.count h ≤ 2^(R.width h) ∧
      |(R.count h : ℝ) / 2^(R.width h) - R.value| ≤ (Names.eps n : ℝ) := by
  obtain ⟨γ,hγ,hu,he⟩ := g
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hγ.le hu
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  obtain ⟨c,hc,hc',hsmall⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((eventually_ge_atTop N).and (ht.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)))).exists
  refine ⟨c,hc,?_⟩
  intro n
  let h := c*(n+1)
  have hw : R.width h ≤ h := by have := R.width_bound h; omega
  have heq : Fintype.card (Word (R.width h)) = 2^(R.width h) := by simp [Word,Fintype.card_finset]
  refine ⟨heq.trans_le (Nat.pow_le_pow_right (by decide) hw), ?_, ?_⟩
  · exact (card_filter_le _ _).trans_eq ((card_univ).trans heq)
  · rw [← count_eq]
    refine (hN h (hc'.trans (Nat.le_mul_of_pos_right c (Nat.succ_pos n)))).trans ?_
    unfold h Names.eps
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hsmall.le _

/-- This approximation statement is independent of every prime estimate. -/
theorem individual (A : Averaging C) (M : MidpointEstimate C)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hm : ListPeriod C x) :
    ∃ R : Rule C, ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, let h := c*(n+1)
      Fintype.card (Word (R.width h)) ≤ 2^h ∧
      R.count h ≤ 2^(R.width h) ∧
      |(R.count h : ℝ) / 2^(R.width h) - x| ≤ (Names.eps n : ℝ) := by
  obtain ⟨R,rfl⟩ := (normal_form A x hx).mp hm
  exact ⟨R,(grid_of_midpoints M R).approximations⟩

end PrimePeriods

/-!
# An elementary supply of primes

The central binomial coefficient gives a lower bound for the number of
primes below a power of two. This avoids any prime number theorem for
the principal character.
-/

noncomputable section
namespace PrimePeriods.Arithmetic
open Finset Filter
open scoped Topology

lemma binomial_bound {n : ℕ} (hn : 0 < n) :
    n.centralBinom ≤ (2*n)^(primes (2*n)).card := by
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have he : ∏ p ∈ primes (2*n), f p = n.centralBinom := by
    refine Eq.trans ?_ (Nat.prod_pow_factorization_centralBinom n)
    exact prod_filter_of_ne fun p _ h => by
      contrapose! h
      simp only [f, Nat.factorization_eq_zero_of_not_prime n.centralBinom h, pow_zero]
  rw [← he, ← prod_const]
  exact prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega)

lemma prime_count_lower {h : ℕ} (hh : 4 ≤ h) :
    2^h < 2 * h * ((primes (2^h-1)).card+1) := by
  let n := 2^(h-2)
  have he : 2^h = 4*n := by
    calc
      _ = 2^(2+(h-2)) := by rw [Nat.add_sub_of_le (by omega : 2 ≤ h)]
      _ = 4*n := by rw [pow_add]; rfl
  have hn : 4 ≤ n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ h-2)
  have hcard : (primes (2*n)).card ≤ (primes (2^h-1)).card := by
    apply card_le_card
    exact filter_subset_filter _ (range_mono (by omega))
  have hb : n.centralBinom ≤ (2^h)^(primes (2^h-1)).card :=
    (binomial_bound (by omega : 0 < n)).trans <|
      (Nat.pow_le_pow_left (by omega : 2*n ≤ 2^h) _).trans (Nat.pow_le_pow_right (by positivity) hcard)
  have hpow : 2^(2*n) < 2^(h*((primes (2^h-1)).card+1)) := by
    rw [pow_mul, pow_mul, pow_succ (2^h), mul_comm _ (2^h)]
    exact (Nat.four_pow_lt_mul_centralBinom n hn).trans_le
      (Nat.mul_le_mul (by omega) hb)
  have hc := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  rw [mul_assoc]
  omega

lemma many_primes {u : ℝ} (hu : 1 < u) (hu' : u < 2) :
    ∀ᶠ h : ℕ in atTop, u^h ≤ ((primes (2^h-1)).card : ℝ) := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by linarith : 0 ≤ u / 2) ((div_lt_one (by norm_num)).mpr (by linarith))).const_mul 4
  simp only [mul_zero,pow_one] at ht
  filter_upwards [eventually_ge_atTop 4,ht.eventually_lt_const zero_lt_one] with h hh hsmall
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc,div_lt_one (by positivity)] at hsmall
  have hb : (2:ℝ)^h < 2 * (h:ℝ) * ((primes (2^h-1)).card+1:ℝ) := by
    exact_mod_cast prime_count_lower hh
  have hl : 1 ≤ u^h := one_le_pow₀ hu.le
  by_contra! hbad
  have hc : ((primes (2^h-1)).card:ℝ)+1 ≤ 2 * u^h := by linarith
  linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) h)]

end PrimePeriods.Arithmetic
end

/-!
# A nonprincipal Dirichlet character for each quadratic twist

For odd n, the Kronecker character modulo 4m has value (m/n).
For squarefree odd m > q, choose a prime p of m missing from q.
A nonsquare modulo p and 1 modulo 4(m/p)q give a witness at which
the twisted character has value −1, even if m and q share factors.
-/

noncomputable section
namespace PrimePeriods.Arithmetic
open Finset
open scoped Classical

variable {m q : ℕ}

private lemma odd_ne {n : ℕ} (h : Odd n) : n ≠ 0 := by
  have := Nat.odd_iff.mp h
  omega

def twistValue (m : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if Odd n then (jacobiSym (m:ℤ) n : ℂ) * χ n else 0

lemma twist_mod (m : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) :
    twistValue m χ (n % (4*m*q)) = twistValue m χ n := by
  have he : Odd (n % (4*m*q)) ↔ Odd n := by
    rw [Nat.odd_iff,Nat.odd_iff,Nat.mod_mod_of_dvd _ (by
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) m) q)]
  unfold twistValue
  rw [if_congr he rfl rfl]
  split
  · rename_i hn
    have hc : ((n % (4*m*q) : ℕ) : ZMod q) = n :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_mod_of_dvd n (dvd_mul_left q _))
    have hj : jacobiSym (m:ℤ) (n % (4*m*q)) = jacobiSym (m:ℤ) n := by
      rw [jacobiSym.mod_right _ (he.mpr hn),jacobiSym.mod_right _ hn]
      simp only [Int.natAbs_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_right (4*m) q)]
    rw [hc,hj]
  · rfl

lemma twist_mul (m : ℕ) (χ : DirichletCharacter ℂ q) (a b : ℕ) :
    twistValue m χ (a*b) = twistValue m χ a * twistValue m χ b := by
  unfold twistValue
  simp only [Nat.odd_mul]
  by_cases ha : Odd a
  · by_cases hb : Odd b
    · simp only [ha,hb,and_self,if_true,Nat.cast_mul,map_mul,
        jacobiSym.mul_right' _ (odd_ne ha) (odd_ne hb),Int.cast_mul]
      ring
    · simp [hb]
  · simp [ha]

lemma twist_nonunit (m : ℕ) (χ : DirichletCharacter ℂ q) {n : ℕ}
    (h : ¬n.Coprime (4*m*q)) : twistValue m χ n = 0 := by
  unfold twistValue
  split
  · rename_i hn
    by_cases hq : n.Coprime q
    · have h4 : n.Coprime 4 := (Nat.coprime_two_right.mpr hn).pow_right 2
      have hm : ¬m.Coprime n := fun hmn => h ((h4.mul_right hmn.symm).mul_right hq)
      have hz : jacobiSym (m:ℤ) n = 0 := jacobiSym.eq_zero_iff.mpr
        ⟨odd_ne hn,by rw [Int.gcd_natCast_natCast]; exact hm⟩
      simp [hz]
    · simp [MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime _ _).mp hq)]
  · rfl

def twist (m : ℕ) [NeZero (4*m*q)] (χ : DirichletCharacter ℂ q) :
    DirichletCharacter ℂ (4*m*q) where
  toFun x := twistValue m χ x.val
  map_one' := by
    change twistValue m χ (1 : ZMod (4*m*q)).val = 1
    rw [← Nat.cast_one, ZMod.val_natCast,twist_mod]
    simp [twistValue]
  map_mul' x y := by
    rw [ZMod.val_mul,twist_mod,twist_mul]
  map_nonunit' x hx := by
    apply twist_nonunit
    intro hc
    exact hx (by simpa using (ZMod.isUnit_iff_coprime _ _).mpr hc)

lemma twist_apply [NeZero (4*m*q)] (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : Odd n) :
    twist m χ n = (jacobiSym (m:ℤ) n : ℂ) * χ n := by
  change twistValue m χ (n : ZMod (4*m*q)).val = _
  rw [ZMod.val_natCast,twist_mod,twistValue,if_pos hn]

lemma missing_factor (hq : 0 < q) (hqm : q < m) (hm : Squarefree m) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ¬ p ∣ q := by
  by_contra! h
  have hs : m.primeFactors ⊆ q.primeFactors := by
    intro p hp
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨h1,h _ h1 h2,hq.ne'⟩
  have hd : m ∣ q := by
    nth_rw 1 [← Nat.prod_primeFactors_of_squarefree hm]
    exact (prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd q)
  exact (not_le_of_gt hqm) (Nat.le_of_dvd hq hd)

lemma witness (hq : 0 < q) (hqm : q < m) (ho : Odd m) (hm : Squarefree m) :
    ∃ n : ℕ, Odd n ∧ n ≡ 1 [MOD q] ∧ jacobiSym (m:ℤ) n = -1 := by
  obtain ⟨p,hp,hpm,hpq⟩ := missing_factor hq hqm hm
  have hp2 := ho.of_dvd_nat hpm
  haveI : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact fun h => hp2.not_two_dvd_nat (h ▸ dvd_rfl)
  obtain ⟨t,ht⟩ := quadraticChar_exists_neg_one hchar
  obtain ⟨w,rfl⟩ := hpm
  have hw : w ≠ 0 := right_ne_zero_of_mul hm.ne_zero
  have hc : p.Coprime (4*w*q) :=
    (((Nat.coprime_two_right.mpr hp2).pow_right 2).mul_right (Nat.coprime_of_squarefree_mul hm)).mul_right
      (hp.coprime_iff_not_dvd.mpr hpq)
  obtain ⟨n,hnp,hn⟩ := Nat.chineseRemainder hc t.val 1
  have hn4 : n % 4 = 1 := hn.of_dvd (dvd_mul_of_dvd_left (dvd_mul_right 4 w) q)
  have hnw : n ≡ 1 [MOD w] := hn.of_dvd (dvd_mul_of_dvd_left (dvd_mul_left w 4) q)
  have h1 : jacobiSym (n:ℤ) w = 1 := by
    refine (jacobiSym.mod_left' (a₂ := (1:ℕ)) ?_).trans (by simp [jacobiSym.one_left])
    exact_mod_cast (show n % w = 1 % w from hnw)
  have h2 : jacobiSym (n:ℤ) p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_natCast,
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hnp,ZMod.natCast_zmod_val]
    exact ht
  refine ⟨n,Nat.odd_iff.mpr (by omega),hn.of_dvd (dvd_mul_left q _),?_⟩
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' ho hn4,
    jacobiSym.mul_right' _ hp.ne_zero hw,h2,h1,mul_one]

theorem twist_ne_one [NeZero (4*m*q)] (χ : DirichletCharacter ℂ q)
    (hq : 0 < q) (hqm : q < m) (ho : Odd m) (hm : Squarefree m) : twist m χ ≠ 1 := by
  obtain ⟨n,hno,hnq,hn⟩ := witness hq hqm ho hm
  have he := twist_apply (m := m) χ hno
  rw [hn,(ZMod.natCast_eq_natCast_iff _ _ _).mpr hnq,Nat.cast_one,map_one,mul_one] at he
  intro h
  rw [h] at he
  by_cases hu : IsUnit (n : ZMod (4*m*q))
  · rw [MulChar.one_apply hu] at he
    norm_num at he
  · rw [MulChar.map_nonunit _ hu] at he
    norm_num at he

end PrimePeriods.Arithmetic
end

/-!
# The external analytic input and partial summation

Only the nonprincipal case of equation (12) is needed. We use integer
cutoffs, allow imprimitive characters and keep the constant uniform.
No conclusion about prime densities or individual rules is assumed.
-/

noncomputable section
namespace PrimePeriods
open Finset Filter
open scoped Topology Classical

def Equation12 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ X q : ℕ, 2 ≤ X → 0 < q →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ p ∈ primes X, logWeight χ p‖ ≤
        K * Real.sqrt X * (Real.log (2 * (q:ℝ) * X))^2

namespace Arithmetic

def g (n : ℕ) : ℝ := 1 / Real.log (max 2 (n:ℝ))

lemma g_pos (n : ℕ) : 0 < g n := one_div_pos.mpr
  (Real.log_pos (lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_max_left _ _)))

lemma g_anti : Antitone g := by
  intro a b hab
  have ha : (1:ℝ) < max 2 (a:ℝ) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  exact one_div_le_one_div_of_le (Real.log_pos ha) <|
    Real.log_le_log (by linarith) (max_le_max le_rfl (by exact_mod_cast hab))

lemma prime_succ (f : ℕ → ℂ) (n : ℕ) :
    (∑ p ∈ primes (n+1), f p) = (∑ p ∈ primes n, f p) +
      if (n+1).Prime then f (n+1) else 0 := by
  simp only [primes,sum_filter,sum_range_succ]

/-- Discrete integration by parts. The reciprocal logarithm is held
constant at and below two, so all boundary terms are well-defined. -/
lemma remove_log {f : ℕ → ℂ} {B : ℝ} {N : ℕ}
    (h : ∀ X ≤ N, ‖∑ p ∈ primes X, f p * (Real.log p : ℂ)‖ ≤ B) :
    ‖∑ p ∈ primes N, f p‖ ≤ g 0 * B := by
  let L (n : ℕ) := ∑ p ∈ primes n, f p * (Real.log p : ℂ)
  let S (n : ℕ) := ∑ p ∈ primes n, f p
  let D (n : ℕ) := S n - (g n:ℂ) * L n
  have recD (n : ℕ) : D (n+1) = D n + ((g n - g (n+1) : ℝ) : ℂ) * L n := by
    unfold D S L
    rw [prime_succ,prime_succ (fun p => f p * (Real.log p : ℂ)),Complex.ofReal_sub]
    by_cases hp : (n+1).Prime
    · have hp' : (2:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast hp.two_le
      have hg : (g (n+1):ℂ) * (Real.log (n+1:ℕ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul,g,max_eq_right hp',one_div,
          inv_mul_cancel₀ (Real.log_pos (by linarith : 1 < ((n+1:ℕ):ℝ))).ne',Complex.ofReal_one]
      rw [if_pos hp,if_pos hp]
      linear_combination -f (n+1) * hg
    · rw [if_neg hp,if_neg hp]
      ring
  have bound (n : ℕ) (hn : n ≤ N) : ‖D n‖ ≤ (g 0 - g n) * B := by
    induction n with
    | zero => simp [D,S,L, show primes 0 = ∅ by decide]
    | succ n ih =>
      have he := sub_nonneg.mpr (g_anti (Nat.le_succ n))
      rw [recD]
      apply (norm_add_le _ _).trans
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg he]
      exact (add_le_add (ih (by omega))
        (mul_le_mul_of_nonneg_left (h n (by omega)) he)).trans_eq (by ring)
  change ‖S N‖ ≤ _
  rw [show S N = D N + (g N:ℂ) * L N by unfold D; ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (g_pos _).le]
  exact (add_le_add (bound N le_rfl) (mul_le_mul_of_nonneg_left (h N le_rfl) (g_pos _).le)).trans_eq
    (by ring)

lemma block_interval (h X : ℕ) :
    block h X = primes (min X (2^(h+1)-1)) \ primes (min X (2^h-1)) := by
  have h1 : 0 < 2^h := by positivity
  have h2 : 0 < 2^(h+1) := by positivity
  apply Finset.ext
  intro p
  rw [Finset.mem_sdiff]
  simp only [block,primes,mem_filter,mem_range]
  constructor
  · rintro ⟨⟨hx,hp⟩,hl⟩
    have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
    have hd := Nat.pow_log_le_self 2 hp.ne_zero
    rw [hl] at hu hd
    exact ⟨⟨by omega,hp⟩,fun hh => by omega⟩
  · rintro ⟨⟨hx,hp⟩,hl⟩
    have hlt : ¬p < min X (2^h-1)+1 := fun hh => hl ⟨hh,hp⟩
    exact ⟨⟨by omega,hp⟩, Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)⟩

lemma block_bound {f : ℕ → ℂ} {B : ℝ} {h : ℕ}
    (hu : ∀ X ≤ 2^(h+1), ‖∑ p ∈ primes X, f p‖ ≤ B) (X : ℕ) :
    ‖∑ p ∈ block h X, f p‖ ≤ 2 * B := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ h)
  have he : primes (min X (2^h-1)) ⊆ primes (min X (2^(h+1)-1)) :=
    filter_subset_filter _ (range_mono (by omega))
  rw [block_interval,sum_sdiff_eq_sub he,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hu _ (by omega)) (hu _ (by omega)))

end Arithmetic
end PrimePeriods
end

/-!
# Uniform character bounds at a dyadic scale

At scale h the twist modulus is at most 2^(4h⁴). The squared logarithm
in (12) then costs at most 49 h⁸. The same bound with a larger constant
works for every prefix, with or without the logarithm.
-/

noncomputable section
namespace PrimePeriods.Arithmetic
open Finset Filter
open scoped Topology Classical

def majorant (B : ℝ) (h : ℕ) := B * (h:ℝ)^8 * (Real.sqrt 2)^h

lemma majorant_nonneg {B : ℝ} (hb : 0 < B) (h : ℕ) : 0 ≤ majorant B h := by
  unfold majorant
  positivity

lemma majorant_small {v : ℝ} (hv : Real.sqrt 2 < v) (B : ℝ) :
    Tendsto (fun h : ℕ => majorant B h / v^h) atTop (𝓝 0) := by
  have hp := lt_trans (by positivity : 0 < Real.sqrt 2) hv
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 8 (by positivity : 0 ≤ Real.sqrt 2 / v)
    ((div_lt_one hp).mpr hv)).const_mul B
  simpa only [majorant,mul_zero,div_pow,← mul_div_assoc, mul_assoc] using ht

lemma log_size {h X q : ℕ} (hh : 1 ≤ h) (hq : 0 < q) (hX : 2 ≤ X)
    (hu : X ≤ 2^(h+1)) (hmod : q ≤ 2^(4*h^4)) :
    (Real.log (2 * (q:ℝ) * X))^2 ≤ 49 * (h:ℝ)^8 := by
  have h1 := Nat.le_self_pow (by decide : 4 ≠ 0) h
  have he : 2 * q * X ≤ 2^(7*h^4) := calc
    _ ≤ 2^1 * 2^(4*h^4) * 2^(h+1) := by rw [pow_one]; gcongr
    _ ≤ 2^(7*h^4) := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  have hn : (1:ℝ) ≤ 2 * (q:ℝ) * X := by
    exact_mod_cast (show 1 ≤ 2*q*X from Nat.succ_le_of_lt (by positivity))
  have ht : Real.log (2 * (q:ℝ) * X) ≤ 7 * (h:ℝ)^4 := calc
    _ ≤ Real.log ((2:ℝ)^(7*h^4)) := Real.log_le_log (by linarith) (by exact_mod_cast he)
    _ = (7 * (h:ℝ)^4) * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  exact (pow_le_pow_left₀ (Real.log_nonneg hn) ht 2).trans_eq (by ring)

def PrefixBounds (B : ℝ) : Prop :=
  ∀ (h X q : ℕ), 1 ≤ h → X ≤ 2^(h+1) → 0 < q → q ≤ 2^(4*h^4) →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ p ∈ primes X, logWeight χ p‖ ≤ majorant B h ∧
      ‖∑ p ∈ primes X, χ (p : ZMod q)‖ ≤ majorant B h

theorem prefix_bounds (hyp : Equation12) : ∃ B, 0 < B ∧ PrefixBounds B := by
  obtain ⟨K,hK,hsum⟩ := hyp
  have hg := g_pos 0
  refine ⟨(1+g 0)*(98*K),by positivity,?_⟩
  intro h X q hh hu hq hmod χ hχ
  have hlog (N : ℕ) (hN : N ≤ X) :
      ‖∑ p ∈ primes N, logWeight χ p‖ ≤ majorant (98*K) h := by
    by_cases h2 : 2 ≤ N
    · have hrt : Real.sqrt N ≤ 2 * Real.sqrt 2 ^ h := by
        have hn : (N:ℝ) ≤ (2:ℝ)^(h+1) := by exact_mod_cast hN.trans hu
        rw [Real.sqrt_le_iff, mul_pow, ← pow_mul, mul_comm h, pow_mul,
          Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
        rw [pow_succ] at hn
        exact ⟨by positivity,by linarith [show (0:ℝ) ≤ 2^h by positivity]⟩
      refine (hsum N q h2 hq χ hχ).trans ?_
      apply le_trans (b := K * (2 * Real.sqrt 2 ^ h) * (49 * (h:ℝ)^8))
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hrt hK.le)
          (log_size hh hq h2 (hN.trans hu) hmod) (sq_nonneg _) (by positivity)
      · unfold majorant
        exact le_of_eq (by ring)
    · have he : primes N = ∅ := by
        ext p
        refine ⟨?_,by simp⟩
        intro hp
        obtain ⟨h1,hp'⟩ := mem_filter.mp hp
        have := mem_range.mp h1
        have := hp'.two_le
        omega
      rw [he,sum_empty,norm_zero]
      exact majorant_nonneg (by positivity) _
  have hn := majorant_nonneg (show 0 < 98*K by positivity) h
  have he : majorant ((1+g 0)*(98*K)) h = (1+g 0)*majorant (98*K) h := by
    unfold majorant
    ring
  rw [he,add_mul,one_mul]
  exact ⟨(hlog X le_rfl).trans (le_add_of_nonneg_right (mul_nonneg hg.le hn)),
    (remove_log (f := fun p : ℕ => χ p) hlog).trans (le_add_of_nonneg_left hn)⟩

end PrimePeriods.Arithmetic
end

/-!
# Orthogonality in reduced residue classes

The same finite Fourier identity handles both the counts of primes
and the sums of twisted quadratic characters. Its normalization keeps
the error uniform even as the modulus varies.
-/

noncomputable section
namespace PrimePeriods.Arithmetic
open Finset Filter
open scoped Topology Classical

variable {q a : ℕ}

lemma residue_identity (hq : 0 < q) (ha : Nat.Coprime a q) (p : ℕ) :
    (∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * χ p) =
      (q.totient : ℂ) * apWeight q a p := by
  letI : NeZero q := ⟨hq.ne'⟩
  have hau := (ZMod.isUnit_iff_coprime _ _).mpr ha
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hau (p : ZMod q)]
  simp only [apWeight,ZMod.natCast_eq_natCast_iff,Nat.ModEq]
  by_cases h : a % q = p % q
  · rw [if_pos h,if_pos h.symm,mul_one]
  · rw [if_neg h,if_neg (Ne.symm h),mul_zero]

theorem residue_error (hq : 0 < q) (ha : Nat.Coprime a q) (s : Finset ℕ)
    (f : ℕ → ℂ) (main : ℂ) (E : ℝ)
    (h : ∀ χ : DirichletCharacter ℂ q,
      ‖(∑ p ∈ s, f p * χ p) - (if χ = 1 then main else 0)‖ ≤ E) :
    ‖(q.totient:ℂ) * (∑ p ∈ s, f p * apWeight q a p) - main‖ ≤ (q.totient:ℝ) * E := by
  letI : NeZero q := ⟨hq.ne'⟩
  let t (χ : DirichletCharacter ℂ q) := χ (a : ZMod q)⁻¹
  have ht : t 1 = 1 := MulChar.one_apply (IsUnit.of_mul_eq_one (a : ZMod q)
    ((ZMod.inv_mul_eq_one_of_isUnit ((ZMod.isUnit_iff_coprime _ _).mpr ha) _).mpr rfl))
  have hsum : (∑ χ : DirichletCharacter ℂ q, t χ * (∑ p ∈ s, f p * χ p)) =
      (q.totient:ℂ) * (∑ p ∈ s, f p * apWeight q a p) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    calc
      _ = f p * ∑ χ : DirichletCharacter ℂ q, t χ * χ p := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by unfold t; rw [residue_identity hq ha]; ring
  have hmain : (∑ χ : DirichletCharacter ℂ q, t χ * (if χ = 1 then main else 0)) = main := by
    simp [mul_ite,ht]
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  rw [← hsum]
  nth_rw 1 [← hmain]
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _χ : DirichletCharacter ℂ q, E := by
      apply norm_sum_le_of_le
      intro χ _
      rw [← mul_sub,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (h χ)
    _ = _ := by rw [sum_const,card_univ,hcard,nsmul_eq_mul]

lemma residue_bound (hq : 0 < q) (ha : Nat.Coprime a q) (s : Finset ℕ)
    (f : ℕ → ℂ) (E : ℝ)
    (h : ∀ χ : DirichletCharacter ℂ q, ‖∑ p ∈ s, f p * χ p‖ ≤ E) :
    ‖∑ p ∈ s, f p * apWeight q a p‖ ≤ E := by
  have he := residue_error hq ha s f 0 E (by simpa using h)
  rw [sub_zero,norm_mul,Complex.norm_natCast] at he
  exact le_of_mul_le_mul_left he (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq))

lemma principal_error (hq : 0 < q) (X : ℕ) :
    ‖(∑ p ∈ primes X, (1 : DirichletCharacter ℂ q) p) - ((primes X).card : ℂ)‖ ≤
      (q:ℝ)+1 := by
  let f (p : ℕ) := (1 : DirichletCharacter ℂ q) p - 1
  have he : (∑ p ∈ primes X, f p) =
      (∑ p ∈ primes X, (1 : DirichletCharacter ℂ q) p) - ((primes X).card : ℂ) := by
    simp [f,sum_sub_distrib]
  let s := (primes X).filter fun p => p ≤ q
  have he' : (∑ p ∈ s, f p) = (∑ p ∈ primes X, f p) := by
    refine sum_filter_of_ne fun p hp h => ?_
    have hp' := (mem_filter.mp hp).2
    by_contra! hgt
    have hc := hp'.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt hgt) (Nat.le_of_dvd hq hd))
    exact h (sub_eq_zero.mpr (MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hc)))
  have hs : s.card ≤ q+1 :=
    (card_le_card (show s ⊆ range (q+1) from fun p hp =>
      mem_range.mpr (Nat.lt_succ.mpr (mem_filter.mp hp).2))).trans_eq (card_range _)
  rw [← he, ← he']
  calc
    _ ≤ ∑ _p ∈ s, (1:ℝ) := by
      apply norm_sum_le_of_le
      intro p _
      unfold f
      by_cases hp : IsUnit (p : ZMod q)
      · simp [MulChar.one_apply hp]
      · simp [MulChar.map_nonunit _ hp]
    _ ≤ _ := by simp; exact_mod_cast hs

lemma count_error {B : ℝ} (hb : 0 < B) (hp : PrefixBounds B) (hq : 0 < q)
    (ha : Nat.Coprime a q) {h : ℕ} (hh : 1 ≤ h) (hmod : q ≤ 2^(4*h^4)) :
    ((primes (2^h-1)).card : ℝ) ≤
      (q.totient:ℝ) * (progression q a (primes (2^h-1))).card +
      (q.totient:ℝ) * (majorant B h + (q+1:ℝ)) := by
  let s := primes (2^h-1)
  have he : (∑ p ∈ s, (1:ℂ) * apWeight q a p) = ((progression q a s).card:ℂ) := by
    unfold progression
    rw [show (↑(s.filter (fun p => p % q = a % q)).card:ℂ) =
      ∑ _p ∈ s.filter (fun p => p % q = a % q), (1:ℂ) by simp]
    simp [sum_filter,apWeight]
  have hle : 2^h-1 ≤ 2^(h+1) := (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hb' := residue_error hq ha s (fun _ => 1) s.card (majorant B h + (q+1:ℝ)) (by
    intro χ
    simp only [one_mul]
    by_cases hχ : χ = 1
    · rw [if_pos hχ,hχ]
      exact (principal_error hq _).trans (le_add_of_nonneg_left (majorant_nonneg hb h))
    · rw [if_neg hχ,sub_zero]
      exact (hp _ _ _ hh hle hq hmod χ hχ).2.trans (le_add_of_nonneg_right (by positivity)))
  rw [he] at hb'
  have hu : |(q.totient:ℝ) * (progression q a s).card - (s.card:ℝ)| ≤
      (q.totient:ℝ) * (majorant B h + (q+1:ℝ)) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    exact hb'
  exact sub_le_iff_le_add'.mp (by linarith [(abs_le.mp hu).1])

end PrimePeriods.Arithmetic
end

/-!
# Arithmetic consequences of the single character estimate
-/

noncomputable section
namespace PrimePeriods
open Filter Finset
open scoped Topology Classical
namespace Arithmetic

theorem supply {B : ℝ} (hb : 0 < B) (hp : PrefixBounds B) : PrimeSupply := by
  intro q a hq ha u hu hu'
  obtain ⟨v,hv,hv'⟩ := exists_between (max_lt hu'
    (show Real.sqrt 2 < 2 from (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)))
  obtain ⟨huv,hrv⟩ := max_lt_iff.mp hv
  have h1 := hu.trans huv
  have h0 := zero_lt_one.trans h1
  have ha1 : Tendsto (fun h : ℕ => u^h / v^h) atTop (𝓝 0) := by
    simpa only [div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ u / v from div_nonneg (by linarith) h0.le) ((div_lt_one h0).mpr huv)
  have ha2 : Tendsto (fun h : ℕ => ((q:ℝ)+1) / v^h) atTop (𝓝 0) := by
    simpa only [div_pow,one_pow,mul_one_div,mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 1 / v by positivity)
        ((div_lt_one h0).mpr h1)).const_mul ((q:ℝ)+1)
  have ht := (ha1.add ((majorant_small hrv B).add ha2)).const_mul (q.totient:ℝ)
  simp only [add_zero,mul_zero] at ht
  filter_upwards [many_primes h1 hv',ht.eventually_lt_const zero_lt_one,
    eventually_ge_atTop q] with h hmany hsmall hh
  have hm : q ≤ 2^(4*h^4) := by
    have := Nat.le_self_pow (by decide : 4 ≠ 0) h
    exact (by omega : q ≤ 4*h^4).trans Nat.lt_two_pow_self.le
  rw [← add_div,← add_div,← mul_div_assoc,div_lt_one (by positivity)] at hsmall
  have he := count_error hb hp hq ha (by omega : 1 ≤ h) hm
  have heq : primes (2^h-1) = (range (2^h)).filter Nat.Prime := by
    rw [primes, Nat.sub_add_cancel (by exact Nat.one_le_iff_ne_zero.mpr (by positivity))]
  rw [← heq]
  by_contra! hbad
  have hc := mul_le_mul_of_nonneg_left hbad.le (Nat.cast_nonneg (α := ℝ) q.totient)
  linarith

lemma odd_block {h X p : ℕ} (hh : 2 ≤ h) (hp : p ∈ block h X) : Odd p := by
  obtain ⟨hpr,_,hl,_⟩ := block_data hp
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  exact hpr.odd_of_ne_two (by omega)

lemma twist_modulus {h m q : ℕ} (hh : 2 ≤ h) (hqm : q < m) (hm : m ≤ 2^(h^4)) :
    4*m*q ≤ 2^(4*h^4) := by
  have := Nat.le_self_pow (by decide : 4 ≠ 0) h
  calc
    _ ≤ 2^2 * 2^(h^4) * 2^(h^4) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm) (hqm.le.trans hm)
    _ ≤ _ := by
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

lemma twisted_block {B : ℝ} (hp : PrefixBounds B) {h : ℕ} (hh : 2 ≤ h)
    {q m : ℕ} (hq : 0 < q) (hqm : q < m) (hm : m ≤ 2^(h^4))
    (ho : Odd m) (hf : Squarefree m) (χ : DirichletCharacter ℂ q) (X : ℕ) :
    ‖∑ p ∈ block h X, (jacobiSym (m:ℤ) p : ℂ) * logWeight χ p‖ ≤ 2 * majorant B h ∧
    ‖∑ p ∈ block h X, (jacobiSym (m:ℤ) p : ℂ) * χ p‖ ≤ 2 * majorant B h := by
  have hmp := hq.trans hqm
  letI : NeZero (4*m*q) := ⟨by positivity⟩
  have test (Y : ℕ) (hY : Y ≤ 2^(h+1)) :=
    hp h Y (4*m*q) (by omega) hY (by positivity) (twist_modulus hh hqm hm)
      (twist m χ) (twist_ne_one χ hq hqm ho hf)
  constructor
  · have he := block_bound (f := logWeight (twist m χ)) (fun Y hY => (test Y hY).1) X
    refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_))) he
    intro p hp'
    rw [logWeight, logWeight, twist_apply χ (odd_block hh hp'),mul_assoc]
  · have he := block_bound (f := fun p : ℕ => twist m χ p) (fun Y hY => (test Y hY).2) X
    refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_))) he
    exact fun p hp' => (twist_apply χ (odd_block hh hp')).symm

theorem jacobi {B : ℝ} (hb : 0 < B) (hp : PrefixBounds B) : JacobiPNT := by
  refine ⟨2*B,8,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2] with h hh
  intro X q m hq hqm hm ho hf w hw
  rw [show 2*B*(h:ℝ)^8*Real.sqrt 2^h = 2 * majorant B h by unfold majorant; ring]
  rcases hw with ⟨χ,rfl⟩ | ⟨a,ha,rfl⟩ | ⟨χ,rfl⟩
  · exact (twisted_block hp hh hq hqm hm ho hf χ X).1
  · exact residue_bound hq ha _ _ _ (fun χ => (twisted_block hp hh hq hqm hm ho hf χ X).2)
  · exact (twisted_block hp hh hq hqm hm ho hf χ X).2

end Arithmetic

/-- All arithmetic inputs of the earlier transfer argument follow from
equation (12) restricted to nonprincipal characters. -/
theorem Equation12.consequences (h : Equation12) : PrimeSupply ∧ JacobiPNT := by
  obtain ⟨B,hb,hp⟩ := Arithmetic.prefix_bounds h
  exact ⟨Arithmetic.supply hb hp, Arithmetic.jacobi hb hp⟩

end PrimePeriods
end

/-!
# Reduction to primitive nonprincipal characters

The error incurred by a change of level is at most log q. This also
accounts for primes dividing q which ramify at the larger level.
-/

noncomputable section
namespace PrimePeriods
open Finset DirichletCharacter
open scoped Classical

def PrimitiveEstimate : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ X q : ℕ, 2 ≤ X → 0 < q →
    ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      ‖∑ p ∈ primes X, logWeight χ p‖ ≤
        K * Real.sqrt X * (Real.log (2 * (q:ℝ) * X))^2

namespace Arithmetic
variable {q d : ℕ}

lemma factors_log (hq : 0 < q) :
    (∑ p ∈ q.primeFactors, Real.log p) ≤ Real.log q := by
  have hp (p : ℕ) (h : p ∈ q.primeFactors) : (0:ℝ) < p :=
    Nat.cast_pos.mpr (Nat.mem_primeFactors.mp h).1.pos
  rw [← Real.log_prod (s := q.primeFactors) (f := fun n : ℕ => (n:ℝ)) (fun p h => (hp p h).ne')]
  exact Real.log_le_log (prod_pos hp) (by rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))

theorem level_error (hq : 0 < q) (hd : d ∣ q) (ψ : DirichletCharacter ℂ d) (X : ℕ) :
    ‖(∑ p ∈ primes X, logWeight (changeLevel hd ψ) p) -
      ∑ p ∈ primes X, logWeight ψ p‖ ≤ Real.log q := by
  let f (p : ℕ) := logWeight (changeLevel hd ψ) p - logWeight ψ p
  have he : (∑ p ∈ (primes X).filter (fun p => p ∣ q), f p) = ∑ p ∈ primes X, f p := by
    refine sum_filter_of_ne fun p hp hn => ?_
    have hp' := (mem_filter.mp hp).2
    by_contra hnd
    have hu := (ZMod.isUnit_iff_coprime p q).mpr (hp'.coprime_iff_not_dvd.mpr hnd)
    have h := changeLevel_eq_cast_of_dvd ψ hd hu.unit
    rw [IsUnit.unit_spec, ZMod.cast_natCast hd] at h
    exact hn (by unfold f logWeight; rw [h,sub_self])
  rw [← sum_sub_distrib,← he]
  refine le_trans (b := ∑ p ∈ (primes X).filter (fun p => p ∣ q), Real.log p) ?_ ?_
  · apply norm_sum_le_of_le
    intro p hp
    obtain ⟨hp',hdvd⟩ := mem_filter.mp hp
    have hn := mt ((mem_filter.mp hp').2.coprime_iff_not_dvd.mp) (not_not.mpr hdvd)
    have hz := MulChar.map_nonunit (changeLevel hd ψ) (mt (ZMod.isUnit_iff_coprime _ _).mp hn)
    unfold f logWeight
    rw [hz,zero_mul,zero_sub,norm_neg,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (Real.log_natCast_nonneg p)]
    exact mul_le_of_le_one_left (Real.log_natCast_nonneg p) (ψ.norm_le_one _)
  · refine (sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => Real.log_natCast_nonneg p)).trans
      (factors_log hq)
    intro p hp
    obtain ⟨hp',hdvd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp').2,hdvd,hq.ne'⟩

lemma log_absorb (hq : 0 < q) {X : ℕ} (hX : 2 ≤ X) :
    Real.log q ≤ 2 * Real.sqrt X * (Real.log (2 * (q:ℝ) * X))^2 := by
  let L := Real.log (2 * (q:ℝ) * X)
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h2 : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hqL : Real.log q ≤ L := Real.log_le_log (by linarith) (by nlinarith)
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at ht
  have hL : 1/2 ≤ L := le_trans (b := Real.log 2) (by linarith)
    (Real.log_le_log (by norm_num) (by nlinarith))
  have hs : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by linarith)
  exact hqL.trans ((show L ≤ 2*L^2 by nlinarith).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))

end Arithmetic

theorem PrimitiveEstimate.imprimitive (h : PrimitiveEstimate) : Equation12 := by
  obtain ⟨K,hK,he⟩ := h
  refine ⟨K+2,by positivity,?_⟩
  intro X q hX hq χ hχ
  let ψ := χ.primitiveCharacter
  have hd := χ.conductor_dvd_level
  haveI : NeZero q := ⟨hq.ne'⟩
  have hd' := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have heq : χ = changeLevel hd ψ := (χ.factorsThrough_conductor).eq_changeLevel
  have hn : ψ ≠ 1 := fun hh => hχ (heq.trans (by rw [hh,map_one]))
  have h1 := he X χ.conductor hX hd' ψ χ.primitiveCharacter_isPrimitive hn
  have h2 := Arithmetic.level_error hq hd ψ X
  rw [← heq] at h2
  have h3 : Real.log (2 * (χ.conductor:ℝ) * X) ≤ Real.log (2 * (q:ℝ) * X) :=
    Real.log_le_log (by positivity) (by gcongr; exact Nat.le_of_dvd hq hd)
  have h4 : 0 ≤ Real.log (2 * (χ.conductor:ℝ) * X) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ 2 * χ.conductor * X from Nat.succ_le_of_lt (by positivity))
  have hnorm (a b : ℂ) : ‖a‖ ≤ ‖a-b‖ + ‖b‖ := by
    simpa using norm_add_le (a-b) b
  apply (hnorm _ (∑ p ∈ primes X, logWeight ψ p)).trans
  refine (add_le_add (h2.trans (Arithmetic.log_absorb hq hX)) (h1.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h4 h3 2) (by positivity)))).trans_eq ?_
  ring

theorem PrimitiveEstimate.consequences (h : PrimitiveEstimate) : PrimeSupply ∧ JacobiPNT :=
  h.imprimitive.consequences

end PrimePeriods
end

/-!
# Uniform bounds on sign changes along lines

A polynomial restricted to an axis is a univariate polynomial. A zero
restriction has constant sign, and all other restrictions have at most
the syntactic degree many distinct roots. We count a root on a grid
boundary twice, so the estimate also applies to closed cells.
-/

noncomputable section
namespace PrimePeriods
open Finset Polynomial
open scoped Classical

variable {d J : ℕ}

def Poly.degreeBound : Poly d → ℕ
  | .const _ | .last => 0
  | .coord _ => 1
  | .add a b => max a.degreeBound b.degreeBound
  | .mul a b => a.degreeBound + b.degreeBound

def Poly.line (x : Point d) (i : Fin d) : Poly d → ℝ[X]
  | .const a => C (a:ℝ)
  | .last => 0
  | .coord j => if j = i then X else C (x j)
  | .add a b => line x i a + line x i b
  | .mul a b => line x i a * line x i b

lemma Poly.line_eval (x : Point d) (i : Fin d) (p : Poly d) (t : ℝ) :
    (p.line x i).eval t = p.eval (Function.update x i t) 0 := by
  induction p with
  | coord j =>
    by_cases h : j = i
    · subst j; simp [line,eval]
    · simp [line,eval,h]
  | _ => simp [line,eval, *]

lemma Poly.line_degree (x : Point d) (i : Fin d) (p : Poly d) :
    (p.line x i).natDegree ≤ p.degreeBound := by
  induction p with
  | const _ | last => simp [line,degreeBound]
  | coord j => by_cases h : j = i <;> simp [line,degreeBound,h]
  | add a b ha hb => exact (natDegree_add_le _ _).trans (max_le_max ha hb)
  | mul a b ha hb => exact natDegree_mul_le.trans (Nat.add_le_add ha hb)

def Test.complexity : Test d → ℕ
  | .pos p => p.degreeBound
  | .neg t => t.complexity
  | .both t u => t.complexity + u.complexity

def Test.cuts (x : Point d) (i : Fin d) : Test d → Finset ℝ
  | .pos p => (p.line x i).roots.toFinset
  | .neg t => t.cuts x i
  | .both t u => t.cuts x i ∪ u.cuts x i

lemma Test.card_cuts (x : Point d) (i : Fin d) (s : Test d) :
    (s.cuts x i).card ≤ s.complexity := by
  induction s with
  | pos p =>
    exact (Multiset.toFinset_card_le (p.line x i).roots).trans
      ((Polynomial.card_roots' (p.line x i)).trans (p.line_degree x i))
  | neg _ h => exact h
  | both _ _ ht hu => exact (card_union_le _ _).trans (Nat.add_le_add ht hu)

lemma sign_crossing (p : ℝ[X]) {a b u v : ℝ} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b)
    (hu' : p.eval u ≤ 0) (hv' : 0 < p.eval v) :
    ∃ r ∈ p.roots.toFinset, r ∈ Set.Icc a b := by
  have hp : p ≠ 0 := by rintro rfl; simp at hv'
  obtain ⟨r,hr,he⟩ := isPreconnected_Icc.intermediate_value hu hv p.continuous.continuousOn
    (show (0:ℝ) ∈ Set.Icc (p.eval u) (p.eval v) from ⟨hu',hv'.le⟩)
  exact ⟨r, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr he), hr⟩

lemma Test.crossing (x : Point d) (i : Fin d) (s : Test d) {a b u v : ℝ}
    (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b)
    (h : s.run (Function.update x i u) 0 ≠ s.run (Function.update x i v) 0) :
    ∃ r ∈ s.cuts x i, r ∈ Set.Icc a b := by
  induction s with
  | pos p =>
    simp only [run,← Poly.line_eval] at h
    by_cases hu' : 0 < (p.line x i).eval u
    · have hv' : ¬0 < (p.line x i).eval v := fun hv' => h (by simp [hu',hv'])
      exact sign_crossing _ hv hu (le_of_not_gt hv') hu'
    · have hv' : 0 < (p.line x i).eval v := by
        by_contra hn
        exact h (by simp [hu',hn])
      exact sign_crossing _ hu hv (le_of_not_gt hu') hv'
  | neg t ih => exact ih fun he => h (by simp only [run,he])
  | both t w ht hw =>
    by_cases hc : t.run (Function.update x i u) 0 = t.run (Function.update x i v) 0
    · obtain ⟨r,hr,he⟩ := hw (fun he => h (by simp only [run,hc,he]))
      exact ⟨r,mem_union_right _ hr,he⟩
    · obtain ⟨r,hr,he⟩ := ht hc
      exact ⟨r,mem_union_left _ hr,he⟩

namespace Grid

def cell (j : Fin J) := Set.Icc ((j.val:ℝ)/J) (((j.val:ℝ)+1)/J)

lemma meets_two (hJ : 0 < J) (t : ℝ) :
    (univ.filter (fun j : Fin J => t ∈ cell j)).card ≤ 2 := by
  let m := ⌊t * (J:ℝ)⌋₊
  rw [← card_image_of_injective _ Fin.val_injective]
  refine (card_le_card (t := {m,m-1}) ?_).trans card_le_two
  intro n hn
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
  obtain ⟨hl,hu⟩ := (mem_filter.mp hj).2
  have hp : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hlo : j.val ≤ m := Nat.le_floor ((div_le_iff₀ hp).mp hl)
  have hhi : m ≤ j.val+1 := Nat.floor_le_of_le (by push_cast; exact (le_div_iff₀ hp).mp hu)
  simp only [mem_insert,mem_singleton]
  omega

lemma along_line (hJ : 0 < J) (s : Test d) (x : Point d) (i : Fin d)
    (u v : Fin J → ℝ) (hu : ∀ j, u j ∈ cell j) (hv : ∀ j, v j ∈ cell j) :
    (univ.filter (fun j : Fin J =>
      s.run (Function.update x i (u j)) 0 ≠ s.run (Function.update x i (v j)) 0)).card ≤
        2 * s.complexity := by
  let bad (t : ℝ) := univ.filter (fun j : Fin J => t ∈ cell j)
  refine (card_le_card (t := (s.cuts x i).biUnion bad) ?_).trans
    (card_biUnion_le.trans ((sum_le_sum (fun t _ => meets_two hJ t)).trans ?_))
  · intro j hj
    obtain ⟨t,ht,he⟩ := s.crossing x i (hu j) (hv j) (mem_filter.mp hj).2
    exact mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  · rw [sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left 2 (s.card_cuts x i)

end Grid
end PrimePeriods
end

/-!
# Comparing arbitrary translates of the same regular grid

Replace one shift at a time. Swapping the chosen coordinate with an
auxiliary index turns the line bound into a bound for the whole grid.
-/

noncomputable section
namespace PrimePeriods.Grid
open Finset
open scoped Classical

variable {d J : ℕ}

abbrev Index (d J : ℕ) := Fin d → Fin J

def sample (v : Index d J) (x : Point d) : Point d :=
  fun i => ((v i).val + x i) / J

def indicator (s : Test d) (x : Point d) := bit (s.run x 0)

def swap (i : Fin d) : (Index d J × Fin J) ≃ (Index d J × Fin J) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by simp
  right_inv p := by simp

lemma resample (i : Fin d) (F : Index d J → ℝ) :
    (∑ v : Index d J, ∑ j : Fin J, F (Function.update v i j)) = J * ∑ v, F v := by
  have he := Fintype.sum_equiv (swap i)
    (fun p : Index d J × Fin J => F (Function.update p.1 i p.2))
    (fun p => F p.1) (fun _ => rfl)
  simpa only [Fintype.sum_prod_type, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum] using he

lemma sample_update (v : Index d J) (x : Point d) (i : Fin d) (j : Fin J) (t : ℝ) :
    sample (Function.update v i j) (Function.update x i t) =
      Function.update (sample v x) i (((j.val:ℝ)+t)/J) := by
  funext k
  by_cases hk : k = i
  · subst k; simp [sample]
  · simp [sample,hk]

lemma in_cell (j : Fin J) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((j.val:ℝ)+t)/J ∈ cell j :=
  ⟨div_le_div_of_nonneg_right (le_add_of_nonneg_right ht.1) (by positivity),
    div_le_div_of_nonneg_right (add_le_add le_rfl ht.2) (by positivity)⟩

lemma line_sum (hJ : 0 < J) (s : Test d) (x : Point d) (i : Fin d)
    {t u : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    |∑ j : Fin J, (indicator s (Function.update x i (((j.val:ℝ)+t)/J)) -
        indicator s (Function.update x i (((j.val:ℝ)+u)/J)))| ≤ 2 * s.complexity := by
  let a (j : Fin J) := ((j.val:ℝ)+t)/J
  let b (j : Fin J) := ((j.val:ℝ)+u)/J
  let bad (j : Fin J) := s.run (Function.update x i (a j)) 0 ≠
    s.run (Function.update x i (b j)) 0
  have hc : (univ.filter bad).card ≤ 2 * s.complexity :=
    along_line hJ s x i a b (fun j => in_cell j ht) (fun j => in_cell j hu)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b :=
    ∑ j : Fin J, if bad j then (1:ℝ) else 0) ?_ ?_)
  · apply sum_le_sum
    intro j _
    unfold bad a b indicator
    cases s.run (Function.update x i (((j.val:ℝ)+t)/J)) 0 <;>
      cases s.run (Function.update x i (((j.val:ℝ)+u)/J)) 0 <;> norm_num [bit]
  · rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hc

lemma single_shift (hJ : 0 < J) (s : Test d) (x : Point d) (i : Fin d)
    {t u : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    |average J (indicator s) (Function.update x i t) -
      average J (indicator s) (Function.update x i u)| ≤ 2 * s.complexity / (J:ℝ) := by
  have hpos : 0 < (J:ℝ) := by exact_mod_cast hJ
  let F (v : Index d J) := indicator s (sample v (Function.update x i t)) -
      indicator s (sample v (Function.update x i u))
  have hb : |(J:ℝ) * ∑ v, F v| ≤ (J:ℝ)^d * (2*s.complexity:ℝ) := by
    rw [← resample i F]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (b :=
      ∑ _v : Index d J, (2*s.complexity:ℝ)) ?_ ?_)
    · apply sum_le_sum
      intro v _
      simp only [F,sample_update]
      exact line_sum hJ s (sample v x) i ht hu
    · simp [Index,Fintype.card_fun]
  rw [abs_mul,abs_of_pos hpos] at hb
  unfold average
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos (by positivity : 0 < (J:ℝ)^d),
    div_le_div_iff₀ (by positivity) hpos, mul_comm _ (J:ℝ), mul_comm _ ((J:ℝ)^d)]
  exact hb

lemma translate (hJ : 0 < J) (s : Test d) {x y : Point d} (hx : x ∈ cube d) (hy : y ∈ cube d) :
    |average J (indicator s) x - average J (indicator s) y| ≤
      d * (2*s.complexity:ℝ) / J := by
  let f := average J (indicator s)
  have bound (T : Finset (Fin d)) :
      |f (T.piecewise x y) - f y| ≤ (T.card : ℝ) * (2*s.complexity / (J:ℝ)) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      have h := single_shift hJ s (T.piecewise x y) i
        (show x i ∈ Set.Icc (0:ℝ) 1 from ⟨hx.1 i,hx.2 i⟩)
        (show T.piecewise x y i ∈ Set.Icc (0:ℝ) 1 by
          simp only [Finset.piecewise,if_neg hi]
          exact ⟨hy.1 i,hy.2 i⟩)
      rw [Function.update_eq_self] at h
      rw [piecewise_insert,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      exact (abs_sub_le _ (f (T.piecewise x y)) _).trans (add_le_add h ih)
  simpa only [piecewise_univ,card_univ,Fintype.card_fin,f,mul_div_assoc] using bound univ

end PrimePeriods.Grid
end

/-!
# An exact identity for translated grids

The half-open cells tile the cube. Integrating a grid average over its
shift therefore recovers the original integral. The proof works in
every finite dimension and for every bounded measurable real function.
-/

noncomputable section
namespace PrimePeriods.Grid
open Finset MeasureTheory
open scoped Pointwise Classical

variable {d J : ℕ}

def halfCube (d : ℕ) : Set (Point d) := Set.univ.pi (fun _ => Set.Ico (0:ℝ) 1)
def corner (v : Index d J) : Point d := fun i => (v i).val
def box (v : Index d J) := (fun x => corner v + x) '' halfCube d

lemma half_ae (d : ℕ) : halfCube d =ᵐ[volume] cube d :=
  Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin d => volume) (f := (0 : Point d))
    (g := fun _ => 1)

lemma volume_cube (d : ℕ) : volume (cube d) = 1 := by
  simp [cube, Real.volume_Icc_pi]

lemma volume_real (d : ℕ) : volume.real (cube d) = 1 := by
  rw [Measure.real,volume_cube,ENNReal.toReal_one]

lemma cube_finite (d : ℕ) : volume (cube d) < ⊤ := by simp [volume_cube]

lemma measurable_box (v : Index d J) : MeasurableSet (box v) :=
  (measurableEmbedding_addLeft _).measurableSet_image'
    (MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ico))

lemma mem_half {x : Point d} :
    x ∈ halfCube d ↔ ∀ i, 0 ≤ x i ∧ x i < 1 := by
  simp [halfCube,Set.mem_pi]

lemma mem_box {v : Index d J} {x : Point d} :
    x ∈ box v ↔ ∀ i, (v i).val ≤ x i ∧ x i < ((v i).val:ℝ)+1 := by
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    simpa [corner] using
      (show ((v i).val:ℝ) ≤ (v i).val + y i ∧ (v i).val + y i < ((v i).val:ℝ)+1
        from ⟨le_add_of_nonneg_right ((mem_half.mp hy i).1),add_lt_add_of_le_of_lt le_rfl ((mem_half.mp hy i).2)⟩)
  · intro h
    refine ⟨x - corner v,mem_half.mpr fun i => ?_,add_sub_cancel _ _⟩
    change 0 ≤ x i - ((v i).val:ℝ) ∧ x i - ((v i).val:ℝ) < 1
    exact ⟨sub_nonneg.mpr (h i).1,by linarith [(h i).2]⟩

lemma disjoint_boxes {v w : Index d J} (h : v ≠ w) : Disjoint (box v) (box w) := by
  refine Set.disjoint_left.mpr fun x hx hy => h ?_
  have eq (u : Index d J) (hu : x ∈ box u) (i : Fin d) : ⌊x i⌋₊ = (u i).val := by
    have e := mem_box.mp hu i
    exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans e.1)).mpr e
  exact funext fun i => Fin.ext ((eq _ hx i).symm.trans (eq _ hy i))

lemma box_finite (v : Index d J) : volume (box v) < ⊤ := by
  have hs : box v ⊆ Set.Icc (corner v) (fun i => corner v i + 1) := by
    intro x hx
    exact ⟨fun i => (mem_box.mp hx i).1,fun i => (mem_box.mp hx i).2.le⟩
  exact (measure_mono hs).trans_lt isCompact_Icc.measure_lt_top

lemma tiling (hJ : 0 < J) (d : ℕ) :
    (J:ℝ)⁻¹ • (⋃ v : Index d J, box v) = halfCube d := by
  have hp : (0:ℝ) < J := by exact_mod_cast hJ
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hp.ne'),inv_inv,Set.mem_iUnion,mem_half]
  constructor
  · rintro ⟨v,hv⟩ i
    obtain ⟨hl,hu⟩ := mem_box.mp hv i
    simp only [Pi.smul_apply,smul_eq_mul] at hl hu
    have ht : ((v i).val:ℝ)+1 ≤ J := by exact_mod_cast (v i).isLt
    exact ⟨nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans hl) hp,
      lt_of_mul_lt_mul_left (by rw [mul_one]; exact hu.trans_le ht) hp.le⟩
  · intro h
    have hlo (i : Fin d) : 0 ≤ (J:ℝ)*x i := mul_nonneg hp.le (h i).1
    have hhi (i : Fin d) : (J:ℝ)*x i < J := mul_lt_of_lt_one_right hp (h i).2
    let v : Index d J := fun i => ⟨⌊(J:ℝ)*x i⌋₊,(Nat.floor_lt (hlo i)).mpr (hhi i)⟩
    exact ⟨v, mem_box.mpr fun i => ⟨Nat.floor_le (hlo i),Nat.lt_floor_add_one _⟩⟩

def Nice (f : Point d → ℝ) : Prop := Measurable f ∧ ∃ B, ∀ x, ‖f x‖ ≤ B

variable {f : Point d → ℝ}

lemma Nice.integrable (hf : Nice f) {s : Set (Point d)} (hs : volume s < ⊤) :
    IntegrableOn f s := by
  obtain ⟨hm,B,hB⟩ := hf
  have hi : IntegrableOn (fun _ => B) s := integrableOn_const hs.ne
  exact Integrable.mono' hi hm.aestronglyMeasurable (Filter.Eventually.of_forall hB)

lemma Nice.comp (hf : Nice f) {T : Point d → Point d} (hT : Measurable T) :
    Nice (fun x => f (T x)) := by
  obtain ⟨hm,B,hB⟩ := hf
  exact ⟨hm.comp hT,B,fun _ => hB _⟩

lemma sample_eq (v : Index d J) (x : Point d) :
    sample v x = (J:ℝ)⁻¹ • (corner v + x) := by
  ext i
  simp only [sample,corner,Pi.smul_apply,Pi.add_apply,smul_eq_mul,div_eq_inv_mul]

lemma sample_integrable (hf : Nice f) (v : Index d J) :
    IntegrableOn (fun x => f (sample v x)) (cube d) := by
  have hm : Measurable (sample v) := by
    rw [show sample v = fun x => (J:ℝ)⁻¹ • (corner v + x) from funext (sample_eq v)]
    have hc : Continuous (fun x : Point d => (J:ℝ)⁻¹ • (corner v + x)) := by fun_prop
    exact hc.measurable
  exact (hf.comp hm).integrable (cube_finite _)

lemma average_integrable (hf : Nice f) (J : ℕ) : IntegrableOn (average J f) (cube d) := by
  have h := integrable_finsetSum (univ : Finset (Index d J)) (fun v _ => sample_integrable hf v)
  exact h.div_const _

lemma preserve (hJ : 0 < J) (hf : Nice f) :
    (∫ x in cube d, average J f x) = ∫ x in cube d, f x := by
  have hp : (0:ℝ) < J := by exact_mod_cast hJ
  let G (x : Point d) := f ((J:ℝ)⁻¹ • x)
  have hg : Nice G := hf.comp (continuous_id.const_smul (J:ℝ)⁻¹ |>.measurable)
  have he (v : Index d J) :
      (∫ x in cube d, f (sample v x)) = ∫ y in box v, G y := by
    rw [← setIntegral_congr_set (half_ae d),box,
      (measurePreserving_add_left volume (corner v)).setIntegral_image_emb
        (measurableEmbedding_addLeft _) G]
    simp only [sample_eq,G]
  change (∫ x in cube d, (∑ v : Index d J, f (sample v x)) / (J:ℝ)^d) = _
  rw [integral_div,integral_finsetSum _ (fun v _ => sample_integrable hf v)]
  simp_rw [he]
  have hsum := integral_iUnion_fintype (fun v : Index d J => measurable_box v)
    (fun _ _ h => disjoint_boxes h) (fun v => hg.integrable (box_finite v))
  rw [← hsum]
  unfold G
  rw [Measure.setIntegral_comp_smul_of_pos volume f _ (inv_pos.mpr hp),tiling hJ,
    setIntegral_congr_set (half_ae d), Module.finrank_pi, Fintype.card_fin,
    inv_pow,inv_inv,smul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

end PrimePeriods.Grid
end

/-!
# Quantitative quadrature for Boolean polynomial tests and signed sums
-/

noncomputable section
namespace PrimePeriods.Grid
open Finset Filter MeasureTheory
open scoped Topology Classical
variable {d J : ℕ}

lemma poly_measurable (p : Poly d) : Measurable (fun x => p.eval x 0) := by
  induction p with
  | const _ | last => exact measurable_const
  | coord j => exact measurable_pi_apply j
  | add _ _ h g => exact h.add g
  | mul _ _ h g => exact h.mul g

lemma sign_measurable (s : Test d) : MeasurableSet {x | s.run x 0 = true} := by
  induction s with
  | pos p =>
    simp only [Test.run,decide_eq_true_eq]
    exact measurableSet_lt measurable_const (poly_measurable p)
  | neg s h =>
    have he : {x | (Test.neg s).run x 0 = true} = {x | s.run x 0 = true}ᶜ := by
      ext x
      simp [Test.run]
    exact he.symm ▸ h.compl
  | both t u ht hu =>
    simp only [Test.run,Bool.and_eq_true]
    exact ht.inter hu

lemma nice_indicator (s : Test d) : Nice (indicator s) := by
  refine ⟨Measurable.ite (sign_measurable s) measurable_const measurable_const,1,fun x => ?_⟩
  unfold indicator
  rw [Real.norm_of_nonneg (bit_bounds _).1]
  exact (bit_bounds _).2

def Rate (f : Point d → ℝ) (K : ℝ) : Prop :=
  ∀ J : ℕ, 0 < J → ∀ x ∈ cube d, |average J f x - (∫ y in cube d, f y)| ≤ K / J

theorem sign_rate (s : Test d) : Rate (indicator s) (d * (2*s.complexity:ℝ)) := by
  intro J hJ x hx
  let c := average J (indicator s) x
  have hc : IntegrableOn (fun _ => c) (cube d) :=
    integrableOn_const (cube_finite _).ne
  have he := norm_setIntegral_le_of_norm_le_const
    (f := fun y => c - average J (indicator s) y) (cube_finite d)
    (fun y hy => (Real.norm_eq_abs _).trans_le (translate hJ s hx hy))
  rw [integral_sub hc (average_integrable (nice_indicator s) J),setIntegral_const,
    preserve hJ (nice_indicator s),volume_real,smul_eq_mul,one_mul,mul_one,Real.norm_eq_abs] at he
  exact he

variable {f g : Point d → ℝ} {K L : ℝ}

lemma Rate.uniform (hf : Rate f K) : UniformAverage f := by
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop.const_div_atTop K).eventually_lt_const hε] with J hJ ht
  exact fun x hx => (hf J hJ x hx).trans_lt ht

lemma Nice.add (hf : Nice f) (hg : Nice g) : Nice (fun x => f x + g x) := by
  obtain ⟨hm,B,hB⟩ := hf
  obtain ⟨hn,D,hD⟩ := hg
  exact ⟨hm.add hn,B+D,fun x => (norm_add_le _ _).trans (add_le_add (hB x) (hD x))⟩

lemma Nice.mul (hf : Nice f) (c : ℝ) : Nice (fun x => c * f x) := by
  obtain ⟨hm,B,hB⟩ := hf
  exact ⟨measurable_const.mul hm,‖c‖*B,fun x =>
    (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _))⟩

lemma Rate.add (hf : Rate f K) (hg : Rate g L) (nf : Nice f) (ng : Nice g) :
    Rate (fun x => f x + g x) (K+L) := by
  intro J hJ x hx
  have ha : average J (fun x => f x + g x) x = average J f x + average J g x := by
    unfold average
    rw [sum_add_distrib,add_div]
  rw [ha,integral_add (nf.integrable (cube_finite _)) (ng.integrable (cube_finite _)),
    add_sub_add_comm,add_div]
  exact (abs_add_le _ _).trans (add_le_add (hf J hJ x hx) (hg J hJ x hx))

lemma Rate.mul (hf : Rate f K) (c : ℝ) : Rate (fun x => c * f x) (|c| * K) := by
  intro J hJ x hx
  have ha : average J (fun x => c * f x) x = c * average J f x := by
    unfold average
    rw [← mul_sum,mul_div_assoc]
  rw [ha,integral_const_mul,← mul_sub,abs_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hf J hJ x hx) (abs_nonneg _)

def signed : List (Term d) → Point d → ℝ
  | [], _ => 0
  | u::ts, x => (u.coefficient : ℝ) * indicator u.region x + signed ts x

lemma signed_rate (ts : List (Term d)) : Nice (signed ts) ∧ ∃ K : ℝ, Rate (signed ts) K := by
  induction ts with
  | nil =>
    refine ⟨⟨measurable_const,0,by simp [signed]⟩,0,?_⟩
    intro J _ x _
    simp [average,signed]
  | cons u ts ih =>
    obtain ⟨hn,K,hk⟩ := ih
    have hu := (nice_indicator u.region).mul u.coefficient
    have hr := (sign_rate u.region).mul u.coefficient
    exact ⟨hu.add hn,_,hr.add hk hu hn⟩

lemma score_eq {ts : List (Term d)} (hr : RawList .ordinary ts) {x : Point d} (hx : x ∈ cube d) :
    score ts x = signed ts x := by
  induction ts with
  | nil => simp [score,total,signed]
  | cons u ts ih =>
    have ho := (hr u (by simp)).2 rfl
    have hi := ih (fun v hv => hr v (List.mem_cons_of_mem u hv))
    have he : score (u::ts) x = u.exactScore x + score ts x := by simp [score,total]
    rw [he,hi,Term.ordinary_score ho hx,signed]
    cases h : u.region.run x 0 <;> simp [indicator,bit,h]

lemma ordinary_integral {ts : List (Term d)} (hr : RawList .ordinary ts) :
    integralValue ts = ∫ x in cube d, signed ts x :=
  setIntegral_congr_fun (show MeasurableSet (cube d) from measurableSet_Icc) fun _ hx =>
    score_eq hr hx

end PrimePeriods.Grid
end

/-!
# Realizing the affine copies in the ordinary family

Clear positive denominators as the polynomial is traversed. Each scaled
cell gives a list of the same kind, with all coefficients divided by J^d.
The range margins follow from the common limit of the translated averages.
-/

noncomputable section
namespace PrimePeriods.Grid
open Finset MeasureTheory
open scoped Classical
variable {d J : ℕ}

lemma copy_poly (hJ : 0 < J) (v : Index d J) (p : Poly d) :
    ∃ (q : Poly d) (D : ℕ), 0 < D ∧
      ∀ x : Point d, q.eval x 0 = (D:ℝ) * p.eval (sample v x) 0 := by
  induction p with
  | const z => exact ⟨.const z,1,by decide,fun x => by simp [Poly.eval]⟩
  | last => exact ⟨.last,1,by decide,fun x => by simp [Poly.eval]⟩
  | coord i =>
    refine ⟨.add (.const (v i).val) (.coord i),J,hJ,?_⟩
    intro x
    simp [Poly.eval,sample,mul_div_cancel₀ _ (by positivity : (J:ℝ) ≠ 0)]
  | add a b ha hb =>
    obtain ⟨r,D,hD,hr⟩ := ha
    obtain ⟨s,E,hE,hs⟩ := hb
    refine ⟨.add (.mul (.const E) r) (.mul (.const D) s),D*E,Nat.mul_pos hD hE,?_⟩
    intro x
    simp only [Poly.eval,hr,hs,Int.cast_natCast,Nat.cast_mul]
    ring
  | mul a b ha hb =>
    obtain ⟨r,D,hD,hr⟩ := ha
    obtain ⟨s,E,hE,hs⟩ := hb
    refine ⟨.mul r s,D*E,Nat.mul_pos hD hE,?_⟩
    intro x
    simp only [Poly.eval,hr,hs,Nat.cast_mul]
    ring

lemma copy_test (hJ : 0 < J) (v : Index d J) (s : Test d) :
    ∃ t : Test d, ∀ x : Point d, t.run x 0 = s.run (sample v x) 0 := by
  induction s with
  | pos p =>
    obtain ⟨q,D,hD,hq⟩ := copy_poly hJ v p
    refine ⟨.pos q,?_⟩
    intro x
    simp [Test.run,hq,mul_pos_iff_of_pos_left (show 0 < (D:ℝ) by positivity)]
  | neg a ha =>
    obtain ⟨r,hr⟩ := ha
    exact ⟨.neg r,fun x => by simp [Test.run,hr]⟩
  | both a b ha hb =>
    obtain ⟨r,hr⟩ := ha
    obtain ⟨s,hs⟩ := hb
    exact ⟨.both r s,fun x => by simp [Test.run,hr,hs]⟩

lemma copy_list (hJ : 0 < J) (v : Index d J) {ts : List (Term d)} (hr : RawList .ordinary ts) :
    ∃ us : List (Term d), RawList .ordinary us ∧
      ∀ x, signed us x = signed ts (sample v x) / (J:ℝ)^d := by
  induction ts with
  | nil => exact ⟨[],by simp [RawList],by simp [signed]⟩
  | cons u ts ih =>
    obtain ⟨us,hu,he⟩ := ih (fun w hw => hr w (List.mem_cons_of_mem u hw))
    obtain ⟨t,ht⟩ := copy_test hJ v u.region
    let w := {u with region := t, c := u.c / (J:ℚ)^d}
    have hc : (w.coefficient:ℝ) = (u.coefficient:ℝ) / (J:ℝ)^d := by
      cases hi : u.imag <;> simp [w,Term.coefficient,hi]
    refine ⟨w::us,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hr u (by simp)
      · exact hu a ha
    · intro x
      rw [signed,signed,he,hc]
      have htw : indicator w.region x = indicator u.region (sample v x) := congrArg bit (ht x)
      rw [htw,add_div,div_mul_eq_mul_div]

lemma sum_copies (hJ : 0 < J) {ts : List (Term d)} (hr : RawList .ordinary ts)
    (S : Finset (Index d J)) :
    ∃ us : List (Term d), RawList .ordinary us ∧
      ∀ x, signed us x = (∑ v ∈ S, signed ts (sample v x)) / (J:ℝ)^d := by
  have he (us vs : List (Term d)) (x : Point d) :
      signed (us ++ vs) x = signed us x + signed vs x := by
    induction us <;> simp [signed,add_assoc, *]
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp [RawList],by simp [signed]⟩
  | @insert v S hv ih =>
    obtain ⟨us,hu,h1⟩ := copy_list hJ v hr
    obtain ⟨vs,hv',h2⟩ := ih
    refine ⟨us ++ vs,?_,?_⟩
    · intro a ha
      exact (List.mem_append.mp ha).elim (hu a) (hv' a)
    · intro x
      rw [he,h1,h2,sum_insert hv,add_div]

end PrimePeriods.Grid
namespace PrimePeriods
open Grid MeasureTheory

/-- All of the averaging hypothesis in the ordinary family. -/
theorem ordinary_averaging : Averaging .ordinary := by
  intro d _ ts hr hval
  have hv := ordinary_integral hr
  rw [hv] at hval
  obtain ⟨hn,K,hK⟩ := signed_rate ts
  refine ⟨signed ts,signed ts,hval.1,hval.2,hK.uniform,hK.uniform,?_⟩
  intro J hJ
  obtain ⟨us,hu,he⟩ := sum_copies hJ hr Finset.univ
  have hs : signed us = average J (signed ts) := funext he
  refine ⟨us,hu,?_,?_⟩
  · rw [ordinary_integral hu,hs,preserve hJ hn,hv]
  · intro x hx
    simp [lower,upper,score_eq hu hx,hs]

end PrimePeriods
end

/-!
# Binary addresses of the midpoint grid

Split a word into k-bit rows. The reversal within each row implements
the most-significant-bit-first convention of the rule. The resulting
bijection includes k = 0, though the prime rule rejects that case.
-/

noncomputable section
namespace PrimePeriods.Grid
open Finset
open scoped Classical

variable {d k : ℕ}

def rowBits (w : Word (d*k)) (i : Fin d) (j : Fin k) : Fin 2 :=
  if finProdFinEquiv (i,j.rev) ∈ w then 1 else 0

def address (w : Word (d*k)) : Index d (2^k) :=
  fun i => finFunctionFinEquiv (rowBits w i)

lemma address_bijective : Function.Bijective (address (d := d) (k := k)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro w z h
    ext b
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective b
    have hr : rowBits w i = rowBits z i := finFunctionFinEquiv.injective (congrFun h i)
    have he := congrFun hr j.rev
    simp only [rowBits,Fin.rev_rev] at he
    by_cases hw : finProdFinEquiv (i,j) ∈ w <;>
      by_cases hz : finProdFinEquiv (i,j) ∈ z <;> simp_all
  · simp [Index,Word,Fintype.card_finset,Fintype.card_fun,← pow_mul,mul_comm]

lemma row_mem (w : Word (d*k)) (i : Fin d) (j : Fin k) :
    (∃ b ∈ w, b.val = i.val*k+j.val) ↔ finProdFinEquiv (i,j) ∈ w := by
  have he : (finProdFinEquiv (i,j)).val = i.val*k+j.val := by
    rw [finProdFinEquiv_apply_val, mul_comm,add_comm]
  constructor
  · rintro ⟨b,hb,hv⟩
    exact (Fin.ext (hv.trans he.symm) : b = _) ▸ hb
  · exact fun h => ⟨_,h,he⟩

def center (d : ℕ) : Point d := fun _ => 1/2

lemma center_mem (d : ℕ) : center d ∈ cube d :=
  ⟨fun _ => by change (0:ℝ) ≤ 1/2; norm_num, fun _ => by change (1:ℝ)/2 ≤ 1; norm_num⟩

theorem address_sample (w : Word (d*k)) (i : Fin d) :
    midpoint w k i.val = sample (address w) (center d) i := by
  have he : (∑ j ∈ range k, if ∃ b ∈ w, b.val = i.val*k+j then (2:ℕ)^(k-1-j) else 0)
      = (address w i).val := by
    rw [sum_range,address,finFunctionFinEquiv_apply]
    apply Fintype.sum_equiv Fin.revPerm
    intro j
    change (if ∃ b ∈ w, b.val = i.val*k+j.val then (2:ℕ)^(k-1-j.val) else 0)
      = (rowBits w i j.rev).val * 2^j.rev.val
    simp only [row_mem,rowBits,Fin.rev_rev,Fin.val_rev,show k-1-j.val = k-(j.val+1) by omega]
    split <;> simp
  simp only [midpoint,he,sample,center,address,Nat.cast_pow,Nat.cast_ofNat]

/-- Regard the extra variable in the ordinary test as the last spatial
coordinate of the full grid. -/
def extendPoly : Poly d → Poly (d+1)
  | .const z => .const z
  | .last => .coord (Fin.last d)
  | .coord j => .coord j.castSucc
  | .add a b => .add (extendPoly a) (extendPoly b)
  | .mul a b => .mul (extendPoly a) (extendPoly b)

def extend : Test d → Test (d+1)
  | .pos p => .pos (extendPoly p)
  | .neg t => .neg (extend t)
  | .both t u => .both (extend t) (extend u)

lemma extend_poly_eval (p : Poly d) (x : Point (d+1)) :
    (extendPoly p).eval x 0 = p.eval (fun i => x i.castSucc) (x (Fin.last d)) := by
  induction p <;> simp [extendPoly,Poly.eval, *]

lemma extend_run (s : Test d) (x : Point (d+1)) :
    (extend s).run x 0 = s.run (fun i => x i.castSucc) (x (Fin.last d)) := by
  induction s <;> simp [extend,Test.run,extend_poly_eval, *]

theorem binary_average (s : Test d) (k : ℕ) :
    Walsh.mean (fun w : Word ((d+1)*k) =>
      s.run (fun i => midpoint w k i.val) (midpoint w k d)) =
    average (2^k) (indicator (extend s)) (center (d+1)) := by
  unfold Walsh.mean average
  congr 1
  · apply Fintype.sum_bijective address address_bijective
    intro w
    change _ = indicator (extend s) (sample (address w) (center (d+1)))
    unfold indicator
    rw [extend_run]
    have h1 (i : Fin d) :
        midpoint w k i.val = sample (address w) (center (d+1)) i.castSucc :=
      address_sample w i.castSucc
    have h2 : midpoint w k d = sample (address w) (center (d+1)) (Fin.last d) :=
      address_sample w (Fin.last d)
    simp_rw [h1,h2]
  · push_cast
    rw [← pow_mul,mul_comm]

end PrimePeriods.Grid
end

/-!
# The midpoint estimate with exponent one for every ordinary rule
-/

noncomputable section
namespace PrimePeriods
open Finset MeasureTheory Filter
open scoped Classical

namespace Grid
variable {d : ℕ}

lemma extend_integral (s : Test d) :
    (∫ z in cube (d+1), indicator (extend s) z) = (Body.ordinary s).value := by
  let e : Point (d+1) ≃ᵐ ℝ × Point d :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last d)
  let f (z : ℝ × Point d) := bit (s.run z.2 z.1)
  let D := Set.Icc (0:ℝ) 1 ×ˢ cube d
  have he (z : Point (d+1)) : e z = (z (Fin.last d),fun i => z i.castSucc) := by
    change (z (Fin.last d),fun i => z ((Fin.last d).succAbove i)) = _
    rw [Fin.succAbove_last]
  have hD : e ⁻¹' D = cube (d+1) := by
    ext z
    simp only [Set.mem_preimage,D,he,Set.mem_prod,cube,Set.mem_Icc,Pi.le_def,
      Pi.zero_apply,Fin.forall_fin_succ']
    tauto
  have hf : f ∘ e = indicator (extend s) := by
    funext z
    simp only [Function.comp_apply,f,he,indicator,extend_run]
  have hm : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last d)
  have hi : IntegrableOn f D :=
    (hm.integrableOn_comp_preimage e.measurableEmbedding).mp
      (by rw [hD,hf]; exact (nice_indicator _).integrable (cube_finite _))
  have hi' : Integrable f ((volume.restrict (Set.Icc (0:ℝ) 1)).prod (volume.restrict (cube d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hi
  calc
    _ = ∫ z in D, f z := by
      rw [← hm.setIntegral_preimage_emb e.measurableEmbedding f D,hD,← hf]
      rfl
    _ = _ := by
      have hh := integral_prod_symm f hi'
      rw [Measure.prod_restrict,← Measure.volume_eq_prod] at hh
      exact hh

lemma mean_const (b : Bool) (r : ℕ) : Walsh.mean (fun _ : Word r => b) = bit b := by
  unfold Walsh.mean
  rw [sum_const,card_univ,nsmul_eq_mul]
  simp only [Word,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_div_cancel_left₀ _ (by positivity)

lemma midpoint_error (s : Test d) (k : ℕ) :
    |Walsh.mean (fun w : Word ((d+1)*k) =>
      s.run (fun i => midpoint w k i.val) (midpoint w k d)) - (Body.ordinary s).value| ≤
      ((d+1:ℕ):ℝ) * (2*(extend s).complexity) / (2:ℝ)^k := by
  rw [binary_average, ← extend_integral]
  have h := sign_rate (extend s) (2^k) (by positivity) _ (center_mem _)
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

end Grid

open Grid

lemma beta_positive {C : Family} (R : Rule C) {h : ℕ} (hk : 0 < R.k h) :
    R.beta h = Walsh.mean (fun w : Word ((R.d+1)*R.k h) =>
      R.body.evaluate (R.k h) (fun i => midpoint w (R.k h) i.val) (midpoint w (R.k h) R.d)) := by
  apply congrArg Walsh.mean
  funext w
  rw [Rule.test,if_neg hk.ne']
  rfl

theorem ordinary_error (R : Rule .ordinary) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℕ, 0 < R.k h → |R.beta h - R.value| ≤ K / (2:ℝ)^(R.k h) := by
  obtain ⟨d,hd,b,hb⟩ := R
  cases b with
  | exponential ts => exact (hb.1 rfl).elim
  | constant b =>
    refine ⟨1,by norm_num,?_⟩
    intro h hk
    rw [beta_positive _ hk]
    simp only [Body.evaluate,mean_const,
      Rule.value,Body.value,sub_self,abs_zero]
    positivity
  | ordinary s =>
    let K := ((d+1:ℕ):ℝ) * (2*(extend s).complexity)
    refine ⟨K+1,by unfold K; positivity,?_⟩
    intro h hk
    rw [beta_positive _ hk]
    simp only [Body.evaluate,Rule.value]
    exact (midpoint_error s _).trans (div_le_div_of_nonneg_right
      (show K ≤ K+1 by linarith) (by positivity))

theorem ordinary_midpoint : MidpointEstimate .ordinary := by
  intro R
  obtain ⟨K,hK,he⟩ := ordinary_error R
  refine ⟨K,1,hK,zero_lt_one,?_⟩
  filter_upwards [eventually_ge_atTop (2*(R.d+1))] with h hh
  rw [Real.rpow_neg_one,← div_eq_mul_inv]
  exact he h (Nat.div_pos hh (by positivity))

end PrimePeriods
end

/-!
# An intrinsic ordinary class of bounded semialgebraic volumes

Use actual Lebesgue measures of subsets of finite unit cubes given by
Boolean combinations of integer polynomial inequalities. The identification
of their rational span with the ordinary list model is proved here.
-/

noncomputable section
namespace PrimePeriods
open Grid MeasureTheory
open scoped Classical
variable {d : ℕ}

def signVolume (s : Test d) : ℝ := volume.real (cube d ∩ {x | s.run x 0 = true})

def CubeVolume (x : ℝ) : Prop := ∃ d : ℕ, 1 ≤ d ∧ ∃ s : Test d, signVolume s = x

def VolumeSpan : Submodule ℚ ℝ := Submodule.span ℚ {x | CubeVolume x}

namespace Grid

lemma signVolume_eq (s : Test d) : signVolume s = ∫ x in cube d, indicator s x := by
  have he : indicator s = {x | s.run x 0 = true}.indicator (fun _ => (1:ℝ)) := by
    funext x
    simp [indicator,bit,Set.indicator]
  rw [he,setIntegral_indicator (sign_measurable s),setIntegral_const,smul_eq_mul,mul_one]
  rfl

lemma volume_succ (s : Test d) : signVolume (extend s.atZero) = signVolume s := by
  rw [signVolume_eq,extend_integral,signVolume_eq,Body.value]
  apply setIntegral_congr_fun (show MeasurableSet (cube d) from measurableSet_Icc)
  intro x _
  simp [Test.run_atZero,setIntegral_const,Measure.real,Real.volume_Icc,indicator]

lemma raise_volume (s : Test d) {m : ℕ} (hm : d ≤ m) :
    ∃ t : Test m, signVolume t = signVolume s := by
  induction m,hm using Nat.le_induction with
  | base => exact ⟨s,rfl⟩
  | succ n _ ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨extend t.atZero,(volume_succ t).trans ht⟩

def blank (d : ℕ) : Test d := .pos (.const 0)

lemma blank_endpoint (x : Point d) : (blank d).endpoint x = 0 := by
  simp [Test.endpoint,blank,Test.run,Poly.eval]

lemma blank_interval (d : ℕ) : (blank d).interval := by
  intro x _
  rw [blank_endpoint]
  refine ⟨le_rfl,fun t ht => ?_⟩
  simp [blank,Test.run,Poly.eval,not_lt.mpr ht]

def asTerm (q : ℚ) (s : Test d) : Term d :=
  ⟨q,s,0,0,blank d,blank d,false,none,0⟩

lemma asTerm_raw (q : ℚ) (s : Test d) :
    RawList .ordinary [asTerm q s] := by
  intro u hu
  rw [List.mem_singleton] at hu
  subst u
  refine ⟨⟨blank_interval _,blank_interval _,by simp⟩,fun _ => ⟨rfl,fun x _ => ?_⟩⟩
  exact ⟨blank_endpoint x,blank_endpoint x⟩

lemma single_integral (q : ℚ) (s : Test d) :
    integralValue [asTerm q s] = (q:ℝ) * signVolume s := by
  rw [ordinary_integral (asTerm_raw q s),signVolume_eq]
  simp [signed,asTerm,Term.coefficient,integral_const_mul]

lemma append_integral {us vs : List (Term d)}
    (hu : RawList .ordinary us) (hv : RawList .ordinary vs) :
    RawList .ordinary (us ++ vs) ∧ integralValue (us ++ vs) = integralValue us + integralValue vs := by
  have h : RawList .ordinary (us ++ vs) := fun a ha => (List.mem_append.mp ha).elim (hu a) (hv a)
  refine ⟨h,?_⟩
  have he (as bs : List (Term d)) (x : Point d) : signed (as ++ bs) x = signed as x + signed bs x := by
    induction as <;> simp [signed,add_assoc, *]
  rw [ordinary_integral h,ordinary_integral hu,ordinary_integral hv]
  simp_rw [he]
  exact integral_add ((signed_rate us).1.integrable (cube_finite _))
    ((signed_rate vs).1.integrable (cube_finite _))

lemma scale_integral {ts : List (Term d)} (hr : RawList .ordinary ts) (a : ℚ) :
    ∃ us : List (Term d), RawList .ordinary us ∧ integralValue us = a • integralValue ts := by
  let scale (u : Term d) := {u with c := a*u.c}
  have he (xs : List (Term d)) (x : Point d) :
      signed (xs.map scale) x = (a:ℝ) * signed xs x := by
    induction xs with
    | nil => simp [signed]
    | cons u xs ih =>
      have hc : ((scale u).coefficient:ℝ) = (a:ℝ) * (u.coefficient:ℝ) := by
        cases hi : u.imag <;> simp [scale,Term.coefficient,hi]
      rw [List.map_cons,signed,signed,ih,hc,mul_add,mul_assoc]
  have hu : RawList .ordinary (ts.map scale) := by
    intro w hw
    obtain ⟨u,h,rfl⟩ := List.mem_map.mp hw
    exact hr u h
  refine ⟨_,hu,?_⟩
  rw [ordinary_integral hu,ordinary_integral hr,Rat.smul_def]
  simp_rw [he,integral_const_mul]

lemma represent_span {x : ℝ} (hx : x ∈ VolumeSpan) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ m ≥ d, ∃ ts : List (Term m), RawList .ordinary ts ∧ integralValue ts = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d,hd,s,rfl⟩ := (show CubeVolume x from hx)
    refine ⟨d,hd,fun m hm => ?_⟩
    obtain ⟨t,ht⟩ := raise_volume s hm
    exact ⟨_,asTerm_raw 1 t,by rw [single_integral,ht,Rat.cast_one,one_mul]⟩
  | zero =>
    exact ⟨1,le_rfl,fun _ _ => ⟨[],by simp [RawList],by simp [integralValue,score,total]⟩⟩
  | add x y _ _ ha hb =>
    obtain ⟨a,ha,ha'⟩ := ha
    obtain ⟨b,_,hb'⟩ := hb
    refine ⟨max a b,le_max_of_le_left ha,fun m hm => ?_⟩
    obtain ⟨us,hu,rfl⟩ := ha' m ((le_max_left _ _).trans hm)
    obtain ⟨vs,hv,rfl⟩ := hb' m ((le_max_right _ _).trans hm)
    exact ⟨_,append_integral hu hv⟩
  | smul a x _ ih =>
    obtain ⟨d,hd,he⟩ := ih
    refine ⟨d,hd,fun m hm => ?_⟩
    obtain ⟨ts,ht,rfl⟩ := he m hm
    exact scale_integral ht a

lemma signed_mem (hd : 1 ≤ d) (ts : List (Term d)) :
    (∫ x in cube d, signed ts x) ∈ VolumeSpan := by
  induction ts with
  | nil => simp [signed]
  | cons u ts ih =>
    have hv : signVolume u.region ∈ VolumeSpan :=
      Submodule.subset_span (show CubeVolume _ from ⟨d,hd,u.region,rfl⟩)
    have h := VolumeSpan.add_mem (VolumeSpan.smul_mem u.coefficient hv) ih
    rw [Rat.smul_def,signVolume_eq] at h
    simp only [signed]
    rw [integral_add (((nice_indicator u.region).mul u.coefficient).integrable (cube_finite _))
      ((signed_rate ts).1.integrable (cube_finite _)),integral_const_mul]
    exact h

lemma constant_volume (b : Bool) : CubeVolume (bit b) := by
  let s : Test 1 := if b then .neg (blank 1) else blank 1
  refine ⟨1,le_rfl,s,?_⟩
  rw [signVolume_eq]
  have he : indicator s = fun _ => bit b := by
    ext x
    cases b <;> simp [s,indicator,blank,Test.run,Poly.eval]
  rw [he,setIntegral_const,volume_real,smul_eq_mul,one_mul]

lemma ordinary_rule_volume (R : Rule .ordinary) : CubeVolume R.value := by
  obtain ⟨d,hd,b,hb⟩ := R
  cases b with
  | constant b => exact constant_volume b
  | ordinary s => exact ⟨d+1,by omega,extend s,(signVolume_eq _).trans (extend_integral _)⟩
  | exponential _ => exact (hb.1 rfl).elim

end Grid

/-- Rational finite linear combinations across different dimensions. -/
theorem volume_span_iff (x : ℝ) : x ∈ VolumeSpan ↔ ListPeriod .ordinary x := by
  constructor
  · intro hx
    obtain ⟨d,hd,he⟩ := represent_span hx
    obtain ⟨ts,ht,rfl⟩ := he d le_rfl
    exact ⟨d,hd,.exponential ts,ht,rfl⟩
  · rintro ⟨d,hd,b,hb,rfl⟩
    cases b with
    | constant b => exact Submodule.subset_span (constant_volume b)
    | ordinary s =>
      exact Submodule.subset_span (ordinary_rule_volume ⟨d,hd,.ordinary s,rfl⟩)
    | exponential ts =>
      change integralValue ts ∈ VolumeSpan
      rw [ordinary_integral hb]
      exact signed_mem hd ts

/-- On the unit interval rational combinations of volumes collapse to
one Boolean sign volume. This statement is independent of prime estimates. -/
theorem cube_volume_iff {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    CubeVolume x ↔ x ∈ VolumeSpan := by
  refine ⟨fun h => Submodule.subset_span h,fun h => ?_⟩
  obtain ⟨R,rfl⟩ := (normal_form ordinary_averaging x hx).mp ((volume_span_iff x).mp h)
  exact ordinary_rule_volume R

end PrimePeriods
end

/-!
# Classification with the reduced hypotheses
-/

noncomputable section
namespace PrimePeriods

/-- The arithmetic input for all three families is just equation (12)
for primitive nonprincipal characters. Only the two exponential families
need geometric hypotheses here. The identification is local at α. -/
theorem theorem1 {C : Family} {P : ℝ → Prop} (hyp : PrimitiveEstimate)
    (geometry : C ≠ .ordinary → Averaging C ∧ MidpointEstimate C)
    (α : ℝ) (ha : α ∈ Set.Icc (0:ℝ) 1) (identify : P α ↔ ListPeriod C α) :
    (P α ↔ ∃ R : Rule C, Density R α) ∧
    (P α ↔ ∃ R : Rule C, AllDensities R α ∧ PowerSaving R) ∧
    (P α ↔ ∃ R : Rule C, EulerExponent R α) := by
  obtain ⟨S,J⟩ := hyp.consequences
  have g : Averaging C ∧ MidpointEstimate C := by
    by_cases h : C = .ordinary
    · subst C
      exact ⟨ordinary_averaging,ordinary_midpoint⟩
    · exact geometry h
  rw [identify]
  exact list_periods g.1 g.2 S J α ha

/-- Main ordinary case. The class uses the rational span of Lebesgue
volumes of semialgebraic subsets of finite unit cubes. -/
theorem ordinary_classification (hyp : PrimitiveEstimate)
    (α : ℝ) (ha : α ∈ Set.Icc (0:ℝ) 1) :
    (α ∈ VolumeSpan ↔ ∃ R : Rule .ordinary, Density R α) ∧
    (α ∈ VolumeSpan ↔ ∃ R : Rule .ordinary, AllDensities R α ∧ PowerSaving R) ∧
    (α ∈ VolumeSpan ↔ ∃ R : Rule .ordinary, EulerExponent R α) :=
  theorem1 (C := .ordinary) (P := fun x => x ∈ VolumeSpan)
    hyp (fun h => (h rfl).elim) α ha (volume_span_iff α)

/-- The same rule works for all three statements, and its exponent and
density are its integral. -/
theorem ordinary_rule (hyp : PrimitiveEstimate) (R : Rule .ordinary) :
    AllDensities R R.value ∧ PowerSaving R ∧ EulerExponent R R.value := by
  obtain ⟨S,J⟩ := hyp.consequences
  have Q := quadratic_of_jacobi S J
  have G := grid_of_midpoints ordinary_midpoint R
  exact ⟨densities S Q G,power_saving S Q G,euler_exponent S Q G⟩

theorem ordinary_approximation (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hm : x ∈ VolumeSpan) :
    ∃ R : Rule .ordinary, ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, let h := c*(n+1)
      Fintype.card (Word (R.width h)) ≤ 2^h ∧
      R.count h ≤ 2^(R.width h) ∧
      |(R.count h : ℝ) / 2^(R.width h) - x| ≤ (Names.eps n : ℝ) :=
  individual ordinary_averaging ordinary_midpoint x hx ((volume_span_iff x).mp hm)

end PrimePeriods
end

/-!
# An effective syntax for the ordinary class

We use finite lists of instructions. Zero and one combine two stack
entries and n+2 pushes the nth atom. Underflow supplies the default.
Every input therefore denotes a value. The same interpreter constructs
syntax trees, evaluates them and computes their degree bounds.
-/

namespace PrimePeriods.Syntax
open Denumerable Encodable

structure Algebra (α : Type) where
  zero : α
  atom : ℕ → α
  left : α → α → α
  right : α → α → α

namespace Algebra
variable {α β : Type}

def step (A : Algebra α) (n : ℕ) (s : List α) : List α :=
  let a := s.headD A.zero
  let b := s.tail.headD A.zero
  if n = 0 then A.left a b :: s.tail.tail
  else if n = 1 then A.right a b :: s.tail.tail
  else A.atom (n-2) :: s

def run (A : Algebra α) (i : ℕ) : α :=
  (((ofNat (List ℕ) i).foldr A.step [])).headD A.zero

def Builds (A : Algebra α) (a : α) : Prop :=
  ∃ l : List ℕ, ∀ s, l.foldr A.step s = a :: s

lemma build_atom (A : Algebra α) (n : ℕ) : A.Builds (A.atom n) := by
  refine ⟨[n+2],fun s => ?_⟩
  simp [step]

variable {A : Algebra α} {x y : α}

lemma Builds.left (hx : A.Builds x) (hy : A.Builds y) : A.Builds (A.left x y) := by
  obtain ⟨l,hl⟩ := hx
  obtain ⟨r,hr⟩ := hy
  exact ⟨0 :: (l ++ r),fun s => by rw [List.foldr_cons,List.foldr_append,hr,hl]; rfl⟩

lemma Builds.right (hx : A.Builds x) (hy : A.Builds y) : A.Builds (A.right x y) := by
  obtain ⟨l,hl⟩ := hx
  obtain ⟨r,hr⟩ := hy
  exact ⟨1 :: (l ++ r),fun s => by rw [List.foldr_cons,List.foldr_append,hr,hl]; rfl⟩

lemma Builds.exists_code (hx : A.Builds x) : ∃ n, A.run n = x := by
  obtain ⟨l,h⟩ := hx
  exact ⟨encode l,by rw [run,ofNat_encode,h]; rfl⟩

lemma run_map (A : Algebra α) (B : Algebra β) (f : α → β)
    (hz : f A.zero = B.zero) (ha : ∀ i, f (A.atom i) = B.atom i)
    (hl : ∀ x y, f (A.left x y) = B.left (f x) (f y))
    (hr : ∀ x y, f (A.right x y) = B.right (f x) (f y)) (n : ℕ) :
    f (A.run n) = B.run n := by
  have ht (s : List α) : (s.map f).tail = s.tail.map f := by cases s <;> rfl
  have h (l : List ℕ) : (l.foldr A.step []).map f = l.foldr B.step [] := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldr_cons,List.foldr_cons, ← ih]
      simp only [step,← hz,ht,List.headD_map]
      split_ifs <;> simp only [List.map_cons,hl,hr,ha]
  rw [run,run,← h,← hz,List.headD_map]

variable {σ : Type} [Primcodable σ] [Primcodable α]

lemma prim_head (a : α) : Primrec (fun l : List α => l.headD a) := by
  exact (Primrec.option_getD.comp Primrec.list_head? (Primrec.const a)).of_eq
    fun _ => List.headD_eq_head?_getD.symm

lemma prim_run (a : α) {atom : σ → ℕ → α} {l r : α → α → α}
    (ha : Primrec₂ atom) (hl : Primrec₂ l) (hr : Primrec₂ r) {i : σ → ℕ} (hi : Primrec i) :
    Primrec (fun s => (Algebra.mk a (atom s) l r).run (i s)) := by
  let F (s : σ) (p : ℕ × List α) := (Algebra.mk a (atom s) l r).step p.1 p.2
  have hF : Primrec₂ F := by
    have hn : Primrec (fun p : σ × ℕ × List α => p.2.1) := Primrec.fst.comp Primrec.snd
    have hs : Primrec (fun p : σ × ℕ × List α => p.2.2) := Primrec.snd.comp Primrec.snd
    have hx := (prim_head a).comp hs
    have hy := (prim_head a).comp (Primrec.list_tail.comp hs)
    have ht := Primrec.list_tail.comp (Primrec.list_tail.comp hs)
    have hnew := ha.comp Primrec.fst (Primrec.nat_sub.comp hn (Primrec.const 2))
    have h0 := Primrec.list_cons.comp (hl.comp hx hy) ht
    have h1 := Primrec.list_cons.comp (hr.comp hx hy) ht
    exact Primrec.ite (Primrec.eq.comp hn (Primrec.const 0)) h0
      (Primrec.ite (Primrec.eq.comp hn (Primrec.const 1)) h1 (Primrec.list_cons.comp hnew hs))
  exact (prim_head a).comp (Primrec.list_foldr ((Primrec.ofNat (List ℕ)).comp hi)
    (Primrec.const []) hF)

end Algebra
end PrimePeriods.Syntax

/-!
# Enumerating ordinary tests and computing their complexity

For each d we enumerate tests in d+1 variables. The last parameter
of a polynomial test is fixed to zero, as in the definition of signVolume.
-/

namespace PrimePeriods.Syntax

def integer (n : ℕ) : ℤ := n.unpair.1 - (n.unpair.2 : ℤ)

lemma integer_onto (z : ℤ) : ∃ n, integer n = z := by
  refine ⟨Nat.pair z.toNat (-z).toNat,?_⟩
  rw [integer,Nat.unpair_pair]
  exact Int.toNat_sub_toNat_neg z

def variableIndex (d n : ℕ) : Fin (d+1) :=
  ⟨n % (d+1), Nat.mod_lt _ (Nat.succ_pos d)⟩

def poly (d : ℕ) : Algebra (Poly (d+1)) where
  zero := .const 0
  atom n := if n.unpair.1 = 0 then .const (integer n.unpair.2)
            else .coord (variableIndex d n.unpair.2)
  left := .add
  right := .mul

def test (d : ℕ) : Algebra (Test (d+1)) where
  zero := Grid.blank _
  atom n := .pos ((poly d).run n)
  left a _ := .neg a
  right := .both

variable {d : ℕ}

lemma build_const (d : ℕ) (z : ℤ) : (poly d).Builds (.const z) := by
  obtain ⟨n,rfl⟩ := integer_onto z
  have h := (poly d).build_atom (Nat.pair 0 n)
  simpa only [poly,Nat.unpair_pair,if_true] using h

lemma build_poly (p : Poly (d+1)) : (poly d).Builds p.atZero := by
  induction p with
  | const z => exact build_const d z
  | last => exact build_const d 0
  | coord i =>
    have he : variableIndex d i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have h := (poly d).build_atom (Nat.pair 1 i.val)
    simpa [poly,he,Poly.atZero] using h
  | add _ _ h g => exact h.left g
  | mul _ _ h g => exact h.right g

lemma build_test (s : Test (d+1)) : (test d).Builds s.atZero := by
  induction s with
  | pos p =>
    obtain ⟨n,hn⟩ := (build_poly p).exists_code
    rw [Test.atZero,← hn]
    exact (test d).build_atom n
  | neg _ h => exact h.left h
  | both _ _ h g => exact h.right g

lemma volume_onto (s : Test (d+1)) : ∃ n, signVolume ((test d).run n) = signVolume s := by
  obtain ⟨n,hn⟩ := (build_test s).exists_code
  exact ⟨n,by rw [hn]; simp [signVolume,Test.run_atZero]⟩

def degrees : Algebra ℕ :=
  ⟨0,fun n => if n.unpair.1 = 0 then 0 else 1,max,(· + ·)⟩

def complexity : Algebra ℕ := ⟨0,degrees.run,fun a _ => a,(· + ·)⟩

lemma degree_correct (d i : ℕ) : ((poly d).run i).degreeBound = degrees.run i := by
  refine Algebra.run_map (poly d) degrees Poly.degreeBound rfl ?_ (fun _ _ => rfl) (fun _ _ => rfl) i
  intro n
  by_cases h : n.unpair.1 = 0 <;> simp [poly,degrees,h,Poly.degreeBound]

lemma complexity_correct (d i : ℕ) : ((test d).run i).complexity = complexity.run i :=
  Algebra.run_map (test d) complexity Test.complexity rfl (degree_correct d)
    (fun _ _ => rfl) (fun _ _ => rfl) i

lemma prim_degrees : Primrec degrees.run := by
  have ha : Primrec degrees.atom :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
      (Primrec.const 0) (Primrec.const 1)
  exact Algebra.prim_run 0 (atom := fun _ => degrees.atom) (ha.comp Primrec.snd).to₂
    Primrec.nat_max Primrec.nat_add Primrec.id

lemma prim_complexity : Primrec complexity.run :=
  Algebra.prim_run 0 (atom := fun _ => degrees.run) (prim_degrees.comp Primrec.snd).to₂
    Primrec₂.left Primrec.nat_add Primrec.id

end PrimePeriods.Syntax

/-!
# Exact evaluation at rational grid points by primitive recursion
-/

namespace PrimePeriods.Syntax
open Names

def den (u : ℕ) := u.unpair.2 + 1

def times (u v : ℕ) := Nat.pair
  (Nat.pair (pos u * pos v + neg u * neg v) (pos u * neg v + neg u * pos v))
  (den u * den v - 1)

lemma decode_times (u v : ℕ) : decode (times u v) = decode u * decode v := by
  have hh : 1 ≤ den u * den v := Nat.one_le_iff_ne_zero.mpr (by unfold den; positivity)
  simp only [decode,times,Nat.unpair_pair]
  rw [← Nat.cast_one (R := ℚ),← Nat.cast_add,Nat.sub_add_cancel hh]
  unfold pos neg den
  push_cast
  field_simp
  ring

lemma prim_times : Primrec₂ times := by
  have hp : Primrec pos := Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hm : Primrec neg := Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hd : Primrec den := Primrec.succ.comp (Primrec.snd.comp Primrec.unpair)
  have h {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) :
      Primrec₂ (fun u v => f u * g v) :=
    Primrec.nat_mul.comp (hf.comp Primrec.fst) (hg.comp Primrec.snd)
  exact Primrec₂.natPair.comp (Primrec₂.natPair.comp
    (Primrec.nat_add.comp (h hp hp) (h hm hm))
    (Primrec.nat_add.comp (h hp hm) (h hm hp)))
    (Primrec.nat_sub.comp (h hd hd) (Primrec.const 1))

def fraction (a b : ℕ) := Nat.pair (Nat.pair a 0) (b-1)

lemma decode_fraction (a : ℕ) {b : ℕ} (hb : 0 < b) :
    decode (fraction a b) = (a:ℚ) / b := by
  simp only [decode,fraction,Nat.unpair_pair]
  rw [← Nat.cast_one (R := ℚ),← Nat.cast_add,Nat.sub_add_cancel hb]
  simp

lemma decode_integer (n : ℕ) : decode (Nat.pair n 0) = (integer n : ℚ) := by
  simp [decode,integer]

lemma prim_fraction : Primrec₂ fraction :=
  Primrec₂.natPair.comp (Primrec₂.natPair.comp Primrec.fst (Primrec.const 0))
    (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))

def coordCode (J a i : ℕ) : ℕ := fraction (a / J^i % J) J

def arith (d J a : ℕ) : Algebra ℕ where
  zero := 0
  atom n := if n.unpair.1 = 0 then Nat.pair n.unpair.2 0
            else coordCode J a (n.unpair.2 % (d+1))
  left := plus
  right := times

def logic (d J a : ℕ) : Algebra Bool where
  zero := false
  atom n := less 0 ((arith d J a).run n)
  left b _ := !b
  right := (· && ·)

variable {σ : Type} [Primcodable σ] {d J a i : σ → ℕ}

lemma prim_arith (hd : Primrec d) (hj : Primrec J) (ha : Primrec a) (hi : Primrec i) :
    Primrec (fun s => (arith (d s) (J s) (a s)).run (i s)) := by
  let atom (s : σ) := (arith (d s) (J s) (a s)).atom
  have hu : Primrec (fun p : σ × ℕ => p.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have hz : Primrec (fun p : σ × ℕ => p.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have hk := Primrec.nat_mod.comp hu (Primrec.succ.comp (hd.comp Primrec.fst))
  have hJ : Primrec (fun p : σ × ℕ => J p.1) := hj.comp Primrec.fst
  have hv := (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp hJ hk
  have hb := Primrec.nat_mod.comp (Primrec.nat_div.comp (ha.comp Primrec.fst) hv) hJ
  have hat : Primrec₂ atom :=
    Primrec.ite (Primrec.eq.comp hz (Primrec.const 0))
      (Primrec₂.natPair.comp hu (Primrec.const 0)) (prim_fraction.comp hb hJ)
  exact Algebra.prim_run 0 hat prim_plus prim_times hi

lemma prim_logic (hd : Primrec d) (hj : Primrec J) (ha : Primrec a) (hi : Primrec i) :
    Primrec (fun s => (logic (d s) (J s) (a s)).run (i s)) := by
  have he : Primrec (fun p : σ × ℕ => (arith (d p.1) (J p.1) (a p.1)).run p.2) :=
    prim_arith (hd.comp Primrec.fst) (hj.comp Primrec.fst) (ha.comp Primrec.fst) Primrec.snd
  exact Algebra.prim_run false (atom := fun s => (logic (d s) (J s) (a s)).atom)
    (prim_less.comp (Primrec.const 0) he).to₂
    (l := fun b _ => !b) (Primrec.not.comp Primrec.fst).to₂ Primrec.and hi

noncomputable section
open Grid

def evaluation {d : ℕ} (x : Point (d+1)) : Algebra ℝ :=
  ⟨0,fun n => ((poly d).atom n).eval x 0,(· + ·),(· * ·)⟩

def value (u : ℕ) : ℝ := (decode u : ℝ)

lemma arith_correct (d : ℕ) {J : ℕ} (hJ : 0 < J) (a : Fin (J^(d+1))) (i : ℕ) :
    value ((arith d J a.val).run i) =
      ((poly d).run i).eval (sample (finFunctionFinEquiv.symm a) 0) 0 := by
  let x := sample (finFunctionFinEquiv.symm a) 0
  have he := Algebra.run_map (poly d) (evaluation x) (Poly.eval x 0)
    (by simp [poly,evaluation,Poly.eval]) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) i
  rw [he]
  refine Algebra.run_map _ _ value ?_ ?_ ?_ ?_ i
  · simp [arith,evaluation,value,decode_zero]
  · intro n
    by_cases h : n.unpair.1 = 0
    · simp [arith,evaluation,poly,h,value,decode_integer,Poly.eval]
    · have hcoord (j : Fin (d+1)) : x j = ((a.val / J^j.val % J : ℕ):ℝ) / J := by
        change (((a.val / J^j.val % J : ℕ):ℝ) + 0)/J = _
        rw [add_zero]
      simp only [arith,evaluation,poly,h,if_false,value,coordCode,decode_fraction _ hJ,Poly.eval,
        hcoord,variableIndex]
      push_cast
      rfl
  · intro u v
    simp [value,arith,evaluation,decode_plus]
  · intro u v
    simp [value,arith,evaluation,decode_times]

lemma logic_correct (d : ℕ) {J : ℕ} (hJ : 0 < J) (a : Fin (J^(d+1))) (i : ℕ) :
    (logic d J a.val).run i =
      ((test d).run i).run (sample (finFunctionFinEquiv.symm a) 0) 0 := by
  let x := sample (finFunctionFinEquiv.symm a) 0
  symm
  refine Algebra.run_map (test d) (logic d J a.val) (Test.run x 0)
    (by simp [test,blank,Test.run,Poly.eval,logic]) ?_ (fun _ _ => rfl) (fun _ _ => rfl) i
  intro n
  apply Bool.eq_iff_iff.mpr
  simp only [test,Test.run,decide_eq_true_eq,logic,less_iff,decode_zero]
  rw [← arith_correct d hJ a n]
  simp [value]

end
end PrimePeriods.Syntax

/-!
# A uniform approximation algorithm for ordinary volumes

The evaluator uses the lower left corner of each half-open cell. For
complexity H and dimension D the error is at most 2DH/J. Taking
J = (2DH+1) 2^(n+1) gives precision n+1 without a search for constants.
-/

namespace PrimePeriods.Syntax
open Names Grid Finset

def count (d J i : ℕ) : ℕ :=
  ∑ a ∈ range (J^(d+1)), bif (logic d J a).run i then 1 else 0

def size (d i n : ℕ) := ((d+1) * (2 * complexity.run i) + 1) * 2^(n+1)

def approx (d i n : ℕ) :=
  fraction (count d (size d i n) i) (size d i n ^ (d+1))

variable {σ : Type} [Primcodable σ] {d J i n : σ → ℕ}

lemma prim_sum {g : σ → ℕ → ℕ} (hg : Primrec₂ g) (hn : Primrec n) :
    Primrec (fun s => ∑ j ∈ range (n s), g s j) := by
  let h (s : σ) (p : ℕ × ℕ) := p.2 + g s p.1
  have hh : Primrec₂ h :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
  apply (Primrec.nat_rec' hn (Primrec.const 0) hh).of_eq
  intro s
  generalize n s = N
  induction N with
  | zero => simp
  | succ k ih => rw [sum_range_succ,← ih]

lemma prim_count (hd : Primrec d) (hj : Primrec J) (hi : Primrec i) :
    Primrec (fun s => count (d s) (J s) (i s)) := by
  have h : Primrec (fun p : σ × ℕ => (logic (d p.1) (J p.1) p.2).run (i p.1)) :=
    prim_logic (hd.comp Primrec.fst) (hj.comp Primrec.fst) Primrec.snd (hi.comp Primrec.fst)
  exact prim_sum (g := fun s a => bif (logic (d s) (J s) a).run (i s) then 1 else 0)
    (Primrec.cond h (Primrec.const 1) (Primrec.const 0))
    ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp hj (Primrec.succ.comp hd))

lemma prim_approx (hd : Primrec d) (hi : Primrec i) (hn : Primrec n) :
    Primrec (fun s => approx (d s) (i s) (n s)) := by
  have hp := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hJ : Primrec (fun s => size (d s) (i s) (n s)) :=
    Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.succ.comp hd)
      (Primrec.nat_mul.comp (Primrec.const 2) (prim_complexity.comp hi))))
      (hp.comp (Primrec.const 2) (Primrec.succ.comp hn))
  exact prim_fraction.comp (prim_count hd hJ hi) (hp.comp hJ (Primrec.succ.comp hd))

lemma count_eq (d : ℕ) {J : ℕ} (hJ : 0 < J) (i : ℕ) :
    (count d J i : ℝ) / (J:ℝ)^(d+1) = average J (indicator ((test d).run i)) 0 := by
  unfold count average
  rw [Nat.cast_sum,sum_range]
  congr 1
  apply Fintype.sum_equiv finFunctionFinEquiv.symm
  intro a
  change ((bif (logic d J a.val).run i then 1 else 0 : ℕ):ℝ) =
    indicator ((test d).run i) (sample (finFunctionFinEquiv.symm a) 0)
  rw [logic_correct d hJ a i]
  unfold indicator
  cases ((test d).run i).run (sample (finFunctionFinEquiv.symm a) 0) 0 <;> simp [bit]

theorem approximation (d i n : ℕ) :
    |(decode (approx d i n) : ℝ) - signVolume ((test d).run i)| ≤ (eps n:ℝ) := by
  have hJ : 0 < size d i n := by unfold size; positivity
  have hx : (0 : Point (d+1)) ∈ cube (d+1) :=
    ⟨le_rfl,fun _ => (show (0:ℝ) ≤ 1 by norm_num)⟩
  rw [approx,decode_fraction _ (pow_pos hJ (d+1)),signVolume_eq]
  push_cast
  rw [count_eq d hJ]
  refine (sign_rate _ _ hJ _ hx).trans ?_
  rw [complexity_correct]
  unfold eps
  push_cast
  rw [one_div_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  unfold size
  push_cast
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end PrimePeriods.Syntax

/-!
# Unconditional uniform enumeration of the rational span of sign volumes

Each real in this span is an integer plus one volume. Conversely every
such sum belongs to the span. We pair an integer, a dimension and a test
code. Every row of the resulting table is a valid fast name.
-/

namespace PrimePeriods
open Names Nat.Partrec

lemma rational_mem (q : ℚ) : (q:ℝ) ∈ VolumeSpan := by
  have h : (1:ℝ) ∈ VolumeSpan :=
    Submodule.subset_span (show CubeVolume (bit true) from Grid.constant_volume true)
  simpa [Rat.smul_def] using VolumeSpan.smul_mem q h

lemma integer_mem (z : ℤ) : (z:ℝ) ∈ VolumeSpan := by
  simpa using rational_mem (z:ℚ)

namespace Syntax

def tableValue (j n : ℕ) :=
  plus (Nat.pair j.unpair.1 0) (approx j.unpair.2.unpair.1 j.unpair.2.unpair.2 n)

lemma prim_table : Primrec₂ tableValue := by
  have hz : Primrec (fun p : ℕ × ℕ => p.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have he : Primrec (fun p : ℕ × ℕ => p.1.unpair.2.unpair) :=
    Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
  exact prim_plus.comp (Primrec₂.natPair.comp hz (Primrec.const 0))
    (prim_approx (Primrec.fst.comp he) (Primrec.snd.comp he) Primrec.snd)

noncomputable def target (j : ℕ) : ℝ :=
  (integer j.unpair.1:ℝ) + signVolume ((test j.unpair.2.unpair.1).run j.unpair.2.unpair.2)

lemma target_error (j n : ℕ) :
    |(decode (tableValue j n):ℝ) - target j| ≤ (eps n:ℝ) := by
  rw [tableValue,decode_plus,decode_integer,target]
  push_cast
  rw [add_sub_add_left_eq_sub]
  exact approximation _ _ _

theorem target_range (x : ℝ) : x ∈ VolumeSpan ↔ ∃ j, target j = x := by
  constructor
  · intro hx
    have hfract : Int.fract x ∈ VolumeSpan := VolumeSpan.sub_mem hx (integer_mem ⌊x⌋)
    have hunit : Int.fract x ∈ Set.Icc (0:ℝ) 1 :=
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    obtain ⟨d,hd,s,hs⟩ := (cube_volume_iff hunit).mpr hfract
    obtain ⟨m,hm⟩ := integer_onto ⌊x⌋
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨i,hi⟩ := volume_onto s
      refine ⟨Nat.pair m (Nat.pair d i),?_⟩
      let F (z d i : ℕ) := (integer z:ℝ) + signVolume ((test d).run i)
      let j := Nat.pair m (Nat.pair d i)
      change F j.unpair.1 j.unpair.2.unpair.1 j.unpair.2.unpair.2 = x
      simp only [j,Nat.unpair_pair]
      unfold F
      rw [hm,hi,hs,Int.floor_add_fract]
  · rintro ⟨j,rfl⟩
    refine VolumeSpan.add_mem (integer_mem _) (Submodule.subset_span ?_)
    exact ⟨_,Nat.succ_pos _,_,rfl⟩

end Syntax

/-- A primitive recursive uniform approximation table and a program
realizing it in the fast-name representation. -/
theorem ordinary_enumeration : ∃ c : Code, Enumerates c (fun x => x ∈ VolumeSpan) := by
  have hp := Primrec₂.unpaired'.mpr Syntax.prim_table
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Nat.Partrec.of_primrec hp)
  refine ⟨c,Syntax.target,?_,Syntax.target_range⟩
  intro j n
  refine ⟨Syntax.tableValue j n,Part.eq_some_iff.mp ?_,Syntax.target_error j n⟩
  rw [hc]
  change Part.some (Nat.unpaired Syntax.tableValue (Nat.pair j n)) = _
  simp [Nat.unpaired]

theorem ordinary_upper : SigmaTwoOnNames (fun x => x ∈ VolumeSpan) := by
  obtain ⟨c,hc⟩ := ordinary_enumeration
  exact upper_bound hc

end PrimePeriods

/-!
# Unconditional completeness for ordinary volumes

The rational seed 1/2 suffices if the only promise on the real besides
having a fast name is that it lies in the open unit interval.
-/
namespace PrimePeriods
open Diagonal Names Nat.Partrec

def HardOnUnit (C : ℝ → Prop) : Prop :=
  ∀ R : ℕ → Relation, Decides R →
    ∃ c : ℕ → Code, Primrec c ∧ ∀ e, ∃ x ∈ Set.Ioo (0:ℝ) 1,
      IsName (c e) id x ∧ (C x ↔ ∃ j, ∀ t, R e j t = true)

theorem ordinary_complete : SigmaTwoOnNames (fun x => x ∈ VolumeSpan) ∧
    HardOnUnit (fun x => x ∈ VolumeSpan) := by
  refine ⟨ordinary_upper,?_⟩
  intro R hR
  obtain ⟨w,hw⟩ := ordinary_enumeration
  have hsw : (1:ℝ)/2 ∈ VolumeSpan := by simpa using rational_mem (1/2:ℚ)
  obtain ⟨z,hz,hcover⟩ := table hw
  obtain ⟨i,hi⟩ := hcover _ hsw
  have hb : Computable (z i) := hz.comp (Computable.const i) Computable.id
  obtain ⟨c,hc,heval⟩ := specialize (computable_result hR hb hz)
  refine ⟨c,hc,?_⟩
  intro e
  have hcov : Covers (fun j => decode ∘ z j) (fun x=>x∈VolumeSpan) := fun x _ => hcover x
  obtain ⟨x,hx⟩ := converges (R e) freeClock (decode ∘ z i) (fun j => decode ∘ z j) ((1:ℝ)/2)
  have hm := abs_le.mp (motion hx)
  have hunit : x ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hfast := fast_name hx hi
  refine ⟨x,hunit,?_,?_⟩
  · intro n
    exact ⟨resultCode R (z i) z e n, Part.eq_some_iff.mp (heval e n),
      by rw [decode_result]; exact hfast n⟩
  · constructor
    · intro h
      exact by_contra fun nh => outside hx hi hcov hunit nh h
    · intro h
      obtain ⟨q,hq⟩ := finite_shift hx h
      rw [hq]
      exact VolumeSpan.add_mem hsw (rational_mem q)

end PrimePeriods

/-!
# Algebraic numbers are in the ordinary class

Differentiate until a rational polynomial has a simple root at x.
On a rational interval around x, the sign then tests strict comparison
with x. Clearing denominators and adding rational cutoffs produces a test
on the entire line, including at the endpoints.
-/
namespace PrimePeriods
namespace AlgebraicCuts
open Polynomial Filter
open scoped Topology

lemma simple (x : ℝ) (p : ℚ[X]) (hp : p ≠ 0) (he : aeval x p = 0) :
    ∃ q : ℚ[X], aeval x q = 0 ∧ aeval x (derivative q) ≠ 0 := by
  by_cases hd : aeval x (derivative p) = 0
  · have hn : p.natDegree ≠ 0 := by
      intro hh
      have hh' := eq_C_of_natDegree_eq_zero hh
      rw [hh',aeval_C] at he
      have hz : p.coeff 0 = 0 := (map_eq_zero_iff (algebraMap ℚ ℝ)
        (algebraMap ℚ ℝ).injective).mp he
      exact hp (hh'.trans (by rw [hz,map_zero]))
    have hne : derivative p ≠ 0 := by
      intro hz
      have h := eq_C_of_derivative_eq_zero hz
      exact hn (by rw [h,natDegree_C])
    exact simple x (derivative p) hne hd
  · exact ⟨p,he,hd⟩
termination_by p.natDegree
decreasing_by exact natDegree_derivative_lt hn

lemma local_sign {x : ℝ} (hx : IsAlgebraic ℚ x) :
    ∃ q : ℚ[X], ∀ᶠ t : ℝ in 𝓝 x, 0 < aeval t q ↔ t < x := by
  obtain ⟨p,hp,he⟩ := hx
  obtain ⟨q,hq,hd⟩ := simple x p hp he
  let r := q.map (algebraMap ℚ ℝ)
  have hr : r.IsRoot x := by
    change r.eval x = 0
    unfold r
    rw [eval_map]
    exact hq
  have hd' : (derivative r).eval x ≠ 0 := by
    unfold r
    rw [derivative_map,eval_map]
    exact hd
  obtain ⟨w,hw⟩ := dvd_iff_isRoot.mpr hr
  have hw' : w.eval x ≠ 0 := by
    simpa [hw,derivative_mul,derivative_X_sub_C] using hd'
  have hem (t : ℝ) : aeval t q = (t-x) * w.eval t := by
    rw [aeval_def,← eval_map]
    change r.eval t = _
    rw [hw,eval_mul,eval_sub,eval_X,eval_C]
  rcases lt_or_gt_of_ne hw' with h|h
  · refine ⟨q,?_⟩
    filter_upwards [w.continuous.continuousAt.eventually (gt_mem_nhds h)] with t ht
    change w.eval t < 0 at ht
    rw [hem,mul_pos_iff]
    simp [ht,not_lt.mpr ht.le,sub_neg]
  · refine ⟨-q,?_⟩
    filter_upwards [w.continuous.continuousAt.eventually (lt_mem_nhds h)] with t ht
    change 0 < w.eval t at ht
    rw [map_neg,hem,neg_pos,mul_neg_iff]
    simp [ht,not_lt.mpr ht.le,sub_neg]

lemma clear_denominators (p : ℚ[X]) : ∃ (q : Poly 1) (D : ℕ), 0 < D ∧
    ∀ (u : Point 1) (t : ℝ), q.eval u t = (D:ℝ) * aeval t p := by
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨.const a.num,a.den,a.den_pos,?_⟩
    intro u t
    rw [Poly.eval,aeval_C]
    change (a.num:ℝ) = _ * (a:ℝ)
    rw [Rat.cast_def]
    have h : (0:ℝ) < a.den := by exact_mod_cast a.den_pos
    field_simp
  | add a b ha hb =>
    obtain ⟨r,D,hD,hr⟩ := ha
    obtain ⟨s,E,hE,hs⟩ := hb
    refine ⟨.add (.mul (.const E) r) (.mul (.const D) s),D*E,Nat.mul_pos hD hE,?_⟩
    intro u t
    simp only [Poly.eval,hr,hs,Int.cast_natCast,Nat.cast_mul,map_add]
    ring
  | monomial n a ih =>
    obtain ⟨r,D,hD,hr⟩ := ih
    refine ⟨.mul r .last,D,hD,?_⟩
    intro u t
    rw [pow_succ,← mul_assoc,map_mul,aeval_X,Poly.eval,hr,Poly.eval,mul_assoc]

lemma cut {x : ℝ} (hx : IsAlgebraic ℚ x) : ∃ s : Test 1,
    ∀ (z : Point 1) (t : ℝ), s.run z t = true ↔ t < x := by
  obtain ⟨p,hp⟩ := local_sign hx
  obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hp
  obtain ⟨l,hl,hlx⟩ := exists_rat_btwn ha
  obtain ⟨u,hxu,hu⟩ := exists_rat_btwn hb
  obtain ⟨q,D,hD,hq⟩ := clear_denominators p
  refine ⟨(Test.threshold l).branch (.pos (.const 1)) (.both (Test.threshold u) (.pos q)),?_⟩
  intro z t
  simp only [Test.run_branch,Test.run_threshold]
  by_cases h : t < (l:ℝ)
  · simp [h,Test.run,Poly.eval,h.trans hlx]
  rw [if_neg h]
  simp only [Test.run,Bool.and_eq_true,Test.run_threshold,decide_eq_true_eq,hq,
    mul_pos_iff_of_pos_left (show 0 < (D:ℝ) by positivity)]
  by_cases ht : t < (u:ℝ)
  · have hi : 0 < aeval t p ↔ t < x := hs (show t ∈ Set.Ioo a b from
      ⟨hl.trans_le (le_of_not_gt h),ht.trans hu⟩)
    simp only [ht,true_and,hi]
  · simp [ht,not_lt.mpr (hxu.le.trans (le_of_not_gt ht))]

end AlgebraicCuts
open MeasureTheory

theorem cube_of_algebraic {x : ℝ} (hx : IsAlgebraic ℚ x) (hunit : x ∈ Set.Icc (0:ℝ) 1) :
    CubeVolume x := by
  obtain ⟨s,hs⟩ := AlgebraicCuts.cut hx
  refine ⟨1+1,by decide,Grid.extend s,?_⟩
  rw [Grid.signVolume_eq,Grid.extend_integral,Body.value]
  have hi (z : Point 1) : (∫ y in Set.Icc (0:ℝ) 1, bit (s.run z y)) = x :=
    subgraph_length hunit (s.run z) (hs z)
  simp_rw [hi]
  rw [setIntegral_const,Grid.volume_real,smul_eq_mul,one_mul]

theorem algebraic_mem (x : ℝ) (hx : IsAlgebraic ℚ x) : x ∈ VolumeSpan := by
  have ha : IsAlgebraic ℚ (⌊x⌋:ℝ) := by
    simpa using isAlgebraic_algebraMap (A := ℝ) (⌊x⌋:ℚ)
  have hc : CubeVolume (Int.fract x) :=
    cube_of_algebraic (hx.sub ha) ⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩
  have hm : Int.fract x ∈ VolumeSpan := Submodule.subset_span hc
  have h := VolumeSpan.add_mem (integer_mem ⌊x⌋) hm
  rwa [Int.floor_add_fract] at h

end PrimePeriods

/-!
# The stronger promise and a concrete seed

Hardness on transcendental inputs is equivalent to the existence of
one transcendental member. The arctangent integral supplies π/4 as an
explicit cube volume, so only the transcendence of π is needed for this
particular witness.
-/
namespace PrimePeriods
open MeasureTheory Diagonal Names Nat.Partrec

theorem ordinary_transcendental_iff :
    HardOnTranscendentals (fun x => x ∈ VolumeSpan) ↔
      ∃ x : ℝ, x ∈ VolumeSpan ∧ Transcendental ℚ x := by
  constructor
  · intro h
    obtain ⟨_,_,hc⟩ := h (fun _ _ _ => true) (Computable.const true)
    obtain ⟨x,_,ht,_,he⟩ := hc 0
    exact ⟨x,he.mpr ⟨0,fun _ => rfl⟩,ht⟩
  · rintro ⟨x,hx,ht⟩
    obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn
      (show (1/240:ℝ)-x < 1-1/240-x by linarith)
    have hs : 1/240 < x+(q:ℝ) ∧ x+(q:ℝ) < 1-1/240 := ⟨by linarith,by linarith⟩
    have hst : Transcendental ℚ (x+(q:ℝ)) := by
      intro ha
      have hqa : IsAlgebraic ℚ (q:ℝ) := by simpa using isAlgebraic_algebraMap (A := ℝ) q
      exact ht (by simpa using ha.sub hqa)
    obtain ⟨w,hw⟩ := ordinary_enumeration
    exact (theorem2 (P := fun y => y ∈ VolumeSpan) hw hw (fun _ h => h) (fun _ h => h)
      hs hst (fun a => VolumeSpan.add_mem (VolumeSpan.add_mem hx (rational_mem q))
        (rational_mem a)) algebraic_mem).2

/-- The subgraph of 1/(1+x²) in the square, expressed with integer signs. -/
def arctanTest : Test 1 :=
  .pos (.add (.const 1) (.mul (.mul (.const (-1)) .last)
    (.add (.const 1) (.mul (.coord 0) (.coord 0)))))

lemma arctan_slice (z : Point 1) :
    (∫ y in Set.Icc (0:ℝ) 1, bit (arctanTest.run z y)) = 1/(1 + z 0 ^ 2) := by
  have hd : 0 < 1 + z 0 ^ 2 := by positivity
  apply subgraph_length
  · exact ⟨by positivity, (div_le_iff₀ hd).mpr (by nlinarith [sq_nonneg (z 0)])⟩
  · intro t
    rw [lt_div_iff₀ hd]
    simp only [arctanTest,Test.run,Poly.eval,decide_eq_true_eq,Int.cast_one,Int.cast_neg]
    constructor <;> intro h <;> linarith

theorem arctan_volume : signVolume (Grid.extend arctanTest) = Real.pi / 4 := by
  rw [Grid.signVolume_eq,Grid.extend_integral,Body.value]
  simp_rw [arctan_slice]
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have he : e ⁻¹' Set.Icc (0:ℝ) 1 = cube 1 := by
    ext z
    change z 0 ∈ Set.Icc (0:ℝ) 1 ↔ _
    simp [cube,Set.mem_Icc,Pi.le_def,Fin.forall_fin_one]
  let f (t : ℝ) := 1 / (1 + t ^ 2)
  have hc : Continuous f :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun t => by
      change 1 + t ^ 2 ≠ (0 : ℝ)
      positivity)
  have hint : (∫ t in (0:ℝ)..1, f t) = Real.arctan 1 - Real.arctan 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Real.hasDerivAt_arctan t)
      (hc.intervalIntegrable _ _)
  rw [Real.arctan_one,Real.arctan_zero,sub_zero,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc,← hp.setIntegral_preimage_emb e.measurableEmbedding f _,he] at hint
  exact hint

theorem pi_mem : Real.pi ∈ VolumeSpan := by
  have hm : Real.pi / 4 ∈ VolumeSpan :=
    Submodule.subset_span (show CubeVolume (Real.pi / 4) from
      ⟨1+1,by decide,Grid.extend arctanTest,arctan_volume⟩)
  have h := VolumeSpan.smul_mem (4:ℚ) hm
  rw [Rat.smul_def] at h
  norm_num at h
  convert h using 1
  ring

theorem ordinary_transcendental (hπ : Transcendental ℚ Real.pi) :
    SigmaTwoOnNames (fun x => x ∈ VolumeSpan) ∧
    HardOnTranscendentals (fun x => x ∈ VolumeSpan) :=
  ⟨ordinary_upper,ordinary_transcendental_iff.mpr ⟨Real.pi,pi_mem,hπ⟩⟩

end PrimePeriods

/-!
# One simultaneous reduction for the three list models

The inclusions follow from the syntax. No prime estimates, averaging
lemmas for exponential lists or time bounds enter this argument.
-/
namespace PrimePeriods
open Names Diagonal Nat.Partrec

theorem volume_to_list (C : Family) {x : ℝ} (hx : x ∈ VolumeSpan) : ListPeriod C x := by
  obtain ⟨d,hd,he⟩ := Grid.represent_span hx
  obtain ⟨ts,ht,rfl⟩ := he d le_rfl
  refine ⟨d,hd,.exponential ts,?_,rfl⟩
  intro u hu
  obtain ⟨⟨ha,hb,_⟩,ho⟩ := ht u hu
  refine ⟨⟨ha,hb,?_⟩,fun _ => ho rfl⟩
  intro _ z hz
  rw [((ho rfl).2 z hz).2]
  positivity

theorem list_to_unrestricted {C : Family} {x : ℝ} (hx : ListPeriod C x) :
    ListPeriod .unrestricted x := by
  by_cases ho : C = .ordinary
  · subst C
    exact volume_to_list _ ((volume_span_iff x).mpr hx)
  obtain ⟨d,hd,b,hb,rfl⟩ := hx
  refine ⟨d,hd,b,?_,rfl⟩
  cases b with
  | constant => trivial
  | ordinary => exact (ho hb).elim
  | exponential ts =>
    intro u hu
    obtain ⟨⟨ha,hb,_⟩,_⟩ := hb u hu
    exact ⟨⟨ha,hb,by simp⟩,by simp⟩

/-- For a fixed decidable matrix, the *same* index and real work in
all three families. The only assumed enumeration is the largest one. -/
theorem list_separation (hπ : Transcendental ℚ Real.pi)
    {w : Code} (hw : Enumerates w (ListPeriod .unrestricted))
    {R : ℕ → Relation} (hR : Decides R) :
    ∃ c : ℕ → Code, Primrec c ∧ ∀ e, ∃ x ∈ Set.Ioo (0:ℝ) 1,
      Transcendental ℚ x ∧ IsName (c e) id x ∧
      (Positive (R e) → x ∈ VolumeSpan) ∧ (¬Positive (R e) → ¬ListPeriod .unrestricted x) ∧
      ∀ C : Family, ListPeriod C x ↔ Positive (R e) := by
  obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn
    (show (1/240:ℝ)-Real.pi < 1-1/240-Real.pi by linarith)
  have hs : 1/240 < Real.pi+(q:ℝ) ∧ Real.pi+(q:ℝ) < 1-1/240 := ⟨by linarith,by linarith⟩
  have hst : Transcendental ℚ (Real.pi+(q:ℝ)) := by
    intro ha
    have hqa : IsAlgebraic ℚ (q:ℝ) := by simpa using isAlgebraic_algebraMap (A := ℝ) q
    exact hπ (by simpa using ha.sub hqa)
  have hm := VolumeSpan.add_mem pi_mem (rational_mem q)
  obtain ⟨c,hc,he⟩ := hard (P := fun x => x ∈ VolumeSpan) hw hs hst (volume_to_list _ hm)
    (fun a => VolumeSpan.add_mem hm (rational_mem a))
    (fun x ha => volume_to_list _ (algebraic_mem x ha)) hR
  refine ⟨c,hc,?_⟩
  intro e
  obtain ⟨x,hx,ht,hn,hp,hneg,hall⟩ := he e
  exact ⟨x,hx,ht,hn,hp,hneg,fun C => hall (ListPeriod C)
    (fun _ => volume_to_list C) (fun _ => list_to_unrestricted)⟩

/-- Only the two exponential enclosure hypotheses and π transcendence
remain for this promised, unclocked computability statement. -/
theorem list_completeness (hπ : Transcendental ℚ Real.pi)
    (hb : Enclosures (ListPeriod .bounded)) (hu : Enclosures (ListPeriod .unrestricted))
    (C : Family) :
    (∃ c, Enumerates c (ListPeriod C)) ∧ SigmaTwoOnNames (ListPeriod C) ∧
      HardOnTranscendentals (ListPeriod C) := by
  obtain ⟨w,hw⟩ := enumeration hu
  have h : ∃ c, Enumerates c (ListPeriod C) := by
    cases C with
    | ordinary =>
      have he : ListPeriod .ordinary = (fun x => x ∈ VolumeSpan) :=
        funext fun x => propext (volume_span_iff x).symm
      rw [he]
      exact ordinary_enumeration
    | bounded => exact enumeration hb
    | unrestricted => exact ⟨w,hw⟩
  obtain ⟨c,hc⟩ := h
  refine ⟨⟨c,hc⟩,upper_bound hc,?_⟩
  intro R hR
  obtain ⟨f,hf,he⟩ := list_separation hπ hw hR
  refine ⟨f,hf,?_⟩
  intro e
  obtain ⟨x,hx,ht,hn,_,_,hall⟩ := he e
  exact ⟨x,hx,ht,hn,hall C⟩

end PrimePeriods

#print axioms PrimePeriods.Walsh.discrepancy
#print axioms PrimePeriods.quadratic_of_jacobi
#print axioms PrimePeriods.power_saving
#print axioms PrimePeriods.euler_exponent
#print axioms PrimePeriods.euler_unique
#print axioms PrimePeriods.list_periods
#print axioms PrimePeriods.theorem1_of_inputs
#print axioms PrimePeriods.Names.membership_iff
#print axioms PrimePeriods.Names.matrix_primrec
#print axioms PrimePeriods.Diagonal.reduction
#print axioms PrimePeriods.Diagonal.hard
#print axioms PrimePeriods.theorem2
#print axioms PrimePeriods.Names.enumeration
#print axioms PrimePeriods.from_enclosures
#print axioms PrimePeriods.individual
#print axioms PrimePeriods.Arithmetic.twist_ne_one
#print axioms PrimePeriods.Equation12.consequences
#print axioms PrimePeriods.PrimitiveEstimate.consequences
#print axioms PrimePeriods.ordinary_averaging
#print axioms PrimePeriods.ordinary_midpoint
#print axioms PrimePeriods.cube_volume_iff
#print axioms PrimePeriods.volume_span_iff
#print axioms PrimePeriods.ordinary_classification
#print axioms PrimePeriods.ordinary_rule
#print axioms PrimePeriods.ordinary_approximation
#print axioms PrimePeriods.theorem1
#print axioms PrimePeriods.Syntax.prim_table
#print axioms PrimePeriods.Syntax.approximation
#print axioms PrimePeriods.ordinary_enumeration
#print axioms PrimePeriods.ordinary_complete
#print axioms PrimePeriods.algebraic_mem
#print axioms PrimePeriods.arctan_volume
#print axioms PrimePeriods.pi_mem
#print axioms PrimePeriods.ordinary_transcendental_iff
#print axioms PrimePeriods.ordinary_transcendental
#print axioms PrimePeriods.volume_to_list
#print axioms PrimePeriods.list_to_unrestricted
#print axioms PrimePeriods.list_separation
#print axioms PrimePeriods.list_completeness
