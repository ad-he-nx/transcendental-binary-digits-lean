module

public import GraphRefinement
public import OAI.NumberTheory.Transcendence.Geo.SA.Points

@[expose] public section

/-!
# Complex differential forms on real coordinates

A wedge of d differentials of linear forms over the algebraic numbers
includes the forms dZ_j = dx_j + i dy_j of paired complex coordinates.
The pullback is defined by a complex determinant. Multilinearity converts
it to ordinary real derivative minors with algebraic multipliers.
-/

set_option autoImplicit false
noncomputable section
namespace PrimePeriods.UP.CHH
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Charted Local
open scoped Classical
variable {d n m : ℕ}

lemma sa_ev (p : PolynomialData n) : SA ∅ (fun x : Point n => ev x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [ev,MvPolynomial.eval₂_C]
    change SA ∅ (fun _ : Point n => (a:ℝ))
    sadef
  | add p q hp hq =>
    simpa only [ev,MvPolynomial.eval₂_add] using SA.add hp hq
  | mul_X p i hp =>
    have hh : SA ∅ (fun x : Point n => x i) := by sadef
    simpa only [ev,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X] using SA.mul hp hh

lemma sa_extend {G : Set (Point n)} {f : Point n → ℝ} (h : RationalOn G f) :
    ∃ a : SAMap (Point n) ℝ, RationalOn G a ∧ EqOn a f G := by
  obtain ⟨p,q,h⟩ := h
  let P : SAMap (Point n) ℝ := ⟨_,sa_ev p⟩
  let Q : SAMap (Point n) ℝ := ⟨_,sa_ev q⟩
  exact ⟨⟨fun x => P x / Q x,by sadef⟩,⟨p,q,fun x hx => ⟨(h x hx).1,rfl⟩⟩,
    fun x hx => (h x hx).2.symm⟩

lemma neg_regular {G : Set (Point n)} {f : Point n → ℝ} (h : RationalOn G f) :
    RationalOn G (fun x => -f x) := by
  obtain ⟨p,q,h⟩ := h
  refine ⟨-p,q,fun x hx => ⟨(h x hx).1,?_⟩⟩
  change -f x = _
  rw [(h x hx).2,← neg_div]
  simp [ev]

abbrev K := algebraicClosure ℚ ℂ
abbrev Rows (d n : ℕ) := Fin d → Fin n → K

def detC (A : Rows d n) (D : Fin n → Fin d → ℝ) : ℂ :=
  (Matrix.of fun i j => ∑ k, (A i k : ℂ) * (D k j : ℂ)).det

def minorR (k : Fin d → Fin n) (D : Fin n → Fin d → ℝ) : ℝ :=
  (Matrix.of fun i j => D (k i) j).det

def weight (A : Rows d n) (k : Fin d → Fin n) : K := ∏ i, A i (k i)

theorem expand_det (A : Rows d n) (D : Fin n → Fin d → ℝ) :
    detC A D = ∑ k : Fin d → Fin n, (weight A k:ℂ) * (minorR k D:ℂ) := by
  let u (k : Fin n) (j : Fin d) : ℂ := D k j
  let F := (Matrix.detRowAlternating (R := ℂ) (n := Fin d)).toMultilinearMap
  have he : detC A D = F (fun i => ∑ k, (A i k:ℂ) • u k) := by
    unfold detC
    change F _ = _
    congr 1
    ext i j : 2
    simp [Finset.sum_apply,u]
  rw [he,F.map_sum (α := fun _ => Fin n) (fun i k => (A i k:ℂ) • u k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [F.map_smul_univ (fun i => (A i (k i):ℂ)) (fun i => u (k i)), smul_eq_mul]
  have hw : (weight A k:ℂ) = ∏ i, (A i (k i):ℂ) :=
    map_prod (algebraMap K ℂ) _ _
  rw [hw]
  exact congrArg (fun t : ℂ => (∏ i, (A i (k i):ℂ)) * t)
    (Complex.ofRealHom.map_det (Matrix.of fun i j => D (k i) j)).symm

def coordinateRows (k : Fin d → Fin n) : Rows d n :=
  fun i j => if k i = j then 1 else 0

lemma coordinate_det (k : Fin d → Fin n) (D : Fin n → Fin d → ℝ) :
    detC (coordinateRows k) D = (minorR k D:ℂ) := by
  refine Eq.trans ?_ (Complex.ofRealHom.map_det (Matrix.of fun i j => D (k i) j)).symm
  unfold detC
  congr 1
  ext i j
  simp [coordinateRows,apply_ite ((↑) : K → ℂ),ite_mul]

structure ComplexWedge (d n : ℕ) where
  coeff : Point n → ℂ
  rows : Rows d n

abbrev ComplexForm (d n : ℕ) := List (ComplexWedge d n)

def pullC (ω : ComplexForm d n) (z : Point n) (D : Fin n → Fin d → ℝ) : ℂ :=
  (ω.map fun v => v.coeff z * detC v.rows D).sum

def pullR (ω : Form d n) (z : Point n) (D : Fin n → Fin d → ℝ) : ℝ :=
  (ω.map fun v => v.coeff z * minorR v.k D).sum

lemma pullR_chart (q : Chart d n) (ω : Form d n) (x : Point d) :
    pullR ω (q.param x) (fun i j => q.deriv i j x) = pullback q ω x := rfl

/-- This predicate expresses agreement on all real tangent matrices,
independently of any chosen parametrization or integral. -/
def Represents (G : Set (Point n)) (ω : ComplexForm d n) (u v : Form d n) : Prop :=
  ∀ z ∈ G, ∀ D, pullC ω z D = (pullR u z D:ℂ) + Complex.I * (pullR v z D:ℂ)

def regularForm (G : Set (Point n)) (u : Form d n) : Prop :=
  ∀ a ∈ u, RationalOn G a.coeff

lemma Represents.add {G : Set (Point n)} {ω η : ComplexForm d n} {u v s t : Form d n}
    (h : Represents G ω u v) (g : Represents G η s t) :
    Represents G (ω ++ η) (u ++ s) (v ++ t) := by
  intro z hz D
  have he := h z hz D
  have hg := g z hz D
  simp only [pullC,pullR,List.map_append,List.sum_append,Complex.ofReal_add] at *
  rw [he,hg]
  ring

lemma regular_append {G : Set (Point n)} {u v : Form d n}
    (hu : regularForm G u) (hv : regularForm G v) :
    regularForm G (u ++ v) := by
  intro w hw
  exact (List.mem_append.mp hw).elim (hu w) (hv w)

end PrimePeriods.UP.CHH
#print axioms PrimePeriods.UP.CHH.expand_det
