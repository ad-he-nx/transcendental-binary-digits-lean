module

public import CoordinateForms

@[expose] public section

/-!
The real chart presentation of naive exponential periods, following
Commelin, Habegger and Huber, Lemma 5.7(3). A chart parametrizes a
relatively open dense part of a closed real semialgebraic set. It gives
the orientation. Forms are finite sums of regular rational coefficients
times coordinate wedges. The pullback uses actual derivative minors.
We work with absolutely convergent integrals. Finite decompositions into
oriented charts are combined by the rational span.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Charted
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Filter Rearrange CubeForms
open scoped Classical ENNReal
variable {d n : ℕ}

abbrev PolynomialData (n : ℕ) := MvPolynomial (Fin n) (algebraicClosure ℚ ℝ)

def ev (x : Point n) (p : PolynomialData n) :=
  MvPolynomial.eval₂ (algebraMap (algebraicClosure ℚ ℝ) ℝ) x p

def RationalOn (G : Set (Point n)) (f : Point n → ℝ) : Prop :=
  ∃ p q : PolynomialData n, ∀ x ∈ G, ev x q ≠ 0 ∧ f x = ev x p / ev x q

lemma of_polynomial {G : Set (Point n)} {f : Point n → ℝ}
    (p : PolynomialData n) (h : ∀ x, f x = ev x p) : RationalOn G f :=
  ⟨p,1,fun x _ => by simp [h,ev]⟩

lemma constant_one (G : Set (Point n)) : RationalOn G (fun _ => 1) :=
  of_polynomial 1 (by simp [ev])

lemma of_phase {b : Point n → ℝ} (hb : Regular.Phase b) (G : Set (Point n)) :
    RationalOn G b := by
  rcases hb with rfl|⟨i,rfl⟩
  · exact of_polynomial 0 (by simp [ev])
  · exact of_polynomial (MvPolynomial.X i) (by simp [ev])

lemma translate (G : Set (Point n)) (i : Fin n) (H : ℕ) :
    RationalOn G (fun x => x i - H) := by
  apply of_polynomial (MvPolynomial.X i + MvPolynomial.C (-(H:algebraicClosure ℚ ℝ)))
  simp [ev,sub_eq_add_neg]

/-- A summand r(z) dz_{k 1} ∧ ⋯ ∧ dz_{k d}. -/
structure Wedge (d n : ℕ) where
  coeff : SAMap (Point n) ℝ
  k : Fin d → Fin n

abbrev Form (d n : ℕ) := List (Wedge d n)

def pullback (p : Chart d n) (ω : Form d n) (x : Point d) :=
  (ω.map (fun v => v.coeff (p.param x) * p.minor v.k x)).sum

lemma sa_pullback (p : Chart d n) (ω : Form d n) : SA ∅ (pullback p ω) := by
  induction ω with
  | nil => change SA ∅ (fun _ : Point d => (0:ℝ)); sadef
  | cons v ω ih =>
    change SA ∅ (fun x => v.coeff (p.param x) * p.minor v.k x + pullback p ω x)
    exact SA.add (SA.mul (v.coeff.sa.comp p.param.sa) (p.sa_minor v.k)) ih

structure Datum (d n : ℕ) where
  p : Chart d n
  first : Form d n
  second : Form d n
  a : SAMap (Point n) ℝ
  b : SAMap (Point n) ℝ
  firstRegular : ∀ v ∈ first, RationalOn p.G v.coeff
  secondRegular : ∀ v ∈ second, RationalOn p.G v.coeff
  realRegular : RationalOn p.G a
  imagRegular : RationalOn p.G b
  proper : IsProperMap (fun x : p.G => a x.val)
  strip : ∃ H B : ℕ, ∀ x ∈ p.G, -(H:ℝ) ≤ a x ∧ |b x| ≤ B

def Datum.coordinates (q : Datum d n) : AffineExp.Data d :=
  ⟨q.p.U,q.p.saU,⟨_,sa_pullback q.p q.first⟩,⟨_,sa_pullback q.p q.second⟩,
    ⟨fun x => q.a (q.p.param x),by sadef⟩,⟨fun x => q.b (q.p.param x),by sadef⟩⟩

def Generators : Set ℝ :=
  {y | ∃ d n : ℕ, ∃ q : Datum d n,
    IntegrableOn q.coordinates.integrand q.p.U ∧ q.coordinates.value = y}

def Naive : Submodule ℚ ℝ := Submodule.span ℚ Generators

theorem naive_le : Naive ≤ AffineExp.Periods .bounded := by
  apply Submodule.span_le.mpr
  rintro y ⟨d,n,q,hi,rfl⟩
  obtain ⟨H,B,h⟩ := q.strip
  exact Submodule.subset_span (show q.coordinates.value ∈ AffineExp.Generators .bounded from
    ⟨d,q.coordinates,⟨hi,fun _ => ⟨B,fun _ hx => (h _ (q.p.maps hx)).2⟩⟩,rfl⟩)

def volumeForm (n : ℕ) : Form n n := [⟨⟨fun _ => 1,by sadef⟩,id⟩]

lemma volume_regular (G : Set (Point n)) (v : Wedge n n) (hv : v ∈ volumeForm n) :
    RationalOn G v.coeff := by
  obtain rfl := List.mem_singleton.mp hv
  exact constant_one G

open Regular in
theorem proper_le : ProperPeriods ≤ Naive := by
  apply Submodule.span_le.mpr
  rintro y ⟨d,G,i,H,B,b,imag,hs,hc,hr,hb,hp,ht,hi,rfl⟩
  let p := Chart.straight hs hc hr
  let q : Datum d d := {
    p := p
    first := if imag then [] else volumeForm d
    second := if imag then volumeForm d else []
    a := ⟨fun x => x i - H,by sadef⟩
    b := ⟨b,hb.sa⟩
    firstRegular := by split <;> first | exact volume_regular G | simp
    secondRegular := by split <;> first | exact volume_regular G | simp
    realRegular := translate G i H
    imagRegular := of_phase hb G
    proper := hp
    strip := ⟨H,B,fun x hx => ⟨by
      change -(H:ℝ) ≤ x i - H
      linarith [(ht x hx).1],(ht x hx).2⟩⟩ }
  let D := q.coordinates
  have he : G =ᵐ[volume] p.U := by
    have hh := Regular.boundary hs
    rwa [hc.closure_eq] at hh
  have hw (x : Point d) (hx : x ∈ p.U) : pullback p (volumeForm d) x = 1 := by
    simp [volumeForm,pullback,p,Chart.straight_minor hs hc hr hx]
  have hu (x : Point d) (hx : x ∈ p.U) : D.u x = if imag then 0 else 1 := by
    change pullback p (if imag then [] else volumeForm d) x = _
    split
    · rfl
    · exact hw _ hx
  have hv (x : Point d) (hx : x ∈ p.U) : D.v x = if imag then 1 else 0 := by
    change pullback p (if imag then volumeForm d else []) x = _
    split
    · exact hw _ hx
    · rfl
  have ha (x : Point d) : - D.a x = H-x i := neg_sub ..
  have hh (x : Point d) : D.b x = b x := rfl
  have hn (x : Point d) (hx : x ∈ p.U) : ‖D.amplitude x‖ = 1 := by
    simp only [AffineExp.Data.amplitude,hu _ hx,hv _ hx]
    split <;> simp
  have hD : IntegrableOn D.integrand p.U := by
    rw [IntegrableOn,Measure.restrict_congr_set he] at hi
    apply hi.mono' D.meas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem p.openU.measurableSet] with x hx
    rw [D.norm_eq,hn _ hx,ha,one_mul]
  have re : (∫ x in p.U, (D.integrand x).re) =
      (if imag then (-1:ℝ) else 1) * ∫ x in G, Real.exp (H-x i) * osc imag (b x) := by
    rw [← integral_const_mul]
    rw [setIntegral_congr_set (f := fun x => (if imag then (-1:ℝ) else 1) *
      (Real.exp (H-x i) * osc imag (b x))) he]
    apply setIntegral_congr_fun p.openU.measurableSet
    intro x hx
    simp only [D.re_eq,ha,hh,hu _ hx,hv _ hx]
    cases imag <;> simp
  have heq : D.value = ∫ x in p.U, (D.integrand x).re := (integral_re hD).symm
  have mem : D.value ∈ Naive := Submodule.subset_span
    (show D.value ∈ Generators from ⟨d,d,q,hD,rfl⟩)
  rw [heq,re] at mem
  cases imag
  · simpa using mem
  · simpa using Naive.neg_mem mem

theorem naive_eq : Naive = Regular.ProperPeriods :=
  le_antisymm (Regular.proper_eq ▸ naive_le) proper_le

theorem naive_iff (x : ℝ) : x ∈ Naive ↔ ListPeriod .bounded x := by
  rw [naive_eq,Regular.proper_iff]

end PrimePeriods.Charted
#print axioms PrimePeriods.Charted.naive_eq
#print axioms PrimePeriods.Charted.naive_iff
