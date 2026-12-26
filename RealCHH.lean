module

public import PeriodClasses

@[expose] public section

/-!
Comparison with the stratified real presentation of naive exponential periods
(Commelin, Habegger and Huber, arXiv:2007.08280v4, Definition 0.2 and
Lemma 5.7). One closed semialgebraic set carries the form, the complex
exponent and a finite oriented parametrization of its top-dimensional part.

The parametrization is geometric input. This file does not develop abstract
integration on pseudo-oriented varieties, the realification of a complex
algebraic variety or the existence of a cell decomposition of an arbitrary
uncharted semialgebraic set. No convergence or period membership is part of
the input. The first comparison is for rational spans. The final theorem
`values_iff` removes the span by constructing one presentation for each pair
of real periods. The stronger `linear_iff` exhibits a linear exponent and a
single coordinate wedge with a complex linear coefficient.
-/

set_option autoImplicit false
noncomputable section
namespace PrimePeriods.UP.CHH

open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Charted
open scoped Classical ComplexConjugate

variable {d n m : ℕ}

/-- The phase in the integrand is positive, so the CHH exponent has
negative imaginary part. -/
def exponent (a b : Point n → ℝ) (x : Point n) : ℂ :=
  (a x : ℂ) - Complex.I * (b x : ℂ)

@[simp] theorem exponent_re (a b : Point n → ℝ) (x : Point n) :
    (exponent a b x).re = a x := by simp [exponent]

@[simp] theorem exponent_im (a b : Point n → ℝ) (x : Point n) :
    (exponent a b x).im = -b x := by simp [exponent]

/-- Compactness over a bounded phase reduces properness to the real part.
Neither an ambient bound on the real part nor boundedness of the domain
is used in this equivalence. -/
theorem proper_iff {G : Set (Point n)} {a b : Point n → ℝ}
    (ha : ContinuousOn a G) (hb : ContinuousOn b G)
    {B : ℝ} (hB : ∀ x ∈ G, |b x| ≤ B) :
    IsProperMap (fun x : G => exponent a b x.val) ↔
      IsProperMap (fun x : G => a x.val) := by
  have ca : Continuous (fun x : G => a x.val) :=
    continuousOn_iff_continuous_domRestrict.mp ha
  have cb : Continuous (fun x : G => b x.val) :=
    continuousOn_iff_continuous_domRestrict.mp hb
  have cf : Continuous (fun x : G => exponent a b x.val) :=
    (Complex.continuous_ofReal.comp ca).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp cb))
  constructor
  · intro h
    refine isProperMap_iff_isCompact_preimage.mpr ⟨ca, ?_⟩
    intro K hK
    let box : Set (ℝ × ℝ) := K ×ˢ Icc (-B) B
    let phase : ℝ × ℝ → ℂ := fun z => (z.1 : ℂ) - Complex.I * (z.2 : ℂ)
    have hc : IsCompact (phase '' box) :=
      (hK.prod isCompact_Icc).image (by unfold phase; fun_prop)
    apply (h.isCompact_preimage hc).of_isClosed_subset (hK.isClosed.preimage ca)
    intro x hx
    exact ⟨(a x.val, b x.val), ⟨hx, abs_le.mp (hB _ x.property)⟩, rfl⟩
  · intro h
    refine isProperMap_iff_isCompact_preimage.mpr ⟨cf, ?_⟩
    intro K hK
    apply (h.isCompact_preimage (hK.image Complex.continuous_re)).of_isClosed_subset
      (hK.isClosed.preimage cf)
    intro x hx
    exact ⟨exponent a b x.val, hx, exponent_re ..⟩

/-- A parametrized piece, without a chosen closed support. -/
structure Patch (d n : ℕ) where
  U : Set (Point d)
  saU : SA ∅ (fun x => x ∈ U)
  openU : IsOpen U
  param : SAMap (Point d) (Point n)
  smooth : ContDiffOn ℝ 1 param U
  embedding : Topology.IsEmbedding (fun x : U => param x.val)
  regular : ∀ x ∈ U, Function.Injective (fderiv ℝ param x)

def Patch.image (p : Patch d n) := p.param '' p.U

lemma Patch.sa_image (p : Patch d n) : SA ∅ (fun x => x ∈ p.image) := by
  let D : SAMap (Point d) Prop := ⟨_, p.saU⟩
  change SA ∅ (fun y => ∃ x : Point d, D x ∧ p.param x = y)
  sadef

/-- The semialgebraic dimension test for a remainder of dimension less
than d. No projection onto d coordinate axes contains an open set. -/
def LowerDim (d : ℕ) (S : Set (Point n)) : Prop :=
  ∀ k : Fin d → Fin n, interior ((fun y : Point n => fun j => y (k j)) '' S) = ∅

/-- One oriented real presentation. The open pieces are disjoint and
the complement of their joint closure has lower dimension. The boundaries
of the pieces themselves are omitted from integration. The Boolean sign
compares the specified orientation to the parametrization on each piece. -/
structure Integral (d n m : ℕ) where
  G : Set (Point n)
  saG : SA ∅ (fun x => x ∈ G)
  closedG : IsClosed G
  patch : Fin m → Patch d n
  relative : ∀ i, ∃ V : Set (Point n), IsOpen V ∧ (patch i).image = V ∩ G
  disjoint : Pairwise (fun i j => Disjoint (patch i).image (patch j).image)
  remainder : LowerDim d (G \ closure (⋃ i, (patch i).image))
  reversed : Fin m → Bool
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

namespace Integral

variable (q : Integral d n m)

/-- The closed support of a single chart lies in the original set. -/
lemma support_subset (i : Fin m) : closure (q.patch i).image ⊆ q.G := by
  obtain ⟨V, _, hV⟩ := q.relative i
  exact closure_minimal (hV.symm ▸ inter_subset_right) q.closedG

/-- The local closed set is obtained by taking the closure of the image
of the patch. Semialgebraicity and relative openness are preserved. -/
def chart (i : Fin m) : Chart d n where
  U := (q.patch i).U
  saU := (q.patch i).saU
  openU := (q.patch i).openU
  G := closure (q.patch i).image
  saG := Regular.sa_closure (q.patch i).sa_image
  closedG := isClosed_closure
  param := (q.patch i).param
  smooth := (q.patch i).smooth
  embedding := (q.patch i).embedding
  regular := (q.patch i).regular
  dense := rfl
  relative := by
    obtain ⟨V, h, hV⟩ := q.relative i
    refine ⟨V, h, ?_⟩
    change (q.patch i).image = V ∩ closure (q.patch i).image
    exact Subset.antisymm (subset_inter (hV.symm ▸ inter_subset_left) subset_closure)
      ((inter_subset_inter_right V (q.support_subset i)).trans hV.ge)

lemma bounds : ∃ H B : ℕ, ∀ x ∈ q.G, -(H:ℝ) ≤ q.a x ∧ |q.b x| ≤ B := by
  obtain ⟨r,s,h⟩ := q.strip
  obtain ⟨H,hH⟩ := exists_nat_gt (-r)
  obtain ⟨B,hB⟩ := exists_nat_gt s
  refine ⟨H, B, fun x hx => ?_⟩
  have hh := h x hx
  simp only [exponent_re, exponent_im, abs_neg] at hh
  exact ⟨(neg_lt.mp hH).le.trans hh.1.le, hh.2.le.trans hB.le⟩

theorem proper_real : IsProperMap (fun x : q.G => q.a x.val) := by
  obtain ⟨_, B, h⟩ := q.bounds
  exact (proper_iff q.realRegular.cont q.imagRegular.cont
    (B := B) (fun x hx => (h x hx).2)).mp q.proper

theorem proper_chart (i : Fin m) : IsProperMap (fun x : (q.chart i).G => q.a x.val) :=
  q.proper_real.comp (Topology.IsClosedEmbedding.inclusion (q.support_subset i)
    (isClosed_closure.preimage continuous_subtype_val)).isProperMap

lemma restrict_regular {H G : Set (Point n)} {f : Point n → ℝ}
    (hf : RationalOn G f) (h : H ⊆ G) : RationalOn H f := by
  obtain ⟨p,r,hr⟩ := hf
  exact ⟨p,r,fun x hx => hr x (h hx)⟩

/-- Restrict all coefficients to the individual support. -/
def datum (i : Fin m) : Datum d n where
  p := q.chart i
  first := q.first
  second := q.second
  a := q.a
  b := q.b
  firstRegular := fun v hv => restrict_regular (q.firstRegular v hv) (q.support_subset i)
  secondRegular := fun v hv => restrict_regular (q.secondRegular v hv) (q.support_subset i)
  realRegular := restrict_regular q.realRegular (q.support_subset i)
  imagRegular := restrict_regular q.imagRegular (q.support_subset i)
  proper := q.proper_chart i
  strip := by
    obtain ⟨H,B,h⟩ := q.bounds
    exact ⟨H,B,fun x hx => h x (q.support_subset i hx)⟩

/-- Coordinate pullbacks include the signed minors of the derivative of
the parametrization (see Charted.pullback and Chart.minor). -/
def integrand (i : Fin m) (x : Point d) : ℂ :=
  ((pullback (q.chart i) q.first x : ℂ) +
    Complex.I * (pullback (q.chart i) q.second x : ℂ)) *
    Complex.exp (-exponent q.a q.b ((q.patch i).param x))

def localValue (i : Fin m) : ℂ := ∫ x in (q.patch i).U, q.integrand i x

def value : ℂ := ∑ i, if q.reversed i then -q.localValue i else q.localValue i

lemma integrand_eq (i : Fin m) : q.integrand i = (q.datum i).coordinates.integrand := by
  funext x
  unfold integrand exponent
  rw [sub_eq_add_neg, neg_add, neg_neg]
  rfl

theorem convergence (i : Fin m) : IntegrableOn (q.integrand i) (q.patch i).U := by
  rw [q.integrand_eq]
  exact Charted.convergence (q.datum i)

end Integral

/-- Complex value of one chart with its parametrization orientation. -/
def chartValue (p : Datum d n) : ℂ := ∫ x in p.p.U, p.coordinates.integrand x

theorem Integral.localValue_eq (q : Integral d n m) (i : Fin m) :
    q.localValue i = chartValue (q.datum i) := by
  unfold Integral.localValue
  rw [q.integrand_eq]
  rfl

/-- An isolated chart is already a presentation with one piece. -/
def single (p : Datum d n) : Integral d n 1 where
  G := p.p.G
  saG := p.p.saG
  closedG := p.p.closedG
  patch := fun _ =>
    ⟨p.p.U, p.p.saU, p.p.openU, p.p.param, p.p.smooth, p.p.embedding, p.p.regular⟩
  relative := fun _ => p.p.relative
  disjoint := fun _ _ h => (h (Subsingleton.elim _ _)).elim
  remainder := by
    intro k
    simp [Patch.image, p.p.dense, iUnion_const]
  reversed := fun _ => false
  first := p.first
  second := p.second
  a := p.a
  b := p.b
  firstRegular := p.firstRegular
  secondRegular := p.secondRegular
  realRegular := p.realRegular
  imagRegular := p.imagRegular
  proper := by
    obtain ⟨_,B,h⟩ := p.strip
    exact (proper_iff p.realRegular.cont p.imagRegular.cont (B := B)
      (fun x hx => (h x hx).2)).mpr p.proper
  strip := by
    obtain ⟨H,B,h⟩ := p.strip
    refine ⟨-(H:ℝ)-1,(B:ℝ)+1,fun x hx => ?_⟩
    simp only [exponent_re, exponent_im, abs_neg]
    exact ⟨lt_of_lt_of_le (sub_lt_self _ one_pos) (h x hx).1,
      lt_of_le_of_lt (h x hx).2 (lt_add_one _)⟩

@[simp] theorem single_value (p : Datum d n) : (single p).value = chartValue p := by
  rw [Integral.value, Fin.sum_univ_one]
  change (single p).localValue 0 = _
  rw [Integral.localValue_eq]
  rfl

/-- Negating the coefficient of each coordinate wedge preserves regularity. -/
def negateScalar (f : SAMap (Point n) ℝ) : SAMap (Point n) ℝ :=
  ⟨fun x => -f x, by sadef⟩

lemma regular_neg {G : Set (Point n)} {f : SAMap (Point n) ℝ}
    (h : RationalOn G f) : RationalOn G (negateScalar f) := by
  obtain ⟨p,q,hpq⟩ := h
  refine ⟨-p,q,fun x hx => ⟨(hpq x hx).1,?_⟩⟩
  change -f x = _
  rw [(hpq x hx).2]
  simp [ev,neg_div]

def negateForm (ω : Form d n) : Form d n :=
  ω.map fun v => ⟨negateScalar v.coeff, v.k⟩

lemma regular_negateForm {G : Set (Point n)} {ω : Form d n}
    (h : ∀ v ∈ ω, RationalOn G v.coeff) :
    ∀ v ∈ negateForm ω, RationalOn G v.coeff := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  exact regular_neg (h w hw)

lemma pullback_negateForm (p : Chart d n) (ω : Form d n) (x : Point d) :
    pullback p (negateForm ω) x = -pullback p ω x := by
  induction ω with
  | nil => simp [negateForm,pullback]
  | cons v ω ih =>
    change -(v.coeff (p.param x)) * p.minor v.k x + pullback p (negateForm ω) x =
      -(v.coeff (p.param x) * p.minor v.k x + pullback p ω x)
    rw [ih, neg_mul, neg_add]

/-- Rotate the form by i without changing the domain or the exponent. -/
def rotate (p : Datum d n) : Datum d n :=
  { p with
    first := negateForm p.second
    second := p.first
    firstRegular := regular_negateForm p.secondRegular
    secondRegular := p.firstRegular }

theorem chartValue_rotate (p : Datum d n) :
    chartValue (rotate p) = Complex.I * chartValue p := by
  unfold chartValue
  rw [← integral_const_mul]
  change (∫ x in p.p.U, (rotate p).coordinates.integrand x) = _
  apply setIntegral_congr_fun p.p.openU.measurableSet
  intro x _
  simp only [AffineExp.Data.integrand]
  rw [← mul_assoc]
  congr 1
  change (pullback p.p (negateForm p.second) x : ℂ) +
      Complex.I * (pullback p.p p.first x : ℂ) =
    Complex.I * ((pullback p.p p.first x : ℂ) + Complex.I * (pullback p.p p.second x : ℂ))
  rw [pullback_negateForm, Complex.ofReal_neg, mul_add, ← mul_assoc, Complex.I_mul_I,
    neg_one_mul, add_comm]

/-- Conjugate the form and change the sign of the phase. -/
def conjugate (p : Datum d n) : Datum d n :=
  { p with
    second := negateForm p.second
    secondRegular := regular_negateForm p.secondRegular
    b := negateScalar p.b
    imagRegular := regular_neg p.imagRegular
    strip := by
      obtain ⟨H,B,h⟩ := p.strip
      refine ⟨H,B,fun x hx => ⟨(h x hx).1, ?_⟩⟩
      change |-p.b x| ≤ _
      rw [abs_neg]; exact (h x hx).2 }

theorem chartValue_conjugate (p : Datum d n) :
    chartValue (conjugate p) = conj (chartValue p) := by
  unfold chartValue
  rw [← integral_conj]
  change (∫ x in p.p.U, (conjugate p).coordinates.integrand x) = _
  apply setIntegral_congr_fun p.p.openU.measurableSet
  intro x _
  simp only [AffineExp.Data.integrand]
  rw [map_mul, ← Complex.exp_conj]
  congr 1
  · change (pullback p.p p.first x : ℂ) + Complex.I * (pullback p.p (negateForm p.second) x : ℂ) =
      conj ((pullback p.p p.first x : ℂ) + Complex.I * (pullback p.p p.second x : ℂ))
    simp [pullback_negateForm]
  · change Complex.exp (-(p.a (p.p.param x) : ℂ) + Complex.I * ((-p.b (p.p.param x) : ℝ) : ℂ)) =
      Complex.exp (conj (-(p.a (p.p.param x) : ℂ) + Complex.I * (p.b (p.p.param x) : ℂ)))
    simp

/-- The real part is a generator of the bounded chart class. -/
theorem chartValue_re (p : Datum d n) : (chartValue p).re ∈ PeriodClass .bounded :=
  Submodule.subset_span (show _ ∈ {y | ∃ d n, ∃ p : Datum d n, p.coordinates.value = y}
    from ⟨d,n,p,rfl⟩)

/-- The imaginary component follows by rotating the form on the same chart. -/
theorem chartValue_im (p : Datum d n) : (chartValue p).im ∈ PeriodClass .bounded := by
  have h := chartValue_re (rotate p)
  rw [chartValue_rotate, Complex.I_mul_re] at h
  exact (PeriodClass .bounded).neg_mem_iff.mp h

theorem Integral.parts (q : Integral d n m) :
    q.value.re ∈ PeriodClass .bounded ∧ q.value.im ∈ PeriodClass .bounded := by
  unfold Integral.value
  rw [Complex.re_sum, Complex.im_sum]
  constructor
  · apply Submodule.sum_mem
    intro i _
    rw [q.localValue_eq]
    split
    · rw [Complex.neg_re]
      exact (PeriodClass .bounded).neg_mem (chartValue_re _)
    · exact chartValue_re _
  · apply Submodule.sum_mem
    intro i _
    rw [q.localValue_eq]
    split
    · rw [Complex.neg_im]
      exact (PeriodClass .bounded).neg_mem (chartValue_im _)
    · exact chartValue_im _

/-- Complex integrals before taking linear combinations. -/
def Values : Set ℂ := {z | ∃ d n m, ∃ q : Integral d n m, q.value = z}

/-- The complex rational span of the stratified real presentations. -/
def Periods : Submodule ℚ ℂ := Submodule.span ℚ Values

theorem chartValue_mem (p : Datum d n) : chartValue p ∈ Periods :=
  Submodule.subset_span (show _ ∈ Values from ⟨d,n,1,single p,single_value p⟩)

theorem parts_of_mem {z : ℂ} (h : z ∈ Periods) :
    z.re ∈ PeriodClass .bounded ∧ z.im ∈ PeriodClass .bounded := by
  unfold Periods at h
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨d,n,m,q,rfl⟩ := hz
    exact q.parts
  | zero => simp
  | add z w _ _ hz hw =>
    rw [Complex.add_re, Complex.add_im]
    exact ⟨Submodule.add_mem _ hz.1 hw.1, Submodule.add_mem _ hz.2 hw.2⟩
  | smul a z _ hz =>
    rw [Complex.smul_re, Complex.smul_im]
    exact ⟨Submodule.smul_mem _ a hz.1, Submodule.smul_mem _ a hz.2⟩

lemma half_add_conj (z : ℂ) : ((1/2 : ℚ) • (z + conj z)) = (z.re : ℂ) := by
  apply Complex.ext <;> simp [Rat.smul_def]
  ring

lemma half_add_rotate (z : ℂ) :
    ((1/2 : ℚ) • (Complex.I * z + Complex.I * conj z)) = (z.re : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [Rat.smul_def]
  ring

/-- Extract a real chart value twice, once on each complex coordinate
axis. Conjugation and rotation are explicit changes to rational forms. -/
theorem lift_chart (p : Datum d n) :
    (p.coordinates.value : ℂ) ∈ Periods ∧ (p.coordinates.value : ℂ) * Complex.I ∈ Periods := by
  change ((chartValue p).re : ℂ) ∈ Periods ∧ ((chartValue p).re : ℂ) * Complex.I ∈ Periods
  have h₁ := chartValue_mem p
  have h₂ := chartValue_mem (conjugate p)
  rw [chartValue_conjugate] at h₂
  have h₃ := chartValue_mem (rotate p)
  rw [chartValue_rotate] at h₃
  have h₄ := chartValue_mem (rotate (conjugate p))
  rw [chartValue_rotate,chartValue_conjugate] at h₄
  constructor
  · rw [← half_add_conj]
    exact Periods.smul_mem _ (Periods.add_mem h₁ h₂)
  · rw [← half_add_rotate]
    exact Periods.smul_mem _ (Periods.add_mem h₃ h₄)

theorem lift_real {x : ℝ} (h : x ∈ PeriodClass .bounded) :
    (x : ℂ) ∈ Periods ∧ (x : ℂ) * Complex.I ∈ Periods := by
  change x ∈ Charted.Unconditional at h
  unfold Charted.Unconditional at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d,n,p,rfl⟩ := hx
    exact lift_chart p
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Complex.ofReal_add, add_mul]
    exact ⟨Periods.add_mem hx.1 hy.1, Periods.add_mem hx.2 hy.2⟩
  | smul a x _ hx =>
    have he : (((a • x : ℝ)) : ℂ) = a • (x : ℂ) := by simp [Rat.smul_def]
    rw [he, smul_mul_assoc]
    exact ⟨Periods.smul_mem a hx.1, Periods.smul_mem a hx.2⟩

/-- Exact complex comparison for the rational span of the presentations. -/
theorem periods_iff (z : ℂ) :
    z ∈ Periods ↔ z.re ∈ PeriodClass .bounded ∧ z.im ∈ PeriodClass .bounded := by
  refine ⟨parts_of_mem, fun h => ?_⟩
  have hz := Periods.add_mem (lift_real h.1).1 (lift_real h.2).2
  rwa [Complex.re_add_im] at hz

theorem real_iff (x : ℝ) : (x : ℂ) ∈ Periods ↔ x ∈ PeriodClass .bounded := by
  simp [periods_iff]

/-- At the level of real parts, the span may be taken after projection. -/
theorem real_span_eq :
    Submodule.span ℚ (Complex.re '' Values) = PeriodClass .bounded := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨z,⟨d,n,m,q,rfl⟩,rfl⟩
    exact q.parts.1
  · change Charted.Unconditional ≤ _
    apply Submodule.span_le.mpr
    rintro y ⟨d,n,p,rfl⟩
    exact Submodule.subset_span ⟨chartValue p, ⟨d,n,1,single p,single_value p⟩,rfl⟩

/-! ## Packing the complex linear combinations into a single presentation

The earlier `Charted.naive_eq` gives a rational span of proper affine
generators for each real component. We first turn these into weighted
complex integrals over open sets of a common dimension. The graph
construction stores the two exponent coordinates, the two coefficients
and a distinguishing tag in five more ambient coordinates. Thus neither
the form nor the exponent needs to be defined by cases on the pieces.
-/

open CubeForms
namespace Packing

/-- Auxiliary open domains carrying smooth exponents. The only amplitude
is a Gaussian rational constant. Properness is required on the closure. -/
structure Block (d : ℕ) where
  U : Set (Point d)
  saU : SA ∅ (fun x => x ∈ U)
  openU : IsOpen U
  a : SAMap (Point d) ℝ
  b : SAMap (Point d) ℝ
  da : ContDiff ℝ 1 a
  db : ContDiff ℝ 1 b
  compact : ∀ K : Set ℝ, IsCompact K → IsCompact (closure U ∩ a ⁻¹' K)
  bound : ∃ T : ℝ, ∀ x ∈ closure U, -T ≤ a x ∧ |b x| ≤ T
  u : ℚ
  v : ℚ

namespace Block

variable (p : Block d)

def amplitude : ℂ := (p.u : ℂ) + Complex.I * (p.v : ℂ)

def kernel (x : Point d) : ℂ := Complex.exp (-exponent p.a p.b x)

def value : ℂ := p.amplitude * ∫ x in p.U, p.kernel x

def scale (c : ℚ) : Block d := { p with u := c * p.u, v := c * p.v }

def turn : Block d := { p with u := -p.v, v := p.u }

def mirror : Block d :=
  { p with b := ⟨fun x => -p.b x, by sadef⟩
           db := p.db.neg
           v := -p.v
           bound := by
             obtain ⟨T,h⟩ := p.bound
             refine ⟨T,fun x hx => ⟨(h x hx).1,?_⟩⟩
             change |-p.b x| ≤ _
             rw [abs_neg]
             exact (h x hx).2 }

@[simp] theorem scale_value (c : ℚ) : (p.scale c).value = (c:ℂ) * p.value := by
  change (((c * p.u : ℚ) : ℂ) + Complex.I * ((c * p.v : ℚ) : ℂ)) *
    (∫ x in p.U, p.kernel x) = _
  unfold value amplitude
  push_cast
  ring

@[simp] theorem turn_value : p.turn.value = Complex.I * p.value := by
  change (((-p.v : ℚ) : ℂ) + Complex.I * (p.u : ℂ)) * (∫ x in p.U, p.kernel x) = _
  unfold value amplitude
  rw [← mul_assoc, mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul, Rat.cast_neg,
    add_comm]

@[simp] theorem mirror_value : p.mirror.value = conj p.value := by
  unfold value
  rw [map_mul,← integral_conj]
  congr 1
  · simp [amplitude,mirror]
  · change (∫ x in p.U, p.mirror.kernel x) = _
    apply setIntegral_congr_fun p.openU.measurableSet
    intro x _
    simp [kernel,mirror,exponent,← Complex.exp_conj, sub_eq_add_neg]

lemma smooth_drop : ContDiff ℝ 1 (drop (d := d)) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ => ℝ) i.castSucc

lemma join_cont : Continuous (fun z : Point d × ℝ => join z.2 z.1) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [join_last]
    exact continuous_snd
  · simp only [join, Fin.snoc_castSucc]
    exact (continuous_apply _).comp continuous_fst

def padDomain (U : Set (Point d)) : Set (Point (d+1)) :=
  {x | drop x ∈ U ∧ x (Fin.last d) ∈ Ioo (0:ℝ) 1}

lemma padDomain_closure {U : Set (Point d)} {x : Point (d+1)}
    (hx : x ∈ closure (padDomain U)) :
    drop x ∈ closure U ∧ x (Fin.last d) ∈ Icc (0:ℝ) 1 := by
  have hc : IsClosed (drop ⁻¹' closure U ∩ (fun z : Point (d+1) => z (Fin.last d)) ⁻¹' Icc (0:ℝ) 1) :=
    (isClosed_closure.preimage smooth_drop.continuous).inter
      (isClosed_Icc.preimage (continuous_apply _))
  refine closure_minimal ?_ hc hx
  intro y hy
  exact ⟨subset_closure hy.1, Ioo_subset_Icc_self hy.2⟩

/-- Pad an open domain by a unit interval, preserving properness on its closure. -/
def pad : Block (d+1) where
  U := padDomain p.U
  saU := by
    let V : SAMap (Point d) Prop := ⟨_,p.saU⟩
    change SA ∅ (fun x : Point (d+1) => V (drop x) ∧ 0 < x (Fin.last d) ∧ x (Fin.last d) < 1)
    unfold drop
    sadef
  openU := (p.openU.preimage smooth_drop.continuous).inter
    (isOpen_Ioo.preimage (continuous_apply _))
  a := ⟨fun x => p.a (drop x), by unfold drop; sadef⟩
  b := ⟨fun x => p.b (drop x), by unfold drop; sadef⟩
  da := p.da.comp smooth_drop
  db := p.db.comp smooth_drop
  compact := by
    intro K hK
    apply ((p.compact K hK).prod (isCompact_Icc (a := (0:ℝ)) (b := 1)) |>.image
      join_cont).of_isClosed_subset
      (isClosed_closure.inter (hK.isClosed.preimage (p.da.comp smooth_drop).continuous))
    intro x hx
    obtain ⟨h₁,h₂⟩ := padDomain_closure hx.1
    refine ⟨(drop x, x (Fin.last d)),⟨⟨h₁,hx.2⟩,h₂⟩,?_⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [join,drop]
  bound := by
    obtain ⟨T,h⟩ := p.bound
    exact ⟨T,fun x hx => h _ (padDomain_closure hx).1⟩
  u := p.u
  v := p.v

@[simp] theorem pad_value : p.pad.value = p.value := by
  let e : Point (d+1) ≃ᵐ ℝ × Point d :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last d)
  have he (z : Point (d+1)) : e z = (z (Fin.last d), drop z) := by
    change (z (Fin.last d),fun i => z ((Fin.last d).succAbove i)) = _
    rw [Fin.succAbove_last]
    rfl
  have hm : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last d)
  let D := Ioo (0:ℝ) 1 ×ˢ p.U
  have hD : e ⁻¹' D = p.pad.U := by
    ext x
    simp only [D,mem_preimage,he,mem_prod,pad,padDomain,mem_ofPred_eq,and_comm]
  have h := setIntegral_prod_mul (μ := volume) (ν := volume) (fun _ : ℝ => (1:ℂ))
    p.kernel (Ioo (0:ℝ) 1) p.U
  rw [← Measure.volume_eq_prod,← hm.setIntegral_preimage_emb e.measurableEmbedding _ D,hD] at h
  simp only [he,one_mul,setIntegral_const,Measure.real,Real.volume_Ioo,sub_zero,
    ENNReal.ofReal_one,ENNReal.toReal_one,one_smul] at h
  exact congrArg (p.amplitude * ·) h

end Block

/-- A common parameter dimension can always be arranged by padding. -/
def Packed (z : ℂ) := ∃ d : ℕ, ∃ l : List (Block d), (l.map Block.value).sum = z

namespace Packed

variable {z w : ℂ}

theorem singleton (p : Block d) : Packed p.value := ⟨d,[p],by simp⟩
theorem zero : Packed 0 := ⟨0,[],rfl⟩

lemma up {n : ℕ} (h : d ≤ n) (l : List (Block d)) :
    ∃ t : List (Block n), (t.map Block.value).sum = (l.map Block.value).sum := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨l,rfl⟩
  | succ n _ ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t.map Block.pad,?_⟩
    simpa [List.map_map,Function.comp_def] using ht

theorem add (hz : Packed z) (hw : Packed w) : Packed (z+w) := by
  obtain ⟨d,l,rfl⟩ := hz
  obtain ⟨n,k,rfl⟩ := hw
  obtain ⟨l',hl⟩ := up (le_max_left d n) l
  obtain ⟨k',hk⟩ := up (le_max_right d n) k
  exact ⟨_,l' ++ k',by rw [List.map_append, List.sum_append, hl, hk]⟩

theorem scale (c : ℚ) (hz : Packed z) : Packed ((c:ℂ) * z) := by
  obtain ⟨d,l,rfl⟩ := hz
  refine ⟨d,l.map (fun p => p.scale c),?_⟩
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons,List.sum_cons,Block.scale_value,ih,mul_add]

theorem turn (hz : Packed z) : Packed (Complex.I * z) := by
  obtain ⟨d,l,rfl⟩ := hz
  refine ⟨d,l.map Block.turn,?_⟩
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons,List.sum_cons,Block.turn_value,ih,mul_add]

theorem mirror (hz : Packed z) : Packed (conj z) := by
  obtain ⟨d,l,rfl⟩ := hz
  refine ⟨d,l.map Block.mirror,?_⟩
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons,List.sum_cons,Block.mirror_value,ih,map_add]

theorem re (hz : Packed z) : Packed (z.re : ℂ) := by
  have h := (hz.add hz.mirror).scale (1/2)
  rw [Complex.add_conj,Complex.ofReal_mul] at h
  convert h using 1
  push_cast
  ring

theorem im (hz : Packed z) : Packed (z.im : ℂ) := by
  have h := hz.turn.re.scale (-1)
  simpa using h

end Packed

theorem generator {x : ℝ} (hx : x ∈ Regular.ProperGenerators) : Packed (x : ℂ) := by
  obtain ⟨d,G,i,H,B,b,imag,hs,hc,hr,hphase,hp,ht,hi,rfl⟩ := hx
  let p : Block d := {
    U := interior G
    saU := Regular.sa_interior hs
    openU := isOpen_interior
    a := ⟨fun x => x i - H, by sadef⟩
    b := ⟨b,hphase.sa⟩
    da := (contDiff_apply ℝ (fun _ => ℝ) i).sub contDiff_const
    db := by
      change ContDiff ℝ 1 b
      rcases hphase with rfl | ⟨j,rfl⟩
      · exact contDiff_const
      · exact contDiff_apply ℝ (fun _ => ℝ) j
    compact := by
      intro K hK
      rw [← hr]
      have h := Subtype.isCompact_iff.mp (hp.isCompact_preimage hK)
      convert h using 1
      ext x
      exact ⟨fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩,fun ⟨z,hz,hz'⟩ => hz' ▸ ⟨z.property,hz⟩⟩
    bound := by
      rw [← hr]
      refine ⟨max (H:ℝ) (B:ℝ), fun y hy => ⟨?_,(ht y hy).2.trans (le_max_right ..)⟩⟩
      change _ ≤ y i - (H:ℝ)
      linarith [(ht y hy).1,le_max_left (H:ℝ) (B:ℝ)]
    u := 1
    v := 0 }
  have hh : G =ᵐ[volume] p.U := by
    have h := Regular.boundary hs
    rwa [hc.closure_eq] at h
  have hkernel (y : Point d) :
      p.kernel y = Complex.exp (-(↑(y i - (H:ℝ)) : ℂ) + Complex.I * (b y : ℂ)) := by
    unfold Block.kernel exponent
    rw [sub_eq_add_neg, neg_add, neg_neg]
  have hval : p.value = ∫ y in G, p.kernel y := by
    rw [Block.value, setIntegral_congr_set (f := p.kernel) hh]
    have ha : p.amplitude = 1 := by simp [Block.amplitude,p]
    rw [ha, one_mul]
  have hInt : IntegrableOn p.kernel G := by
    apply hi.mono' _
    · filter_upwards with y
      simp only [hkernel,Complex.norm_exp,Complex.add_re,Complex.neg_re,Complex.ofReal_re,
        Complex.I_mul_re,Complex.ofReal_im,neg_zero,add_zero,neg_sub]
      exact le_rfl
    · have hcont : Continuous p.kernel := by
        have hb := hphase.cont
        simp_rw [funext hkernel]
        fun_prop
      exact hcont.aestronglyMeasurable
  have hv := Packed.singleton p
  rw [hval] at hv
  cases imag
  · have he : (∫ y in G, p.kernel y).re = ∫ y in G, Real.exp (H-y i) * osc false (b y) := by
      calc
        _ = ∫ y in G, (p.kernel y).re := (integral_re hInt).symm
        _ = _ := by simp [hkernel,Complex.exp_re,osc]
    rw [← he]
    exact hv.re
  · have he : (∫ y in G, p.kernel y).im = ∫ y in G, Real.exp (H-y i) * osc true (b y) := by
      calc
        _ = ∫ y in G, (p.kernel y).im := (integral_im hInt).symm
        _ = _ := by simp [hkernel,Complex.exp_im,osc]
    rw [← he]
    exact hv.im

theorem packed_real {x : ℝ} (hx : x ∈ PeriodClass .bounded) : Packed (x : ℂ) := by
  change x ∈ Charted.Unconditional at hx
  rw [Charted.unconditional_eq, Charted.naive_eq] at hx
  unfold Regular.ProperPeriods at hx
  induction hx using Submodule.span_induction with
  | mem _ h => exact generator h
  | zero => simpa using Packed.zero
  | add _ _ _ _ h₁ h₂ =>
    rw [Complex.ofReal_add]
    exact h₁.add h₂
  | smul a _ _ h =>
    rw [Rat.smul_def,Complex.ofReal_mul,Complex.ofReal_ratCast]
    exact h.scale a

theorem packed_pair {z : ℂ} (hre : z.re ∈ PeriodClass .bounded) (him : z.im ∈ PeriodClass .bounded) :
    Packed z := by
  have h := (packed_real hre).add (packed_real him).turn
  rwa [mul_comm Complex.I,Complex.re_add_im] at h

/-- The extra coordinates are the damping, phase, two amplitude coefficients,
and a separate integer for each piece. The first d coordinates remain the
parameters of the integral. -/
def base (z : Point (d+5)) : Point d := fun j => z (Fin.castAdd 5 j)

lemma base_cont : Continuous (base (d := d)) :=
  continuous_pi fun _ => continuous_apply _

def coord (d : ℕ) (j : Fin 5) : SAMap (Point (d+5)) ℝ :=
  ⟨fun z => z (Fin.natAdd d j),by sadef⟩

lemma coord_regular (G : Set (Point (d+5))) (j : Fin 5) : RationalOn G (coord d j) :=
  of_polynomial (MvPolynomial.X (Fin.natAdd d j)) (fun _ => by simp [coord,ev])

lemma coord_cont (j : Fin 5) : Continuous (coord d j) := continuous_apply _

namespace Block

variable (p : Block d) (t : ℕ)

def graph (x : Point d) : Point (d+5) :=
  Fin.append x ![p.a x, p.b x, (p.u : ℝ), (p.v : ℝ), (t : ℝ)]

@[simp] lemma graph_left (x : Point d) (i : Fin d) : p.graph t x (Fin.castAdd 5 i) = x i :=
  Fin.append_left ..

@[simp] lemma base_graph (x : Point d) : base (p.graph t x) = x :=
  funext (p.graph_left t x)

@[simp] lemma graph_extra (x : Point d) (j : Fin 5) :
    coord d j (p.graph t x) = ![p.a x, p.b x, (p.u : ℝ), (p.v : ℝ), (t : ℝ)] j :=
  Fin.append_right ..

lemma graph_sa : SA ∅ (p.graph t) := by
  apply SA.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [graph_left]
    sadef
  · simp only [graph,Fin.append_right]
    fin_cases j <;> simp <;> sadef

lemma graph_smooth : ContDiff ℝ 1 (p.graph t) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [graph_left]
    exact contDiff_apply ℝ (fun _ => ℝ) j
  · simp only [graph,Fin.append_right]
    fin_cases j <;> simp
    · exact p.da
    · exact p.db
    all_goals exact contDiff_const

lemma graph_embedding : Topology.IsClosedEmbedding (p.graph t) :=
  Function.LeftInverse.isClosedEmbedding (p.base_graph t) base_cont (p.graph_smooth t).continuous

lemma graph_derivative (x y : Point d) (i : Fin d) :
    (fderiv ℝ (p.graph t) x) y (Fin.castAdd 5 i) = y i := by
  have hd := ((p.graph_smooth t).differentiable one_ne_zero x).hasFDerivAt
  have hh := (hasFDerivAt_apply (𝕜 := ℝ) (Fin.castAdd 5 i) (p.graph t x)).comp x hd
  simp only [Function.comp_def,graph_left] at hh
  exact DFunLike.congr_fun (hh.unique (hasFDerivAt_apply (𝕜 := ℝ) i x)) y

def patch : Patch d (d+5) where
  U := p.U
  saU := p.saU
  openU := p.openU
  param := ⟨p.graph t,p.graph_sa t⟩
  smooth := (p.graph_smooth t).contDiffOn
  embedding := (p.graph_embedding t).isEmbedding.comp Topology.IsEmbedding.subtypeVal
  regular := by
    intro x _ y z h
    funext j
    rw [← p.graph_derivative t x y j,← p.graph_derivative t x z j]
    change fderiv ℝ (p.graph t) x y = fderiv ℝ (p.graph t) x z at h
    rw [h]

lemma support : closure (p.patch t).image = p.graph t '' closure p.U :=
  (p.graph_embedding t).closure_image_eq p.U

end Block

variable (f : Fin m → Block d)

/-- A finite disjoint union of graphs is a single closed semialgebraic set. -/
def domain : Set (Point (d+5)) := ⋃ i, closure ((f i).patch i.val).image

lemma domain_closed : IsClosed (domain f) := isClosed_iUnion_of_finite fun _ => isClosed_closure

lemma domain_sa : SA ∅ (fun z => z ∈ domain f) := by
  simp only [domain,mem_iUnion]
  exact SA.exists_finite (fun i => Regular.sa_closure ((f i).patch i.val).sa_image)

lemma mem_domain {z : Point (d+5)} :
    z ∈ domain f ↔ ∃ i : Fin m, ∃ x ∈ closure (f i).U, (f i).graph i.val x = z := by
  simp only [domain,mem_iUnion,Block.support,mem_image]

lemma graph_separate {i j : Fin m} {x y : Point d}
    (h : (f i).graph i.val x = (f j).graph j.val y) : i = j := by
  have hh := congrArg (coord d 4) h
  simp only [Block.graph_extra] at hh
  change (i.val : ℝ) = (j.val : ℝ) at hh
  exact Fin.ext (by exact_mod_cast hh)

lemma domain_relative (i : Fin m) :
    ∃ V, IsOpen V ∧ ((f i).patch i.val).image = V ∩ domain f := by
  let V : Set (Point (d+5)) := ⋂ j : Fin m,
    {z | j = i ∨ coord d 4 z ≠ (j.val : ℝ)}
  have hV : IsOpen V := by
    apply isOpen_iInter_of_finite
    intro j
    by_cases h : j = i
    · simp [h]
    · simp only [h, false_or]
      exact isOpen_ne_fun (coord_cont _) continuous_const
  refine ⟨base ⁻¹' (f i).U ∩ V,((f i).openU.preimage base_cont).inter hV,?_⟩
  change (f i).graph i.val '' (f i).U = _
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨⟨by simpa using hx, mem_iInter.mpr ?_⟩, (mem_domain f).mpr ⟨i,x,subset_closure hx,rfl⟩⟩
    intro j
    apply or_iff_not_imp_left.mpr
    intro h h'
    rw [Block.graph_extra] at h'
    change (i.val : ℝ) = (j.val : ℝ) at h'
    exact h (Fin.ext (by exact_mod_cast h'.symm))
  · rintro ⟨⟨hx,hV'⟩,hz⟩
    obtain ⟨j,y,_,rfl⟩ := (mem_domain f).mp hz
    have hh := mem_iInter.mp hV' j
    have he : j = i := hh.resolve_right (by rw [Block.graph_extra]; simp)
    subst j
    exact ⟨y,by simpa using hx,rfl⟩

lemma domain_bound : ∃ T : ℝ, ∀ z ∈ domain f, -T ≤ coord d 0 z ∧ |coord d 1 z| ≤ T := by
  choose L hL using fun i => (f i).bound
  obtain ⟨T,hT⟩ := Finite.bddAbove_range L
  refine ⟨T, fun z hz => ?_⟩
  obtain ⟨i,x,hx,rfl⟩ := (mem_domain f).mp hz
  have hl : L i ≤ T := hT ⟨i,rfl⟩
  rw [Block.graph_extra,Block.graph_extra]
  exact ⟨(neg_le_neg hl).trans (hL i x hx).1, (hL i x hx).2.trans hl⟩

lemma domain_proper : IsProperMap (fun x : domain f => coord d 0 x.val) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨(coord_cont _).comp continuous_subtype_val,?_⟩
  intro K hK
  rw [Subtype.isCompact_iff]
  have he : Subtype.val '' ((fun x : domain f => coord d 0 x.val) ⁻¹' K) =
      ⋃ i, (f i).graph i.val '' (closure (f i).U ∩ (f i).a ⁻¹' K) := by
    ext z
    constructor
    · rintro ⟨⟨z,hz⟩,hK',rfl⟩
      obtain ⟨i,x,hx,rfl⟩ := (mem_domain f).mp hz
      change coord d 0 ((f i).graph i.val x) ∈ K at hK'
      rw [Block.graph_extra] at hK'
      exact mem_iUnion.mpr ⟨i,x,⟨hx,hK'⟩,rfl⟩
    · intro hz
      obtain ⟨i,x,⟨hx,hK'⟩,rfl⟩ := mem_iUnion.mp hz
      refine ⟨⟨_,(mem_domain f).mpr ⟨i,x,hx,rfl⟩⟩,?_,rfl⟩
      change coord d 0 ((f i).graph i.val x) ∈ K
      rw [Block.graph_extra]
      exact hK'
  rw [he]
  exact isCompact_iUnion fun i => ((f i).compact K hK).image ((f i).graph_smooth i.val).continuous

/-- The same real and imaginary coordinate forms and the same linear exponent
work simultaneously on all components. -/
def assemble : Integral d (d+5) m where
  G := domain f
  saG := domain_sa f
  closedG := domain_closed f
  patch := fun i => (f i).patch i.val
  relative := domain_relative f
  disjoint := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨x,_,rfl⟩ ⟨y,_,he⟩
    exact hij (graph_separate f he.symm)
  remainder := by
    intro k
    simp [domain,closure_iUnion_of_finite]
  reversed := fun _ => false
  first := [⟨coord d 2,Fin.castAdd 5⟩]
  second := [⟨coord d 3,Fin.castAdd 5⟩]
  a := coord d 0
  b := coord d 1
  firstRegular := by
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact coord_regular _ _
  secondRegular := by
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact coord_regular _ _
  realRegular := coord_regular _ _
  imagRegular := coord_regular _ _
  proper := by
    obtain ⟨T,hT⟩ := domain_bound f
    exact (proper_iff (coord_cont _).continuousOn (coord_cont _).continuousOn
      (B := T) (fun z hz => (hT z hz).2)).mpr (domain_proper f)
  strip := by
    obtain ⟨T,hT⟩ := domain_bound f
    refine ⟨-T-1,T+1,fun z hz => ?_⟩
    simp only [exponent_re,exponent_im,abs_neg]
    exact ⟨(sub_lt_self _ one_pos).trans_le (hT z hz).1, (hT z hz).2.trans_lt (lt_add_one _)⟩

lemma assemble_minor (i : Fin m) (x : Point d) (hx : x ∈ (f i).U) :
    ((assemble f).chart i).minor (Fin.castAdd 5) x = 1 := by
  rw [((assemble f).chart i).on_chart _ hx]
  change Matrix.det (Matrix.of fun j k : Fin d =>
      fderiv ℝ ((f i).graph i.val) x (Chart.basis k) (Fin.castAdd 5 j)) = 1
  have he : (Matrix.of fun j k : Fin d =>
      fderiv ℝ ((f i).graph i.val) x (Chart.basis k) (Fin.castAdd 5 j)) = 1 := by
    ext j k
    simp [Block.graph_derivative,Chart.basis,Matrix.one_apply,Pi.single_apply]
  rw [he,Matrix.det_one]

lemma assemble_pullback (i : Fin m) (x : Point d) (hx : x ∈ (f i).U) (j : Fin 5) :
    pullback ((assemble f).chart i) [⟨coord d j, Fin.castAdd 5⟩] x =
      coord d j ((f i).graph i.val x) := by
  simp only [pullback,List.map_singleton,List.sum_singleton,assemble_minor f i x hx,mul_one]
  rfl

lemma assemble_integrand (i : Fin m) (x : Point d) (hx : x ∈ (f i).U) :
    (assemble f).integrand i x = (f i).amplitude * (f i).kernel x := by
  change ((pullback ((assemble f).chart i) [⟨coord d 2,Fin.castAdd 5⟩] x : ℂ) +
      Complex.I * (pullback ((assemble f).chart i) [⟨coord d 3,Fin.castAdd 5⟩] x : ℂ)) *
    Complex.exp (-exponent (coord d 0) (coord d 1) ((f i).graph i.val x)) = _
  rw [assemble_pullback f i x hx,assemble_pullback f i x hx]
  simp [Block.amplitude,Block.kernel,exponent]

lemma assemble_local (i : Fin m) :
    (assemble f).localValue i = (f i).value := by
  unfold Block.value
  rw [← integral_const_mul]
  change (∫ x in (f i).U, (assemble f).integrand i x) = _
  exact setIntegral_congr_fun (f i).openU.measurableSet (assemble_integrand f i)

theorem assemble_value : (assemble f).value = ∑ i, (f i).value := by
  unfold Integral.value
  apply Finset.sum_congr rfl
  intro i _
  exact assemble_local f i

theorem packed_assemble {z : ℂ} (h : Packed z) :
    ∃ d m : ℕ, ∃ f : Fin m → Block d, (assemble f).value = z := by
  obtain ⟨d,l,rfl⟩ := h
  refine ⟨d,l.length,l.get,?_⟩
  rw [assemble_value]
  have hs := List.sum_ofFn (f := Block.value ∘ l.get)
  rw [← List.map_ofFn,List.ofFn_get] at hs
  exact hs.symm

end Packing

/-- A single presentation, without taking a span, realizes each pair.
In the reverse direction it can be chosen with a linear exponent and
a coordinate wedge whose coefficient is a complex linear function. -/
theorem values_iff (z : ℂ) :
    z ∈ Values ↔ z.re ∈ PeriodClass .bounded ∧ z.im ∈ PeriodClass .bounded := by
  constructor
  · rintro ⟨d,n,m,q,rfl⟩
    exact q.parts
  · rintro ⟨hre,him⟩
    obtain ⟨d,m,f,h⟩ := Packing.packed_assemble (Packing.packed_pair hre him)
    exact ⟨d,d+5,m,Packing.assemble f,h⟩

/-- All values have the graph presentation with five extra coordinates. -/
theorem linear_iff (z : ℂ) :
    z ∈ Values ↔ ∃ d m : ℕ, ∃ f : Fin m → Packing.Block d, (Packing.assemble f).value = z := by
  constructor
  · intro h
    obtain ⟨hre,him⟩ := (values_iff z).mp h
    exact Packing.packed_assemble (Packing.packed_pair hre him)
  · rintro ⟨d,m,f,h⟩
    exact ⟨d,d+5,m,Packing.assemble f,h⟩

theorem values_eq : Values = (Periods : Set ℂ) := by
  ext z
  exact (values_iff z).trans (periods_iff z).symm

theorem real_values (x : ℝ) : (x : ℂ) ∈ Values ↔ x ∈ PeriodClass .bounded := by
  rw [values_eq]
  exact real_iff x


/-- Real projections of single complex values comprise exactly the real chart class. -/
theorem real_image_eq : Complex.re '' Values = (PeriodClass .bounded : Set ℝ) := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ((values_iff z).mp hz).1
  · intro hx
    exact ⟨(x : ℂ),(real_values x).mpr hx,Complex.ofReal_re _⟩

end PrimePeriods.UP.CHH
#print axioms PrimePeriods.UP.CHH.Integral.convergence
#print axioms PrimePeriods.UP.CHH.Integral.parts
#print axioms PrimePeriods.UP.CHH.periods_iff
#print axioms PrimePeriods.UP.CHH.real_span_eq
#print axioms PrimePeriods.UP.CHH.values_iff
#print axioms PrimePeriods.UP.CHH.linear_iff
#print axioms PrimePeriods.UP.CHH.values_eq
#print axioms PrimePeriods.UP.CHH.real_values
#print axioms PrimePeriods.UP.CHH.real_image_eq
