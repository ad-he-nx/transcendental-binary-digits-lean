module

public import FullAssembly

@[expose] public section

/-!
The explicit polynomial envelope for the exponential normal form.
In this file d counts the coordinates before the three-variable lift,
so the ambient dimension in the formula is D = d + 3. The last two
coordinates in the Lean ordering are v and s. The integral is taken
with respect to Lebesgue measure and the coefficient is one.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.UP.Full.Envelope
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Charted
open scoped Classical
variable {d n N : ℕ}

/-- Auxiliary version with a bound N that can be larger than d+3.
Bounding every coordinate, including s and v, gives the same set when
N is positive. -/
def box (d N : ℕ) : Set (Point (d+3)) :=
  {z | -(N:ℝ) ≤ z (s d) ∧ |z (v d)| ≤ N ∧
    ∀ j, |z j| ≤ (N:ℝ) * (1 + z (s d) + N)^N}

/-- The envelope H in ambient dimension d+3. -/
def H (d : ℕ) : Set (Point (d+3)) := box d (d+3)

theorem mem_H (z : Point (d+3)) :
    z ∈ H d ↔ -((d+3:ℕ):ℝ) ≤ z (s d) ∧ |z (v d)| ≤ (d+3:ℕ) ∧
      ∀ j, j ≠ s d → j ≠ v d →
        |z j| ≤ ((d+3:ℕ):ℝ) * (1 + z (s d) + ((d+3:ℕ):ℝ))^(d+3) := by
  refine ⟨fun h => ⟨h.1,h.2.1,fun j _ _ => h.2.2 j⟩,?_⟩
  rintro ⟨hs,hv,h⟩
  let D := d+3
  let t := 1 + z (s d) + (D:ℝ)
  have ht : 1 ≤ t := by unfold t D; linarith
  have hd : 1 ≤ D := by unfold D; omega
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hu : (D:ℝ) ≤ (D:ℝ)*t^D :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ ht)
  refine ⟨hs,hv,fun j => ?_⟩
  by_cases hj : j = s d
  · subst j
    apply abs_le.mpr
    refine ⟨(neg_le_neg hu).trans hs,?_⟩
    have hh := pow_le_pow_right₀ ht hd
    rw [pow_one] at hh
    exact (show z (s d) ≤ t from by unfold t; linarith).trans
      (hh.trans (le_mul_of_one_le_left (by positivity) hd'))
  · by_cases hj' : j = v d
    · subst j
      exact hv.trans hu
    · exact h j hj hj'

lemma box_closed (d N : ℕ) : IsClosed (box d N) := by
  simp only [box,ofPred_and,ofPred_forall]
  exact (isClosed_le continuous_const (continuous_apply _)).inter
    ((isClosed_le (continuous_apply _).abs continuous_const).inter
      (isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)))

theorem H_sa (d : ℕ) : SA ∅ (fun z => z ∈ H d) := by
  simp only [H,box,mem_ofPred_eq]
  sadef

/-- Properness and semialgebraicity give one polynomial bound for all
coordinates. Padding will turn its exponent and constants into the
ambient dimension. -/
theorem polynomial_bound (p : Region d) : ∃ n ≥ d, closure p.U ⊆ box d (n+3) := by
  let F : SAMap (Point (d+3)) ℝ := ⟨fun x => ∑ j, |x j|,by sadef⟩
  have hc : ContinuousOn F p.support.datum.p.G :=
    (continuous_finsetSum Finset.univ (fun j _ => (continuous_apply j).abs)).continuousOn
  obtain ⟨L,hL⟩ := Charted.height_on p.support.datum F hc
  obtain ⟨A,B,h⟩ := p.support.datum.strip
  let n := d+A+B+L
  let N := n+3
  have hN : A+2 ≤ N := by unfold N n; omega
  have hN' : (A:ℝ)+2 ≤ (N:ℝ) := by exact_mod_cast hN
  have hb : (B:ℝ) ≤ (N:ℝ) := by exact_mod_cast (show B ≤ N by unfold N n; omega)
  have hl : L ≤ N := by unfold N n; omega
  refine ⟨n,by unfold n; omega,?_⟩
  intro z hz
  have hh : -(A:ℝ) ≤ z (s d) ∧ |z (v d)| ≤ B := h z hz
  refine ⟨by change -(N:ℝ) ≤ _; linarith [hh.1],hh.2.trans hb,?_⟩
  let J := ⌈z (s d) + (A:ℝ) + 2⌉₊
  have hJ : z (s d)+A+2 ≤ (J:ℝ) := Nat.le_ceil _
  have hj : 2 ≤ J := by exact_mod_cast (show (2:ℝ) ≤ J by linarith [hh.1])
  have hj' : (J:ℝ) ≤ 1 + z (s d) + N := by
    have ht := Nat.ceil_lt_add_one (by linarith [hh.1] : 0 ≤ z (s d)+(A:ℝ)+2)
    unfold J
    linarith
  have ha : z (s d) ≤ (J:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) A]
  have hF := hL J hj z hz ha
  have hpow : 1 ≤ 1 + z (s d) + (N:ℝ) := by linarith [hh.1]
  intro j
  have hsum : |z j| ≤ F z :=
    Finset.single_le_sum (f := fun i => |z i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  have h₁ : (J:ℝ)^L ≤ (1 + z (s d) + N)^N :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hj' L).trans (pow_le_pow_right₀ hpow hl)
  have h₂ : (1:ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) A]
  exact hsum.trans (hF.le.trans (h₁.trans (le_mul_of_one_le_left
    (pow_nonneg (zero_le_one.trans hpow) N) h₂)))

lemma tag_bound {p : Region d} (hN : 1 ≤ N) (h : closure p.U ⊆ box d N) :
    closure (p.tag 0).U ⊆ box (d+1) N := by
  let T (z : Point (d+1+3)) : Point (d+3) := fun j => z j.succ
  have hc : IsClosed ((fun z : Point (d+1+3) => z 0) ⁻¹' Icc (0:ℝ) 1 ∩ T ⁻¹' closure p.U) :=
    (isClosed_Icc.preimage (continuous_apply _)).inter
      (isClosed_closure.preimage (continuous_pi fun _ => continuous_apply _))
  have hs : closure (p.tag 0).U ⊆
      (fun z : Point (d+1+3) => z 0) ⁻¹' Icc (0:ℝ) 1 ∩ T ⁻¹' closure p.U := by
    apply closure_minimal _ hc
    intro z hz
    have ha : z 0 ∈ Ioo ((0:ℕ):ℝ) (((0:ℕ):ℝ)+1) := hz.1
    norm_num at ha
    exact ⟨Ioo_subset_Icc_self ha,subset_closure hz.2⟩
  intro z hz
  obtain ⟨h₁,h₂⟩ := hs hz
  obtain ⟨ha,hb,hc'⟩ := h h₂
  refine ⟨ha,hb,?_⟩
  intro j
  refine Fin.cases ?_ (fun i => hc' i) j
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have ha' : -(N:ℝ) ≤ z (s (d+1)) := ha
  rw [abs_of_nonneg h₁.1]
  exact h₁.2.trans (hN'.trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (one_le_pow₀ (by linarith : 1 ≤ 1 + z (s (d+1)) + (N:ℝ)))))

theorem pad {p : Region d} (h : d ≤ n) (hp : p.U.Nonempty) (hN : 1 ≤ N)
    (hb : closure p.U ⊆ box d N) :
    ∃ q : Region n, q.U.Nonempty ∧ closure q.U ⊆ box n N ∧ q.value = p.value := by
  induction n,h using Nat.le_induction with
  | base => exact ⟨p,hp,hb,rfl⟩
  | succ n _ ih =>
    obtain ⟨q,hq,hw,he⟩ := ih
    exact ⟨q.tag 0,q.tag_nonempty 0 hq,tag_bound hN hw,(q.tag_value 0).trans he⟩

theorem normalize (p : Region d) (hp : p.U.Nonempty) :
    ∃ n, ∃ q : Support n, (interior q.G).Nonempty ∧ q.G ⊆ H n ∧ q.value = p.value := by
  obtain ⟨n,hn,hN⟩ := polynomial_bound p
  obtain ⟨r,hr,hb,he⟩ := pad hn hp (by omega : 1 ≤ n+3) hN
  exact ⟨n,r.support,hr.mono (interior_maximal subset_closure r.openU),hb,
    (setIntegral_congr_set (Regular.ae_closure r.saU)).trans he⟩

/-- Return from a closed support to its open interior without changing
the integral. Compact preimages are retained on its closure. -/
theorem region_of_support (p : Support d) (hp : (interior p.G).Nonempty) :
    ∃ r : Region d, r.U.Nonempty ∧ r.value = p.value := by
  obtain ⟨A,B,h⟩ := p.datum.strip
  have hb : ∃ T : ℝ, ∀ z ∈ closure (interior p.G), -T ≤ z (s d) ∧ |z (v d)| ≤ T := by
    rw [← p.regular]
    refine ⟨max (A:ℝ) (B:ℝ),fun z hz => ?_⟩
    exact ⟨(neg_le_neg (le_max_left ..)).trans (h z hz).1,(h z hz).2.trans (le_max_right ..)⟩
  have hc : ∀ K : Set ℝ, IsCompact K →
      IsCompact (closure (interior p.G) ∩ (fun z => z (s d)) ⁻¹' K) := by
    intro K hK
    rw [← p.regular]
    have hcompact := Subtype.isCompact_iff.mp (p.datum.proper.isCompact_preimage hK)
    convert hcompact using 1
    ext x
    exact ⟨fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩,fun ⟨z,hz,hz'⟩ => hz' ▸ ⟨z.property,hz⟩⟩
  exact ⟨⟨interior p.G,isOpen_interior,Regular.sa_interior p.saG,hb,hc⟩,hp,
    (setIntegral_congr_set p.interior_ae).symm⟩

theorem normal_form {z : ℂ} (hz : z ∈ CHH.Values) :
    ∃ n, ∃ q : Support n, (interior q.G).Nonempty ∧ q.G ⊆ H n ∧ q.value = z := by
  rw [← Full.values_eq] at hz
  obtain ⟨d,p,hn,rfl⟩ := hz
  obtain ⟨r,hr,he⟩ := region_of_support p hn
  rw [← he]
  exact normalize r hr

/-- A semialgebraic subset of the envelope can have arbitrary boundary
conventions. The closure of its interior is a proper support. -/
def closedSupport (D : Set (Point (d+3))) (hs : SA ∅ (fun z => z ∈ D))
    (hD : D ⊆ H d) : Region d where
  U := interior D
  openU := isOpen_interior
  saU := Regular.sa_interior hs
  bound := by
    have hc := closure_minimal (interior_subset.trans hD) (box_closed d (d+3))
    exact ⟨((d+3:ℕ):ℝ),fun z hz => ⟨(hc hz).1,(hc hz).2.1⟩⟩
  compact := by
    have hc := closure_minimal (interior_subset.trans hD) (box_closed d (d+3))
    intro K hK
    obtain ⟨M,hM⟩ := hK.bddAbove
    let N := d+3
    let L := (N:ℝ) * (1+M+N)^N
    apply (isCompact_Icc (a := fun _ : Fin (d+3) => -L) (b := fun _ => L)).of_isClosed_subset
      (isClosed_closure.inter (hK.isClosed.preimage (continuous_apply _)))
    rintro z ⟨hz,hk⟩
    have hm : z (s d) ≤ M := hM hk
    have hl : -(N:ℝ) ≤ z (s d) := (hc hz).1
    have hh (j : Fin (d+3)) : |z j| ≤ L :=
      ((hc hz).2.2 j).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith : 0 ≤ 1 + z (s d) + (N:ℝ))
          (by linarith : 1 + z (s d) + (N:ℝ) ≤ 1 + M + N) N) (Nat.cast_nonneg _))
    exact ⟨fun j => (abs_le.mp (hh j)).1,fun j => (abs_le.mp (hh j)).2⟩

theorem admissible {D : Set (Point (d+3))} (hs : SA ∅ (fun z => z ∈ D))
    (hD : D ⊆ H d) : IntegrableOn kernel D ∧ (∫ x in D, kernel x) ∈ CHH.Values := by
  let r := closedSupport D hs hD
  have h : D =ᵐ[volume] r.U := (Regular.ae_closure hs).symm.trans (Regular.boundary hs)
  have he : D =ᵐ[volume] r.support.G := h.trans (Regular.ae_closure r.saU).symm
  constructor
  · rw [IntegrableOn, Measure.restrict_congr_set he]
    exact r.support.convergence
  · rw [setIntegral_congr_set he]
    exact r.support.value_mem

/-- The arithmetic envelope fixes the integrand and the ambient bounds
from the dimension alone. No convergence or properness assumption remains. -/
def Values : Set ℂ := {z | ∃ d : ℕ, ∃ D : Set (Point (d+3)), SA ∅ (fun x => x ∈ D) ∧
  D ⊆ H d ∧ (∫ x in D, kernel x) = z}

theorem values_eq : Values = CHH.Values := by
  ext z
  constructor
  · rintro ⟨d,D,hs,hD,rfl⟩
    exact (admissible hs hD).2
  · intro hz
    obtain ⟨d,p,_,h,e⟩ := normal_form hz
    exact ⟨d,p.G,p.saG,h,e⟩

theorem values_iff (z : ℂ) :
    z ∈ Values ↔ z.re ∈ PeriodClass .bounded ∧ z.im ∈ PeriodClass .bounded := by
  rw [values_eq,CHH.values_iff]

/-- Every value can use a nonempty regular closed support inside H. -/
theorem full_dimension (z : ℂ) :
    z ∈ CHH.Values ↔ ∃ d : ℕ, ∃ G : Set (Point (d+3)), SA ∅ (fun x => x ∈ G) ∧
      G ⊆ H d ∧ IsClosed G ∧ (interior G).Nonempty ∧ G = closure (interior G) ∧
      IsProperMap (fun x : G => phase x.val) ∧
      (∃ r t : ℝ, ∀ x ∈ G, r < (phase x).re ∧ |(phase x).im| < t) ∧
      IntegrableOn kernel G ∧ (∫ x in G, kernel x) = z := by
  constructor
  · intro h
    obtain ⟨d,p,hn,hp,rfl⟩ := normal_form h
    exact ⟨d,p.G,p.saG,hp,p.closedG,hn,p.regular,p.proper,p.strip,p.convergence,rfl⟩
  · rintro ⟨d,G,hs,hG,_,_,_,_,_,_,rfl⟩
    exact (admissible hs hG).2


/-- The extra variable of the project sign syntax is set to zero.
Every test is a Boolean combination of integer polynomial inequalities. -/
def testDomain (t : Test (d+3)) := {x ∈ H d | t.run x 0 = true}

lemma testDomain_sa (t : Test (d+3)) : SA ∅ (fun x => x ∈ testDomain t) :=
  (H_sa d).and ((Brackets.sa_test t).comp
    (show SA ∅ (fun x : Point (d+3) => (x,(0:ℝ))) by sadef))

theorem test_admissible (t : Test (d+3)) :
    IntegrableOn kernel (testDomain t) ∧ (∫ x in testDomain t, kernel x) ∈ CHH.Values :=
  admissible (testDomain_sa t) (fun _ hx => hx.1)

/-- The only choices are the dimension and one finite integer sign test. -/
theorem test_iff (z : ℂ) :
    z ∈ CHH.Values ↔ ∃ d : ℕ, ∃ t : Test (d+3),
      (∫ x in {x ∈ H d | t.run x 0 = true}, kernel x) = z := by
  constructor
  · intro h
    obtain ⟨d,p,_,hb,rfl⟩ := normal_form h
    obtain ⟨t,ht⟩ := Rearrange.test_exists p.saG
    have he : testDomain t = p.G := by
      change H d ∩ Rearrange.region t = p.G
      rw [← ht,inter_eq_self_of_subset_right hb]
    exact ⟨d,t,by change (∫ x in testDomain t, kernel x) = _; rw [he]; rfl⟩
  · rintro ⟨d,t,rfl⟩
    exact (test_admissible t).2

end PrimePeriods.UP.Full.Envelope
#print axioms PrimePeriods.UP.Full.Envelope.polynomial_bound
#print axioms PrimePeriods.UP.Full.Envelope.normalize
#print axioms PrimePeriods.UP.Full.Envelope.admissible
#print axioms PrimePeriods.UP.Full.Envelope.values_eq
#print axioms PrimePeriods.UP.Full.Envelope.values_iff
#print axioms PrimePeriods.UP.Full.Envelope.full_dimension
#print axioms PrimePeriods.UP.Full.Envelope.test_iff
