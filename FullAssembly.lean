module

public import FullLift

@[expose] public section

/-!
One full-dimensional closed support with exponent s − i v and unit
volume form. Components are placed in disjoint open intervals in a
new first coordinate. The extra integration has length one and leaves
the last two coordinates unchanged. Only a null semialgebraic boundary
is added when the union is closed.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.UP.Full

open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Charted
open scoped Classical ENNReal
variable {d m : ℕ}

def phase (z : Point (d+3)) : ℂ := (z (s d) : ℂ) - Complex.I * z (v d)

@[simp] lemma phase_re (z : Point (d+3)) : (phase z).re = z (s d) := by simp [phase]
@[simp] lemma phase_im (z : Point (d+3)) : (phase z).im = -z (v d) := by simp [phase]

theorem kernel_eq (z : Point (d+3)) : kernel z = Complex.exp (-phase z) := by
  simp [kernel,phase,sub_eq_add_neg,add_comm]

/-- The closed domain is the closure of its interior, and the proper map
is the complex exponent itself. No integrability condition is imposed. -/
structure Support (d : ℕ) where
  G : Set (Point (d+3))
  saG : SA ∅ (fun z => z ∈ G)
  closedG : IsClosed G
  regular : G = closure (interior G)
  proper : IsProperMap (fun x : G => phase x.val)
  strip : ∃ r t : ℝ, ∀ x ∈ G, r < (phase x).re ∧ |(phase x).im| < t

namespace Support
variable (p : Support d)

def value : ℂ := ∫ z in p.G, kernel z

/-- The standard orientation and unit coordinate wedge. -/
def datum : Datum (d+3) (d+3) where
  p := Chart.straight p.saG p.closedG p.regular
  first := volumeForm _
  second := []
  a := ⟨fun z => z (s d),by sadef⟩
  b := ⟨fun z => z (v d),by sadef⟩
  firstRegular := volume_regular _
  secondRegular := by simp
  realRegular := of_polynomial (MvPolynomial.X (s d)) (fun _ => by simp [ev])
  imagRegular := of_polynomial (MvPolynomial.X (v d)) (fun _ => by simp [ev])
  proper := by
    obtain ⟨r,t,h⟩ := p.strip
    exact (CHH.proper_iff (G := p.G) (continuous_apply (s d)).continuousOn
      (continuous_apply (v d)).continuousOn (B := t)
      (fun z hz => by simpa using (h z hz).2.le)).mp p.proper
  strip := by
    obtain ⟨r,t,h⟩ := p.strip
    obtain ⟨A,hA⟩ := exists_nat_gt (-r)
    obtain ⟨B,hB⟩ := exists_nat_gt t
    refine ⟨A,B,fun z hz => ?_⟩
    have hh := h z hz
    simp only [phase_re,phase_im,abs_neg] at hh
    exact ⟨(neg_lt.mp hA).le.trans hh.1.le, hh.2.le.trans hB.le⟩

lemma datum_integrand (z : Point (d+3)) (hz : z ∈ interior p.G) :
    p.datum.coordinates.integrand z = kernel z := by
  simp [datum,AffineExp.Data.integrand,AffineExp.Data.amplitude,Datum.coordinates,pullback,
    volumeForm,Chart.straight_minor p.saG p.closedG p.regular hz,kernel]
  rfl

lemma interior_ae : p.G =ᵐ[volume] interior p.G := by
  have h := Regular.boundary p.saG
  rwa [p.closedG.closure_eq] at h

theorem convergence : IntegrableOn kernel p.G := by
  rw [IntegrableOn, Measure.restrict_congr_set p.interior_ae]
  exact (Charted.convergence p.datum).congr_fun p.datum_integrand isOpen_interior.measurableSet

theorem value_mem : p.value ∈ CHH.Values := by
  refine ⟨d+3,d+3,1,CHH.single p.datum,?_⟩
  rw [CHH.single_value,CHH.chartValue,value,setIntegral_congr_set (f := kernel) p.interior_ae]
  exact setIntegral_congr_fun isOpen_interior.measurableSet p.datum_integrand

end Support

/-- Only supports of full dimension are admitted, including for zero. -/
def Values : Set ℂ := {z | ∃ d : ℕ, ∃ p : Support d, (interior p.G).Nonempty ∧ p.value = z}

/-- An open set with the required compactness estimates on its closure. -/
structure Region (d : ℕ) where
  U : Set (Point (d+3))
  openU : IsOpen U
  saU : SA ∅ (fun x => x ∈ U)
  bound : ∃ T : ℝ, ∀ z ∈ closure U, -T ≤ z (s d) ∧ |z (v d)| ≤ T
  compact : ∀ K : Set ℝ, IsCompact K →
    IsCompact (closure U ∩ (fun z => z (s d)) ⁻¹' K)

namespace Region
variable (p : Region d)

def value : ℂ := ∫ z in p.U, kernel z

def support : Support d where
  G := closure p.U
  saG := Regular.sa_closure p.saU
  closedG := isClosed_closure
  regular := Subset.antisymm (closure_mono (interior_maximal subset_closure p.openU))
    (closure_minimal interior_subset isClosed_closure)
  proper := by
    obtain ⟨T,hT⟩ := p.bound
    apply (CHH.proper_iff (G := closure p.U) (continuous_apply (s d)).continuousOn
      (continuous_apply (v d)).continuousOn (B := T) (fun z hz => (hT z hz).2)).mpr
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨(continuous_apply (s d)).comp continuous_subtype_val,?_⟩
    intro K hK
    rw [Subtype.isCompact_iff]
    convert p.compact K hK using 1
    ext x
    exact ⟨fun ⟨z,hz,hz'⟩ => hz' ▸ ⟨z.property,hz⟩,fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩⟩
  strip := by
    obtain ⟨T,hT⟩ := p.bound
    refine ⟨-T-1,T+1,fun z hz => ?_⟩
    simp only [phase_re,phase_im,abs_neg]
    exact ⟨(sub_lt_self _ one_pos).trans_le (hT z hz).1, (hT z hz).2.trans_lt (lt_add_one _)⟩

theorem integrable : IntegrableOn kernel p.U :=
  p.support.convergence.mono_set subset_closure

theorem mem (hne : p.U.Nonempty) : p.value ∈ Values := by
  refine ⟨d,p.support,hne.mono (interior_maximal subset_closure p.openU),?_⟩
  exact setIntegral_congr_set (Regular.ae_closure p.saU)

def tail (z : Point (d+1)) : Point d := fun j => z j.succ

lemma tail_cont : Continuous (tail (d := d)) :=
  continuous_pi fun _ => continuous_apply _

def insert (z : ℝ × Point d) : Point (d+1) := Fin.cons z.1 z.2

lemma insert_cont : Continuous (insert (d := d)) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [insert,Fin.cons_zero]
    exact continuous_fst
  · simp only [insert,Fin.cons_succ]
    exact (continuous_apply _).comp continuous_snd

def band (k : ℕ) : Set (Point (d+1+3)) :=
  {z | z 0 ∈ Ioo (k:ℝ) (k+1:ℝ) ∧ tail z ∈ p.U}

lemma band_closure {k : ℕ} {z : Point (d+1+3)} (hz : z ∈ closure (p.band k)) :
    z 0 ∈ Icc (k:ℝ) (k+1:ℝ) ∧ tail z ∈ closure p.U := by
  have hc : IsClosed ((fun z : Point (d+1+3) => z 0) ⁻¹' Icc (k:ℝ) (k+1:ℝ) ∩
      tail ⁻¹' closure p.U) :=
    (isClosed_Icc.preimage (continuous_apply _)).inter (isClosed_closure.preimage tail_cont)
  refine closure_minimal ?_ hc hz
  exact fun _ h => ⟨Ioo_subset_Icc_self h.1,subset_closure h.2⟩

/-- The first coordinate records a disjoint interval of unit length. -/
def tag (k : ℕ) : Region (d+1) where
  U := p.band k
  openU := (isOpen_Ioo.preimage (continuous_apply _)).inter (p.openU.preimage tail_cont)
  saU := by
    let V : SAMap (Point (d+3)) Prop := ⟨_,p.saU⟩
    change SA ∅ (fun z : Point (d+1+3) => ((k:ℝ) < z 0 ∧ z 0 < (k+1:ℝ)) ∧ V (tail z))
    unfold tail
    sadef
  bound := by
    obtain ⟨T,hT⟩ := p.bound
    exact ⟨T,fun z hz => hT _ (p.band_closure hz).2⟩
  compact := by
    intro K hK
    have hc := (isCompact_Icc (a := (k:ℝ)) (b := (k+1:ℝ))).prod (p.compact K hK)
    apply (hc.image insert_cont).of_isClosed_subset
      (isClosed_closure.inter (hK.isClosed.preimage (continuous_apply _)))
    intro z hz
    obtain ⟨h₁,h₂⟩ := p.band_closure hz.1
    refine ⟨(z 0,tail z),⟨h₁,h₂,hz.2⟩,?_⟩
    funext j
    refine Fin.cases ?_ (fun l => ?_) j <;> simp [insert,tail]

lemma tag_nonempty (k : ℕ) (h : p.U.Nonempty) : (p.tag k).U.Nonempty := by
  obtain ⟨x,hx⟩ := h
  refine ⟨insert ((k:ℝ)+1/2,x),?_,?_⟩
  · simp only [insert,Fin.cons_zero,mem_Ioo]
    constructor <;> linarith
  · have he : tail (insert ((k:ℝ)+1/2,x)) = x := by funext j; simp [tail,insert]
    change tail (insert ((k:ℝ)+1/2,x)) ∈ p.U
    rwa [he]

lemma tag_disjoint (q : Region d) {i j : ℕ} (h : i ≠ j) :
    Disjoint (p.tag i).U (q.tag j).U := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  obtain ⟨h₁,h₂⟩ := hz.1
  obtain ⟨h₃,h₄⟩ := hw.1
  rcases lt_or_gt_of_ne h with h|h
  · have hh : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith
  · have hh : (j:ℝ) + 1 ≤ i := by exact_mod_cast h
    linarith

@[simp] theorem tag_value (k : ℕ) : (p.tag k).value = p.value := by
  let e : Point (d+1+3) ≃ᵐ ℝ × Point (d+3) :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  have he (z : Point (d+1+3)) : e z = (z 0,tail z) := by
    change (z 0,fun j => z ((0:Fin (d+3+1)).succAbove j)) = _
    rw [Fin.succAbove_zero]
    rfl
  have hm : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  let D := Ioo (k:ℝ) (k+1:ℝ) ×ˢ p.U
  have hD : e ⁻¹' D = (p.tag k).U := by
    ext z
    simp only [D,mem_preimage,he,mem_prod,tag,band,mem_ofPred_eq]
  have h := setIntegral_prod_mul (μ := volume) (ν := volume) (fun _ : ℝ => (1:ℂ))
    (kernel (d := d)) (Ioo (k:ℝ) (k+1:ℝ)) p.U
  rw [← Measure.volume_eq_prod,← hm.setIntegral_preimage_emb e.measurableEmbedding _ D,hD] at h
  simp only [he,one_mul,setIntegral_const,Measure.real,Real.volume_Ioo,add_sub_cancel_left,
    ENNReal.ofReal_one,ENNReal.toReal_one,one_smul] at h
  exact h

variable (f : Fin m → Region d)

/-- A finite family of regions is placed in disjoint parallel intervals.
Compactness over closed bounded height ranges survives their finite union. -/
def assemble : Region (d+1) where
  U := ⋃ i, ((f i).tag i.val).U
  openU := isOpen_iUnion fun i => ((f i).tag i.val).openU
  saU := by
    simp only [mem_iUnion]
    exact SA.exists_finite fun i => ((f i).tag i.val).saU
  bound := by
    choose T hT using fun i => ((f i).tag i.val).bound
    obtain ⟨B,hB⟩ := Finite.bddAbove_range T
    rw [closure_iUnion_of_finite]
    refine ⟨B,fun z hz => ?_⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    have ht : T i ≤ B := hB ⟨i,rfl⟩
    exact ⟨(neg_le_neg ht).trans (hT i z hi).1,(hT i z hi).2.trans ht⟩
  compact := by
    intro K hK
    rw [closure_iUnion_of_finite, iUnion_inter]
    exact isCompact_iUnion fun i => ((f i).tag i.val).compact K hK

theorem assemble_value : (assemble f).value = ∑ i, (f i).value := by
  change (∫ z in ⋃ i, ((f i).tag i.val).U, kernel z) = _
  rw [integral_iUnion_fintype (fun i => ((f i).tag i.val).openU.measurableSet)]
  · exact Finset.sum_congr rfl fun i _ => (f i).tag_value i.val
  · intro i j hij
    exact (f i).tag_disjoint (f j) (fun h => hij (Fin.ext h))
  · exact fun i => ((f i).tag i.val).integrable

theorem assemble_mem (i : Fin m) (hi : (f i).U.Nonempty) :
    (∑ j, (f j).value) ∈ Values := by
  rw [← assemble_value f]
  exact (assemble f).mem (((f i).tag_nonempty i.val hi).mono (subset_iUnion _ i))

/-- The extra zero region keeps the support full-dimensional even when
the supplied list is empty or consists entirely of empty regions. -/
theorem sum_mem (z : Region d) (hne : z.U.Nonempty) (hz : z.value = 0) :
    (∑ i, (f i).value) ∈ Values := by
  let g : Fin (m+1) → Region d := Fin.cons z f
  have h := assemble_mem g 0 (by simpa [g] using hne)
  simpa [g,Fin.sum_univ_succ,hz] using h

end Region

/-- All full-dimensional values are values of the charted CHH class. -/
theorem subset : Values ⊆ CHH.Values := by
  rintro _ ⟨d,p,_,rfl⟩
  exact p.value_mem

/-- A structural form of the converse. It suffices to realize each
individual packing block and a nonempty presentation of zero. -/
theorem from_blocks
    (hlift : ∀ {d : ℕ} (p : CHH.Packing.Block d), ∃ r : Region d, r.value = p.value)
    (hzero : ∀ d : ℕ, ∃ r : Region d, r.U.Nonempty ∧ r.value = 0) :
    CHH.Values ⊆ Values := by
  intro z hz
  obtain ⟨d,m,f,rfl⟩ := (CHH.linear_iff z).mp hz
  choose r hr using fun i => hlift (f i)
  obtain ⟨u,hu,hv⟩ := hzero d
  rw [CHH.Packing.assemble_value]
  have he : (∑ i, (r i).value) = ∑ i, (f i).value := Finset.sum_congr rfl fun i _ => hr i
  rw [← he]
  exact Region.sum_mem r u hu hv


def baseBox (d : ℕ) := {x : Point d | ∀ j, -1 < x j ∧ x j < 1}

lemma baseBox_compact (d : ℕ) : IsCompact (closure (baseBox d)) := by
  let B : Set (Point d) := Icc (fun _ => -1) (fun _ => 1)
  have hc : IsCompact B := isCompact_Icc
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  intro x hx
  exact ⟨fun j => (hx j).1.le,fun j => (hx j).2.le⟩

/-- Zero is first represented on a nonempty bounded parameter domain
with zero coefficient. The lift keeps its domain nonempty while removing
the coefficient. -/
def zeroBlock (d : ℕ) : CHH.Packing.Block d where
  U := baseBox d
  saU := by
    change SA ∅ (fun x : Point d => ∀ j, -1 < x j ∧ x j < 1)
    sadef
  openU := by
    have he : baseBox d = ⋂ j, (fun x : Point d => x j) ⁻¹' Ioo (-1:ℝ) 1 := by
      ext x
      simp [baseBox]
    rw [he]
    exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (continuous_apply _)
  a := ⟨fun _ => 0,by sadef⟩
  b := ⟨fun _ => 0,by sadef⟩
  da := contDiff_const
  db := contDiff_const
  compact := fun _ hK => (baseBox_compact d).inter_right
    (hK.isClosed.preimage continuous_const)
  bound := ⟨0,fun _ _ => by simp⟩
  u := 0
  v := 0

theorem zeroBlock_nonempty (d : ℕ) : (zeroBlock d).U.Nonempty :=
  ⟨0,fun _ => by simp⟩

@[simp] theorem zeroBlock_value (d : ℕ) : (zeroBlock d).value = 0 := by
  simp [CHH.Packing.Block.value,CHH.Packing.Block.amplitude,zeroBlock]

theorem block_region (p : CHH.Packing.Block d) :
    ∃ r : Region d, (p.U.Nonempty → r.U.Nonempty) ∧ r.value = p.value := by
  obtain ⟨U,hne,ho,hs,hb,hc,_,he⟩ := block_aux p
  exact ⟨⟨U,ho,hs,hb,hc⟩,hne,he⟩

theorem nonempty_zero (d : ℕ) : ∃ r : Region d, r.U.Nonempty ∧ r.value = 0 := by
  obtain ⟨r,h,he⟩ := block_region (zeroBlock d)
  exact ⟨r,h (zeroBlock_nonempty d),he.trans (zeroBlock_value d)⟩

/-- A single closed support of full real dimension and the unit density
suffice for all complex values, including zero. -/
theorem values_eq : Values = CHH.Values := by
  apply Subset.antisymm subset
  apply from_blocks _ nonempty_zero
  intro d p
  obtain ⟨r,_,he⟩ := block_region p
  exact ⟨r,he⟩

theorem values_iff (z : ℂ) :
    z ∈ Values ↔ z.re ∈ PeriodClass .bounded ∧ z.im ∈ PeriodClass .bounded := by
  rw [values_eq,CHH.values_iff]

/-- An explicit witness statement for the full-dimensional realization. -/
theorem full_dimension {z : ℂ} (hz : z ∈ CHH.Values) :
    ∃ d : ℕ, ∃ G : Set (Point (d+3)), SA ∅ (fun x => x ∈ G) ∧ IsClosed G ∧
      (interior G).Nonempty ∧ G = closure (interior G) ∧
      IsProperMap (fun x : G => phase x.val) ∧
      (∃ r t : ℝ, ∀ x ∈ G, r < (phase x).re ∧ |(phase x).im| < t) ∧
      IntegrableOn kernel G ∧ (∫ x in G, kernel x) = z := by
  rw [← values_eq] at hz
  obtain ⟨d,p,hn,he⟩ := hz
  exact ⟨d,p.G,p.saG,p.closedG,hn,p.regular,p.proper,p.strip,p.convergence,he⟩

end PrimePeriods.UP.Full
#print axioms PrimePeriods.UP.Full.Support.convergence
#print axioms PrimePeriods.UP.Full.Region.assemble_value
#print axioms PrimePeriods.UP.Full.Region.sum_mem
#print axioms PrimePeriods.UP.Full.nonempty_zero
#print axioms PrimePeriods.UP.Full.values_eq
#print axioms PrimePeriods.UP.Full.values_iff
#print axioms PrimePeriods.UP.Full.full_dimension
