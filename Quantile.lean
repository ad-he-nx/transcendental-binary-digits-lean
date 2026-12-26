module

public import SectionLength

@[expose] public section

/-!
The quantile transports the interval with Lebesgue measure back to
the initial fiber. Only finite fibers are used in this lemma.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Rearrange
open Set MeasureTheory Filter
open scoped Classical ENNReal
variable {A : Set ℝ}

def interval (A : Set ℝ) := {t : ℝ | 0 < t ∧ ENNReal.ofReal t < volume A}

lemma prefix_lt {t y : ℝ} (h : ENNReal.ofReal t < volume (Iio y ∩ A)) :
    ∃ b < y, ENNReal.ofReal t < volume (Iio b ∩ A) := by
  let S (b : Iio y) := Iio b.val ∩ A
  have hm : Monotone S := fun _ _ hab => inter_subset_inter_left _ (Iio_subset_Iio hab)
  have he : ⋃ b, S b = Iio y ∩ A := by
    refine Subset.antisymm (iUnion_subset fun b =>
      inter_subset_inter_left _ (Iio_subset_Iio b.property.le)) ?_
    intro z hz
    obtain ⟨b,hb,hb'⟩ := exists_between (show z < y from hz.1)
    exact mem_iUnion.mpr ⟨⟨b,hb'⟩,hb,hz.2⟩
  have hi := tendsto_measure_iUnion_atTop (μ := volume) hm
  rw [he] at hi
  obtain ⟨b,hb⟩ := (hi.eventually (lt_mem_nhds h)).exists
  exact ⟨b,b.property,hb⟩

lemma quant_spec (ha : MeasurableSet A) (hf : volume A ≠ ⊤)
    {t : ℝ} (ht : t ∈ interval A) : QCut A t (quant A t) := by
  let B := {b : ℝ | ENNReal.ofReal t < volume (Iio b ∩ A)}
  have hm : Monotone (fun b : ℝ => Iio b ∩ A) :=
    fun _ _ hab => inter_subset_inter_left _ (Iio_subset_Iio hab)
  have hn : B.Nonempty := by
    have hi := tendsto_measure_iUnion_atTop (μ := volume) hm
    rw [← iUnion_inter,iUnion_Iio,univ_inter] at hi
    exact (hi.eventually (lt_mem_nhds ht.2)).exists
  have hl : BddBelow B := by
    have he : ⋂ b : ℝ, Iio b ∩ A = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun b hb => lt_irrefl b (mem_iInter.mp hb b).1
    have hi := tendsto_measure_iInter_atBot (μ := volume)
      (fun b => (measurableSet_Iio.inter ha).nullMeasurableSet)
      hm ⟨0,ne_top_of_le_ne_top hf (measure_mono inter_subset_right)⟩
    rw [he,measure_empty] at hi
    obtain ⟨y,hy⟩ := (hi.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr ht.1))).exists
    exact ⟨y,fun z hz => le_of_not_gt fun h => hy.not_ge
      (le_trans (le_of_lt hz) (measure_mono (hm h.le)))⟩
  have hcut : QCut A t (sInf B) := by
    intro y
    constructor
    · intro hy
      obtain ⟨b,hb,hby⟩ := exists_lt_of_csInf_lt hn hy
      exact ⟨ht.1,lt_of_lt_of_le hb (measure_mono (hm hby.le))⟩
    · rintro ⟨_,hy⟩
      obtain ⟨b,hb,hb'⟩ := prefix_lt hy
      exact lt_of_le_of_lt (csInf_le hl (show b ∈ B from hb')) hb
  rwa [(quant_eq A t (sInf B)).mpr (Or.inl hcut)]

lemma quant_map (ha : MeasurableSet A) (hf : volume A ≠ ⊤) (hq : Measurable (quant A)) :
    (volume.restrict (interval A)).map (quant A) = volume.restrict A := by
  symm
  apply Measure.ext_of_generateFrom_of_iUnion (range Iio) (fun n => Iio (n:ℝ))
  · exact (BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Iio ℝ)
  · exact isPiSystem_Iio
  · exact eq_univ_of_forall fun x => mem_iUnion.mpr (exists_nat_gt x)
  · exact fun _ => mem_range_self _
  · intro n
    rw [Measure.restrict_apply measurableSet_Iio]
    exact ne_top_of_le_ne_top hf (measure_mono inter_subset_right)
  · rintro _ ⟨b,rfl⟩
    rw [Measure.map_apply hq measurableSet_Iio,Measure.restrict_apply measurableSet_Iio,
      Measure.restrict_apply (hq measurableSet_Iio)]
    have he : (quant A ⁻¹' Iio b) ∩ interval A = interval (Iio b ∩ A) := by
      ext t
      constructor
      · exact fun h => (quant_spec ha hf h.2 b).mp h.1
      · intro h
        have ht : t ∈ interval A := ⟨h.1,h.2.trans_le (measure_mono inter_subset_right)⟩
        exact ⟨(quant_spec ha hf ht b).mpr h,ht⟩
    rw [he]
    exact (initial_volume _).symm

lemma quant_integral (ha : MeasurableSet A) (hf : volume A ≠ ⊤)
    (hq : Measurable (quant A)) {f : ℝ → ℝ} (hm : Measurable f) :
    (∫ t in interval A, f (quant A t)) = ∫ t in A, f t := by
  rw [← integral_map hq.aemeasurable hm.aestronglyMeasurable,quant_map ha hf hq]
end PrimePeriods.Rearrange
#print axioms PrimePeriods.Rearrange.quant_map
