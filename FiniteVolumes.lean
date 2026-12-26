module

public import PowerChart

@[expose] public section

/-!
Compactification for all finite semialgebraic volumes, and hence for
absolutely integrable rational data of arbitrary dimension.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Rearrange
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory CubeForms
open scoped Classical ENNReal
variable {d : ℕ} {D : Set (Point d)}

theorem bounded_integral (hs : SA ∅ (fun x => x ∈ D)) (hD : D ⊆ cube d)
    {f : Point d → ℝ} (hf : SA ∅ f) {M : ℕ} (hm : 0 < M)
    (hb : ∀ x ∈ D, 0 ≤ f x ∧ f x ≤ M) :
    (∫ x in D, f x) ∈ VolumeSpan := by
  let s : SAMap (Point d) Prop := ⟨_,hs⟩
  let g : SAMap (Point d) ℝ := ⟨_,hf⟩
  let w : SAMap (Point d) ℝ := ⟨fun x => if s x then g x / (M:ℝ) else 0,by sadef⟩
  let z : SAMap (Point d) ℝ := ⟨fun _ => 0,by sadef⟩
  let p : Piece d := ⟨M,w,z,z,0,false⟩
  have hp : (0:ℝ) < M := by exact_mod_cast hm
  have ha : Admissible .ordinary p := by
    refine ⟨0,0,fun x _ => ?_⟩
    change 0 ≤ (0:ℝ) ∧ 0 ≤ (0:ℝ) ∧ 0 ≤ w x ∧ w x ≤ (1+(0:ℝ))^0 ∧ _
    refine ⟨le_rfl,le_rfl,?_,?_,by simp [p,z]⟩
    · change 0 ≤ if x ∈ D then f x / (M:ℝ) else 0
      split
      · exact div_nonneg (hb x ‹_›).1 hp.le
      · exact le_rfl
    · change (if x ∈ D then f x / (M:ℝ) else 0) ≤ _
      rw [pow_zero]
      split
      · exact (div_le_one hp).mpr (hb x ‹_›).2
      · exact zero_le_one
  have hv : value p = ∫ x in D, f x := by
    have he : (fun x => p.w x * factor p x) = D.indicator f := by
      funext x
      have hw : p.w x = if x ∈ D then f x / (M:ℝ) else 0 := rfl
      rw [hw]
      by_cases hx : x ∈ D
      · rw [ite_eq_left hx,Set.indicator_of_mem hx]
        simp [factor,p,z,div_mul_cancel₀ _ hp.ne']
      · rw [ite_eq_right hx,zero_mul,Set.indicator_of_notMem hx]
    rw [value,he,setIntegral_indicator (measurable hs),inter_eq_self_of_subset_right hD]
  apply (ordinary_iff _).mp
  exact ⟨d,[p],by simpa using ha,by simp [hv]⟩

theorem lower_volume (hs : SA ∅ (fun x => x ∈ D)) (hl : Lower D) (hf : volume D ≠ ⊤) :
    volume.real D ∈ VolumeSpan := by
  obtain ⟨N,hN,M,hM,h⟩ := bounded_jac hs hl hf
  rw [← integral hN hs hl]
  refine bounded_integral (sa_pull N hs) ?_ ?_ hM
    (fun x hx => ⟨(jac_pos hN hx.1).le,h x hx⟩)
  · intro x hx
    exact ⟨fun i => (hx.1 i).1.le,fun i => (hx.1 i).2.le⟩
  · unfold jac slope v
    sadef

theorem volume_span (hs : SA ∅ (fun x => x ∈ D)) (hf : volume D ≠ ⊤) :
    volume.real D ∈ VolumeSpan := by
  obtain ⟨B,hB,hv,hl⟩ := rearrange hs
  rw [measureReal_def,← hv]
  exact lower_volume hB hl (hv ▸ hf)

end PrimePeriods.Rearrange

namespace PrimePeriods.KZ
open MeasureTheory Grid Rearrange
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open scoped Classical ENNReal

theorem finite_span {a : ℝ} (ha : FiniteVolume a) : a ∈ VolumeSpan := by
  obtain ⟨d,hd,s,hi,rfl⟩ := ha
  have hs : SA ∅ (fun x => x ∈ region s) :=
    (Brackets.sa_test s).comp (show SA ∅ (fun x : Point d => (x,(0:ℝ))) by sadef)
  have he : indicator s = (region s).indicator (fun _ => (1:ℝ)) := by
    ext x
    by_cases h : x ∈ region s
    · rw [Set.indicator_of_mem h]
      change s.run x 0 = true at h
      simp [indicator,bit,h]
    · rw [Set.indicator_of_notMem h]
      change ¬s.run x 0 = true at h
      simp [indicator,bit,h]
  have hf : volume (region s) ≠ ⊤ := by
    have h := hi.measure_ge_lt_top (show (0:ℝ) < 1 by norm_num)
    refine (lt_of_le_of_lt (measure_mono ?_) h).ne
    intro x hx
    change s.run x 0 = true at hx
    simp [indicator,bit,hx]
  rw [he,integral_indicator (measurable hs),
    setIntegral_const,smul_eq_mul,mul_one]
  exact volume_span hs hf

theorem periods_eq_span : Periods = VolumeSpan := by
  apply le_antisymm _ volume_le_periods
  rw [periods_eq_volumes]
  exact Submodule.span_le.mpr fun _ h => finite_span h

theorem compactification : Compactification := periods_iff_compactification.mp periods_eq_span

theorem period_fast {a : ℝ} (ha : a ∈ Periods) : Machine.Fast a :=
  Machine.period_fast compactification ha

end PrimePeriods.KZ
end
#print axioms PrimePeriods.KZ.periods_eq_span
#print axioms PrimePeriods.KZ.compactification
#print axioms PrimePeriods.KZ.period_fast
