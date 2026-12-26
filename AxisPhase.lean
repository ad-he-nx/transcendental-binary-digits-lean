module

public import PeriodClasses

@[expose] public section

/-!
Reduce a bounded phase on the cube to a multiple of one coordinate.
The extra variable parameterizes a segment from zero to the old phase.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.UP
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Rearrange Grid CubeForms
open scoped Classical ENNReal
variable {d : ℕ} {C : Family}

lemma slice_inner {p : Piece (d+1)} (h : Admissible C p) :
    value p = ∫ x in cube d, ∫ t in Icc (0:ℝ) 1, p.w (join t x) * factor p (join t x) := by
  let e : Point (d+1) ≃ᵐ ℝ × Point d :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last d)
  let f (z : ℝ × Point d) := p.w (join z.1 z.2) * factor p (join z.1 z.2)
  let D := Icc (0:ℝ) 1 ×ˢ cube d
  have he (z : Point (d+1)) : e z = (z (Fin.last d),fun i => z i.castSucc) := by
    change (z (Fin.last d),fun i => z ((Fin.last d).succAbove i)) = _
    rw [Fin.succAbove_last]
  have hD : e ⁻¹' D = cube (d+1) := by
    ext z
    simp only [mem_preimage,D,he,mem_prod,cube,mem_Icc,Pi.le_def,
      Pi.zero_apply,Fin.forall_fin_succ']
    tauto
  have hh (z : Point (d+1)) : join (e z).1 (e z).2 = z := by
    rw [he]
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [join]
  have hf : f ∘ e = fun x => p.w x * factor p x := by
    ext z
    simp only [Function.comp_apply,f,hh]
  have hm : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last d)
  have hi : IntegrableOn f D :=
    (hm.integrableOn_comp_preimage e.measurableEmbedding).mp
      (by rw [hD,hf]; exact score_integrable h)
  have hi' : Integrable f ((volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict (cube d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hi
  calc
    _ = ∫ z in D, f z := by
      rw [value,← hm.setIntegral_preimage_emb e.measurableEmbedding f D,hD,← hf]
      rfl
    _ = _ := by
      have hh := integral_prod_symm f hi'
      rw [Measure.prod_restrict,← Measure.volume_eq_prod] at hh
      exact hh

/-- Integrate a masked oscillatory factor on the unit interval. -/
lemma segment_osc (imag : Bool) (k : ℝ) {b L : ℝ}
    (hb : 0 ≤ b) (hL : 0 < L) (hbL : b ≤ L) :
    (∫ t in Icc (0 : ℝ) 1, if L*t < b then k * (L * osc imag (L*t)) else 0)
      = k * (if imag then 1 - Real.cos b else Real.sin b) := by
  have he : (fun t : ℝ => if L*t < b then k * (L * osc imag (L*t)) else 0) =
      (Iio (b/L)).indicator (fun t => k * (L * osc imag (L*t))) := by
    funext t
    simp only [Set.indicator, mem_Iio, lt_div_iff₀ hL, mul_comm t L]
  have hs : Icc (0:ℝ) 1 ∩ Iio (b/L) = Ico 0 (b/L) := by
    ext t
    simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.le.trans ((div_le_one hL).mpr hbL)⟩,h.2⟩⟩
  rw [he, setIntegral_indicator measurableSet_Iio, hs, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (div_nonneg hb hL.le),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← smul_eq_mul L, intervalIntegral.smul_integral_comp_mul_left, mul_zero,
    mul_div_cancel₀ _ hL.ne']
  cases imag <;> simp [osc, integral_sin, integral_cos]

def axisPiece (p : Piece d) (L : ℕ) (imag : Bool) : Piece (d+1) :=
  ⟨p.c * L,
    ⟨fun z => if (L : ℝ)*z (Fin.last d) < p.b (drop z) then p.w (drop z) else 0,
      by unfold drop; sadef⟩,
    ⟨fun z => p.a (drop z),by unfold drop; sadef⟩,
    ⟨fun z => (L : ℝ)*z (Fin.last d),by sadef⟩,p.H,imag⟩

lemma axisPiece_ok {p : Piece d} (hp : Admissible .bounded p) (L : ℕ) (imag : Bool) :
    Admissible .bounded (axisPiece p L imag) := by
  obtain ⟨m,M,h⟩ := hp
  refine ⟨m,L,?_⟩
  intro z hz
  obtain ⟨ha,_,hw,hw',_,_⟩ := h _ (drop_mem hz)
  have hl : 0 ≤ z (Fin.last d) := hz.1 _
  have hr : z (Fin.last d) ≤ 1 := hz.2 _
  refine ⟨ha, mul_nonneg (Nat.cast_nonneg L) hl, ?_, ?_, ?_, ?_⟩
  · simp only [axisPiece]
    split <;> positivity
  · simp only [axisPiece]
    split
    · exact hw'
    · positivity
  · intro _
    exact mul_le_of_le_one_right (Nat.cast_nonneg L) hr
  · intro he
    contradiction

def zeroPhase (p : Piece d) : Piece d := {p with b := ⟨fun _ => 0, by sadef⟩, imag := false}

lemma zeroPhase_ok {p : Piece d} (hp : Admissible .bounded p) :
    Admissible .bounded (zeroPhase p) := by
  obtain ⟨m,M,h⟩ := hp
  refine ⟨m,0,?_⟩
  intro x hx
  obtain ⟨ha,_,hw,hw',_,_⟩ := h x hx
  exact ⟨ha,le_rfl,hw,hw',fun _ => (Nat.cast_zero.symm.le),fun he => by contradiction⟩

lemma axisPiece_inner (p : Piece d) (L : ℕ) (imag : Bool) (x : Point d)
    (hb : 0 ≤ p.b x) (hL : 0 < (L : ℝ)) (hbL : p.b x ≤ L) :
    (∫ t in Icc (0:ℝ) 1, (axisPiece p L imag).w (join t x) *
        factor (axisPiece p L imag) (join t x)) =
     p.w x * (p.c : ℝ) * Real.exp (p.H - p.a x) *
       (if imag then 1 - Real.cos (p.b x) else Real.sin (p.b x)) := by
  rw [← segment_osc imag _ hb hL hbL]
  apply integral_congr_ae
  filter_upwards with t
  simp only [factor_eq,axisPiece,drop_join,join_last,Rat.cast_mul,Rat.cast_natCast]
  split <;> ring

/-- For a subspace to contain all bounded cube integrals it suffices to
handle pieces whose phase is a natural multiple of one coordinate. -/
theorem phase_reduce (V : Submodule ℚ ℝ)
    (hV : ∀ {d : ℕ} (p : Piece d), Admissible .bounded p → ∀ (i : Fin d) (B : ℕ),
      (∀ x ∈ cube d, p.b x = (B:ℝ) * x i) → value p ∈ V)
    {d : ℕ} (p : Piece d) (hp : Admissible .bounded p) : value p ∈ V := by
  obtain ⟨m,M,h⟩ := hp
  have hp : Admissible .bounded p := ⟨m,M,h⟩
  let L := M+1
  have hL : 0 < (L : ℝ) := by unfold L; positivity
  have hbound (x : Point d) (hx : x ∈ cube d) : p.b x ≤ L :=
    ((h x hx).2.2.2.2.1 rfl).trans (Nat.cast_le.mpr (Nat.le_succ M))
  have hmem (imag : Bool) : value (axisPiece p L imag) ∈ V :=
    hV _ (axisPiece_ok hp L imag) (Fin.last d) L (fun _ _ => rfl)
  have hc : MeasurableSet (cube d) := measurableSet_Icc
  cases e : p.imag
  · have hz := zeroPhase_ok hp
    have hzV : value (zeroPhase p) ∈ V := by
      rw [← pad_value hz]
      exact hV _ (pad_ok hz) (Fin.last d) 0 (fun x _ => by simp [pad,zeroPhase])
    have he : value (axisPiece p L true) = value (zeroPhase p) - value p := by
      rw [slice_inner (axisPiece_ok hp L true),value,value,
        ← integral_sub (score_integrable hz) (score_integrable hp)]
      apply setIntegral_congr_fun hc
      intro x hx
      dsimp only
      rw [axisPiece_inner p L true x (h x hx).2.1 hL (hbound x hx),factor_eq,factor_eq]
      simp only [zeroPhase,osc,e,ite_true,Bool.false_eq_true,ite_false,Real.cos_zero]
      ring
    have hh := V.sub_mem hzV (hmem true)
    rwa [he,sub_sub_cancel] at hh
  · have he : value (axisPiece p L false) = value p := by
      rw [slice_inner (axisPiece_ok hp L false),value]
      apply setIntegral_congr_fun hc
      intro x hx
      dsimp only
      rw [axisPiece_inner p L false x (h x hx).2.1 hL (hbound x hx),factor_eq]
      simp only [osc,e,ite_true,Bool.false_eq_true,ite_false]
      ring
    exact he ▸ hmem false

end PrimePeriods.UP
#print axioms PrimePeriods.UP.phase_reduce
