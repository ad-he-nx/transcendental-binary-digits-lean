module

public import PhaseLift

@[expose] public section

/-!
Bounded phase cube integrals give rational combinations of integrals on
closed domains, with proper exponent and constant top form. Together
with the arbitrary-domain theorem this gives all three characterizations.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Regular
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Filter Rearrange CubeForms
open scoped Classical ENNReal
variable {d : ℕ}

theorem piece_mem {p : Piece d} (hp : Admissible .bounded p) : value p ∈ ProperPeriods := by
  let I (x : Point d) := Ico 0 (p.w x)
  let A := cylinder (cube d) I
  let g (z : Point (d+1)) := Real.exp (p.H-p.a (drop z))
  let w (z : Point (d+1)) := osc p.imag (p.b (drop z))
  have ha := interval_sa (Brackets.sa_cube d) p.w
  have hm : MeasurableSet (cube d) := measurableSet_Icc
  have hi := admissible_integrable hp
  obtain ⟨m,M,hp⟩ := hp
  have he (x : Point d) (hx : x ∈ cube d) :
      (∫ t in I x, g (join t x)) = p.w x * Real.exp (p.H-p.a x) := by
    simp only [g,I,drop_join]
    rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ico,sub_zero,
      ENNReal.toReal_ofReal (hp x hx).2.2.1]
  have hi' : IntegrableOn (fun x => ∫ t in I x, g (join t x)) (cube d) := by
    apply hi.congr
    filter_upwards [ae_restrict_mem hm] with x hx
    exact (he x hx).symm
  obtain ⟨hg,h⟩ := fubini hm (fun _ => measurableSet_Ico)
    (Rearrange.measurable ha) (g := g)
    ((measurable_const.sub ((measurable_scalar p.a.sa).comp drop_meas)).exp)
    (fun _ => (Real.exp_pos _).le)
    (fun x _ => by simp only [g,drop_join]; exact integrableOn_const measure_Ico_lt_top.ne)
    hi' (w := w) ((osc_meas p.imag).comp ((measurable_scalar p.b.sa).comp drop_meas))
    (fun _ => osc_bound ..)
  change (∫ z in A, g z * w z) = ∫ x in cube d, ∫ t in I x, g (join t x) * w (join t x) at h
  let a' : SAMap (Point (d+1)) ℝ := ⟨fun z => p.a (drop z),by unfold drop; sadef⟩
  let b' : SAMap (Point (d+1)) ℝ := ⟨fun z => p.b (drop z),by unfold drop; sadef⟩
  have hbox (z : Point (d+1)) (hz : z ∈ A) :
      0 ≤ a' z ∧ 0 ≤ b' z ∧ b' z ≤ M ∧ ∀ j, |z j| ≤ M + (1+a' z)^m := by
    obtain ⟨ha',hb',_,hw,hb,_⟩ := hp _ hz.1
    refine ⟨ha',hb',hb rfl,extend_box ?_ ?_⟩
    · intro i
      rw [abs_of_nonneg (show 0 ≤ drop z i from hz.1.1 i)]
      have hh : 1 ≤ 1 + a' z := le_add_of_nonneg_right ha'
      exact (show drop z i ≤ 1 from hz.1.2 i).trans
        ((one_le_pow₀ hh).trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    · rw [abs_of_nonneg hz.2.1]
      exact hz.2.2.le.trans (hw.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have ht : (∫ z in A, g z * w z) ∈ ProperPeriods :=
    bounded_phase ha a' b' p.H M m p.imag hbox hg
  rw [h] at ht
  have hv := ProperPeriods.smul_mem p.c ht
  rw [Rat.smul_def,← integral_const_mul] at hv
  convert hv using 1
  unfold value
  apply setIntegral_congr_fun hm
  intro x hx
  simp only [g,w,drop_join,I,factor_eq]
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ico,sub_zero,
    ENNReal.toReal_ofReal (hp x hx).2.2.1]
  ring

theorem proper_iff (x : ℝ) : x ∈ ProperPeriods ↔ ListPeriod .bounded x := by
  constructor
  · intro hx
    exact (AffineExp.iff_list (by decide : Family.bounded ≠ .ordinary) x).mp (proper_subset hx)
  · intro hx
    obtain ⟨d,l,hl,rfl⟩ := (CubeForms.iff_list _ _).mpr hx
    clear hx
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.forall_mem_cons] at hl
      rw [List.map_cons,List.sum_cons]
      exact ProperPeriods.add_mem (piece_mem hl.1) (ih hl.2)

theorem proper_eq : ProperPeriods = AffineExp.Periods .bounded := by
  ext x
  exact (proper_iff x).trans (AffineExp.iff_list (by decide) _).symm

end PrimePeriods.Regular
#print axioms PrimePeriods.Regular.proper_iff
#print axioms PrimePeriods.Regular.proper_eq
