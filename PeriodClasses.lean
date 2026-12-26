module

public import AlgebraicBranches
public import ChartConvergence
public import FiniteVolumes

@[expose] public section

/-!
The geometric classes. The ordinary class uses rational expressions
over semialgebraic regions. The bounded class uses oriented real charts
with regular forms and properness. The unrestricted class uses Lebesgue
integrals on affine semialgebraic domains with complex absolute convergence.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods

def PeriodClass : Family → Submodule ℚ ℝ
  | .ordinary => KZ.Periods
  | .bounded => Charted.Unconditional
  | .unrestricted => AffineExp.AlgebraicPeriods

theorem lemma4 (C : Family) (x : ℝ) : x ∈ PeriodClass C ↔ ListPeriod C x := by
  cases C with
  | ordinary => rw [PeriodClass,KZ.periods_eq_span,volume_span_iff]
  | bounded => rw [PeriodClass,Charted.unconditional_eq,Charted.naive_iff]
  | unrestricted =>
    rw [PeriodClass,AffineExp.algebraic_eq]
    exact AffineExp.iff_list (by decide : Family.unrestricted ≠ .ordinary) _

theorem nested : PeriodClass .ordinary ≤ PeriodClass .bounded ∧
    PeriodClass .bounded ≤ PeriodClass .unrestricted := by
  constructor
  · intro x hx
    rw [PeriodClass,KZ.periods_eq_span] at hx
    exact (lemma4 _ _).mpr (volume_to_list _ hx)
  · intro x hx
    exact (lemma4 _ _).mpr (list_to_unrestricted ((lemma4 _ _).mp hx))

end PrimePeriods
#print axioms PrimePeriods.lemma4
#print axioms PrimePeriods.nested
