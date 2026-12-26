module

public import AxisRate
public import BlockEncoding
public import PrefixCounters
public import SingleKZ
public import RealCHH

@[expose] public section

/-!
# Integral witnesses, rational arrays and binary digits

The predicates on the left start with integration. The right sides use
finite codes and prefixes of two signed binary expansions. No statement
requires an oracle for the validity of a code or for transcendence.
-/

set_option autoImplicit false
namespace PrimePeriods.UP
open Filter
open scoped Topology

/-- False selects an ordinary integral for each component. True selects
one complex integral on an oriented real presentation, as in RealCHH. -/
def member (e : Bool) (z : ℂ) : Prop :=
  if e then z ∈ CHH.Values else KZ.Integral z.re ∧ KZ.Integral z.im

theorem member_iff (e : Bool) (z : ℂ) :
    member e z ↔ z.re ∈ PeriodClass (mode e) ∧ z.im ∈ PeriodClass (mode e) := by
  cases e
  · exact and_congr (single_kz _) (single_kz _)
  · exact CHH.values_iff z

/-- Either component can have a different finite list of blocks. -/
theorem grid_equivalence (e : Bool) (z : ℂ) :
    member e z ↔ ∃ l k : List Block, Tendsto (fun n =>
      (sampleQ e l n : ℂ) + (sampleQ e k n : ℂ) * Complex.I) atTop (𝓝 z) := by
  rw [member_iff, grid_iff, grid_iff]
  have aux (l k : List Block) : Tendsto (fun n =>
      (sampleQ e l n : ℂ) + (sampleQ e k n : ℂ) * Complex.I) atTop (𝓝 z) ↔
      Tendsto (fun n => (sampleQ e l n : ℝ)) atTop (𝓝 z.re) ∧
      Tendsto (fun n => (sampleQ e k n : ℝ)) atTop (𝓝 z.im) := by
    constructor
    · intro h
      constructor
      · simpa [Function.comp_def] using (Complex.continuous_re.tendsto z).comp h
      · simpa [Function.comp_def] using (Complex.continuous_im.tendsto z).comp h
    · rintro ⟨hl,hk⟩
      have hh := ((Complex.continuous_ofReal.tendsto _).comp hl).add
        (((Complex.continuous_ofReal.tendsto _).comp hk).mul_const Complex.I)
      simpa only [Function.comp_def, Complex.re_add_im, Complex.ofReal_ratCast] using hh
  simp_rw [aux]
  exact ⟨fun ⟨⟨l,hl⟩,⟨k,hk⟩⟩ => ⟨l,k,hl,hk⟩,fun ⟨l,k,hl,hk⟩ => ⟨⟨l,hl⟩,⟨k,hk⟩⟩⟩

abbrev Code := Witness × Witness

def compareAt (e : Bool) (r i : ℕ → ℤ) (w : Code) (n : ℕ) : Prop :=
  passes e r w.1 n ∧ passes e i w.2 n

instance (e : Bool) (r i : ℕ → ℤ) (w : Code) (n : ℕ) :
    Decidable (compareAt e r i w n) := by unfold compareAt; infer_instance

/-- Any approximations of the two scaled coordinates to within one unit
work here, including noncanonical names for dyadic rationals. -/
theorem prefix_equivalence (e : Bool) (z : ℂ) {r i : ℕ → ℤ}
    (hr : Tracks z.re r) (hi : Tracks z.im i) :
    member e z ↔ ∃ w, ∀ n, compareAt e r i w n := by
  rw [member_iff, ← digit_iff e hr, ← digit_iff e hi]
  exact ⟨fun ⟨⟨a,ha⟩,⟨b,hb⟩⟩ => ⟨(a,b),fun n => ⟨ha n,hb n⟩⟩,
    fun ⟨w,hw⟩ => ⟨⟨w.1,fun n => (hw n).1⟩,⟨w.2,fun n => (hw n).2⟩⟩⟩

def periodCounter (e : Bool) (r i : ℕ → ℤ) : ℕ → ℕ :=
  prefixCounter (compareAt e r i)

theorem periodCounter_mono (e : Bool) (r i : ℕ → ℤ) :
    Monotone (periodCounter e r i) := prefixCounter_mono _

theorem periodCounter_congr (e : Bool) {r i r' i' : ℕ → ℤ} {h : ℕ}
    (hr : ∀ k, k < h → r k = r' k) (hi : ∀ k, k < h → i k = i' k) :
    periodCounter e r i h = periodCounter e r' i' h := by
  apply prefixCounter_congr
  intro w n hn
  simp only [compareAt,passes,hr n hn,hi n hn]

theorem bounded_iff (e : Bool) (z : ℂ) {r i : ℕ → ℤ}
    (hr : Tracks z.re r) (hi : Tracks z.im i) :
    (∃ B, ∀ h, periodCounter e r i h ≤ B) ↔ member e z :=
  (prefixCounter_bounded_iff _).trans (prefix_equivalence e z hr hi).symm

theorem divergence_iff (e : Bool) (z : ℂ) {r i : ℕ → ℤ}
    (hr : Tracks z.re r) (hi : Tracks z.im i) :
    Tendsto (periodCounter e r i) atTop atTop ↔ ¬ member e z := by
  rw [periodCounter,prefixCounter_tendsto_iff,prefix_equivalence e z hr hi]
  push Not
  rfl

/-- A classification of the transcendental members by two monotone,
executable counters. Their values at h depend only on indices 0 through h. -/
theorem classification (e : Bool) (z : ℂ) :
    (Transcendental ℚ z ∧ member e z) ↔
    Tendsto (transCounter (reDigit z) (imDigit z)) atTop atTop ∧
      ∃ B, ∀ h, periodCounter e (reDigit z) (imDigit z) h ≤ B :=
  and_congr (transCounter_iff z).symm (bounded_iff e z (floor_tracks _) (floor_tracks _)).symm

theorem ordinary_classification (z : ℂ) :
    (Transcendental ℚ z ∧ KZ.Integral z.re ∧ KZ.Integral z.im) ↔
    Tendsto (transCounter (reDigit z) (imDigit z)) atTop atTop ∧
      ∃ B, ∀ h, periodCounter false (reDigit z) (imDigit z) h ≤ B :=
  classification false z

theorem exponential (z : ℂ) :
    (Transcendental ℚ z ∧ ∃ d n m, ∃ q : CHH.Integral d n m, q.value = z) ↔
    Tendsto (transCounter (reDigit z) (imDigit z)) atTop atTop ∧
      ∃ B, ∀ h, periodCounter true (reDigit z) (imDigit z) h ≤ B :=
  classification true z

end PrimePeriods.UP
#print axioms PrimePeriods.UP.grid_equivalence
#print axioms PrimePeriods.UP.ordinary_classification
#print axioms PrimePeriods.UP.exponential
