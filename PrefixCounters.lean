module

public import PrefixTrans
public import Mathlib.Logic.Equiv.List
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-!
# Monotone finite-prefix searches

Stage h checks the first h natural-number codes and the first h questions.
The counter is the least code still eligible, or h when none survive.
Malformed codes are never eligible. The questions are numbered from zero,
so a comparison at positive precision m occurs at index m - 1.
-/

set_option autoImplicit false

namespace PrimePeriods.UP

open Finset Filter Polynomial

section FiniteSearch

variable {α : Type*} [Encodable α] (T : α → ℕ → Prop) [∀ a n, Decidable (T a n)]

def eligible (h k : ℕ) : Prop :=
  match Encodable.decode (α := α) k with
  | none => False
  | some a => ∀ n ∈ range h, T a n

instance (h k : ℕ) : Decidable (eligible T h k) := by
  unfold eligible
  cases Encodable.decode (α := α) k <;> infer_instance

def candidates (h : ℕ) :=
  insert h ((range h).filter (eligible T h))

lemma candidates_ne (h : ℕ) : (candidates T h).Nonempty :=
  ⟨h, mem_insert_self _ _⟩

/-- All searches at stage h are finite, even if there is no valid code at all. -/
def prefixCounter (h : ℕ) : ℕ :=
  (candidates T h).min' (candidates_ne T h)

theorem prefixCounter_le (h : ℕ) : prefixCounter T h ≤ h :=
  min'_le (candidates T h) _ (mem_insert_self _ _)

@[simp] theorem prefixCounter_zero : prefixCounter T 0 = 0 :=
  Nat.eq_zero_of_le_zero (prefixCounter_le T 0)

private lemma counter_spec (h : ℕ) :
    prefixCounter T h = h ∨ eligible T h (prefixCounter T h) := by
  have hh : prefixCounter T h ∈ candidates T h := min'_mem _ _
  rcases mem_insert.mp hh with he | hm
  · exact Or.inl he
  · exact Or.inr (mem_filter.mp hm).2

private lemma counter_le_of_eligible {h k : ℕ} (hk : eligible T h k) :
    prefixCounter T h ≤ k := by
  rcases lt_or_ge k h with hlt | hge
  · exact min'_le (candidates T h) k (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr hlt, hk⟩))
  · exact (prefixCounter_le T h).trans hge

omit [∀ a n, Decidable (T a n)] in
private lemma eligible_earlier {g h k : ℕ} (hgh : g ≤ h) :
    eligible T h k → eligible T g k := by
  unfold eligible
  cases Encodable.decode (α := α) k with
  | none => exact id
  | some a =>
    intro he n hn
    exact he n (mem_range.mpr ((mem_range.mp hn).trans_le hgh))

theorem prefixCounter_mono : Monotone (prefixCounter T) := by
  intro g h hgh
  rcases counter_spec T h with he | he
  · rw [he]
    exact (prefixCounter_le T g).trans hgh
  · exact counter_le_of_eligible T (eligible_earlier T hgh he)

theorem prefixCounter_congr (U : α → ℕ → Prop) [∀ a n, Decidable (U a n)]
    {h : ℕ} (he : ∀ a n, n < h → (T a n ↔ U a n)) :
    prefixCounter T h = prefixCounter U h := by
  have hp (k : ℕ) : eligible T h k ↔ eligible U h k := by
    unfold eligible
    cases Encodable.decode (α := α) k with
    | none => exact Iff.rfl
    | some a => exact forall_congr' fun n => forall_congr' fun hn => he a n (mem_range.mp hn)
  have hc : candidates T h = candidates U h := by
    ext k
    simp only [candidates, mem_insert, mem_filter, hp]
  unfold prefixCounter
  congr 1

private lemma bound_of_witness (a : α) (ha : ∀ n, T a n) (h : ℕ) :
    prefixCounter T h ≤ Encodable.encode a := by
  apply counter_le_of_eligible
  unfold eligible
  rw [Encodable.encodek]
  exact fun n _ => ha n

private lemma escapes (hf : ∀ a, ∃ n, ¬ T a n) (B : ℕ) :
    ∃ h, B ≤ prefixCounter T h := by
  induction B with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨g, hg⟩ := ih
    have hex : ∃ t, ¬ eligible T t B := by
      unfold eligible
      cases Encodable.decode (α := α) B with
      | none => exact ⟨0, id⟩
      | some a =>
        obtain ⟨n, hn⟩ := hf a
        exact ⟨n+1, fun hs => hn (hs n (mem_range.mpr (Nat.lt_succ_self _)))⟩
    obtain ⟨t, ht⟩ := hex
    let h := g + t + B + 1
    have hgh : g ≤ h := by unfold h; omega
    have hth : t ≤ h := by unfold h; omega
    have hBh : B < h := by unfold h; omega
    have hlo := hg.trans (prefixCounter_mono T hgh)
    refine ⟨h, lt_of_le_of_ne hlo ?_⟩
    intro he
    rcases counter_spec T h with hh | hh
    · exact (ne_of_lt hBh) (he.trans hh)
    · rw [← he] at hh
      exact ht (eligible_earlier T hth hh)

theorem prefixCounter_bounded_iff :
    (∃ B, ∀ h, prefixCounter T h ≤ B) ↔ ∃ a, ∀ n, T a n := by
  constructor
  · rintro ⟨B,hB⟩
    by_contra hn
    push Not at hn
    obtain ⟨h,hh⟩ := escapes T hn (B+1)
    exact (Nat.not_succ_le_self B) (hh.trans (hB h))
  · rintro ⟨a,ha⟩
    exact ⟨_, bound_of_witness T a ha⟩

theorem prefixCounter_tendsto_iff :
    Tendsto (prefixCounter T) atTop atTop ↔ ∀ a, ∃ n, ¬ T a n := by
  constructor
  · intro ht a
    by_contra hn
    push Not at hn
    obtain ⟨h,hh⟩ := (tendsto_atTop.mp ht (Encodable.encode a + 1)).exists
    exact (Nat.not_succ_le_self _) (hh.trans (bound_of_witness T a hn h))
  · exact fun hf => (prefixCounter_mono T).tendsto_atTop_atTop (escapes T hf)

theorem prefixCounter_unbounded_iff :
    (∀ B, ∃ h, B < prefixCounter T h) ↔ ∀ a, ∃ n, ¬ T a n := by
  constructor
  · intro hu
    apply (prefixCounter_tendsto_iff T).mp
    apply (prefixCounter_mono T).tendsto_atTop_atTop
    intro B
    obtain ⟨h,hh⟩ := hu B
    exact ⟨h,hh.le⟩
  · exact fun hf B => escapes T hf (B+1)

end FiniteSearch

namespace PolyCode

/-- A list stores coefficients in ascending order, with zeros allowed at the end. -/
def coeff (a : List ℤ) (j : ℕ) : ℤ := a[j]?.getD 0

/-- The mathematical interpretation of a code. The executable search below
works on lists directly and never needs to construct a Mathlib polynomial. -/
noncomputable def polynomial (a : List ℤ) : ℤ[X] :=
  ∑ j ∈ range a.length, monomial j (coeff a j)

lemma coeff_beyond {a : List ℤ} {j : ℕ} (hj : a.length ≤ j) :
    coeff a j = 0 := by
  simp [coeff, List.getElem?_eq_none hj]

@[simp] lemma polynomial_coeff (a : List ℤ) (j : ℕ) :
    (polynomial a).coeff j = coeff a j := by
  unfold polynomial
  rw [finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply, sum_ite_eq', mem_range]
  split
  · rfl
  · exact (coeff_beyond (by omega)).symm

lemma polynomial_surjective : Function.Surjective polynomial := by
  intro P
  refine ⟨List.ofFn (fun j : Fin (P.natDegree + 1) => P.coeff j), ?_⟩
  ext j
  rw [polynomial_coeff, coeff, List.getElem?_ofFn]
  split
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

def allZero (a : List ℤ) : Prop :=
  ∀ j ∈ range a.length, coeff a j = 0

instance (a : List ℤ) : Decidable (allZero a) := by
  unfold allZero
  infer_instance

lemma allZero_iff (a : List ℤ) : allZero a ↔ polynomial a = 0 := by
  constructor
  · intro ha
    ext j
    rw [polynomial_coeff, coeff_zero]
    rcases lt_or_ge j a.length with hj | hj
    · exact ha j (mem_range.mpr hj)
    · exact coeff_beyond hj
  · intro hp j _
    rw [← polynomial_coeff, hp, coeff_zero]

def sumCode (a : List ℤ) (f : ℕ → ℤ → ℚ) : ℚ :=
  ∑ j ∈ range a.length, f j (coeff a j)

lemma sumCode_eq (a : List ℤ) (f : ℕ → ℤ → ℚ) (hf : ∀ j, f j 0 = 0) :
    sumCode a f =
    ∑ j ∈ range ((polynomial a).natDegree + 1), f j ((polynomial a).coeff j) := by
  unfold sumCode
  simp only [polynomial_coeff]
  rcases le_total a.length ((polynomial a).natDegree + 1) with h | h
  · apply sum_subset (range_mono h)
    intro j _ hj
    rw [coeff_beyond (not_lt.mp (mt mem_range.mpr hj)), hf]
  · symm
    apply sum_subset (range_mono h)
    intro j _ hj
    have hle := not_lt.mp (mt mem_range.mpr hj)
    rw [← polynomial_coeff, coeff_eq_zero_of_natDegree_lt (by omega), hf]

open TransTest

def value (a : List ℤ) (w : ℚ × ℚ) : ℚ × ℚ :=
  (sumCode a (fun j c => (c : ℚ) * (pairPow w j).1),
   sumCode a (fun j c => (c : ℚ) * (pairPow w j).2))

def slope (a : List ℤ) (L : ℚ) : ℚ :=
  sumCode a (fun j c => (j : ℚ) * |(c : ℚ)| * L ^ (j-1))

lemma value_eq (a : List ℤ) (w : ℚ × ℚ) :
    value a w = evalPair (polynomial a) w := by
  unfold value evalPair
  rw [sumCode_eq _ _ (by intro j; simp), sumCode_eq _ _ (by intro j; simp)]

lemma slope_eq (a : List ℤ) (L : ℚ) :
    slope a L = slopeBound (polynomial a) L := by
  unfold slope slopeBound
  rw [sumCode_eq _ _ (by intro j; simp)]

/-- A zero polynomial is skipped. Otherwise index n tests precision n+1. -/
def evidence (r i : ℕ → ℤ) (a : List ℤ) (n : ℕ) : Prop :=
  let v := value a (point r i (n+1))
  allZero a ∨ (2 / (2 : ℚ)^(n+1) * slope a (radius r i))^2 < v.1^2 + v.2^2

instance (r i : ℕ → ℤ) (a : List ℤ) (n : ℕ) : Decidable (evidence r i a n) := by
  unfold evidence
  infer_instance

theorem evidence_iff (r i : ℕ → ℤ) (a : List ℤ) (n : ℕ) :
    evidence r i a n ↔ polynomial a = 0 ∨ passes r i (polynomial a) (n+1) := by
  simp only [evidence, allZero_iff, value_eq, slope_eq, passes]

end PolyCode

theorem TransTest.passes_congr {r i r' i' : ℕ → ℤ} (P : ℤ[X]) (m : ℕ)
    (hr : ∀ k ≤ max m 1, r k = r' k) (hi : ∀ k ≤ max m 1, i k = i' k) :
    TransTest.passes r i P m ↔ TransTest.passes r' i' P m := by
  simp only [TransTest.passes, TransTest.point, TransTest.radius,
    hr 1 (le_max_right _ _), hi 1 (le_max_right _ _), hr m (le_max_left _ _),
    hi m (le_max_left _ _)]

/-- Count the initial polynomial codes for which nonvanishing has already
been certified (or which are invalid or zero), capped at stage h. -/
def transCounter (r i : ℕ → ℤ) : ℕ → ℕ :=
  prefixCounter (fun a n => ¬ PolyCode.evidence r i a n)

theorem transCounter_mono (r i : ℕ → ℤ) : Monotone (transCounter r i) :=
  prefixCounter_mono _

@[simp] theorem transCounter_zero (r i : ℕ → ℤ) : transCounter r i 0 = 0 :=
  prefixCounter_zero _

/-- At stage h the search consumes only prefixes numbered 1 through h. -/
theorem transCounter_congr {r i r' i' : ℕ → ℤ} {h : ℕ}
    (hr : ∀ k, 1 ≤ k → k ≤ h → r k = r' k)
    (hi : ∀ k, 1 ≤ k → k ≤ h → i k = i' k) :
    transCounter r i h = transCounter r' i' h := by
  apply prefixCounter_congr
  intro a n hn
  simp only [PolyCode.evidence, TransTest.point, TransTest.radius, hr 1 le_rfl (by omega),
    hi 1 le_rfl (by omega), hr (n+1) (by omega) hn, hi (n+1) (by omega) hn]

theorem transCounter_tendsto_iff (r i : ℕ → ℤ) :
    Tendsto (transCounter r i) atTop atTop ↔ TransTest r i := by
  unfold transCounter
  rw [prefixCounter_tendsto_iff]
  simp only [not_not, PolyCode.evidence_iff]
  constructor
  · intro hs P hP
    obtain ⟨a, rfl⟩ := PolyCode.polynomial_surjective P
    obtain ⟨n, hn⟩ := hs a
    exact ⟨n+1, Nat.succ_pos _, hn.resolve_left hP⟩
  · intro ht a
    by_cases hz : PolyCode.polynomial a = 0
    · exact ⟨0, Or.inl hz⟩
    obtain ⟨m, hm, hp⟩ := ht _ hz
    cases m with
    | zero => omega
    | succ n => exact ⟨n, Or.inr hp⟩

theorem transCounter_iff (z : ℂ) :
    Tendsto (transCounter (reDigit z) (imDigit z)) atTop atTop ↔ Transcendental ℚ z :=
  (transCounter_tendsto_iff _ _).trans (transTest_iff z)

theorem transCounter_bounded_iff (z : ℂ) :
    (∃ B, ∀ h, transCounter (reDigit z) (imDigit z) h ≤ B) ↔ IsAlgebraic ℚ z := by
  have hh := not_congr (transCounter_iff z)
  rw [transCounter, prefixCounter_tendsto_iff, ← prefixCounter_unbounded_iff, Transcendental] at hh
  push Not at hh
  exact hh

end PrimePeriods.UP

#print axioms PrimePeriods.UP.prefixCounter_bounded_iff
#print axioms PrimePeriods.UP.prefixCounter_tendsto_iff
#print axioms PrimePeriods.UP.transCounter_congr
#print axioms PrimePeriods.UP.transCounter_iff
#print axioms PrimePeriods.UP.transCounter_bounded_iff
