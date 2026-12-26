module

public import FiberCuts

@[expose] public section

/-!
Coordinate rearrangement. Replace each section parallel to a fixed axis
by the open interval starting at zero of the same length. Tonelli gives
the volume identity, including on exceptional infinite sections. Iterating
once per axis produces a lower set in the open positive orthant.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Rearrange
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory
open scoped Classical ENNReal
variable {d : ℕ}

lemma initial_volume (r : ℝ≥0∞) :
    volume {z : ℝ | 0 < z ∧ ENNReal.ofReal z < r} = r := by
  by_cases h : r = ⊤
  · subst r
    simp only [ENNReal.ofReal_lt_top, and_true]
    exact Real.volume_Ioi
  have he : {z : ℝ | 0 < z ∧ ENNReal.ofReal z < r} = Ioo 0 r.toReal :=
    Set.ext fun _ => and_congr_right fun hz => ENNReal.ofReal_lt_iff_lt_toReal hz.le h
  rw [he,Real.volume_Ioo,sub_zero,ENNReal.ofReal_toReal h]

lemma press_section (D : Set (Point d)) (x : Point d) (i : Fin d) :
    volume (fiber (press D i) x i) = volume (fiber D x i) := by
  have he : fiber (press D i) x i =
      {z : ℝ | 0 < z ∧ ENNReal.ofReal z < volume (fiber D x i)} := by
    ext z
    simp [fiber,press,Function.update_idem]
  rw [he,initial_volume]

theorem press_volume {D : Set (Point d)} (h : SA ∅ (fun x => x ∈ D)) (i : Fin d) :
    volume (press D i) = volume D := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e : Point (n+1) ≃ᵐ ℝ × Point n := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
    have hm : MeasurePreserving e.symm (volume.prod volume) volume := by
      rw [← Measure.volume_eq_prod]
      exact MeasurePreserving.symm e (volume_preserving_piFinSuccAbove (fun _ => ℝ) i)
    have he (z : ℝ) (u : Point n) : e.symm (z,u) = Function.update (e.symm (0,u)) i z := by
      apply e.injective
      rw [e.apply_symm_apply]
      apply Prod.ext
      · change z = Function.update (e.symm (0,u)) i z i
        rw [Function.update_self]
      · funext j
        change u j = Function.update (e.symm (0,u)) i z (i.succAbove j)
        rw [Function.update_of_ne (i.succAbove_ne j)]
        exact congrArg (fun w : ℝ × Point n => w.2 j) (e.apply_symm_apply (0,u)).symm
    rw [← hm.measure_preimage (measurable (sa_press i h)).nullMeasurableSet,
        ← hm.measure_preimage (measurable h).nullMeasurableSet,
        Measure.prod_apply_symm ((measurable (sa_press i h)).preimage e.symm.measurable),
        Measure.prod_apply_symm ((measurable h).preimage e.symm.measurable)]
    apply lintegral_congr
    intro u
    have eq : (fun z : ℝ => e.symm (z,u)) = fun z =>
        Function.update (e.symm (0,u)) i z := funext fun z => he z u
    rw [Set.preimage_preimage, Set.preimage_preimage,eq]
    exact press_section D (e.symm (0,u)) i

def Down (D : Set (Point d)) (j : Fin d) : Prop :=
  ∀ x ∈ D, 0 < x j ∧ ∀ t, 0 < t → t ≤ x j → Function.update x j t ∈ D

lemma down_press (D : Set (Point d)) (i : Fin d) : Down (press D i) i := by
  intro x hx
  refine ⟨hx.1,fun t ht htx => ?_⟩
  have he : fiber D (Function.update x i t) i = fiber D x i := by
    ext z
    simp [fiber,Function.update_idem]
  simp only [press,mem_ofPred_eq,Function.update_self,he]
  exact ⟨ht,lt_of_le_of_lt (ENNReal.ofReal_le_ofReal htx) hx.2⟩

lemma preserve {D : Set (Point d)} {i j : Fin d} (h : Down D j) (hji : j ≠ i) :
    Down (press D i) j := by
  intro x hx
  obtain ⟨z,hz⟩ := nonempty_of_measure_ne_zero
    (ne_of_gt ((bot_le : (0:ℝ≥0∞) ≤ _).trans_lt hx.2))
  have hj : 0 < x j := by
    simpa only [Function.update_of_ne hji] using (h _ hz).1
  refine ⟨hj,fun t ht htx => ?_⟩
  have hi : Function.update x j t i = x i := Function.update_of_ne hji.symm ..
  refine ⟨by rw [hi]; exact hx.1,?_⟩
  rw [hi]
  refine hx.2.trans_le (measure_mono ?_)
  intro r hr
  change Function.update (Function.update x j t) i r ∈ D
  rw [Function.update_comm hji]
  exact (h _ hr).2 t ht (by rwa [Function.update_of_ne hji])

lemma presses {D : Set (Point d)} (h : SA ∅ (fun x => x ∈ D)) (T : Finset (Fin d)) :
    ∃ B : Set (Point d), SA ∅ (fun x => x ∈ B) ∧ volume B = volume D ∧
      ∀ j ∈ T, Down B j := by
  induction T using Finset.induction_on with
  | empty => exact ⟨D,h,rfl,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨A,hA,hv,hd⟩ := ih
    refine ⟨press A i,sa_press i hA,(press_volume hA i).trans hv,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact down_press A j
    · exact preserve (hd j hj) (by rintro rfl; contradiction)

def Lower (D : Set (Point d)) : Prop :=
  ∀ x ∈ D, (∀ i, 0 < x i) ∧ ∀ y : Point d, (∀ i, 0 < y i) → y ≤ x → y ∈ D

lemma down_lower {D : Set (Point d)} (h : ∀ i, Down D i) : Lower D := by
  intro x hx
  refine ⟨fun i => (h i x hx).1,?_⟩
  suffices hh : ∀ T : Finset (Fin d), ∀ y : Point d, (∀ i, 0 < y i) →
      y ≤ x → (∀ i ∉ T, y i = x i) → y ∈ D from
    fun y hy hle => hh Finset.univ y hy hle (by simp)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro y _ _ he
    rwa [show y = x from funext fun i => he i (by simp)]
  | @insert i T hi ih =>
    intro y hy hl he
    have ha : Function.update y i (x i) ∈ D := by
      apply ih
      · intro j
        by_cases hj : j = i
        · subst j; simpa using (h i x hx).1
        · simpa [hj] using hy j
      · intro j
        by_cases hj : j = i
        · subst j; simp
        · simpa [hj] using hl j
      · intro j hj
        by_cases hji : j = i
        · subst j; simp
        · rw [Function.update_of_ne hji]
          exact he j (by simp [hji,hj])
    simpa using (h i _ ha).2 (y i) (hy i) (by simpa using hl i)

theorem rearrange {D : Set (Point d)} (h : SA ∅ (fun x => x ∈ D)) :
    ∃ B : Set (Point d), SA ∅ (fun x => x ∈ B) ∧ volume B = volume D ∧ Lower B := by
  obtain ⟨B,hB,hv,hd⟩ := presses h Finset.univ
  exact ⟨B,hB,hv,down_lower fun j => hd j (Finset.mem_univ _)⟩

end PrimePeriods.Rearrange
#print axioms PrimePeriods.Rearrange.rearrange
