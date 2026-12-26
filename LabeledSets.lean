module

public import WeightedPress

@[expose] public section

/-!
For a semialgebraic one-parameter family of finite volumes we can
rearrange uniformly. The resulting label map is jointly semialgebraic.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Rearrange
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory CubeForms
open scoped Classical ENNReal
variable {d : ℕ} {D E : ℝ → Set (Point d)}

def Tame (D : ℝ → Set (Point d)) := SA ∅ (fun z : Point d × ℝ => z.1 ∈ D z.2)

lemma Tame.meas (h : Tame D) (t : ℝ) : MeasurableSet (D t) := by
  let A := {x : Point (d+1) | drop x ∈ D (x (Fin.last d))}
  have hA : SA ∅ (fun x => x ∈ A) := by
    have hh := SA.comp h (show SA ∅ (fun x : Point (d+1) => (drop x,x (Fin.last d))) by unfold drop; sadef)
    exact hh
  have he : join t ⁻¹' A = D t := by ext x; simp [A,drop_join,join_last]
  have hj : Measurable (join (d := d) t) := by
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [join,Fin.snoc_castSucc,Fin.snoc_last]
    · exact measurable_const
    · exact measurable_pi_apply _
  exact he ▸ (measurable hA).preimage hj

lemma Tame.joint (h : Tame D) : MeasurableSet {z : Point d × ℝ | z.1 ∈ D z.2} := by
  let f : SAMap (Point d × ℝ) Prop := ⟨_,h⟩
  have hs : SA ∅ (fun z : Point d × ℝ => if f z then (1:ℝ) else 0) := by sadef
  have hm := measurableSet_lt (measurable_const (a := (0:ℝ))) (measurable_param hs)
  have he : {z | 0 < if f z then (1:ℝ) else 0} = {z : Point d × ℝ | z.1 ∈ D z.2} := by
    ext z
    by_cases hz : f z
    · simp only [mem_ofPred_eq,ite_eq_left hz]
      exact iff_of_true zero_lt_one hz
    · simp only [mem_ofPred_eq,ite_eq_right hz]
      exact iff_of_false (lt_irrefl _) hz
  rw [← he]
  exact hm

lemma Tame.fib (h : Tame D) (i : Fin d) :
    SA ∅ (fun z : (Point d × ℝ) × ℝ => z.2 ∈ fiber (D z.1.2) z.1.1 i) := by
  let g : SAMap (Point d × ℝ) (Point d) := ⟨_,sa_update i⟩
  apply SA.comp h (f := fun z : (Point d × ℝ) × ℝ => (g (z.1.1,z.2),z.1.2))
  sadef

lemma Tame.step (h : Tame D) (i : Fin d) : Tame (fun t => press (D t) i) :=
  (sa_length (h.fib i)).comp
    (show SA ∅ (fun z : Point d × ℝ => (z,z.1 i)) by sadef)

lemma Tame.inverse (h : Tame D) (i : Fin d) :
    SA ∅ (fun z : Point d × ℝ => undo (D z.2) i z.1) := by
  have hq := (sa_quant (h.fib i)).comp
    (show SA ∅ (fun z : Point d × ℝ => (z,z.1 i)) by sadef)
  exact (sa_update i).comp (SA.fst SA.self |>.prod_mk hq)

lemma Tame.preserving (h : Tame D) (i : Fin d) (t : ℝ) (hf : volume (D t) ≠ ⊤) :
    MeasurePreserving (undo (D t) i) (volume.restrict (press (D t) i)) (volume.restrict (D t)) := by
  apply undo_preserves (h.meas t) ((h.step i).meas t) _ hf
  apply measurable_pi_iff.mpr
  intro j
  exact (measurable_param ((h.inverse i).app j)).comp (measurable_id.prodMk measurable_const)

def Labeled (D E : ℝ → Set (Point d)) : Prop :=
  ∃ g : SAMap (Point d × ℝ) (Point d), ∀ t,
    MeasurePreserving (fun x => g (x,t)) (volume.restrict (E t)) (volume.restrict (D t))

lemma vol_eq {A B : Set (Point d)} {f : Point d → Point d}
    (h : MeasurePreserving f (volume.restrict B) (volume.restrict A)) :
    volume B = volume A := by
  simpa only [preimage_univ,Measure.restrict_apply_univ] using
    h.measure_preimage (MeasurableSet.univ.nullMeasurableSet)

lemma Labeled.volume_eq (h : Labeled D E) (t : ℝ) : volume (E t) = volume (D t) :=
  vol_eq (h.choose_spec t)

lemma monotone_press (i : Fin d) (h : Monotone D) : Monotone (fun t => press (D t) i) := by
  intro t u htu x hx
  exact ⟨hx.1,hx.2.trans_le (measure_mono (fun _ hz => h htu hz))⟩

lemma labeled_steps (h : Tame D) (hf : ∀ t, volume (D t) ≠ ⊤) (T : Finset (Fin d)) :
    ∃ E : ℝ → Set (Point d), Tame E ∧ Labeled D E ∧ (Monotone D → Monotone E) ∧ ∀ t, ∀ j ∈ T, Down (E t) j := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨D,h,⟨⟨Prod.fst,by sadef⟩,fun _ => MeasurePreserving.id _⟩,id,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨A,hA,hv,hmon,hd⟩ := ih
    have hfin (t : ℝ) : volume (A t) ≠ ⊤ := by rw [hv.volume_eq]; exact hf t
    obtain ⟨g,hg⟩ := hv
    let u : SAMap (Point d × ℝ) (Point d) := ⟨_,hA.inverse i⟩
    refine ⟨_,hA.step i,⟨⟨fun z => g (u z,z.2),by sadef⟩,fun t =>
      (hg t).comp (hA.preserving i t (hfin t))⟩,fun h => monotone_press i (hmon h),?_⟩
    intro t j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact down_press (A t) j
    · exact preserve (hd t j hj) (by rintro rfl; contradiction)

theorem labeled (h : Tame D) (hf : ∀ t, volume (D t) ≠ ⊤) :
    ∃ E : ℝ → Set (Point d), Tame E ∧ Labeled D E ∧ (Monotone D → Monotone E) ∧ ∀ t, Lower (E t) := by
  obtain ⟨E,hE,hv,hmon,hl⟩ := labeled_steps h hf Finset.univ
  exact ⟨E,hE,hv,hmon,fun t => down_lower fun i => hl t i (Finset.mem_univ _)⟩

end PrimePeriods.Rearrange
#print axioms PrimePeriods.Rearrange.labeled
