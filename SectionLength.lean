module

public import LowerSets

@[expose] public section

/-!
Length cuts with arbitrary semialgebraic parameters. In particular
the cumulative distribution and its generalized inverse are definable.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Rearrange
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory CubeForms
open scoped Classical ENNReal
variable {d : ℕ}

lemma sa_join : SA ∅ (fun z : Point d × ℝ => join z.2 z.1) := by
  apply SA.pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [join,Fin.snoc_last,Fin.snoc_castSucc] <;> sadef

lemma sa_length_point {f : Point d × ℝ → Prop} (hf : SA ∅ f) :
    SA ∅ (fun z : Point d × ℝ => 0 < z.2 ∧
      ENNReal.ofReal z.2 < volume {r : ℝ | f (z.1,r)}) := by
  let A := {x : Point (d+1) | f (drop x,x (Fin.last d))}
  have hA : SA ∅ (fun x => x ∈ A) := by
    change SA ∅ (fun x : Point (d+1) => f (fun i => x i.castSucc,x (Fin.last d)))
    sadef
  apply SA.congr' ((sa_press (Fin.last d) hA).comp sa_join)
  intro z
  have he : fiber A (join z.2 z.1) (Fin.last d) = {r : ℝ | f (z.1,r)} := by
    have hh (r : ℝ) : drop (Function.update (join z.2 z.1) (Fin.last d) r) = z.1 := by
      ext i
      simp [drop,join,Fin.castSucc_ne_last]
    ext r
    simp only [fiber,A,mem_ofPred_eq,hh,Function.update_self]
  simp only [press,mem_ofPred_eq,join_last,he]

lemma sa_length {X : Type} [SACoord X] [SAObject ∅ X] {f : X × ℝ → Prop} (hf : SA ∅ f) :
    SA ∅ (fun z : X × ℝ => 0 < z.2 ∧
      ENNReal.ofReal z.2 < volume {r : ℝ | f (z.1,r)}) := by
  obtain ⟨n,S,e,_,he,_⟩ := SAObject.exists_equiv (k := ∅) (X := X)
  let F (z : Point n × ℝ) := ∃ x : X, (e x).val = z.1 ∧ f (x,z.2)
  have hF : SA ∅ F := by unfold F; sadef
  have he' : SA ∅ (fun z : X × ℝ => ((e z.1).val,z.2)) := by sadef
  apply SA.congr' ((sa_length_point hF).comp he')
  intro z
  have eq : {r : ℝ | F ((e z.1).val,r)} = {r : ℝ | f (z.1,r)} := by
    ext r
    exact ⟨fun ⟨x,h,hx⟩ => (e.injective (Subtype.ext h) : x = z.1) ▸ hx,
      fun h => ⟨_,rfl,h⟩⟩
  rw [eq]

lemma measurable_scalar {f : Point d → ℝ} (hf : SA ∅ f) : Measurable f := by
  apply measurable_of_Iio
  intro b
  let A := {x : Point (d+1) | f (drop x) < x (Fin.last d)}
  have hA : SA ∅ (fun x => x ∈ A) := by
    change SA ∅ (fun x : Point (d+1) => f (fun i => x i.castSucc) < x (Fin.last d))
    sadef
  have hj : Measurable (join (d := d) b) := by
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [join,Fin.snoc_castSucc,Fin.snoc_last]
    · exact measurable_const
    · exact measurable_pi_apply _
  have he : f ⁻¹' Iio b = join b ⁻¹' A := by
    ext x
    simp [A,drop_join,join_last]
  rw [he]
  exact (measurable hA).preimage hj

lemma measurable_param {f : Point d × ℝ → ℝ} (hf : SA ∅ f) : Measurable f := by
  let g (x : Point (d+1)) := f (drop x,x (Fin.last d))
  have hg : SA ∅ g := by unfold g drop; sadef
  have hj : Measurable (fun z : Point d × ℝ => join z.2 z.1) := by
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [join,Fin.snoc_castSucc,Fin.snoc_last]
    · exact measurable_snd
    · exact (measurable_pi_apply _).comp measurable_fst
  simpa only [Function.comp_def,g,drop_join,join_last] using (measurable_scalar hg).comp hj

def QCut (A : Set ℝ) (t r : ℝ) : Prop :=
  ∀ y : ℝ, r < y ↔ 0 < t ∧ ENNReal.ofReal t < volume (Iio y ∩ A)

def quant (A : Set ℝ) (t : ℝ) : ℝ :=
  if h : ∃ r, QCut A t r then h.choose else 0

lemma quant_eq (A : Set ℝ) (t r : ℝ) :
    quant A t = r ↔ QCut A t r ∨ (r = 0 ∧ ¬∃ u, QCut A t u) := by
  unfold quant
  split
  next h =>
    simp only [h,not_true,and_false,or_false]
    constructor
    · rintro rfl; exact h.choose_spec
    · intro hr
      have hh (y : ℝ) : h.choose < y ↔ r < y := (h.choose_spec y).trans (hr y).symm
      exact le_antisymm (le_of_not_gt fun h => lt_irrefl _ ((hh _).mpr h))
        (le_of_not_gt fun h => lt_irrefl _ ((hh _).mp h))
  next h =>
    have hn : ¬ QCut A t r := fun hr => h ⟨r,hr⟩
    simp [hn,h,eq_comm]

lemma sa_quant {X : Type} [SACoord X] [SAObject ∅ X] {f : X × ℝ → Prop} (hf : SA ∅ f) :
    SA ∅ (fun z : X × ℝ => quant {r | f (z.1,r)} z.2) := by
  have hh := sa_length (f := fun z : (X × ℝ) × ℝ => z.2 < z.1.2 ∧ f (z.1.1,z.2)) (by sadef)
  let test : SAMap ((X × ℝ) × ℝ) Prop := ⟨_,hh⟩
  let p : SAMap ((X × ℝ) × ℝ) Prop :=
    ⟨fun z => ∀ y, z.2 < y ↔ test ((z.1.1,y),z.1.2),by sadef⟩
  apply SA.of_iff (fun z r => p (z,r) ∨ (r = 0 ∧ ¬∃ u, p (z,u))) (by sadef)
  exact fun z r => quant_eq _ _ _

end PrimePeriods.Rearrange
#print axioms PrimePeriods.Rearrange.sa_quant
