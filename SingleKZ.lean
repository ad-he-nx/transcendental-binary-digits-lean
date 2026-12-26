module

public import AxisGeometry

@[expose] public section

/-!
Eliminate the rational span in the original definition of KZ.Periods.
The extra variable lies in a unit interval centered at the value of the
signed sum of indicator functions. Its first moment is that signed sum.
-/

set_option autoImplicit false
noncomputable section
namespace PrimePeriods.UP
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open MeasureTheory Set Grid Rearrange Brackets CubeForms Regular
open scoped Classical
variable {d : ℕ}

lemma signed_sa (ts : List (Term d)) : SA ∅ (signed ts) := by
  induction ts with
  | nil => change SA ∅ (fun _ : Point d => (0:ℝ)); sadef
  | cons u ts ih =>
    have hs : SA ∅ (fun x : Point d => u.region.run x 0 = true) :=
      (sa_test u.region).comp (show SA ∅ (fun x : Point d => (x,(0:ℝ))) by sadef)
    let f : SAMap (Point d) Prop := ⟨_,hs⟩
    let g : SAMap (Point d) ℝ := ⟨_,ih⟩
    change SA ∅ (fun x : Point d => (u.coefficient:ℝ) * (if f x then (1:ℝ) else 0) + g x)
    sadef

lemma integrate_mid (a : ℝ) :
    (∫ t in Icc (a - 1/2) (a + 1/2), t) = a := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith),integral_id]
  ring

lemma centered {f : Point d → ℝ} (hf : SA ∅ f) (hn : Nice f) :
    KZ.Integral (∫ x in cube d, f x) := by
  let I (x : Point d) := Icc (f x - 1/2) (f x + 1/2)
  let A := cylinder (cube d) I
  let g (z : Point (d+1)) := z (Fin.last d)
  have ha : SA ∅ (fun z => z ∈ A) := by
    let F : SAMap (Point d) ℝ := ⟨_,hf⟩
    let S : SAMap (Point d) Prop := ⟨_,sa_cube d⟩
    change SA ∅ (fun z : Point (d+1) => S (drop z) ∧
      F (drop z) - 1/2 ≤ z (Fin.last d) ∧ z (Fin.last d) ≤ F (drop z) + 1/2)
    unfold drop; sadef
  have hm := Rearrange.measurable ha
  obtain ⟨_,B,hB⟩ := hn
  let L := |B|+1
  have hs : A ⊆ Icc (fun _ => -L) (fun _ => L) := by
    intro z hz
    have hu : ∀ i, |z i| ≤ L := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hb := abs_le.mp ((Real.norm_eq_abs _ ▸ hB (drop z)) : |f (drop z)| ≤ B)
        obtain ⟨ht,ht'⟩ := hz.2
        unfold L
        exact abs_le.mpr ⟨by linarith [le_abs_self B],by linarith [le_abs_self B]⟩
      · change |drop z j| ≤ L
        have h0 : 0 ≤ drop z j := hz.1.1 _
        have h1 : drop z j ≤ 1 := hz.1.2 _
        rw [abs_of_nonneg h0]
        exact h1.trans (le_add_of_nonneg_left (abs_nonneg _))
    exact ⟨fun i => (abs_le.mp (hu i)).1,fun i => (abs_le.mp (hu i)).2⟩
  have hi : IntegrableOn g A := (continuous_apply _).integrableOn_Icc.mono_set hs
  let D : KZ.Data (d+1) := ⟨cut ⟨_,ha⟩,.coord (Fin.last d),.const 1,by
    intro z _; simp [Poly.eval]⟩
  have he : D.f = A.indicator g := by
    funext z
    simp only [D,KZ.Data.f,cut_run,Poly.eval,Int.cast_one,div_one,Set.indicator]
    rfl
  refine ⟨d+1,Nat.succ_pos _,D,he.symm ▸ hi.integrable_indicator hm,?_⟩
  rw [he]
  let e : Point (d+1) ≃ᵐ ℝ × Point d :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last d)
  let F (z : ℝ × Point d) := (cube d).indicator (fun x => (I x).indicator id z.1) z.2
  have hF : F ∘ e = A.indicator g := by
    funext z
    have hh : e z = (z (Fin.last d),drop z) := by
      change (z (Fin.last d),fun i => z ((Fin.last d).succAbove i)) = _
      rw [Fin.succAbove_last]; rfl
    simp only [Function.comp_apply,F,hh,Set.indicator,id_eq,A,cylinder,mem_ofPred_eq,g]
    split_ifs <;> first | rfl | tauto
  have he' : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last d)
  have hFi : Integrable F (volume.prod volume) := by
    rw [← Measure.volume_eq_prod,← he'.integrable_comp_emb e.measurableEmbedding,hF]
    exact hi.integrable_indicator hm
  have hinner (x : Point d) : (∫ t, F (t,x)) = (cube d).indicator f x := by
    by_cases h : x ∈ cube d
    · simp only [F,Set.indicator_of_mem h,I,integral_indicator measurableSet_Icc]
      exact integrate_mid _
    · simp [F,Set.indicator_of_notMem h]
  rw [← hF,show (∫ x, (F ∘ e) x) = ∫ y, F y from he'.integral_comp' F,Measure.volume_eq_prod,integral_prod_symm _ hFi]
  simp_rw [hinner]
  exact integral_indicator (show MeasurableSet (cube d) from measurableSet_Icc)

/-- Single absolutely integrable rational quotient on an integer sign
domain, with no bound or disjoint-union witness required of the input. -/
theorem single_kz (x : ℝ) : KZ.Integral x ↔ x ∈ PeriodClass .ordinary := by
  constructor
  · intro hx
    exact Submodule.subset_span (show x ∈ {y | KZ.Integral y} from hx)
  · intro hx
    rw [PeriodClass,KZ.periods_eq_span] at hx
    obtain ⟨d,_,hd⟩ := represent_span hx
    obtain ⟨ts,hts,rfl⟩ := hd d le_rfl
    rw [ordinary_integral hts]
    exact centered (signed_sa ts) (signed_rate ts).1

end PrimePeriods.UP
#print axioms PrimePeriods.UP.single_kz
