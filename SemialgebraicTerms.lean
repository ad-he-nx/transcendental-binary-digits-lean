module

public import TermBrackets
public import OAI.NumberTheory.Transcendence.Eff.QE
public import OAI.NumberTheory.Transcendence.Geo.SA.EffMapDefs
public import OAI.NumberTheory.Transcendence.Geo.SA.Quantifier

@[expose] public section

/-!
Semantic parameters for lists. Real quantifier elimination compiles
the graph cuts back into the original polynomial sign syntax.
Conversely any valid endpoint extends by zero off the cube.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Brackets
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory
open scoped Classical
variable {d : ℕ}

local instance qe : EffQE := EffQE.assemblyStep
local instance saQE : SA.QE := DNF.assemblyStepQE

theorem poly_of_mv (p : MvPolynomial (Fin d ⊕ Unit) ℤ) :
    ∃ a : Poly d, ∀ x t, a.eval x t =
      p.eval₂ (Int.castRingHom ℝ) (Sum.elim x (fun _ => t)) := by
  induction p using MvPolynomial.induction_on with
  | C z => exact ⟨.const z,by intros; rw [Poly.eval,MvPolynomial.eval₂_C]; rfl⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨.add a b,by intros; simp [Poly.eval,ha,hb]⟩
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    cases i with
    | inl i => exact ⟨.mul a (.coord i),by intros; simp [Poly.eval,ha]⟩
    | inr i => exact ⟨.mul a .last,by intros; simp [Poly.eval,ha]⟩

theorem test_of_qf {p : ((Fin d ⊕ Unit) → ℝ) → Prop} (hp : SA.QF (Int.castRingHom ℝ) p) :
    ∃ s : Test d, ∀ x t, s.run x t = true ↔ p (Sum.elim x (fun _ => t)) := by
  induction hp with
  | pos f =>
    obtain ⟨a,ha⟩ := poly_of_mv f
    exact ⟨.pos a,by intros; simp [Test.run,ha]⟩
  | and _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    exact ⟨.both a b,by intros; simp [Test.run,ha,hb]⟩
  | not _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨.neg a,fun x t => by simp [Test.run,← ha]⟩

theorem test_of_sa {p : Point d × ℝ → Prop} (hp : SA ∅ p) :
    ∃ s : Test d, ∀ x t, s.run x t = true ↔ p (x,t) := by
  have hh : SA ∅ (fun z : (Fin d ⊕ Unit) → ℝ =>
      p ((fun i => z (.inl i)),z (.inr ()))) := by sadef
  exact test_of_qf (hh.qf_empty (Int.castRingHom ℝ))

theorem endpoint_of_sa (f : SAMap (Point d) ℝ) :
    ∃ s : Test d, s.interval ∧ ∀ x, s.endpoint x = max 0 (f x) := by
  obtain ⟨s,hs⟩ := test_of_sa (p := fun z : Point d × ℝ => z.2 < f z.1) (by sadef)
  have he (x : Point d) : s.endpoint x = max 0 (f x) := by
    let B := insert 0 {t : ℝ | 0 ≤ t ∧ s.run x t = true}
    have hb : ∀ t ∈ B, t ≤ max 0 (f x) := by
      rintro t (rfl | ⟨_,ht⟩)
      · exact le_max_left _ _
      · exact ((hs _ _).mp ht).le.trans (le_max_right _ _)
    change sSup B = _
    have hi : (0:ℝ) ∈ B := mem_insert _ _
    have h0 := le_csSup (show BddAbove B from ⟨_,hb⟩) hi
    refine le_antisymm (csSup_le ⟨_,hi⟩ hb) (max_le h0 ?_)
    by_contra! h
    obtain ⟨t,ht,ht'⟩ := exists_between h
    have hm : t ∈ B := mem_insert_of_mem _ ⟨h0.trans ht.le,(hs _ _).mpr ht'⟩
    exact (not_le_of_gt ht) (le_csSup ⟨_,hb⟩ hm)
  refine ⟨s,fun x _ => ?_,he⟩
  rw [he]
  exact ⟨le_max_left _ _,fun t ht => by rw [hs,lt_max_iff,or_iff_right (not_lt.mpr ht)]⟩

@[sadef] theorem sa_poly (p : Poly d) :
    SA ∅ (fun z : Point d × ℝ => p.eval z.1 z.2) := by
  induction p <;> simp only [Poly.eval] <;> sadef

@[sadef] theorem sa_test (s : Test d) :
    SA ∅ (fun z : Point d × ℝ => s.run z.1 z.2 = true) := by
  induction s with
  | pos p => simp only [Test.run,decide_eq_true_eq]; exact SA.lt (by sadef) (sa_poly p)
  | both a b ha hb => simp only [Test.run,Bool.and_eq_true]; exact ha.and hb
  | neg a ha =>
    apply SA.congr' ha.not
    intro z
    simp [Test.run]

theorem sa_cube (d : ℕ) : SA ∅ (fun x : Point d => x ∈ cube d) := by
  change SA ∅ (fun x : Point d => (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1))
  sadef

theorem extend_endpoint {s : Test d} (hs : s.interval) :
    ∃ f : SAMap (Point d) ℝ, ∀ x ∈ cube d, f x = s.endpoint x := by
  let f := fun x => if x ∈ cube d then s.endpoint x else 0
  have he : SA ∅ f := by
    let P := fun (x : Point d) (y : ℝ) =>
      (x ∈ cube d ∧ 0 ≤ y ∧ ∀ t : ℝ, 0 ≤ t → (s.run x t = true ↔ t < y)) ∨
      (x ∉ cube d ∧ y = 0)
    apply SA.of_iff P
    · have h₁ := sa_cube d
      have h₂ := sa_test s
      unfold P
      sadef
    intro x y
    by_cases hx : x ∈ cube d
    · simp only [P,f,ite_eq_left hx,hx,true_and,not_true,false_and,or_false]
      constructor
      · rintro rfl; exact hs x hx
      rintro ⟨hy,hp⟩
      have hh := hs x hx
      by_contra hn
      rcases lt_or_gt_of_ne hn with h|h
      · exact (lt_irrefl _) ((hh.2 _ hh.1).mp ((hp _ hh.1).mpr h))
      · exact (lt_irrefl _) ((hp _ hy).mp ((hh.2 _ hy).mpr h))
    · simp only [P,f,ite_eq_right hx,hx,false_and,not_false_eq_true,true_and,false_or]; exact eq_comm
  exact ⟨⟨f,he⟩,fun _ hx => ite_eq_left hx⟩

end PrimePeriods.Brackets
end
#print axioms PrimePeriods.Brackets.test_of_sa
#print axioms PrimePeriods.Brackets.extend_endpoint
