module

public import AffineExponential

@[expose] public section

/-! Explicit polynomial equations for the algebraic branches in W.
A graph test changes truth arbitrarily close to each point of the graph
along the vertical line. Some atom vanishes there without vanishing on
the entire line. This also handles exceptional specializations. -/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.AffineExp
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set Filter
open scoped Classical Topology
variable {d : ℕ}

def atoms : Test d → List (Poly d)
  | .pos p => [p]
  | .neg s => atoms s
  | .both s t => atoms s ++ atoms t

lemma vertical_cont (p : Poly d) (x : Point d) : Continuous (p.eval x) := by
  induction p with
  | const _ | coord _ => exact continuous_const
  | last => exact continuous_id
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq

lemma vertical_stable (s : Test d) (x : Point d) (y : ℝ)
    (h : ∀ p ∈ atoms s, p.eval x y = 0 → ∀ t, p.eval x t = 0) :
    ∀ᶠ t in 𝓝 y, s.run x t = s.run x y := by
  induction s with
  | pos p =>
    rcases lt_trichotomy (p.eval x y) 0 with hy|hy|hy
    · filter_upwards [((vertical_cont p x).continuousAt (x := y)).eventually (gt_mem_nhds hy)]
        with t ht
      simp [Test.run,not_lt.mpr hy.le,not_lt.mpr ht.le]
    · exact Eventually.of_forall fun t => by simp [Test.run,h p (by simp [atoms]) hy]
    · filter_upwards [((vertical_cont p x).continuousAt (x := y)).eventually (lt_mem_nhds hy)]
        with t ht
      simp [Test.run,hy,ht]
  | neg s ih =>
    filter_upwards [ih h] with t ht
    simp [Test.run,ht]
  | both s t hs ht =>
    filter_upwards [hs (fun p hp => h p (List.mem_append_left _ hp)),
      ht (fun p hp => h p (List.mem_append_right _ hp))] with z h1 h2
    simp [Test.run,h1,h2]

def Branches (f : SAMap (Point d) ℝ) : Prop :=
  ∃ ps : List (Poly d), ∃ U : Poly d → Set (Point d),
    (∀ p, SA ∅ (fun x => x ∈ U p)) ∧ (∀ x, ∃ p ∈ ps, x ∈ U p) ∧
    ∀ p, ∀ x ∈ U p, p.eval x (f x) = 0 ∧ ∃ t, p.eval x t ≠ 0

theorem branches (f : SAMap (Point d) ℝ) : Branches f := by
  obtain ⟨s,hs⟩ := Brackets.test_of_sa (p := fun z : Point d × ℝ => z.2 = f z.1) (by sadef)
  let U (p : Poly d) := {x | p.eval x (f x) = 0 ∧ ∃ t, p.eval x t ≠ 0}
  refine ⟨atoms s,U,?_,?_,fun _ _ h => h⟩
  · intro p
    let a : SAMap (Point d × ℝ) ℝ := ⟨_,Brackets.sa_poly p⟩
    change SA ∅ (fun x => a (x,f x) = 0 ∧ ∃ t, a (x,t) ≠ 0)
    sadef
  · intro x
    by_contra hn
    have hu : ∀ p ∈ atoms s, p.eval x (f x) = 0 → ∀ t, p.eval x t = 0 := by
      intro p hp he t
      exact Classical.byContradiction (fun h => hn ⟨p,hp,he,t,h⟩)
    have h := (vertical_stable s x (f x) hu).filter_mono (nhdsWithin_le_nhds (s := Ioi (f x)))
    obtain ⟨t,ht,he⟩ := (h.and self_mem_nhdsWithin).exists
    exact (ne_of_gt (show f x < t from he)) ((hs x t).mp (ht.trans ((hs x (f x)).mpr rfl)))

def AlgebraicPeriods : Submodule ℚ ℝ :=
  Submodule.span ℚ {x | ∃ d : ℕ, ∃ D : Data d, D.valid .unrestricted ∧
    Branches D.u ∧ Branches D.v ∧ Branches D.a ∧ Branches D.b ∧ D.value = x}

theorem algebraic_eq : AlgebraicPeriods = Periods .unrestricted := by
  unfold AlgebraicPeriods Periods Generators
  congr 1
  ext x
  exact ⟨fun ⟨d,D,h,_,_,_,_,e⟩ => ⟨d,D,h,e⟩,fun ⟨d,D,h,e⟩ =>
    ⟨d,D,h,branches _,branches _,branches _,branches _,e⟩⟩

end PrimePeriods.AffineExp
#print axioms PrimePeriods.AffineExp.branches
#print axioms PrimePeriods.AffineExp.algebraic_eq
