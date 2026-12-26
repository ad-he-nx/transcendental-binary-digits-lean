module

public import PeriodClasses
public import PrimitiveEvaluator
public import SharpRate

@[expose] public section

/-!
A finite grammar for arithmetic tests. There are no semantic conditions on
an input. The first mode is the ordinary one. In the second mode all
exponential factors are fixed coordinate functions. Only the integer
polynomial gate and discrete parameters vary. The two coordinate tests
are written out to avoid any appeal to a choice of endpoint or a decision
procedure for acceptable input data in the executable evaluator.
-/

set_option autoImplicit false
namespace PrimePeriods.UP

open Grid RationalGrid
variable {d : ℕ}

def mode (e : Bool) : Family := if e then .bounded else .ordinary

/-- On the cube the strict cut in t is t < r/(1-r), with value 0 at r=1. -/
def radial (i : Fin d) : Test d :=
  let a := Poly.coord i
  let b := Poly.add (.const 1) (.mul (.const (-1)) a)
  .both (.pos b) (.pos (.add a (.mul (.const (-1)) (.mul .last b))))

def angular (i : Fin d) (B : ℕ) : Test d :=
  .pos (.add (.mul (.const B) (.coord i)) (.mul (.const (-1)) .last))

/-- The gate can be any finite Boolean formula in integer polynomial signs.
A coefficient is rational, implemented by a signed numerator and positive
denominator. All fields besides the gate and coefficient are ignored in
ordinary mode. -/
structure Block where
  d : ℕ
  gate : Test d
  c : ℚ
  m : ℕ
  H : ℕ
  B : ℕ
  ray : Fin d
  angle : Fin d
  sine : Bool

def Block.term (u : Block) (e : Bool) : Term u.d :=
  if e then
    ⟨u.c,u.gate,u.m,u.H,radial u.ray,angular u.angle u.B,u.sine,none,u.B⟩
  else asTerm u.c u.gate

/-- A rational sum over dyadic grids of side 4^j. Evaluation uses only
finite integer and rational operations, including the boundary tests. -/
def sampleQ (e : Bool) (l : List Block) (j : ℕ) : ℚ :=
  (l.map (fun u => evaluate [u.term e] j)).sum

noncomputable section
open Set MeasureTheory Brackets Rearrange CubeForms

lemma endpoint {s : Test d} {f : Point d → ℝ}
    (hn : ∀ x ∈ cube d, 0 ≤ f x)
    (h : ∀ x ∈ cube d, ∀ t : ℝ, 0 ≤ t → (s.run x t = true ↔ t < f x)) :
    s.interval ∧ ∀ x ∈ cube d, s.endpoint x = f x := by
  have he (x : Point d) (hx : x ∈ cube d) : s.endpoint x = f x := by
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨0,mem_insert ..⟩ ?_ ?_
    · rintro a (rfl | ⟨ha,hb⟩)
      · exact hn x hx
      · exact ((h x hx a ha).mp hb).le
    · intro w hw
      rcases lt_or_ge w 0 with hw' | hw'
      · exact ⟨0,mem_insert ..,hw'⟩
      obtain ⟨t,ht,ht'⟩ := exists_between hw
      have ht0 := hw'.trans ht.le
      exact ⟨t,mem_insert_of_mem _ ⟨ht0,(h x hx t ht0).mpr ht'⟩,ht⟩
  refine ⟨fun x hx => ?_,he⟩
  rw [he x hx]
  exact ⟨hn x hx,h x hx⟩

lemma radial_spec (i : Fin d) :
    (radial i).interval ∧ ∀ x ∈ cube d, (radial i).endpoint x = v (x i) := by
  apply endpoint
  · intro x hx
    exact div_nonneg (hx.1 i) (sub_nonneg.mpr (hx.2 i))
  intro x hx t ht
  have h : x i ≤ 1 := hx.2 i
  simp only [radial,Test.run,Poly.eval,Bool.and_eq_true,decide_eq_true_eq,
    Int.cast_one,Int.cast_neg,neg_one_mul,← sub_eq_add_neg,v]
  rcases h.lt_or_eq with h'|h'
  · rw [lt_div_iff₀ (by linarith : 0 < 1-x i)]
    constructor
    · intro hh; linarith [hh.2]
    · intro hh; constructor <;> linarith
  · simp [h',not_lt.mpr ht]

lemma angular_spec (i : Fin d) (B : ℕ) :
    (angular i B).interval ∧ ∀ x ∈ cube d, (angular i B).endpoint x = (B:ℝ) * x i := by
  apply endpoint
  · intro x hx
    exact mul_nonneg (Nat.cast_nonneg _) (hx.1 i)
  intro x hx t ht
  simp [angular,Test.run,Poly.eval,← sub_eq_add_neg,sub_pos]

lemma Block.valid (u : Block) (e : Bool) : (u.term e).valid .bounded := by
  cases e
  · exact ⟨blank_interval _,blank_interval _,fun _ x _ => by
      change (blank u.d).endpoint x ≤ ((0:ℕ):ℝ)
      simp [blank_endpoint]⟩
  · refine ⟨(radial_spec u.ray).1,(angular_spec u.angle u.B).1,fun _ x hx => ?_⟩
    change (angular u.angle u.B).endpoint x ≤ (u.B:ℝ)
    rw [(angular_spec u.angle u.B).2 x hx]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hx.2 _)

def Block.mass (u : Block) (e : Bool) := integralValue [u.term e]

lemma Block.mem (u : Block) (e : Bool) : u.mass e ∈ PeriodClass (mode e) := by
  rw [lemma4]
  refine ⟨u.d, Nat.succ_le_iff.mpr (Fin.pos u.ray), .exponential [u.term e], ?_, rfl⟩
  cases e
  · exact asTerm_raw _ _
  · intro w hw
    rw [List.mem_singleton] at hw
    subst w
    exact ⟨u.valid true,fun h => by contradiction⟩

def mass (e : Bool) (l : List Block) : ℝ := (l.map (fun u => u.mass e)).sum

lemma mass_mem (e : Bool) (l : List Block) : mass e l ∈ PeriodClass (mode e) := by
  induction l with
  | nil => exact (PeriodClass _).zero_mem
  | cons u l ih => exact (PeriodClass _).add_mem (u.mem e) ih

def space (e : Bool) : Submodule ℚ ℝ where
  carrier := {x | ∃ l, mass e l = x}
  zero_mem' := ⟨[],rfl⟩
  add_mem' := by
    rintro x y ⟨l,rfl⟩ ⟨m,rfl⟩
    exact ⟨l++m,by simp [mass]⟩
  smul_mem' := by
    rintro a x ⟨l,rfl⟩
    refine ⟨l.map (fun u => {u with c := a*u.c}),?_⟩
    have h (u : Block) : ({u with c := a*u.c} : Block).mass e = (a:ℝ)*u.mass e := by
      unfold Block.mass integralValue
      rw [← integral_const_mul]
      congr 1
      funext x
      cases e <;> simp only [score,total,List.map_singleton,List.sum_singleton,Term.exactScore,
        Block.term,Bool.false_eq_true,ite_true,ite_false,asTerm,Term.mult,Term.z,Term.component,Rat.cast_mul] <;> ring
    rw [Rat.smul_def]
    induction l with
    | nil => simp [mass]
    | cons u l ih =>
      rw [List.map_cons]
      change _ + mass e _ = (a:ℝ) * (u.mass e + mass e l)
      rw [show (fun u : Block => u.mass e) ({u with c := a*u.c} : Block) = _ from h u,ih,mul_add]

lemma space_le (e : Bool) : space e ≤ PeriodClass (mode e) := by
  rintro x ⟨l,rfl⟩
  exact mass_mem e l

lemma ordinary : PeriodClass .ordinary ≤ space false := by
  rw [PeriodClass,KZ.periods_eq_span]
  apply Submodule.span_le.mpr
  rintro x ⟨d,hd,s,rfl⟩
  let u : Block := ⟨d,s,1,0,0,0,⟨0,hd⟩,⟨0,hd⟩,false⟩
  refine ⟨[u],?_⟩
  rw [mass,List.map_singleton,List.sum_singleton]
  change integralValue [asTerm 1 s] = signVolume s
  rw [single_integral,Rat.cast_one,one_mul]

end
end PrimePeriods.UP
