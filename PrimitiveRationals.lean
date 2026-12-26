module

public import PrimePeriodsV3

@[expose] public section

/-!
Primitive recursive arithmetic on Names.decode. We only need division by
positive natural numbers. For signed floor division, add the negative
numerator as an integer before dividing, then subtract it afterwards.
-/
set_option autoImplicit false
namespace PrimePeriods
open Names

def PQ {α : Type} [Primcodable α] (f : α → ℚ) : Prop :=
  ∃ g : α → ℕ, Primrec g ∧ ∀ x, decode (g x) = f x

namespace PQ
variable {α β : Type} [Primcodable α] [Primcodable β] {f g : α → ℚ} {n : α → ℕ}

lemma of_eq (hf : PQ f) (h : ∀ x, f x = g x) : PQ g := funext h ▸ hf

lemma comp (hf : PQ f) {u : β → α} (hu : Primrec u) : PQ (fun x => f (u x)) := by
  obtain ⟨v,hv,he⟩ := hf
  exact ⟨fun x => v (u x),hv.comp hu,fun x => he _⟩

lemma read_code {u : α → ℕ} (h : Primrec u) : PQ (fun x => decode (u x)) :=
  ⟨u,h,fun _ => rfl⟩

lemma const (r : ℚ) : PQ (fun _ : α => r) := by
  obtain ⟨m,hm⟩ := Syntax.integer_onto r.num
  refine ⟨_,Primrec.const (Nat.pair m (r.den-1)),fun _ => ?_⟩
  have hn : 1 ≤ r.den := r.den_pos
  rw [decode,Nat.unpair_pair,← Nat.cast_one (R := ℚ),← Nat.cast_add,Nat.sub_add_cancel hn]
  rw [show (m.unpair.1 : ℚ) - m.unpair.2 = r.num by
    exact_mod_cast (show (m.unpair.1:ℤ)-m.unpair.2 = r.num from hm)]
  exact Rat.num_div_den _

lemma cast (hn : Primrec n) : PQ (fun x => (n x : ℚ)) := by
  refine ⟨_,Primrec₂.natPair.comp (Primrec₂.natPair.comp hn (Primrec.const 0)) (Primrec.const 0),
    fun x => ?_⟩
  simp [decode]

lemma add (hf : PQ f) (hg : PQ g) : PQ (fun x => f x + g x) := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  exact ⟨_,prim_plus.comp hu hv,fun x => by rw [decode_plus,eu,ev]⟩

private def den (u : ℕ) := u.unpair.2+1
private lemma pden {u : α → ℕ} (hu : Primrec u) : Primrec (fun x => den (u x)) :=
  Primrec.succ.comp (Primrec.snd.comp (Primrec.unpair.comp hu))
private lemma ppos {u : α → ℕ} (hu : Primrec u) : Primrec (fun x => pos (u x)) :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp hu)))
private lemma pneg {u : α → ℕ} (hu : Primrec u) : Primrec (fun x => Names.neg (u x)) :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp hu)))

lemma neg (hf : PQ f) : PQ (fun x => -f x) := by
  obtain ⟨u,hu,eu⟩ := hf
  refine ⟨_,Primrec₂.natPair.comp (Primrec₂.natPair.comp (pneg hu) (ppos hu))
    (Primrec.snd.comp (Primrec.unpair.comp hu)),fun x => ?_⟩
  simp only [← eu]
  simp only [decode,Nat.unpair_pair,pos,Names.neg]
  ring

lemma sub (hf : PQ f) (hg : PQ g) : PQ (fun x => f x - g x) :=
  (hf.add hg.neg).of_eq fun _ => (sub_eq_add_neg _ _).symm

lemma mul (hf : PQ f) (hg : PQ g) : PQ (fun x => f x * g x) := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  have ha := Primrec.nat_add.comp (Primrec.nat_mul.comp (ppos hu) (ppos hv))
    (Primrec.nat_mul.comp (pneg hu) (pneg hv))
  have hb := Primrec.nat_add.comp (Primrec.nat_mul.comp (ppos hu) (pneg hv))
    (Primrec.nat_mul.comp (pneg hu) (ppos hv))
  refine ⟨_,Primrec₂.natPair.comp (Primrec₂.natPair.comp ha hb)
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (pden hu) (pden hv)) (Primrec.const 1)),fun x => ?_⟩
  have hh : 1 ≤ den (u x) * den (v x) :=
    Nat.one_le_iff_ne_zero.mpr (by unfold den; positivity)
  simp only [← eu,← ev]
  simp only [decode,Nat.unpair_pair]
  rw [← Nat.cast_one (R := ℚ),← Nat.cast_add,Nat.sub_add_cancel hh]
  unfold pos Names.neg den
  push_cast
  rw [div_mul_div_comm]
  congr 1
  ring

lemma divNat (hf : PQ f) (hn : Primrec n) (hp : ∀ x, 0 < n x) :
    PQ (fun x => f x / n x) := by
  obtain ⟨u,hu,eu⟩ := hf
  refine ⟨_,Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp hu))
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (pden hu) hn) (Primrec.const 1)),fun x => ?_⟩
  have hh : 1 ≤ den (u x) * n x := Nat.mul_pos (Nat.succ_pos _) (hp x)
  simp only [← eu]
  simp only [decode,Nat.unpair_pair]
  rw [← Nat.cast_one (R := ℚ),← Nat.cast_add,Nat.sub_add_cancel hh,div_div]
  unfold den
  push_cast
  ring

lemma pow (hf : PQ f) (m : ℕ) : PQ (fun x => f x ^ m) := by
  induction m with
  | zero => exact (const 1).of_eq fun x => (pow_zero _).symm
  | succ m ih => exact (ih.mul hf).of_eq fun x => (pow_succ _ _).symm

lemma cond {c : α → Bool} (hc : Primrec c) (hf : PQ f) (hg : PQ g) :
    PQ (fun x => if c x then f x else g x) := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  refine ⟨_,Primrec.cond hc hu hv, fun x => ?_⟩
  cases h : c x <;> simp [h,eu,ev]

lemma lt (hf : PQ f) (hg : PQ g) : Primrec (fun x => decide (f x < g x)) := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  apply (prim_less.comp hu hv).of_eq
  intro x
  exact Bool.eq_iff_iff.mpr (by rw [less_iff,eu,ev,decide_eq_true_eq])

lemma eq (hf : PQ f) (hg : PQ g) : Primrec (fun x => decide (f x = g x)) := by
  apply (Primrec.not.comp (Primrec.or.comp (hf.lt hg) (hg.lt hf))).of_eq
  intro x
  rcases lt_trichotomy (f x) (g x) with h | h | h
  · simp [h,h.ne]
  · simp [h]
  · simp [h,h.ne']

private lemma floor_formula (a b k : ℕ) :
    ⌊((a:ℚ) - b)/(k+1:ℚ)⌋ = (((a+b*k)/(k+1) : ℕ) : ℤ) - b := by
  have hh := Nat.div_mul_le_self (a+b*k) (k+1)
  have he := Nat.lt_div_mul_add (a := a+b*k) (Nat.succ_pos k)
  have hl : (((a+b*k)/(k+1) : ℕ) : ℚ)*(k+1) ≤ a+b*(k:ℚ) := by exact_mod_cast hh
  have hu : (a:ℚ)+b*(k:ℚ) < (((a+b*k)/(k+1) : ℕ) : ℚ)*(k+1) + (k+1) := by exact_mod_cast he
  rw [Int.floor_eq_iff,le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  simp only [Int.cast_sub, Int.cast_natCast]
  constructor <;> linarith

lemma floor (hf : PQ f) : PQ (fun x => (⌊f x⌋ : ℚ)) := by
  obtain ⟨u,hu,eu⟩ := hf
  have hk := Primrec.snd.comp (Primrec.unpair.comp hu)
  have ha := Primrec.nat_div.comp
    (Primrec.nat_add.comp (ppos hu) (Primrec.nat_mul.comp (pneg hu) hk)) (pden hu)
  refine ⟨_,Primrec₂.natPair.comp (Primrec₂.natPair.comp ha (pneg hu)) (Primrec.const 0),fun x => ?_⟩
  simp only [← eu]
  simp only [decode,Nat.unpair_pair,pos,Names.neg,den,floor_formula,Int.cast_sub,
    Int.cast_natCast,Nat.cast_zero,zero_add,div_one]

end PQ
end PrimePeriods
