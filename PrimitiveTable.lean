module

public import PrimePeriodsV2

@[expose] public section

/-!
A *total computable* universal table for primitive recursive functions.
At a minimization node the compiler substitutes the constant zero.
All primitive recursive functions occur, since none of them need a
minimization node. We do not decide whether a row is a fast name.
-/
set_option autoImplicit false
namespace PrimePeriods.PrimitiveTable
open Nat.Partrec Encodable Denumerable

def run : Code → ℕ → ℕ
  | .zero => fun _ => 0
  | .succ => Nat.succ
  | .left => fun n => n.unpair.1
  | .right => fun n => n.unpair.2
  | .pair f g => fun n => Nat.pair (run f n) (run g n)
  | .comp f g => fun n => run f (run g n)
  | .prec f g => Nat.unpaired fun a n =>
      n.rec (motive := fun _ => ℕ) (run f a) fun i v => run g (Nat.pair a (Nat.pair i v))
  | .rfind' _ => fun _ => 0

def clean (c : Code) : Code :=
  Code.recOn c .zero .succ .left .right (fun _ _ => Code.pair) (fun _ _ => Code.comp)
    (fun _ _ => Code.prec) (fun _ _ => .zero)

theorem clean_prim : Primrec clean := by
  have a : Primrec (fun p : Code × Code × Code × Code × Code => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have b : Primrec (fun p : Code × Code × Code × Code × Code => p.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact Code.primrec_recOn (σ := Code) (c := id) Primrec.id
    (Primrec.const Code.zero) (Primrec.const Code.succ) (Primrec.const Code.left) (Primrec.const Code.right)
    (pr := fun _ _ _ => Code.pair) (Code.primrec₂_pair.comp a b)
    (co := fun _ _ _ => Code.comp) (Code.primrec₂_comp.comp a b)
    (pc := fun _ _ _ => Code.prec) (Code.primrec₂_prec.comp a b)
    (rf := fun _ _ _ => Code.zero) (Primrec.const Code.zero)

theorem clean_eval (c : Code) (n : ℕ) : (clean c).eval n = Part.some (run c n) := by
  induction c generalizing n with
  | zero | succ | left | right | rfind' => rfl
  | pair f g hf hg =>
    change (Code.pair (clean f) (clean g)).eval n = _
    simp [Code.eval,Seq.seq,hf,hg,run]
  | comp f g hf hg =>
    change (Code.comp (clean f) (clean g)).eval n = _
    simp only [Code.eval,hg]
    erw [Part.bind_eq_bind,Part.bind_some]
    exact hf _
  | prec f g hf hg =>
    change (Code.prec (clean f) (clean g)).eval n = _
    rw [Code.eval,run,Nat.unpaired,Nat.unpaired]
    generalize n.unpair.1 = a
    generalize n.unpair.2 = b
    induction b with
    | zero => exact hf _
    | succ b ih =>
      simp only [ih]
      rw [Part.bind_eq_bind,Part.bind_some]
      exact hg _

theorem codes {f : ℕ → ℕ} (hf : Primrec f) : ∃ c, run c = f := by
  replace hf := Primrec.nat_iff.mp hf
  induction hf with
  | zero => exact ⟨.zero,rfl⟩
  | succ => exact ⟨.succ,rfl⟩
  | left => exact ⟨.left,rfl⟩
  | right => exact ⟨.right,rfl⟩
  | pair _ _ ih ig =>
    obtain ⟨c,rfl⟩ := ih
    obtain ⟨d,rfl⟩ := ig
    exact ⟨.pair c d,rfl⟩
  | comp _ _ ih ig =>
    obtain ⟨c,rfl⟩ := ih
    obtain ⟨d,rfl⟩ := ig
    exact ⟨.comp c d,rfl⟩
  | prec _ _ ih ig =>
    obtain ⟨c,rfl⟩ := ih
    obtain ⟨d,rfl⟩ := ig
    exact ⟨.prec c d,rfl⟩

def row (i : ℕ) := run (ofNat Code i)

theorem row_comp : Computable₂ row := by
  exact (Code.eval_part.comp (clean_prim.comp ((Primrec.ofNat Code).comp Primrec.fst)).to_comp
    Computable.snd).of_eq (fun p => clean_eval _ _)

theorem covers {f : ℕ → ℕ} (hf : Primrec f) : ∃ i, row i = f := by
  obtain ⟨c,rfl⟩ := codes hf
  exact ⟨encode c,by rw [row,ofNat_encode]⟩

end PrimePeriods.PrimitiveTable
#print axioms PrimePeriods.PrimitiveTable.row_comp
#print axioms PrimePeriods.PrimitiveTable.covers
