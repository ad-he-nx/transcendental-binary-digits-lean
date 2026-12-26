module

public import PrimitiveRationals

@[expose] public section

/-!
For fixed polynomial and Boolean syntax the expansion coefficients form
a fixed-length list of primitive recursive rational functions. The search
runs from the highest bit down using a forward primitive recursion.
-/
set_option autoImplicit false
namespace PrimePeriods.RationalGrid
open Names
variable {α : Type} [Primcodable α] {d : ℕ}

inductive PL : (α → List ℚ) → Prop
  | nil : PL (fun _ => [])
  | cons {f : α → ℚ} {p : α → List ℚ} : PQ f → PL p → PL (fun x => f x :: p x)

variable {p q : α → List ℚ} {r : α → ℚ}

lemma PL.add (hp : PL p) (hq : PL q) : PL (fun x => plus (p x) (q x)) := by
  induction hp generalizing q with
  | nil => exact hq
  | cons ha hs ih =>
    cases hq with
    | nil => exact .cons ha hs
    | cons hb ht => exact .cons (ha.add hb) (ih ht)

lemma PL.scale (hq : PL q) (hr : PQ r) : PL (fun x => (q x).map (r x * ·)) := by
  induction hq with
  | nil => exact .nil
  | cons ha _ ih => exact .cons (hr.mul ha) ih

lemma PL.mul (hp : PL p) (hq : PL q) : PL (fun x => times (p x) (q x)) := by
  induction hp with
  | nil => exact .nil
  | cons ha _ ih => exact (hq.scale ha).add (.cons (.const 0) ih)

lemma PL.test (hp : PL p) : Primrec (fun x => positive (p x)) := by
  induction hp with
  | nil => exact Primrec.const false
  | @cons f _ hf _ ih =>
    apply (Primrec.cond (hf.eq (.const 0)) ih ((PQ.const 0).lt hf)).of_eq
    intro x
    simp [positive,Bool.cond_eq_ite]

variable {v : α → Vec d}

theorem expand_prim (hv : ∀ i, PQ (fun x => v x i)) (hr : PQ r) (s : Poly d) :
    PL (fun x => expand (v x) (r x) s) := by
  induction s with
  | const z => exact .cons (.const z) .nil
  | coord j => exact .cons (hv j) .nil
  | last => exact .cons hr (.cons (.const (-1)) .nil)
  | add _ _ hp hq => exact hp.add hq
  | mul _ _ hp hq => exact hp.mul hq

theorem eval_prim (hv : ∀ i, PQ (fun x => v x i)) (hr : PQ r) (s : Poly d) :
    PQ (fun x => evalQ (v x) (r x) s) := by
  induction s with
  | const z => exact .const z
  | coord j => exact hv j
  | last => exact hr
  | add _ _ hp hq => exact hp.add hq
  | mul _ _ hp hq => exact hp.mul hq

theorem left_prim (hv : ∀ i, PQ (fun x => v x i)) (hr : PQ r) (s : Test d) :
    Primrec (fun x => leftTest (v x) (r x) s) := by
  induction s with
  | pos p => exact (expand_prim hv hr p).test
  | neg _ h => exact Primrec.not.comp h
  | both _ _ ht hu => exact Primrec.and.comp ht hu

theorem run_prim (hv : ∀ i, PQ (fun x => v x i)) (hr : PQ r) (s : Test d) :
    Primrec (fun x => runQ (v x) (r x) s) := by
  induction s with
  | pos p => exact (PQ.const 0).lt (eval_prim hv hr p)
  | neg _ h => exact Primrec.not.comp h
  | both _ _ ht hu => exact Primrec.and.comp ht hu

private def nextBit (f : ℕ → Bool) (b i a : ℕ) :=
  let m := a + 2^(b-(i+1))
  bif f m then m else a

private def readBits (f : ℕ → Bool) (b n : ℕ) :=
  n.rec (motive := fun _ => ℕ) 0 (nextBit f b)

private lemma bits_eq (f : ℕ → Bool) (b : ℕ) : readBits f b b = search f b 0 := by
  have hh (n : ℕ) (hn : n ≤ b) : search f (b-n) (readBits f b n) = search f b 0 := by
    induction n with
    | zero => rfl
    | succ i ih =>
      rw [← ih (by omega),show b-i = b-(i+1)+1 by omega,search]
      change search f _ (nextBit f b i (readBits f b i)) = _
      simp [nextBit,Bool.cond_eq_ite]
  simpa only [Nat.sub_self,search] using hh b le_rfl

theorem search_prim {f : α → ℕ → Bool} {b : α → ℕ} (hf : Primrec₂ f) (hb : Primrec b) :
    Primrec (fun x => search (f x) (b x) 0) := by
  have hs : Primrec₂ (fun x (p : ℕ × ℕ) => nextBit (f x) (b x) p.1 p.2) := by
    have hi : Primrec (fun x : α × ℕ × ℕ => x.2.1) := Primrec.fst.comp Primrec.snd
    have ha : Primrec (fun x : α × ℕ × ℕ => x.2.2) := Primrec.snd.comp Primrec.snd
    have ht := Primrec.nat_sub.comp (hb.comp Primrec.fst) (Primrec.succ.comp hi)
    have hm := Primrec.nat_add.comp ha
      ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (Primrec.const 2) ht)
    exact Primrec.cond (hf.comp Primrec.fst hm) hm ha
  exact (Primrec.nat_rec' hb (Primrec.const 0) hs).of_eq fun _ => bits_eq _ _

theorem snap_prim (hv : ∀ i, PQ (fun x => v x i)) {L b : α → ℕ}
    (hL : Primrec L) (hp : ∀ x, 0 < L x) (hb : Primrec b) (s : Test d) :
    PQ (fun x => snap s (v x) (L x) (b x)) := by
  have h : Primrec₂ (fun x (m : ℕ) => leftTest (v x) ((m:ℚ) / L x) s) :=
    left_prim (v := fun p : α × ℕ => v p.1) (fun i => (hv i).comp Primrec.fst)
      ((PQ.cast Primrec.snd).divNat (hL.comp Primrec.fst) (fun x => hp _)) s
  exact (PQ.cast (search_prim h hb)).divNat hL hp

end PrimePeriods.RationalGrid
#print axioms PrimePeriods.RationalGrid.snap_prim
