module

public import PrimitiveGrid
public import PrimitiveTable

@[expose] public section

/-!
For each fixed list the exact rational evaluator is primitive recursive
on the grid exponent. This includes both rounding and variable-length
iteration. No validity test is used in this argument.
-/
set_option autoImplicit false
namespace PrimePeriods.RationalGrid
open Names

variable {α : Type} [Primcodable α] {d : ℕ}

private lemma powN {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x ^ g x) := (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp hf hg

private lemma round_prim {L : α → ℕ} (hL : Primrec L) (hp : ∀ x, 0 < L x)
    {r : α → ℚ} (hr : PQ r) : PQ (fun x => roundQ ((L x:ℚ)^4) (r x)) := by
  have hn := powN hL (Primrec.const 4)
  exact ((((PQ.cast hn).mul hr).floor).divNat hn (fun x => pow_pos (hp x) _)).of_eq
    fun _ => by simp [roundQ]

def PPair (u : α → Pair) : Prop := PQ (fun x => (u x).1) ∧ PQ (fun x => (u x).2)

private lemma square_prim {L : α → ℕ} (hL : Primrec L) (hp : ∀ x, 0 < L x)
    {w : α → Pair} (hw : PPair w) : PPair (fun x => squareQ (L x) (w x)) :=
  ⟨round_prim hL hp ((hw.1.mul hw.1).sub (hw.2.mul hw.2)),
    round_prim hL hp ((hw.1.mul hw.2).add (hw.2.mul hw.1))⟩

private def unpack (w : ℕ × ℕ) : Pair := (decode w.1,decode w.2)

private lemma pp_iff (w : α → Pair) :
    PPair w ↔ ∃ z, Primrec z ∧ ∀ x, unpack (z x) = w x := by
  constructor
  · rintro ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩
    exact ⟨_,ha.pair hb,fun x => Prod.ext (ea x) (eb x)⟩
  · rintro ⟨z,hz,he⟩
    exact ⟨⟨_,Primrec.fst.comp hz,fun x => congrArg Prod.fst (he x)⟩,
      ⟨_,Primrec.snd.comp hz,fun x => congrArg Prod.snd (he x)⟩⟩

private lemma power_prim (H : ℕ) {L n : α → ℕ} (hL : Primrec L) (hp : ∀ x, 0 < L x)
    (hn : Primrec n) {a b : α → ℚ} (ha : PQ a) (hb : PQ b) :
    PPair (fun x => power H (n x) (L x) (a x) (b x)) := by
  have h₀ : PPair (fun x => start H (L x) (a x) (b x)) :=
    ⟨(PQ.const 1).add (((PQ.const H).sub ha).divNat hL hp),hb.divNat hL hp⟩
  have h₁ : PPair (fun p : α × ℕ × ℕ => squareQ (L p.1) (unpack p.2)) :=
    square_prim (hL.comp Primrec.fst) (fun _ => hp _)
      (w := fun p : α × ℕ × ℕ => unpack p.2)
      ⟨PQ.read_code (Primrec.fst.comp Primrec.snd),PQ.read_code (Primrec.snd.comp Primrec.snd)⟩
  obtain ⟨z,hz,ez⟩ := (pp_iff _).mp h₀
  obtain ⟨s,hs,es⟩ := (pp_iff _).mp h₁
  let step := fun x w => s (x,w)
  have hc : Primrec₂ step := hs
  refine (pp_iff _).mpr ⟨_,Primrec.nat_iterate hn hz hc,fun x => ?_⟩
  unfold power
  induction n x with
  | zero => exact ez x
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (es (x,_)).trans (congrArg (squareQ _) ih)

variable {j : α → ℕ} {v : α → Vec d}

theorem term_prim (hj : Primrec j) (hv : ∀ i, PQ (fun x => v x i)) (u : Term d) :
    PQ (fun x => evalTerm u (j x) (v x)) := by
  let k := fun x => 2 * j x
  let M := fun x => 2 ^ k x
  let L := fun x => M x ^ (u.m+5)
  let t := fun x => k x * (u.m+5)
  let bits := fun x => t x + k x + 1
  let a := fun x => snap u.A (v x) (L x) (bits x)
  let b := fun x => snap u.B (v x) (L x) (bits x)
  have hk : Primrec k := Primrec.nat_mul.comp (Primrec.const 2) hj
  have hM : Primrec M := powN (Primrec.const 2) hk
  have hL : Primrec L := powN hM (Primrec.const _)
  have ht : Primrec t := Primrec.nat_mul.comp hk (Primrec.const _)
  have hp (x) : 0 < L x := by unfold L M; positivity
  have hi : Primrec bits := Primrec.succ.comp (Primrec.nat_add.comp ht hk)
  have ha : PQ a := snap_prim hv hL hp hi u.A
  have hb : PQ b := snap_prim hv hL hp hi u.B
  have hw := power_prim u.H hL hp ht ha hb
  have hpart : PQ (fun x => part u (power u.H (t x) (L x) (a x) (b x))) :=
    PQ.cond (Primrec.const u.imag) hw.2 hw.1
  have hmul : PQ (fun x => multQ u (v x)) :=
    PQ.cond (run_prim hv (.const 0) u.region) (.const u.c) (.const 0)
  have hcut := Primrec.or.comp (run_prim hv (PQ.cast hM) u.A)
    (run_prim hv (PQ.cast (powN (Primrec.const 2) hj)) u.B)
  refine (PQ.cond hcut (.const 0)
    (hmul.mul ((((PQ.const 1).add ha).pow u.m).mul hpart))).of_eq fun x => ?_
  simp only [evalTerm,a,b,bits,t,L,M,k,Nat.cast_pow,Nat.cast_ofNat]

theorem list_prim (hj : Primrec j) (hv : ∀ i, PQ (fun x => v x i)) (ts : List (Term d)) :
    PQ (fun x => evalList ts (j x) (v x)) := by
  induction ts with
  | nil => exact .const 0
  | cons u ts ih => exact ((term_prim hj hv u).add ih).of_eq fun x => by simp [evalList]

private lemma total_prim {N : α → ℕ} (hN : Primrec N) {f : α → ℕ → ℚ}
    (hf : PQ (fun p : α × ℕ => f p.1 p.2)) :
    PQ (fun x => accumulate (f x) (N x) 0) := by
  obtain ⟨u,hu,eu⟩ := hf
  let h (x : α) (p : ℕ × ℕ) := Names.plus p.2 (u (x,p.1))
  have hh : Primrec₂ h :=
    prim_plus.comp (Primrec.snd.comp Primrec.snd)
      (hu.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
  refine ⟨_,Primrec.nat_rec' hN (Primrec.const 0) hh,fun x => ?_⟩
  simp only [accumulate_eq,zero_add]
  induction N x with
  | zero => simp [decode]
  | succ n ih =>
    simp only [Finset.sum_range_succ,h,decode_plus] at *
    rw [ih,eu]

theorem evaluate_prim (ts : List (Term d)) (hj : Primrec j) :
    PQ (fun x => evaluate ts (j x)) := by
  have hJ : Primrec (fun x => side (j x)) :=
    powN (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) hj)
  have hN := powN hJ (Primrec.const d)
  have hp (x : α) : 0 < side (j x) := by unfold side; positivity
  have hl (i : Fin d) : PQ (fun p : α × ℕ => digits d (side (j p.1)) p.2 i) := by
    have hu := hJ.comp (Primrec.fst (β := ℕ))
    have ht := Primrec.nat_div.comp Primrec.snd (powN hu (Primrec.const i.val))
    exact (PQ.cast (Primrec.nat_mod.comp ht hu)).divNat hu (fun _ => hp _)
  have hf := list_prim (hj.comp Primrec.fst) (v := fun p : α × ℕ => digits d (side (j p.1)) p.2) hl ts
  refine ((total_prim hN (f := fun x m => evalList ts (j x) (digits d (side (j x)) m)) hf).divNat
    hN (fun x => pow_pos (hp x) _)).of_eq fun x => ?_
  simp only [evaluate,Nat.cast_pow]

/-- Every fixed syntactic list and choice of constant has a primitive
recursive rational output program. -/
theorem calculate_prim (ts : List (Term d)) (c : ℕ) : PQ (calculate ts c) :=
  evaluate_prim ts (Primrec.nat_mul.comp (Primrec.const c) Primrec.succ)

end PrimePeriods.RationalGrid
#print axioms PrimePeriods.RationalGrid.calculate_prim
