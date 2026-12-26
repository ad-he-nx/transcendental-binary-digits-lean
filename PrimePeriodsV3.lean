module

public import Classification

@[expose] public section

/-!
# Executable rational quadrature, rounded register widths and diagonal clock allowances
-/

set_option autoImplicit false

/-!
# Executable exact comparison at an endpoint

To decide whether a rational r is at most the endpoint we evaluate
the vertical test at r minus a positive infinitesimal. This handles
equality without an oracle for real algebraic numbers.
-/
namespace PrimePeriods.RationalGrid
open Filter Topology
open scoped NNReal
variable {d : ℕ}

abbrev Vec (d : ℕ) := Fin d → ℚ
noncomputable def lift (x : Vec d) : Point d := fun i => x i

def plus : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::plus p q

def times : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a::p, q => plus (q.map (a*·)) (0::times p q)

def expand (x : Vec d) (r : ℚ) : Poly d → List ℚ
  | .coord j => [x j]
  | .last => [r,-1]
  | .add p q => plus (expand x r p) (expand x r q)
  | .mul p q => times (expand x r p) (expand x r q)
  | .const z => [z]

def positive : List ℚ → Bool
  | [] => false
  | a::p => if a = 0 then positive p else decide (0 < a)

def leftTest (x : Vec d) (r : ℚ) : Test d → Bool
  | .neg t => !(leftTest x r t)
  | .both t u => leftTest x r t && leftTest x r u
  | .pos p => positive (expand x r p)

noncomputable def ev (z : ℝ) : List ℚ → ℝ
  | [] => 0
  | a::p => a + z * ev z p

lemma ev_plus (z : ℝ) (p q : List ℚ) : ev z (plus p q) = ev z p + ev z q := by
  induction p generalizing q with
  | nil => simp [plus,ev]
  | cons a p ih => cases q <;> simp [plus,ev,ih]; ring

lemma ev_map (z : ℝ) (a : ℚ) (p : List ℚ) : ev z (p.map (a*·)) = a * ev z p := by
  induction p <;> simp [ev, *]; ring

lemma ev_times (z : ℝ) (p q : List ℚ) : ev z (times p q) = ev z p * ev z q := by
  induction p <;> simp [times,ev_plus,ev_map,ev, *]; ring

lemma ev_expand (x : Vec d) (r : ℚ) (z : ℝ) (p : Poly d) :
    ev z (expand x r p) = p.eval (lift x) (r-z) := by
  induction p <;> simp [expand,ev,Poly.eval,ev_plus,ev_times, *] <;> rfl

lemma ev_cont (p : List ℚ) : Continuous (fun z => ev z p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.mul ih)

lemma positive_correct (p : List ℚ) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, positive p = decide (0 < ev z p) := by
  induction p with
  | nil => simp [positive,ev]
  | cons a p ih =>
    have ht : Tendsto (fun z => ev z (a::p)) (𝓝[>] 0) (𝓝 (a:ℝ)) := by
      simpa only [ev,zero_mul,add_zero] using
        ((ev_cont (a::p)).continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    rcases lt_trichotomy a 0 with ha|ha|ha
    · filter_upwards [ht.eventually_lt_const (show (a:ℝ) < 0 by exact_mod_cast ha)] with z hz
      simp only [positive,if_neg ha.ne,decide_eq_decide]
      exact iff_of_false (not_lt.mpr ha.le) (not_lt.mpr hz.le)
    · subst a
      filter_upwards [ih,self_mem_nhdsWithin] with z hz hp
      have h : 0 < z := hp
      simp [positive,hz,ev,mul_pos_iff_of_pos_left h]
    · filter_upwards [ht.eventually_const_lt (show (0:ℝ) < a by exact_mod_cast ha)] with z hz
      simp [positive,ha.ne',ha,hz]

lemma left_correct (x : Vec d) (r : ℚ) (s : Test d) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, leftTest x r s = s.run (lift x) (r-z) := by
  induction s with
  | pos p => simpa only [leftTest,Test.run,ev_expand] using positive_correct (expand x r p)
  | neg s ih => filter_upwards [ih] with z hz; simp only [leftTest,Test.run,hz]
  | both s t ih jh =>
    filter_upwards [ih,jh] with z hz hw
    simp only [leftTest,Test.run,hz,hw]

end PrimePeriods.RationalGrid

/-!
# Binary search for the exact scaled floor

The recursion depth b gives exactly b comparisons. The upper endpoint
of the initial bracket is excluded.
-/
namespace PrimePeriods.RationalGrid
open Filter Topology
variable {d : ℕ}

theorem left_iff {x : Vec d} (hx : lift x ∈ cube d) {s : Test d} (hs : s.interval)
    {r : ℚ} (hr : 0 < (r:ℝ)) :
    leftTest x r s = true ↔ (r:ℝ) ≤ s.endpoint (lift x) := by
  have hc := left_correct x r s
  have hz : ∀ᶠ z : ℝ in 𝓝[>] 0, z < r := (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds
  constructor
  · intro h
    by_contra! hlt
    have hh : ∀ᶠ z : ℝ in 𝓝[>] 0, z < (r:ℝ) - s.endpoint (lift x) :=
      (eventually_lt_nhds (sub_pos.mpr hlt)).filter_mono nhdsWithin_le_nhds
    obtain ⟨z,he,hz',hh'⟩ := (hc.and (hz.and hh)).exists
    have := ((hs _ hx).2 _ (sub_nonneg.mpr hz'.le)).mp (he.symm.trans h)
    linarith
  · intro h
    obtain ⟨z,he,hz',hp⟩ := (hc.and (hz.and self_mem_nhdsWithin)).exists
    have hzp : 0 < z := hp
    exact he.trans (((hs _ hx).2 _ (sub_nonneg.mpr hz'.le)).mpr (by linarith))

def search (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, a => a
  | b+1, a =>
    let m := a + 2^b
    search f b (if f m then m else a)

theorem search_floor {f : ℕ → Bool} {v : ℝ} (hf : ∀ j : ℕ, 0 < j → (f j = true ↔ (j:ℝ) ≤ v))
    (b a : ℕ) (hl : (a:ℝ) ≤ v) (hr : v < a + (2:ℝ)^b) :
    ⌊v⌋ = (search f b a : ℤ) := by
  induction b generalizing a with
  | zero =>
    rw [search,Int.floor_eq_iff,Int.cast_natCast]
    exact ⟨hl,by simpa using hr⟩
  | succ b ih =>
    rw [search]
    have hm := hf (a+2^b) (by positivity)
    push_cast at hm
    rw [pow_succ] at hr
    split
    · rename_i h
      apply ih <;> push_cast <;> linarith [hm.mp h]
    · rename_i h
      exact ih a hl (lt_of_not_ge (mt hm.mpr h))

def snap (s : Test d) (x : Vec d) (L : ℚ) (b : ℕ) : ℚ :=
  (search (fun j => leftTest x (j/L) s) b 0 : ℚ) / L

theorem snap_correct {s : Test d} (hs : s.interval) {x : Vec d} (hx : lift x ∈ cube d)
    {L : ℚ} (hl : 0 < (L:ℝ)) {b : ℕ} (h : (L:ℝ)*s.endpoint (lift x) < (2:ℝ)^b) :
    (snap s x L b : ℝ) = Term.down L (s.endpoint (lift x)) := by
  have hf (j : ℕ) (hj : 0 < j) : leftTest x (j/L) s = true ↔ (j:ℝ) ≤ L*s.endpoint (lift x) := by
    rw [left_iff hx hs (by push_cast; positivity),Rat.cast_div,Rat.cast_natCast,div_le_iff₀ hl,mul_comm]
  have he := search_floor hf b 0 (by simpa using mul_nonneg hl.le (hs _ hx).1) (by simpa using h)
  simp only [snap,Term.down,he,Rat.cast_div,Rat.cast_natCast,Int.cast_natCast]

end PrimePeriods.RationalGrid

/-!
# Rounded complex powers using pairs of rationals
-/
namespace PrimePeriods.RationalGrid
open Term
variable {d : ℕ}

def evalQ (x : Vec d) (r : ℚ) : Poly d → ℚ
  | .coord j => x j
  | .last => r
  | .add p q => evalQ x r p + evalQ x r q
  | .mul p q => evalQ x r p * evalQ x r q
  | .const z => z

def runQ (x : Vec d) (r : ℚ) : Test d → Bool
  | .neg t => !(runQ x r t)
  | .both t u => runQ x r t && runQ x r u
  | .pos p => decide (0 < evalQ x r p)

lemma evalQ_correct (x : Vec d) (r : ℚ) (p : Poly d) :
    (evalQ x r p:ℝ) = p.eval (lift x) r := by
  induction p <;> simp [evalQ,Poly.eval, *]
  rfl

lemma runQ_correct (x : Vec d) (r : ℚ) (s : Test d) :
    runQ x r s = s.run (lift x) r := by
  induction s with
  | pos p =>
    rw [runQ,Test.run,← evalQ_correct,decide_eq_decide]
    exact_mod_cast Iff.rfl
  | neg _ ih => simp only [runQ,Test.run,ih]
  | both _ _ ih jh => simp only [runQ,Test.run,ih,jh]

abbrev Pair := ℚ × ℚ
noncomputable def embed (w : Pair) : ℂ := ⟨w.1,w.2⟩

def roundQ (L x : ℚ) := (⌊L*x⌋ : ℚ)/L

def squareQ (L : ℚ) (w : Pair) : Pair :=
  (roundQ (L^4) (w.1*w.1 - w.2*w.2),roundQ (L^4) (w.1*w.2 + w.2*w.1))

def start (H : ℕ) (L a b : ℚ) : Pair := (1 + (H-a)/L,b/L)

def power (H t : ℕ) (L a b : ℚ) : Pair :=
  (squareQ L)^[t] (start H L a b)

lemma roundQ_correct (L x : ℚ) : (roundQ L x:ℝ) = down L x := by
  simp only [roundQ,down,Rat.cast_div,Rat.cast_intCast,← Rat.cast_mul,Rat.floor_cast]

lemma squareQ_correct (L : ℚ) (w : Pair) :
    embed (squareQ L w) = roundedSquare L (embed w) := by
  apply Complex.ext <;>
    simp [squareQ,roundedSquare,embed,roundQ_correct,pow_two,Complex.mul_re,Complex.mul_im]

lemma start_correct (u : Term d) (L a b : ℚ) :
    embed (start u.H L a b) = 1 + u.z a b / ((L:ℝ):ℂ) := by
  apply Complex.ext <;>
    simp [start,embed,Term.z,Complex.div_ofReal_re,Complex.div_ofReal_im]

theorem power_correct (u : Term d) (t : ℕ) (L a b : ℚ) :
    embed (power u.H t L a b) =
      (roundedSquare L)^[t] (1 + u.z a b / ((L:ℝ):ℂ)) := by
  unfold power
  induction t with
  | zero => exact start_correct u L a b
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',squareQ_correct,ih]

def part (u : Term d) (w : Pair) : ℚ := if u.imag then w.2 else w.1

lemma part_correct (u : Term d) (w : Pair) : (part u w:ℝ) = u.component (embed w) := by
  unfold part component
  split <;> rfl

end PrimePeriods.RationalGrid

/-!
# An executable grid score for arbitrary valid lists

Use even k = 2j so that the test against the square root of M
also has a rational threshold.
-/
namespace PrimePeriods.RationalGrid
open Term Quadrature
variable {d : ℕ} {C : Family}

def multQ (u : Term d) (x : Vec d) : ℚ := if runQ x 0 u.region then u.c else 0

def evalTerm (u : Term d) (j : ℕ) (x : Vec d) : ℚ :=
  let k := 2*j
  let M := (2:ℚ)^k
  if runQ x M u.A || runQ x ((2:ℚ)^j) u.B then 0 else
    let L := M^(u.m+5)
    let t := k*(u.m+5)
    let a := snap u.A x L (t+k+1)
    let b := snap u.B x L (t+k+1)
    multQ u x * ((1+a)^u.m * part u (power u.H t L a b))

lemma multQ_correct (u : Term d) (x : Vec d) : (multQ u x:ℝ) = u.mult (lift x) := by
  simp only [multQ,runQ_correct,Rat.cast_zero,Term.mult,bit]
  split <;> simp

lemma cutoff {s : Test d} (hs : s.interval) {x : Vec d} (hx : lift x ∈ cube d) (j : ℕ) :
    runQ x ((2:ℚ)^j) s = true ↔ (2:ℝ)^j < s.endpoint (lift x) := by
  rw [runQ_correct,Rat.cast_pow,Rat.cast_ofNat]
  exact (hs _ hx).2 _ (by positivity)

lemma cutoff_sq {s : Test d} (hs : s.interval) {x : Vec d} (hx : lift x ∈ cube d) (j : ℕ) :
    runQ x ((2:ℚ)^j) s = true ↔ (2:ℝ)^(2*j) < s.endpoint (lift x)^2 := by
  rw [cutoff hs hx,mul_comm 2 j,pow_mul]
  exact (sq_lt_sq₀ (by positivity) (hs _ hx).1).symm

lemma enough (m k : ℕ) {a : ℝ} (ha : a ≤ (2:ℝ)^k) :
    ((2:ℝ)^k)^(m+5)*a < (2:ℝ)^(k*(m+5)+k+1) := by
  rw [pow_succ (2:ℝ) (k*(m+5)+k),pow_add (2:ℝ) (k*(m+5)),pow_mul]
  exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans_lt
    (lt_mul_of_one_lt_right (by positivity) (by norm_num))

theorem evalTerm_correct {u : Term d} (hu : u.valid C) {x : Vec d} (hx : lift x ∈ cube d) (j : ℕ) :
    (evalTerm u j x:ℝ) = u.gridScore (2*j) (lift x) := by
  simp only [evalTerm,gridScore,Bool.or_eq_true,cutoff hu.1 hx,cutoff_sq hu.2.1 hx]
  split
  · exact Rat.cast_zero
  rename_i h
  push_neg at h
  let k := 2*j
  let L := ((2:ℚ)^k)^(u.m+5)
  have he : (L:ℝ) = ((2:ℝ)^k)^(u.m+5) := by simp [L]
  have hl : 0 < (L:ℝ) := by rw [he]; positivity
  have hb : u.B.endpoint (lift x) ≤ (2:ℝ)^k := by
    have hm : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    have hh : u.B.endpoint (lift x)^2 ≤ (2:ℝ)^k := h.2
    nlinarith
  have ha := snap_correct hu.1 hx hl (by rw [he]; exact enough u.m k h.1 :
    (L:ℝ)*u.A.endpoint (lift x) < (2:ℝ)^(k*(u.m+5)+k+1))
  have hb' := snap_correct hu.2.1 hx hl (by rw [he]; exact enough u.m k hb :
    (L:ℝ)*u.B.endpoint (lift x) < (2:ℝ)^(k*(u.m+5)+k+1))
  unfold L k at ha hb'
  simp only [Rat.cast_mul,Rat.cast_pow,Rat.cast_add,Rat.cast_one,multQ_correct,
    part_correct,power_correct,ha,hb',Rat.cast_ofNat]

def evalList (ts : List (Term d)) (j : ℕ) (x : Vec d) : ℚ :=
  (ts.map (fun u => evalTerm u j x)).sum

theorem evalList_correct {ts : List (Term d)} (h : ∀ u ∈ ts, u.valid C)
    {x : Vec d} (hx : lift x ∈ cube d) (j : ℕ) :
    (evalList ts j x:ℝ) = approxList ts true (2*j) (lift x) := by
  induction ts with
  | nil => simp [evalList,approxList,total]
  | cons u ts ih =>
    change ((evalTerm u j x + evalList ts j x : ℚ) : ℝ) =
      u.gridScore (2*j) (lift x) + approxList ts true (2*j) (lift x)
    rw [Rat.cast_add,evalTerm_correct (h u (by simp)) hx,ih (fun v hv => h v (List.mem_cons_of_mem u hv))]

end PrimePeriods.RationalGrid

/-!
# Streaming rational quadrature

The loop carries one running rational sum. The address counter
selects a point by its base-J digits.
-/
namespace PrimePeriods.RationalGrid
open Grid Vertical Quadrature Finset
variable {d : ℕ} {C : Family}

def digits (d J a : ℕ) : Vec d := fun i => ((a / J^i.val % J : ℕ) : ℚ) / J

def accumulate (f : ℕ → ℚ) : ℕ → ℚ → ℚ
  | 0, z => z
  | a+1, z => accumulate f a (z + f a)

lemma accumulate_eq (f : ℕ → ℚ) (n : ℕ) (z : ℚ) :
    accumulate f n z = z + ∑ a ∈ range n, f a := by
  induction n generalizing z with
  | zero => simp [accumulate]
  | succ n ih =>
    rw [accumulate,ih,sum_range_succ]
    ring

def side (j : ℕ) := 2^(2*j)
def evaluate (ts : List (Term d)) (j : ℕ) : ℚ :=
  let J := side j
  accumulate (fun a => evalList ts j (digits d J a)) (J^d) 0 / (J:ℚ)^d

lemma digits_eq (J : ℕ) (a : Fin (J^d)) :
    lift (digits d J a) = sample (finFunctionFinEquiv.symm a) 0 := by
  ext i
  simp [lift,digits,sample,finFunctionFinEquiv_symm_apply_val]

theorem evaluate_correct {ts : List (Term d)} (h : ∀ u ∈ ts, u.valid C) (j : ℕ) :
    (evaluate ts j : ℝ) = average (side j) (approxList ts true (2*j)) 0 := by
  simp only [evaluate,accumulate_eq,zero_add,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,
    Rat.cast_sum,average,sum_range]
  congr 1
  apply Fintype.sum_equiv finFunctionFinEquiv.symm
  intro a
  have hx : lift (digits d (side j) a) ∈ cube d := by
    rw [digits_eq]
    exact grid_mem (by unfold side; positivity) _ (zero_mem d)
  rw [evalList_correct h hx,digits_eq]
  rfl

end PrimePeriods.RationalGrid

/-!
# A single rational algorithm with a linear precision schedule
-/
namespace PrimePeriods.RationalGrid
open Grid Vertical Quadrature
variable {d : ℕ} {C : Family}

def calculate (ts : List (Term d)) (c n : ℕ) : ℚ := evaluate ts (c*(n+1))

lemma budget {K : ℝ} {N : ℕ} (_hK : 0 < K) :
    ∃ B : ℕ, ∀ n : ℕ, N ≤ 2^((B+1)*(n+1)) ∧
      K / ((2^((B+1)*(n+1)):ℕ):ℝ) ≤ (Names.eps n:ℝ) := by
  obtain ⟨b,hb⟩ := exists_nat_gt K
  let B := b+N
  refine ⟨B,fun n => ?_⟩
  have hh : B+(n+1) ≤ (B+1)*(n+1) := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _
  have hp := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hh
  have hB := @Nat.lt_two_pow_self B
  have h1 : N ≤ 2^((B+1)*(n+1)) :=
    (show N ≤ B by unfold B; omega).trans
      (hB.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨h1,?_⟩
  have hk : K ≤ (2:ℝ)^B := hb.le.trans (by exact_mod_cast (show b ≤ 2^B by unfold B at *; omega))
  have hm : K * (2:ℝ)^(n+1) ≤ (2:ℝ)^((B+1)*(n+1)) := by
    refine (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (2:ℝ)^(n+1))).trans ?_
    rw [← pow_add]
    exact_mod_cast hp
  simp only [Names.eps,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,
    div_pow,one_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hm

theorem schedule {ts : List (Term d)} (h : ∀ u ∈ ts, u.valid C) :
    ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ,
      |(calculate ts c n : ℝ) - integralValue ts| ≤ (Names.eps n:ℝ) ∧
      side (c*(n+1)) ^ d = 2^((2*c*d)*(n+1)) := by
  obtain ⟨D,N,K,hd,_,hk,hr⟩ := raw_modulus h
  obtain ⟨B,hB⟩ := budget (N:=N) hk
  let c := (B+1)*D
  refine ⟨c,by unfold c; positivity,fun n => ⟨?_,?_⟩⟩
  · rw [calculate,evaluate_correct h]
    refine le_trans (hr _ (hB n).1 _ ?_ true 0 (zero_mem d)) (hB n).2
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    rw [show (B+1)*(n+1)*D = c*(n+1) by unfold c; ring]
    omega
  · rw [side,← pow_mul]
    congr 1
    ring

end PrimePeriods.RationalGrid

/-!
# Cumulative simulation allowance in the diagonal construction

Stage t in this file is stage t+1 in the paper. Hence m+1 = 4t+13.
The bound permits a fixed power r of the entire clock allowance. It
counts simulation budgets, independently of the cost of the relation R.
-/
namespace PrimePeriods.Diagonal
open Finset

def allowance (R : Relation) (clock : ℕ → ℕ) (t : ℕ) : ℕ :=
  if acts R clock t then 2^(clock (index R clock t)*(4*t+13)) else 0

theorem total_allowance (R : Relation) (clock : ℕ → ℕ) (r n : ℕ) :
    (∑ t ∈ range n, (allowance R clock t)^r) ≤
      2^((13*r+1)*(n+1)*Nat.log 2 (n+2)) := by
  let L := Nat.log 2 (n+2)
  have hl : 0 < L := Nat.log_pos (by decide) (by omega)
  let A := L*(13*(n+1))
  have hs (t : ℕ) (ht : t ∈ range n) : allowance R clock t ≤ 2^A := by
    have hu := mem_range.mp ht
    unfold allowance
    split
    · rename_i h
      have hh : clock (index R clock t) ≤ L :=
        (ready_iff.mp h).1.trans (Nat.log_mono_right (by omega))
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hh (by omega))
    · exact Nat.zero_le _
  have hb := sum_le_card_nsmul (range n) (fun t => (allowance R clock t)^r)
    ((2^A)^r) (fun t ht => Nat.pow_le_pow_left (hs t ht) r)
  rw [card_range,smul_eq_mul] at hb
  refine hb.trans ((Nat.mul_le_mul_right _ (@Nat.lt_two_pow_self n).le).trans ?_)
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
  have he : (13*r+1)*(n+1)*Nat.log 2 (n+2) = (n+1)*L + A*r := by unfold A L; ring
  rw [he]
  exact Nat.add_le_add_right ((Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ hl)) _

end PrimePeriods.Diagonal

/-!
# Magnitude of every retained intermediate state, including the initial value
-/
noncomputable section
namespace PrimePeriods.Rounding
open Term

lemma intermediate {L H R : ℝ} (hL : 1 ≤ L) (hh : 0 ≤ H) (_hR : 0 ≤ R)
    (hsmall : 4*(2+R^2) ≤ L) {z z' : ℂ} (hz : z.re ≤ H)
    (hzr : ‖z‖ ≤ R) (he : ‖z'-z‖ ≤ 2/L) {j : ℕ} (hj : (2:ℝ)^j ≤ L) :
    ‖(roundedSquare L)^[j] (1 + z' / (L:ℂ))‖ ≤ Real.exp (H+1) := by
  have hp := zero_lt_one.trans_le hL
  let a := (2+R^2)/L^2
  have ha : 0 ≤ a := by unfold a; positivity
  have hs : 4*L*a ≤ 1 := by
    unfold a
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < L^2)]
    linarith [mul_le_mul_of_nonneg_left hsmall hp.le]
  have hr : 2/L^4 ≤ a := by
    refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 < L^2)
      (pow_le_pow_right₀ hL (by decide : 2 ≤ 4))).trans ?_
    exact div_le_div_of_nonneg_right (by nlinarith : 2 ≤ 2+R^2) (by positivity)
  have he' : ‖z/(L:ℂ)‖ ≤ R/L := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact div_le_div_of_nonneg_right hzr hp.le
  have hl : R / L ≤ 1 := (div_le_iff₀ hp).mpr (by nlinarith [sq_nonneg (R-1)])
  have he'' := Complex.norm_exp_sub_one_sub_id_le (he'.trans hl)
  have hw : ‖(1+z'/(L:ℂ))-Complex.exp (z/(L:ℂ))‖ ≤ a := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (1+z/(L:ℂ)) _).trans ?_
    rw [add_sub_add_left_eq_sub,← sub_div,norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,
      norm_sub_rev (1+z/(L:ℂ)),← sub_sub]
    refine (add_le_add (div_le_div_of_nonneg_right he hp.le)
      (he''.trans (pow_le_pow_left₀ (norm_nonneg _) he' 2))).trans_eq ?_
    unfold a
    ring
  have hz' : (z/(L:ℂ)).re ≤ H/L := by
    rw [Complex.div_ofReal_re]
    exact div_le_div_of_nonneg_right hz hp.le
  have ht := iterate hh hp ha hs hr _ _ hz' hw j hj
  have ht1 : 0 ≤ (2:ℝ)^j / L := by positivity
  have ht2 : (2:ℝ)^j / L ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using hj)
  have he1 : ‖Complex.exp ((2:ℂ)^j*(z/(L:ℂ)))‖ ≤ Real.exp (H*((2:ℝ)^j/L)) := by
    rw [Complex.norm_exp,Real.exp_le_exp]
    have hc : (2:ℂ)^j = Complex.ofReal ((2:ℝ)^j) := by simp
    rw [hc,Complex.re_ofReal_mul]
    exact (mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ (2:ℝ)^j)).trans_eq (by ring)
  have he2 : 2 * ((2*(2:ℝ)^j-1)*a) ≤ (2:ℝ)^j/L := by
    rw [le_div_iff₀ hp]
    have := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (2:ℝ)^j)
    linarith [mul_nonneg hp.le ha]
  exact (growth hh ht1 (by linarith) he1 ht he2 ht2).trans
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) ht2))

variable {d : ℕ}

theorem states (u : Term d) (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hM : 44 ≤ (2:ℝ)^k) (hH : (u.H:ℝ) ≤ (2:ℝ)^k)
    (hA : a ≤ (2:ℝ)^k) (hB : b^2 ≤ (2:ℝ)^k) :
    ∀ i : ℕ, i ≤ k*(u.m+5) →
    let M := (2:ℝ)^k
    let L := M^(u.m+5)
    let w := 1 + u.z (down L a) (down L b) / (L:ℂ)
    ‖(roundedSquare L)^[i] w‖ ≤ Real.exp (u.H+1) := by
  intro i hi M L w
  change 44 ≤ M at hM
  change (u.H:ℝ) ≤ M at hH
  change a ≤ M at hA
  change b^2 ≤ M at hB
  have hm : 1 ≤ M := by linarith
  have hmp : 0 < M := by linarith
  have hl : 1 ≤ L := one_le_pow₀ hm
  have hlp : 0 < L := by linarith
  have hb' : b ≤ M := by nlinarith
  obtain ⟨hz,hz'⟩ := z_bounds u ha hb hA hb'
  have hR : ‖u.z a b‖ ≤ 3*M := hz'.trans (by linarith)
  have hc : 2+(3*M)^2 ≤ 11*M^2 := by nlinarith
  have hs : 4*(2+(3*M)^2) ≤ L := by
    refine le_trans (b := M^3) ?_ (pow_le_pow_right₀ hm (by omega : 3 ≤ u.m+5))
    linarith [mul_le_mul_of_nonneg_right hM (sq_nonneg M)]
  have hj : (2:ℝ)^(k*(u.m+5)) = L := pow_mul _ _ _
  exact intermediate hl (Nat.cast_nonneg u.H) (by positivity : 0 ≤ 3*M) hs hz hR
    (z_rounded u hlp a b) ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi).trans_eq hj)

end PrimePeriods.Rounding
end

/-!
# Linear bit width of rounded registers

After each square the two stored coordinates have a common power-of-two
denominator. The exponent in the numerator bound is affine in k.
-/
noncomputable section
namespace PrimePeriods.Rounding
open Term

lemma scaled_word {t H : ℕ} {x : ℝ} (h : |down ((2:ℝ)^t) x| ≤ Real.exp (H+1)) :
    ∃ z : ℤ, down ((2:ℝ)^t) x = z / (2:ℝ)^t ∧ z.natAbs ≤ 2^(2*(H+1)+t) := by
  let z := ⌊(2:ℝ)^t*x⌋
  refine ⟨z,rfl,?_⟩
  have hh : Real.exp (H+1) ≤ (2:ℝ)^(2*(H+1)) := by
    rw [pow_mul]
    exact (by simpa using Certificate.exp_nat (H+1) : Real.exp (H+1) ≤ (3:ℝ)^(H+1)).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have he : |(z:ℝ)| ≤ (2:ℝ)^(2*(H+1)+t) := by
    rw [pow_add]
    change |(z:ℝ)/(2:ℝ)^t| ≤ _ at h
    rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^t)] at h
    exact (div_le_iff₀ (by positivity : 0 < (2:ℝ)^t)).mp (h.trans hh)
  have he' : |z| ≤ (2:ℤ)^(2*(H+1)+t) := by exact_mod_cast he
  rw [← Int.natCast_natAbs] at he'
  exact_mod_cast he'

theorem register_width {d : ℕ} (u : Term d) (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hM : 44 ≤ (2:ℝ)^k) (hH : (u.H:ℝ) ≤ (2:ℝ)^k)
    (hA : a ≤ (2:ℝ)^k) (hB : b^2 ≤ (2:ℝ)^k)
    (i : ℕ) (hi : i+1 ≤ k*(u.m+5)) :
    let L := ((2:ℝ)^k)^(u.m+5)
    let w := 1 + u.z (down L a) (down L b) / (L:ℂ)
    let y := (roundedSquare L)^[i+1] w
    let t := k*(u.m+5)*4
    ∀ x ∈ ({y.re,y.im} : Set ℝ), ∃ z : ℤ, x = z / (2:ℝ)^t ∧ z.natAbs ≤ 2^(2*(u.H+1)+t) := by
  intro L w y t x hx
  have h : ‖y‖ ≤ Real.exp (u.H+1) := states u k ha hb hM hH hA hB _ hi
  have ht : L^4 = (2:ℝ)^t := by unfold L t; rw [pow_mul _ (k*(u.m+5)),pow_mul]
  have hx' : |x| ≤ Real.exp (u.H+1) := by
    rcases hx with rfl|hx
    · exact (Complex.abs_re_le_norm _).trans h
    · rw [Set.mem_singleton_iff.mp hx]
      exact (Complex.abs_im_le_norm _).trans h
  have hd : ∃ r : ℝ, x = down ((2:ℝ)^t) r := by
    rw [← ht]
    unfold y at hx
    rw [Function.iterate_succ_apply'] at hx
    rcases hx with rfl|hx
    · exact ⟨_,rfl⟩
    · exact ⟨_,Set.mem_singleton_iff.mp hx⟩
  obtain ⟨r,rfl⟩ := hd
  exact scaled_word hx'

end PrimePeriods.Rounding
end

#print axioms PrimePeriods.RationalGrid.left_correct
#print axioms PrimePeriods.RationalGrid.left_iff
#print axioms PrimePeriods.RationalGrid.search_floor
#print axioms PrimePeriods.RationalGrid.snap_correct
#print axioms PrimePeriods.RationalGrid.power_correct
#print axioms PrimePeriods.RationalGrid.evalTerm_correct
#print axioms PrimePeriods.RationalGrid.evalList_correct
#print axioms PrimePeriods.RationalGrid.evaluate_correct
#print axioms PrimePeriods.RationalGrid.schedule
#print axioms PrimePeriods.Diagonal.total_allowance
#print axioms PrimePeriods.Rounding.states
#print axioms PrimePeriods.Rounding.register_width
