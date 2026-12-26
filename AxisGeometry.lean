module

public import AxisTests
public import AxisPhase

@[expose] public section

/-!
Geometric surjectivity of the finite grammar. Absorb the unbounded
coordinate by the rational substitution r/(1-r); then absorb the entire
amplitude by one polynomial sign formula. All auxiliaries are eliminated
before constructing the rational sums.
-/

set_option autoImplicit false
noncomputable section
namespace PrimePeriods.UP
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Brackets Rearrange CubeForms
open scoped Classical ENNReal
variable {d : ℕ}

lemma join_in {x : Point d} (hx : x ∈ cube d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    join t x ∈ cube (d+1) := by
  constructor
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact (join_last t x).symm ▸ ht.1
    · change 0 ≤ drop (join t x) i
      rw [drop_join]; exact hx.1 i
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change join t x (Fin.last d) ≤ 1
      rw [join_last]; exact ht.2
    · change drop (join t x) i ≤ 1
      rw [drop_join]; exact hx.2 i

/- A single extra gate tests the amplitude against a uniform variable.
The endpoint functions need no real coefficients or implicit roots. -/
set_option maxHeartbeats 900000 in
theorem gate_reduce (p : Piece d) (hp : Admissible .bounded p)
    (i j : Fin d) (B : ℕ) (ha : ∀ x ∈ cube d, p.a x = v (x i))
    (hb : ∀ x ∈ cube d, p.b x = (B:ℝ) * x j) :
    value p ∈ space true := by
  obtain ⟨m,M,h⟩ := hp
  let s : SAMap (Point (d+1)) Prop :=
    ⟨fun z => z (Fin.last d) < p.w (drop z) / (1 + p.a (drop z))^m,by unfold drop; sadef⟩
  let u : Block := ⟨d+1,cut s,p.c,m,p.H,B,i.castSucc,j.castSucc,p.imag⟩
  let w : Term (d+1) := u.term true
  have hw : w.valid .bounded := u.valid true
  have he (z : Point (d+1)) (hz : z ∈ cube (d+1)) : w.A.endpoint z = p.a (drop z) := by
    rw [ha _ (drop_mem hz)]
    exact (radial_spec i.castSucc).2 z hz
  have hf (z : Point (d+1)) (hz : z ∈ cube (d+1)) : w.B.endpoint z = p.b (drop z) := by
    rw [hb _ (drop_mem hz)]
    exact (angular_spec j.castSucc B).2 z hz
  refine ⟨[u],?_⟩
  rw [mass,List.map_singleton,List.sum_singleton]
  change integralValue [w] = _
  rw [(integral_sum (C := .bounded) (ws := [w]) (by simpa using hw)).2,
    List.map_singleton,List.sum_singleton,slice hw,value]
  refine setIntegral_congr_fun (show MeasurableSet (cube d) from measurableSet_Icc) ?_
  intro x hx
  obtain ⟨h₁,_,hw₁,hw₂,_,_⟩ := h x hx
  let L := (1+p.a x)^m
  have hl : 0 < L := by unfold L; positivity
  calc
    _ = ∫ t in Icc (0:ℝ) 1, if t < p.w x/L then L * factor p x else 0 := by
      refine setIntegral_congr_fun measurableSet_Icc ?_
      intro t ht
      have hz := join_in hx ht
      simp only [Term.exactScore,he _ hz,hf _ hz,drop_join]
      simp only [Term.mult,bit,show w.region = cut s from rfl,cut_run,
        show s.toFun (join t x) = (t < p.w x/L) by simp [s,join_last,drop_join,L]]
      unfold L factor
      split
      · simp only [Term.component,Term.z,show w.c = p.c from rfl,show w.m = m from rfl,
          show w.imag = p.imag from rfl,show w.H = p.H from rfl]
        ring
      · ring
    _ = _ := by
      rw [slice_constant (div_nonneg hw₁ hl.le) ((div_le_one hl).mpr hw₂),
        ← mul_assoc,div_mul_cancel₀ _ hl.ne']

lemma radial_integral (a H : ℝ) (ha : 0 ≤ a) :
    (∫ r in Icc (0:ℝ) 1, (1+v r)^2 *
      (if a < v r then Real.exp (H-v r) else 0)) = Real.exp (H-a) := by
  let g : ℝ → ℝ := (Ioi a).indicator (fun t => Real.exp (H-t))
  rw [← setIntegral_congr_set Ioo_ae_eq_Icc]
  change (∫ r in Ioo (0:ℝ) 1, (1+v r)^2 * g (v r)) = _
  rw [← Layers.v_integral]
  unfold g
  rw [setIntegral_indicator measurableSet_Ioi,
    inter_eq_self_of_subset_right (Ioi_subset_Ioi ha),Regular.tail_exp]

set_option maxHeartbeats 900000 in
theorem ray_reduce (p : Piece d) (hp : Admissible .bounded p)
    (i : Fin d) (B : ℕ) (hb : ∀ x ∈ cube d, p.b x = (B:ℝ) * x i) :
    value p ∈ space true := by
  let A : SAMap (Point (d+1)) ℝ :=
    ⟨fun z => v (z (Fin.last d)),by unfold v; sadef⟩
  let W : SAMap (Point (d+1)) ℝ :=
    ⟨fun z => if p.a (drop z) < A z then p.w (drop z) * (1+A z)^2 else 0,
      by unfold drop; sadef⟩
  let q : Piece (d+1) :=
    ⟨p.c,W,A,⟨fun z => p.b (drop z),by unfold drop; sadef⟩,p.H,p.imag⟩
  obtain ⟨m,M,h⟩ := hp
  have hq : Admissible .bounded q := by
    refine ⟨m+2,M,fun z hz => ?_⟩
    obtain ⟨ha,hb',hw,hw',hB,_⟩ := h _ (drop_mem hz)
    have hA : 0 ≤ A z := div_nonneg (hz.1 _) (sub_nonneg.mpr (hz.2 _))
    refine ⟨hA,hb',?_,?_,hB,fun he => by contradiction⟩
    · change 0 ≤ W z
      simp only [W]
      split <;> positivity
    · change W z ≤ (1+A z)^(m+2)
      simp only [W]
      split
      · rename_i hle
        rw [pow_add]
        exact mul_le_mul_of_nonneg_right
          (hw'.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)) (sq_nonneg _)
      · positivity
  have hs : value q ∈ space true :=
    gate_reduce q hq (Fin.last d) i.castSucc B (fun _ _ => rfl)
      (fun z hz => hb _ (drop_mem hz))
  suffices hh : value q = value p by rwa [← hh]
  rw [slice_inner hq,value]
  refine setIntegral_congr_fun (show MeasurableSet (cube d) from measurableSet_Icc) ?_
  intro x hx
  let c := p.w x * (p.c:ℝ) * osc p.imag (p.b x)
  have he (t : ℝ) : q.w (join t x) * factor q (join t x) =
      c * ((1+v t)^2 * (if p.a x < v t then Real.exp (p.H-v t) else 0)) := by
    rw [factor_eq]
    simp only [q,W,A,drop_join,join_last,c]
    split <;> ring
  simp_rw [he]
  rw [integral_const_mul,radial_integral _ _ (h _ hx).1,factor_eq]
  unfold c
  ring

end PrimePeriods.UP

noncomputable section
namespace PrimePeriods.UP
open CubeForms

theorem bounded : PeriodClass .bounded ≤ space true := by
  intro x hx
  obtain ⟨d,l,hl,rfl⟩ := (iff_list _ _).mpr ((lemma4 _ _).mp hx)
  clear hx
  induction l with
  | nil => exact (space true).zero_mem
  | cons p l ih =>
    rw [List.forall_mem_cons] at hl
    rw [List.map_cons,List.sum_cons]
    exact (space true).add_mem
      (phase_reduce (space true) (fun q hq => ray_reduce q hq) p hl.1) (ih hl.2)

/-- The grammar is total and hits exactly the two integral classes. -/
theorem finite_formula (e : Bool) (x : ℝ) :
    x ∈ PeriodClass (mode e) ↔ ∃ l : List Block, mass e l = x := by
  have h : PeriodClass (mode e) = space e := by
    refine le_antisymm ?_ (space_le e)
    cases e
    · exact ordinary
    · exact bounded
  rw [h]; rfl

end PrimePeriods.UP
#print axioms PrimePeriods.UP.finite_formula
