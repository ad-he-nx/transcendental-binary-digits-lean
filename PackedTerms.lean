module

public import SemialgebraicTerms

@[expose] public section

/-!
A total representation of raw list values. Every parameter gives a valid
term by clipping at zero and, in the bounded family, at the chosen phase
bound. Every previously valid term has the same integral as one of these.
No algorithm for validating arbitrary input syntax is needed.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Brackets
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory
open scoped Classical
variable {d : ℕ} {C : Family}

abbrev Pack (d : ℕ) :=
  ((ℚ × ℕ × ℕ) × (Bool × ℕ)) ×
    SAMap (Point d) Prop × SAMap (Point d) ℝ × SAMap (Point d) ℝ

def cut (s : SAMap (Point d) Prop) : Test d :=
  (test_of_sa (p := fun z : Point d × ℝ => s z.1) (by sadef)).choose

theorem cut_run (s : SAMap (Point d) Prop) (x : Point d) :
    (cut s).run x 0 = true ↔ s x :=
  (test_of_sa (p := fun z : Point d × ℝ => s z.1) (by sadef)).choose_spec x 0

def phase (C : Family) (u : Pack d) : SAMap (Point d) ℝ :=
  if C = .bounded then ⟨fun x => min (u.1.2.2:ℝ) (u.2.2.2 x),by sadef⟩ else u.2.2.2

def item (C : Family) (u : Pack d) : Term d :=
  ⟨u.1.1.1,cut u.2.1,u.1.1.2.1,u.1.1.2.2,(endpoint_of_sa u.2.2.1).choose,
    (endpoint_of_sa (phase C u)).choose,u.1.2.1,none,u.1.2.2⟩

theorem item_A (C : Family) (u : Pack d) (x : Point d) :
    (item C u).A.endpoint x = max 0 (u.2.2.1 x) :=
  (endpoint_of_sa u.2.2.1).choose_spec.2 x

theorem item_B (C : Family) (u : Pack d) (x : Point d) :
    (item C u).B.endpoint x = max 0 (phase C u x) :=
  (endpoint_of_sa (phase C u)).choose_spec.2 x

theorem valid (C : Family) (u : Pack d) : (item C u).valid C := by
  refine ⟨(endpoint_of_sa _).choose_spec.1,(endpoint_of_sa _).choose_spec.1,?_⟩
  rintro rfl x _
  rw [item_B]
  change max 0 (phase .bounded u x) ≤ (u.1.2.2:ℝ)
  simp only [phase,ite_true]
  exact max_le (by positivity) (min_le_left _ _)

theorem represents {w : Term d} (h : w.valid C) : ∃ u : Pack d, amount (item C u) = amount w := by
  obtain ⟨a,ha⟩ := extend_endpoint h.1
  obtain ⟨b,hb⟩ := extend_endpoint h.2.1
  let s : SAMap (Point d) Prop := ⟨fun x => w.region.run x 0 = true,
    (sa_test w.region).comp (show SA ∅ (fun x : Point d => (x,(0:ℝ))) by sadef)⟩
  let u : Pack d := (((w.c,w.m,w.H),w.imag,w.phaseBound),s,a,b)
  refine ⟨u,setIntegral_congr_fun (show MeasurableSet (cube d) from measurableSet_Icc) ?_⟩
  intro x hx
  have he : (item C u).A.endpoint x = w.A.endpoint x := by
    rw [item_A]
    change max 0 (a x) = _
    rw [ha x hx,max_eq_right (h.1 x hx).1]
  have hf : (item C u).B.endpoint x = w.B.endpoint x := by
    rw [item_B]
    have hg : phase C u x = w.B.endpoint x := by
      unfold phase
      split
      · rename_i hC
        change min (w.phaseBound:ℝ) (b x) = _
        rw [hb x hx,min_eq_right (h.2.2 hC x hx)]
      · exact hb x hx
    rw [hg,max_eq_right (h.2.1 x hx).1]
  have hg : (item C u).region.run x 0 = w.region.run x 0 := by
    exact Bool.eq_iff_iff.mpr (cut_run s x)
  simp only [Term.exactScore,Term.mult,he,hf,hg]
  rfl

def sumValues (C : Family) (us : List (Pack d)) := (us.map (fun u => amount (item C u))).sum

theorem integral_sum {ws : List (Term d)} (h : ∀ w ∈ ws, w.valid C) :
    IntegrableOn (score ws) (cube d) ∧ integralValue ws = (ws.map amount).sum := by
  induction ws with
  | nil =>
    have he : score ([] : List (Term d)) = fun _ => 0 := by ext; simp [score,total]
    rw [integralValue,he]
    exact ⟨integrableOn_zero,by simp⟩
  | cons w ws ih =>
    obtain ⟨hg,he⟩ := ih (fun u hu => h _ (List.mem_cons_of_mem _ hu))
    have hf := integrable (h w (List.mem_cons_self ..))
    have hm : score (w::ws) = fun x => w.exactScore x + score ws x := by
      ext x
      simp [score,total]
    rw [integralValue,hm,List.map_cons,List.sum_cons,integral_add hf hg]
    exact ⟨hf.add hg,congrArg (amount w + ·) he⟩

theorem sum_mem (hC : C ≠ .ordinary) (hd : 1 ≤ d) (us : List (Pack d)) :
    ListPeriod C (sumValues C us) := by
  have hh : ∀ w ∈ us.map (item C), w.valid C := by
    intro w hw
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hw
    exact valid C u
  refine ⟨d,hd,.exponential (us.map (item C)),fun w hw => ⟨hh w hw,fun e => (hC e).elim⟩,?_⟩
  change integralValue _ = _
  simpa [sumValues,List.map_map,Function.comp_def] using (integral_sum hh).2

theorem sum_surj {ws : List (Term d)} (h : ∀ w ∈ ws, w.valid C) :
    ∃ us : List (Pack d), sumValues C us = integralValue ws := by
  rw [(integral_sum h).2]
  induction ws with
  | nil => exact ⟨[],rfl⟩
  | cons w ws ih =>
    obtain ⟨u,hu⟩ := represents (h w (List.mem_cons_self ..))
    obtain ⟨us,hus⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    exact ⟨u::us,by simp [sumValues,hu,show (us.map (fun u => amount (item C u))).sum = _
      from hus]⟩

abbrev Listing := Σ d : ℕ, List (Pack (d+1))
def totalValue (C : Family) (z : Listing) := sumValues C z.2

theorem range_eq (hC : C ≠ .ordinary) (x : ℝ) :
    ListPeriod C x ↔ ∃ z, totalValue C z = x := by
  refine ⟨?_,fun ⟨z,hz⟩ => hz ▸ sum_mem hC (Nat.succ_pos _) z.2⟩
  rintro ⟨d,hd,f,hf,rfl⟩
  cases f with
  | ordinary _ => exact (hC hf).elim
  | exponential ws =>
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨us,hu⟩ := sum_surj (C := C) (ws := ws) (fun w hw => (hf w hw).1)
      exact ⟨⟨d,us⟩,hu⟩
  | constant b =>
    have hm : bit b ∈ VolumeSpan := Submodule.subset_span (Grid.constant_volume b)
    obtain ⟨k,hk,h⟩ := Grid.represent_span hm
    obtain ⟨ws,hw,he⟩ := h (k+1) (by omega)
    have hv (w) (h : w ∈ ws) : w.valid C := by
      obtain ⟨⟨ha,hb,_⟩,ho⟩ := hw _ h
      refine ⟨ha,hb,fun _ y hy => ?_⟩
      rw [((ho rfl).2 y hy).2]
      positivity
    obtain ⟨us,hu⟩ := sum_surj hv
    exact ⟨⟨k,us⟩,hu.trans he⟩

end PrimePeriods.Brackets
end
#print axioms PrimePeriods.Brackets.range_eq
