module

public import PackedTerms

@[expose] public section

/-!
Geometric cube integrals. The amplitude and the real and imaginary
parts in the exponent are semialgebraic over the real algebraic numbers.
The nonnegative amplitude may grow polynomially in the damping variable.
No sign-test syntax or range certificates occur in the definition.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.CubeForms
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Brackets Grid Set MeasureTheory
open scoped Classical
variable {d : ℕ} {C : Family}

structure Piece (d : ℕ) where
  c : ℚ
  w : SAMap (Point d) ℝ
  a : SAMap (Point d) ℝ
  b : SAMap (Point d) ℝ
  H : ℕ
  imag : Bool

def Admissible (C : Family) (p : Piece d) : Prop :=
  ∃ (m M : ℕ), ∀ x ∈ cube d, 0 ≤ p.a x ∧ 0 ≤ p.b x ∧
    0 ≤ p.w x ∧ p.w x ≤ (1+p.a x)^m ∧
    (C = .bounded → p.b x ≤ M) ∧ (C = .ordinary → p.H = 0 ∧ p.a x = 0 ∧ p.b x = 0)

def factor (p : Piece d) (x : Point d) : ℝ :=
  let v := Complex.exp ((p.H : ℂ) - (p.a x : ℂ) + Complex.I * p.b x)
  (p.c:ℝ) * if p.imag then v.im else v.re

def value (p : Piece d) : ℝ := ∫ x in cube d, p.w x * factor p x

def Period (C : Family) (r : ℝ) : Prop :=
  ∃ d : ℕ, ∃ l : List (Piece d), (∀ p ∈ l, Admissible C p) ∧ (l.map value).sum = r

def drop (z : Point (d+1)) : Point d := fun i => z i.castSucc
def join (t : ℝ) (x : Point d) : Point (d+1) := Fin.snoc x t

lemma drop_join (t : ℝ) (x : Point d) : drop (join t x) = x := by
  ext i
  simp [drop,join]
lemma join_last (t : ℝ) (x : Point d) : join t x (Fin.last d) = t := by simp [join]
lemma drop_mem {z : Point (d+1)} (hz : z ∈ cube (d+1)) : drop z ∈ cube d :=
  ⟨fun _ => hz.1 _,fun _ => hz.2 _⟩

lemma slice {u : Term (d+1)} (h : u.valid C) :
    amount u = ∫ x in cube d, ∫ t in Icc (0:ℝ) 1, u.exactScore (join t x) := by
  let e : Point (d+1) ≃ᵐ ℝ × Point d :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last d)
  let f (z : ℝ × Point d) := u.exactScore (join z.1 z.2)
  let D := Icc (0:ℝ) 1 ×ˢ cube d
  have he (z : Point (d+1)) : e z = (z (Fin.last d),fun i => z i.castSucc) := by
    change (z (Fin.last d),fun i => z ((Fin.last d).succAbove i)) = _
    rw [Fin.succAbove_last]
  have hD : e ⁻¹' D = cube (d+1) := by
    ext z
    simp only [mem_preimage,D,he,mem_prod,cube,mem_Icc,Pi.le_def,
      Pi.zero_apply,Fin.forall_fin_succ']
    tauto
  have hf : f ∘ e = u.exactScore := by
    funext z
    simp only [Function.comp_apply,f,he]
    congr 1
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [join]
  have hm : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last d)
  have hi : IntegrableOn f D :=
    (hm.integrableOn_comp_preimage e.measurableEmbedding).mp
      (by rw [hD,hf]; exact Brackets.integrable h)
  have hi' : Integrable f ((volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict (cube d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hi
  calc
    _ = ∫ z in D, f z := by
      rw [amount,← hm.setIntegral_preimage_emb e.measurableEmbedding f D,hD,← hf]
      rfl
    _ = _ := by
      have hh := integral_prod_symm f hi'
      rw [Measure.prod_restrict,← Measure.volume_eq_prod] at hh
      exact hh

lemma slice_constant {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (c : ℝ) :
    (∫ t in Icc (0:ℝ) 1, if t < r then c else 0) = r*c := by
  have he : (fun t : ℝ => if t < r then c else 0) = (Iio r).indicator (fun _ => c) := by
    ext x; simp [Set.indicator]
  rw [he,setIntegral_indicator measurableSet_Iio]
  have hs : Icc (0:ℝ) 1 ∩ Iio r = Ico 0 r := by
    ext t
    simp only [mem_inter_iff,mem_Icc,mem_Iio,mem_Ico]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans hr'⟩,h.2⟩⟩
  rw [hs,setIntegral_const,Measure.real,Real.volume_Ico,sub_zero,
    ENNReal.toReal_ofReal hr,smul_eq_mul]

set_option maxHeartbeats 800000 in
/-- Encode a variable amplitude by one further real integration variable. -/
theorem encode {p : Piece d} (h : Admissible C p) :
    ∃ u : Term (d+1), RawList C [u] ∧ amount u = value p := by
  obtain ⟨m,M,h⟩ := h
  let a : SAMap (Point (d+1)) ℝ := ⟨fun z => p.a (drop z),by unfold drop; sadef⟩
  let b : SAMap (Point (d+1)) ℝ := ⟨fun z => p.b (drop z),by unfold drop; sadef⟩
  let s : SAMap (Point (d+1)) Prop :=
    ⟨fun z => z (Fin.last d) < p.w (drop z) / (1 + p.a (drop z))^m,by unfold drop; sadef⟩
  let u : Term (d+1) := ⟨p.c,cut s,m,p.H,(endpoint_of_sa a).choose,(endpoint_of_sa b).choose,
    p.imag,none,M⟩
  have ha (z : Point (d+1)) : u.A.endpoint z = max 0 (p.a (drop z)) :=
    (endpoint_of_sa a).choose_spec.2 z
  have hb (z : Point (d+1)) : u.B.endpoint z = max 0 (p.b (drop z)) :=
    (endpoint_of_sa b).choose_spec.2 z
  have hu : u.valid C := by
    refine ⟨(endpoint_of_sa a).choose_spec.1,(endpoint_of_sa b).choose_spec.1,fun hc z hz => ?_⟩
    obtain ⟨_,h₂,_,_,hb',_⟩ := h _ (drop_mem hz)
    rw [hb,max_eq_right h₂]
    exact hb' hc
  refine ⟨u,?_,?_⟩
  · intro v hv
    obtain rfl : v = u := List.mem_singleton.mp hv
    refine ⟨hu,fun hc => ⟨((h _ (Vertical.zero_mem d)).2.2.2.2.2 hc).1,fun z hz => ?_⟩⟩
    obtain ⟨ha',hb',_,_,_,ho⟩ := h _ (drop_mem hz)
    rw [ha,hb,max_eq_right ha',max_eq_right hb']
    exact (ho hc).2
  rw [slice hu,value]
  refine setIntegral_congr_fun (show MeasurableSet (cube d) from measurableSet_Icc) ?_
  intro x hx
  obtain ⟨h₁,h₂,hw,hw',_,_⟩ := h x hx
  let L := (1+p.a x)^m
  have hl : 0 < L := by unfold L; positivity
  have he (t : ℝ) : u.exactScore (join t x) =
      if t < p.w x/L then L * factor p x else 0 := by
    simp only [Term.exactScore,ha,hb,drop_join,max_eq_right h₁,max_eq_right h₂]
    simp only [Term.mult,bit,show u.region = cut s from rfl,cut_run,
      show s.toFun (join t x) = (t < p.w x/L) by simp [s,join_last,drop_join,L]]
    unfold L factor
    split
    · simp only [Term.component,Term.z,show u.c = p.c from rfl,show u.m = m from rfl,
        show u.imag = p.imag from rfl,show u.H = p.H from rfl]
      ring
    · ring
  simp_rw [he]
  rw [slice_constant (div_nonneg hw hl.le) ((div_le_one hl).mpr hw'),
    ← mul_assoc,div_mul_cancel₀ _ hl.ne']

end PrimePeriods.CubeForms
end
#print axioms PrimePeriods.CubeForms.encode

noncomputable section
namespace PrimePeriods.CubeForms
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Brackets Grid Set MeasureTheory
open scoped Classical
variable {d : ℕ} {C : Family}

theorem piece_of_term {u : Term d} (h : u.valid C) (ho : C = .ordinary → u.ordinary) :
    ∃ p : Piece d, Admissible C p ∧ value p = amount u := by
  obtain ⟨a,ha⟩ := extend_endpoint h.1
  obtain ⟨b,hb⟩ := extend_endpoint h.2.1
  have hs : SA ∅ (fun x : Point d => u.region.run x 0 = true) :=
    (sa_test u.region).comp (show SA ∅ (fun x : Point d => (x,(0:ℝ))) by sadef)
  let w : SAMap (Point d) ℝ :=
    ⟨fun x => if u.region.run x 0 = true then (1+a x)^u.m else 0,by sadef⟩
  let p : Piece d := ⟨u.c,w,a,b,u.H,u.imag⟩
  refine ⟨p,⟨u.m,u.phaseBound,?_⟩,?_⟩
  · intro x hx
    have h₁ : 0 ≤ a x := (ha x hx).symm ▸ (h.1 x hx).1
    have h₂ : 0 ≤ b x := (hb x hx).symm ▸ (h.2.1 x hx).1
    refine ⟨h₁,h₂,?_,?_,?_,?_⟩
    · simp only [p,w]; split <;> positivity
    · simp only [p,w]; split <;> first | exact le_rfl | positivity
    · intro he
      simp only [p,hb x hx]
      exact h.2.2 he _ hx
    · intro he
      simp only [p,ha x hx,hb x hx]
      exact ⟨(ho he).1,(ho he).2 x hx⟩
  · refine setIntegral_congr_fun (show MeasurableSet (cube d) from measurableSet_Icc) ?_
    intro x hx
    simp only [p,w,factor,ha x hx,hb x hx,Term.exactScore,Term.mult,bit,Term.component,Term.z]
    split_ifs <;> ring

theorem of_raw {ts : List (Term d)} (h : RawList C ts) : Period C (integralValue ts) := by
  refine ⟨d,?_⟩
  rw [(integral_sum (C := C) (fun u hu => (h u hu).1)).2]
  induction ts with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons u ts ih =>
    obtain ⟨h₁,h₂⟩ := h u (List.mem_cons_self ..)
    obtain ⟨p,hp,he⟩ := piece_of_term h₁ h₂
    obtain ⟨l,hl,hv⟩ := ih (fun w hw => h w (List.mem_cons_of_mem u hw))
    exact ⟨p::l,by simp only [List.forall_mem_cons];exact ⟨hp,hl⟩,by simp [he,hv]⟩

theorem iff_list (C : Family) (x : ℝ) : Period C x ↔ ListPeriod C x := by
  constructor
  · rintro ⟨d,l,hl,rfl⟩
    have he : ∃ ts : List (Term (d+1)), RawList C ts ∧ (ts.map amount).sum = (l.map value).sum := by
      induction l with
      | nil => exact ⟨[],by intro w hw; contradiction,rfl⟩
      | cons p l ih =>
        obtain ⟨u,hu,he⟩ := encode (hl p (List.mem_cons_self ..))
        obtain ⟨ts,hts,hv⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        refine ⟨u::ts,?_,by simp [he,hv]⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl|hw
        · exact hu _ (List.mem_cons_self ..)
        · exact hts w hw
    obtain ⟨ts,hts,he⟩ := he
    exact ⟨d+1,Nat.succ_pos _,.exponential ts,hts,
      ((integral_sum (C := C) (fun u hu => (hts u hu).1)).2).trans he⟩
  · intro hx
    by_cases h : C = .ordinary
    · subst C
      obtain ⟨m,_,hm⟩ := represent_span ((volume_span_iff x).mpr hx)
      obtain ⟨ts,hts,rfl⟩ := hm m le_rfl
      exact of_raw hts
    obtain ⟨z,hz⟩ := (range_eq h x).mp hx
    have ht : RawList C (z.2.map (item C)) := by
      intro u hu
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hu
      exact ⟨valid C w,fun he => (h he).elim⟩
    have he := (integral_sum (C := C) (fun u hu => (ht u hu).1)).2
    have hk : integralValue (z.2.map (item C)) = x := he.trans (by
      simpa only [totalValue,sumValues,List.map_map,Function.comp_def] using hz)
    exact hk ▸ of_raw ht

theorem ordinary_iff (x : ℝ) : Period .ordinary x ↔ x ∈ VolumeSpan :=
  (iff_list _ _).trans (volume_span_iff x).symm

end PrimePeriods.CubeForms
end
#print axioms PrimePeriods.CubeForms.iff_list
#print axioms PrimePeriods.CubeForms.ordinary_iff
