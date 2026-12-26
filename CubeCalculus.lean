module

public import ExponentialLayers

@[expose] public section

/-!
Scalar sine and cosine components of an exponential, absolute
integrability for the geometric cube class and closure under sums in
different dimensions.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.CubeForms
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Filter Rearrange Grid
open scoped Classical ENNReal
variable {d n : ℕ} {C : Family}

def osc (imag : Bool) (b : ℝ) : ℝ := if imag then Real.sin b else Real.cos b

lemma osc_meas (imag : Bool) : Measurable (osc imag) := by
  cases imag
  · exact Real.continuous_cos.measurable
  · exact Real.continuous_sin.measurable

lemma osc_bound (imag : Bool) (b : ℝ) : ‖osc imag b‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact (show |if imag then Real.sin b else Real.cos b| ≤ 1 by
    split
    · exact Real.abs_sin_le_one b
    · exact Real.abs_cos_le_one b)

lemma factor_eq (p : Piece d) (x : Point d) :
    factor p x = (p.c:ℝ) * (Real.exp (p.H - p.a x) * osc p.imag (p.b x)) := by
  cases h : p.imag <;> simp [factor,h,osc,Complex.exp_re,Complex.exp_im]

lemma admissible_integrable {p : Piece d} (h : Admissible C p) :
    IntegrableOn (fun x => p.w x * Real.exp (p.H - p.a x)) (cube d) := by
  obtain ⟨m,M,h⟩ := h
  have hm := measurable_scalar p.w.sa
  have ha := measurable_scalar p.a.sa
  have hc : IntegrableOn (fun _ => (m.factorial:ℝ) * Real.exp (p.H+1)) (cube d) :=
    integrableOn_const (cube_finite _).ne
  apply hc.mono' (hm.mul (measurable_const.sub ha).exp).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (show MeasurableSet (cube d) from measurableSet_Icc)] with x hx
  obtain ⟨h₁,_,hw,hw',_,_⟩ := h x hx
  dsimp only [Pi.mul_apply,Pi.sub_apply]
  rw [Real.norm_of_nonneg (mul_nonneg hw (Real.exp_pos _).le)]
  refine (mul_le_mul_of_nonneg_right hw' (Real.exp_pos _).le).trans ?_
  have hh := mul_le_mul_of_nonneg_right (Certificate.monomial (1+p.a x) (by linarith) m)
    (Real.exp_pos ((p.H:ℝ)+1)).le
  rwa [mul_assoc,← Real.exp_add,show -(1+p.a x)+((p.H:ℝ)+1) = p.H-p.a x by ring] at hh

lemma score_integrable {p : Piece d} (h : Admissible C p) :
    IntegrableOn (fun x => p.w x * factor p x) (cube d) := by
  have hm := (osc_meas p.imag).comp (measurable_scalar p.b.sa)
  have hi := ((admissible_integrable h).bdd_mul hm.aestronglyMeasurable
    (Eventually.of_forall fun x => osc_bound p.imag (p.b x))).const_mul (p.c:ℝ)
  refine hi.congr (Eventually.of_forall fun x => ?_)
  dsimp only [Function.comp_def]
  rw [factor_eq]
  ring

lemma split_value {p : Piece (d+1)} (h : Admissible C p) :
    value p = ∫ t in Icc (0:ℝ) 1, ∫ x in cube d, p.w (join t x) * factor p (join t x) := by
  let e : Point (d+1) ≃ᵐ ℝ × Point d :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last d)
  let f (z : ℝ × Point d) := p.w (join z.1 z.2) * factor p (join z.1 z.2)
  let D := Icc (0:ℝ) 1 ×ˢ cube d
  have he (z : Point (d+1)) : e z = (z (Fin.last d),fun i => z i.castSucc) := by
    change (z (Fin.last d),fun i => z ((Fin.last d).succAbove i)) = _
    rw [Fin.succAbove_last]
  have hD : e ⁻¹' D = cube (d+1) := by
    ext z
    simp only [mem_preimage,D,he,mem_prod,cube,mem_Icc,Pi.le_def,
      Pi.zero_apply,Fin.forall_fin_succ']
    tauto
  have hh (z : Point (d+1)) : join (e z).1 (e z).2 = z := by
    rw [he]
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [join]
  have hf : f ∘ e = fun x => p.w x * factor p x := by
    ext z
    simp only [Function.comp_apply,f,hh]
  have hm : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last d)
  have hi : IntegrableOn f D :=
    (hm.integrableOn_comp_preimage e.measurableEmbedding).mp
      (by rw [hD,hf]; exact score_integrable h)
  have hi' : Integrable f ((volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict (cube d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hi
  calc
    _ = ∫ z in D, f z := by
      rw [value,← hm.setIntegral_preimage_emb e.measurableEmbedding f D,hD,← hf]
      rfl
    _ = _ := by
      have hh := integral_prod f hi'
      rw [Measure.prod_restrict,← Measure.volume_eq_prod] at hh
      exact hh

def pad (p : Piece d) : Piece (d+1) :=
  ⟨p.c,⟨fun z => p.w (drop z),by unfold drop; sadef⟩,
    ⟨fun z => p.a (drop z),by unfold drop; sadef⟩,
    ⟨fun z => p.b (drop z),by unfold drop; sadef⟩,p.H,p.imag⟩

lemma pad_ok {p : Piece d} (hp : Admissible C p) : Admissible C (pad p) := by
  obtain ⟨m,M,h⟩ := hp
  exact ⟨m,M,fun z hz => h _ (drop_mem hz)⟩

lemma pad_value {p : Piece d} (hp : Admissible C p) : value (pad p) = value p := by
  rw [split_value (pad_ok hp)]
  have he (t : ℝ) (x : Point d) :
      (pad p).w (join t x) * factor (pad p) (join t x) = p.w x * factor p x := by
    simp [pad,factor,drop_join]
  simp_rw [he]
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc]
  simp [value]

def At (C : Family) (d : ℕ) (r : ℝ) :=
  ∃ l : List (Piece d), (∀ p ∈ l, Admissible C p) ∧ (l.map value).sum = r

lemma At.mono {r : ℝ} (h : At C d r) (hd : d ≤ n) : At C n r := by
  induction n,hd using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    obtain ⟨l,hl,rfl⟩ := ih
    refine ⟨l.map pad,?_,?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact pad_ok (hl q hq)
    · rw [List.map_map]
      exact congrArg List.sum (List.map_congr_left (fun p hp => pad_value (hl p hp)))

lemma Period.add {x y : ℝ} (hx : Period C x) (hy : Period C y) : Period C (x+y) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  obtain ⟨l,hl,rfl⟩ := At.mono (show At C m x from hm) (le_max_left m n)
  obtain ⟨k,hk,rfl⟩ := At.mono (show At C n y from hn) (le_max_right m n)
  exact ⟨_,l++k,fun p hp => (List.mem_append.mp hp).elim (hl p) (hk p),by simp⟩

lemma Period.zero (C : Family) : Period C 0 := ⟨0,[],by simp,by simp⟩

lemma Period.scale {x : ℝ} (hx : Period C x) (r : ℚ) : Period C ((r:ℝ)*x) := by
  obtain ⟨d,l,hl,rfl⟩ := hx
  let g (p : Piece d) := { p with c := r*p.c }
  have he (p : Piece d) : value (g p) = (r:ℝ)*value p := by
    rw [value,value,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [g,factor,Rat.cast_mul]
    ring
  refine ⟨d,l.map g,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact hl q hq
  · rw [List.map_map]
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons,List.sum_cons,Function.comp_apply,he,mul_add]
      exact congrArg (_ + ·) (ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)))

lemma Period.neg {x : ℝ} (hx : Period C x) : Period C (-x) := by
  simpa using hx.scale (-1)

end PrimePeriods.CubeForms
#print axioms PrimePeriods.CubeForms.Period.add
#print axioms PrimePeriods.CubeForms.Period.scale
