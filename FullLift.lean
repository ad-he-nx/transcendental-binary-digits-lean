module

public import PhasePolynomial
public import RealCHH

@[expose] public section

/-!
A single packing block becomes an open semialgebraic set with the
fixed integrand exp(−s + i v). The three new coordinates, in order
after the old coordinates, are the fiber length coordinate, v and s.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.UP.Full
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory CubeForms
variable {d : ℕ}

def s (d : ℕ) : Fin (d+3) := Fin.last (d+2)
def v (d : ℕ) : Fin (d+3) := (Fin.last (d+1)).castSucc

def kernel (z : Point (d+3)) : ℂ :=
  Complex.exp (-(z (s d) : ℂ) + Complex.I*z (v d))

def pop (n : ℕ) : Point (n+1) ≃ᵐ Point n × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)).trans MeasurableEquiv.prodComm

lemma pop_apply (n : ℕ) (z : Point (n+1)) :
    pop n z = (drop z,z (Fin.last n)) := by
  change ((fun i => z ((Fin.last n).succAbove i)),z (Fin.last n)) = _
  rw [Fin.succAbove_last]
  rfl

lemma swap_mp {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    [SFinite (volume : Measure X)] [SFinite (volume : Measure Y)] :
    MeasurePreserving (MeasurableEquiv.prodComm : X × Y ≃ᵐ Y × X) volume volume :=
  Measure.measurePreserving_swap

lemma pop_mp (n : ℕ) : MeasurePreserving (pop n) volume volume :=
  swap_mp.comp (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last n))

def step {n : ℕ} {Y : Type*} [MeasureSpace Y] (e : Point n ≃ᵐ Point d × Y) :
    Point (n+1) ≃ᵐ Point d × ℝ × Y :=
  (((pop n).trans (e.prodCongr (.refl ℝ))).trans MeasurableEquiv.prodAssoc).trans
    ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm)

lemma step_apply {n : ℕ} {Y : Type*} [MeasureSpace Y] (e : Point n ≃ᵐ Point d × Y)
    (z : Point (n+1)) :
    step e z = ((e (drop z)).1,z (Fin.last n),(e (drop z)).2) := by
  change ((e (pop n z).1).1,(pop n z).2,(e (pop n z).1).2) = _
  rw [pop_apply]

lemma step_mp {n : ℕ} {Y : Type*} [MeasureSpace Y]
    [SFinite (volume : Measure Y)] {e : Point n ≃ᵐ Point d × Y}
    (he : MeasurePreserving e volume volume) : MeasurePreserving (step e) volume volume := by
  have ha : MeasurePreserving (e.prodCongr (MeasurableEquiv.refl ℝ)) volume volume :=
    he.prod (MeasurePreserving.id volume)
  have hb : MeasurePreserving (MeasurableEquiv.prodAssoc :
      (Point d × Y) × ℝ ≃ᵐ Point d × Y × ℝ) volume volume :=
    volume_preserving_prodAssoc
  have hc : MeasurePreserving (((MeasurableEquiv.refl (Point d)).prodCongr
      (MeasurableEquiv.prodComm : Y × ℝ ≃ᵐ ℝ × Y))) volume volume :=
    (MeasurePreserving.id volume).prod swap_mp
  exact hc.comp (hb.comp (ha.comp (pop_mp n)))

def coords (d : ℕ) : Point (d+3) ≃ᵐ Point d × ℝ × ℝ × ℝ := step (step (pop d))

lemma coords_mp (d : ℕ) : MeasurePreserving (coords d) volume volume :=
  step_mp (step_mp (pop_mp d))

lemma coords_apply (z : Point (d+3)) :
    coords d z = (drop (drop (drop z)),z (s d),z (v d),drop (drop z) (Fin.last d)) := by
  simp only [coords,step_apply,pop_apply]
  rfl

private lemma damping (p : CHH.Packing.Block d) :
    IntegrableOn (fun x => Real.exp (-p.a x)) p.U := by
  let f : Fin 1 → CHH.Packing.Block d := fun _ => {p with u := 1, v := 0}
  have hi : IntegrableOn (CHH.Packing.assemble f |>.integrand 0) p.U :=
    (CHH.Packing.assemble f).convergence 0
  apply hi.norm.congr
  filter_upwards [ae_restrict_mem p.openU.measurableSet] with x hx
  rw [CHH.Packing.assemble_integrand f 0 x hx]
  simp [f, CHH.Packing.Block.amplitude, CHH.Packing.Block.kernel, Complex.norm_exp]

open Polynomial
private lemma coeff (p : CHH.Packing.Block d) :
    ∃ (w : ℚ) (q : ℚ[X]), 0 < (w : ℝ) ∧
      (∀ t ∈ Icc (0:ℝ) 6, 0 < aeval t q ∧ aeval t q ≤ 83) ∧
      (∫ t in (0:ℝ)..6, (aeval t q : ℂ) * Complex.exp (Complex.I*t)) * w = p.amplitude := by
  let w := 1 + |p.u| + |p.v|
  have hw : 0 < w := by unfold w; positivity
  have hh (r : ℚ) (hr : |r| ≤ w) : |((r/w : ℚ) : ℝ)| ≤ 1 := by
    have hu : |r/w| ≤ 1 := by
      rw [abs_div, abs_of_pos hw, div_le_one hw]
      exact hr
    exact_mod_cast hu
  have hu := hh p.u (by unfold w; linarith [abs_nonneg p.v])
  have hv := hh p.v (by unfold w; linarith [abs_nonneg p.u])
  refine ⟨w, Phase.h (p.u/w) (p.v/w),by exact_mod_cast hw,?_,?_⟩
  · intro t ht
    obtain ⟨hl,hr⟩ := Phase.bounds hu hv ht
    exact ⟨lt_of_lt_of_le (by norm_num : (0:ℝ) < 25) hl,hr⟩
  · have hn : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    rw [Phase.integral_h,CHH.Packing.Block.amplitude]
    push_cast
    field_simp

def domain (p : CHH.Packing.Block d) (w : ℚ) (q : ℚ[X]) : Set (Point (d+3)) :=
  coords d ⁻¹' Phase.lifted q p.U p.a p.b (fun _ => (w:ℝ))

lemma mem_domain (p : CHH.Packing.Block d) (w : ℚ) (q : ℚ[X]) (z : Point (d+3)) :
    z ∈ domain p w q ↔
      let x := drop (drop (drop z))
      let u := drop (drop z) (Fin.last d)
      x ∈ p.U ∧ p.a x < z (s d) ∧ 0 < z (v d) - p.b x ∧ z (v d) - p.b x < 6 ∧
        0 < u ∧ u < (w:ℝ) * aeval (z (v d) - p.b x) q := by
  rw [domain,mem_preimage,coords_apply,Phase.mem_lifted]

lemma domain_sa (p : CHH.Packing.Block d) (w : ℚ) (q : ℚ[X]) :
    SA ∅ (fun z => z ∈ domain p w q) := by
  let W : SAMap (Point d) ℝ := ⟨fun _ => (w:ℝ),by sadef⟩
  have ht := Phase.lifted_sa q p.saU p.a p.b W
  have he : SA ∅ (coords d) := by
    have h : (coords d : Point (d+3) → _) =
        fun z => (drop (drop (drop z)),z (s d),z (v d),drop (drop z) (Fin.last d)) :=
      funext coords_apply
    rw [h]
    unfold drop
    sadef
  exact ht.comp he

private lemma drop_cont {n : ℕ} : Continuous (drop (d := n)) :=
  continuous_pi fun _ => continuous_apply _

lemma domain_open (p : CHH.Packing.Block d) (w : ℚ) (q : ℚ[X]) :
    IsOpen (domain p w q) := by
  let x (z : Point (d+3)) := drop (drop (drop z))
  let r (z : Point (d+3)) := z (v d) - p.b (x z)
  let u (z : Point (d+3)) := drop (drop z) (Fin.last d)
  have he : domain p w q = (x ⁻¹' p.U) ∩
      ({z | p.a (x z) < z (s d)} ∩ (r ⁻¹' Ioo 0 6 ∩
        ({z | 0 < u z} ∩ {z | u z < (w:ℝ) * aeval (r z) q}))) := by
    ext z
    rw [mem_domain]
    simp only [x,r,u,mem_inter_iff,mem_preimage,mem_Ioo,mem_ofPred_eq,and_assoc]
  have hx : Continuous x := drop_cont.comp (drop_cont.comp drop_cont)
  have hr : Continuous r := (continuous_apply _).sub (p.db.continuous.comp hx)
  have hu : Continuous u := continuous_apply ((Fin.last d).castSucc.castSucc)
  rw [he]
  exact (p.openU.preimage hx).inter
    ((isOpen_lt (p.da.continuous.comp hx) (continuous_apply _)).inter
      ((isOpen_Ioo.preimage hr).inter ((isOpen_lt continuous_const hu).inter
        (isOpen_lt hu (continuous_const.mul (q.continuous_aeval.comp hr))))))

lemma domain_nonempty (p : CHH.Packing.Block d) {w : ℚ} {q : ℚ[X]}
    (hw : 0 < (w:ℝ)) (hq : ∀ t ∈ Icc (0:ℝ) 6, 0 < aeval t q ∧ aeval t q ≤ 83)
    (hu : p.U.Nonempty) : (domain p w q).Nonempty := by
  obtain ⟨x,hx⟩ := hu
  let b := p.b x + 1
  have hb : b-p.b x = 1 := by unfold b; ring
  let L := (w:ℝ) * aeval (1:ℝ) q
  have hL : 0 < L := mul_pos hw (hq 1 ⟨zero_le_one,by norm_num⟩).1
  refine ⟨(coords d).symm (x,p.a x+1,b,L/2),?_⟩
  rw [domain,mem_preimage,MeasurableEquiv.apply_symm_apply,Phase.mem_lifted,hb]
  exact ⟨hx,by linarith,by norm_num,by norm_num,half_pos hL,half_lt_self hL⟩

private def put (y : Point d × ℝ × ℝ × ℝ) : Point (d+3) :=
  join y.2.1 (join y.2.2.1 (join y.2.2.2 y.1))

private lemma join_cont {n : ℕ} : Continuous (fun z : Point n × ℝ => join z.2 z.1) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [join_last]
    exact continuous_snd
  · simp only [join, Fin.snoc_castSucc]
    exact (continuous_apply _).comp continuous_fst

private lemma put_cont : Continuous (put (d := d)) := by
  have hh : Continuous (fun y : Point d × ℝ × ℝ × ℝ => join y.2.2.2 y.1) :=
    join_cont.comp (continuous_fst.prodMk (by fun_prop))
  have hk : Continuous (fun y : Point d × ℝ × ℝ × ℝ => join y.2.2.1 (join y.2.2.2 y.1)) :=
    join_cont.comp (hh.prodMk (by fun_prop))
  exact join_cont.comp (hk.prodMk (by fun_prop))

private lemma put_coords (z : Point (d+3)) : put (coords d z) = z := by
  have he (y : Point d × ℝ × ℝ × ℝ) : coords d (put y) = y := by
    rw [coords_apply]
    simp only [put,s,v,drop_join,join_last]
    simp [join]
  exact (coords d).injective (he _)

theorem domain_bounds (p : CHH.Packing.Block d) {w : ℚ} {q : ℚ[X]}
    (hw : 0 < (w:ℝ)) (hq : ∀ t ∈ Icc (0:ℝ) 6, 0 < aeval t q ∧ aeval t q ≤ 83) :
    (∃ T : ℝ, ∀ z ∈ closure (domain p w q), -T ≤ z (s d) ∧ |z (v d)| ≤ T) ∧
    ∀ K : Set ℝ, IsCompact K →
      IsCompact (closure (domain p w q) ∩ (fun z => z (s d)) ⁻¹' K) := by
  obtain ⟨T,hT⟩ := p.bound
  let x (z : Point (d+3)) := drop (drop (drop z))
  let u (z : Point (d+3)) := drop (drop z) (Fin.last d)
  let A := {z : Point (d+3) | x z ∈ closure p.U ∧ p.a (x z) ≤ z (s d) ∧
    |z (v d)| ≤ T+6 ∧ 0 ≤ u z ∧ u z ≤ (w:ℝ) * 83}
  have hx : Continuous x := drop_cont.comp (drop_cont.comp drop_cont)
  have hu : Continuous u := continuous_apply ((Fin.last d).castSucc.castSucc)
  have hc : IsClosed A := by
    simp only [A,ofPred_and]
    exact (isClosed_closure.preimage hx).inter
      ((isClosed_le (p.da.continuous.comp hx) (continuous_apply _)).inter
        ((isClosed_le (continuous_apply _).abs continuous_const).inter
          ((isClosed_le continuous_const hu).inter (isClosed_le hu continuous_const))))
  have hh : closure (domain p w q) ⊆ A := by
    apply closure_minimal _ hc
    intro z hz
    obtain ⟨hz',hs,hv,hv',hu',hu''⟩ := (mem_domain p w q z).mp hz
    have hh := abs_le.mp (hT _ (subset_closure hz')).2
    exact ⟨subset_closure hz',hs.le,abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩,
      hu'.le,hu''.le.trans (mul_le_mul_of_nonneg_left (hq _ ⟨hv.le,hv'.le⟩).2 hw.le)⟩
  constructor
  · refine ⟨T+6,?_⟩
    intro z hz
    obtain ⟨hz',hs,hv,_⟩ := hh hz
    exact ⟨le_trans (by linarith : -(T+6) ≤ -T) ((hT _ hz').1.trans hs),hv⟩
  · intro K hK
    obtain ⟨M,hM⟩ := hK.bddAbove
    have h₁ := p.compact (Icc (-T) M) isCompact_Icc
    have h₂ := hK.prod ((isCompact_Icc (a := -(T+6)) (b := T+6)).prod
      (isCompact_Icc (a := (0:ℝ)) (b := (w:ℝ)*83)))
    apply ((h₁.prod h₂).image put_cont).of_isClosed_subset
      (isClosed_closure.inter (hK.isClosed.preimage (continuous_apply _)))
    rintro z ⟨hz,hk⟩
    obtain ⟨hz',hs,hv,hu'⟩ := hh hz
    refine ⟨coords d z,?_,put_coords z⟩
    rw [coords_apply]
    exact ⟨⟨hz',(hT _ hz').1,hs.trans (hM hk)⟩,hk,abs_le.mp hv,hu'⟩

theorem domain_integral (p : CHH.Packing.Block d) {w : ℚ} {q : ℚ[X]}
    (hw : 0 < (w:ℝ)) (hq : ∀ t ∈ Icc (0:ℝ) 6, 0 < aeval t q ∧ aeval t q ≤ 83)
    (hc : (∫ t in (0:ℝ)..6, (aeval t q : ℂ) * Complex.exp (Complex.I*t)) * w = p.amplitude) :
    IntegrableOn kernel (domain p w q) ∧ (∫ z in domain p w q, kernel z) = p.value ∧
    (∫ z in domain p w q, ‖kernel z‖) =
      ((w:ℝ) * (∫ x in p.U, Real.exp (-p.a x))) * (∫ t in (0:ℝ)..6, aeval t q) := by
  let D := Phase.lifted q p.U p.a p.b (fun _ => (w:ℝ))
  let f (z : Point d × ℝ × ℝ × ℝ) := Phase.kernel z.2
  have he : f ∘ coords d = kernel := by
    funext z
    rw [Function.comp_apply,coords_apply]
    rfl
  have hi : IntegrableOn (fun x => (w:ℝ) * Real.exp (-p.a x)) p.U :=
    (damping p).const_mul _
  have hh := Phase.lift_integral (p := q) (a := p.a) (b := p.b) (w := fun _ => (w:ℝ))
    (fun t ht => (hq t ht).1) rfl p.openU.measurableSet p.da.continuous.measurable
    p.db.continuous.measurable measurable_const (fun _ _ => hw.le) hi
  rw [← Measure.volume_eq_prod] at hh
  have hm := coords_mp d
  have hu : IntegrableOn f D := hh.1
  refine ⟨?_,?_,?_⟩
  · rw [domain, ← he]
    exact (hm.integrableOn_comp_preimage (coords d).measurableEmbedding).mpr hu
  · rw [domain,← he]
    refine (hm.setIntegral_preimage_emb (coords d).measurableEmbedding f D).trans
      (hh.2.1.trans ?_)
    rw [integral_const_mul,Complex.ofReal_ratCast,← mul_assoc,hc]
    unfold CHH.Packing.Block.value CHH.Packing.Block.kernel CHH.exponent
    simp only [neg_sub,neg_add_eq_sub]
  · rw [domain,← he]
    refine (hm.setIntegral_preimage_emb (coords d).measurableEmbedding
      (fun z => ‖f z‖) D).trans (hh.2.2.trans ?_)
    rw [integral_const_mul]

/-- Every block, with arbitrary Gaussian rational amplitude, is a single
open region of three more real dimensions. Nonempty inputs give nonempty
open regions, even if both coefficients are zero. -/
theorem block_aux (p : CHH.Packing.Block d) :
    ∃ U : Set (Point (d+3)), (p.U.Nonempty → U.Nonempty) ∧ IsOpen U ∧
      SA ∅ (fun x => x ∈ U) ∧
      (∃ T : ℝ, ∀ z ∈ closure U, -T ≤ z (s d) ∧ |z (v d)| ≤ T) ∧
      (∀ K : Set ℝ, IsCompact K → IsCompact (closure U ∩ (fun z => z (s d)) ⁻¹' K)) ∧
      IntegrableOn kernel U ∧ (∫ z in U, kernel z) = p.value := by
  obtain ⟨w,q,hw,hq,hc⟩ := coeff p
  obtain ⟨hb,hk⟩ := domain_bounds p hw hq
  obtain ⟨hi,he,_⟩ := domain_integral p hw hq hc
  exact ⟨domain p w q,domain_nonempty p hw hq,domain_open p w q,domain_sa p w q,hb,hk,hi,he⟩

/-- Closed support, with a precise formula for the integral of the norm.
The thickness parameter is rational and the fiber polynomial is strictly
positive along the whole phase interval. -/
theorem block_closed (p : CHH.Packing.Block d) :
    ∃ (w : ℚ) (q : ℚ[X]) (G : Set (Point (d+3))),
      0 < (w : ℝ) ∧ (∀ t ∈ Icc (0:ℝ) 6, 0 < aeval t q ∧ aeval t q ≤ 83) ∧
      (∫ t in (0:ℝ)..6, (aeval t q : ℂ) * Complex.exp (Complex.I*t)) * w = p.amplitude ∧
      G = closure (domain p w q) ∧ (p.U.Nonempty → (interior G).Nonempty) ∧
      IsClosed G ∧ G = closure (interior G) ∧ SA ∅ (fun x => x ∈ G) ∧
      (∃ T : ℝ, ∀ z ∈ G, -T ≤ z (s d) ∧ |z (v d)| ≤ T) ∧
      (∀ K : Set ℝ, IsCompact K → IsCompact (G ∩ (fun z => z (s d)) ⁻¹' K)) ∧
      IntegrableOn kernel G ∧ (∫ z in G, kernel z) = p.value ∧
      (∫ z in G, ‖kernel z‖) =
        ((w:ℝ) * (∫ x in p.U, Real.exp (-p.a x))) * (∫ t in (0:ℝ)..6, aeval t q) := by
  obtain ⟨w,q,hw,hq,hc⟩ := coeff p
  obtain ⟨hb,hk⟩ := domain_bounds p hw hq
  obtain ⟨hi,he,hn⟩ := domain_integral p hw hq hc
  have ha := Regular.ae_closure (domain_sa p w q)
  have hs : domain p w q ⊆ interior (closure (domain p w q)) :=
    interior_maximal subset_closure (domain_open p w q)
  exact ⟨w,q,closure (domain p w q),hw,hq,hc,rfl,
    fun h => (domain_nonempty p hw hq h).mono hs,isClosed_closure,
    Subset.antisymm (closure_mono hs) (closure_minimal interior_subset isClosed_closure),
    Regular.sa_closure (domain_sa p w q),hb,hk,by rwa [IntegrableOn, Measure.restrict_congr_set ha],
    (setIntegral_congr_set ha).trans he,(setIntegral_congr_set ha).trans hn⟩

end PrimePeriods.UP.Full
