module

public import SingleKZ

@[expose] public section

/-!
A single compact semialgebraic body of volume one realizes the real and
imaginary parts of an ordinary complex period as two coordinate moments.
Two unit intervals, centered at the two signed sums on a common cube,
preserve volume. Their moments recover those sums. Passing to the closure
of the interior changes only a null set.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.UP
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open MeasureTheory Set Grid Rearrange Brackets CubeForms Regular
open scoped Classical
variable {d : ℕ}

namespace FullOrdinary

def band (S : Set (Point d)) (f : Point d → ℝ) :=
  cylinder S (fun x => Icc (f x - 1/2) (f x + 1/2))

variable {S : Set (Point d)} {f : Point d → ℝ}

lemma band_sa (hs : SA ∅ (fun x => x ∈ S)) (hf : SA ∅ f) :
    SA ∅ (fun z => z ∈ band S f) := by
  let F : SAMap (Point d) ℝ := ⟨_,hf⟩
  let A : SAMap (Point d) Prop := ⟨_,hs⟩
  change SA ∅ (fun z : Point (d+1) => A (drop z) ∧
    F (drop z) - 1/2 ≤ z (Fin.last d) ∧ z (Fin.last d) ≤ F (drop z) + 1/2)
  unfold drop
  sadef

lemma band_bounded (hs : Bornology.IsBounded S) (hf : Nice f) :
    Bornology.IsBounded (band S f) := by
  obtain ⟨R,hR⟩ := hs.exists_norm_le
  obtain ⟨_,B,hB⟩ := hf
  let L := max R (B + 1)
  apply (isCompact_Icc (a := fun _ : Fin (d+1) => -L) (b := fun _ => L)).isBounded.subset
  intro z hz
  have hh (i : Fin (d+1)) : |z i| ≤ L := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h := abs_le.mp ((Real.norm_eq_abs _ ▸ hB (drop z)) : |f (drop z)| ≤ B)
      obtain ⟨ha,hb⟩ := hz.2
      refine le_trans (abs_le.mpr ⟨?_,?_⟩) (le_max_right R (B+1))
      · linarith [h.1]
      · linarith [h.2]
    · change |drop z j| ≤ L
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (drop z) j).trans ((hR _ hz.1).trans (le_max_left ..))
  exact ⟨fun i => (abs_le.mp (hh i)).1,fun i => (abs_le.mp (hh i)).2⟩

lemma slice_band (hs : SA ∅ (fun x => x ∈ S)) (hf : SA ∅ f)
    {g : Point (d+1) → ℝ} (hi : IntegrableOn g (band S f)) :
    (∫ z in band S f, g z) =
      ∫ x in S, ∫ t in Icc (f x - 1/2) (f x + 1/2), g (join t x) := by
  let e : Point (d+1) ≃ᵐ ℝ × Point d :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last d)
  have he (z : Point (d+1)) : e z = (z (Fin.last d),drop z) := by
    change (z (Fin.last d),fun i => z ((Fin.last d).succAbove i)) = _
    rw [Fin.succAbove_last]
    rfl
  have he' (t : ℝ) (x : Point d) : e.symm (t,x) = join t x := by
    apply e.injective
    rw [e.apply_symm_apply,he,join_last,drop_join]
  have hm : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last d)
  let F (z : ℝ × Point d) := (band S f).indicator g (e.symm z)
  have ha := Rearrange.measurable (band_sa hs hf)
  have hF : F ∘ e = (band S f).indicator g := by ext x; simp [F]
  rw [← integrable_indicator_iff ha,← hF,hm.integrable_comp_emb e.measurableEmbedding,
    Measure.volume_eq_prod] at hi
  rw [← integral_indicator ha,← hF,Function.comp_def,hm.integral_comp',
    Measure.volume_eq_prod,integral_prod_symm _ hi,← integral_indicator (Rearrange.measurable hs)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ S
  · have hh (t : ℝ) : F (t,x) = (Icc (f x - 1/2) (f x + 1/2)).indicator
        (fun t => g (join t x)) t := by
      simp [F,Set.indicator,band,cylinder,hx,he',drop_join,join_last]
    simp only [hh,integral_indicator measurableSet_Icc,Set.indicator_of_mem hx]
  · simp [F,Set.indicator,band,cylinder,hx,he',drop_join,join_last]

lemma coord_int (hs : Bornology.IsBounded S) (i : Fin d) : IntegrableOn (fun x => x i) S :=
  ((continuous_apply i).continuousOn.integrableOn_compact hs.isCompact_closure).mono_set
    subset_closure

lemma band_last (hs : SA ∅ (fun x => x ∈ S)) (hb : Bornology.IsBounded S)
    (hf : SA ∅ f) (hn : Nice f) :
    (∫ z in band S f, z (Fin.last d)) = ∫ x in S, f x := by
  rw [slice_band hs hf (coord_int (band_bounded hb hn) _)]
  simp_rw [join_last,integrate_mid]

lemma band_drop (hs : SA ∅ (fun x => x ∈ S)) (hf : SA ∅ f)
    {g : Point d → ℝ} (hi : IntegrableOn (fun z => g (drop z)) (band S f)) :
    (∫ z in band S f, g (drop z)) = ∫ x in S, g x := by
  rw [slice_band hs hf hi]
  simp_rw [drop_join,setIntegral_const,Real.volume_real_Icc]
  have he (x : Point d) : f x + 1/2 - (f x - 1/2) = 1 := by ring
  simp_rw [he]
  simp

lemma band_unit (hs : SA ∅ (fun x => x ∈ S)) (hb : Bornology.IsBounded S)
    (hf : SA ∅ f) (hn : Nice f) : volume.real (band S f) = volume.real S := by
  have hi : IntegrableOn (fun _ => (1:ℝ)) (band S f) :=
    (continuous_const.continuousOn.integrableOn_compact
      (band_bounded hb hn).isCompact_closure).mono_set subset_closure
  simpa [setIntegral_const] using band_drop (g := fun _ => 1) hs hf hi

lemma coordinate_kz (hd : 1 ≤ d) (hs : SA ∅ (fun x => x ∈ S)) (hb : Bornology.IsBounded S)
    (i : Fin d) : KZ.Integral (∫ x in S, x i) := by
  let D : KZ.Data d := ⟨cut ⟨_,hs⟩,.coord i,.const 1,by intro x _; simp [Poly.eval]⟩
  have he : D.f = S.indicator (fun x => x i) := by
    funext x
    simp only [D,KZ.Data.f,cut_run,Poly.eval,Int.cast_one,div_one,Set.indicator]
  have hm := Rearrange.measurable hs
  exact ⟨d,hd,D,he.symm ▸ (coord_int hb i).integrable_indicator hm,by
    rw [he,integral_indicator hm]⟩

lemma pair_integral (hb : Bornology.IsBounded S) (i j : Fin d) :
    (∫ x in S, (x i : ℂ) + Complex.I * (x j : ℂ)) =
      (↑(∫ x in S, x i) : ℂ) + Complex.I * (↑(∫ x in S, x j) : ℂ) := by
  have hi : Integrable (fun x => (x i : ℂ)) (volume.restrict S) :=
    (coord_int hb i).ofReal (𝕜 := ℂ)
  have hj : Integrable (fun x => (x j : ℂ)) (volume.restrict S) :=
    (coord_int hb j).ofReal (𝕜 := ℂ)
  rw [integral_add hi (hj.const_mul _),integral_const_mul,
    integral_complex_ofReal,integral_complex_ofReal]

theorem of_bounded (hd : 1 ≤ d) (hs : SA ∅ (fun x => x ∈ S)) (hb : Bornology.IsBounded S)
    (i j : Fin d) {z : ℂ} (hz : (∫ x in S, (x i : ℂ) + Complex.I * (x j : ℂ)) = z) :
    KZ.Integral z.re ∧ KZ.Integral z.im := by
  rw [pair_integral hb] at hz
  subst z
  simpa using And.intro (coordinate_kz hd hs hb i) (coordinate_kz hd hs hb j)

lemma two_bands {g : Point d → ℝ} (hf : SA ∅ f) (hn : Nice f) (hg : SA ∅ g) (hm : Nice g) :
    ∃ S : Set (Point (d+2)), SA ∅ (fun x => x ∈ S) ∧ Bornology.IsBounded S ∧
      volume.real S = 1 ∧
      (∫ x in S, x (Fin.last d).castSucc) = (∫ x in cube d, f x) ∧
      (∫ x in S, x (Fin.last (d+1))) = (∫ x in cube d, g x) := by
  let T := band (cube d) f
  let u : Point (d+1) → ℝ := fun x => g (drop x)
  let S := band T u
  have ht : SA ∅ (fun x => x ∈ T) := band_sa (sa_cube d) hf
  have hb : Bornology.IsBounded (cube d) := isCompact_Icc.isBounded
  have hbt : Bornology.IsBounded T := band_bounded hb hn
  have hu : SA ∅ u := hg.comp (show SA ∅ (drop (d := d)) by unfold drop; sadef)
  have hnu : Nice u := by
    obtain ⟨hg',B,hB⟩ := hm
    exact ⟨hg'.comp drop_meas,B,fun x => hB (drop x)⟩
  have hbs : Bornology.IsBounded S := band_bounded hbt hnu
  refine ⟨S,band_sa ht hu,hbs,?_,?_,?_⟩
  · rw [band_unit ht hbt hu hnu,band_unit (sa_cube d) hb hf hn,Grid.volume_real]
  · have hh := band_drop ht hu (g := fun y => y (Fin.last d))
      (coord_int hbs (Fin.last d).castSucc)
    exact hh.trans (band_last (sa_cube d) hb hf hn)
  · exact (band_last ht hbt hu hnu).trans
      (band_drop (sa_cube d) hf (g := g) (hnu.integrable
        ((measure_mono subset_closure).trans_lt hbt.isCompact_closure.measure_lt_top)))

lemma realize {z : ℂ} (hz : KZ.Integral z.re ∧ KZ.Integral z.im) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ S : Set (Point (d+2)), SA ∅ (fun x => x ∈ S) ∧
      IsCompact S ∧ S = closure (interior S) ∧ volume S = 1 ∧ (interior S).Nonempty ∧
      (∫ x in S, (x (Fin.last d).castSucc : ℂ) + Complex.I * (x (Fin.last (d+1)) : ℂ)) = z := by
  have hr := (single_kz _).mp hz.1
  have hi := (single_kz _).mp hz.2
  rw [PeriodClass,KZ.periods_eq_span] at hr hi
  obtain ⟨a,ha,hr'⟩ := represent_span hr
  obtain ⟨b,_,hi'⟩ := represent_span hi
  let d := max a b
  obtain ⟨ts,hts,he⟩ := hr' d (le_max_left ..)
  obtain ⟨us,hus,hg⟩ := hi' d (le_max_right ..)
  rw [ordinary_integral hts] at he
  rw [ordinary_integral hus] at hg
  obtain ⟨A,hs,hb,hu,h₁,h₂⟩ :=
    two_bands (signed_sa ts) (signed_rate ts).1 (signed_sa us) (signed_rate us).1
  let S := closure (interior A)
  have hsa : SA ∅ (fun x => x ∈ S) := sa_closure (sa_interior hs)
  have hc : IsCompact S := (hb.subset interior_subset).isCompact_closure
  have hae : S =ᵐ[volume] A := (ae_closure (sa_interior hs)).trans
    ((boundary hs).symm.trans (ae_closure hs))
  have heq : S = closure (interior S) :=
    Subset.antisymm (closure_mono (interior_maximal subset_closure isOpen_interior))
      (closure_minimal interior_subset isClosed_closure)
  have hv : volume S = 1 := by
    have hh : volume.real S = 1 := by rwa [Measure.real_def,measure_congr hae]
    rw [Measure.real_def] at hh
    rw [← ENNReal.ofReal_toReal hc.measure_lt_top.ne,hh,ENNReal.ofReal_one]
  refine ⟨d,ha.trans (le_max_left ..),S,hsa,hc,heq,hv,?_,?_⟩
  · by_contra! h
    rw [heq,h,closure_empty,measure_empty] at hv
    exact zero_ne_one hv
  · rw [setIntegral_congr_set hae,pair_integral hb,h₁,h₂,he,hg,mul_comm Complex.I,
      Complex.re_add_im]

end FullOrdinary

/-- The two prescribed final coordinates always suffice, even for zero. -/
theorem fullOrdinary_fixed_iff (z : ℂ) :
    KZ.Integral z.re ∧ KZ.Integral z.im ↔
      ∃ d : ℕ, 1 ≤ d ∧ ∃ S : Set (Point (d+2)), SA ∅ (fun x => x ∈ S) ∧
        IsCompact S ∧ S = closure (interior S) ∧ volume S = 1 ∧ (interior S).Nonempty ∧
        (∫ x in S, (x (Fin.last d).castSucc : ℂ) + Complex.I * (x (Fin.last (d+1)) : ℂ)) = z := by
  refine ⟨FullOrdinary.realize,?_⟩
  rintro ⟨d,hd,S,hs,hc,_,_,_,hz⟩
  exact FullOrdinary.of_bounded (by omega) hs hc.isBounded _ _ hz

/-- A compact regular closed semialgebraic set of unit volume has the
given pair of coordinate moments exactly when both are ordinary periods. -/
theorem fullOrdinary_iff (z : ℂ) :
    KZ.Integral z.re ∧ KZ.Integral z.im ↔
      ∃ d : ℕ, 3 ≤ d ∧ ∃ S : Set (Point d), SA ∅ (fun x => x ∈ S) ∧
        IsCompact S ∧ S = closure (interior S) ∧ volume S = 1 ∧ (interior S).Nonempty ∧
        ∃ i j : Fin d, i ≠ j ∧ (∫ x in S, (x i : ℂ) + Complex.I * (x j : ℂ)) = z := by
  constructor
  · intro h
    obtain ⟨d,hd,S,hs,hc,hr,hv,hn,hz⟩ := FullOrdinary.realize h
    exact ⟨d+2,by omega,S,hs,hc,hr,hv,hn,_,_,Fin.castSucc_ne_last (Fin.last d),hz⟩
  · rintro ⟨d,hd,S,hs,hc,_,_,_,i,j,_,hz⟩
    exact FullOrdinary.of_bounded (by omega) hs hc.isBounded i j hz

/-- The same equivalence for any bounded semialgebraic domain, with
no additional volume or topological conditions. -/
theorem fullOrdinary_bounded_iff (z : ℂ) :
    KZ.Integral z.re ∧ KZ.Integral z.im ↔
      ∃ d : ℕ, 3 ≤ d ∧ ∃ S : Set (Point d), SA ∅ (fun x => x ∈ S) ∧
        Bornology.IsBounded S ∧
        ∃ i j : Fin d, i ≠ j ∧ (∫ x in S, (x i : ℂ) + Complex.I * (x j : ℂ)) = z := by
  constructor
  · intro h
    obtain ⟨d,hd,S,hs,hc,_,_,_,he⟩ := (fullOrdinary_iff z).mp h
    exact ⟨d,hd,S,hs,hc.isBounded,he⟩
  · rintro ⟨d,hd,S,hs,hb,i,j,_,hz⟩
    exact FullOrdinary.of_bounded (by omega) hs hb i j hz

namespace FullOrdinary

/-- The box is fixed by the ambient dimension alone. -/
def Q (d : ℕ) : Set (Point d) := Icc (fun _ => -(d:ℝ)) (fun _ => (d:ℝ))

/-- Keep the two moment coordinates at the end and allow additional
independent unit intervals at the beginning. -/
def InRadius (d : ℕ) (r : ℝ) (z : ℂ) : Prop :=
  ∃ S : Set (Point (d+2)), SA ∅ (fun x => x ∈ S) ∧
    (∀ x ∈ S, ∀ i, |x i| ≤ r) ∧ volume S = 1 ∧
    (∫ x in S, (x (Fin.last d).castSucc : ℂ) + Complex.I * (x (Fin.last (d+1)) : ℂ)) = z

theorem InRadius.pad {r : ℝ} {z : ℂ} (h : InRadius d r z) (hr : 1 ≤ r) :
    InRadius (d+1) r z := by
  obtain ⟨S,hs,hb,hv,he⟩ := h
  let e : Point (d+2+1) ≃ᵐ ℝ × Point (d+2) :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  have heq (x : Point (d+2+1)) : e x = (x 0,fun j => x j.succ) := by
    change (x 0,fun j => x ((0:Fin (d+2+1)).succAbove j)) = _
    rw [Fin.succAbove_zero]
  have hm : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  let T := Icc (0:ℝ) 1 ×ˢ S
  refine ⟨e ⁻¹' T,?_,?_,?_,?_⟩
  · let A : SAMap (Point (d+2)) Prop := ⟨_,hs⟩
    simp only [Set.mem_preimage,heq]
    change SA ∅ (fun x : Point (d+2+1) => (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ A (fun i => x i.succ))
    sadef
  · intro x hx i
    rw [Set.mem_preimage,heq] at hx
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (abs_of_nonneg hx.1.1).le.trans (hx.1.2.trans hr)
    · exact hb _ hx.2 j
  · rw [hm.measure_preimage_emb e.measurableEmbedding,Measure.volume_eq_prod,
      Measure.prod_prod,Real.volume_Icc,hv]
    simp
  · let g (x : Point (d+2)) := (x (Fin.last d).castSucc : ℂ) + Complex.I * (x (Fin.last (d+1)) : ℂ)
    let F (y : ℝ × Point (d+2)) := (1:ℂ) * g y.2
    have hh (x : Point (d+2+1)) : F (e x) =
        (x (Fin.last (d+1)).castSucc : ℂ) + Complex.I * (x (Fin.last (d+1+1)) : ℂ) := by
      simp only [F,g,heq,Fin.succ_castSucc,Fin.succ_last,one_mul]
    simp_rw [← hh]
    rw [hm.setIntegral_preimage_emb e.measurableEmbedding F T,Measure.volume_eq_prod]
    exact (setIntegral_prod_mul (μ := volume) (ν := volume) (fun _ : ℝ => (1:ℂ)) g
      (Icc (0:ℝ) 1) S).trans (by
        change (∫ _ in Icc (0:ℝ) 1, (1:ℂ)) * (∫ x in S, g x) = z
        rw [show (∫ x in S, g x) = z from he]
        simp)

theorem InRadius.close {r : ℝ} {z : ℂ} (h : InRadius d r z) (hr : r ≤ ((d+2:ℕ):ℝ)) :
    ∃ S : Set (Point (d+2)), S ⊆ Q (d+2) ∧ SA ∅ (fun x => x ∈ S) ∧ IsCompact S ∧
      S = closure (interior S) ∧ (interior S).Nonempty ∧ volume S = 1 ∧
      (∫ x in S, (x (Fin.last d).castSucc : ℂ) + Complex.I * (x (Fin.last (d+1)) : ℂ)) = z := by
  obtain ⟨A,hs,hb,hv,hz⟩ := h
  have hsub : A ⊆ Q (d+2) := by
    intro x hx
    have hh (i : Fin (d+2)) := abs_le.mp ((hb x hx i).trans hr)
    exact ⟨fun i => (hh i).1,fun i => (hh i).2⟩
  let S := closure (interior A)
  have heq : S = closure (interior S) :=
    Subset.antisymm (closure_mono (interior_maximal subset_closure isOpen_interior))
      (closure_minimal interior_subset isClosed_closure)
  have hae : S =ᵐ[volume] A := (ae_closure (sa_interior hs)).trans
    ((boundary hs).symm.trans (ae_closure hs))
  have hs' : S ⊆ Q (d+2) := closure_minimal (interior_subset.trans hsub) isClosed_Icc
  have hv' := (measure_congr hae).trans hv
  refine ⟨S,hs',sa_closure (sa_interior hs),isCompact_Icc.of_isClosed_subset isClosed_closure hs',
    heq,?_,hv',(setIntegral_congr_set hae).trans hz⟩
  by_contra! h
  rw [heq,h,closure_empty,measure_empty] at hv'
  exact zero_ne_one hv'

end FullOrdinary

/-- Every sufficiently large dimension accommodates the same two
moments in the prescribed box. No size parameter has to be retained. -/
theorem fullOrdinary_box_eventually {z : ℂ} (h : KZ.Integral z.re ∧ KZ.Integral z.im) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ d ≥ D, ∃ S : Set (Point (d+2)), S ⊆ FullOrdinary.Q (d+2) ∧
      SA ∅ (fun x => x ∈ S) ∧ IsCompact S ∧ S = closure (interior S) ∧
      (interior S).Nonempty ∧ volume S = 1 ∧
      (∫ x in S, (x (Fin.last d).castSucc : ℂ) + Complex.I * (x (Fin.last (d+1)) : ℂ)) = z := by
  obtain ⟨a,ha,S,hs,hc,_,hv,_,hz⟩ := FullOrdinary.realize h
  obtain ⟨R,hR⟩ := hc.isBounded.exists_norm_le
  let r := max 1 R
  have h₀ : FullOrdinary.InRadius a r z := by
    refine ⟨S,hs,fun x hx i => ?_,hv,hz⟩
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x i).trans ((hR x hx).trans (le_max_right ..))
  have hh (d : ℕ) (hd : a ≤ d) : FullOrdinary.InRadius d r z := by
    induction d,hd using Nat.le_induction with
    | base => exact h₀
    | succ d _ ih => exact ih.pad (le_max_left ..)
  obtain ⟨N,hN⟩ := exists_nat_gt r
  refine ⟨max a N,ha.trans (le_max_left ..),fun d hd => ?_⟩
  apply (hh d ((le_max_left ..).trans hd)).close
  exact hN.le.trans (Nat.cast_le.mpr (by omega))

/-- The box bound is the ambient dimension, and the last two coordinates
suffice for every resulting representation. -/
theorem fullOrdinary_box_fixed_iff (z : ℂ) :
    KZ.Integral z.re ∧ KZ.Integral z.im ↔
      ∃ d : ℕ, 1 ≤ d ∧ ∃ S : Set (Point (d+2)), S ⊆ FullOrdinary.Q (d+2) ∧
        SA ∅ (fun x => x ∈ S) ∧ IsCompact S ∧ S = closure (interior S) ∧
        (interior S).Nonempty ∧ volume S = 1 ∧
        (∫ x in S, (x (Fin.last d).castSucc : ℂ) + Complex.I * (x (Fin.last (d+1)) : ℂ)) = z := by
  constructor
  · intro h
    obtain ⟨d,hd,he⟩ := fullOrdinary_box_eventually h
    exact ⟨d,hd,he d le_rfl⟩
  · rintro ⟨d,hd,S,_,hs,hc,hr,hn,hv,hz⟩
    exact (fullOrdinary_fixed_iff z).mpr ⟨d,hd,S,hs,hc,hr,hv,hn,hz⟩

/-- A unit-volume compact regular closed semialgebraic body in
`[-d,d]^d`, where `d ≥ 3`, with two distinct designated coordinates. -/
theorem fullOrdinary_box_iff (z : ℂ) :
    KZ.Integral z.re ∧ KZ.Integral z.im ↔
      ∃ d : ℕ, 3 ≤ d ∧ ∃ S : Set (Point d), S ⊆ FullOrdinary.Q d ∧
        SA ∅ (fun x => x ∈ S) ∧ IsCompact S ∧ S = closure (interior S) ∧
        (interior S).Nonempty ∧ volume S = 1 ∧
        ∃ i j : Fin d, i ≠ j ∧ (∫ x in S, (x i : ℂ) + Complex.I * (x j : ℂ)) = z := by
  constructor
  · intro h
    obtain ⟨d,hd,S,hq,hs,hc,hr,hn,hv,hz⟩ := (fullOrdinary_box_fixed_iff z).mp h
    exact ⟨d+2,by omega,S,hq,hs,hc,hr,hn,hv,_,_,Fin.castSucc_ne_last (Fin.last d),hz⟩
  · rintro ⟨d,hd,S,_,hs,hc,hr,hn,hv,he⟩
    exact (fullOrdinary_iff z).mpr ⟨d,hd,S,hs,hc,hr,hv,hn,he⟩

end PrimePeriods.UP
#print axioms PrimePeriods.UP.fullOrdinary_fixed_iff
#print axioms PrimePeriods.UP.fullOrdinary_iff
#print axioms PrimePeriods.UP.fullOrdinary_bounded_iff
#print axioms PrimePeriods.UP.fullOrdinary_box_eventually
#print axioms PrimePeriods.UP.fullOrdinary_box_fixed_iff
#print axioms PrimePeriods.UP.fullOrdinary_box_iff
