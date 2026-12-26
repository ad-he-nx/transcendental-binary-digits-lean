module

public import SemialgebraicBoundary

@[expose] public section

/-!
Closed, full-dimensional real-domain generators of naive exponential
periods. The differential is the standard volume form, and the real
and imaginary parts of the exponent are affine linear. We impose
properness on the real part, as in Commelin, Habegger and Huber,
Lemma 5.7(3). Taking real or imaginary parts accounts for both signs.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Regular
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Filter Rearrange CubeForms
open scoped Classical ENNReal
variable {d : ℕ}

def Phase (b : Point d → ℝ) : Prop := b = (fun _ => 0) ∨ ∃ i, b = fun x => x i

lemma Phase.sa {b : Point d → ℝ} (hb : Phase b) : SA ∅ b := by
  rcases hb with rfl|⟨i,rfl⟩ <;> sadef

lemma Phase.cont {b : Point d → ℝ} (hb : Phase b) : Continuous b := by
  rcases hb with rfl|⟨i,rfl⟩
  · exact continuous_const
  · exact continuous_apply _

lemma Phase.drop {b : Point d → ℝ} (hb : Phase b) : Phase (fun z : Point (d+1) => b (drop z)) := by
  rcases hb with rfl|⟨i,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i.castSucc,rfl⟩

def ProperGenerators : Set ℝ :=
  {y | ∃ d : ℕ, ∃ (G : Set (Point d)) (i : Fin d) (H B : ℕ) (b : Point d → ℝ) (imag : Bool),
    SA ∅ (fun x => x ∈ G) ∧ IsClosed G ∧ G = closure (interior G) ∧ Phase b ∧
    IsProperMap (fun x : G => x.val i - (H:ℝ)) ∧
    (∀ x ∈ G, 0 ≤ x i ∧ |b x| ≤ B) ∧
    IntegrableOn (fun x => Real.exp (H-x i)) G ∧
    (∫ x in G, Real.exp (H-x i) * osc imag (b x)) = y}

def ProperPeriods : Submodule ℚ ℝ := Submodule.span ℚ ProperGenerators

theorem proper_subset : ProperPeriods ≤ AffineExp.Periods .bounded := by
  apply Submodule.span_le.mpr
  rintro y ⟨d,G,i,H,B,b,imag,hs,_,_,hp,_,hb,hi,rfl⟩
  apply (AffineExp.iff_cube (by decide : Family.bounded ≠ .ordinary) _).mpr
  let a : SAMap (Point d) ℝ := ⟨fun x => x i - H,by sadef⟩
  have he (x : Point d) : -a x = H-x i := neg_sub ..
  simp_rw [← he] at hi ⊢
  exact Layers.phase_piece (by decide) hs a ⟨_,hp.sa⟩ imag B (fun _ x hx => (hb x hx).2) hi

lemma sa_interior {S : Set (Point d)} (hs : SA ∅ (fun x => x ∈ S)) :
    SA ∅ (fun x => x ∈ interior S) := by
  have hc : SA ∅ (fun x => x ∈ Sᶜ) := hs.not
  rw [interior_eq_compl_closure_compl]
  exact (sa_closure hc).not

lemma proper_of_bound {G : Set (Point d)} (hg : IsClosed G)
    (i : Fin d) (H m B : ℕ)
    (h : ∀ x ∈ G, 0 ≤ x i ∧ ∀ j, |x j| ≤ B+(1+x i)^m) :
    IsProperMap (fun x : G => x.val i - (H:ℝ)) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨((continuous_apply i).comp continuous_subtype_val).sub continuous_const,?_⟩
  intro K hK
  obtain ⟨R,hR⟩ := hK.bddAbove
  let M := (B:ℝ) + (1 + (R+H))^m
  have hc : IsCompact (G ∩ (fun x : Point d => x i - (H:ℝ)) ⁻¹' K) := by
    apply (isCompact_Icc (a := fun _ : Fin d => -M) (b := fun _ => M)).of_isClosed_subset
      (hg.inter (hK.isClosed.preimage (by fun_prop)))
    intro x hx
    have hu : x i ≤ R+H := by linarith [show x i - (H:ℝ) ≤ R from hR hx.2]
    have hn := (h x hx.1).1
    have hh (j : Fin d) : |x j| ≤ M := ((h x hx.1).2 j).trans
      (add_le_add le_rfl (pow_le_pow_left₀ (by linarith) (by linarith) m))
    exact ⟨fun j => (abs_le.mp (hh j)).1,fun j => (abs_le.mp (hh j)).2⟩
  rw [Subtype.isCompact_iff]
  have he : Subtype.val '' ((fun x : G => x.val i - (H:ℝ)) ⁻¹' K) =
      G ∩ (fun x : Point d => x i - (H:ℝ)) ⁻¹' K := by
    ext x
    exact ⟨fun ⟨z,hz,hz'⟩ => hz' ▸ ⟨z.property,hz⟩,fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩⟩
  rwa [he]

/-- Passing to the closure of the interior both discards isolated
pieces and makes the integration region closed. -/
theorem close_domain {S : Set (Point d)} (hs : SA ∅ (fun x => x ∈ S)) (i : Fin d)
    (H B m : ℕ) {b : Point d → ℝ} (hp : Phase b) (imag : Bool)
    (hb : ∀ x ∈ S, 0 ≤ x i ∧ |b x| ≤ B ∧ ∀ j, |x j| ≤ B+(1+x i)^m)
    (hi : IntegrableOn (fun x => Real.exp (H-x i)) S) :
    (∫ x in S, Real.exp (H-x i) * osc imag (b x)) ∈ ProperPeriods := by
  let G := closure (interior S)
  have he : G =ᵐ[volume] S := (ae_closure (sa_interior hs)).trans
    ((boundary hs).symm.trans (ae_closure hs))
  have hg : G = closure (interior G) := by
    refine Subset.antisymm (closure_mono ?_) (closure_minimal interior_subset isClosed_closure)
    exact interior_maximal subset_closure isOpen_interior
  have hbg : ∀ x ∈ G, 0 ≤ x i ∧ |b x| ≤ B ∧ ∀ j, |x j| ≤ B+(1+x i)^m := by
    let A := {x : Point d | 0 ≤ x i ∧ |b x| ≤ B ∧ ∀ j, |x j| ≤ B+(1+x i)^m}
    have hc : IsClosed A := by
      have hh := hp.cont
      simp only [A,ofPred_and,ofPred_forall]
      exact (isClosed_le continuous_const (continuous_apply i)).inter
        ((isClosed_le hh.abs continuous_const).inter
          (isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)))
    exact fun _ hx => closure_minimal (fun x h => hb x (interior_subset h)) hc hx
  refine Submodule.subset_span (show _ ∈ ProperGenerators from
    ⟨d,G,i,H,B,b,imag,sa_closure (sa_interior hs),isClosed_closure,hg,hp,
      proper_of_bound isClosed_closure i H m B
        (fun x hx => ⟨(hbg x hx).1,(hbg x hx).2.2⟩),
      fun x hx => ⟨(hbg x hx).1,(hbg x hx).2.1⟩,?_,setIntegral_congr_set he⟩)
  rwa [IntegrableOn,Measure.restrict_congr_set he]

end PrimePeriods.Regular
#print axioms PrimePeriods.Regular.close_domain
