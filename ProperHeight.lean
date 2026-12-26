module

public import NaivePeriods

@[expose] public section

/-! A continuous semialgebraic function on the support of a proper
semialgebraic exponent has polynomial growth in that exponent. The
argument uses a single uniform cut test and compact sublevel sets. -/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Charted
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Filter
open scoped Classical ENNReal Topology
variable {d n : ℕ}

lemma continuous_ev (p : PolynomialData n) : Continuous (fun x => ev x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [ev]; exact continuous_const
  | add p q hp hq => simpa [ev, Pi.add_def] using hp.add hq
  | mul_X p i hp => simpa [ev, Pi.mul_def] using hp.mul (continuous_apply i)

lemma RationalOn.cont {G : Set (Point n)} {f : Point n → ℝ} (h : RationalOn G f) :
    ContinuousOn f G := by
  obtain ⟨p,q,h⟩ := h
  exact ((continuous_ev p).continuousOn.div (continuous_ev q).continuousOn
    (fun x hx => (h x hx).1)).congr (fun x hx => (h x hx).2)

lemma height_on (q : Datum d n) (f : SAMap (Point n) ℝ) (hf : ContinuousOn f q.p.G) :
    ∃ L : ℕ, ∀ J : ℕ, 2 ≤ J → ∀ x ∈ q.p.G, q.a x ≤ J → f x < (J:ℝ)^L := by
  let G : SAMap (Point n) Prop := ⟨_,q.p.saG⟩
  let A (z : Point 1 × ℝ) := ∃ x : Point n, G x ∧ q.a x ≤ 1/z.1 0 ∧ z.2 ≤ f x
  obtain ⟨s,hs⟩ := Brackets.test_of_sa (p := A) (by unfold A; sadef)
  obtain ⟨L,_,hst⟩ := Vertical.test_stable s
  obtain ⟨H,B,h⟩ := q.strip
  refine ⟨L,fun J hJ x hx ha => ?_⟩
  let z : Point 1 := Machine.point J fun _ => 1
  have hz : z 0 = 1/(J:ℝ) := by simp [z,Machine.point]
  have hz' : 1/z 0 = (J:ℝ) := by rw [hz,one_div_one_div]
  let K := (fun x : q.p.G => q.a x.val) ⁻¹' Icc (-(H:ℝ)) (J:ℝ)
  have hc : IsCompact K := q.proper.isCompact_preimage isCompact_Icc
  have hfc : Continuous (fun x : q.p.G => f x.val) := continuousOn_iff_continuous_domRestrict.mp hf
  obtain ⟨M,hM⟩ := hc.bddAbove_image hfc.continuousOn
  by_contra! hi
  let R := max ((J:ℝ)^L) (M+1)
  have hs' : s.run z R = true := by
    have e := hst J hJ (fun _ => 1) (fun _ => by omega) _ R le_rfl (le_max_left ..)
    exact e.symm.trans ((hs z _).mpr ⟨x,hx,by change q.a x ≤ 1/z 0; rwa [hz'],hi⟩)
  obtain ⟨y,hy,hya,hyf⟩ := (hs z R).mp hs'
  change q.a y ≤ 1/z 0 at hya
  rw [hz'] at hya
  have hh : f y ≤ M := hM ⟨⟨y,hy⟩,⟨(h y hy).1,hya⟩,rfl⟩
  have hm : M+1 ≤ R := le_max_right ..
  exact (not_le_of_gt (lt_add_one M)) (hm.trans (hyf.trans hh))

theorem damped (q : Datum d n) (f : SAMap (Point n) ℝ) (hf : ContinuousOn f q.p.G) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ q.p.G, f x * Real.exp (-q.a x) ≤ C := by
  obtain ⟨L,hL⟩ := height_on q f hf
  obtain ⟨H,B,h⟩ := q.strip
  refine ⟨(L.factorial:ℝ)*Real.exp (H+3),by positivity,fun x hx => ?_⟩
  have ha := (h x hx).1
  let t := q.a x + (H:ℝ) + 3
  have ht : 0 ≤ t := by unfold t; linarith
  let J := ⌈q.a x + (H:ℝ) + 2⌉₊
  have hj : q.a x+H+2 ≤ (J:ℝ) := Nat.le_ceil _
  have hJ : 2 ≤ J := by exact_mod_cast (show (2:ℝ) ≤ J by linarith)
  have hu : (J:ℝ) ≤ t := by
    have hh := Nat.ceil_lt_add_one (by linarith : 0 ≤ q.a x+(H:ℝ)+2)
    unfold J t; linarith
  have h₁ := (hL J hJ x hx (by linarith)).le.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hu L)
  apply (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans
  rw [show -(q.a x) = -t+(H+3) by unfold t; ring,Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Certificate.monomial t ht L) (Real.exp_pos _).le

end PrimePeriods.Charted
end
#print axioms PrimePeriods.Charted.damped
