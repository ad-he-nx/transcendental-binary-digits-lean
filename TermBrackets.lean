module

public import Classification

@[expose] public section

/-!
One real quantifier-elimination query can verify a whole grid enclosure.
A certificate gives a Taylor cutoff and order, a positive grid size,
and a rational centre. Existence uses the integral majorant, which
does not have to be computed by the verifier.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Brackets
open Grid Vertical Quadrature Certificate Substitution MeasureTheory Filter Names
open scoped Classical
variable {d : ℕ} {C : Family}

def amount (u : Term d) : ℝ := ∫ x in cube d, u.exactScore x

def refine (u : Term d) (v : Taylor) : Term d := {u with precision := some v}

def Certifies (u : Term d) (n : ℕ) (r : ℚ) (v : Taylor) (J : ℕ) : Prop :=
  0 < J ∧ ∀ x ∈ cube d,
    (r:ℝ) - eps n ≤ average J (refine u v).lo x ∧
    average J (refine u v).hi x ≤ (r:ℝ) + eps n

theorem single {u : Term d} (h : u.valid C) :
    Nice (corrected [u]) ∧ UniformAverage (corrected [u]) ∧
    (∀ x ∈ cube d, corrected [u] x = u.exactScore x) ∧
    (∫ x in cube d, corrected [u] x) = amount u := by
  have hh : ∀ w ∈ [u], w.valid C := by simpa using h
  have he (x : Point d) (hx : x ∈ cube d) : corrected [u] x = u.exactScore x := by
    rw [corrected_eq _ hx]
    simp [score,total]
  exact ⟨corrected_nice hh,corrected_uniform hh,he,setIntegral_congr_fun measurableSet_Icc he⟩

theorem integrable {u : Term d} (h : u.valid C) : IntegrableOn u.exactScore (cube d) := by
  obtain ⟨hf,_,he,_⟩ := single h
  exact (hf.integrable (cube_finite _)).congr (by
    filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet (cube d) from measurableSet_Icc)]
      with x hx using he x hx)

lemma sound_at {u : Term d} (hu : u.valid C) (v : Taylor) {x : Point d} (hx : x ∈ cube d) :
    (refine u v).lo x ≤ corrected [u] x ∧ corrected [u] x ≤ (refine u v).hi x := by
  rw [(single hu).2.2.1 _ hx]
  exact term_sound _ x (hu.1 x hx).1 (hu.2.1 x hx).1

theorem sound {u : Term d} (hu : u.valid C) {v : Taylor} {n J : ℕ} {r : ℚ}
    (h : Certifies u n r v J) : |(r:ℝ) - amount u| ≤ (eps n:ℝ) := by
  obtain ⟨hJ,h⟩ := h
  obtain ⟨hf,_,_,he⟩ := single hu
  have hpoint (x : Point d) (hx : x ∈ cube d) :
      ‖(r:ℝ) - average J (corrected [u]) x‖ ≤ (eps n:ℝ) := by
    have hh (i : Index d J) := sound_at hu v (grid_mem hJ i hx)
    have hl := (h x hx).1.trans (mean_le fun i => (hh i).1)
    have hr := (mean_le fun i => (hh i).2).trans (h x hx).2
    change (r:ℝ) - eps n ≤ average J (corrected [u]) x at hl
    change average J (corrected [u]) x ≤ (r:ℝ) + eps n at hr
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  have hc : IntegrableOn (fun _ : Point d => (r:ℝ)) (cube d) :=
    integrableOn_const (cube_finite _).ne
  have hh := norm_setIntegral_le_of_norm_le_const (f := fun x => (r:ℝ) - average J (corrected [u]) x) (C := (eps n:ℝ)) (cube_finite d) hpoint
  rw [integral_sub hc (average_integrable hf J),setIntegral_const,
    preserve hJ hf,he,volume_real,smul_eq_mul,one_mul,mul_one,Real.norm_eq_abs] at hh
  exact hh

theorem exists_cert {u : Term d} (hu : u.valid C) (n : ℕ) :
    ∃ (r : ℚ) (v : Taylor) (J : ℕ), Certifies u n r v J := by
  let δ : ℝ := eps n / 4
  have hd : 0 < δ := by unfold δ eps; positivity
  obtain ⟨v,g,hg,hi,hw⟩ := refine_at hu hd
  obtain ⟨hf,hf',_,he⟩ := single hu
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show amount u - δ < amount u + δ by linarith)
  obtain ⟨J,hJ,hfJ,hgJ⟩ := ((eventually_gt_atTop 0).and
    ((hf' δ hd).and (hg.uniform δ hd))).exists
  refine ⟨r,v,J,hJ,fun x hx => ?_⟩
  have hpt (i : Index d J) :
      corrected [u] (sample i x) - g (sample i x) ≤ (refine u v).lo (sample i x) ∧
      (refine u v).hi (sample i x) ≤ corrected [u] (sample i x) + g (sample i x) := by
    have hh := grid_mem hJ i hx
    obtain ⟨hl,hr⟩ := sound_at hu v hh
    have ht : (refine u v).hi (sample i x) - (refine u v).lo (sample i x) ≤ g (sample i x) :=
      hw _ hh
    constructor <;> linarith
  have hu₁ := mean_le fun i => (hpt i).1
  have hu₂ := mean_le fun i => (hpt i).2
  unfold mean at hu₁ hu₂
  rw [Finset.sum_sub_distrib,sub_div] at hu₁
  rw [Finset.sum_add_distrib,add_div] at hu₂
  change average J (corrected [u]) x - average J g x ≤ average J (refine u v).lo x at hu₁
  change average J (refine u v).hi x ≤ average J (corrected [u]) x + average J g x at hu₂
  have hfx := abs_lt.mp (hfJ x hx)
  rw [he] at hfx
  have hgx := (abs_lt.mp (hgJ x hx)).2
  have hδ : (eps n:ℝ) = 4*δ := by unfold δ; ring
  constructor <;> linarith [hfx.1,hfx.2]

end PrimePeriods.Brackets
end
#print axioms PrimePeriods.Brackets.sound
#print axioms PrimePeriods.Brackets.exists_cert
