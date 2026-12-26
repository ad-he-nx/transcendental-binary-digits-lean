module

public import ExponentialBounds

@[expose] public section

/-!
Sharp bounded-phase quadrature. The real endpoint A need not be bounded.
Put r(a) = a/(1+a). Raising m by two absorbs the change of variable
into the existing envelope and Lipschitz bounds. The transformed height
has a fixed range and its level sets are the original polynomial cuts.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.Quadrature
open Grid Finset MeasureTheory Vertical Certificate
open scoped Classical
variable {d J : ℕ}

def squash (a : ℝ) := a/(1+a)
lemma squash_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ squash a := by unfold squash; positivity
lemma squash_lt {a : ℝ} (ha : 0 ≤ a) : squash a < 1 := by
  rw [squash,div_lt_iff₀ (by positivity)]
  linarith
lemma squash_sub {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    squash a - squash c = (a-c)/((1+a)*(1+c)) := by
  unfold squash; field_simp; ring

lemma squash_strip {s : Test d} (hs : s.interval) {x : Point d} (hx : x ∈ cube d) (t : ℝ) :
    strip (squash (s.endpoint x)) t = strip 1 t * cut s (t/(1-t)) x := by
  have ha := (hs _ hx).1
  by_cases ht : 0 ≤ t
  · by_cases hu : t < 1
    · have hp : 0 < 1-t := by linarith
      have hh : t < squash (s.endpoint x) ↔ t/(1-t) < s.endpoint x := by
        rw [squash,lt_div_iff₀ (by positivity),div_lt_iff₀ hp]
        constructor <;> intro <;> linarith
      simp [strip,cut,bit,Set.indicator,ht,hu,hh,(hs x hx).2 _ (div_nonneg ht hp.le)]
    · have hh := not_lt.mpr ((squash_lt ha).le.trans (not_lt.mp hu))
      simp [strip,Set.indicator,hh,hu]
  · simp [strip,Set.indicator,ht]

lemma squash_dist (hJ : 0 < J) {s : Test d} (hs : s.interval)
    {x y : Point d} (hx : x ∈ cube d) (hy : y ∈ cube d) :
    distGrid J (fun z => squash (s.endpoint z)) x y ≤ cost s / J := by
  let f (z : Point d) (v : Index d J) := squash (s.endpoint (sample v z))
  let g (v : Index d J) (t : ℝ) := |strip (f x v) t - strip (f y v) t|
  have hp (z : Point d) (hz : z ∈ cube d) (v : Index d J) : 0 ≤ f z v :=
    squash_nonneg (hs _ (grid_mem hJ v hz)).1
  have hi (v : Index d J) : Integrable (g v) :=
    ((strip_int _).sub (strip_int _)).abs
  have hg (v : Index d J) : |f x v - f y v| = ∫ t, g v t :=
    (strip_sub (hp _ hx v) (hp _ hy v)).symm
  have he (t : ℝ) : mean (fun v => g v t) ≤ strip 1 t * (cost s / J) := by
    have hn : 0 ≤ strip 1 t := by unfold strip Set.indicator; split <;> norm_num
    have he' (v : Index d J) : g v t =
        strip 1 t * |cut s (t/(1-t)) (sample v x) - cut s (t/(1-t)) (sample v y)| := by
      unfold g f
      rw [squash_strip hs (grid_mem hJ v hx),squash_strip hs (grid_mem hJ v hy),
        ← mul_sub,abs_mul,abs_of_nonneg hn]
    simp_rw [he']
    rw [mean_mul]
    exact mul_le_mul_of_nonneg_left (cut_dist hJ s _ hx hy) hn
  have hf : Integrable (fun t => mean (fun v => g v t)) :=
    (integrable_finsetSum univ (fun v _ => hi v)).div_const _
  have hh := integral_mono hf ((strip_int 1).mul_const (cost s / J)) he
  rw [integral_mul_const,strip_eq zero_le_one,one_mul] at hh
  change (∑ v, |f x v - f y v|)/(J:ℝ)^d ≤ _
  simp_rw [hg]
  rw [← integral_finsetSum _ (fun v _ => hi v),← integral_div]
  exact hh

def raised (u : Term d) : Term d := {u with m := u.m+2}
def sharpLip (u : Term d) := 2*(raised u).envelope + lipschitz (raised u)
lemma sharpLip_pos (u : Term d) : 0 ≤ sharpLip u :=
  add_nonneg (mul_nonneg (by norm_num) (envelope_nonneg _)) (lip_pos _)

lemma raised_eq (u : Term d) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    value u a b = value (raised u) a b / (1+a)^2 := by
  have he : (raised u).z = u.z := rfl
  have hf : (raised u).component = u.component := rfl
  rw [value,value,he,hf,show (raised u).m = u.m+2 from rfl,pow_add]
  field_simp

lemma sharpLip_le (u : Term d) {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (b e : ℝ) :
    |value u a b - value u c e| ≤ sharpLip u * (|squash a-squash c| + |b-e|) := by
  have hc := ha.trans hac
  let D := |squash a-squash c| + |b-e|
  have hD : 0 ≤ D := by unfold D; positivity
  have hg : |(1+a)⁻¹-(1+c)⁻¹| = |squash a-squash c| := by
    rw [squash_sub ha hc,← abs_neg ((1+a)⁻¹-(1+c)⁻¹)]
    congr 1; field_simp; ring
  have hr {z : ℝ} (hz : 0 ≤ z) : |(1+z)⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity),inv_le_one₀ (by positivity)]
    linarith
  have hd : |((1+a)⁻¹)^2-((1+c)⁻¹)^2| ≤ 2*D := by
    rw [sq_sub_sq,abs_mul,hg]
    have hh := (abs_add_le _ _).trans (add_le_add (hr ha) (hr hc))
    exact mul_le_mul (by linarith) (le_add_of_nonneg_right (abs_nonneg _))
      (abs_nonneg _) (by norm_num)
  have he : (|a-c| + |b-e|)/(1+c)^2 ≤ D := by
    unfold D
    rw [add_div,squash_sub ha hc,abs_div,abs_of_pos (by positivity : 0 < (1+a)*(1+c))]
    apply add_le_add
    · apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · exact div_le_self (abs_nonneg _) (one_le_pow₀ (by linarith))
  let A := value (raised u) a b
  let C := value (raised u) c e
  have h₁ : |A/(1+a)^2 - A/(1+c)^2| ≤ (raised u).envelope * (2*D) := by
    rw [div_eq_mul_inv,div_eq_mul_inv,← mul_sub,abs_mul,← inv_pow,← inv_pow]
    exact mul_le_mul (bound _ ha b) hd (abs_nonneg _) (envelope_nonneg _)
  have h₂ : |A/(1+c)^2-C/(1+c)^2| ≤ lipschitz (raised u) * D := by
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (1+c)^2)]
    refine (div_le_div_of_nonneg_right (value_lip (raised u) ha hc b e) (by positivity)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left he (lip_pos _)
  rw [raised_eq u ha b,raised_eq u hc e]
  exact (abs_sub_le _ (A/(1+c)^2) _).trans ((add_le_add h₁ h₂).trans_eq
    (by unfold sharpLip D; ring))

theorem sharp_lip (u : Term d) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (b e : ℝ) :
    |value u a b - value u c e| ≤ sharpLip u * (|squash a-squash c| + |b-e|) := by
  rcases le_total a c with h|h
  · exact sharpLip_le u ha h b e
  · rw [abs_sub_comm,abs_sub_comm (squash a) (squash c),abs_sub_comm b e]
    exact sharpLip_le u hc h e b

end PrimePeriods.Quadrature
end
#print axioms PrimePeriods.Quadrature.sharp_lip
