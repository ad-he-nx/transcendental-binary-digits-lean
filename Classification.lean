module

public import ExponentialBounds

@[expose] public section

/-!
# Averaging, range certificates and classification for all three list families
-/

set_option autoImplicit false

/-!
# Rational affine substitutions on exponential lists

Copy all three observables with the same positive scale. The full
vertical test is copied, so the endpoint remains a supremum of exactly
the same subset of the real line.
-/
noncomputable section
namespace PrimePeriods.Substitution
open Grid Vertical Finset MeasureTheory
open scoped Classical
variable {d J : ℕ} {C : Family}

lemma pull_poly (hJ : 0 < J) (v : Index d J) (p : Poly d) :
    ∃ (q : Poly d) (D : ℕ), 0 < D ∧
      ∀ (x : Point d) (y : ℝ), q.eval x y = (D:ℝ) * p.eval (sample v x) y := by
  induction p with
  | const z => exact ⟨.const z,1,by decide,fun x y => by simp [Poly.eval]⟩
  | last => exact ⟨.last,1,by decide,fun x y => by simp [Poly.eval]⟩
  | coord i =>
    refine ⟨.add (.const (v i).val) (.coord i),J,hJ,?_⟩
    intro x y
    simp [Poly.eval,sample,mul_div_cancel₀ _ (by positivity : (J:ℝ) ≠ 0)]
  | add a b ha hb =>
    obtain ⟨r,D,hD,hr⟩ := ha
    obtain ⟨s,E,hE,hs⟩ := hb
    refine ⟨.add (.mul (.const E) r) (.mul (.const D) s),D*E,Nat.mul_pos hD hE,?_⟩
    intro x y
    simp only [Poly.eval,hr,hs,Int.cast_natCast,Nat.cast_mul]
    ring
  | mul a b ha hb =>
    obtain ⟨r,D,hD,hr⟩ := ha
    obtain ⟨s,E,hE,hs⟩ := hb
    refine ⟨.mul r s,D*E,Nat.mul_pos hD hE,?_⟩
    intro x y
    simp only [Poly.eval,hr,hs,Nat.cast_mul]
    ring

lemma pull_test (hJ : 0 < J) (v : Index d J) (s : Test d) :
    ∃ t : Test d, ∀ (x : Point d) (y : ℝ), t.run x y = s.run (sample v x) y := by
  induction s with
  | pos p =>
    obtain ⟨q,D,hD,hq⟩ := pull_poly hJ v p
    refine ⟨.pos q,?_⟩
    intro x y
    simp [Test.run,hq,mul_pos_iff_of_pos_left (show 0 < (D:ℝ) by positivity)]
  | neg a ha =>
    obtain ⟨r,hr⟩ := ha
    exact ⟨.neg r,fun x y => by simp [Test.run,hr]⟩
  | both a b ha hb =>
    obtain ⟨r,hr⟩ := ha
    obtain ⟨s,hs⟩ := hb
    exact ⟨.both r s,fun x y => by simp [Test.run,hr,hs]⟩

lemma pull_endpoint (v : Index d J) {s t : Test d}
    (h : ∀ (x : Point d) (y : ℝ), t.run x y = s.run (sample v x) y)
    (x : Point d) : t.endpoint x = s.endpoint (sample v x) := by
  simp only [Test.endpoint,h]

lemma pull_interval (hJ : 0 < J) (v : Index d J) {s t : Test d}
    (h : ∀ (x : Point d) (y : ℝ), t.run x y = s.run (sample v x) y)
    (hs : s.interval) : t.interval := by
  intro x hx
  simp only [pull_endpoint v h,h]
  exact hs _ (grid_mem hJ v hx)

inductive View | actual | lower | upper

def observe : View → Term d → Point d → ℝ
  | .actual => Term.exactScore
  | .lower => Term.lo
  | .upper => Term.hi

def readList (l : View) (ts : List (Term d)) (x : Point d) := total ts (fun u => observe l u x)

lemma copy_term (hJ : 0 < J) (v : Index d J) (u : Term d) (hu : u.valid C) :
    ∃ w : Term d, w.valid C ∧ ∀ l x, observe l w x = observe l u (sample v x) / (J:ℝ)^d := by
  obtain ⟨s,hs⟩ := pull_test hJ v u.region
  obtain ⟨a,ha⟩ := pull_test hJ v u.A
  obtain ⟨b,hb⟩ := pull_test hJ v u.B
  let w := {u with c := u.c / (J:ℚ)^d, region := s, A := a, B := b}
  have hw : w.valid C := by
    refine ⟨pull_interval hJ v ha hu.1,pull_interval hJ v hb hu.2.1,?_⟩
    intro h x hx
    change b.endpoint x ≤ (u.phaseBound:ℝ)
    rw [pull_endpoint v hb]
    exact hu.2.2 h _ (grid_mem hJ v hx)
  refine ⟨w,hw,?_⟩
  intro l x
  have hm : w.mult x = u.mult (sample v x) / (J:ℝ)^d := by
    simp [w,Term.mult,hs,div_mul_eq_mul_div]
  have he : w.enclosure x = u.enclosure (sample v x) := by
    simp only [Term.enclosure,w,pull_endpoint v ha,pull_endpoint v hb]
    rfl
  have hp : 0 < (J:ℝ)^d := by positivity
  cases l with
  | actual =>
    simp only [observe,Term.exactScore,hm]
    simp only [w,pull_endpoint v ha,pull_endpoint v hb,div_mul_eq_mul_div]
    rfl
  | lower =>
    simp only [observe,Term.lo,hm,he,div_mul_eq_mul_div,min_def,div_le_div_iff_of_pos_right hp]
    split <;> rfl
  | upper =>
    simp only [observe,Term.hi,hm,he,div_mul_eq_mul_div,max_def,div_le_div_iff_of_pos_right hp]
    split <;> rfl

lemma copy_list (hJ : 0 < J) (v : Index d J) {ts : List (Term d)} (h : ∀ u ∈ ts, u.valid C) :
    ∃ us : List (Term d), (∀ u ∈ us, u.valid C) ∧
      ∀ l x, readList l us x = readList l ts (sample v x) / (J:ℝ)^d := by
  induction ts with
  | nil => exact ⟨[],by simp,by simp [readList,total]⟩
  | cons u ts ih =>
    obtain ⟨w,hw,he⟩ := copy_term hJ v u (h u (by simp))
    obtain ⟨us,hu,hh⟩ := ih (fun z hz => h _ (List.mem_cons_of_mem u hz))
    refine ⟨w::us,?_,?_⟩
    · simpa only [List.forall_mem_cons] using And.intro hw hu
    intro l x
    change observe l w x + readList l us x =
      (observe l u (sample v x) + readList l ts (sample v x)) / (J:ℝ)^d
    rw [he,hh,add_div]

lemma average_list (hJ : 0 < J) {ts : List (Term d)} (h : ∀ u ∈ ts, u.valid C) :
    ∃ us : List (Term d), (∀ u ∈ us, u.valid C) ∧
      ∀ l x, readList l us x = average J (readList l ts) x := by
  suffices hh : ∀ S : Finset (Index d J),
      ∃ us : List (Term d), (∀ u ∈ us, u.valid C) ∧
        ∀ l x, readList l us x = (∑ v ∈ S, readList l ts (sample v x)) / (J:ℝ)^d from hh univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp [readList,total]⟩
  | @insert v S hv ih =>
    obtain ⟨us,hu,he⟩ := copy_list hJ v h
    obtain ⟨vs,hv',hf⟩ := ih
    refine ⟨us ++ vs,?_,?_⟩
    · intro u hm
      exact (List.mem_append.mp hm).elim (hu u) (hv' u)
    intro l x
    have hh : readList l (us ++ vs) x = readList l us x + readList l vs x :=
      by simp [readList,total]
    rw [hh,he,hf,sum_insert hv,add_div]

end PrimePeriods.Substitution
end

/-!
# Width of a signed Taylor certificate

Away from the cutoffs the width is controlled by the Taylor remainder.
Everywhere else it is at most twice the fixed envelope.
-/
noncomputable section
namespace PrimePeriods.Certificate
open Quadrature Rounding Term Finset Filter
variable {d : ℕ} {C : Family}

def gap (u : Term d) (x : Point d) := u.hi x - u.lo x

lemma gap_eq (u : Term d) (x : Point d) (ha : 0 ≤ u.A.endpoint x)
    (hb : 0 ≤ u.B.endpoint x) :
    gap u x = |u.mult x| * ((u.enclosure x).2 - (u.enclosure x).1) := by
  obtain ⟨hl,hh⟩ := enclosure_sound u x ha hb
  have he := hl.trans hh
  unfold gap Term.hi Term.lo
  rcases le_total 0 (u.mult x) with h|h
  · have hm := mul_le_mul_of_nonneg_left he h
    rw [max_eq_right hm,min_eq_left hm,abs_of_nonneg h,mul_sub]
  · have hm := mul_le_mul_of_nonpos_left he h
    rw [max_eq_left hm,min_eq_right hm,abs_of_nonpos h]
    ring

lemma gap_bound (u : Term d) (x : Point d) (ha : 0 ≤ u.A.endpoint x)
    (hb : 0 ≤ u.B.endpoint x) : gap u x ≤ 2*boundTerm u := by
  have h : -u.envelope ≤ (u.enclosure x).1 ∧ (u.enclosure x).2 ≤ u.envelope := by
    cases hp : u.precision with
    | none => exact ⟨by simp [Term.enclosure,hp],by simp [Term.enclosure,hp]⟩
    | some v =>
      simp only [Term.enclosure,hp]
      split
      · exact ⟨le_max_left _ _,min_le_left _ _⟩
      · exact ⟨le_rfl,le_rfl⟩
  have he : (u.enclosure x).2 - (u.enclosure x).1 ≤ 2*u.envelope := by linarith
  rw [gap_eq _ _ ha hb,boundTerm]
  refine (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans ?_
  exact (mul_le_mul_of_nonneg_right (mult_le _ _)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (envelope_nonneg u))).trans_eq (by ring)

def width (u : Term d) (T N : ℕ) :=
  |(u.c:ℝ)| * ((1+(T:ℝ))^u.m * (2 * slack (u.H+2*T) N))

lemma gap_fine (u : Term d) (x : Point d) (v : Taylor) (hp : u.precision = some v)
    (ha : 0 ≤ u.A.endpoint x) (hb : 0 ≤ u.B.endpoint x)
    (h : u.A.endpoint x ≤ v.T ∧ u.B.endpoint x ≤ v.T) :
    gap u x ≤ width u v.T v.N := by
  let a := u.A.endpoint x
  let b := u.B.endpoint x
  let r := slack (u.H+2*v.T) v.N
  let p := u.component (∑ j ∈ range (v.N+1), (u.z a b)^j / (j.factorial:ℂ))
  have hl : (1+a)^u.m * (p-r) ≤ (u.enclosure x).1 := by
    simp only [Term.enclosure,hp,if_pos h]
    exact le_max_right _ _
  have hh : (u.enclosure x).2 ≤ (1+a)^u.m * (p+r) := by
    simp only [Term.enclosure,hp,if_pos h]
    exact min_le_right _ _
  have he : (u.enclosure x).2 - (u.enclosure x).1 ≤ (1+a)^u.m * (2*r) := by linarith
  have hr : 0 ≤ r := by unfold r slack; positivity
  have ht : (1+a)^u.m ≤ (1+(v.T:ℝ))^u.m := pow_le_pow_left₀
    (by positivity) (add_le_add le_rfl h.1) _
  rw [gap_eq _ _ ha hb]
  refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right ht
    (by positivity : 0 ≤ 2*r))) (abs_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_right (mult_le _ _) (by positivity)

lemma width_small (u : Term d) (T : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ N, width u T N ≤ ε := by
  have hh := (((slack_tends (u.H+2*T)).const_mul 2).const_mul
    ((1+(T:ℝ))^u.m)).const_mul |(u.c:ℝ)|
  simp only [mul_zero] at hh
  obtain ⟨N,hN⟩ := (hh.eventually_lt_const hε).exists
  exact ⟨N,hN.le⟩

end PrimePeriods.Certificate
end

/-!
# Uniform convergence for arbitrary grids

This version uses an arbitrary grid side J. In the exact comparison
the auxiliary precision k can be taken to be J itself.
-/
noncomputable section
namespace PrimePeriods.Quadrature
open Grid Vertical Rounding MeasureTheory
variable {d : ℕ} {C : Family}


def OscRate (g : Point d → ℝ) : Prop :=
  ∃ (D N : ℕ) (K : ℝ), 0 < D ∧ 2 ≤ N ∧ 0 < K ∧
    ∀ n : ℕ, N ≤ n → ∀ J : ℕ, n^D ≤ J → ∀ x ∈ cube d, ∀ y ∈ cube d,
      mean (fun v : Index d J => |g (sample v x) - g (sample v y)|) ≤ K / n

theorem exact_rate {u : Term d} (hu : u.valid C) :
    OscRate u.exactScore := by
  obtain ⟨A,hA,hda⟩ := displacement_rate hu.1
  obtain ⟨B,hB,hdb⟩ := displacement_rate hu.2.1
  let D := A + 2*B + 2
  let K := cost u.region + (displacementCost u.A + displacementCost u.B)
  have hc : 0 ≤ K := by
    unfold K displacementCost
    have := cost_pos u.region
    have := cost_pos u.A
    have := cost_pos u.B
    have := simple_nonneg u.A
    have := simple_nonneg u.B
    positivity
  have hd : 0 < D := by unfold D; omega
  refine ⟨D,u.H+44,errorConst u + coefficient u*K + 1,hd,by omega,?_,?_⟩
  · have := coefficient_nonneg u
    have := error_nonneg u
    positivity
  intro n hn J hgrid x hx y hy
  let k := J
  have hk : n^D ≤ 2^k := hgrid.trans Nat.lt_two_pow_self.le
  have hn' : 2 ≤ n := by omega
  have hnp : 0 < n := by omega
  have hJ : 0 < J := (pow_pos hnp D).trans_le hgrid
  have hnJ : n ≤ J := by simpa only [pow_one] using (Nat.pow_le_pow_right hnp hd).trans hgrid
  have hi := lower_power hd hn' hk
  have hj : (n:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hi
  have hM : 44 ≤ (2:ℝ)^k := by exact_mod_cast (show 44 ≤ (2:ℕ)^k by omega)
  have hH : (u.H:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast (show u.H ≤ (2:ℕ)^k by omega)
  have hl (m : ℕ) (hm : m ≤ D) := (Nat.pow_le_pow_right hnp hm).trans hk
  have hA' : ((n^A:ℕ):ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hl A (by unfold D; omega)
  have hB' : ((n^B:ℕ):ℝ)^2 ≤ (2:ℝ)^k := by
    exact_mod_cast (show (n^B)^2 ≤ (2:ℕ)^k by rw [← pow_mul]; exact hl _ (by unfold D; omega))
  have hlJ (m : ℕ) (hm : m ≤ D) := (Nat.pow_le_pow_right hnp hm).trans hgrid
  have hr := cut_dist hJ u.region 0 hx hy
  have hr' := hr.trans (div_le_div_of_nonneg_left (cost_pos _)
    (by positivity : 0 < (n:ℝ)) (by exact_mod_cast hnJ))
  have ha := hda n _ hn' (hlJ _ (by unfold D; omega)) x hx y hy
  have hb := hdb n _ hn' (hlJ _ (by unfold D; omega)) x hx y hy
  have hmo : mean (fun v : Index d J => motion u (n^A) (n^B) (sample v x) (sample v y)) ≤ K/n := by
    unfold motion K displacementCost
    rw [mean_add,mean_add,add_div,add_div (cost u.A + 4 * simpleCost u.A)]
    exact add_le_add hr' (add_le_add ha hb)
  refine (mean_le (fun v : Index d J => point_estimate hu false
    (grid_mem hJ v hx) (grid_mem hJ v hy) hM hH hA' hB')).trans ?_
  rw [mean_add,mean_const hJ,mean_mul]
  have hw : (n:ℝ) ≤ ((2:ℝ)^k)^3 :=
    hj.trans (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ (2:ℝ)^k) (by decide : 1 ≤ 3))
  refine (add_le_add (div_le_div_of_nonneg_left (error_nonneg u) (by positivity) hw)
    (mul_le_mul_of_nonneg_left hmo (coefficient_nonneg _))).trans ?_
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem score_rate {ts : List (Term d)} (h : ∀ u ∈ ts, u.valid C) :
    OscRate (score ts) := by
  induction ts with
  | nil =>
    refine ⟨1,2,1,by decide,le_rfl,by norm_num,?_⟩
    intro n hn k _ x _ y _
    simp only [score,total,List.map_nil,List.sum_nil,sub_self,abs_zero,
      mean,Finset.sum_const_zero,zero_div]
    positivity
  | cons u ts ih =>
    obtain ⟨D,N,K,hd,hn,hk,h1⟩ := exact_rate (h u (by simp))
    obtain ⟨E,M,L,_,_,hl,h2⟩ := ih (fun v hv => h v (List.mem_cons_of_mem u hv))
    refine ⟨max D E,max N M,K+L,by omega,by omega,by positivity,?_⟩
    intro n hn' k hJ x hx y hy
    have ha := h1 n (by omega) k ((Nat.pow_le_pow_right (by omega : 0 < n)
      (le_max_left D E)).trans hJ) x hx y hy
    have hb := h2 n (by omega) k ((Nat.pow_le_pow_right (by omega : 0 < n)
      (le_max_right D E)).trans hJ) x hx y hy
    rw [add_div]
    refine le_trans ?_ (add_le_add ha hb)
    rw [← mean_add]
    apply mean_le
    intro v
    simp only [score,total,List.map_cons,List.sum_cons,add_sub_add_comm]
    exact abs_add_le _ _

theorem corrected_uniform {ts : List (Term d)} (h : ∀ u ∈ ts, u.valid C) :
    UniformAverage (corrected ts) := by
  obtain ⟨D,N,K,_,hN,_,hR⟩ := score_rate h
  intro ε hε
  obtain ⟨n,hn,hs⟩ := ((Filter.eventually_ge_atTop N).and
    ((tendsto_natCast_atTop_atTop.const_div_atTop K).eventually_lt_const hε)).exists
  filter_upwards [Filter.eventually_ge_atTop (n^D)] with J hJ
  intro x hx
  have hj : 0 < J := (pow_pos (by omega : 0 < n) _).trans_le hJ
  have heq : (∫ x in cube d, corrected ts x) = integralValue ts :=
    setIntegral_congr_fun (show MeasurableSet (cube d) from measurableSet_Icc) fun _ hx => corrected_eq ts hx
  rw [heq]
  refine lt_of_le_of_lt (mean_integral h hj ?_) hs
  intro y hy
  change |mean (fun v : Index d J => corrected ts (sample v x)) - _| ≤ _
  simp_rw [corrected_eq ts (grid_mem hj _ hx)]
  exact (mean_dist _ _).trans (hR n hn J hJ x hx y hy)

end PrimePeriods.Quadrature
end

/-!
# An integrable upper bound for the certificate width
-/
noncomputable section
namespace PrimePeriods.Certificate
open Grid Vertical Quadrature Substitution MeasureTheory Filter
open scoped Classical
variable {d : ℕ} {C : Family}

def Good (f : Point d → ℝ) : Prop := Nice f ∧ ∃ K : ℝ, Rate f K

lemma Good.const (c : ℝ) : Good (fun _ : Point d => c) := by
  refine ⟨⟨measurable_const,‖c‖,fun _ => le_rfl⟩,0,?_⟩
  intro J hJ x _
  have he : average J (fun _ : Point d => c) x = c := mean_const hJ c (d:=d)
  simp [he,setIntegral_const,volume_real]

lemma Good.add {f g : Point d → ℝ} (hf : Good f) (hg : Good g) :
    Good (fun x => f x + g x) := by
  obtain ⟨nf,_,rf⟩ := hf
  obtain ⟨ng,_,rg⟩ := hg
  exact ⟨nf.add ng,_,rf.add rg nf ng⟩

lemma Good.mul {f : Point d → ℝ} (hf : Good f) (c : ℝ) :
    Good (fun x => c * f x) := by
  obtain ⟨nf,_,rf⟩ := hf
  exact ⟨nf.mul c,_,rf.mul c⟩

lemma Good.test (s : Test d) : Good (indicator s) :=
  ⟨nice_indicator s,_,sign_rate s⟩

lemma Good.integral {f : Point d → ℝ} (hf : Good f) : IntegrableOn f (cube d) :=
  hf.1.integrable (cube_finite _)

lemma Good.uniform {f : Point d → ℝ} (hf : Good f) : UniformAverage f :=
  hf.2.choose_spec.uniform

lemma cut_small {s : Test d} (hs : s.interval) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ T : ℕ, N ≤ T → (∫ x in cube d, indicator (freeze T s) x) ≤ ε := by
  obtain ⟨L,_,h⟩ := tail_grid hs
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop (2:ℕ)).and
    ((tendsto_natCast_atTop_atTop.const_div_atTop (simpleCost s)).eventually_lt_const hε)).exists
  refine ⟨n^L,fun T hT => ?_⟩
  rw [← signVolume_eq,← tail_eq hs]
  have hsub : tailSet s T ⊆ tailSet s ((n:ℝ)^L) := fun x hx =>
    ⟨hx.1,lt_of_le_of_lt (show (n:ℝ)^L ≤ T by exact_mod_cast hT) hx.2⟩
  exact (measureReal_mono hsub ((measure_mono Set.inter_subset_left).trans_lt
    (cube_finite d)).ne).trans ((h n hn).trans he.le)

lemma tail_one {s : Test d} (hs : s.interval) {x : Point d} (hx : x ∈ cube d)
    {T : ℕ} (ht : (T:ℝ) < s.endpoint x) : indicator (freeze T s) x = 1 := by
  simp [indicator,freeze_run,((hs x hx).2 T (by positivity)).mpr ht,bit]

end PrimePeriods.Certificate
end

/-!
# Choosing a finite precision for each term
-/
noncomputable section
namespace PrimePeriods.Certificate
open Grid Vertical Quadrature Substitution MeasureTheory Filter
open scoped Classical
variable {d : ℕ} {C : Family}

theorem refine_at {u : Term d} (hu : u.valid C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : Taylor) (g : Point d → ℝ), Good g ∧ (∫ x in cube d, g x) ≤ ε ∧
        ∀ x ∈ cube d, gap {u with precision := some v} x ≤ g x := by
  let B := 2*boundTerm u
  have hb : 0 ≤ B := mul_nonneg (by norm_num) (bound_nonneg u)
  let δ := ε/2
  have hd : 0 < δ := half_pos hε
  let e := δ/(2*(B+1))
  have he : 0 < e := by unfold e; positivity
  obtain ⟨P,hP⟩ := cut_small hu.1 he
  obtain ⟨Q,hQ⟩ := cut_small hu.2.1 he
  let T := max 1 (max P Q)
  obtain ⟨N,hN⟩ := width_small u T hd
  let v : Taylor := ⟨T,N,le_max_left _ _⟩
  let w := {u with precision := some v}
  let p := indicator (freeze T u.A)
  let q := indicator (freeze T u.B)
  have hp : Good p := Good.test _
  have hq : Good q := Good.test _
  have hc : Good (fun _ : Point d => δ) := Good.const δ
  refine ⟨v,fun x => δ + B*(p x + q x),hc.add ((hp.add hq).mul B),?_,?_⟩
  · rw [integral_add hc.integral (((hp.add hq).mul B).integral),
      integral_const_mul,integral_add hp.integral hq.integral,setIntegral_const,volume_real,
      smul_eq_mul,one_mul]
    have h1 : (∫ x in cube d, p x) ≤ e := hP T (by unfold T; omega)
    have h2 : (∫ x in cube d, q x) ≤ e := hQ T (by unfold T; omega)
    have ht : e*(2*(B+1)) = δ := div_mul_cancel₀ _ (by positivity)
    have hm := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hb
    have hh : δ+δ = ε := add_halves _
    linarith
  intro x hx
  have ha := (hu.1 x hx).1
  have hc' := (hu.2.1 x hx).1
  have hp' : 0 ≤ p x := (bit_bounds _).1
  have hq' : 0 ≤ q x := (bit_bounds _).1
  by_cases hf : u.A.endpoint x ≤ T ∧ u.B.endpoint x ≤ T
  · exact ((gap_fine w x v rfl ha hc' hf).trans hN).trans
      (le_add_of_nonneg_right (mul_nonneg hb (add_nonneg hp' hq')))
  have ht : 1 ≤ p x + q x := by
    rcases not_and_or.mp hf with h|h
    · have h1 : p x = 1 := tail_one hu.1 hx (lt_of_not_ge h)
      linarith
    · have h1 : q x = 1 := tail_one hu.2.1 hx (lt_of_not_ge h)
      linarith
  have hw : gap w x ≤ B := gap_bound w x ha hc'
  exact hw.trans ((le_mul_of_one_le_right hb ht).trans (le_add_of_nonneg_left hd.le))

theorem refine_term {u : Term d} (hu : u.valid C) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Term d, w.valid C ∧ w.exactScore = u.exactScore ∧
      ∃ g : Point d → ℝ, Good g ∧ (∫ x in cube d, g x) ≤ ε ∧
        ∀ x ∈ cube d, gap w x ≤ g x := by
  obtain ⟨v,g,hg,hi,hw⟩ := refine_at hu hε
  exact ⟨{u with precision := some v},hu,rfl,g,hg,hi,hw⟩

end PrimePeriods.Certificate
end

noncomputable section
namespace PrimePeriods.Certificate
open Grid Vertical Quadrature Substitution MeasureTheory Filter
open scoped Classical
variable {d : ℕ} {C : Family}

theorem refine_list {ts : List (Term d)} (h : ∀ u ∈ ts, u.valid C) {ε : ℝ} (hε : 0 < ε) :
    ∃ us : List (Term d), (∀ u ∈ us, u.valid C) ∧ score us = score ts ∧
      ∃ g : Point d → ℝ, Good g ∧ (∫ x in cube d, g x) ≤ ε ∧
        ∀ x ∈ cube d, readList .upper us x - readList .lower us x ≤ g x := by
  induction ts generalizing ε with
  | nil =>
    exact ⟨[],by simp,rfl,fun _ => 0,Good.const _,by simpa using hε.le,by simp [readList,total]⟩
  | cons u ts ih =>
    obtain ⟨w,hw,he,f,hf,hfi,hfw⟩ := refine_term (h u (by simp)) (half_pos hε)
    obtain ⟨us,hu,hej,g,hg,hgi,hgu⟩ := ih (fun v hv => h v (List.mem_cons_of_mem u hv)) (half_pos hε)
    refine ⟨w::us,?_,?_,fun x => f x + g x,hf.add hg,?_,?_⟩
    · simpa only [List.forall_mem_cons] using And.intro hw hu
    · ext x
      change w.exactScore x + score us x = u.exactScore x + score ts x
      rw [he,hej]
    · rw [integral_add hf.integral hg.integral]
      linarith
    intro x hx
    change (w.hi x + readList .upper us x) - (w.lo x + readList .lower us x) ≤ _
    rw [add_sub_add_comm]
    exact add_le_add (hfw x hx) (hgu x hx)

lemma uniform_add {f g : Point d → ℝ} (nf : Nice f) (uf : UniformAverage f) (hg : Good g) :
    UniformAverage (fun x => f x + g x) := by
  intro ε hε
  filter_upwards [uf _ (half_pos hε),hg.uniform _ (half_pos hε)] with J h1 h2
  intro x hx
  have ha : average J (fun x => f x + g x) x = average J f x + average J g x := by
    unfold average
    rw [Finset.sum_add_distrib,add_div]
  rw [ha,integral_add (nf.integrable (cube_finite _)) hg.integral,add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt ((add_lt_add (h1 x hx) (h2 x hx)).trans_eq (add_halves ε))

lemma sandwich {ts us : List (Term d)} (hu : ∀ u ∈ us, u.valid C) (he : score us = score ts)
    {g : Point d → ℝ} (hgap : ∀ x ∈ cube d, readList .upper us x - readList .lower us x ≤ g x)
    (x : Point d) (hx : x ∈ cube d) :
    corrected ts x + (-1)*g x ≤ readList .lower us x ∧
    readList .upper us x ≤ corrected ts x + g x := by
  have hs : readList .lower us x ≤ score us x ∧ score us x ≤ readList .upper us x :=
    list_sound hu x hx
  rw [corrected_eq ts hx,← he]
  constructor <;> linarith [hs.1,hs.2,hgap x hx]

end PrimePeriods.Certificate
end

/-!
# Removing both geometric hypotheses in every family
-/
noncomputable section
namespace PrimePeriods
open Grid Vertical Quadrature Certificate Substitution MeasureTheory
open scoped Classical

theorem all_averaging (C : Family) : Averaging C := by
  by_cases ho : C = .ordinary
  · subst C
    exact ordinary_averaging
  intro d _ ts ht hv
  have h : ∀ u ∈ ts, u.valid C := fun u hu => (ht u hu).1
  let ε := min (integralValue ts) (1 - integralValue ts)/2
  have hε : 0 < ε := half_pos (lt_min hv.1 (sub_pos.mpr hv.2))
  have hl : ε < integralValue ts :=
    (half_lt_self (lt_min hv.1 (sub_pos.mpr hv.2))).trans_le (min_le_left _ _)
  have hr : ε < 1 - integralValue ts :=
    (half_lt_self (lt_min hv.1 (sub_pos.mpr hv.2))).trans_le (min_le_right _ _)
  obtain ⟨us,hus,he,g,hg,hi,hgap⟩ := refine_list h hε
  have hf := corrected_nice h
  have hfu := corrected_uniform h
  have hfI : (∫ x in cube d, corrected ts x) = integralValue ts :=
    setIntegral_congr_fun (show MeasurableSet (cube d) from measurableSet_Icc)
      fun _ hx => corrected_eq ts hx
  refine ⟨fun x => corrected ts x + (-1)*g x,fun x => corrected ts x + g x,?_,?_,
    uniform_add hf hfu (hg.mul (-1)),uniform_add hf hfu hg,?_⟩
  · rw [integral_add (hf.integrable (cube_finite _)) (hg.mul (-1)).integral,
      integral_const_mul,hfI]
    linarith
  · rw [integral_add (hf.integrable (cube_finite _)) hg.integral,hfI]
    linarith
  intro J hJ
  obtain ⟨vs,hvs,hcopy⟩ := average_list hJ hus
  refine ⟨vs,fun u hu => ⟨hvs _ hu,fun ho' => (ho ho').elim⟩,?_,?_⟩
  · have hm : integralValue vs = ∫ x in cube d, average J (corrected ts) x := by
      apply setIntegral_congr_fun (show MeasurableSet (cube d) from measurableSet_Icc)
      intro x hx
      change readList .actual vs x = _
      rw [hcopy]
      change average J (score us) x = _
      rw [he]
      unfold average
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      exact (corrected_eq ts (grid_mem hJ v hx)).symm
    rw [hm,preserve hJ hf,hfI]
  intro x hx
  rw [lower,upper,if_neg ho,if_neg ho]
  change _ ≤ readList .lower vs x ∧ readList .upper vs x ≤ _
  rw [hcopy,hcopy]
  have hb (v : Index d J) := sandwich hus he hgap _ (grid_mem hJ v hx)
  exact ⟨mean_le (fun v => (hb v).1),mean_le (fun v => (hb v).2)⟩

theorem all_rules (C : Family) (α : ℝ) (ha : α ∈ Set.Icc (0:ℝ) 1) :
    ListPeriod C α ↔ ∃ R : Rule C, R.value = α :=
  normal_form (all_averaging C) α ha

theorem all_approximation (C : Family) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hm : ListPeriod C x) :
    ∃ R : Rule C, ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, let h := c*(n+1)
      Fintype.card (Word (R.width h)) ≤ 2^h ∧
      R.count h ≤ 2^(R.width h) ∧
      |(R.count h : ℝ) / 2^(R.width h) - x| ≤ (Names.eps n : ℝ) :=
  individual (all_averaging C) (all_midpoint C) x hx hm

theorem all_classification (hyp : PrimitiveEstimate) (C : Family)
    (α : ℝ) (ha : α ∈ Set.Icc (0:ℝ) 1) :
    (ListPeriod C α ↔ ∃ R : Rule C, Density R α) ∧
    (ListPeriod C α ↔ ∃ R : Rule C, AllDensities R α ∧ PowerSaving R) ∧
    (ListPeriod C α ↔ ∃ R : Rule C, EulerExponent R α) :=
  theorem1 (C := C) hyp (fun _ => ⟨all_averaging C,all_midpoint C⟩) α ha Iff.rfl

end PrimePeriods
end

#print axioms PrimePeriods.Substitution.average_list
#print axioms PrimePeriods.Certificate.width_small
#print axioms PrimePeriods.Quadrature.corrected_uniform
#print axioms PrimePeriods.Certificate.cut_small
#print axioms PrimePeriods.Certificate.refine_term
#print axioms PrimePeriods.Certificate.refine_list
#print axioms PrimePeriods.all_averaging
#print axioms PrimePeriods.all_rules
#print axioms PrimePeriods.all_approximation
#print axioms PrimePeriods.all_classification
