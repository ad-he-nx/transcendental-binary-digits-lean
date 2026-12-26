module

public import ComplexForms
public import ComplexRegular

@[expose] public section

/-!
Regular complex forms in the ambient coordinates and pairs of real regular
forms have identical pullbacks. The two constructions work pointwise on
the closed set for every possible matrix of tangent vectors.
-/

set_option autoImplicit false
noncomputable section
namespace PrimePeriods.UP.CHH
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Effective
open Set MeasureTheory Charted Local
open scoped Classical
variable {d n m : ℕ} {G : Set (Point n)}

def regularC (G : Set (Point n)) (ω : ComplexForm d n) : Prop :=
  ∀ v ∈ ω, ComplexRegular G v.coeff

lemma reduce_wedge {a : ComplexWedge d n} (ha : ComplexRegular G a.coeff) :
    ∃ u v : Form d n, regularForm G u ∧ regularForm G v ∧ Represents G [a] u v := by
  let F (k : Fin d → Fin n) (z : Point n) := a.coeff z * (weight a.rows k : ℂ)
  have hc (k : Fin d → Fin n) := (ha.mul (ComplexRegular.const G (weight a.rows k))).components
  choose p hp ep using fun k => sa_extend (hc k).1
  choose q hq eq using fun k => sa_extend (hc k).2
  let s := (Finset.univ : Finset (Fin d → Fin n)).toList
  refine ⟨s.map (fun k => ⟨p k,k⟩),s.map (fun k => ⟨q k,k⟩),?_,?_,?_⟩
  · intro w hw
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hw
    exact hp k
  · intro w hw
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hw
    exact hq k
  intro z hz D
  simp only [pullC,pullR,s,List.map_singleton,List.sum_singleton,List.map_map,
    Function.comp_def,Finset.sum_map_toList,Complex.ofReal_sum,Complex.ofReal_mul,
    Finset.mul_sum,← Finset.sum_add_distrib,expand_det]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (p k z:ℂ) + (q k z:ℂ) * Complex.I = F k z := by
    rw [ep k hz,eq k hz]; exact Complex.re_add_im _
  rw [← mul_assoc,← show _ = a.coeff z * (weight a.rows k:ℂ) from h]
  ring

theorem reduce_form {ω : ComplexForm d n} (h : regularC G ω) :
    ∃ u v : Form d n, regularForm G u ∧ regularForm G v ∧ Represents G ω u v := by
  induction ω with
  | nil =>
    exact ⟨[],[],by simp [regularForm],by simp [regularForm],
      by simp [Represents,pullC,pullR]⟩
  | cons a ω ih =>
    obtain ⟨u,v,hu,hv,he⟩ := reduce_wedge (h a List.mem_cons_self)
    obtain ⟨s,t,hs,ht,hg⟩ := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    exact ⟨_,_,regular_append hu hs,regular_append hv ht,he.add hg⟩

def join (u v : Form d n) : ComplexForm d n :=
  (u.map fun w => ⟨fun z => (w.coeff z:ℂ), coordinateRows w.k⟩) ++
  (v.map fun w => ⟨fun z => Complex.I * w.coeff z, coordinateRows w.k⟩)

theorem join_regular {u v : Form d n} (hu : regularForm G u) (hv : regularForm G v) :
    regularC G (join u v) := by
  intro w hw
  rcases List.mem_append.mp hw with hx|hx
  · obtain ⟨x,hm,rfl⟩ := List.mem_map.mp hx
    exact ComplexRegular.ofReal (hu x hm)
  obtain ⟨x,hm,rfl⟩ := List.mem_map.mp hx
  exact (ComplexRegular.imagUnit _).mul (ComplexRegular.ofReal (hv x hm))

theorem join_rep (u v : Form d n) : Represents G (join u v) u v := by
  intro z _ D
  have hr : pullC (join u []) z D = (pullR u z D:ℂ) := by
    induction u with
    | nil => simp [join,pullC,pullR]
    | cons w u ih =>
      simp only [join,pullC,pullR,List.map_cons,List.map_nil,List.append_nil,
        List.sum_cons,Complex.ofReal_add,Complex.ofReal_mul,coordinate_det] at *
      rw [ih]
  have hi : pullC (join [] v) z D = Complex.I * (pullR v z D:ℂ) := by
    induction v with
    | nil => simp [join,pullC,pullR]
    | cons w v ih =>
      simp only [join,pullC,pullR,List.map_cons,List.map_nil,List.nil_append,
        List.sum_cons,Complex.ofReal_add,Complex.ofReal_mul,coordinate_det] at *
      rw [ih,mul_add,mul_assoc]
  rw [← hr,← hi]
  simp [join,pullC]

lemma reduce_exponent {f : Point n → ℂ} (h : ComplexRegular G f) :
    ∃ a b : SAMap (Point n) ℝ, RationalOn G a ∧ RationalOn G b ∧ EqOn (exponent a b) f G := by
  obtain ⟨p,hp,ep⟩ := sa_extend h.components.1
  obtain ⟨q,hq,eq⟩ := sa_extend (neg_regular h.components.2)
  refine ⟨p,q,hp,hq,fun x hx => ?_⟩
  apply Complex.ext <;> simp [ep hx,eq hx]

lemma regular_exponent {a b : Point n → ℝ} (ha : RationalOn G a) (hb : RationalOn G b) :
    ComplexRegular G (exponent a b) := by
  rw [complexRegular_iff]
  simpa only [exponent_re,exponent_im] using And.intro ha (neg_regular hb)

end PrimePeriods.UP.CHH
#print axioms PrimePeriods.UP.CHH.reduce_form
#print axioms PrimePeriods.UP.CHH.join_rep
