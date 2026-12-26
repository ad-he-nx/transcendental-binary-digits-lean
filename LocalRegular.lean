module

public import ComplexRegular

@[expose] public section

/-!
Regularity on principal Zariski open subsets of real coordinates.
No compactness, finite list of local formulas or semialgebraicity of
the domain is assumed. The ideal of possible denominators is finitely
generated. The sum of squared moduli of its generators is a single
denominator that does not vanish anywhere on the domain.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.UP.CHH
open MvPolynomial
open scoped ComplexConjugate Classical
variable {n : ℕ}

/-- A local quotient formula on a principal open neighborhood of every
point, where the neighborhood is relative to the given subset. -/
def LocallyComplexRegular (G : Set (Point n)) (f : Point n → ℂ) : Prop :=
  ∀ x ∈ G, ∃ r : ComplexPoly n, cev x r ≠ 0 ∧
    ComplexRegular (G ∩ {y | cev y r ≠ 0}) f

namespace ComplexRegular

/-- The ideal permits zeros of a candidate denominator. Its numerator
then has to vanish at the same points. -/
def denominators (G : Set (Point n)) (f : Point n → ℂ) : Ideal (ComplexPoly n) where
  carrier := {q | ∃ p : ComplexPoly n, ∀ x ∈ G, f x * cev x q = cev x p}
  zero_mem' := ⟨0,fun _ _ => by simp [cev]⟩
  add_mem' := by
    rintro q s ⟨p,hp⟩ ⟨r,hr⟩
    refine ⟨p+r,fun x hx => ?_⟩
    simp only [cev,eval₂_add,mul_add] at *
    rw [hp x hx,hr x hx]
  smul_mem' := by
    rintro a q ⟨p,hp⟩
    refine ⟨a*p,fun x hx => ?_⟩
    simp only [smul_eq_mul,cev,eval₂_mul] at *
    rw [mul_left_comm,hp x hx]

theorem conjugate_poly (q : ComplexPoly n) :
    ∃ r : ComplexPoly n, ∀ x, cev x r = conj (cev x q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    have h : conj (c:ℂ) ∈ algebraicClosure ℚ ℂ := mem_algebraicClosure_iff.mpr
      (IsAlgebraic.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom
        (mem_algebraicClosure_iff.mp c.property))
    exact ⟨C ⟨_,h⟩,fun x => by simp only [cev,eval₂_C]; rfl⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨a+b,fun x => ?_⟩
    simp only [cev,eval₂_add,map_add] at *
    rw [ha,hb]
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    refine ⟨a*X i,fun x => ?_⟩
    simp only [cev,eval₂_mul,eval₂_X,map_mul,Complex.conj_ofReal] at *
    rw [ha]

/-- A common zero of the finite generators is a common zero of the ideal.
The sum of their squared moduli has exactly this zero set. -/
theorem ideal_denominator (I : Ideal (ComplexPoly n)) :
    ∃ Q ∈ I, ∀ x, (∃ q ∈ I, cev x q ≠ 0) → cev x Q ≠ 0 := by
  obtain ⟨t,ht⟩ := IsNoetherian.noetherian I
  choose c hc using fun p : ComplexPoly n => conjugate_poly p
  refine ⟨∑ q ∈ t, q * c q,I.sum_mem ?_,?_⟩
  · intro q hq
    apply I.mul_mem_right
    rw [←ht]
    exact Submodule.subset_span hq
  · rintro x ⟨q,hq,hn⟩
    have hex : ∃ p ∈ t, cev x p ≠ 0 := by
      by_contra! h
      let F := eval₂Hom (algebraMap (algebraicClosure ℚ ℂ) ℂ) (fun j => (x j:ℂ))
      have hI : I ≤ RingHom.ker F := by
        rw [← ht]
        exact Submodule.span_le.mpr fun p hp => RingHom.mem_ker.mpr (h p hp)
      exact hn (RingHom.mem_ker.mp (hI hq))
    have hpos : 0 < ∑ p ∈ t, Complex.normSq (cev x p) := by
      obtain ⟨p,hp,hne⟩ := hex
      exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
        ⟨p,hp,Complex.normSq_pos.mpr hne⟩
    have he : cev x (∑ p ∈ t, p * c p) = ((∑ p ∈ t, Complex.normSq (cev x p) : ℝ):ℂ) := by
      rw [Complex.ofReal_sum]
      unfold cev
      rw [eval₂_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [eval₂_mul]
      exact (congrArg (cev x p * ·) (hc p x)).trans (Complex.mul_conj _)
    rw [he]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'

end ComplexRegular

theorem locallyComplexRegular_iff {G : Set (Point n)} {f : Point n → ℂ} :
    LocallyComplexRegular G f ↔ ComplexRegular G f := by
  constructor
  · intro h
    obtain ⟨Q,hQ,hne⟩ := ComplexRegular.ideal_denominator (ComplexRegular.denominators G f)
    obtain ⟨P,hP⟩ := hQ
    refine ⟨P,Q,fun x hx => ?_⟩
    have hu : cev x Q ≠ 0 := by
      obtain ⟨r,hr,p,q,hp⟩ := h x hx
      apply hne
      refine ⟨q*r,⟨p*r,fun y hy => ?_⟩,?_⟩
      · have hm (a : ComplexPoly n) : cev y (a*r) = cev y a * cev y r := eval₂_mul _ _
        rw [hm,hm,←mul_assoc]
        by_cases h₀ : cev y r = 0
        · simp [h₀]
        · obtain ⟨hq,he⟩ := hp y ⟨hy,h₀⟩
          rw [(eq_div_iff hq).mp he]
      · exact (show cev x (q*r) = cev x q * cev x r from eval₂_mul _ _) ▸
          mul_ne_zero (hp x ⟨hx,hr⟩).1 hr
    exact ⟨hu,(eq_div_iff hu).mpr (hP x hx)⟩
  · rintro ⟨p,q,hp⟩ x hx
    exact ⟨q,(hp x hx).1,p,q,fun y hy => hp y hy.1⟩

/-- Equivalently, the local denominator itself can define the principal
open piece carrying its quotient. -/
theorem complexRegular_iff_pointwise {G : Set (Point n)} {f : Point n → ℂ} :
    ComplexRegular G f ↔ ∀ x ∈ G, ∃ p q : ComplexPoly n, cev x q ≠ 0 ∧
      ∀ y ∈ G, cev y q ≠ 0 → f y = cev y p / cev y q := by
  constructor
  · rintro ⟨p,q,hp⟩ x hx
    exact ⟨p,q,(hp x hx).1,fun y hy _ => (hp y hy).2⟩
  · intro h
    apply locallyComplexRegular_iff.mp
    intro x hx
    obtain ⟨p,q,hq,hp⟩ := h x hx
    exact ⟨q,hq,p,q,fun y hy => ⟨hy.2,hp y hy.1 hy.2⟩⟩

end PrimePeriods.UP.CHH
#print axioms PrimePeriods.UP.CHH.locallyComplexRegular_iff
#print axioms PrimePeriods.UP.CHH.complexRegular_iff_pointwise
