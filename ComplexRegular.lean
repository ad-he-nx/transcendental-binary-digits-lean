module

public import RealCHH

@[expose] public section

/-!
Regular complex rational functions on a set of real coordinates.
Conjugation preserves algebraic coefficients. Splitting the numerator
and clearing the squared modulus of the denominator gives two regular
real rational functions. The converse recombines their coefficients
in the field of complex algebraic numbers.
-/
set_option autoImplicit false
noncomputable section
namespace PrimePeriods.UP.CHH
open Charted MvPolynomial
open scoped ComplexConjugate
variable {n m : ℕ}

abbrev ComplexPoly (n : ℕ) := MvPolynomial (Fin n) (algebraicClosure ℚ ℂ)

def cev (x : Point n) (p : ComplexPoly n) : ℂ :=
  eval₂ (algebraMap (algebraicClosure ℚ ℂ) ℂ) (fun j => (x j : ℂ)) p

def ComplexRegular (G : Set (Point n)) (f : Point n → ℂ) : Prop :=
  ∃ p q : ComplexPoly n, ∀ x ∈ G, cev x q ≠ 0 ∧ f x = cev x p / cev x q

namespace ComplexRegular

private theorem i_mem : Complex.I ∈ algebraicClosure ℚ ℂ := by
  refine mem_algebraicClosure_iff.mpr ⟨Polynomial.X^2+1,?_,?_⟩
  · intro he
    have hh := congrArg (Polynomial.eval (0 : ℚ)) he
    simp at hh
  · simp [Complex.I_sq]

private theorem algebraic_components (z : ℂ) (hz : z ∈ algebraicClosure ℚ ℂ) :
    z.re ∈ algebraicClosure ℚ ℝ ∧ z.im ∈ algebraicClosure ℚ ℝ := by
  let A := algebraicClosure ℚ ℂ
  have hc : conj z ∈ A := mem_algebraicClosure_iff.mpr
    (IsAlgebraic.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom
      (mem_algebraicClosure_iff.mp hz))
  have h₂ : (2:ℂ) ∈ A := by simp
  have h {r : ℝ} (hr : (r:ℂ) ∈ A) : r ∈ algebraicClosure ℚ ℝ :=
    mem_algebraicClosure_iff.mpr ((isAlgebraic_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ)
      Complex.ofReal_injective).mp (mem_algebraicClosure_iff.mp hr))
  constructor
  · apply h
    rw [Complex.re_eq_add_conj]
    exact A.div_mem (A.add_mem hz hc) h₂
  · apply h
    rw [Complex.im_eq_sub_conj]
    exact A.div_mem (A.sub_mem hz hc) (A.mul_mem h₂ i_mem)

theorem split_poly (p : ComplexPoly n) : ∃ a b : PolynomialData n, ∀ x,
    (cev x p).re = ev x a ∧ (cev x p).im = ev x b := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨hr,hi⟩ := algebraic_components c c.property
    refine ⟨C ⟨_,hr⟩,C ⟨_,hi⟩,fun x => ?_⟩
    simp only [cev,ev,eval₂_C]
    exact ⟨rfl,rfl⟩
  | add p q hp hq =>
    obtain ⟨a,b,ha⟩ := hp
    obtain ⟨c,d,hc⟩ := hq
    refine ⟨a+c,b+d,fun x => ?_⟩
    specialize ha x
    specialize hc x
    simp only [cev,ev,eval₂_add,Complex.add_re,Complex.add_im] at *
    exact ⟨congrArg₂ _ ha.1 hc.1,congrArg₂ _ ha.2 hc.2⟩
  | mul_X p i hp =>
    obtain ⟨a,b,ha⟩ := hp
    refine ⟨a*X i,b*X i,fun x => ?_⟩
    specialize ha x
    simp only [cev,ev,eval₂_mul,eval₂_X,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,zero_add] at *
    exact ⟨congrArg (· * x i) ha.1,congrArg (· * x i) ha.2⟩

theorem lift_poly (p : PolynomialData n) : ∃ q : ComplexPoly n, ∀ x, cev x q = (ev x p : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h : ((c:ℝ):ℂ) ∈ algebraicClosure ℚ ℂ :=
      mem_algebraicClosure_iff.mpr ((isAlgebraic_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ)
        Complex.ofReal_injective).mpr (mem_algebraicClosure_iff.mp c.property))
    exact ⟨C ⟨_,h⟩,fun x => by simp only [cev,ev,eval₂_C]; rfl⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨a+b,fun x => ?_⟩
    simp only [cev,ev,eval₂_add,Complex.ofReal_add] at *
    rw [ha,hb]
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    refine ⟨a*X i,fun x => ?_⟩
    simp only [cev,ev,eval₂_mul,eval₂_X,Complex.ofReal_mul] at *
    rw [ha]

variable {G : Set (Point n)} {f g : Point n → ℂ}

theorem const (G : Set (Point n)) (c : algebraicClosure ℚ ℂ) :
    ComplexRegular G (fun _ => (c:ℂ)) := by
  refine ⟨C c,1,fun x _ => ?_⟩
  simp [cev]

theorem imagUnit (G : Set (Point n)) : ComplexRegular G (fun _ => Complex.I) :=
  const G ⟨_,i_mem⟩

theorem congr (hf : ComplexRegular G f) (h : Set.EqOn f g G) : ComplexRegular G g := by
  obtain ⟨p,q,hp⟩ := hf
  exact ⟨p,q,fun x hx => ⟨(hp x hx).1,(h hx).symm.trans (hp x hx).2⟩⟩

theorem add (hf : ComplexRegular G f) (hg : ComplexRegular G g) :
    ComplexRegular G (fun x => f x + g x) := by
  obtain ⟨p,q,hp⟩ := hf
  obtain ⟨r,s,hr⟩ := hg
  refine ⟨p*s + q*r,q*s,fun x hx => ?_⟩
  obtain ⟨hq,he⟩ := hp x hx
  obtain ⟨hs,he'⟩ := hr x hx
  simp only [cev,eval₂_add,eval₂_mul] at *
  refine ⟨mul_ne_zero hq hs,?_⟩
  rw [he,he']
  field_simp

theorem mul (hf : ComplexRegular G f) (hg : ComplexRegular G g) :
    ComplexRegular G (fun x => f x * g x) := by
  obtain ⟨p,q,hp⟩ := hf
  obtain ⟨r,s,hr⟩ := hg
  refine ⟨p*r,q*s,fun x hx => ?_⟩
  obtain ⟨hq,he⟩ := hp x hx
  obtain ⟨hs,he'⟩ := hr x hx
  simp only [cev,eval₂_mul] at *
  exact ⟨mul_ne_zero hq hs,by rw [he,he',div_mul_div_comm]⟩

theorem div (hf : ComplexRegular G f) (hg : ComplexRegular G g)
    (hn : ∀ x ∈ G, g x ≠ 0) : ComplexRegular G (fun x => f x / g x) := by
  obtain ⟨p,q,hp⟩ := hf
  obtain ⟨r,s,hr⟩ := hg
  refine ⟨p*s,q*r,fun x hx => ?_⟩
  obtain ⟨hq,he⟩ := hp x hx
  obtain ⟨_,he'⟩ := hr x hx
  have hn' : cev x r ≠ 0 := by
    intro h
    exact hn x hx (by rw [he',h,zero_div])
  simp only [cev,eval₂_mul] at *
  exact ⟨mul_ne_zero hq hn',by rw [he,he',div_div_eq_mul_div]; field_simp⟩

theorem ofReal {u : Point n → ℝ} (hu : RationalOn G u) :
    ComplexRegular G (fun x => (u x : ℂ)) := by
  obtain ⟨p,q,hp⟩ := hu
  obtain ⟨a,ha⟩ := lift_poly p
  obtain ⟨b,hb⟩ := lift_poly q
  exact ⟨a,b,fun x hx => by
    dsimp only
    rw [ha,hb,(hp x hx).2,Complex.ofReal_div]
    exact ⟨Complex.ofReal_ne_zero.mpr (hp x hx).1,rfl⟩⟩

theorem components (hf : ComplexRegular G f) :
    RationalOn G (fun x => (f x).re) ∧ RationalOn G (fun x => (f x).im) := by
  obtain ⟨p,q,hp⟩ := hf
  obtain ⟨a,b,ha⟩ := split_poly p
  obtain ⟨c,d,hc⟩ := split_poly q
  have hn (x : Point n) : Complex.normSq (cev x q) = ev x (c*c+d*d) := by
    rw [Complex.normSq_apply,(hc x).1,(hc x).2]
    simp only [ev,eval₂_add,eval₂_mul]
  have h (x) (hx : x ∈ G) : ev x (c*c+d*d) ≠ 0 := by
    rw [← hn]
    exact mt Complex.normSq_eq_zero.mp (hp x hx).1
  refine ⟨⟨a*c+b*d,c*c+d*d,fun x hx => ⟨h x hx,?_⟩⟩,
    ⟨b*c-a*d,c*c+d*d,fun x hx => ⟨h x hx,?_⟩⟩⟩
  · dsimp only
    rw [(hp x hx).2,Complex.div_re,← add_div,hn,(ha x).1,(ha x).2,(hc x).1,(hc x).2]
    simp only [ev,eval₂_add,eval₂_mul]
  · dsimp only
    rw [(hp x hx).2,Complex.div_im,← sub_div,hn,(ha x).1,(ha x).2,(hc x).1,(hc x).2]
    simp only [ev,eval₂_sub,eval₂_mul]

end ComplexRegular

theorem complexRegular_iff {G : Set (Point n)} {f : Point n → ℂ} :
    ComplexRegular G f ↔
      RationalOn G (fun x => (f x).re) ∧ RationalOn G (fun x => (f x).im) := by
  refine ⟨ComplexRegular.components,?_⟩
  rintro ⟨hr,hi⟩
  exact ((ComplexRegular.ofReal hr).add
    ((ComplexRegular.ofReal hi).mul (ComplexRegular.imagUnit G))).congr
      (fun x _ => Complex.re_add_im (f x))

theorem complexRegular_coord (G : Set (Point n)) (i j : Fin n) :
    ComplexRegular G (fun x => (x i:ℂ) + (x j:ℂ) * Complex.I) := by
  rw [complexRegular_iff]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_I_re,Complex.mul_I_im,
    Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,zero_add]
  exact ⟨of_polynomial (X i) (by simp [ev]),of_polynomial (X j) (by simp [ev])⟩

/-- Polynomial substitution by regular complex coordinate functions. -/
theorem ComplexRegular.subst {G : Set (Point n)} {u : Point n → Fin m → ℂ}
    (hu : ∀ i, ComplexRegular G (fun x => u x i)) (p : ComplexPoly m) :
    ComplexRegular G (fun x => eval₂ (algebraMap (algebraicClosure ℚ ℂ) ℂ) (u x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval₂_C]
    exact ComplexRegular.const G c
  | add p q hp hq =>
    simp only [eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [eval₂_mul,eval₂_X]
    exact hp.mul (hu i)

/-- The only denominator hypothesis is nonvanishing after substitution. -/
theorem ComplexRegular.subst_div {G : Set (Point n)} {u : Point n → Fin m → ℂ}
    (hu : ∀ i, ComplexRegular G (fun x => u x i)) (p q : ComplexPoly m)
    (h : ∀ x ∈ G, eval₂ (algebraMap (algebraicClosure ℚ ℂ) ℂ) (u x) q ≠ 0) :
    ComplexRegular G (fun x => eval₂ (algebraMap (algebraicClosure ℚ ℂ) ℂ) (u x) p /
      eval₂ (algebraMap (algebraicClosure ℚ ℂ) ℂ) (u x) q) :=
  (ComplexRegular.subst hu p).div (ComplexRegular.subst hu q) h

/-- Turn any selected pairs of real coordinates into complex coordinates. -/
def complexCoords (a b : Fin m → Fin n) (x : Point n) (j : Fin m) : ℂ :=
  (x (a j):ℂ) + (x (b j):ℂ) * Complex.I

theorem complexRegular_coords {G : Set (Point n)} (a b : Fin m → Fin n)
    (p q : ComplexPoly m)
    (h : ∀ x ∈ G, eval₂ (algebraMap (algebraicClosure ℚ ℂ) ℂ) (complexCoords a b x) q ≠ 0) :
    ComplexRegular G (fun x =>
      eval₂ (algebraMap (algebraicClosure ℚ ℂ) ℂ) (complexCoords a b x) p /
      eval₂ (algebraMap (algebraicClosure ℚ ℂ) ℂ) (complexCoords a b x) q) :=
  ComplexRegular.subst_div (u := complexCoords a b)
    (fun j => complexRegular_coord G (a j) (b j)) p q h

end PrimePeriods.UP.CHH
#print axioms PrimePeriods.UP.CHH.complexRegular_iff
#print axioms PrimePeriods.UP.CHH.complexRegular_coords
