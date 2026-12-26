module

public import PrimePeriodsV2

@[expose] public section

set_option autoImplicit false

/-!
# Linking the two theorems

A single sign volume is the value of a single ordinary rule, using a
dummy coordinate. This gives versions of the equivalences valid for
every real number. It also transfers the membership result to the
question of whether a prescribed density can be realized.
-/

namespace PrimePeriods
open Names Nat.Partrec

theorem cube_iff_rule (x : ℝ) : CubeVolume x ↔ ∃ R : Rule .ordinary, R.value = x := by
  constructor
  · rintro ⟨d,hd,s,rfl⟩
    refine ⟨⟨d,hd,.ordinary s.atZero,rfl⟩,?_⟩
    change (Body.ordinary s.atZero).value = _
    rw [← Grid.extend_integral,← Grid.signVolume_eq,Grid.volume_succ]
  · rintro ⟨R,rfl⟩
    exact Grid.ordinary_rule_volume R

theorem cube_enumeration : ∃ c : Code, Enumerates c CubeVolume := by
  let f (j n : ℕ) := Syntax.approx j.unpair.1 j.unpair.2 n
  let y (j : ℕ) := signVolume ((Syntax.test j.unpair.1).run j.unpair.2)
  have hp : Primrec₂ f :=
    Syntax.prim_approx (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Nat.Partrec.of_primrec (Primrec₂.unpaired'.mpr hp))
  refine ⟨c,y,?_,?_⟩
  · intro j n
    refine ⟨f j n,Part.eq_some_iff.mp ?_,Syntax.approximation _ _ _⟩
    rw [hc]
    change Part.some (Nat.unpaired f (Nat.pair j n)) = _
    simp [Nat.unpaired]
  · intro x
    constructor
    · rintro ⟨d,hd,s,rfl⟩
      cases d with
      | zero => omega
      | succ d =>
        obtain ⟨i,hi⟩ := Syntax.volume_onto s
        refine ⟨Nat.pair d i,?_⟩
        let F (p : ℕ × ℕ) := signVolume ((Syntax.test p.1).run p.2)
        change F (Nat.unpair (Nat.pair d i)) = signVolume s
        rw [Nat.unpair_pair]
        exact hi
    · rintro ⟨j,rfl⟩
      exact ⟨_,Nat.succ_pos _,_,rfl⟩

theorem cube_complete : SigmaTwoOnNames CubeVolume ∧ HardOnUnit CubeVolume := by
  obtain ⟨u,hu⟩ := cube_enumeration
  refine ⟨upper_bound hu,?_⟩
  intro R hR
  obtain ⟨c,hc,he⟩ := ordinary_complete.2 R hR
  refine ⟨c,hc,?_⟩
  intro e
  obtain ⟨x,hx,hn,h⟩ := he e
  exact ⟨x,hx,hn,(cube_volume_iff ⟨hx.1.le,hx.2.le⟩).trans h⟩

def PrimeDensity (x : ℝ) : Prop := ∃ R : Rule .ordinary, Density R x
def StrongDensity (x : ℝ) : Prop := ∃ R : Rule .ordinary, AllDensities R x ∧ PowerSaving R
def PrimeExponent (x : ℝ) : Prop := ∃ R : Rule .ordinary, EulerExponent R x

theorem cube_classification (hyp : PrimitiveEstimate) (x : ℝ) :
    (CubeVolume x ↔ PrimeDensity x) ∧ (CubeVolume x ↔ StrongDensity x) ∧
    (CubeVolume x ↔ PrimeExponent x) := by
  have hd : CubeVolume x → StrongDensity x := by
    intro h
    obtain ⟨R,rfl⟩ := (cube_iff_rule x).mp h
    obtain ⟨ha,hp,_⟩ := ordinary_rule hyp R
    exact ⟨R,ha,hp⟩
  have hw : StrongDensity x → PrimeDensity x := by
    rintro ⟨R,ha,_⟩
    exact ⟨R,all_to_density ha⟩
  have hc : PrimeDensity x → CubeVolume x := by
    rintro ⟨R,ha⟩
    exact (cube_iff_rule x).mpr ⟨R,density_unique (all_to_density (ordinary_rule hyp R).1) ha⟩
  refine ⟨⟨hw ∘ hd,hc⟩,⟨hd,hc ∘ hw⟩,?_,?_⟩
  · intro h
    obtain ⟨R,rfl⟩ := (cube_iff_rule x).mp h
    exact ⟨R,(ordinary_rule hyp R).2.2⟩
  · rintro ⟨R,ha⟩
    exact (cube_iff_rule x).mpr ⟨R,euler_unique (ordinary_rule hyp R).2.2 ha⟩

theorem prime_complete (hyp : PrimitiveEstimate) :
    (SigmaTwoOnNames PrimeDensity ∧ HardOnUnit PrimeDensity) ∧
    (SigmaTwoOnNames StrongDensity ∧ HardOnUnit StrongDensity) ∧
    (SigmaTwoOnNames PrimeExponent ∧ HardOnUnit PrimeExponent) := by
  have hd : CubeVolume = PrimeDensity := funext fun x => propext (cube_classification hyp x).1
  have hs : CubeVolume = StrongDensity := funext fun x => propext (cube_classification hyp x).2.1
  have he : CubeVolume = PrimeExponent := funext fun x => propext (cube_classification hyp x).2.2
  rw [← hd,← hs,← he]
  exact ⟨cube_complete,cube_complete,cube_complete⟩

theorem cube_transcendental (hπ : Transcendental ℚ Real.pi) :
    HardOnTranscendentals CubeVolume := by
  intro R hR
  obtain ⟨c,hc,he⟩ := (ordinary_transcendental hπ).2 R hR
  refine ⟨c,hc,?_⟩
  intro e
  obtain ⟨x,hx,ht,hn,h⟩ := he e
  exact ⟨x,hx,ht,hn,(cube_volume_iff ⟨hx.1.le,hx.2.le⟩).trans h⟩

theorem prime_transcendental (hyp : PrimitiveEstimate) (hπ : Transcendental ℚ Real.pi) :
    HardOnTranscendentals PrimeDensity ∧ HardOnTranscendentals StrongDensity ∧
    HardOnTranscendentals PrimeExponent := by
  have hd : CubeVolume = PrimeDensity := funext fun x => propext (cube_classification hyp x).1
  have hs : CubeVolume = StrongDensity := funext fun x => propext (cube_classification hyp x).2.1
  have he : CubeVolume = PrimeExponent := funext fun x => propext (cube_classification hyp x).2.2
  rw [← hd,← hs,← he]
  exact ⟨cube_transcendental hπ,cube_transcendental hπ,cube_transcendental hπ⟩

/-- An explicit ordinary prime test using the polynomial 1 − y(1 + x²). -/
def quarterRule : Rule .ordinary := ⟨1,by decide,.ordinary arctanTest,rfl⟩

theorem quarter_value : quarterRule.value = Real.pi / 4 := by
  have h := arctan_volume
  rw [Grid.signVolume_eq,Grid.extend_integral] at h
  exact h

theorem quarter_primes (hyp : PrimitiveEstimate) :
    AllDensities quarterRule (Real.pi / 4) ∧ PowerSaving quarterRule ∧
      EulerExponent quarterRule (Real.pi / 4) := by
  rw [← quarter_value]
  exact ordinary_rule hyp quarterRule

end PrimePeriods

#print axioms PrimePeriods.cube_iff_rule
#print axioms PrimePeriods.cube_enumeration
#print axioms PrimePeriods.cube_complete
#print axioms PrimePeriods.cube_classification
#print axioms PrimePeriods.prime_complete
#print axioms PrimePeriods.cube_transcendental
#print axioms PrimePeriods.prime_transcendental
#print axioms PrimePeriods.quarter_value
#print axioms PrimePeriods.quarter_primes
