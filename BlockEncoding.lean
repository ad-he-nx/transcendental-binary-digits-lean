module

public import AxisTests
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Rat.Encodable

@[expose] public section

/-!
# Effective codes for the tests

Encode the recursive polynomial and Boolean syntax first. For a block, the
dimension comes first in a dependent pair. Both coordinate indices and the
gate must decode at that dimension for the result to be a block.
-/

set_option autoImplicit false

namespace PrimePeriods

/-!
### Coding the syntax

The construction below makes the encodings of the two inductive types
explicit. It follows the constructor numbering and tree coding in Mathlib's
Tactic/DeriveEncodable.lean (Kyle Miller, 2024, Apache 2.0). The pairing
and decoding definitions are adapted here with public names.
-/

namespace SyntaxCode

/-- A natural number or an ordered pair of syntax trees. -/
inductive Tree where
  | nat (n : ℕ)
  | cons (a b : Tree)

/-- Number a leaf with tag zero and a branch with the left code plus one. -/
def Tree.code : Tree → ℕ
  | .nat n => Nat.pair 0 n
  | .cons a b => Nat.pair (a.code + 1) b.code

lemma smaller {n : ℕ} (h : n.unpair.1 ≠ 0) : n.unpair.2 < n := by
  obtain ⟨⟨a, b⟩, rfl⟩ := Nat.pairEquiv.surjective n
  simp only [Nat.pairEquiv_apply, Function.uncurry_apply_pair, Nat.unpair_pair] at *
  unfold Nat.pair
  have := Nat.le_mul_self a
  have := Nat.le_mul_self b
  split <;> lia

/-- Invert the pairing, recursing on strictly smaller codes. -/
def Tree.read (n : ℕ) : Tree :=
  let p := n.unpair
  if h : p.1 = 0 then .nat p.2 else
    have : p.1 ≤ n := Nat.unpair_left_le n
    have := Nat.unpair_lt (by lia : 1 ≤ n)
    have := smaller h
    .cons (read (p.1 - 1)) (read p.2)

instance : Encodable Tree := Encodable.ofLeftInverse Tree.code Tree.read (by
  intro t
  induction t with
  | nat n => unfold Tree.code Tree.read; simp
  | cons a b ha hb => unfold Tree.code Tree.read; simp [ha, hb])

variable {d : ℕ}

/-- Constructor tags 0 to 4 code constants, coordinates, t, sums and products. -/
def polyTree : Poly d → Tree
  | .const z => .cons (.nat 0) (.cons (.nat (Encodable.encode z)) (.nat 0))
  | .coord j => .cons (.nat 1) (.cons (.nat (Encodable.encode j)) (.nat 0))
  | .last => .cons (.nat 2) (.nat 0)
  | .add a b => .cons (.nat 3) (.cons (polyTree a) (.cons (polyTree b) (.nat 0)))
  | .mul a b => .cons (.nat 4) (.cons (polyTree a) (.cons (polyTree b) (.nat 0)))

/-- Reject malformed constructor trees and out-of-range indices. -/
def readPoly : Tree → Option (Poly d)
  | .cons (.nat 0) (.cons (.nat z) (.nat 0)) => .const <$> Encodable.decode z
  | .cons (.nat 1) (.cons (.nat j) (.nat 0)) => .coord <$> Encodable.decode j
  | .cons (.nat 2) (.nat 0) => some .last
  | .cons (.nat 3) (.cons a (.cons b (.nat 0))) => .add <$> readPoly a <*> readPoly b
  | .cons (.nat 4) (.cons a (.cons b (.nat 0))) => .mul <$> readPoly a <*> readPoly b
  | _ => none

instance : Encodable (Poly d) := Encodable.ofLeftInjection polyTree readPoly (by
  intro p
  induction p <;> simp only [polyTree, readPoly, Encodable.encodek, *] <;> rfl)

/-- Tags 0, 1 and 2 code positivity, negation and conjunction. -/
def testTree : Test d → Tree
  | .pos p => .cons (.nat 0) (.cons (.nat (Encodable.encode p)) (.nat 0))
  | .neg t => .cons (.nat 1) (.cons (testTree t) (.nat 0))
  | .both t u => .cons (.nat 2) (.cons (testTree t) (.cons (testTree u) (.nat 0)))

/-- Decode a Boolean formula in the prescribed dimension. -/
def readTest : Tree → Option (Test d)
  | .cons (.nat 0) (.cons (.nat p) (.nat 0)) => .pos <$> Encodable.decode p
  | .cons (.nat 1) (.cons t (.nat 0)) => .neg <$> readTest t
  | .cons (.nat 2) (.cons t (.cons u (.nat 0))) => .both <$> readTest t <*> readTest u
  | _ => none

instance : Encodable (Test d) := Encodable.ofLeftInjection testTree readTest (by
  intro t
  induction t <;> simp [testTree, readTest, Encodable.encodek, *])

end SyntaxCode

namespace UP

abbrev BlockData :=
  Σ d : ℕ, ((Test d × ℚ) × (ℕ × ℕ)) × ((ℕ × Fin d) × (Fin d × Bool))

def Block.pack (b : Block) : BlockData :=
  ⟨b.d, ((b.gate, b.c), (b.m, b.H)), ((b.B, b.ray), (b.angle, b.sine))⟩

def Block.unpack : BlockData → Block
  | ⟨d, ((gate, c), (m, H)), ((B, ray), (angle, sine))⟩ =>
    ⟨d, gate, c, m, H, B, ray, angle, sine⟩

instance : Encodable Block :=
  Encodable.ofLeftInverse Block.pack Block.unpack (by intro b; cases b; rfl)

theorem Block.decode_encode (b : Block) :
    Encodable.decode (Encodable.encode b) = some b := Encodable.encodek b

end UP
end PrimePeriods

#print axioms PrimePeriods.UP.Block.decode_encode
