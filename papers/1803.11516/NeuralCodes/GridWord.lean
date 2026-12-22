module

public import NeuralCodes.TileSyntax

/-!
# Writing tableau formulas block by block

All variables at a cell occupy consecutive numbers. The output uses a block of ones
terminated by a zero for each number, including the initial variable count.
-/

@[expose] public section

noncomputable section

namespace NeuralCodes.Cook

/-- One unary block including its terminator. -/
def block (n : ℕ) := List.replicate n true ++ [false]

/-- The index corresponding to a tag, without a proof that the coordinates are in range. -/
def address {B : Type} [Fintype B] (s i j : ℕ) (b : B) : ℕ :=
  (i * s + j) * Fintype.card B + (Fintype.equivFin B b).val

/-- The three blocks of a clause. -/
def clauseBits {V : Type} (f : V → ℕ) (C : Clause V) : List Bool :=
  let lit := fun k => block (2 * f (C k).1 + (C k).2.toNat)
  lit 0 ++ lit 1 ++ lit 2

variable {T : Type} [Fintype T]

/-- Clauses for a single site. -/
def siteBits (R : System T) (w : List Bool) (s i j : ℕ) :=
  (siteCNF R (decide (i = 0)) (decide (i + 1 = s))
    (decide (j = 0)) (decide (j + 1 = s)) w[j]?).flatMap (clauseBits (address s i j))

/-- Clauses for two adjacent sites. -/
def pairBits (r : T → T → Prop) (s i j k l : ℕ) :=
  (pairCNF r).flatMap (clauseBits fun p =>
    if p.1 then address s k l p.2 else address s i j p.2)

/-- The binary output in row order. -/
def gridBits (R : System T) (w : List Bool) (s : ℕ) :=
  block (s * s * Fintype.card (Tag T)) ++
    (List.range s).flatMap fun i => (List.range s).flatMap fun j =>
      siteBits R w s i j ++ (List.range s).flatMap fun k =>
        (if j + 1 = k then pairBits R.horiz s i j i k else []) ++
        (if i + 1 = k then pairBits R.vert s i j k j else [])

end NeuralCodes.Cook
