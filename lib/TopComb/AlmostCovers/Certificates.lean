module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Interpolation on a square and a cube

The coefficient of order `(i,j,k)` in the expansion of a monomial at a vertex
is the product of three binomial terms. The two lists give integer relations
among these coefficients, checked on all monomials of the indicated degrees.
-/

namespace TopComb.AlmostCovers

/-- Coefficient of `t^i` in `(x+t)^a`. -/
def bin (x : ℕ) : ℕ → ℕ → ℤ
  | 0, i => if i = 0 then 1 else 0
  | a + 1, i => x * bin x a i + if i = 0 then 0 else bin x a (i - 1)

/-- An integer weight, a point and a multi-index for a Taylor coefficient. -/
structure Probe where
  /-- Integer coefficient. -/
  w : ℤ
  /-- First coordinate of the vertex. -/
  x : ℕ
  /-- Second coordinate of the vertex. -/
  y : ℕ
  /-- Third coordinate of the vertex. -/
  z : ℕ
  /-- Order in the first variable. -/
  i : ℕ
  /-- Order in the second variable. -/
  j : ℕ
  /-- Order in the third variable. -/
  k : ℕ

/-- The combination of Taylor coefficients for the monomial with exponents `a,b,c`. -/
def moment (L : List Probe) (a b c : ℕ) : ℤ :=
  (L.map fun p => p.w * (bin p.x a p.i * bin p.y b p.j * bin p.z c p.k)).sum

/-- Probe of the constant coefficient at zero with the indicated weight. -/
def origin (w : ℤ) : Probe := ⟨w, 0, 0, 0, 0, 0, 0⟩

/-- Predicate for using a coefficient of order below `K` at a nonzero binary point. -/
def usable (K z : ℕ) (p : Probe) : Prop :=
  p.x ≤ 1 ∧ p.y ≤ 1 ∧ p.z ≤ z ∧ 0 < p.x + p.y + p.z ∧ p.i + p.j + p.k < K

instance (K z : ℕ) (p : Probe) : Decidable (usable K z p) := by unfold usable; infer_instance

/-- An interpolation formula determining the value at zero from lower order
coefficients at the other vertices. -/
structure Formula (K D z : ℕ) where
  /-- Integer coefficient. -/
  w : ℤ
  ne : w ≠ 0
  /-- Weighted probes at vertices other than the origin. -/
  tail : List Probe
  valid : ∀ p ∈ tail, usable K z p
  zero : ∀ a b c : ℕ, a + b + c ≤ D → moment (origin w :: tail) a b c = 0

/-- Coefficients away from the origin for multiplicity 3. -/
def terms3 : List Probe := [
  ⟨-1, 0, 1, 0, 0, 0, 0⟩,
  ⟨5, 1, 0, 0, 0, 0, 0⟩,
  ⟨-5, 1, 1, 0, 0, 0, 0⟩,
  ⟨1, 0, 1, 0, 0, 1, 0⟩,
  ⟨3, 1, 0, 0, 0, 1, 0⟩,
  ⟨2, 1, 1, 0, 0, 1, 0⟩,
  ⟨-2, 1, 0, 0, 1, 0, 0⟩,
  ⟨2, 1, 1, 0, 1, 0, 0⟩,
  ⟨-1, 0, 1, 0, 0, 2, 0⟩,
  ⟨1, 1, 0, 0, 0, 2, 0⟩,
  ⟨-1, 1, 0, 0, 1, 1, 0⟩,
  ⟨-1, 1, 1, 0, 1, 1, 0⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma test3 : ∀ a : Fin 5, ∀ b : Fin (5 - a.val), ∀ c : Fin (5 - a.val - b.val),
    moment (origin 1 :: terms3) a.val b.val c.val = 0 := by
  decide +kernel

/-- Interpolation through degree 4 from multiplicity 3 data. -/
def formula3 : Formula 3 4 0 where
  w := 1
  ne := by decide
  tail := terms3
  valid := by decide
  zero a b c h := test3 ⟨a, by omega⟩ ⟨b, by simp; omega⟩ ⟨c, by simp; omega⟩

/-- Coefficients away from the origin for multiplicity 4. -/
def terms4 : List Probe := [
  ⟨-2, 0, 0, 1, 0, 0, 0⟩,
  ⟨-2, 0, 1, 0, 0, 0, 0⟩,
  ⟨2, 0, 1, 1, 0, 0, 0⟩,
  ⟨-6, 1, 0, 0, 0, 0, 0⟩,
  ⟨6, 1, 0, 1, 0, 0, 0⟩,
  ⟨6, 1, 1, 0, 0, 0, 0⟩,
  ⟨-6, 1, 1, 1, 0, 0, 0⟩,
  ⟨2, 0, 0, 1, 0, 0, 1⟩,
  ⟨-2, 0, 1, 1, 0, 0, 1⟩,
  ⟨-2, 1, 0, 0, 0, 0, 1⟩,
  ⟨-4, 1, 0, 1, 0, 0, 1⟩,
  ⟨2, 1, 1, 0, 0, 0, 1⟩,
  ⟨4, 1, 1, 1, 0, 0, 1⟩,
  ⟨-8, 0, 1, 0, 0, 1, 0⟩,
  ⟨8, 0, 1, 1, 0, 1, 0⟩,
  ⟨-12, 1, 0, 0, 0, 1, 0⟩,
  ⟨12, 1, 0, 1, 0, 1, 0⟩,
  ⟨-4, 1, 1, 0, 0, 1, 0⟩,
  ⟨4, 1, 1, 1, 0, 1, 0⟩,
  ⟨4, 1, 0, 0, 1, 0, 0⟩,
  ⟨-4, 1, 0, 1, 1, 0, 0⟩,
  ⟨-4, 1, 1, 0, 1, 0, 0⟩,
  ⟨4, 1, 1, 1, 1, 0, 0⟩,
  ⟨-2, 0, 0, 1, 0, 0, 2⟩,
  ⟨2, 0, 1, 1, 0, 0, 2⟩,
  ⟨2, 1, 0, 0, 0, 0, 2⟩,
  ⟨-2, 1, 1, 0, 0, 0, 2⟩,
  ⟨-4, 0, 1, 0, 0, 1, 1⟩,
  ⟨-4, 0, 1, 1, 0, 1, 1⟩,
  ⟨-6, 1, 0, 0, 0, 1, 1⟩,
  ⟨-6, 1, 0, 1, 0, 1, 1⟩,
  ⟨-2, 1, 1, 0, 0, 1, 1⟩,
  ⟨-2, 1, 1, 1, 0, 1, 1⟩,
  ⟨2, 0, 1, 0, 0, 2, 0⟩,
  ⟨-2, 0, 1, 1, 0, 2, 0⟩,
  ⟨-2, 1, 0, 0, 0, 2, 0⟩,
  ⟨2, 1, 0, 1, 0, 2, 0⟩,
  ⟨2, 1, 0, 0, 1, 0, 1⟩,
  ⟨2, 1, 0, 1, 1, 0, 1⟩,
  ⟨-2, 1, 1, 0, 1, 0, 1⟩,
  ⟨-2, 1, 1, 1, 1, 0, 1⟩,
  ⟨2, 1, 0, 0, 1, 1, 0⟩,
  ⟨-2, 1, 0, 1, 1, 1, 0⟩,
  ⟨2, 1, 1, 0, 1, 1, 0⟩,
  ⟨-2, 1, 1, 1, 1, 1, 0⟩,
  ⟨1, 0, 0, 1, 0, 0, 3⟩,
  ⟨-1, 0, 1, 1, 0, 0, 3⟩,
  ⟨1, 1, 0, 0, 0, 0, 3⟩,
  ⟨-1, 1, 1, 0, 0, 0, 3⟩,
  ⟨-1, 0, 1, 0, 0, 1, 2⟩,
  ⟨1, 0, 1, 1, 0, 1, 2⟩,
  ⟨-1, 1, 0, 0, 0, 1, 2⟩,
  ⟨1, 1, 0, 1, 0, 1, 2⟩,
  ⟨1, 0, 1, 0, 0, 2, 1⟩,
  ⟨1, 0, 1, 1, 0, 2, 1⟩,
  ⟨-1, 1, 0, 0, 0, 2, 1⟩,
  ⟨-1, 1, 0, 1, 0, 2, 1⟩,
  ⟨1, 1, 0, 0, 1, 1, 1⟩,
  ⟨1, 1, 0, 1, 1, 1, 1⟩,
  ⟨1, 1, 1, 0, 1, 1, 1⟩,
  ⟨1, 1, 1, 1, 1, 1, 1⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma test4 : ∀ a : Fin 8, ∀ b : Fin (8 - a.val), ∀ c : Fin (8 - a.val - b.val),
    moment (origin 2 :: terms4) a.val b.val c.val = 0 := by
  decide +kernel

/-- Interpolation through degree 7 from multiplicity 4 data. -/
def formula4 : Formula 4 7 1 where
  w := 2
  ne := by decide
  tail := terms4
  valid := by decide
  zero a b c h := test4 ⟨a, by omega⟩ ⟨b, by simp; omega⟩ ⟨c, by simp; omega⟩

end TopComb.AlmostCovers
