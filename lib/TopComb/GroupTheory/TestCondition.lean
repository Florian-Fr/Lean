module

public import TopComb.GroupTheory.DimensionTest

/-!
# Constraints on a detecting pair

The size of a dimension drop can depend on the irreducible representation.
We carry a condition P on the size and the two subgroups through the
induction. For odd p it suffices to prescribe the drop. For p = 2 we
retain the divisibility that the pair imposes on Borel–Smith functions.
-/

@[expose] public section

namespace TopComb.BorelSmith

open TauCeti Subgroup CategoryTheory

variable {k : Type*} [Field k] [CharZero k] {G : Type*} [Group G] [Fintype G]

/-- A detecting pair with positive drop d, subject to P. -/
def TestWith (p : ℕ) (V : FDRep k G) (P : ℕ → Subgroup G → Subgroup G → Prop) : Prop :=
  ∃ (d : ℕ) (H K : Subgroup G), 0 < d ∧ P d H K ∧ V.ρ.ker ≤ H ∧ H ≤ K ∧ H.relIndex K = p ∧
    (∀ z ∈ center G, z ^ p = 1 → z ∈ K) ∧
    table V H - table V K = d ∧
    ∀ (U : FDRep k G) [Simple U], table U H ≠ table U K → table U = table V

/-- The scalar q is one for real representations and two for the underlying
real dimension of a complex representation. -/
def DividesDrop (q d : ℕ) (H K : Subgroup G) : Prop :=
  ∀ f : Subgroup G → ℤ, IsBorelSmith f → (∀ J, (q : ℤ) ∣ f J) →
    (q : ℤ) * d ∣ f H - f K

theorem testWith_of_one {p q : ℕ} {V : FDRep k G} (ht : HasTest p 1 V) :
    TestWith p V (DividesDrop q) := by
  obtain ⟨H, K, h⟩ := ht
  refine ⟨1, H, K, by decide, ?_, h⟩
  intro f _ hf
  simpa using dvd_sub (hf H) (hf K)

end TopComb.BorelSmith
