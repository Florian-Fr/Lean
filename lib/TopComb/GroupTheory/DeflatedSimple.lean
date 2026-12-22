module

public import TopComb.GroupTheory.RepresentationDimensions
public import TauCeti.RepresentationTheory.Irreducible

/-!
# Descending a simple representation to a quotient

A simple representation trivial on a normal subgroup descends to a simple representation of
the quotient, with the same fixed dimensions on subgroup images. Taking the full kernel
gives a faithful representation.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open CategoryTheory TauCeti
open scoped Classical

variable {k : Type*} [Field k] [CharZero k] {G : Type*} [Group G] [Fintype G]

/-- Descend a simple representation through a subgroup of its kernel, preserving all
fixed dimensions. -/
theorem exists_deflated_simple (V : FDRep k G) [Simple V] (N : Subgroup G) [N.Normal]
    (hN : N ≤ V.ρ.ker) :
    ∃ W : FDRep k (G ⧸ N), Simple W ∧ (V.ρ.ker = N → Function.Injective W.ρ) ∧
      ∀ H : Subgroup G, dim k G (SplitK0.of V) H =
        dim k (G ⧸ N) (SplitK0.of W) (H.map (QuotientGroup.mk' N)) := by
  let ρ : Representation k (G ⧸ N) V.V := QuotientGroup.lift N V.ρ hN
  have he (g : G) : ρ (QuotientGroup.mk' N g) = V.ρ g := QuotientGroup.lift_mk' N hN g
  refine ⟨FDRep.of ρ, ?_, ?_, ?_⟩
  · apply (FDRep.simple_iff_isIrreducible _).mpr
    rw [FDRep.of_ρ']
    have hirr : Representation.IsIrreducible V.ρ :=
      (FDRep.simple_iff_isIrreducible V).mp inferInstance
    have : Nontrivial V.V := hirr.nontrivial
    apply IsSimpleOrder.mk
    intro S
    let T : Subrepresentation V.ρ := ⟨S.toSubmodule, fun g v hv => by
      rw [← he]
      exact S.apply_mem_toSubmodule _ hv⟩
    rcases eq_bot_or_eq_top T with h | h
    · have e := congrArg Subrepresentation.toSubmodule h
      rw [Subrepresentation.toSubmodule_bot] at e
      exact Or.inl (Subrepresentation.ext e)
    · have e := congrArg Subrepresentation.toSubmodule h
      rw [Subrepresentation.toSubmodule_top] at e
      exact Or.inr (Subrepresentation.ext e)
  · intro hk
    rw [FDRep.of_ρ']
    intro a b hab
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N b
    rw [he, he] at hab
    apply Eq.symm
    exact QuotientGroup.eq.mpr (hk ▸ (V.ρ.eq_iff.mp hab))
  · intro H
    rw [dim_of, dim_of, FDRep.of_ρ']
    have hfix : Representation.invariants (V.ρ.comp H.subtype) =
        Representation.invariants (ρ.comp (H.map (QuotientGroup.mk' N)).subtype) := by
      ext v
      rw [Representation.mem_invariants, Representation.mem_invariants]
      constructor
      · rintro h ⟨y, hy⟩
        obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
        change ρ (QuotientGroup.mk' N x) v = v
        rw [he]
        exact h ⟨x, hx⟩
      · rintro h ⟨x, hx⟩
        change V.ρ x v = v
        rw [← he]
        exact h ⟨_, Subgroup.mem_map.mpr ⟨x, hx, rfl⟩⟩
    rw [hfix]

end TopComb.BorelSmith
