module

public import TopComb.PL.Coboundary

@[expose] public section

/-!
# Equivariance for permutation subgroups

Maps and twisted integer cochains equivariant for a subgroup of the permutation group,
as used in the cyclic obstruction of Lemma 4.3 of arXiv:1806.02484.
-/

namespace TopComb

/-- A continuous map between invariant sets, equivariant for a permutation subgroup. -/
def IsSubgroupMap {r : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (G : Subgroup (Equiv.Perm (Fin r)))
    (actE : Equiv.Perm (Fin r) → E → E) (actF : Equiv.Perm (Fin r) → F → F)
    (X : Set E) (Y : Set F) (f : E → F) : Prop :=
  ContinuousOn f X ∧ Set.MapsTo f X Y ∧
    ∀ π ∈ G, ∀ x ∈ X, f (actE π x) = actF π (f x)

/-- The orientation-twisted action on cochains, restricted to a permutation subgroup. -/
def IsEquivariantSubgroup {r N : ℕ} (G : Subgroup (Equiv.Perm (Fin r)))
    (d : ℕ) (c : Cochain r N) : Prop :=
  ∀ π ∈ G, ∀ τ, c (tupAct π τ) = twist d π τ * c τ

/-- Vanishing of an obstruction through a cochain equivariant for a permutation subgroup. -/
def IsEqCoboundarySubgroup {r N : ℕ} (G : Subgroup (Equiv.Perm (Fin r)))
    (K : Cx N) (dd : Fin r → ℕ) (d m : ℕ) (φ : Cochain r N) : Prop :=
  ∃ c : Cochain r N, IsCochain K dd m c ∧ IsEquivariantSubgroup G d c ∧
    φ = cobdry K dd c

end TopComb
