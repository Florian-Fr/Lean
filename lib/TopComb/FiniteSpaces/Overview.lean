module

public import TopComb.FiniteSpaces.Examples
public import TopComb.FiniteSpaces.FiniteTopology
public import TopComb.FiniteSpaces.VertexTransitive

/-!
# Finite topological spaces and collapses

This module collects the results on finite topological spaces and their relation to simplicial
complexes.

**Finite spaces and posets.** Finite `T₀` spaces are the same as finite posets. The open sets are
the lower sets (`Topology.IsLowerSet X`), so the smallest open set that contains `x` is `Set.Iic x`.

* The order of a finite `T₀` space: `TopComb.FiniteSpaces.specializationOrder`. The continuous maps
  are the monotone maps (`Topology.IsLowerSet.monotone_iff_continuous`), and homeomorphisms are
  order isomorphisms (`TopComb.FiniteSpaces.nonempty_homeomorph_iff_orderIso`).
* Two maps from a finite space are homotopic if and only if there is a finite sequence of maps, each
  comparable to the next (`TopComb.FiniteSpaces.homotopic_iff_fence`).

**Beat points and cores** (R. E. Stong). A point `x` of `S` is a *beat point*
(`TopComb.FiniteSpaces.IsBeatPoint S x`) if the elements of `S` below `x` have a maximum, or those
above `x` have a minimum.

* The removal of a beat point is a strong deformation retraction
  (`TopComb.FiniteSpaces.IsBeatPoint.deformsOnto`).
* A map from a space without beat points to itself that is homotopic to the identity is the identity
  (`TopComb.FiniteSpaces.eq_id_of_homotopic`).
* Every finite space has a core, and two finite `T₀` spaces are homotopy equivalent if and only if
  their cores are isomorphic (`TopComb.FiniteSpaces.nonempty_homotopyEquiv_iff_orderIso_core`). For
  finite spaces that need not be `T₀` see `TopComb.FiniteSpaces.exists_isMinimalFinite` and
  `TopComb.FiniteSpaces.IsMinimalFinite.exists_homeomorph`.
* A contractible finite `T₀` space has a point that is fixed by all homeomorphisms
  (`TopComb.FiniteSpaces.exists_forall_homeomorph_apply_eq`).

**McCord's theorem.** The map from the realization of the order complex `K(X)` to `X` that sends a
point to the least element of its support is a weak homotopy equivalence
(`TopComb.FiniteSpaces.isWeakHomotopyEquivalence_mccordMap`).

**Weak points and simple homotopy types** (J. A. Barmak and E. G. Minian). A point of `S` is a *weak
point* (`TopComb.FiniteSpaces.IsWeakPoint S x`) if the elements below it, or those above it, form a
contractible space.

* `TopComb.FiniteSpaces.WeakCollapsesTo.collapsesTo`: `X ↘ Y` implies `K(X) ↘ K(Y)`.
* `TopComb.FiniteSpaces.weakCollapsesTo_faces_of_collapsesTo`: `K ↘ L` implies `𝒳(K) ↘ 𝒳(L)`, where
  `𝒳(K)` is the poset of faces.
* `TopComb.FiniteSpaces.simplyEquivalent_iff_sameSimpleHomotopyType` and
  `TopComb.FiniteSpaces.sameSimpleHomotopyType_iff_simplyEquivalent_face`: simple homotopy types of
  finite spaces and of finite complexes correspond to each other.

**Strong homotopy types.**

* `TopComb.FiniteSpaces.sameStrongHomotopyType_iff_homotopyEquiv_face`: two finite complexes `K` and
  `L`, `K` nonempty, have the same strong homotopy type if and only if `𝒳(K)` and `𝒳(L)` are
  homotopy equivalent.
* `TopComb.FiniteSpaces.contractibleSpace_iff_isStronglyCollapsible`: `X` is contractible if and
  only if `K(X)` is strongly collapsible.
* `TopComb.FiniteSpaces.isStronglyCollapsible_barycentricSubdivision_iff`: `K` is strongly
  collapsible if and only if its barycentric subdivision is.

**Vertex-transitive complexes** are multiples of their cores
(`TopComb.FiniteSpaces.exists_ncard_fiber_eq`, `TopComb.FiniteSpaces.isIrreducible_map_mk`), and are
simplices if they are strongly collapsible
(`TopComb.FiniteSpaces.univ_mem_of_isStronglyCollapsible`).

**Homotopically trivial spaces that are not contractible**: the Wallet with 11 points
(`TopComb.FiniteSpaces.not_contractibleSpace_wallet`), and the spaces of faces of the dunce hat and
of Bing's house (`TopComb.FiniteSpaces.face_dunceHat`, `TopComb.FiniteSpaces.face_bingsHouse`).

## Example

`TopComb.FiniteSpaces.PseudoCircle` is the space with four points `0, 1 < 2, 3`, whose order complex
is a cycle with four edges. It has no beat points, so it is not contractible, and every space of its
homotopy type has at least four points.

## References

* R. E. Stong, *Finite topological spaces*, Trans. Amer. Math. Soc. 123 (1966), 325–340.
* M. C. McCord, *Singular homology groups and homotopy groups of finite topological spaces*,
  Duke Math. J. 33 (1966), 465–474.
* J. A. Barmak and E. G. Minian, *Simple homotopy types and finite spaces*, arXiv:math/0611158.
* J. A. Barmak and E. G. Minian, *Strong homotopy types, nerves and collapses*, arXiv:0907.2954.
-/

@[expose] public section

open Set
open scoped ContinuousMap

namespace TopComb.FiniteSpaces

/-- **The pseudocircle**, the poset with the elements `0, 1 < 2, 3`. -/
def PseudoCircle : Type := Fin 4

namespace PseudoCircle

instance : DecidableEq PseudoCircle := inferInstanceAs (DecidableEq (Fin 4))

instance : Fintype PseudoCircle := inferInstanceAs (Fintype (Fin 4))

instance : PartialOrder PseudoCircle where
  le x y := x = y ∨ (x.val < 2 ∧ 2 ≤ y.val)
  le_refl _ := Or.inl rfl
  le_trans x y z h h' := by
    rcases h with rfl | h
    · exact h'
    · rcases h' with rfl | h'
      · exact Or.inr h
      · exact Or.inr ⟨h.1, h'.2⟩
  le_antisymm x y h h' := by
    rcases h with rfl | h
    · rfl
    · rcases h' with rfl | h'
      · rfl
      · omega

instance : DecidableLE PseudoCircle :=
  inferInstanceAs (∀ x y : Fin 4, Decidable (x = y ∨ (x.val < 2 ∧ 2 ≤ y.val)))

instance : DecidableLT PseudoCircle := decidableLTOfDecidableLE

/-- The pseudocircle as a finite `T₀` space: the open sets are the lower sets. -/
instance : TopologicalSpace PseudoCircle := Topology.lowerSet PseudoCircle

instance : Topology.IsLowerSet PseudoCircle := ⟨rfl⟩

/-- **Example.** The pseudocircle has no beat points. -/
theorem not_isBeatPoint (x : PseudoCircle) : ¬ IsBeatPoint univ x := by
  have h : ∀ x : PseudoCircle, ¬ IsBeatPointIn Finset.univ x := by decide
  rw [← Finset.coe_univ, ← isBeatPointIn_iff]
  exact h x

/-- **Example.** Every finite `T₀` space of the homotopy type of the pseudocircle has at least four
points. -/
theorem four_le_natCard {Y : Type*} [PartialOrder Y] [TopologicalSpace Y] [Topology.IsLowerSet Y]
    [Finite Y] (e : PseudoCircle ≃ₕ Y) : 4 ≤ Nat.card Y := by
  have h : Nat.card PseudoCircle = 4 := Nat.card_eq_fintype_card.trans rfl
  exact h ▸ natCard_le_of_homotopyEquiv not_isBeatPoint e

/-- **Example.** The pseudocircle is not contractible. -/
theorem not_contractibleSpace : ¬ ContractibleSpace PseudoCircle := by
  intro hc
  have h : ContractibleSpace (univ : Set PseudoCircle) :=
    (Homeomorph.Set.univ _).contractibleSpace
  obtain ⟨x, hx⟩ := exists_isBeatPoint_of_contractibleSpace (toFinite univ) h
    ⟨(0 : Fin 4), mem_univ _, (1 : Fin 4), mem_univ _, (by decide : (0 : Fin 4) ≠ 1)⟩
  exact not_isBeatPoint x hx

/-- **Example.** The only map from the pseudocircle to itself that is homotopic to the identity is
the identity. -/
theorem eq_id_of_homotopic_id {f : C(PseudoCircle, PseudoCircle)}
    (h : f.Homotopic (ContinuousMap.id _)) : f = ContinuousMap.id _ :=
  eq_id_of_homotopic not_isBeatPoint h

end PseudoCircle

end TopComb.FiniteSpaces
