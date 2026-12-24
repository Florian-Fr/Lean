module

public import TopComb.CW.SubcomplexCover
public import TopComb.Connectivity.GlueConnGE
public import TopComb.Connectivity.GlueReverse

@[expose] public section

/-!
# Gluing connectivity along two subcomplexes of a CW complex

Let `A` and `B` be subcomplexes of a (relative) CW complex, with union `A ⊔ B` and intersection
`A ⊓ B`.

* `TopComb.connGE_sup`: if `A` and `B` are `k`-connected and `A ⊓ B` is `(k - 1)`-connected, then
  `A ⊔ B` is `k`-connected.
* `TopComb.connGE_left_of_sup`, `TopComb.connGE_right_of_sup`: if `A ⊔ B` and `A ⊓ B` are
  `k`-connected, so are `A` and `B`.
* `TopComb.connGE_of_union_eq_univ`, `TopComb.connGE_left_of_union_eq_univ`: the same statements for
  subcomplexes `A`, `B` of a CW complex `X` with `A ∪ B = X`.

Connectivity is expressed by `TopComb.ConnGE`, for an integer `k`; `ConnGE X (-1)` means that `X`
is nonempty, and the condition is empty for `k ≤ -2`. No finiteness of the complexes is assumed.

The proofs apply the gluing lemmas for open covers (`TopComb.isConnBelow_of_isOpen_cover`,
`TopComb.isConnBelow_of_isOpen_cover_left`) to the open radial neighbourhoods of the subcomplexes,
which are homotopy equivalent to them. See A. Björner, *Topological methods*, Handbook of
Combinatorics (1995), Lemma 10.3, for the first statement.
-/

noncomputable section

open Set Topology TopologicalSpace
open scoped ContinuousMap
open Topology.RelCWComplex Topology.RelCWComplex.Subcomplex

namespace TopComb

variable {X : Type} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- The part of `N(A)` in the neighbourhood of a larger subcomplex is homotopy equivalent to `A`. -/
private theorem nonempty_equiv {A E : Subcomplex C} (h : A ≤ E) :
    Nonempty (((↑) ⁻¹' A.radialNeighborhood : Set E.radialNeighborhood) ≃ₕ A) :=
  ⟨(IsEmbedding.subtypeVal.homeomorphOfSubsetRange
      ((radialNeighborhood_mono h).trans Subtype.range_coe.ge)).toHomotopyEquiv.trans
    (radialNeighborhoodEquiv A).symm⟩

private theorem isOpen_preimage (A E : Subcomplex C) :
    IsOpen ((↑) ⁻¹' A.radialNeighborhood : Set E.radialNeighborhood) :=
  A.isOpen_preimage_val_radialNeighborhood.preimage
    (continuous_inclusion E.radialNeighborhood_subset_complex)

private theorem preimage_union_eq_univ (A B : Subcomplex C) :
    ((↑) ⁻¹' A.radialNeighborhood ∪ (↑) ⁻¹' B.radialNeighborhood :
      Set (A ⊔ B).radialNeighborhood) = univ :=
  eq_univ_of_forall fun x => (radialNeighborhood_sup A B).subset x.2

private theorem nonempty_equiv_inter (A B : Subcomplex C) :
    Nonempty (((↑) ⁻¹' A.radialNeighborhood ∩ (↑) ⁻¹' B.radialNeighborhood :
      Set (A ⊔ B).radialNeighborhood) ≃ₕ (A ⊓ B : Subcomplex C)) := by
  rw [← preimage_inter, ← radialNeighborhood_inf]
  exact nonempty_equiv (inf_le_left.trans le_sup_left)

/-- **Gluing connectivity along subcomplexes.** If the subcomplexes `A` and `B` of a CW complex are
`k`-connected and `A ⊓ B` is `(k - 1)`-connected, then `A ⊔ B` is `k`-connected. -/
theorem connGE_sup {A B : Subcomplex C} {k : ℤ} (hA : ConnGE A k) (hB : ConnGE B k)
    (hAB : ConnGE (A ⊓ B : Subcomplex C) (k - 1)) : ConnGE (A ⊔ B : Subcomplex C) k := by
  rcases lt_or_ge k 0 with hk | hk
  · rcases (by omega : k ≤ -2 ∨ k = -1) with hk | rfl
    · exact connGE_of_le_neg_two hk
    · obtain ⟨a, ha⟩ := connGE_neg_one_iff.1 hA
      exact connGE_neg_one_iff.2 ⟨a, (le_sup_left : A ≤ A ⊔ B) ha⟩
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    obtain ⟨eA⟩ := nonempty_equiv (le_sup_left : A ≤ A ⊔ B)
    obtain ⟨eB⟩ := nonempty_equiv (le_sup_right : B ≤ A ⊔ B)
    obtain ⟨eI⟩ := nonempty_equiv_inter A B
    exact (connGE_of_isOpen_cover (isOpen_preimage A (A ⊔ B)) (isOpen_preimage B (A ⊔ B))
      (preimage_union_eq_univ A B) (hA.of_homotopyEquiv eA) (hB.of_homotopyEquiv eB)
      (hAB.of_homotopyEquiv eI)).of_homotopyEquiv (radialNeighborhoodEquiv (A ⊔ B))

/-- **Removing a piece.** If the union `A ⊔ B` and the intersection `A ⊓ B` of two subcomplexes of a
CW complex are `k`-connected, then `A` is `k`-connected. -/
theorem connGE_left_of_sup {A B : Subcomplex C} {k : ℤ} (h : ConnGE (A ⊔ B : Subcomplex C) k)
    (hAB : ConnGE (A ⊓ B : Subcomplex C) k) : ConnGE A k := by
  rcases le_or_gt k (-2) with hk | hk
  · exact connGE_of_le_neg_two hk
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k + 1)
    obtain rfl : k = (n : ℤ) - 1 := by omega
    obtain ⟨eA⟩ := nonempty_equiv (le_sup_left : A ≤ A ⊔ B)
    obtain ⟨eI⟩ := nonempty_equiv_inter A B
    refine ConnGE.of_homotopyEquiv eA.symm (connGE_sub_one_iff.2 ?_)
    exact isConnBelow_of_isOpen_cover_left (isOpen_preimage A (A ⊔ B)) (isOpen_preimage B (A ⊔ B))
      (preimage_union_eq_univ A B)
      (connGE_sub_one_iff.1 (h.of_homotopyEquiv (radialNeighborhoodEquiv (A ⊔ B)).symm))
      (connGE_sub_one_iff.1 (hAB.of_homotopyEquiv eI))

/-- If the union `A ⊔ B` and the intersection `A ⊓ B` of two subcomplexes of a CW complex are
`k`-connected, then `B` is `k`-connected. -/
theorem connGE_right_of_sup {A B : Subcomplex C} {k : ℤ} (h : ConnGE (A ⊔ B : Subcomplex C) k)
    (hAB : ConnGE (A ⊓ B : Subcomplex C) k) : ConnGE B k := by
  rw [sup_comm] at h
  rw [inf_comm] at hAB
  exact connGE_left_of_sup h hAB

section Univ

variable {D : Set X} [RelCWComplex (univ : Set X) D] {A B : Subcomplex (univ : Set X)}

omit [T2Space X] in
private theorem connGE_sup_iff (h : (A : Set X) ∪ B = univ) {k : ℤ} :
    ConnGE (A ⊔ B : Subcomplex (univ : Set X)) k ↔ ConnGE X k :=
  connGE_congr ((Homeomorph.setCongr ((coe_sup A B).trans h)).trans
    (Homeomorph.Set.univ X)).toHomotopyEquiv

omit [T2Space X] in
private theorem connGE_inf_iff {k : ℤ} :
    ConnGE (A ⊓ B : Subcomplex (univ : Set X)) k ↔ ConnGE ((A : Set X) ∩ B : Set X) k :=
  connGE_congr (Homeomorph.setCongr (coe_inf A B)).toHomotopyEquiv

/-- If a CW complex `X` is the union of `k`-connected subcomplexes `A` and `B` with
`(k - 1)`-connected intersection, then `X` is `k`-connected. -/
theorem connGE_of_union_eq_univ (h : (A : Set X) ∪ B = univ) {k : ℤ} (hA : ConnGE A k)
    (hB : ConnGE B k) (hAB : ConnGE ((A : Set X) ∩ B : Set X) (k - 1)) : ConnGE X k :=
  (connGE_sup_iff h).1 (connGE_sup hA hB (connGE_inf_iff.2 hAB))

/-- If a `k`-connected CW complex `X` is the union of subcomplexes `A` and `B` with `k`-connected
intersection, then `A` is `k`-connected. -/
theorem connGE_left_of_union_eq_univ (h : (A : Set X) ∪ B = univ) {k : ℤ} (hX : ConnGE X k)
    (hAB : ConnGE ((A : Set X) ∩ B : Set X) k) : ConnGE A k :=
  connGE_left_of_sup ((connGE_sup_iff h).2 hX) (connGE_inf_iff.2 hAB)

end Univ

end TopComb
