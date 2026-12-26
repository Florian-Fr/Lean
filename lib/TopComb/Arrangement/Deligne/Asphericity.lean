module

public import TauCeti.AlgebraicTopology.EilenbergMacLane.HomotopyEquiv
public import TopComb.Arrangement.Deligne.Contractible

/-!
# Deligne's theorem: complements of complexified simplicial arrangements are aspherical

Let `l` be a finite simplicial arrangement of hyperplanes in a real vector space of finite
dimension. P. Deligne proved that the complement of the complexified hyperplanes is a space of type
`K(π, 1)`. The group `π` is the vertex group of the groupoid of galleries: the group of the
morphisms from a region `C` to itself in the groupoid that arises from the category of positive
galleries by inverting all morphisms.

The complement is homotopy equivalent to the order complex of the Salvetti poset. The functor from
the Salvetti poset to the groupoid of galleries defines a covering with the vertex group as deck
transformation group, and the total space of the covering is contractible.

## Main results

* `AffineArrangement.IsSimplicial.isEilenbergMacLaneSpaceOne`: **Deligne's theorem** for the
  complement in `V × V`, where `(x, y)` stands for `x + i y`;
* `AffineArrangement.IsSimplicial.isEilenbergMacLaneSpaceOne_complexify`: the theorem for the
  complement of the complexified hyperplanes in `ℂ ^ κ`;
* `AffineArrangement.IsSimplicial.isAspherical_complexify`: the complement is path connected and all
  its homotopy groups in the dimensions `n ≥ 2` vanish;
* `AffineArrangement.IsSimplicial.nonempty_fundamentalGroup_mulEquiv`: the fundamental group is the
  vertex group of the groupoid of galleries.

## References

* P. Deligne, *Les immeubles des groupes de tresses généralisés*, Invent. Math. 17 (1972), 273–302.
* M. Salvetti, *Topology of the complement of real hyperplanes in ℂ^N*, Invent. Math. 88 (1987),
  603–618.
* L. Paris, *Universal cover of Salvetti's complex and topology of simplicial arrangements of
  hyperplanes*, Trans. Amer. Math. Soc. 340 (1993), 149–178.
-/

@[expose] public section

open Set CategoryTheory TauCeti TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap Topology.Homotopy

namespace TopComb.AffineArrangement

open Gallery

variable {ι : Type*} [Finite ι]

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : ι → V →ₗ[ℝ] ℝ}

/-- Two regions are connected in the groupoid of galleries. -/
theorem nonempty_gal_hom (C : Region l) (Y : Gal (Region l)) : Nonempty (gpt C ⟶ Y) :=
  ⟨gmk (geod C (show Positive (Region l) from Y.as.as).as)⟩

variable [FiniteDimensional ℝ V]

/-- The order complex of the Salvetti poset of a simplicial arrangement is a space of type
`K(π, 1)`. -/
theorem IsSimplicial.isEilenbergMacLaneSpaceOne_salvettiPoset (h : IsSimplicial l) (C : Region l)
    (z : (orderComplex (SalvettiPoset (centralForms l))).Realization) :
    IsEilenbergMacLaneSpaceOne (gpt C ⟶ gpt C)
      (orderComplex (SalvettiPoset (centralForms l))).Realization z :=
  isEilenbergMacLaneSpaceOne_of_contractible_arrowPoset (nonempty_gal_hom C)
    (h.contractibleSpace_arrowPoset C) z

/-- **Deligne's theorem.** Let `l` be a finite simplicial arrangement of hyperplanes in a real
vector space of finite dimension. The complement of the complexified hyperplanes is an
Eilenberg–Mac Lane space of type `K(π, 1)`, where `π` is the vertex group at a region `C` of the
groupoid of galleries of the arrangement. -/
theorem IsSimplicial.isEilenbergMacLaneSpaceOne (h : IsSimplicial l) (C : Region l)
    (z : complexComplement (centralForms l)) :
    IsEilenbergMacLaneSpaceOne (gpt C ⟶ gpt C) (complexComplement (centralForms l)) z := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_salvettiPoset (centralForms l)
  exact (h.isEilenbergMacLaneSpaceOne_salvettiPoset C (e.invFun z)).of_homotopyEquiv e z

omit [FiniteDimensional ℝ V] in
/-- An arrangement whose complexified complement is not empty has a region. -/
theorem nonempty_region (z : complexComplement (centralForms l)) : Nonempty (Region l) := by
  obtain ⟨y, hy⟩ := exists_signVector_eq_comp (centralForms l) z.1.1 z.1.2
  refine ⟨⟨faceOf (centralForms l) y, fun i h0 => ?_⟩⟩
  have h1 : signVector (centralForms l) y i = 0 := h0
  rw [hy, SignVector.comp_eq_zero_iff] at h1
  rcases z.2 i with h2 | h2
  · exact h2 (sign_eq_zero_iff.1 h1.1)
  · exact h2 (sign_eq_zero_iff.1 h1.2)

/-- **Deligne's theorem**: the complement of the complexification of a finite simplicial arrangement
is path connected and its homotopy groups in the dimensions `n ≥ 2` vanish. -/
theorem IsSimplicial.isAspherical (h : IsSimplicial l) (z : complexComplement (centralForms l)) :
    IsAspherical (complexComplement (centralForms l)) z :=
  let ⟨C⟩ := nonempty_region z
  (h.isEilenbergMacLaneSpaceOne C z).isAspherical

end

/-! ### Arrangements in `ℂ ^ κ` -/

section

variable {κ : Type*} [Fintype κ] {l : ι → (κ → ℝ) →ₗ[ℝ] ℝ}

/-- **Deligne's theorem in `ℂ ^ κ`.** For a finite simplicial arrangement of the hyperplanes
`ker (l i)` in `ℝ ^ κ`, the complement of the complexified hyperplanes in `ℂ ^ κ` is an
Eilenberg–Mac Lane space of type `K(π, 1)`, where `π` is the vertex group at a region `C` of the
groupoid of galleries. -/
theorem IsSimplicial.isEilenbergMacLaneSpaceOne_complexify (h : IsSimplicial l) (C : Region l)
    (z : arrangementComplement fun i => complexify (LinearMap.ker (l i))) :
    IsEilenbergMacLaneSpaceOne (gpt C ⟶ gpt C)
      (arrangementComplement fun i => complexify (LinearMap.ker (l i))) z := by
  obtain ⟨e⟩ := nonempty_homeomorph_complexComplement l
  exact (h.isEilenbergMacLaneSpaceOne C (e z)).of_homotopyEquiv e.symm.toHomotopyEquiv z

/-- **Deligne's theorem in `ℂ ^ κ`**: the complement of the complexification of a finite simplicial
arrangement is path connected and its homotopy groups in the dimensions `n ≥ 2` vanish. -/
theorem IsSimplicial.isAspherical_complexify (h : IsSimplicial l)
    (z : arrangementComplement fun i => complexify (LinearMap.ker (l i))) :
    IsAspherical (arrangementComplement fun i => complexify (LinearMap.ker (l i))) z := by
  obtain ⟨e⟩ := nonempty_homeomorph_complexComplement l
  obtain ⟨C⟩ := nonempty_region (e z)
  exact (h.isEilenbergMacLaneSpaceOne_complexify C z).isAspherical

/-- **The fundamental group** of the complement of the complexification of a finite simplicial
arrangement is the vertex group of the groupoid of galleries. -/
theorem IsSimplicial.nonempty_fundamentalGroup_mulEquiv (h : IsSimplicial l) (C : Region l)
    (z : arrangementComplement fun i => complexify (LinearMap.ker (l i))) :
    Nonempty (FundamentalGroup (arrangementComplement fun i =>
      complexify (LinearMap.ker (l i))) z ≃* (gpt C ⟶ gpt C)) :=
  (h.isEilenbergMacLaneSpaceOne_complexify C z).nonempty_fundamentalGroupMulEquiv

end

end TopComb.AffineArrangement
