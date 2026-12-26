module

public import TopComb.FlatTori.ImmersedTori
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

/-!
# Flat tori in spaces of nonpositive curvature: overview

**Commuting isometries.** Let `X` be a complete CAT(0) space.

* `minDisplacementSet g`: the set of the points where the displacement of the isometry `g` is
  minimal; `inter_minDisplacementSet_nonempty`: commuting isometries that attain their minimal
  displacements attain them at a common point.
* `exists_prod_of_commute`: for finitely many commuting isometries the common set is isometric to a
  product `ℝᵐ × Y`, on which the isometries are translations of the factor `ℝᵐ`.

**Abelian groups of isometries.**

* `exists_prod_of_commGroup`: the same for a finitely generated abelian group.
* `exists_prod_isZLattice`: the **flat torus theorem**. If the group acts freely with orbits that
  are uniformly discrete, then `m` is the rank of the group, and the translations form a lattice.
* `exists_flat_of_isMulCommutative`: the same for the abelian subgroups of a group that acts freely,
  properly and cocompactly on a proper CAT(0) space; `fg_of_isMulCommutative`,
  `nonempty_mulEquiv_of_isMulCommutative`: these subgroups are isomorphic to `ℤᵏ`.

**Locally isometric maps** (`IsLocalIsometricEmbedding`).

* `IsLocalIsometricEmbedding.injective_fundamentalGroup_map`: such a map between complete length
  spaces of nonpositive curvature is injective on fundamental groups.

**Compact spaces.** Let `X` be a compact length space of nonpositive curvature.

* `nonempty_mulEquiv_of_isMulCommutative_fundamentalGroup`: every abelian subgroup of the
  fundamental group is isomorphic to `ℤᵏ` for some `k`.
* `exists_immersed_flatTorus`: every abelian subgroup of rank `k` comes from a map of a flat torus
  of dimension `k` to `X` that preserves distances on small balls and is injective on fundamental
  groups.
* `exists_immersed_flatTorus_of_commute`: commuting elements that lie in no common cyclic subgroup
  come from a flat torus of dimension two.

**Example** at the end: `exists_immersed_flatTorus_of_homeomorph_torus`, length metrics of
nonpositive curvature on the torus.
-/

@[expose] public section

open TauCeti Metric Module TopComb.LengthSpaces
open scoped IsMulCommutative

namespace TopComb.FlatTori

/-- **Metrics of nonpositive curvature on the torus**: if a length space `X` of nonpositive
curvature with finite distances is homeomorphic to the torus, then there are a lattice `L` in `ℝ²`
and a map from the flat torus `ℝ² / L` to `X` that preserves the distances in small balls and is an
isomorphism of the fundamental groups. -/
theorem exists_immersed_flatTorus_of_homeomorph_torus {X : Type*} [MetricSpace X] [IsLengthSpace X]
    {κ : ℝ} (hκ : κ ≤ 0) [CurvatureLE κ X] (e : X ≃ₜ Circle × Circle) :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (φ : C(EuclideanSpace ℝ (Fin 2) ⧸ L.toAddSubgroup, X)),
      (∃ r > 0, ∀ t, ∀ a ∈ ball t r, ∀ b ∈ ball t r, dist (φ a) (φ b) = dist a b) ∧
      Function.Bijective (FundamentalGroup.map φ 0) := by
  have := e.symm.compactSpace
  -- the fundamental group is `ℤ²`
  let x : X := e.symm (1, 1)
  let E : FundamentalGroup X x ≃* Multiplicative ℤ × Multiplicative ℤ :=
    (FundamentalGroup.homeomorphMulEquivOfEq e (e.apply_symm_apply (1, 1))).trans
      ((FundamentalGroup.prodMulEquiv 1 1).trans
        ((Circle.fundamentalGroupMulEquiv 1).prodCongr (Circle.fundamentalGroupMulEquiv 1)))
  have hc : IsMulCommutative (⊤ : Subgroup (FundamentalGroup X x)) :=
    ⟨⟨fun a b => Subtype.ext (E.injective (by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, mul_comm]))⟩⟩
  have hk : finrank ℤ (Additive (⊤ : Subgroup (FundamentalGroup X x))) = 2 := by
    let E' : Additive (⊤ : Subgroup (FundamentalGroup X x)) ≃+ ℤ × ℤ :=
      { toFun := fun a => ((E a.toMul.1).1.toAdd, (E a.toMul.1).2.toAdd)
        invFun := fun p => .ofMul ⟨E.symm (.ofAdd p.1, .ofAdd p.2), trivial⟩
        left_inv := fun a => Additive.toMul.injective (Subtype.ext (E.symm_apply_apply _))
        right_inv := fun p => by simp
        map_add' := fun a b => by simp }
    rw [E'.toIntLinearEquiv.finrank_eq, finrank_prod, finrank_self]
  obtain ⟨L, h1, h2, φ, ⟨r, hr, h3, -⟩, h4, χ, h5⟩ := by
    have h := exists_immersed_flatTorus hκ (⊤ : Subgroup (FundamentalGroup X x))
    rwa [hk] at h
  refine ⟨L, h1, h2, φ, ⟨r, hr, h3⟩, h4, MonoidHom.range_eq_top.1 (h5.trans ?_)⟩
  exact Subgroup.map_top_of_surjective _ (MulEquiv.surjective _)

end TopComb.FlatTori
