module

public import TopComb.ConfigurationProducts.Comparison
public import TopComb.ConfigurationRestriction.AllDimensions
public import TopComb.Cohomology.ModTwo.HomologyPairing
public import TopComb.WreathSquare.AdditiveInjective

/-!
# The structural map of the little cubes operad in mod-2 homology

For `d ≥ 2` the map
`μ : (C_d(2^m)/𝔖 × C_d(2^m)/𝔖) ×_{ℤ/2} C_d(2) → C_d(2^{m+1})/𝔖`
induced by the structural map of the little cubes operad is injective in mod-2 cohomology
(`pull_structureMap_injective`) and surjective in mod-2 homology
(`pushHomology_structureMap_surjective`). The second statement is Theorem 4.8 of
P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of
configuration spaces mod 2* (2021), arXiv:2004.12350.

In the text Theorem 4.8 is proved with the homology of free `C_d`-spaces, and Theorem 4.1 follows
from it. Here the order is reversed: the map `ρ_{m+1}` of the Ptolemaic epicycles factors up to
homotopy through `μ`, and it is injective in cohomology by Theorem 4.1. Over the field `𝔽₂` a map is
surjective in homology if and only if it is injective in cohomology.
-/

@[expose] public section

noncomputable section

open Topology
open TopComb.Height TopComb.ConfigurationRestriction
open TopComb.Postnikov (pull pull_comp pull_id pull_homotopic)
open TopComb.Geometry (UnorderedEuclidean)
open scoped ContinuousMap

namespace TopComb.ConfigurationProducts

/-- A homotopy equivalence induces surjective maps in cohomology. -/
theorem pull_homotopyEquiv_surjective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (i : ℕ) : Function.Surjective (pull e.toFun R i) := fun x ↦
  ⟨pull e.invFun R i x, by rw [← pull_comp, pull_homotopic e.left_inv, pull_id]⟩

/-- A homotopy equivalence induces injective maps in cohomology. -/
theorem pull_homotopyEquiv_injective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (i : ℕ) : Function.Injective (pull e.toFun R i) := fun x y h ↦ by
  have h1 := congrArg (pull e.invFun R i) h
  rwa [← pull_comp, ← pull_comp, pull_homotopic e.right_inv, pull_id, pull_id] at h1

theorem pull_comp_injective {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : C(Y, Z)} {f : C(X, Y)} {i : ℕ}
    (hg : Function.Injective (pull g R i)) (hf : Function.Injective (pull f R i)) :
    Function.Injective (pull (g.comp f) R i) := fun x y h ↦ by
  rw [pull_comp, pull_comp] at h
  exact hg (hf h)

variable {k : ℕ}

/-- The map `[{pᵢ}, {qⱼ}, s] ↦ {s + σ(pᵢ)/2} ∪ {-s + σ(qⱼ)/2}` to the configurations of `2^{m+1}`
points in `ℝ^d` is injective in mod-2 cohomology, for `d = k + 1 ≥ 2`. -/
theorem pull_doubleMap_injective (hk : 1 ≤ k) (m i : ℕ) :
    Function.Injective (pull (doubleMap k m) R i) := by
  have h0 : (0 : ℝ) < 1 / 4 := by norm_num
  have h1 : (1 / 4 : ℝ) < 1 / 3 := by norm_num
  intro x y h
  refine pull_orbitSphereEpicycles_injective hk h0 h1 (m + 1) i ?_
  rw [pull_homotopic (orbitSphereEpicycles_homotopic k h0 h1 m)]
  change pull ((doubleMap k m).comp (WreathSquare.map (orbitSphereEpicycles k h0 h1 m))) R i x =
    pull ((doubleMap k m).comp (WreathSquare.map (orbitSphereEpicycles k h0 h1 m))) R i y
  rw [pull_comp, pull_comp, h]

/-- **The structural map of the little cubes operad is injective in mod-2 cohomology**, for
`d = k + 1 ≥ 2`. -/
theorem pull_structureMap_injective (hk : 1 ≤ k) (m i : ℕ) :
    Function.Injective (pull (structureMap (Fin (k + 1)) m) R i) := by
  intro x y h
  obtain ⟨x, rfl⟩ := pull_homotopyEquiv_surjective (unorderedCubesEquiv (k + 1) (2 ^ (m + 1))) i x
  obtain ⟨y, rfl⟩ := pull_homotopyEquiv_surjective (unorderedCubesEquiv (k + 1) (2 ^ (m + 1))) i y
  refine congrArg _ (pull_doubleMap_injective hk m i ?_)
  rw [← pull_homotopic homotopic_doubleMap, pull_comp, pull_comp, pull_comp, pull_comp, h]

/-- **Theorem 4.8 of arXiv:2004.12350.** For `d = k + 1 ≥ 2` the map
`(C_d(2^m)/𝔖 × C_d(2^m)/𝔖) ×_{ℤ/2} C_d(2) → C_d(2^{m+1})/𝔖` induced by the structural map of the
little cubes operad is surjective in mod-2 homology. -/
theorem pushHomology_structureMap_surjective (hk : 1 ≤ k) (m i : ℕ) :
    Function.Surjective (pushHomology (structureMap (Fin (k + 1)) m) i) :=
  (surjective_pushHomology_iff_injective_pull _ i).2 (pull_structureMap_injective hk m i)

variable {ε : ℝ}

/-- **Lemma 4.7 of arXiv:2004.12350**, the induction step with the map `ρ_m` as an assumption: if
`ρ_m` and the structural map `μ` are injective in mod-2 cohomology, then `ρ_{m+1}` is injective in
mod-2 cohomology. This does not use Theorem 4.1. -/
theorem pull_orbitSphereEpicycles_injective_of_structureMap (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ)
    (hρ : ∀ i, Function.Injective (pull (orbitSphereEpicycles k h0 h1 m) R i))
    (hμ : ∀ i, Function.Injective (pull (structureMap (Fin (k + 1)) m) R i)) (i : ℕ) :
    Function.Injective (pull (orbitSphereEpicycles k h0 h1 (m + 1)) R i) := by
  have h2 := pull_comp_injective (g := (unorderedCubesEquiv (k + 1) (2 ^ (m + 1))).toFun)
    (f := structureMap (Fin (k + 1)) m) (pull_homotopyEquiv_injective _ i) (hμ i)
  have h3 := pull_comp_injective (f := (cubeSquareEquiv k m).invFun) h2
    (pull_homotopyEquiv_injective (cubeSquareEquiv k m).symm i)
  have h4 := pull_comp_injective (f := WreathSquare.map (orbitSphereEpicycles k h0 h1 m)) h3
    (WreathSquare.pull_map_injective (WreathTower.finite_cohomology k m) _ hρ k i)
  intro x y h
  rw [pull_homotopic (orbitSphereEpicycles_homotopic_structureMap k m h0 h1)] at h
  exact h4 h

end TopComb.ConfigurationProducts
