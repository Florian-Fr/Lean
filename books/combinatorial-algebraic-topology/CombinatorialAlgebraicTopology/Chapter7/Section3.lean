module

public import TopComb.CW.AttachHomotopy
public import TopComb.Homotopy.ConeCollapse
public import TauCeti.Topology.Homotopy.Extension.NDRPair

/-!
# Chapter 7, Section 3: facts that involve cofibrations

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 7.3, pp. 105–107.

An NDR-pair `(X, A)` is given by `TauCeti.NDRPair A`: a function `u : X ⟶ I` with zero set `A` and a
homotopy as in Definition 7.4. The space `Cone(i)` of the inclusion `i : A ⟶ X` is
`TopComb.coneOnSubspace A`. The quotient `X/A` is given by a quotient map `p : X ⟶ Z` whose only
nontrivial fibre is `A`.

For Corollary 7.12 a CW complex is a Hausdorff space with a structure `CWComplex (Set.univ : Set X)`
of Mathlib. The characteristic maps `map n j` are defined on the unit ball of the sup norm of
`Fin n → ℝ`; the attaching map is the restriction to the unit sphere. The skeleton
`skeletonLT univ n` is the union of the cells of dimension less than `n`.
-/

@[expose] public section

open Set Metric Topology Topology.RelCWComplex TauCeti TopComb CategoryTheory
open scoped ContinuousMap unitInterval

universe u v

namespace CombinatorialAlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {A : Set X} {Z : Type v} [TopologicalSpace Z]

/-- **Corollary 7.9** (p. 106). If `(X, A)` is an NDR-pair and `A` is nonempty, then the quotient
map `q : Cone(i) ⟶ X/A`, which is the projection `p` on `X` and collapses the cone to a point, is a
homotopy equivalence. -/
theorem corollary_7_9 (N : NDRPair A) (p : C(X, Z)) (hpq : IsQuotientMap p)
    (hp : ∀ x y, p x = p y ↔ x = y ∨ x ∈ A ∧ y ∈ A) (a₀ : A) :
    ∃ q : coneOnSubspace A ≃ₕ Z, (∀ x, q (MappingCone.mkBase _ x) = p x) ∧
      ∀ z ∈ closedCone A, q z = p a₀ := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_coneCollapse p hp a₀ N.isClosed
    N.hasHomotopyExtensionProperty hpq
  have he' : ∀ z, e z = coneCollapse p hp a₀ z := DFunLike.congr_fun he
  exact ⟨e, fun x => (he' _).trans (coneCollapse_mkBase p hp a₀ x),
    fun z hz => (he' _).trans (coneCollapse_of_mem p hp a₀ hz)⟩

/-- **Corollary 7.12** (p. 107), one stage of the construction. Let `Z` and `Z'` be homotopy
equivalent spaces with a homotopy equivalence `f`. Attach a family of `n`-cells to `Z` along `a`,
and a family with the same index set to `Z'` along maps `a'` that are homotopic to `f ∘ a`. Then `f`
extends to a homotopy equivalence of the resulting spaces. For `Z = Z'` and `f` the identity, the
attaching maps are replaced by homotopic maps. -/
theorem corollary_7_12_stage {ι : Type u} {n : ℕ} {Z Z' P P' : TopCat.{u}}
    {a : TopCat.of (Σ _ : ι, TopCat.diskBoundary.{u} n) ⟶ Z}
    {j : TopCat.of (Σ _ : ι, TopCat.disk.{u} n) ⟶ P} {k : Z ⟶ P}
    {a' : TopCat.of (Σ _ : ι, TopCat.diskBoundary.{u} n) ⟶ Z'}
    {j' : TopCat.of (Σ _ : ι, TopCat.disk.{u} n) ⟶ P'} {k' : Z' ⟶ P'}
    (h : IsPushout (sumBoundaryInclusion ι n) a j k)
    (h' : IsPushout (sumBoundaryInclusion ι n) a' j' k') (f : Z ≃ₕ Z')
    (ha : (f.toFun.comp a.hom).Homotopic a'.hom) :
    ∃ E : P ≃ₕ P', ∀ z, E (k z) = k' (f z) :=
  exists_homotopyEquiv_attachDisks h h' f ha

/-- **Corollary 7.12** (p. 107), with the map **(7.2)**. Let `X` and `Y` be CW complexes with a
bijection `e` between their cells, and let `ϕ : X ⟶ Y` be a continuous map with the following
property. For every `n`-cell `j` of `X` the attaching map of `e j` is homotopic to the image under
`ϕ` of the attaching map of `j`, by a homotopy `H j` in the `(n - 1)`-skeleton of `Y`, and on the
cell `j` the map `ϕ` is given by `ϕ(λ v) = 2 λ v` for `λ ≤ 1/2` and `ϕ(λ v) = H(v, 2 λ - 1)` for `λ
≥ 1/2`, where `v` is a unit vector; the second case is written with `s = 2 λ - 1`. Then `ϕ` is a
homotopy equivalence. The complexes may be infinite and of infinite dimension. -/
theorem corollary_7_12 {X Y : Type u} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [T2Space Y] [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)]
    (e : ∀ n, cell (univ : Set X) n ≃ cell (univ : Set Y) n) (ϕ : C(X, Y))
    (H : ∀ n, cell (univ : Set X) n → C(I × sphere (0 : Fin n → ℝ) 1, Y))
    (h₀ : ∀ (n : ℕ) j v, H n j (0, v) = map n (e n j) v)
    (hH : ∀ (n : ℕ) j p, H n j p ∈ (skeletonLT (univ : Set Y) (n : ℕ∞) : Set Y))
    (hϕ : ∀ (n : ℕ) j (x : Fin n → ℝ), ‖x‖ ≤ 1 / 2 →
      ϕ (map n j x) = map n (e n j) ((2 : ℝ) • x))
    (hϕ' : ∀ (n : ℕ) j (s : I) (v : sphere (0 : Fin n → ℝ) 1),
      ϕ (map n j (((1 + (s : ℝ)) / 2) • (v : Fin n → ℝ))) = H n j (s, v)) :
    ∃ E : X ≃ₕ Y, E.toFun = ϕ :=
  exists_homotopyEquiv_of_attachingMap_homotopy e ϕ
    ⟨(Homeomorph.empty (X := (∅ : Set X)) (Y := (∅ : Set Y))).toHomotopyEquiv, fun x => x.2.elim⟩
    H h₀ hH hϕ hϕ'

end CombinatorialAlgebraicTopology
