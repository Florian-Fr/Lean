module

public import TopComb.TransformationGroups.KnotManifoldPairs
public import TopComb.Cech.TopDegreeComponents
public import TopComb.Cech.ProductFiberZero
public import TopComb.Cech.UnitSpheres
public import TopComb.Cech.SphereHalves

/-!
# Complements of open cells in compact manifolds and in cells

Tools for the cohomology of the `O(n)`-spaces of Section V.11 of G. E. Bredon, *Introduction to
Compact Transformation Groups* (Academic Press, 1972). All spaces are compact Hausdorff, and `M` is
a module of coefficients over a commutative ring.

* `Cech.compactCohomologyEquiv`: `Ȟⁱ(X, X - U; M)` for an open set `U` is the group of the
  one-point compactification used for cells, so `Ȟⁱ(X, X - U; M) = M` for `i = n` and `0` otherwise
  if `U` is an open `n`-cell (`Cech.cellCohomologyEquiv`, `Cech.subsingleton_cohomology_cell`).
* `Cech.isAcyclicPair_compl_cell`: if `Y` is a connected `n`-manifold with the cohomology of the
  `n`-sphere, `U` is an open `n`-cell of `Y` and `y ∉ U`, then `(Y - U, y)` is acyclic.
* `Cech.isAcyclicPair_nestedCells`: if `X - B` is an open `n`-cell and `V` is an open set of `X`
  such that `V - B` is an open `n`-cell, then `(X - V, B - V)` is acyclic.
* `Cech.subsingleton_cohomology_of_compl_cell`, `Cech.cohomologyEquivOfComplCell`: if `U` is an
  open `n`-cell of `X`, `n ≥ 1`, `y ∉ U`, and `(X - U, y)` is acyclic, then `X` has the cohomology
  of the `n`-sphere.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits Topology

namespace TopComb.Cech

universe u v

variable {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

section Cell

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- **The groups of `(X, X - U)`** for an open subset `U` of a compact space `X`:
`Ȟⁱ(X⁺, X⁺ - U; M) ≅ Ȟⁱ(X, X - U; M)`. -/
def compactCohomologyEquiv {U : Set X} (hU : IsOpen U) (i : ℕ) :
    compactCohomology X U M i ≃ₗ[R] cohomology PUnit.{1} X Uᶜ M i :=
  LinearEquiv.ofBijective _ (bijective_cohomologyMap_coe_onePointCompl M i hU)

/-- **The top group of a cell**: `Ȟⁿ(X, X - U; M) ≅ M` for an open `n`-cell `U`. -/
def cellCohomologyEquiv {n : ℕ} {U : Set X} (hU : IsOpenCell n U) :
    cohomology PUnit.{1} X Uᶜ M n ≃ₗ[R] M :=
  (compactCohomologyEquiv M hU.isOpen n).symm.trans (cellEquiv M hU)

/-- `Ȟⁱ(X, X - U; M) = 0` for an open `n`-cell `U` and `i ≠ n`. -/
theorem subsingleton_cohomology_cell {n : ℕ} {U : Set X} (hU : IsOpenCell n U) {i : ℕ}
    (hi : i ≠ n) : Subsingleton (cohomology PUnit.{1} X Uᶜ M i) :=
  have := subsingleton_compactCohomology M hU hi
  (compactCohomologyEquiv M hU.isOpen i).symm.toEquiv.subsingleton

/-- **Nested cells** in a compact space: `Ȟⁱ(X, X - C; M) → Ȟⁱ(X, X - U; M)` is bijective for open
`n`-cells `C ⊆ U`. -/
theorem bijective_restrictMap_nestedCells {n : ℕ} {C U : Set X} (hC : IsOpenCell n C)
    (hU : IsOpenCell n U) (h : C ⊆ U) (i : ℕ) :
    Function.Bijective (restrictMap M i (compl_subset_compl.2 h)).hom := by
  by_cases hi : i = n
  · subst hi
    have hb := (compactCohomologyEquiv M hU.isOpen i).bijective.comp
      (bijective_extendMap_of_isOpenCell M hC hU h)
    refine (Function.Bijective.of_comp_iff _
      (compactCohomologyEquiv M hC.isOpen i).bijective).1 ?_
    convert hb using 1
    funext x
    exact (restrictMap_cohomologyMap_apply M i OnePoint.continuous_coe _ _
      ((compl_subset_compl.2 h).trans (coe_preimage_onePointCompl C).ge) x).trans
        (cohomologyMap_restrictMap_apply M i OnePoint.continuous_coe _ _ _ x).symm
  · have := subsingleton_cohomology_cell M hC hi
    have := subsingleton_cohomology_cell M hU hi
    exact ⟨Function.injective_of_subsingleton _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

variable {M}

/-- **Complements of nested cells**: if `X - B` is an open `n`-cell and `V` is an open set such that
`V - B` is an open `n`-cell, then `(X - V, B - V)` is acyclic. -/
theorem isAcyclicPair_nestedCells {n : ℕ} {B V : Set X} (hB : IsClosed B) (hBc : IsOpenCell n Bᶜ)
    (hV : IsOpen V) (hVB : IsOpenCell n (V \ B)) :
    IsAcyclicPair M (Vᶜ : Set X) (Subtype.val ⁻¹' B) := by
  obtain ⟨E, rfl⟩ : ∃ E, B = Eᶜ := ⟨Bᶜ, (compl_compl B).symm⟩
  rw [compl_compl] at hBc
  have hBO : Eᶜ ⊆ (V \ Eᶜ)ᶜ := fun x hx h => h.2 hx
  have hO : IsClosed (V \ Eᶜ)ᶜ := hVB.isOpen.isClosed_compl
  have h₁ : IsAcyclicPair M ((V \ Eᶜ)ᶜ : Set X) (Subtype.val ⁻¹' Eᶜ) := by
    refine isAcyclicPair_of_bijective hBO hO fun i => ?_
    exact bijective_restrictMap_nestedCells M hVB hBc (fun x hx => not_not.1 hx.2) i
  have : CompactSpace ((V \ Eᶜ)ᶜ : Set X) := isCompact_iff_compactSpace.1 hO.isCompact
  let ι : (Vᶜ : Set X) → ((V \ Eᶜ)ᶜ : Set X) := fun x => ⟨x.1, fun h => x.2 h.1⟩
  have hι : IsClosedEmbedding ι := by
    have : CompactSpace (Vᶜ : Set X) := isCompact_iff_compactSpace.1 hV.isClosed_compl.isCompact
    exact Continuous.isClosedEmbedding (by fun_prop)
      fun x y h => Subtype.ext (congrArg (fun z => z.1) h)
  intro i
  have := h₁ i
  refine (bijective_cohomologyMap_of_isClosedEmbedding M i hι
    (hB.preimage continuous_subtype_val) ?_ rfl).2.subsingleton
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : x.1 ∈ V
  · exact Or.inr (not_not.1 fun hxB => x.2 ⟨hx, hxB⟩)
  · exact Or.inl ⟨⟨x.1, hx⟩, rfl⟩

variable (M) in
/-- **The cohomology of `X` in positive degrees** is that relative to a point. -/
def pointedCohomologyEquiv (y : X) {i : ℕ} (hi : i ≠ 0) :
    cohomology PUnit.{1} X {y} M i ≃ₗ[R] cohomology PUnit.{1} X ∅ M i :=
  LinearEquiv.ofBijective (restrictMap M i (empty_subset {y})).hom (by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    exact bijective_restrictMap_singleton M y i)

/-- **The complement of a cell in a cohomology sphere**: let `Y` be a connected `n`-manifold,
`n ≥ 1`, with `Ȟⁱ(Y; M) = 0` for `i ≠ 0, n` and `Ȟⁿ(Y; M) ≅ M`. For an open `n`-cell `U` and a point
`y ∉ U`, the pair `(Y - U, y)` is acyclic. -/
theorem isAcyclicPair_compl_cell [IsNoetherian R M] [SecondCountableTopology X]
    [PreconnectedSpace X] {n : ℕ} (hX : IsLocallyEuclidean n X) (hn : n ≠ 0)
    (h₀ : ∀ i, i ≠ 0 → i ≠ n → Subsingleton (cohomology PUnit.{1} X ∅ M i))
    (e : cohomology PUnit.{1} X ∅ M n ≃ₗ[R] M) {U : Set X} (hU : IsOpenCell n U) {y : X}
    (hy : y ∉ U) : IsAcyclicPair M (Uᶜ : Set X) (Subtype.val ⁻¹' {y}) := by
  have hyU : ({y} : Set X) ⊆ Uᶜ := singleton_subset_iff.2 hy
  refine isAcyclicPair_of_bijective hyU hU.isOpen.isClosed_compl fun i => ?_
  by_cases hi : i = n
  · subst hi
    have hs : Function.Surjective (restrictMap M i (empty_subset Uᶜ)).hom := fun x => by
      refine (exact_closedPair₁ Uᶜ M i hU.isOpen.isClosed_compl x).1 ?_
      rw [cohomologyRestriction_eq_zero_of_ne_univ M hX hU.isOpen.isClosed_compl]
      · rfl
      · obtain ⟨u, hu⟩ := hU.nonempty
        exact fun h => (h ▸ mem_univ u : u ∈ Uᶜ) hu
    have hs' : Function.Surjective (restrictMap M i hyU).hom := fun x => by
      obtain ⟨z, hz⟩ := hs (pointedCohomologyEquiv M y hn x)
      refine ⟨z, (pointedCohomologyEquiv M y hn).injective (Eq.trans ?_ hz)⟩
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (restrictMap_comp M i (empty_subset {y}) hyU (empty_subset _))) z
    refine ⟨?_, hs'⟩
    let f : M →ₗ[R] M := ((((pointedCohomologyEquiv M y hn).trans e).toLinearMap ∘ₗ
      (restrictMap M i hyU).hom) ∘ₗ (cellCohomologyEquiv M hU).symm.toLinearMap)
    have hf : Function.Injective f := IsNoetherian.injective_of_surjective_endomorphism f
      ((((pointedCohomologyEquiv M y hn).trans e).surjective.comp hs').comp
        (cellCohomologyEquiv M hU).symm.surjective)
    intro a b hab
    refine (cellCohomologyEquiv M hU).injective (hf ?_)
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hab]
  · have := subsingleton_cohomology_cell M hU hi
    have : Subsingleton (cohomology PUnit.{1} X {y} M i) := by
      by_cases hi0 : i = 0
      · subst hi0
        exact subsingleton_cohomology_zero_of_preconnected (singleton_nonempty y) M
      · have := h₀ i hi0 hi
        exact (pointedCohomologyEquiv M y hi0).toEquiv.subsingleton
    exact ⟨Function.injective_of_subsingleton _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

section Converse

variable {n : ℕ} {U : Set X} (hU : IsOpenCell n U) {y : X} (hy : y ∉ U)
  (h : IsAcyclicPair M (Uᶜ : Set X) (Subtype.val ⁻¹' {y}))

include hU hy h

/-- **Attaching a cell to an acyclic space**, degrees `i ≠ n` relative to a point. -/
theorem subsingleton_pointedCohomology_of_compl_cell {i : ℕ} (hi : i ≠ n) :
    Subsingleton (cohomology PUnit.{1} X {y} M i) :=
  have := subsingleton_cohomology_cell M hU hi
  (bijective_restrictMap (singleton_subset_iff.2 hy) hU.isOpen.isClosed_compl
    h i).2.subsingleton

/-- **Attaching a cell to an acyclic space**: `Ȟⁱ(X; M) = 0` for `i ≠ 0, n`. -/
theorem subsingleton_cohomology_of_compl_cell {i : ℕ} (hi₀ : i ≠ 0) (hi : i ≠ n) :
    Subsingleton (cohomology PUnit.{1} X ∅ M i) :=
  have := subsingleton_pointedCohomology_of_compl_cell hU hy h hi
  (pointedCohomologyEquiv M y hi₀).symm.toEquiv.subsingleton

/-- **Attaching a cell to an acyclic space**: `Ȟⁿ(X; M) ≅ M`, `n ≥ 1`. -/
def cohomologyEquivOfComplCell (hn : n ≠ 0) : cohomology PUnit.{1} X ∅ M n ≃ₗ[R] M :=
  ((pointedCohomologyEquiv M y hn).symm.trans (LinearEquiv.ofBijective _
    (bijective_restrictMap (singleton_subset_iff.2 hy) hU.isOpen.isClosed_compl h n)).symm).trans
    (cellCohomologyEquiv M hU)

end Converse

end Cell

/-! ### Degree zero -/

section Zero

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]

/-- **`Ȟ⁰(X; M) ≅ Ȟ⁰(Y; M)`** if `Ȟ⁰(X, x; M) = 0` and `Ȟ⁰(Y, y; M) = 0`: both are the group of a
point. -/
def cohomologyZeroEquiv (x : X) (y : Y) (hx : Subsingleton (cohomology PUnit.{1} X {x} M 0))
    (hy : Subsingleton (cohomology PUnit.{1} Y {y} M 0)) :
    cohomology PUnit.{1} X ∅ M 0 ≃ₗ[R] cohomology PUnit.{1} Y ∅ M 0 :=
  ((LinearEquiv.ofBijective _ (bijective_cohomologyRestriction_singleton_zero M x hx)).trans
    (cohomologyIsoOfHomeomorph .rel M 0 (Homeomorph.homeomorphOfUnique ({y} : Set Y) ({x} : Set X))
      preimage_empty).toLinearEquiv).trans
    (LinearEquiv.ofBijective _ (bijective_cohomologyRestriction_singleton_zero M y hy)).symm

end Zero

end TopComb.Cech
