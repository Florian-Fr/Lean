module

public import TopComb.SerreSecondPage.ColumnZero
public import TopComb.SerreSecondPage.PathConnected

/-!
# Chapter III, Section 1: the first and the second page of the Leray–Serre spectral sequence

T. tom Dieck, *Transformation Groups*, p. 182, for a discrete group `G`, a pair `(X, A)` of a
`G`-space `X` and an invariant subset `A`, and cohomology with coefficients in a commutative ring
`k`. The spectral sequence is that of the filtration of the relative singular cochains of
`(X_G, A_G)` by the parts over the skeleta of `BG` (`TopComb.SerrePages.borelTower`), with pages
numbered from `1`.

The group `G` acts on `H^q(X, A; k)` by `g · u = l_{g⁻¹}^* u`, where `l_g x = g x`
(`TopComb.pairRep`).

* `unnumbered_III_1_p182_firstPage`: `E₁^{p,q}` is the module of the `G`-equivariant functions on
  the `p`-simplices of Milnor's space `EG` with values in `H^q(X, A; k)`, and `d₁` is the
  coboundary;
* `unnumbered_III_1_p182_secondPage_group`: `E₂^{p,q} ≅ Hᵖ(G; H^q(X, A; k))`, the cohomology of the
  group `G`;
* `unnumbered_III_1_p182_secondPage_local`: `E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A; k))`, singular cohomology
  with local coefficients;
* `unnumbered_III_1_p182_column_zero`: for `p = 0` the values of a cochain on the vertices of `EG`
  are the invariant class of `unnumbered_III_1_p182_secondPage`;
* `unnumbered_III_1_p182_secondPage_trivial`: singular cohomology with coefficients in the module
  `H^q(X, A; k)`, for trivial action;
* `unnumbered_III_1_p182_tensor`, `unnumbered_III_1_p182_tensor_rows`,
  `unnumbered_III_1_p182_tensor_connected`: the form `E₂^{p,q} ≅ E₂^{p,0} ⊗ E₂^{0,q}`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb TensorProduct AbstractSimplicialComplex

namespace TomDieck

attribute [local instance] universalGSpaceVertexOrder

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] (A : SubMulAction G X) (k : Type) [CommRing k]

/-- **The first page** (p. 182). `E₁^{p,q}` is isomorphic to the module of the functions `f` on the
`p`-simplices of Milnor's space `EG` with values in `H^q(X, A; k)` that satisfy `f (g c) = g f(c)`,
and `d₁` corresponds to the coboundary `(δ f)(c) = ∑ (-1)^j f(∂_j c)`. The isomorphism maps the
element `φ x` given by a relative cochain `x` of `(X_G, A_G)` to the function of the values of `x`
on the simplices. -/
theorem unnumbered_III_1_p182_firstPage :
    ∃ (φ : ∀ p q : ℕ, (SerrePages.borelTower A k).pageCochains 1 p (q + p) →ₗ[k]
        ((SerrePages.borelTower A k).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)))
      (e : ∀ p q : ℕ, ((SerrePages.borelTower A k).spectralSequence.page 1).X ((p : ℤ), (q : ℤ))
        ≃ₗ[k] equivariantCochains (pairRep A k q) p),
      (∀ p q, Function.Surjective (φ p q)) ∧
      (∀ p q x, e p q (φ p q x) = firstPageValue A k p q x) ∧
      ∀ (p q : ℕ) (u : ((SerrePages.borelTower A k).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)))
        (c : UniversalCell G (p + 1)),
        (e (p + 1) q (((SerrePages.borelTower A k).spectralSequence.page 1).d
          ((p : ℤ), (q : ℤ)) (((p + 1 : ℕ) : ℤ), (q : ℤ)) u)).1 c =
        ∑ j : Fin (p + 2), (-1 : k) ^ (j : ℕ) • (e p q u).1 (RealizationCell.face c j) := by
  obtain ⟨φ, e, h₁, h₂, h₃⟩ := exists_firstPageEquiv A k
  exact ⟨φ, e, h₁, h₂, fun p q u c ↦ (congrArg (fun f ↦ f.1 c) (h₃ p q u)).trans
    (equivariantCoboundary_apply _ _ c)⟩

/-- **The second page as cohomology of groups** (p. 182): `E₂^{p,q} ≅ Hᵖ(G; H^q(X, A; k))` for the
`G`-module `H^q(X, A; k)`. The isomorphism maps the element `φ x` given by a relative cochain `x` of
`(X_G, A_G)` to the class of the cocycle of the values of `x` on the simplices of `EG`. -/
theorem unnumbered_III_1_p182_secondPage_group :
    ∃ (φ : ∀ p q : ℕ, (SerrePages.borelTower A k).pageCochains 2 p (q + p) →ₗ[k]
        ((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)))
      (e : ∀ p q : ℕ, ((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ))
        ≃ₗ[k] groupCohomology (pairRep A k q) p),
      (∀ p q, Function.Surjective (φ p q)) ∧
      ∀ p q x, e p q (φ p q x) =
        (equivariantCohomologyIso (pairRep A k q) p).hom (secondPageValue A k p q x) :=
  exists_secondPageEquiv A k

/-- **The second page** (p. 182): `E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A; k))`, singular cohomology with the
local coefficients `EG ×_G H^q(X, A; k)` given by the action of `G` on `H^q(X, A; k)`. -/
theorem unnumbered_III_1_p182_secondPage_local (p q : ℕ) :
    Nonempty (((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      (cohomologySystem A k q).cohomology p) :=
  exists_secondPageEquiv_localCoefficients A k p q

variable {A k}

/-- **The column `p = 0`** (p. 182). Let `x` be a relative cochain of `(X_G, A_G)` of degree `q`
whose coboundary vanishes over the one-skeleton of `BG`. Its values on the vertices of `EG` are all
equal to the invariant class in `H^q(X, A; k)` that belongs to `x` in
`unnumbered_III_1_p182_secondPage`. -/
theorem unnumbered_III_1_p182_column_zero (q : ℕ) (x : (borelCochains A k).X q)
    (hx : x ∈ (SerrePages.borelTower A k).pageCochains 1 (0 : ℕ) (q + 0))
    (hx' : x ∈ (SerrePages.borelTower A k).edgeCochains q) (c : UniversalCell G 0) :
    (firstPageValue A k 0 q ⟨x, hx⟩).1 c = (SerrePages.fiberRestriction A k q
      ((SerrePages.borelTower A k).edgeClass q ⟨x, hx'⟩)).1 :=
  firstPageValue_zero_eq_fiberRestriction q x hx hx' c

/-- **The second page for trivial action** (p. 182): if `l_g^* u = u` for all `g ∈ G` and all
`u ∈ H^q(X, A; k)`, then `E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A; k))`, singular cohomology with coefficients
in the module `H^q(X, A; k)`. -/
theorem unnumbered_III_1_p182_secondPage_trivial (p : ℕ) {q : ℕ}
    (h : ∀ (u : pairCohomology A k q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A g) q u = u) :
    Nonempty (((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k (pairCohomology A k q)) p) :=
  exists_secondPageEquiv_of_trivial p fun g u ↦ h u g⁻¹

/-- **The tensor product form** (p. 182): if `G` acts trivially on `H^q(X, A; k)` and `H^q(X, A; k)`
is a finitely generated free `k`-module, then `E₂^{p,q} ≅ Hᵖ(BG; k) ⊗ E₂^{0,q}`. -/
theorem unnumbered_III_1_p182_tensor (p : ℕ) {q : ℕ}
    (h : ∀ (u : pairCohomology A k q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A g) q u = u)
    [Module.Free k (pairCohomology A k q)] [Module.Finite k (pairCohomology A k q)] :
    Nonempty (((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p
        ⊗[k] ((SerrePages.borelTower A k).spectralSequence.page 2).X (((0 : ℕ) : ℤ), (q : ℤ))) :=
  exists_secondPageEquiv_tensor p fun g u ↦ h u g⁻¹

/-- **The tensor product form** (p. 182): `E₂^{p,q} ≅ E₂^{p,0} ⊗ E₂^{0,q}`, if `G` acts trivially on
`H⁰(X, A; k) ≅ k` and on the finitely generated free `k`-module `H^q(X, A; k)`. -/
theorem unnumbered_III_1_p182_tensor_rows (p : ℕ) {q : ℕ}
    (h₀ : ∀ (u : pairCohomology A k 0) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A g) 0 u = u)
    (e₀ : Nonempty (pairCohomology A k 0 ≃ₗ[k] k))
    (h : ∀ (u : pairCohomology A k q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A g) q u = u)
    [Module.Free k (pairCohomology A k q)] [Module.Finite k (pairCohomology A k q)] :
    Nonempty (((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      ((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), ((0 : ℕ) : ℤ)) ⊗[k]
        ((SerrePages.borelTower A k).spectralSequence.page 2).X (((0 : ℕ) : ℤ), (q : ℤ))) :=
  exists_secondPageEquiv_tensor_page p (fun g u ↦ h₀ u g⁻¹) e₀ fun g u ↦ h u g⁻¹

/-- **The tensor product form** (p. 182) for a path connected `G`-space `X` and `A = ∅`:
`E₂^{p,q} ≅ E₂^{p,0} ⊗ E₂^{0,q}`, if `G` acts trivially on the finitely generated free `k`-module
`H^q(X; k)`. -/
theorem unnumbered_III_1_p182_tensor_connected [PathConnectedSpace X] (hA : (A : Set X) = ∅)
    (p : ℕ) {q : ℕ} (h : ∀ (u : pairCohomology A k q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A g) q u = u)
    [Module.Free k (pairCohomology A k q)] [Module.Finite k (pairCohomology A k q)] :
    Nonempty (((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      ((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), ((0 : ℕ) : ℤ)) ⊗[k]
        ((SerrePages.borelTower A k).spectralSequence.page 2).X (((0 : ℕ) : ℤ), (q : ℤ))) :=
  exists_secondPageEquiv_tensor_page_of_pathConnected hA p fun g u ↦ h u g⁻¹

end TomDieck
