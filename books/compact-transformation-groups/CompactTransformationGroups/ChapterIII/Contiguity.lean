module

public import TopComb.Smith.ContiguitySmith

/-!
# Chapter III, Section 3: contiguous equivariant maps (the remark on p. 126)

Bredon, *Introduction to Compact Transformation Groups*, the remark at the end of Section III.3
(p. 126). Equivariant simplicial maps `f₀, f₁ : (K, L) → (K', L')` of regular `G`-complexes are
*contiguous* if for every simplex `s` of `K` (of `L`) the simplices `f₀(s)` and `f₁(s)` lie in a
common simplex of `K'` (of `L'`): `PreAbstractSimplicialComplex.AreContiguous f₀ f₁`, and
`f₀(s) ∪ f₁(s)` is a face of `L'` for every face `s` of `L`. The vertices are ordered by the
canonical orbit-compatible orders (`TopComb.Smith.orbitLinearOrder`), as in the book, which
orders the vertices of each simplex through a simple ordering of the vertices of `K/G`. The
prism operator `D` is `TopComb.Smith.RelChain.prism`.

* The induced chain maps are equivariantly chain homotopic: `remark_III_3_contiguity`.
* They induce the same maps of `H(K, L)` and of the Smith special homology groups `H^ρ(K, L)`:
  `remark_III_3_contiguity_homology`; similarly in cohomology:
  `remark_III_3_contiguity_cohomology`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AbstractSimplicialComplex TopComb TopComb.Smith HomologicalComplex

namespace CompactTransformationGroups

universe u

variable {V : Type u} (K : AbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex V)
  (G : Type*) [Group G] [MulAction G V] [IsRegularAction K G] [IsInvariant L G]
  {W : Type u} (K' : AbstractSimplicialComplex W) (L' : PreAbstractSimplicialComplex W)
  [MulAction G W] [IsRegularAction K' G] [IsInvariant L' G]

/-- **Remark at the end of Section III.3** (p. 126). If `f₀, f₁ : (K, L) → (K', L')` are
contiguous equivariant simplicial maps of regular `G`-complexes, then the induced chain maps
`f₀, f₁ : C(K, L) → C(K', L')` are equivariantly chain homotopic: there is a chain homotopy
`D` with `D ∂ + ∂ D = f₁ − f₀` and `D h = h D` for all `h ∈ G`. -/
theorem remark_III_3_contiguity (R : Type*) [CommRing R] :
    letI := orbitLinearOrder G V
    letI := orbitLinearOrder G W
    ∀ (f₀ f₁ : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
        K'.toPreAbstractSimplicialComplex)
      (_ : ∀ (h : G) (v : V), f₀ (h • v) = h • f₀ v) (_ : ∀ (h : G) (v : V), f₁ (h • v) = h • f₁ v)
      (_ : PreAbstractSimplicialComplex.AreContiguous f₀ f₁)
      (hL : ∀ ⦃s : Finset V⦄, s ∈ L → s.image f₀ ∪ s.image f₁ ∈ L'),
      ∃ D : Homotopy (relChainComplexMap R f₁ (RelChain.mapsTo_right hL))
          (relChainComplexMap R f₀ (RelChain.mapsTo_left hL)),
        ∀ (h : G) (n : ℕ), (D.hom n (n + 1)).hom ∘ₗ chainRep (K := K) (L := L) R n h =
          chainRep (K := K') (L := L') R (n + 1) h ∘ₗ (D.hom n (n + 1)).hom :=
  letI := orbitLinearOrder G V
  letI := orbitLinearOrder G W
  fun _ _ hf₀ hf₁ hK hL =>
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    ⟨relChainHomotopy R hL hK, fun h n => by
      rw [relChainHomotopy_hom]
      exact RelChain.prism_comp_chainRep (φ := MonoidHom.id G)
        (smulStrictMonoOnFaces_of_isOrbitOrder IsRegularAction.conditionA') hf₀ hf₁ hK hL R h n⟩

/-- **Remark at the end of Section III.3, in homology** (p. 126). Contiguous equivariant
simplicial maps `f₀, f₁ : (K, L) → (K', L')` of regular `G`-complexes induce the same maps
`H_n(K, L) → H_n(K', L')` and, for `ρ = τ^i` with `τ = 1 − g`, the same maps
`H^ρ_n(K, L) → H^ρ_n(K', L')` (coefficients in `𝔽_p`). -/
theorem remark_III_3_contiguity_homology (p : ℕ) (g : G) :
    letI := orbitLinearOrder G V
    letI := orbitLinearOrder G W
    ∀ (f₀ f₁ : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
        K'.toPreAbstractSimplicialComplex)
      (hf₀ : ∀ (h : G) (v : V), f₀ (h • v) = h • f₀ v)
      (hf₁ : ∀ (h : G) (v : V), f₁ (h • v) = h • f₁ v)
      (_ : PreAbstractSimplicialComplex.AreContiguous f₀ f₁)
      (hL : ∀ ⦃s : Finset V⦄, s ∈ L → s.image f₀ ∪ s.image f₁ ∈ L'),
      (∀ n : ℕ, homologyMap (relChainComplexMap (ZMod p) f₁ (RelChain.mapsTo_right hL)) n =
          homologyMap (relChainComplexMap (ZMod p) f₀ (RelChain.mapsTo_left hL)) n) ∧
        ∀ i n : ℕ,
          homologyMap (smithChainMap (φ := MonoidHom.id G) (RelChain.mapsTo_right hL) hf₁ g i) n =
            homologyMap (smithChainMap (p := p) (φ := MonoidHom.id G) (RelChain.mapsTo_left hL)
              hf₀ g i) n :=
  letI := orbitLinearOrder G V
  letI := orbitLinearOrder G W
  fun _ _ hf₀ hf₁ hK hL =>
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    ⟨fun n => homologyMap_eq_of_areContiguous (ZMod p) hL hK n, fun i n =>
      smithHomologyMap_eq_of_areContiguous
        (smulStrictMonoOnFaces_of_isOrbitOrder IsRegularAction.conditionA') hf₀ hf₁ hK hL g i n⟩

/-- **Remark at the end of Section III.3, in cohomology** (p. 126). Contiguous equivariant
simplicial maps `f₀, f₁ : (K, L) → (K', L')` of regular `G`-complexes induce the same maps
`H^n(K', L'; A) → H^n(K, L; A)` and, for `ρ = τ^i` with `τ = 1 − g`, the same maps
`H^n_ρ(K', L'; A) → H^n_ρ(K, L; A)`, for every `𝔽_p`-module `A`. -/
theorem remark_III_3_contiguity_cohomology (p : ℕ) (g : G) (A : ModuleCat.{u} (ZMod p)) :
    letI := orbitLinearOrder G V
    letI := orbitLinearOrder G W
    ∀ (f₀ f₁ : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
        K'.toPreAbstractSimplicialComplex)
      (hf₀ : ∀ (h : G) (v : V), f₀ (h • v) = h • f₀ v)
      (hf₁ : ∀ (h : G) (v : V), f₁ (h • v) = h • f₁ v)
      (_ : PreAbstractSimplicialComplex.AreContiguous f₀ f₁)
      (hL : ∀ ⦃s : Finset V⦄, s ∈ L → s.image f₀ ∪ s.image f₁ ∈ L'),
      (∀ n : ℕ, cohomologyMap (relChainComplexMap (ZMod p) f₁ (RelChain.mapsTo_right hL)) A n =
          cohomologyMap (relChainComplexMap (ZMod p) f₀ (RelChain.mapsTo_left hL)) A n) ∧
        ∀ i n : ℕ,
          cohomologyMap (smithChainMap (φ := MonoidHom.id G) (RelChain.mapsTo_right hL) hf₁ g i)
              A n =
            cohomologyMap (smithChainMap (p := p) (φ := MonoidHom.id G)
              (RelChain.mapsTo_left hL) hf₀ g i) A n :=
  letI := orbitLinearOrder G V
  letI := orbitLinearOrder G W
  fun _ _ hf₀ hf₁ hK hL =>
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    ⟨fun n => cohomologyMap_eq_of_areContiguous hL hK A n, fun i n =>
      smithCohomologyMap_eq_of_areContiguous
        (smulStrictMonoOnFaces_of_isOrbitOrder IsRegularAction.conditionA') hf₀ hf₁ hK hL g i A n⟩

end CompactTransformationGroups
