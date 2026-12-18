module

public import TopComb.Smith.Transfer
public import TopComb.Smith.Cochains
public import TopComb.Smith.TransferTower
public import TopComb.Smith.VertexOrder

/-!
# Chapter III, Section 2: The transfer

Bredon, *Introduction to Compact Transformation Groups*, pp. 118–121. `G` is a finite group
(`[Fintype G]`) acting regularly on a simplicial complex `K` (`TopComb.Smith.IsRegularAction`),
and `L` is an invariant subcomplex (`TopComb.Smith.IsInvariant`) of `K`
(`hLK : L ≤ K.toPreAbstractSimplicialComplex`). Chains are TauCeti's ordered chains, relative
to `L` (`TopComb.Smith.relChainComplex K L R`), for the orbit-compatible orders
`TopComb.Smith.orbitLinearOrder` and `TopComb.Smith.orbitQuotientLinearOrder`, under which `G`
permutes the cells and `π` sends each cell to its image cell without signs, as the orientations
the book chooses on p. 118. Homology with coefficients in a commutative ring `R` is
`(relChainComplex K L R).homology n`.

* `σ` is `TopComb.Smith.normMap` (on chains) and `TopComb.Smith.normChainComplexMap`;
  `π : C(K, L) → C(K/G, L/G)` is `TopComb.Smith.quotientChainMap` and
  `TopComb.Smith.quotientChainComplexMap`; the action of `g` on chains is
  `TopComb.Smith.chainRep` and `TopComb.Smith.relChainComplexSmul`, on homology
  `TopComb.Smith.homologyRep`, whose invariants are `H(K, L)^G`.
* The transfer `μ` (p. 119): `TopComb.Smith.transferChainMap` on chains,
  `TopComb.Smith.transferChainComplexMap` as a chain map and `TopComb.Smith.transfer` (`μ_*`) in
  homology.
* Lemma III.2.1: `lemma_III_2_1`; the remark after it (any base ring in which `|G|` is not a
  zero divisor): `ker_norm_eq_ker_orbitMap_of_mem_nonZeroDivisors`.
* (2.2): `equation_III_2_2`; (2.3) with `Im μ_* ⊆ H(K, L)^G`: `equation_III_2_3`.
* Theorem III.2.4: `theorem_III_2_4`.
* (2.5): the transfer `μ_{G/H}` for a subgroup `H` (`TopComb.Smith.subgroupTransferChainMap`,
  `TopComb.Smith.subgroupTransfer`), with `π_{G/H} : K/H → K/G`
  (`TopComb.Smith.subgroupQuotientChainComplexMap`); its description on elements:
  `equation_III_2_5`. (2.6): `equation_III_2_6`.
* p. 121: naturality of the transfer, `transfer_naturality`; the composition
  `μ_H μ_{G/H} = μ_G` for a subgroup `H`, with a vertex order adapted to `G ⊇ H`
  (`TopComb.Smith.towerLinearOrder`): `transfer_tower`.
* Theorem III.2.4 in cohomology (p. 121), for the cochains `Hom(C(K, L), A)`
  (`TopComb.Smith.relCohomology`) with the maps `π^*`, `μ^*`, `σ^*` induced by `π`, `μ`, `σ`:
  `theorem_III_2_4_cohomology`.

Beyond the numbered results: the homology of a pair does not depend on the vertex order used to
orient simplices (`homology_vertexOrder_independent`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AbstractSimplicialComplex TopComb TopComb.Smith HomologicalComplex

namespace CompactTransformationGroups

universe u v

variable {V : Type u} (K : AbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex V)
  (G : Type*) [Group G] [Fintype G] [MulAction G V] [IsRegularAction K G] [IsInvariant L G]

/-- **Lemma III.2.1** (p. 118). For a regular action of a finite group `G` on `K` and an
invariant subcomplex `L`, the kernels of `σ = ∑_{g ∈ G} g` and of `π` on the integral chains
`C_n(K, L)` coincide. -/
theorem lemma_III_2_1 (hLK : L ≤ K.toPreAbstractSimplicialComplex) (n : ℕ) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    LinearMap.ker (normMap (K := K) (L := L) (G := G) ℤ n) =
      LinearMap.ker (quotientChainMap (K := K) (L := L) (G := G) ℤ n) :=
  letI := orbitLinearOrder G V
  letI := orbitQuotientLinearOrder G V
  haveI := isOrbitOrder_orbitLinearOrder G V
  ker_normMap_eq_ker_quotientChainMap hLK ℤ
    (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast Fintype.card_ne_zero))

/-- **Other base rings** (p. 119, the remark after Lemma III.2.1). Over a base ring `R` in which
`|G|` is not a zero divisor, the kernels of `σ` and `π` on `C_n(K, L; R)` coincide. -/
theorem ker_norm_eq_ker_orbitMap_of_mem_nonZeroDivisors (hLK : L ≤ K.toPreAbstractSimplicialComplex)
    (R : Type*) [CommRing R] (hG : (Fintype.card G : R) ∈ nonZeroDivisors R) (n : ℕ) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    LinearMap.ker (normMap (K := K) (L := L) (G := G) R n) =
      LinearMap.ker (quotientChainMap (K := K) (L := L) (G := G) R n) :=
  letI := orbitLinearOrder G V
  letI := orbitQuotientLinearOrder G V
  haveI := isOrbitOrder_orbitLinearOrder G V
  ker_normMap_eq_ker_quotientChainMap hLK R hG

/-- **(2.2)** (p. 119). The transfer `μ_* : H(K/G, L/G) → H(K, L)` and the map
`π_* : H(K, L) → H(K/G, L/G)` satisfy `π_* μ_* = |G|` and `μ_* π_* = σ_* = ∑_{g ∈ G} g_*`, for
any coefficients. -/
theorem equation_III_2_2 (hLK : L ≤ K.toPreAbstractSimplicialComplex) (R : Type*) [CommRing R]
    (n : ℕ) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    transfer G hLK R n ≫
        HomologicalComplex.homologyMap (quotientChainComplexMap (K := K) (L := L) (G := G) R) n =
      Fintype.card G • 𝟙 _ ∧
    HomologicalComplex.homologyMap (quotientChainComplexMap (K := K) (L := L) (G := G) R) n ≫
        transfer G hLK R n =
      ∑ g : G, HomologicalComplex.homologyMap (relChainComplexSmul (K := K) (L := L) R g) n :=
  letI := orbitLinearOrder G V
  letI := orbitQuotientLinearOrder G V
  haveI := isOrbitOrder_orbitLinearOrder G V
  ⟨transfer_comp_quotientHomologyMap hLK R n, quotientHomologyMap_comp_transfer hLK R n⟩

/-- **(2.3)** (p. 119). The image of `μ_*` consists of invariant classes,
`Im μ_* ⊆ H(K, L)^G`, and `μ_* π_* = |G|` on `H(K, L)^G`. -/
theorem equation_III_2_3 (hLK : L ≤ K.toPreAbstractSimplicialComplex) (R : Type*) [CommRing R]
    (n : ℕ) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    (∀ y, (transfer G hLK R n).hom y ∈ (homologyRep (K := K) (L := L) (G := G) R n).invariants) ∧
      ∀ x ∈ (homologyRep (K := K) (L := L) (G := G) R n).invariants,
        (transfer G hLK R n).hom
            ((HomologicalComplex.homologyMap (quotientChainComplexMap (G := G) R) n).hom x) =
          Fintype.card G • x :=
  letI := orbitLinearOrder G V
  letI := orbitQuotientLinearOrder G V
  haveI := isOrbitOrder_orbitLinearOrder G V
  ⟨transfer_mem_invariants hLK R,
    fun _ hx => transfer_quotientHomologyMap_of_mem_invariants hLK R hx⟩

/-- **Theorem III.2.4** (p. 120). If `k` is a field of characteristic `0` or prime to
`|G|`, then `π_* : H_n(K, L; k)^G → H_n(K/G, L/G; k)` is an isomorphism, as is
`μ_* : H_n(K/G, L/G; k) → H_n(K, L; k)^G`. Moreover, the kernel of `π_*` on `H_n(K, L; k)` is
equal to the kernel of `σ_*`. -/
theorem theorem_III_2_4 (hLK : L ≤ K.toPreAbstractSimplicialComplex) (k : Type*) [Field k]
    (hk : (Fintype.card G : k) ≠ 0) (n : ℕ) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    Function.Bijective
        ((HomologicalComplex.homologyMap (quotientChainComplexMap (K := K) (L := L) (G := G) k)
          n).hom ∘ₗ (homologyRep (K := K) (L := L) (G := G) k n).invariants.subtype) ∧
      Function.Bijective ((transfer G hLK k n).hom.codRestrict
        (homologyRep (K := K) (L := L) (G := G) k n).invariants (transfer_mem_invariants hLK k)) ∧
      LinearMap.ker (HomologicalComplex.homologyMap
          (quotientChainComplexMap (K := K) (L := L) (G := G) k) n).hom =
        LinearMap.ker (HomologicalComplex.homologyMap
          (normChainComplexMap (K := K) (L := L) (G := G) k) n).hom :=
  letI := orbitLinearOrder G V
  letI := orbitQuotientLinearOrder G V
  haveI := isOrbitOrder_orbitLinearOrder G V
  ⟨bijective_quotientHomologyMap_invariants hLK hk.isUnit n,
    bijective_transfer_invariants hLK hk.isUnit n,
    ker_quotientHomologyMap_eq_ker_normHomologyMap hLK hk.isUnit n⟩

/-- **(2.5)** (p. 120). For a subgroup `H` of `G`, the transfer
`μ_{G/H} : C(K/G, L/G) → C(K/H, L/H)` (a chain map, `TopComb.Smith.subgroupTransferChainMap`,
inducing `(μ_{G/H})_* = TopComb.Smith.subgroupTransfer` in homology) is, on elements,
`π_G(c) ↦ π_H(c')` with `c' = ∑ᵢ gᵢ c`, for any system `{gᵢ}` of representatives of the right
cosets of `H` in `G`. -/
theorem equation_III_2_5 (hLK : L ≤ K.toPreAbstractSimplicialComplex) (H : Subgroup G)
    (R : Type*) [CommRing R] (n : ℕ) (T : Finset G)
    (hT : Set.BijOn (Quotient.mk (QuotientGroup.rightRel H)) T Set.univ) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    letI := orbitQuotientLinearOrder H V
    ∀ c : RelChain K L R n,
      subgroupTransferChainMap hLK H R n (quotientChainMap (G := G) R n c) =
        quotientChainMap (G := H) R n (∑ t ∈ T, chainRep R n t c) :=
  letI := orbitLinearOrder G V
  letI := orbitQuotientLinearOrder G V
  haveI := isOrbitOrder_orbitLinearOrder G V
  letI := orbitQuotientLinearOrder H V
  fun c => by
    rw [subgroupTransferChainMap_quotientChainMap, rightCosetSumMap_eq_sum H R T hT,
      LinearMap.comp_apply, LinearMap.sum_apply]

/-- **(2.6)** (p. 121). For a subgroup `H` of `G`,
`(π_{G/H})_* (μ_{G/H})_* = |G|/|H|` on `H(K/G, L/G)`, for any coefficients. -/
theorem equation_III_2_6 (hLK : L ≤ K.toPreAbstractSimplicialComplex) (H : Subgroup G)
    (R : Type*) [CommRing R] (n : ℕ) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    letI := orbitQuotientLinearOrder H V
    subgroupTransfer hLK H R n ≫
        HomologicalComplex.homologyMap (subgroupQuotientChainComplexMap (K := K) (L := L) H R) n =
      (Nat.card G / Nat.card H) • 𝟙 _ :=
  letI := orbitLinearOrder G V
  letI := orbitQuotientLinearOrder G V
  haveI := isOrbitOrder_orbitLinearOrder G V
  letI := orbitQuotientLinearOrder H V
  Subgroup.index_eq_card_div H ▸ subgroupTransfer_comp_subgroupQuotientHomologyMap hLK H R n

/-- **Naturality of the transfer** (p. 121). For an equivariant simplicial map
`f : (K, L) → (K', L')` of regular `G`-complexes, with induced map
`f̄ : (K/G, L/G) → (K'/G, L'/G)`, `μ_* f̄_* = f_* μ_*`. -/
theorem transfer_naturality {W : Type u} (K' : AbstractSimplicialComplex W)
    (L' : PreAbstractSimplicialComplex W) [MulAction G W] [IsRegularAction K' G]
    [IsInvariant L' G] (hLK : L ≤ K.toPreAbstractSimplicialComplex)
    (hLK' : L' ≤ K'.toPreAbstractSimplicialComplex) (R : Type*) [CommRing R] (n : ℕ) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    letI := orbitLinearOrder G W
    letI := orbitQuotientLinearOrder G W
    ∀ (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
        K'.toPreAbstractSimplicialComplex) (hfG : ∀ (g : G) (v : V), f (g • v) = g • f v)
      (hf : ∀ ⦃s : Finset V⦄, s ∈ L → s.image f ∈ L'),
      haveI := isOrbitOrder_orbitLinearOrder G V
      haveI := isOrbitOrder_orbitLinearOrder G W
      HomologicalComplex.homologyMap
          (relChainComplexMap R (quotientSimplicialMap f hfG)
            (quotientSimplicialMap_mapsTo f hfG hf)) n ≫ transfer G hLK' R n =
        transfer G hLK R n ≫ HomologicalComplex.homologyMap (relChainComplexMap R f hf) n :=
  letI := orbitLinearOrder G V
  letI := orbitQuotientLinearOrder G V
  letI := orbitLinearOrder G W
  letI := orbitQuotientLinearOrder G W
  fun f hfG hf =>
    haveI := isOrbitOrder_orbitLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G W
    TopComb.Smith.transfer_naturality f hfG R hf hLK hLK' n

/-- **Theorem III.2.4 in cohomology** (p. 121). Let `k` be a field in which `|G|` is invertible
and `A` a `k`-module. Then `π^* : H^n(K/G, L/G; A) → H^n(K, L; A)` maps isomorphically onto the
invariants `H^n(K, L; A)^G`, the transfer `μ^* : H^n(K, L; A) → H^n(K/G, L/G; A)` restricted to
the invariants is an isomorphism, and `ker μ^* = ker σ^*`. -/
theorem theorem_III_2_4_cohomology (hLK : L ≤ K.toPreAbstractSimplicialComplex)
    (k : Type v) [Field k] (hk : (Fintype.card G : k) ≠ 0) (A : ModuleCat.{max u v} k)
    (n : ℕ) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    Function.Bijective
        ((cohomologyMap (quotientChainComplexMap (K := K) (L := L) (G := G) k) A n).hom.codRestrict
          (cohomologyRep (K := K) (L := L) (G := G) k A n).invariants
          (quotientCohomologyMap_mem_invariants k A n)) ∧
      Function.Bijective ((transferCohomology G A hLK n).hom ∘ₗ
        (cohomologyRep (K := K) (L := L) (G := G) k A n).invariants.subtype) ∧
      LinearMap.ker (transferCohomology G A hLK n).hom =
        LinearMap.ker (cohomologyMap (normChainComplexMap (K := K) (L := L) (G := G) k) A n).hom :=
  letI := orbitLinearOrder G V
  letI := orbitQuotientLinearOrder G V
  haveI := isOrbitOrder_orbitLinearOrder G V
  ⟨bijective_quotientCohomologyMap_invariants A hLK hk.isUnit n,
    bijective_transferCohomology_invariants A hLK hk.isUnit n,
    ker_transferCohomology_eq_ker_normCohomologyMap A hLK hk.isUnit n⟩

/-- **Composition of transfers** (p. 121). For a subgroup `H` of `G`,
`μ_H μ_{G/H} = μ_G : H(K/G, L/G) → H(K, L)`, for any coefficients. The vertex order of `K` is
adapted to the tower `G ⊇ H` (`TopComb.Smith.towerLinearOrder`), so that it is compatible with
both the `G`-orbits and the `H`-orbits; `K/H` and `K/G` carry the induced orders. -/
theorem transfer_tower (hLK : L ≤ K.toPreAbstractSimplicialComplex) (H : Subgroup G)
    [Fintype H] (R : Type*) [CommRing R] (n : ℕ) :
    letI := towerLinearOrder G V H
    letI := orbitQuotientLinearOrder G V
    letI := towerQuotientLinearOrder G V H
    haveI := isOrbitOrder_towerLinearOrder G V H
    haveI := isOrbitOrder_towerLinearOrder_subgroup G V H
    subgroupTransfer hLK H R n ≫ transfer H hLK R n = transfer G hLK R n :=
  letI := towerLinearOrder G V H
  letI := orbitQuotientLinearOrder G V
  letI := towerQuotientLinearOrder G V H
  haveI := isOrbitOrder_towerLinearOrder G V H
  haveI := isOrbitOrder_towerLinearOrder_subgroup G V H
  subgroupTransfer_comp_transfer hLK H R n


section VertexOrder

/-- **Independence of the vertex order** (beyond the numbered results). For any two linear
orders of the vertices, the homology groups `H_n(K, L; R)` of the ordered chain complexes are
isomorphic. -/
theorem homology_vertexOrder_independent {V : Type u} (K : AbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex V) (R : Type v) [Ring R] (o₁ o₂ : LinearOrder V) (n : ℕ) :
    Nonempty ((@relChainComplex V K L o₁ R _).homology n ≃ₗ[R]
      (@relChainComplex V K L o₂ R _).homology n) :=
  nonempty_relHomology_linearEquiv_of_order R K L o₁ o₂ n

end VertexOrder

end CompactTransformationGroups
