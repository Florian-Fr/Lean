module

public import TopComb.Smith.Cochains
public import TopComb.Smith.Naturality

@[expose] public section

/-!
# Transfers in a tower of groups

For a finite group `G` acting regularly on a simplicial complex `K` and a subgroup `H`, the
transfers `μ_G : C(K/G, L/G) → C(K, L)`, `μ_H : C(K/H, L/H) → C(K, L)` and
`μ_{G/H} : C(K/G, L/G) → C(K/H, L/H)` satisfy `μ_H ∘ μ_{G/H} = μ_G`
(Bredon, *Introduction to Compact Transformation Groups*, p. 121). This needs a vertex order
compatible with both orbit maps `K → K/H` and `K → K/G` and an order of the `H`-orbits making
`K/H → K/G` monotone, such as the tower order `Smith.towerLinearOrder`.

* `Smith.transferChainMap_comp_subgroupTransferChainMap`: `μ_H ∘ μ_{G/H} = μ_G` on chains, for
  any vertex order compatible with both orbit maps;
* `Smith.subgroupTransfer_comp_transfer`: the same on homology, and
  `Smith.transferCohomology_comp_subgroupTransferCohomology` on cohomology;
* `Smith.transferChainComplexMap_tower`: the statement for the tower order.
-/

noncomputable section

open Finset Finsupp CategoryTheory TauCeti AbstractSimplicialComplex

namespace TopComb.Smith

universe u v

private theorem linearMap_comp_finsetSum {R J M N P : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [AddCommMonoid P] [Module R M] [Module R N] [Module R P] {s : Finset J}
    (g : N →ₗ[R] P) (f : J → M →ₗ[R] N) : g ∘ₗ (∑ j ∈ s, f j) = ∑ j ∈ s, g ∘ₗ f j :=
  LinearMap.ext fun x => by simp [LinearMap.sum_apply]

section Tower

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [Fintype G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G] [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [IsOrbitOrder G ι] (hLK : L ≤ K.toPreAbstractSimplicialComplex) (H : Subgroup G) [Fintype H]
  [LinearOrder (MulAction.orbitRel.Quotient H ι)] [IsOrbitOrder H ι] (R : Type v) [CommRing R]
  {n : ℕ}

omit [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι]
  [LinearOrder (MulAction.orbitRel.Quotient H ι)] [IsOrbitOrder H ι] in
/-- `σ_G = ∑_{h ∈ H} ∑_q h q̂` over representatives `q̂` of the right cosets `q` of `H`. -/
theorem normMap_eq_sum_rightCoset [Fintype (Quotient (QuotientGroup.rightRel H))] :
    normMap (K := K) (L := L) (G := G) R n =
      ∑ q : Quotient (QuotientGroup.rightRel H), normMap (G := H) R n ∘ₗ chainRep R n q.out := by
  have hbij : Function.Bijective
      (fun x : H × Quotient (QuotientGroup.rightRel H) => (x.1 : G) * x.2.out) := by
    refine ⟨fun x y hxy => ?_, fun g => ?_⟩
    · simp only at hxy
      have hq : x.2 = y.2 := by
        rw [← Quotient.out_eq x.2, ← Quotient.out_eq y.2]
        refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
        have : y.2.out * x.2.out⁻¹ = (y.1 : G)⁻¹ * x.1 := by
          rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hxy, mul_inv_cancel_right]
        rw [this]
        exact H.mul_mem (H.inv_mem y.1.2) x.1.2
      have h1 : (x.1 : G) = y.1 := by
        rw [hq] at hxy
        exact mul_right_cancel hxy
      exact Prod.ext (Subtype.ext h1) hq
    · have hmem : g * (Quotient.mk (QuotientGroup.rightRel H) g).out⁻¹ ∈ H := by
        have := Quotient.mk_out (s := QuotientGroup.rightRel H) g
        exact QuotientGroup.rightRel_apply.mp this
      exact ⟨(⟨_, hmem⟩, Quotient.mk _ g), by simp⟩
  rw [normMap, ← Fintype.sum_bijective _ hbij (fun x => chainRep (K := K) (L := L) R n
    ((x.1 : G) * x.2.out)) _ fun _ => rfl, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun q _ => ?_
  refine LinearMap.ext fun x => ?_
  simp only [normMap, LinearMap.sum_apply, LinearMap.comp_apply, map_mul,
    mul_apply_eq_comp]
  rfl

/-- **`μ_H ∘ μ_{G/H} = μ_G`** on chains (Bredon, *Introduction to Compact Transformation Groups*,
p. 121), for a vertex order compatible with the orbit maps of `G` and of `H`. -/
theorem transferChainMap_comp_subgroupTransferChainMap :
    transferChainMap H hLK R n ∘ₗ subgroupTransferChainMap hLK H R n =
      transferChainMap G hLK R n := by
  let _ := Fintype.ofFinite (Quotient (QuotientGroup.rightRel H))
  rw [← LinearMap.cancel_right (quotientChainMap_surjective hLK R n), LinearMap.comp_assoc,
    subgroupTransferChainMap_comp_quotientChainMap, transferChainMap_comp_quotientChainMap,
    normMap_eq_sum_rightCoset (H := H), rightCosetSumMap, linearMap_comp_finsetSum]
  refine Finset.sum_congr rfl fun q _ => ?_
  conv_lhs => rw [← Quotient.out_eq q]
  rw [rightCosetQuotientMap_mk, ← LinearMap.comp_assoc, transferChainMap_comp_quotientChainMap]

/-- `μ_H ∘ μ_{G/H} = μ_G` as chain maps. -/
theorem subgroupTransferChainComplexMap_comp_transferChainComplexMap :
    subgroupTransferChainComplexMap hLK H R ≫ transferChainComplexMap H hLK R =
      transferChainComplexMap G hLK R := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  ext1
  exact transferChainMap_comp_subgroupTransferChainMap hLK H R

/-- **`μ_{H*} ∘ μ_{G/H*} = μ_{G*}`** on homology `H_n(K/G, L/G; R) → H_n(K, L; R)`. -/
theorem subgroupTransfer_comp_transfer (n : ℕ) :
    subgroupTransfer hLK H R n ≫ transfer H hLK R n = transfer G hLK R n := by
  rw [subgroupTransfer, transfer, transfer, ← HomologicalComplex.homologyMap_comp,
    subgroupTransferChainComplexMap_comp_transferChainComplexMap]

/-- **`μ_{G/H}^* ∘ μ_H^* = μ_G^*`** on cohomology `H^n(K, L; A) → H^n(K/G, L/G; A)`. -/
theorem transferCohomology_comp_subgroupTransferCohomology (A : ModuleCat.{max u v} R) (n : ℕ) :
    transferCohomology H A hLK n ≫
        cohomologyMap (subgroupTransferChainComplexMap hLK H R) A n =
      transferCohomology G A hLK n := by
  rw [transferCohomology, transferCohomology, ← cohomologyMap_comp,
    subgroupTransferChainComplexMap_comp_transferChainComplexMap]

end Tower

section TowerOrder

variable {ι : Type u} {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
  {G : Type*} [Group G] [Fintype G] [MulAction G ι] [IsRegularAction K G] [IsInvariant L G]
  (hLK : L ≤ K.toPreAbstractSimplicialComplex) (H : Subgroup G) [Fintype H]
  (R : Type v) [CommRing R]

/-- **`μ_H ∘ μ_{G/H} = μ_G` for the tower order** (Bredon, *Introduction to Compact
Transformation Groups*, p. 121): with the vertex order `Smith.towerLinearOrder` adapted to the
tower `G ⊇ H`, the canonical order of the `G`-orbits and the order `Smith.towerQuotientLinearOrder`
of the `H`-orbits, `μ_H ∘ μ_{G/H} = μ_G` as chain maps `C(K/G, L/G; R) → C(K, L; R)`. -/
theorem transferChainComplexMap_tower :
    letI := towerLinearOrder G ι H
    letI := orbitQuotientLinearOrder G ι
    letI := towerQuotientLinearOrder G ι H
    haveI := isOrbitOrder_towerLinearOrder G ι H
    haveI := isOrbitOrder_towerLinearOrder_subgroup G ι H
    subgroupTransferChainComplexMap (K := K) hLK H R ≫ transferChainComplexMap H hLK R =
      transferChainComplexMap G hLK R :=
  letI := towerLinearOrder G ι H
  letI := orbitQuotientLinearOrder G ι
  letI := towerQuotientLinearOrder G ι H
  haveI := isOrbitOrder_towerLinearOrder G ι H
  haveI := isOrbitOrder_towerLinearOrder_subgroup G ι H
  subgroupTransferChainComplexMap_comp_transferChainComplexMap hLK H R

end TowerOrder

end TopComb.Smith
