module

public import TopComb.Volovikov.BorelChains
public import TopComb.Volovikov.EquivariantChains
public import TopComb.Volovikov.ResolutionLift

@[expose] public section

/-!
# A homology section from an equivariant map

If the source has no reduced homology through degree `n` and the target
has no homology above degree `n`, an equivariant map gives a section of
the target's Borel projection on homology in *every* degree. On singular
chains upstairs, lift through the source up to degree `n+1`, compose with
the given map, and use exactness in the target for the remaining lifts.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Limits TauCeti HomologicalComplex

namespace TopComb.Volovikov

variable (k : Type) [CommRing k] {G : Type} [Group G]
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y] [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
  [PathConnectedSpace X] {n : ℕ}

/-- A partial comparison extended through the target provides equivariant
chains over the universal resolution, in arbitrary characteristic. -/
theorem exists_augmented_lift_of_equivariant
    (hX : ∀ i, 0 < i → i ≤ n → IsZero (((singularChains k).obj (TopCat.of X)).homology i))
    (hY : ∀ i, n < i → IsZero (((singularChains k).obj (TopCat.of Y)).homology i))
    (f : EquivariantMap G X Y) :
    ∃ s : singularChainsRep k (TopCat.of (universalGSpace G)) G ⟶
        singularChainsRep k (TopCat.of (universalGSpace G × Y)) G,
      s ≫ singularChainsRepAugmentation k (TopCat.of (universalGSpace G × Y)) G =
        singularChainsRepAugmentation k (TopCat.of (universalGSpace G)) G := by
  let E := universalGSpace G
  let C := TopCat.of (E × X)
  let D := TopCat.of (E × Y)
  let g : C ⟶ D := TopCat.ofHom ((ContinuousMap.id E).prodMap f.toContinuousMap)
  have hg (a : G) (z : C) : g (a • z) = a • g z :=
    Prod.ext rfl (f.map_smul a z.2)
  obtain ⟨u, hu⟩ := exists_augmented_map_of_equivariant k G g hg
  have : QuasiIsoAt (singularChainsRepAugmentation k C G) 0 :=
    quasiIsoAt_zero_augmentation k G C
  exact exists_chainMap_comp_eq_of_projective_of_truncated_quasiIso n
    (singularChainsRepAugmentation k (TopCat.of E) G)
    (singularChainsRepAugmentation k C G) (singularChainsRepAugmentation k D G) u hu
    (fun i hi hin ↦ exactAt_product_of_isZero k G E X i (hX i hi hin))
    (fun i hi ↦ exactAt_product_of_isZero k G E Y i (hY i hi))

/-- The homology of the base is a direct summand of the Borel homology of
the target. The cut in the vanishing hypotheses is independent of `j`. -/
theorem epi_borelBaseProj_of_equivariant
    (hX : ∀ i, 0 < i → i ≤ n → IsZero (((singularChains k).obj (TopCat.of X)).homology i))
    (hY : ∀ i, n < i → IsZero (((singularChains k).obj (TopCat.of Y)).homology i))
    (f : EquivariantMap G X Y) (j : ℕ) :
    Epi (((singularHomologyFunctor (ModuleCat.{0} k) j).obj (ModuleCat.of k k)).map
      (TopCat.ofHom (borelBaseProj G Y))) := by
  obtain ⟨s, hs⟩ := exists_augmented_lift_of_equivariant k hX hY f
  exact epi_borelBaseProj_singularHomologyMap_of_augmented_chainMap k G Y s hs j

end TopComb.Volovikov
