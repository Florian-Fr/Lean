module

public import TopComb.Cohomology.CapDualityMayerVietoris
public import TopComb.Cohomology.CompactSupportBoundaryExcision

@[expose] public section

noncomputable section

open CategoryTheory Module TauCeti TopCat Topology TopologicalSpace

namespace TopComb

set_option quotPrecheck false in
local notation "ℤ₀" => ModuleCat.of ℤ (ULift.{0} ℤ)

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

/-- Cap duality intertwines the connecting maps of an open cover, with the
sign `-(-1)^p` in cohomological degree `p`. -/
theorem dualityMap_mayerVietorisδ_apply
    {M E : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    (U V : Opens (TopCat.of M)) [ChartedSpace E ↥(U ⊓ V)] (hUV : U ⊔ V = ⊤)
    (F : ModuleCat.{0} ℤ) (p q : ℕ)
    (o : HomologicalOrientation M E (p + q + 1)) (hn : finrank ℝ E = p + q + 1)
    (a : (TopCat.of M).compactSupportCohomology ℤ₀ ℤ F p) :
    let hUV' : (U : Set (TopCat.of M)) ∪ (V : Set (TopCat.of M)) = Set.univ :=
      congrArg (fun i : Opens (TopCat.of M) => (i : Set (TopCat.of M))) hUV
    TopCat.mayerVietorisδ F U.isOpen V.isOpen hUV' (q + 1) q rfl
      (o.dualityMap hn F p (q + 1) (by omega) a) =
      -((-1 : ℤ) ^ p) •
        ((o.comap (j := ContinuousMap.subtypeVal (↑(U ⊓ V) : Set (TopCat.of M)))
          (U ⊓ V).isOpen.isOpenEmbedding_subtypeVal).dualityMap hn F (p + 1) q (by omega)
            (compactSupportCohomologyMayerVietorisδ ℤ₀ ℤ F U V hUV p (p + 1) rfl a)) := by
  intro hUV'
  obtain ⟨C, -, a₀, rfl⟩ := exists_compactSupportCohomologyι_eq a ⊥
  obtain ⟨K, L, hK, hL, hKU, hLV, hC⟩ := C.isCompact.binary_compact_cover U.isOpen V.isOpen
    (by rw [hUV']; exact Set.subset_univ _)
  have hCs : C = (⟨K ∪ L, hK.union hL⟩ : Compacts (TopCat.of M)) := SetLike.coe_injective hC
  subst C
  have he := ConcreteCategory.congr_hom
    (compactSupportCohomologyι_compact_union_mayerVietorisδ_eq_excision
      ℤ₀ ℤ F U V hUV hK hL hKU hLV p (p + 1) rfl) a₀
  simp only [ConcreteCategory.comp_apply] at he
  have hc := dualityMap_mayerVietorisδ_of_compact_union U.isOpen V.isOpen hUV' hK hL hKU hLV F p q o hn a₀
  exact hc.trans (congrArg (-((-1 : ℤ) ^ p) • ·)
    (congrArg ((o.comap (j := ContinuousMap.subtypeVal (↑(U ⊓ V) : Set (TopCat.of M)))
      (U ⊓ V).isOpen.isOpenEmbedding_subtypeVal).dualityMap hn F (p + 1) q (by omega) ·) he.symm))

end TopComb
