module

public import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
import TauCeti.AlgebraicTopology.Singular.Reduced

public section

/-!
# Rational homology maps on products

The transition maps for the Spin orbit charts act on a product through a map
of its first factor. Naturality reduces their comparison to that factor.
-/

open AlgebraicTopology CategoryTheory MonoidalCategory TauCeti

namespace MetricReconstruction

/-- All maps to a path-connected space agree on zeroth rational homology. -/
theorem singularHomologyMap_zero_eq_of_pathConnected {A B : TopCat.{0}} [PathConnectedSpace B]
    (f g : A ⟶ B) :
    SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of ℚ ℚ) 0 =
      SSet.homologyMap (TopCat.toSSet.map g) (ModuleCat.of ℚ ℚ) 0 := by
  let R := ModuleCat.of ℚ ℚ
  change ((singularHomologyFunctor _ 0).obj R).map f = ((singularHomologyFunctor _ 0).obj R).map g
  rw [← cancel_mono (B.singularHomology₀ε R), singularHomologyMap_singularHomology₀ε,
    singularHomologyMap_singularHomology₀ε]

/-- Equality of induced rational homology maps persists after taking a product
with the identity of any space. -/
theorem singularHomologyMap_prod_eq_of_factor_maps {A B : TopCat.{0}} (C : TopCat.{0})
    (f g : A ⟶ B)
    (h : ∀ j, SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of ℚ ℚ) j =
      SSet.homologyMap (TopCat.toSSet.map g) (ModuleCat.of ℚ ℚ) j) (n : ℕ) :
    SSet.homologyMap (TopCat.toSSet.map (f ⊗ₘ 𝟙 C)) (ModuleCat.of ℚ ℚ) n =
      SSet.homologyMap (TopCat.toSSet.map (g ⊗ₘ 𝟙 C)) (ModuleCat.of ℚ ℚ) n := by
  let R := 𝟙_ (ModuleCat.{0} ℚ)
  let H := singularHomologyFunctor (ModuleCat.{0} ℚ) n
  have hh : (fun j => ((singularHomologyFunctor _ j).obj R).map f) =
      (fun j => ((singularHomologyFunctor _ j).obj R).map g) := funext h
  change (H.obj R).map (f ⊗ₘ 𝟙 C) = (H.obj R).map (g ⊗ₘ 𝟙 C)
  rw [← cancel_epi ((H.mapIso (λ_ R)).app (A ⊗ C)).hom]
  change (H.map (λ_ R).hom).app _ ≫ _ = (H.map (λ_ R).hom).app _ ≫ _
  rw [← NatTrans.naturality, ← NatTrans.naturality]
  congr 1
  apply (cancel_epi (TopCat.singularHomologyKunneth A C R R n)).mp
  unfold H
  rw [← TopCat.singularHomologyKunneth_naturality, ← TopCat.singularHomologyKunneth_naturality, hh]

end MetricReconstruction
