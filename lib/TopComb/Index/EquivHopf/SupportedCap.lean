module

public import TopComb.Index.EquivHopf.TriadCap
public import TopComb.Index.EquivHopf.LocalProduct

/-!
# Transporting a cap product with support

A homology class supported on `K` gives a class relative to `U ∪ V` whenever
the latter contains the complement of `K`. This version of the projection
formula allows a change of the support and both members of the triad at once.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopPair Set TauCeti

namespace TopComb.EquivHopf

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {U V K : Set X}
  {U' V' K' : Set Y} {p q n : ℕ}

/-- Cap a class supported along `K` with a class relative to `U`. The result
is relative to `V`, which need not contain the complement of `K`. -/
def capOnSupport (he : IsExcisiveTriad (X := TopCat.of X) intCoeff U V)
    (hs : Kᶜ ⊆ U ∪ V) (h : p + q = n)
    (a : (ofSubset (X := TopCat.of X) U).singularCohomology intCoeff ℤ intCoeff p) :
    localHomology intCoeff K n ⟶ (ofSubset (X := TopCat.of X) V).singularHomology intCoeff q :=
  TopPair.singularHomologyMap (ofSubsetMap (𝟙 (TopCat.of X)) hs) intCoeff n ≫
    triadCap ℤ intMul.inv intMul.hom he p q n h a

/-- The projection formula with supports. A map taking both members of the
source triad to the corresponding members of the target induces a map of
the supported homology groups if the source support contains the inverse
image of the target support. -/
theorem capOnSupport_naturality (he : IsExcisiveTriad (X := TopCat.of X) intCoeff U V)
    (he' : IsExcisiveTriad (X := TopCat.of Y) intCoeff U' V')
    (hs : Kᶜ ⊆ U ∪ V) (hs' : K'ᶜ ⊆ U' ∪ V') (f : C(X, Y))
    (hu : MapsTo f U U') (hv : MapsTo f V V') (hk : f ⁻¹' K' ⊆ K) (h : p + q = n)
    (a : (ofSubset (X := TopCat.of Y) U').singularCohomology intCoeff ℤ intCoeff p) :
    capOnSupport he hs h
        (TopPair.singularCohomologyMap (ofSubsetMap (TopCat.ofHom f) hu) p a) ≫
        TopPair.singularHomologyMap (ofSubsetMap (TopCat.ofHom f) hv) intCoeff q =
      localHomologyMap intCoeff f hk n ≫ capOnSupport he' hs' h a := by
  have hK : MapsTo f Kᶜ K'ᶜ := fun _ hx hy => hx (hk hy)
  have sq : ofSubsetMap (𝟙 (TopCat.of X)) hs ≫
      ofSubsetMap (TopCat.ofHom f) (hu.union_union hv) =
      ofSubsetMap (TopCat.ofHom f) hK ≫ ofSubsetMap (𝟙 (TopCat.of Y)) hs' :=
    ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by simp)
  unfold capOnSupport
  rw [Category.assoc, triadCap_naturality, ← Category.assoc,
    ← TopPair.singularHomologyMap_comp, sq, TopPair.singularHomologyMap_comp,
    Category.assoc, localHomologyMap_def]

end TopComb.EquivHopf
