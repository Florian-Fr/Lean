module

public import TopComb.Index.EquivHopf.TriadCap
public import TopComb.Index.EquivHopf.LocalProduct

/-!
# Cap product along a closed subset of a zero section

The normal coordinate comes first in `F × N`. For `A ⊆ N` the cap product
takes homology supported on `{0} × A` to homology relative to `F × (N ∖ A)`.
Projecting to the base is an isomorphism on this last homology group.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopPair Set Module TauCeti
open CartesianMonoidalCategory

namespace TopComb.EquivHopf

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {F N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N]
  {p q n : ℕ}

omit [NormedSpace ℝ F] in
/-- Excision for the two open complements in the product. -/
theorem productCapExcisive {A : Set N} (hA : IsClosed A) :
    IsExcisiveTriad intCoeff ((fst (TopCat.of F) (TopCat.of N)) ⁻¹' {0}ᶜ)
      ((snd (TopCat.of F) (TopCat.of N)) ⁻¹' Aᶜ) :=
  isExcisiveTriad_of_isOpen intCoeff
    (isClosed_singleton.isOpen_compl.preimage continuous_fst)
    (hA.isOpen_compl.preimage continuous_snd)

/-- Project the cap of a local cycle at `(0,x)` by the pullback of the
normal class to local homology at `x`. -/
abbrev pointCapProj [T1Space N] (h : p + q = n) (x : N) (a : PointClass (0 : F) p)
    (z : ((pointPair ((0 : F), x)).singularHomology intCoeff n : ModuleCat ℤ)) :
    ((pointPair x).singularHomology intCoeff q : ModuleCat ℤ) :=
  TopPair.singularHomologyMap
    (ofSubsetMap (snd (TopCat.of F) (TopCat.of N)) (mapsTo_preimage _ {x}ᶜ)) intCoeff q
    (triadCap ℤ intMul.inv intMul.hom (productCapExcisive isClosed_singleton) p q n h
      (TopPair.singularCohomologyMap
        (ofSubsetMap (fst (TopCat.of F) (TopCat.of N)) (mapsTo_preimage _ {0}ᶜ)) p a)
      (TopPair.singularHomologyMap
        (ofSubsetMap (𝟙 (TopCat.of (F × N))) (point_compl_subset (0 : F) x)) intCoeff n z))

end TopComb.EquivHopf
