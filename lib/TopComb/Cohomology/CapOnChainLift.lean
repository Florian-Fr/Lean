module

public import TopComb.Cohomology.CapBoundarySupports
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

@[expose] public section

/-! # Computing relative cap products on chain lifts -/

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe w v

namespace TopComb

/-- An absolute lift of a relative cycle computes the relative cap product
by capping with the pullback of the relative cocycle. -/
theorem simplicialRelativeCap_homologyπ_of_chain_lift {k : Type (max w v)} [CommRing k]
    (P : SSetPair.{w}) {R S T M N : ModuleCat.{max w v} k}
    (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) (p q n : ℕ) (h : p + q = n)
    (φ : ((P.chainComplex R).linearYonedaObj k M).cycles p)
    (c : (P.right.chainComplex T).X n) (z : (P.chainComplex T).cycles n)
    (hc : (P.chainComplexπ T).f n c = (P.chainComplex T).iCycles n z)
    (w : (P.right.chainComplex N).cycles q)
    (hw : simplicialCapChain (k := k) P.right u μ p q n h
        ((P.chainComplexπ R).f p ≫ ((P.chainComplex R).linearYonedaObj k M).iCycles p φ) c =
      (P.right.chainComplex N).iCycles q w) :
    simplicialRelativeCap P k u μ p q n h (((P.chainComplex R).linearYonedaObj k M).homologyπ p φ)
        ((P.chainComplex T).homologyπ n z) =
      (P.right.chainComplex N).homologyπ q w := by
  let D := simplicialRelativeAlexanderWhitneyDiagonal P u
  let a := P.right.chainComplexPairing μ
  have he := ConcreteCategory.congr_hom (simplicialRelativeCap_homologyπ P k u μ p q n h φ) z
  refine he.trans (congrArg (fun t => (P.right.chainComplex N).homologyπ q t) ?_)
  apply (P.right.chainComplex N).moduleCat_iCycles_injective
  have h1 := ConcreteCategory.congr_hom (TauCeti.ChainComplex.capCycles_i (k := k) D a p q n h φ) z
  have h2 := ConcreteCategory.congr_hom
    (chainComplexπ_simplicialRelativeCapChain P k u μ p q n h
      (((P.chainComplex R).linearYonedaObj k M).iCycles p φ)) c
  exact h1.trans ((congrArg (fun t => TauCeti.ChainComplex.capChain k D a p q n h
      (((P.chainComplex R).linearYonedaObj k M).iCycles p φ) t) hc.symm).trans (h2.trans hw))

end TopComb
