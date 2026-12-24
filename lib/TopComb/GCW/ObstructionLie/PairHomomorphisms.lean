module

public import TopComb.GCW.DifferenceTransport

/-!
# Homomorphisms on the homology of a pair defined by maps

Let `(P, Q)` be a pair of spaces and `Y` a space. A map `f : Q → Y` defines the homomorphism
`f_* ∘ ∂ : Hₙ₊₁(P, Q) → Hₙ(Y)`, and two maps `f, g : P → Y` which agree on `Q` define a homomorphism
`Hₙ(P, Q) → Hₙ(Y)`, induced by the difference of the singular chain maps. The rules for composition
and addition in this file are used for the pairs of skeleta in the obstruction theory of
T. tom Dieck, *Transformation Groups*, II.3.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace TopComb.RelGCWComplex.PairDifference

variable {P Q : TopPair.{0}} {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The boundary homomorphism `Hₙ₊₁(P, Q) → Hₙ(Q)`. -/
def subspaceBoundary (P : TopPair.{0}) (n : ℕ) :
    P.singularHomology (ModuleCat.of ℤ ℤ) (n + 1) ⟶
      (TopCat.toSSet.obj P.snd).homology (ModuleCat.of ℤ ℤ) n :=
  P.singularHomologyδ (ModuleCat.of ℤ ℤ) (n + 1) n rfl

/-- The projection `Hₙ(P) → Hₙ(P, Q)`. -/
def ambientProjection (P : TopPair.{0}) (n : ℕ) :
    (TopCat.toSSet.obj P.fst).homology (ModuleCat.of ℤ ℤ) n ⟶
      P.singularHomology (ModuleCat.of ℤ ℤ) n :=
  P.singularHomologyπ (ModuleCat.of ℤ ℤ) n

/-- The composite of two consecutive maps in the long exact sequence of a pair vanishes. -/
theorem ambientProjection_boundary (P : TopPair.{0}) (n : ℕ) :
    ambientProjection P (n + 1) ≫ subspaceBoundary P n = 0 :=
  P.singularHomologyπ_comp_singularHomologyδ (ModuleCat.of ℤ ℤ) (n + 1) n

/-- The boundary followed by the homology of the inclusion of the subspace vanishes. -/
theorem subspaceBoundary_map (P : TopPair.{0}) (n : ℕ) : subspaceBoundary P n ≫
    SSet.homologyMap (TopCat.toSSet.map P.map) (ModuleCat.of ℤ ℤ) n = 0 :=
  TopPair.singularHomologyδ_comp _ _ _ _

/-- Naturality of the boundary for maps of pairs. -/
theorem subspaceBoundary_naturality (φ : P ⟶ Q) (n : ℕ) :
    TopPair.singularHomologyMap φ (ModuleCat.of ℤ ℤ) (n + 1) ≫ subspaceBoundary Q n =
      subspaceBoundary P n ≫
        SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd φ)) (ModuleCat.of ℤ ℤ) n :=
  (TopPair.singularHomologyδ_naturality (R := ModuleCat.of ℤ ℤ) φ (n + 1) n).symm

/-- The homomorphism `f_* ∘ ∂ : Hₙ₊₁(P, Q) → Hₙ(Q) → Hₙ(Y)` of a map `f : Q → Y`. -/
def boundaryHom (P : TopPair.{0}) (f : P.snd ⟶ TopCat.of Y) (n : ℕ) :
    P.singularHomology (ModuleCat.of ℤ ℤ) (n + 1) ⟶
      (TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of ℤ ℤ) n :=
  subspaceBoundary P n ≫ SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of ℤ ℤ) n

/-- The homomorphism `Hₙ(P, Q) → Hₙ(Y)` of two maps on `P` which agree on `Q`. -/
def differenceMap (P : TopPair.{0}) (f g : P.fst ⟶ TopCat.of Y) (e : P.map ≫ f = P.map ≫ g)
    (n : ℕ) : P.singularHomology (ModuleCat.of ℤ ℤ) n ⟶
      (TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of ℤ ℤ) n :=
  HomologicalComplex.homologyMap (chains ℤ P f g e) n

/-- The homomorphism of a map vanishes on the homology of the ambient space. -/
theorem ambientProjection_boundaryHom (f : P.snd ⟶ TopCat.of Y) (n : ℕ) :
    ambientProjection P (n + 1) ≫ boundaryHom P f n = 0 := by
  unfold boundaryHom
  rw [← Category.assoc, ambientProjection_boundary, zero_comp]

/-- The homomorphism of a map which extends to `P` vanishes. -/
theorem boundaryHom_extends (f : P.fst ⟶ TopCat.of Y) (n : ℕ) :
    boundaryHom P (P.map ≫ f) n = 0 := by
  unfold boundaryHom
  rw [Functor.map_comp, SSet.homologyMap_comp, ← Category.assoc, subspaceBoundary_map,
    zero_comp]

/-- Homotopic maps on the subspace give the same homomorphism on relative homology. -/
theorem boundaryHom_homotopy {f g : P.snd ⟶ TopCat.of Y} (H : f.hom.Homotopy g.hom) (n : ℕ) :
    boundaryHom P f n = boundaryHom P g n := by
  have H' : TopCat.Homotopy f g := H
  exact congrArg (_ ≫ ·) ((H'.toSSet.chainComplexMap (ModuleCat.of ℤ ℤ)).homologyMap_eq n)

/-- Naturality in the pair of the boundary followed by a map on the subspace. -/
theorem boundaryHom_precomp (φ : P ⟶ Q) (f : Q.snd ⟶ TopCat.of Y) (n : ℕ) :
    TopPair.singularHomologyMap φ (ModuleCat.of ℤ ℤ) (n + 1) ≫ boundaryHom Q f n =
      boundaryHom P (TopPair.Hom.snd φ ≫ f) n := by
  unfold boundaryHom
  rw [Functor.map_comp, SSet.homologyMap_comp, ← Category.assoc, ← Category.assoc,
    subspaceBoundary_naturality]

/-- Naturality in the target of the boundary followed by a map on the subspace. -/
theorem boundaryHom_postcomp (f : P.snd ⟶ TopCat.of Y) (k : TopCat.of Y ⟶ TopCat.of Z) (n : ℕ) :
    boundaryHom P (f ≫ k) n =
      boundaryHom P f n ≫ SSet.homologyMap (TopCat.toSSet.map k) (ModuleCat.of ℤ ℤ) n := by
  unfold boundaryHom
  rw [Functor.map_comp, SSet.homologyMap_comp, Category.assoc]

/-- Naturality of the difference in the pair. -/
theorem differenceMap_precomp (φ : P ⟶ Q) (f g : Q.fst ⟶ TopCat.of Y) (e : Q.map ≫ f = Q.map ≫ g)
    (e' : P.map ≫ TopPair.Hom.fst φ ≫ f = P.map ≫ TopPair.Hom.fst φ ≫ g) (n : ℕ) :
    TopPair.singularHomologyMap φ (ModuleCat.of ℤ ℤ) n ≫ differenceMap Q f g e n =
      differenceMap P (TopPair.Hom.fst φ ≫ f) (TopPair.Hom.fst φ ≫ g) e' n :=
  precomp_homology ℤ φ f g e _ _ e' rfl rfl n

/-- Naturality of the difference in the target. -/
theorem differenceMap_postcomp (f g : P.fst ⟶ TopCat.of Y) (k : TopCat.of Y ⟶ TopCat.of Z)
    (e : P.map ≫ f = P.map ≫ g) (e' : P.map ≫ f ≫ k = P.map ≫ g ≫ k) (n : ℕ) :
    differenceMap P (f ≫ k) (g ≫ k) e' n =
      differenceMap P f g e n ≫
        SSet.homologyMap (TopCat.toSSet.map k) (ModuleCat.of ℤ ℤ) n := by
  have he : chains ℤ P (f ≫ k) (g ≫ k) e' = chains ℤ P f g e ≫
      SSet.chainComplexMap (TopCat.toSSet.map k) (ModuleCat.of ℤ ℤ) := by
    erw [← cancel_epi (P.singularChainComplexπ (ModuleCat.of ℤ ℤ)), ← Category.assoc, π_chains,
      π_chains, Preadditive.sub_comp, chainComplexMap_comp_chainComplexMap,
      chainComplexMap_comp_chainComplexMap]
    rfl
  exact (congrArg (HomologicalComplex.homologyMap · n) he).trans
    (HomologicalComplex.homologyMap_comp _ _ n)

/-- Differences of maps which agree on the subspace are additive. -/
theorem differenceMap_add (f g h : P.fst ⟶ TopCat.of Y) (e : P.map ≫ f = P.map ≫ g)
    (e' : P.map ≫ g = P.map ≫ h) (n : ℕ) :
    differenceMap P f g e n + differenceMap P g h e' n =
      differenceMap P f h (e.trans e') n := by
  have hc : chains ℤ P f g e + chains ℤ P g h e' = chains ℤ P f h (e.trans e') := by
    rw [← cancel_epi (P.singularChainComplexπ (ModuleCat.of ℤ ℤ)), Preadditive.comp_add, π_chains,
      π_chains, π_chains]
    exact sub_add_sub_cancel _ _ _
  exact (HomologicalComplex.homologyMap_add _ _ n).symm.trans
    (congrArg (HomologicalComplex.homologyMap · n) hc)

/-- The difference of a map with itself vanishes. -/
theorem differenceMap_self (f : P.fst ⟶ TopCat.of Y) (n : ℕ) : differenceMap P f f rfl n = 0 :=
  add_left_cancel ((differenceMap_add f f f rfl rfl n).trans (add_zero _).symm)

/-- The differential of a cellular complex composed with the homomorphism of a difference: here the
subspace of `Q` is mapped to the ambient space of `P`. -/
theorem boundary_differenceMap (δ : Q.snd ⟶ P.fst) (f g : P.fst ⟶ TopCat.of Y)
    (e : P.map ≫ f = P.map ≫ g) (n : ℕ) :
    (subspaceBoundary Q n ≫ SSet.homologyMap (TopCat.toSSet.map δ) (ModuleCat.of ℤ ℤ) n ≫
        ambientProjection P n) ≫ differenceMap P f g e n =
      boundaryHom Q (δ ≫ f) n - boundaryHom Q (δ ≫ g) n := by
  have h : ambientProjection P n ≫ differenceMap P f g e n =
      SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of ℤ ℤ) n -
        SSet.homologyMap (TopCat.toSSet.map g) (ModuleCat.of ℤ ℤ) n := π_homology ℤ f g e n
  unfold boundaryHom
  rw [Category.assoc, Category.assoc, h, Preadditive.comp_sub, Preadditive.comp_sub,
    Functor.map_comp, Functor.map_comp, SSet.homologyMap_comp, SSet.homologyMap_comp]

end TopComb.RelGCWComplex.PairDifference
