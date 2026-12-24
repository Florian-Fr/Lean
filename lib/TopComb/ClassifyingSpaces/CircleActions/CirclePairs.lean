module

public import TopComb.ClassifyingSpaces.CircleActions.EulerClass
public import TopComb.ClassifyingSpaces.CircleActions.RelativeCohomologyModule
public import TopComb.Cohomology.CircleRelativeFixed

/-!
# The localization theorem for pairs of circle spaces

Let the circle act on `X` and let `A ⊆ X` be an invariant subspace. The total cohomology
`H^*_G(X, A; K)`, `G = S¹`, is a module over `H^*(BG; K)`, and the maps in the long exact sequence
of the pair of Borel constructions are linear. If the restrictions `H^*_G(X) → H^*_G(X^G)` and
`H^*_G(A) → H^*_G(A^G)` are isomorphisms after inverting `t`, then so is
`H^*_G(X, A) → H^*_G(X^G, A^G)`, by the five lemma.

* `TopComb.CirclePairs.borelPairMap`, `TopComb.CirclePairs.underlyingPairMap`: the maps of pairs
  of an equivariant map;
* `TopComb.CirclePairs.borelTriangle`: the exact triangle over `H^*(BG; K)`;
* `TopComb.CirclePairs.powerLocalIso_fixedPair`: the localization theorem for pairs.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti DirectSum MulAction

namespace TopComb.CirclePairs

open CircleBorel
open CircleRelative (incl projection underlying fixed)

/-! ### Maps of pairs -/

section Maps

variable {X Y Z : Type} [TopologicalSpace X] [MulAction Circle X] [TopologicalSpace Y]
  [MulAction Circle Y] [TopologicalSpace Z] [MulAction Circle Z] {A : SubMulAction Circle X}
  {B : SubMulAction Circle Y} {C : SubMulAction Circle Z}

/-- The restriction `A → B` of an equivariant map `f : X → Y` with `f(A) ⊆ B`. -/
def restrictMap (f : EquivariantMap Circle X Y) (h : ∀ x ∈ A, f x ∈ B) :
    EquivariantMap Circle A B where
  toFun x := ⟨f x, h x x.2⟩
  continuous_toFun := by fun_prop
  map_smul' g x := Subtype.ext (f.map_smul' g x)

/-- The map of the underlying pairs of spaces of an equivariant map `f : X → Y` with `f(A) ⊆ B`. -/
def underlyingPairMap (f : EquivariantMap Circle X Y) (h : ∀ x ∈ A, f x ∈ B) :
    underlying A ⟶ underlying B :=
  TopPair.ofHom (X := underlying A) (Y := underlying B) (TopCat.ofHom f.toContinuousMap)
    (TopCat.ofHom (restrictMap f h).toContinuousMap) rfl

variable [ContinuousSMul Circle X] [ContinuousSMul Circle Y] [ContinuousSMul Circle Z]

/-- The map of the pairs of Borel constructions of an equivariant map `f : X → Y` with
`f(A) ⊆ B`. -/
def borelPairMap (f : EquivariantMap Circle X Y) (h : ∀ x ∈ A, f x ∈ B) :
    CircleRelative.borel A ⟶ CircleRelative.borel B :=
  TopPair.ofHom (X := CircleRelative.borel A) (Y := CircleRelative.borel B)
    (TopCat.ofHom (borelInduced f))
    (TopCat.ofHom (borelInduced (restrictMap f h)))
    (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

/-- The maps of pairs of Borel constructions are functorial. -/
theorem borelPairMap_comp (f : EquivariantMap Circle X Y) (h : ∀ x ∈ A, f x ∈ B)
    (g : EquivariantMap Circle Y Z) (h' : ∀ y ∈ B, g y ∈ C) :
    borelPairMap (g.comp f) (fun x hx ↦ h' _ (h x hx)) = borelPairMap f h ≫ borelPairMap g h' :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

/-- For a trivial action: the projection of the pair of Borel constructions to the pair. -/
def projectionPair (A : SubMulAction Circle X) (hX : ∀ (g : Circle) (x : X), g • x = x) :
    CircleRelative.borel A ⟶ underlying A :=
  TopPair.ofHom (X := CircleRelative.borel A) (Y := underlying A) (TopCat.ofHom (projection hX))
    (TopCat.ofHom (projection (X := A) fun g a ↦ Subtype.ext (hX g a)))
    (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

end Maps

/-! ### The module structure over the cohomology of the classifying space -/

section Module

variable (K : Type) [CommRing K]

/-- The cohomology ring `H^*(BG; K)`, `G = S¹`. -/
abbrev BaseRing : Type := CohomologyRing K (TopCat.of (MilnorJoin.Base Circle))

/-- The generator `c ∈ H²(BG; K)` as an element of the cohomology ring. -/
abbrev chern : BaseRing K := cohomologyOf 2 (circleChern K)

variable {X : Type} [TopologicalSpace X] [MulAction Circle X]

/-- The power `c ^ r` acts on `H^*_G(X; K)` as multiplication by `t ^ r`. -/
theorem chern_pow_smul (r : ℕ) (x : CohomologyRing K (TopCat.of (Base X))) :
    chern K ^ r • x = baseClass K X ^ r * x := by
  rw [baseAlgebra_smul_def, map_pow, cohomologyRingMap_of]
  rfl

/-- The class `c` acts on `H^*_G(X; K)` as multiplication by `t`. -/
theorem chern_smul (x : CohomologyRing K (TopCat.of (Base X))) :
    chern K • x = baseClass K X * x := by
  rw [baseAlgebra_smul_def, cohomologyRingMap_of]
  rfl

variable [ContinuousSMul Circle X] (A : SubMulAction Circle X)

/-- The pullback `H^*(BG; K) → H^*_G(X; K)`, with values in the ring that acts on
`H^*_G(X, A; K)`. -/
def pairScalar : BaseRing K →+* CohomologyRing K (CircleRelative.borel A).fst :=
  (cohomologyRingMap (K := K) (TopCat.ofHom (baseProj X))).toRingHom

/-- **The** `H^*(BG; K)`**-module** `H^*_G(X, A; K)`. -/
instance baseModule : Module (BaseRing K) (PairCohomology.Total K (CircleRelative.borel A)) :=
  Module.compHom _ (pairScalar K A)

/-- The action of `H^*(BG; K)` is the relative cup product with the pulled back class. -/
theorem baseModule_smul_def (r : BaseRing K) (x : PairCohomology.Total K (CircleRelative.borel A)) :
    r • x = pairScalar K A r • x := rfl

/-- The actions of `H^*(BG; K)` and of `K` commute. -/
instance baseModule_smulCommClass :
    SMulCommClass (BaseRing K) K (PairCohomology.Total K (CircleRelative.borel A)) :=
  ⟨fun r k x ↦ by rw [baseModule_smul_def, baseModule_smul_def, smul_comm]⟩

/-- The map `H^*_G(X, A; K) → H^*_G(X; K)`. -/
def pairForget : PairCohomology.Total K (CircleRelative.borel A) →ₗ[K]
    CohomologyRing K (TopCat.of (Base X)) :=
  PairCohomology.forget K (CircleRelative.borel A)

/-- The connecting map `H^*_G(A; K) → H^*_G(X, A; K)`. -/
def pairDelta : CohomologyRing K (TopCat.of (Base A)) →ₗ[K]
    PairCohomology.Total K (CircleRelative.borel A) :=
  PairCohomology.delta K (CircleRelative.borel A)

/-- Exactness of `H^*_G(X, A; K) → H^*_G(X; K) → H^*_G(A; K)`. -/
theorem exact_pairForget : Function.Exact (pairForget K A)
    (cohomologyRingMap (K := K) (TopCat.ofHom (incl A))) :=
  PairCohomology.exact_forget (P := CircleRelative.borel A)

/-- Exactness of `H^*_G(X; K) → H^*_G(A; K) → H^*_G(X, A; K)`. -/
theorem exact_pairRestrict : Function.Exact
    (cohomologyRingMap (K := K) (TopCat.ofHom (incl A))) (pairDelta K A) :=
  PairCohomology.exact_restrict (P := CircleRelative.borel A)

/-- Exactness of `H^*_G(A; K) → H^*_G(X, A; K) → H^*_G(X; K)`. -/
theorem exact_pairDelta : Function.Exact (pairDelta K A) (pairForget K A) :=
  PairCohomology.exact_delta (P := CircleRelative.borel A)

/-- The map `H^*_G(X, A; K) → H^*_G(X; K)` is linear over `H^*(BG; K)`. -/
theorem pairForget_smul (r : BaseRing K) (x : PairCohomology.Total K (CircleRelative.borel A)) :
    pairForget K A (r • x) = r • pairForget K A x :=
  PairCohomology.forget_smul (pairScalar K A r) x

/-- The connecting map `H^*_G(A; K) → H^*_G(X, A; K)` is linear over `H^*(BG; K)`. -/
theorem pairDelta_smul (r : BaseRing K) (y : CohomologyRing K (TopCat.of (Base A))) :
    pairDelta K A (r • y) = r • pairDelta K A y := by
  have h : TopCat.ofHom (incl A) ≫ TopCat.ofHom (baseProj X) = TopCat.ofHom (baseProj A) :=
    TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl
  have h' := PairCohomology.smul_delta_of_odd_eq_zero (K := K) (P := CircleRelative.borel A)
    (TopCat.ofHom (baseProj X)) (fun _ hn ↦ subsingleton_cohomology_circle_of_odd K hn) r y
  refine Eq.trans ?_ h'.symm
  rw [baseAlgebra_smul_def, ← h]
  rfl

/-- The exact triangle of the total cohomology of a pair. -/
def cohomologyTriangle (P : TopPair.{0}) : ExactTriangle K (PairCohomology.Total K P)
    (CohomologyRing K P.fst) (CohomologyRing K P.snd) where
  j := PairCohomology.forget K P
  i := (cohomologyRingMap (K := K) P.map).toLinearMap
  d := PairCohomology.delta K P
  exact_ji := PairCohomology.exact_forget
  exact_id := PairCohomology.exact_restrict
  exact_dj := PairCohomology.exact_delta

/-- The map `H^*_G(X; K) → H^*_G(Y; K)` of an equivariant map, as an `H^*(BG; K)`-linear map. -/
def borelPull {X Y : Type} [TopologicalSpace X] [MulAction Circle X] [TopologicalSpace Y]
    [MulAction Circle Y] (f : EquivariantMap Circle Y X) :
    CohomologyRing K (TopCat.of (Base X)) →ₗ[BaseRing K] CohomologyRing K (TopCat.of (Base Y)) where
  toFun := cohomologyRingMap (TopCat.ofHom (borelInduced f))
  map_add' := map_add _
  map_smul' r x := by
    rw [baseAlgebra_smul_def, map_mul, RingHom.id_apply, baseAlgebra_smul_def,
      ← cohomologyRingMap_comp]
    exact congrArg (fun φ ↦ cohomologyRingMap (K := K) φ r * _)
      (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

/-- **The exact triangle over** `H^*(BG; K)` of the pair of Borel constructions. -/
def borelTriangle : ExactTriangle (BaseRing K) (PairCohomology.Total K (CircleRelative.borel A))
    (CohomologyRing K (TopCat.of (Base X))) (CohomologyRing K (TopCat.of (Base A))) where
  j :=
    { toFun := pairForget K A
      map_add' := map_add _
      map_smul' := pairForget_smul K A }
  i :=
    { toFun := cohomologyRingMap (TopCat.ofHom (incl A))
      map_add' := map_add _
      map_smul' := (borelPull K (Volovikov.subMulActionIncl A)).map_smul' }
  d :=
    { toFun := pairDelta K A
      map_add' := map_add _
      map_smul' := pairDelta_smul K A }
  exact_ji := exact_pairForget K A
  exact_id := exact_pairRestrict K A
  exact_dj := exact_pairDelta K A

variable {K A} {Y : Type} [TopologicalSpace Y] [MulAction Circle Y] [ContinuousSMul Circle Y]
  {B : SubMulAction Circle Y}

/-- The map `H^*_G(Y, B; K) → H^*_G(X, A; K)` of an equivariant map of pairs is linear over
`H^*(BG; K)`. -/
theorem borelPairMap_smul (f : EquivariantMap Circle X Y) (h : ∀ x ∈ A, f x ∈ B) (r : BaseRing K)
    (x : PairCohomology.Total K (CircleRelative.borel B)) :
    PairCohomology.map (borelPairMap f h) (r • x) = r • PairCohomology.map (borelPairMap f h) x :=
  PairCohomology.map_smul_over (borelPairMap f h) (TopCat.ofHom (baseProj Y))
    (TopCat.ofHom (baseProj X)) (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl) r x

variable (K) in
/-- The map `H^*_G(Y, B; K) → H^*_G(X, A; K)` of an equivariant map of pairs, as a linear map over
`H^*(BG; K)`. -/
def borelPairPull (f : EquivariantMap Circle X Y) (h : ∀ x ∈ A, f x ∈ B) :
    PairCohomology.Total K (CircleRelative.borel B) →ₗ[BaseRing K]
      PairCohomology.Total K (CircleRelative.borel A) where
  toFun := PairCohomology.map (borelPairMap f h)
  map_add' := map_add _
  map_smul' := borelPairMap_smul f h

/-- **The five lemma for localization.** If an equivariant map of pairs `(X, A) → (Y, B)` induces
isomorphisms after inverting `c` for `X → Y` and for `A → B`, then also for the pairs. -/
theorem powerLocalIso_borelPairPull (f : EquivariantMap Circle X Y) (h : ∀ x ∈ A, f x ∈ B)
    (hX : PowerLocalIso (chern K) (borelPull K f))
    (hA : PowerLocalIso (chern K) (borelPull K (restrictMap f h))) :
    PowerLocalIso (chern K) (borelPairPull K f h) := by
  refine ExactTriangle.powerLocalIso (borelTriangle K B) (borelTriangle K A)
    (fun x ↦ PairCohomology.forget_map (borelPairMap f h) x) (fun x ↦ ?_)
    (fun x ↦ (PairCohomology.map_delta (borelPairMap f h) x).symm) hX hA
  change cohomologyRingMap _ (cohomologyRingMap _ x) = cohomologyRingMap _ (cohomologyRingMap _ x)
  rw [← cohomologyRingMap_comp, ← cohomologyRingMap_comp]
  exact congrArg (fun φ ↦ cohomologyRingMap (K := K) φ x)
    (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

end Module

/-! ### The fixed pair -/

section Fixed

variable {K : Type} [CommRing K] {X : Type} [TopologicalSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] (A : SubMulAction Circle X)

omit [ContinuousSMul Circle X] in
/-- The inclusion of the fixed point set maps `X^G ∩ A` to `A`. -/
theorem fixedInclusion_mem (x : fixedSetSubMulAction Circle X) (hx : x ∈ fixed A) :
    CircleEuler.fixedInclusion X x ∈ A := hx

/-- The identification of `X^G ∩ A` with the fixed point set of `A`. -/
def fixedPairEquiv : EquivariantMap Circle (fixed A) (fixedSetSubMulAction Circle A) where
  toFun x := ⟨⟨x.1.1, x.2⟩, fun g ↦ Subtype.ext (x.1.2 g)⟩
  continuous_toFun := by fun_prop
  map_smul' _ _ := rfl

/-- The inverse of the identification of `X^G ∩ A` with the fixed point set of `A`. -/
def fixedPairEquivSymm : EquivariantMap Circle (fixedSetSubMulAction Circle A) (fixed A) where
  toFun x := ⟨⟨x.1.1, fun g ↦ congrArg Subtype.val (x.2 g)⟩, x.1.2⟩
  continuous_toFun := by fun_prop
  map_smul' _ _ := rfl

omit [ContinuousSMul Circle X] in
/-- The identification of `X^G ∩ A` with `A^G` induces an isomorphism of Borel cohomology. -/
theorem bijective_borelPull_fixedPairEquiv :
    Function.Bijective (borelPull K (fixedPairEquiv A)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨borelPull K (fixedPairEquivSymm A), fun x ↦ ?_,
    fun x ↦ ?_⟩
  · refine (cohomologyRingMap_comp (K := K) _ _ x).symm.trans (Eq.trans ?_ (cohomologyRingMap_id x))
    exact congrArg (fun φ ↦ cohomologyRingMap (K := K) φ x)
      (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)
  · refine (cohomologyRingMap_comp (K := K) _ _ x).symm.trans (Eq.trans ?_ (cohomologyRingMap_id x))
    exact congrArg (fun φ ↦ cohomologyRingMap (K := K) φ x)
      (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

variable {A}

omit [ContinuousSMul Circle X] in
/-- The localization theorem for the fixed point set, in the language of modules over
`H^*(BG; K)`. -/
theorem powerLocalIso_of_isCircleLocalIso
    (h : IsCircleLocalIso K (fixedSetSubMulAction Circle X)) :
    PowerLocalIso (chern K) (borelPull K (CircleEuler.fixedInclusion X)) := by
  obtain ⟨r, h₁, h₂⟩ := h
  rw [← CircleEuler.borelInduced_fixedInclusion] at h₁ h₂
  refine ⟨r, fun x hx ↦ (chern_pow_smul K r x).trans (h₁ x hx), fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := h₂ y
  exact ⟨x, hx.trans (chern_pow_smul K r y).symm⟩

/-- **The localization theorem for pairs.** If the localization theorem holds for the fixed point
sets of `X` and of `A`, then the restriction `H^*_G(X, A; K) → H^*_G(X^G, A^G; K)` is an isomorphism
after inverting `t`. -/
theorem powerLocalIso_fixedPair (hX : IsCircleLocalIso K (fixedSetSubMulAction Circle X))
    (hA : IsCircleLocalIso K (fixedSetSubMulAction Circle A)) :
    PowerLocalIso (chern K)
      (borelPairPull K (CircleEuler.fixedInclusion X) (fixedInclusion_mem A)) := by
  refine powerLocalIso_borelPairPull _ _ (powerLocalIso_of_isCircleLocalIso hX) ?_
  have h := (powerLocalIso_of_isCircleLocalIso hA).comp_bijective
    (bijective_borelPull_fixedPairEquiv A)
  convert h using 1
  refine LinearMap.ext fun x ↦ ?_
  refine Eq.trans ?_ (cohomologyRingMap_comp (K := K) _ _ x)
  exact congrArg (fun φ ↦ cohomologyRingMap (K := K) φ x)
    (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

end Fixed

end TopComb.CirclePairs
