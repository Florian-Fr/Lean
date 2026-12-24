module

public import TopComb.EquivariantHomotopy.StableTheoryLie.SuspensionLinearity
public import TopComb.EquivariantHomotopy.StableTransfersLie.CohomologyPairs
public import TopComb.EquivariantHomotopy.StableTransfersLie.InducedActions
public import TopComb.EquivariantHomotopy.StableTransfersLie.OrbitCones
public import TopComb.EquivariantHomotopy.RationalFamiliesLie.CohomologyTransfers

/-!
# Cohomology theories with transfers from stable theories

The analogue of `TopComb.EquivariantHomotopy.StableTransfersLie.PairTransfers` for cohomology
theories (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.10, p. 285). Let `G` be a
compact Lie group and let `T` be a cohomology theory on the pointed `G`-spaces whose groups `T^n(X)`
are contravariant functors on the stable maps over the continuous representations of `G`. If `T`
satisfies excision for mapping cones, the theory `h^n(X, A) = T^n(C(A⁺ → X⁺))` on the pairs of
`G`-spaces is a cohomology theory with transfers: the restriction
`h^n(G/U × (X, A)) → h^n(G/K × (X, A))` is induced by `G/K → G/U`, and the transfer
`h^n(G/K × (X, A)) → h^n(G/U × (X, A))` is induced by the transfer map of `G/K → G/U`.

* `TopComb.UnstableCohomologyTheory.StemExtension`: extensions of a cohomology theory to stable
  maps.
* `TopComb.UnstableCohomologyTheory.StemExtension.orbitTransfers`: the transfers.
* `TopComb.StableCohomologyTheoryOver.orbitTransfers`: the transfers in the theories on pairs which
  belong to a stable equivariant cohomology theory.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology TauCeti Opposite

universe u v w

namespace TopComb

open AdmissibleReps StableClassesOver PointedGSpace GTopPair LieBurnsideRing
  UnstableHomologyTheory

namespace UnstableCohomologyTheory

/-- **An extension of a cohomology theory to stable maps** over a class `𝒜` of representations: the
functors `T^n` are extended to the stable maps, and the endomorphisms of the groups `T^n(X)` which
are given by the elements of `ω₀ᴳ` commute with the suspension isomorphisms. -/
structure StemExtension {G : Type v} [Group G] {C : ObjectProperty (PointedGSpace.{u} G)}
    (T : UnstableCohomologyTheory.{u, v, w} C) (𝒜 : AdmissibleReps G) where
  /-- The extension of the functor `T^n`. -/
  ext : ∀ n, StableExtensionOver 𝒜 (T.h n).rightOp
  stemMap_σ : ∀ n X hX (s : StableStemOver 𝒜),
    ((ext n).stemMap X s).unop ≫ T.σ n X hX =
      T.σ n X hX ≫ ((ext (n + 1)).stemMap ⟨_, hX⟩ s).unop

namespace StemExtension

section Maps

variable {G : Type u} [Group G] {T : UnstableCohomologyTheory.{u, u, w}
  (⊤ : ObjectProperty (PointedGSpace.{u} G))} {𝒜 : AdmissibleReps G} (E : T.StemExtension 𝒜)

/-- **The homomorphism `T^n(Y) → T^n(X)` of a stable map from `X` to `Y`**, as an additive function
of the stable map. -/
def stableInd (n : ℤ) (X Y : PointedGSpace.{u} G) :
    StableClassesOver 𝒜 X.smul_pt Y.smul_pt →+
      (T.h n).obj (op (topObj Y)) →+ (T.h n).obj (op (topObj X)) :=
  AddCommGrpCat.homAddEquiv.toAddMonoidHom.comp ((unopHom _ _).comp
    ((E.ext n).onStableHom isActionStable_top (T.isHalfExact isConeStable_top.point n)
      (topObj X) (topObj Y)))

variable {X Y Z : PointedGSpace.{u} G}

theorem stableInd_comp (n : ℤ) (z : StableClassesOver 𝒜 Y.smul_pt Z.smul_pt)
    (w : StableClassesOver 𝒜 X.smul_pt Y.smul_pt) (x : (T.h n).obj (op (topObj Z))) :
    E.stableInd n X Z (z ⊚ₛ w) x = E.stableInd n X Y w (E.stableInd n Y Z z x) :=
  congrArg (fun f ↦ f.unop.hom x)
    ((E.ext n).onStable_comp (X := topObj X) (Y := topObj Y) (Z := topObj Z) z w)

/-- The homomorphism of the class of a pointed `G`-map is the induced homomorphism. -/
theorem stableInd_ofMap (n : ℤ) (f : X ⟶ Y) (x : (T.h n).obj (op (topObj Y))) :
    E.stableInd n X Y (ofMap 𝒜 X.smul_pt Y.smul_pt (map f)) x = T.ind n (topHom f) x :=
  congrArg (fun f ↦ f.unop.hom x) ((E.ext n).onStable_ofMap (topHom f))

variable (X) in
/-- **The action of a commutative ring** `R` on `T^n(X)` which is given by a homomorphism
`R → ω₀ᴳ(X; X)`. -/
def ringAct {R : Type*} [CommRing R] (φ : R →+* StableClassesOver 𝒜 X.smul_pt X.smul_pt)
    (n : ℤ) : R →+* AddMonoid.End ((T.h n).obj (op (topObj X))) where
  __ := (E.stableInd n X X).comp φ.toAddMonoidHom
  map_one' := AddMonoidHom.ext fun x ↦ (congrArg (fun z ↦ E.stableInd n X X z x) φ.map_one).trans
    ((E.stableInd_ofMap n (𝟙 X) x).trans (T.ind_id n _ x))
  map_mul' r s := AddMonoidHom.ext fun x ↦ (congrArg (fun z ↦ E.stableInd n X X z x)
    ((congrArg φ (mul_comm r s)).trans (φ.map_mul s r))).trans (E.stableInd_comp n _ _ x)

theorem ringAct_apply {R : Type*} [CommRing R]
    (φ : R →+* StableClassesOver 𝒜 X.smul_pt X.smul_pt) (n : ℤ) (r : R)
    (x : (T.h n).obj (op (topObj X))) : E.ringAct X φ n r x = E.stableInd n X X (φ r) x := rfl

end Maps

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]
  {T : UnstableCohomologyTheory.{0, 0, w} (⊤ : ObjectProperty (PointedGSpace.{0} G))}
  (E : T.StemExtension (continuous G))

/-! ### The action of the Burnside ring -/

/-- **The action of the Burnside ring** `A(G)` on `T^n(X)`: the element `y` acts by the class of
`f ∧ id_X`, where `[f] ∈ ω₀ᴳ` is the image of `y` under `A(G) ≅ ω₀ᴳ`. -/
def burnsideAct (n : ℤ) (X : PointedGSpace.{0} G) :
    LieBurnsideRing G →+* AddMonoid.End ((T.h n).obj (op (topObj X))) :=
  E.ringAct X (burnsideClassHom X.smul_pt) n

theorem ind_burnsideAct (n : ℤ) {X Y : PointedGSpace.{0} G} (f : X ⟶ Y) (y : LieBurnsideRing G)
    (x : (T.h n).obj (op (topObj Y))) :
    T.ind n (topHom f) (E.burnsideAct n Y y x) = E.burnsideAct n X y (T.ind n (topHom f) x) := by
  have h1 := congrArg (fun z ↦ E.stableInd n X Y z x)
    (burnsideClassHom_comp y (ofMap (continuous G) X.smul_pt Y.smul_pt (map f)))
  refine (E.stableInd_ofMap n f _).symm.trans (Eq.trans ?_
    (congrArg (E.burnsideAct n X y) (E.stableInd_ofMap n f x)))
  exact (E.stableInd_comp n _ _ x).symm.trans (h1.trans (E.stableInd_comp n _ _ x))

/-- The suspension isomorphisms are linear over the Burnside ring. -/
theorem lineEquiv_burnsideAct (n : ℤ) (X : PointedGSpace.{0} G) (y : LieBurnsideRing G)
    (x : (T.h n).obj (op (topObj X))) :
    T.lineEquiv isConeStable_top n (topObj X) (E.burnsideAct n X y x) =
      E.burnsideAct (n + 1) ((suspension (TrivialRep G 1)).obj X) y
        (T.lineEquiv isConeStable_top n (topObj X) x) :=
  congrArg (fun f ↦ f.hom x) (E.stemMap_σ n (topObj X) trivial (burnsideStemEquivLie G y))

/-- The connecting homomorphisms of the pairs are linear over the Burnside ring. -/
theorem pairConnecting_burnsideAct (n : ℤ) (P : GTopPair G) (y : LieBurnsideRing G)
    (x : (T.h n).obj (op (topObj (ofSpace P.sub).coneSpace))) :
    T.pairConnecting n P (E.burnsideAct n (ofSpace P.sub).coneSpace y x) =
      E.burnsideAct (n + 1) P.coneSpace y (T.pairConnecting n P x) := by
  refine (congrArg (T.pairBoundary n P)
    (E.ind_burnsideAct n (StablePairs.spaceToCone P.sub) y x)).trans ?_
  refine (congrArg (T.ind (n + 1) (isConeStable_top.collapseHom (inclPlus P)))
    (E.lineEquiv_burnsideAct n _ y _)).trans ?_
  exact E.ind_burnsideAct (n + 1) (coneToLine P.plusIncl) y _

/-! ### The transfers -/

variable (hT : T.IsConeExcisive)

/-- **Cohomology theories with transfers** (T. tom Dieck, *Transformation Groups*, IV.10, p. 285):
the theory `h^n(X, A) = T^n(C(A⁺ → X⁺))` on the pairs of `G`-spaces, for a compact Lie group `G` and
a cohomology theory `T` whose groups are functors on stable maps. The transfer
`h^n(G/K × (X, A)) → h^n(G/U × (X, A))` is induced by the transfer map of `G/K → G/U`. -/
def orbitTransfers : (T.pairTheory hT).OrbitTransfers where
  act q P := E.burnsideAct q P.coneSpace
  map_act q _ _ f y x := E.ind_burnsideAct q (coneSpaceMap f) y x
  d_act q P y x := E.pairConnecting_burnsideAct q P y x
  orbitAct U q P := E.ringAct (orbitProd U P).coneSpace
    (orbitStemHom P.coneSpace.smul_pt (isInduced_orbitConeMap U P)) q
  map_orbitAct U q P Q f y x := by
    let F := coneSpaceMap (prodMap (𝟙 (ofSpace (G ⧸ U.toSubgroup))) f)
    have h1 := ofMap_comp_orbitStemHom (hx₀ := P.coneSpace.smul_pt) (hx₀' := Q.coneSpace.smul_pt)
      (isInduced_orbitConeMap U P) (isInduced_orbitConeMap U Q) (map (coneSpaceMap f)) (map F)
        (res_coneSpaceMap_comp_orbitConeMap U f) y
    have h2 := congrArg (fun z ↦ E.stableInd q _ _ z x) h1.symm
    refine (E.stableInd_ofMap q F _).symm.trans (Eq.trans ?_
      (congrArg _ (E.stableInd_ofMap q F x)))
    exact (E.stableInd_comp q _ _ x).symm.trans (h2.trans (E.stableInd_comp q _ _ x))
  ind {K U} _ q P := E.stableInd q (orbitProd U P).coneSpace (orbitProd K P).coneSpace
    (orbitTransfer P.coneSpace.smul_pt (isInduced_orbitConeMap U P)
      (orbitProd K P).coneSpace.smul_pt (orbitConeMap K P))
  map_ind {K U} _ q P Q f x := by
    let F := coneSpaceMap (prodMap (𝟙 (ofSpace (G ⧸ U.toSubgroup))) f)
    let FK := coneSpaceMap (prodMap (𝟙 (ofSpace (G ⧸ K.toSubgroup))) f)
    have h1 := ofMap_comp_orbitTransfer (hx₀ := P.coneSpace.smul_pt)
      (hx₀' := Q.coneSpace.smul_pt) (hzK := (orbitProd K P).coneSpace.smul_pt)
      (hzK' := (orbitProd K Q).coneSpace.smul_pt) (isInduced_orbitConeMap U P)
      (isInduced_orbitConeMap U Q) (orbitConeMap K P) (orbitConeMap K Q) (map (coneSpaceMap f))
      (map F) (res_coneSpaceMap_comp_orbitConeMap U f) (map FK)
      (res_coneSpaceMap_comp_orbitConeMap K f)
    have h2 := congrArg (fun z ↦ E.stableInd q _ _ z x) h1.symm
    refine (E.stableInd_ofMap q F _).symm.trans (Eq.trans ?_
      (congrArg _ (E.stableInd_ofMap q FK x)))
    exact (E.stableInd_comp q _ _ x).symm.trans (h2.trans (E.stableInd_comp q _ _ x))
  map_orbitProdMap_orbitAct {K U} hKU q P y x := by
    have h1 := orbitStemHom_comp_ofMap (hx₀ := P.coneSpace.smul_pt) hKU
      (isInduced_orbitConeMap U P) (isInduced_orbitConeMap K P)
      (map (coneSpaceMap (orbitProdMap hKU P))) (coneSpaceMap_orbitProdMap_orbitConeMap hKU) y
    have h2 := congrArg (fun z ↦ E.stableInd q _ _ z x) h1
    refine (E.stableInd_ofMap q _ _).symm.trans (Eq.trans ?_
      (congrArg _ (E.stableInd_ofMap q (coneSpaceMap (orbitProdMap hKU P)) x)))
    exact (E.stableInd_comp q _ _ x).symm.trans (h2.trans (E.stableInd_comp q _ _ x))
  ind_map_orbitProdMap {K U} hKU q P x := by
    have h1 := comp_orbitTransfer (hx₀ := P.coneSpace.smul_pt)
      (hzK := (orbitProd K P).coneSpace.smul_pt) (isInduced_orbitConeMap U P) (orbitConeMap K P)
      (map (coneSpaceMap (orbitProdMap hKU P))) (coneSpaceMap_orbitProdMap_orbitConeMap hKU)
    have h2 := congrArg (fun z ↦ E.stableInd q _ _ z x) h1
    refine (congrArg _ (E.stableInd_ofMap q (coneSpaceMap (orbitProdMap hKU P)) x)).symm.trans ?_
    exact (E.stableInd_comp q _ _ x).symm.trans h2

/-- **The element `y ∈ A(G)` acts on `h^n(G/U × (X, A))` as its restriction to `A(U)`.** -/
theorem isRestrictionCompatible_orbitTransfers :
    (E.orbitTransfers hT).IsRestrictionCompatible := fun U q P y x ↦
  congrArg (fun z ↦ E.stableInd q _ _ z x) (orbitStemHom_resSubgroup
    (hx₀ := P.coneSpace.smul_pt) (isInduced_orbitConeMap U P) y).symm

end StemExtension

end UnstableCohomologyTheory

/-! ### Stable cohomology theories -/

namespace StableCohomologyTheoryOver

section Extension

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type*} [AddCommGroup A] (T : StableCohomologyTheoryOver.{u, v, w} 𝒜 C A)

/-- The endomorphisms given by `ω₀ᴳ` for equal degrees. -/
theorem stemMap_eqToHom (hC : IsSuspensionStableOver 𝒜 C) {a b : A} (h : a = b)
    (X : C.FullSubcategory) (s : StableStemOver 𝒜) :
    ((T.extension hC a).stemMap X s).unop ≫ (eqToHom (congrArg T.h h)).app (op X) =
      (eqToHom (congrArg T.h h)).app (op X) ≫ ((T.extension hC b).stemMap X s).unop := by
  subst h
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- **The unstable theories `h^{a+n}`, `n ∈ ℤ`, in a stable equivariant cohomology theory** are
functors on stable maps. -/
def stemExtension (hC : IsSuspensionStableOver 𝒜 C)
    (hC' : ∀ X, C X → C ((suspension (TrivialRep G 1)).obj X)) (a : A) :
    (T.unstable a).StemExtension 𝒜 where
  ext n := T.extension hC (a + T.ι n)
  stemMap_σ n X hX s := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (T.stemMap_σ hC hC' (a + T.ι n) X s)).trans ((Category.assoc _ _ _).trans ?_))
    refine (congrArg (_ ≫ ·) (T.stemMap_eqToHom hC (by rw [map_add, add_assoc]) ⟨_, hX⟩ s)).trans ?_
    exact (Category.assoc _ _ _).symm

end Extension

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]
  {A : Type*} [AddCommGroup A] (T : StableCohomologyTheoryOver.{0, 0, w} (continuous G)
  (⊤ : ObjectProperty (PointedGSpace.{0} G)) A) (a : A) (hT : (T.unstable a).IsConeExcisive)

/-- **The transfers in a stable equivariant cohomology theory** of a compact Lie group: if the
unstable theory `h^{a+n}`, `n ∈ ℤ`, satisfies excision for mapping cones, the theory on pairs which
belongs to it is a theory with transfers. -/
def orbitTransfers : ((T.unstable a).pairTheory hT).OrbitTransfers :=
  (T.stemExtension (fun _ _ _ _ ↦ trivial) (fun _ _ ↦ trivial) a).orbitTransfers hT

theorem isRestrictionCompatible_orbitTransfers :
    (T.orbitTransfers a hT).IsRestrictionCompatible :=
  UnstableCohomologyTheory.StemExtension.isRestrictionCompatible_orbitTransfers _ _

end StableCohomologyTheoryOver

end TopComb
