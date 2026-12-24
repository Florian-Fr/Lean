module

public import TopComb.EquivariantHomotopy.StableTheoryLie.PairTheory
public import TopComb.EquivariantHomotopy.StableTransfersLie.InducedActions
public import TopComb.EquivariantHomotopy.StableTransfersLie.OrbitCones
public import TopComb.EquivariantHomotopy.StableTransfersLie.StemExtensions

/-!
# Homology theories with transfers from stable theories

Let `G` be a compact Lie group and let `T` be a homology theory on the pointed `G`-spaces whose
groups `T_n(X)` are functors on the stable maps over the continuous representations of `G`, see
`TopComb.UnstableHomologyTheory.StemExtension`. If `T` satisfies excision for mapping cones, then
the theory `h_n(X, A) = T_n(C(A⁺ → X⁺))` on the pairs of `G`-spaces is a homology theory with
transfers in the sense of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.10, p. 285.

* `TopComb.UnstableHomologyTheory.StemExtension.orbitTransfers`: **the transfers**: `A(G)` acts on
  `h_n(X, A)` by the isomorphism `A(G) ≅ ω₀ᴳ`, the ring `A(U)` acts on `h_n(G/U × (X, A))` by the
  isomorphism of II.(6.9), and the restriction `h_n(G/U × (X, A)) → h_n(G/K × (X, A))` is induced by
  the transfer map of `G/K → G/U`. The conditions of the definition contain the formulas (10.1) and
  (10.2).
* `TopComb.UnstableHomologyTheory.StemExtension.isRestrictionCompatible_orbitTransfers`: the
  element `y ∈ A(G)` acts on `h_n(G/U × (X, A))` as its restriction to `A(U)`.
* `TopComb.stablePairTheoryTransfers`, `TopComb.stableHomotopyPairsTransfers`: the transfers in the
  stable homotopy groups `ω_nᴳ(K; (X, A))` and `ω_nᴳ(X, A)`.
* `TopComb.StableHomologyTheoryOver.orbitTransfers`: the transfers in the theories on pairs which
  belong to a stable equivariant homology theory.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology TauCeti

universe w

namespace TopComb

open AdmissibleReps StableClassesOver PointedGSpace GTopPair LieBurnsideRing

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

namespace UnstableHomologyTheory.StemExtension

variable {T : UnstableHomologyTheory.{0, 0, w} (⊤ : ObjectProperty (PointedGSpace.{0} G))}
  (E : T.StemExtension (continuous G))

/-! ### The action of the Burnside ring -/

/-- **The action of the Burnside ring** `A(G)` on `T_n(X)`: the element `y` acts by the class of
`f ∧ id_X`, where `[f] ∈ ω₀ᴳ` is the image of `y` under `A(G) ≅ ω₀ᴳ`. -/
def burnsideAct (n : ℤ) (X : PointedGSpace.{0} G) :
    LieBurnsideRing G →+* AddMonoid.End ((T.h n).obj (topObj X)) :=
  (E.stableAct X n).comp (StableClassesOver.burnsideClassHom X.smul_pt)

theorem burnsideAct_apply (n : ℤ) (X : PointedGSpace.{0} G) (y : LieBurnsideRing G)
    (x : (T.h n).obj (topObj X)) :
    E.burnsideAct n X y x =
      E.stableInd n X X (StableClassesOver.burnsideClassHom X.smul_pt y) x := rfl

/-- The homomorphisms of stable maps are linear over the Burnside ring. -/
theorem stableInd_burnsideAct (n : ℤ) {X Y : PointedGSpace.{0} G}
    (z : StableClassesOver (continuous G) X.smul_pt Y.smul_pt) (y : LieBurnsideRing G)
    (x : (T.h n).obj (topObj X)) :
    E.stableInd n X Y z (E.burnsideAct n X y x) = E.burnsideAct n Y y (E.stableInd n X Y z x) := by
  rw [burnsideAct_apply, burnsideAct_apply, ← stableInd_comp, ← stableInd_comp,
    StableClassesOver.burnsideClassHom_comp]

theorem ind_burnsideAct (n : ℤ) {X Y : PointedGSpace.{0} G} (f : X ⟶ Y) (y : LieBurnsideRing G)
    (x : (T.h n).obj (topObj X)) :
    T.ind n (topHom f) (E.burnsideAct n X y x) = E.burnsideAct n Y y (T.ind n (topHom f) x) := by
  rw [← stableInd_ofMap E, ← stableInd_ofMap E, stableInd_burnsideAct]

/-- The suspension isomorphisms are linear over the Burnside ring. -/
theorem lineEquiv_burnsideAct (n : ℤ) (X : PointedGSpace.{0} G) (y : LieBurnsideRing G)
    (x : (T.h n).obj (topObj X)) :
    T.lineEquiv isConeStable_top n (topObj X) (E.burnsideAct n X y x) =
      E.burnsideAct (n + 1) ((suspension (TrivialRep G 1)).obj X) y
        (T.lineEquiv isConeStable_top n (topObj X) x) :=
  congrArg (fun f ↦ f.hom x) (E.stemMap_σ n (topObj X) trivial (burnsideStemEquivLie G y))

/-- The boundary maps of the pairs are linear over the Burnside ring. -/
theorem pairBoundary_burnsideAct (n : ℤ) (P : GTopPair G) (y : LieBurnsideRing G)
    (x : (T.h (n + 1)).obj (topObj P.coneSpace)) :
    T.pairBoundary n P (E.burnsideAct (n + 1) P.coneSpace y x) =
      E.burnsideAct n (addBasepoint P.sub) y (T.pairBoundary n P x) := by
  refine (T.lineEquiv isConeStable_top n (topObj (addBasepoint P.sub))).injective ?_
  refine (T.lineEquiv_boundary isConeStable_top (inclPlus P) n _).trans ?_
  refine (E.ind_burnsideAct (n + 1) (coneToLine P.plusIncl) y x).trans ?_
  refine Eq.trans ?_ (E.lineEquiv_burnsideAct n _ y _).symm
  exact congrArg _ (T.lineEquiv_boundary isConeStable_top (inclPlus P) n x).symm

/-! ### The transfers -/

variable (hT : T.IsConeExcisive)

/-- **Theories with transfers** (T. tom Dieck, *Transformation Groups*, IV.10, p. 285): the theory
`h_n(X, A) = T_n(C(A⁺ → X⁺))` on the pairs of `G`-spaces, for a compact Lie group `G` and a homology
theory `T` whose groups are functors on stable maps. The restriction
`h_n(G/U × (X, A)) → h_n(G/K × (X, A))` is induced by the transfer map of `G/K → G/U`. -/
def orbitTransfers : (T.pairTheory hT).OrbitTransfers where
  act q P := E.burnsideAct q P.coneSpace
  map_act q _ _ f y x := E.ind_burnsideAct q (coneSpaceMap f) y x
  d_act q P y x := (congrArg (T.pairSpaceEquiv q P.sub) (E.pairBoundary_burnsideAct q P y x)).trans
    (E.ind_burnsideAct q (StablePairs.spaceToCone P.sub) y _)
  orbitAct U q P := (E.stableAct (orbitProd U P).coneSpace q).comp
    (orbitStemHom P.coneSpace.smul_pt (isInduced_orbitConeMap U P))
  map_orbitAct U q P Q f y x := by
    let F := coneSpaceMap (prodMap (𝟙 (ofSpace (G ⧸ U.toSubgroup))) f)
    have h1 := ofMap_comp_orbitStemHom (hx₀ := P.coneSpace.smul_pt) (hx₀' := Q.coneSpace.smul_pt)
      (isInduced_orbitConeMap U P) (isInduced_orbitConeMap U Q) (map (coneSpaceMap f)) (map F)
        (res_coneSpaceMap_comp_orbitConeMap U f) y
    have h2 := congrArg (fun z ↦ E.stableInd q _ _ z x) h1
    refine (E.stableInd_ofMap q F _).symm.trans (Eq.trans ?_
      (congrArg _ (E.stableInd_ofMap q F x)))
    exact (E.stableInd_comp q _ _ x).symm.trans (h2.trans (E.stableInd_comp q _ _ x))
  res {K U} _ q P := E.stableInd q (orbitProd U P).coneSpace (orbitProd K P).coneSpace
    (orbitTransfer P.coneSpace.smul_pt (isInduced_orbitConeMap U P)
      (orbitProd K P).coneSpace.smul_pt (orbitConeMap K P))
  map_res {K U} _ q P Q f x := by
    let F := coneSpaceMap (prodMap (𝟙 (ofSpace (G ⧸ U.toSubgroup))) f)
    let FK := coneSpaceMap (prodMap (𝟙 (ofSpace (G ⧸ K.toSubgroup))) f)
    have h1 := ofMap_comp_orbitTransfer (hx₀ := P.coneSpace.smul_pt)
      (hx₀' := Q.coneSpace.smul_pt) (hzK := (orbitProd K P).coneSpace.smul_pt)
      (hzK' := (orbitProd K Q).coneSpace.smul_pt) (isInduced_orbitConeMap U P)
      (isInduced_orbitConeMap U Q) (orbitConeMap K P) (orbitConeMap K Q) (map (coneSpaceMap f))
      (map F) (res_coneSpaceMap_comp_orbitConeMap U f) (map FK)
      (res_coneSpaceMap_comp_orbitConeMap K f)
    have h2 := congrArg (fun z ↦ E.stableInd q _ _ z x) h1
    refine (E.stableInd_ofMap q FK _).symm.trans (Eq.trans ?_
      (congrArg _ (E.stableInd_ofMap q F x)))
    exact (E.stableInd_comp q _ _ x).symm.trans (h2.trans (E.stableInd_comp q _ _ x))
  res_orbitAct {K U} hKU q P y x := by
    have h1 := orbitTransfer_comp_orbitStemHom (hx₀ := P.coneSpace.smul_pt) hKU
      (isInduced_orbitConeMap U P) (isInduced_orbitConeMap K P) y
    have h2 := congrArg (fun z ↦ E.stableInd q _ _ z x) h1
    exact (E.stableInd_comp q _ _ x).symm.trans (h2.trans (E.stableInd_comp q _ _ x))
  map_orbitProdMap_res {K U} hKU q P x := by
    have h1 := comp_orbitTransfer (hx₀ := P.coneSpace.smul_pt)
      (hzK := (orbitProd K P).coneSpace.smul_pt) (isInduced_orbitConeMap U P) (orbitConeMap K P)
      (map (coneSpaceMap (orbitProdMap hKU P))) (coneSpaceMap_orbitProdMap_orbitConeMap hKU)
    have h2 := congrArg (fun z ↦ E.stableInd q _ _ z x) h1
    exact (E.stableInd_ofMap q _ _).symm.trans ((E.stableInd_comp q _ _ x).symm.trans h2)

/-- **The element `y ∈ A(G)` acts on `h_n(G/U × (X, A))` as its restriction to `A(U)`.** -/
theorem isRestrictionCompatible_orbitTransfers :
    (E.orbitTransfers hT).IsRestrictionCompatible := fun U q P y x ↦
  congrArg (fun z ↦ E.stableInd q _ _ z x) (orbitStemHom_resSubgroup
    (hx₀ := P.coneSpace.smul_pt) (isInduced_orbitConeMap U P) y).symm

end UnstableHomologyTheory.StemExtension

/-! ### Stable equivariant homotopy -/

section Homotopy

variable (K : PointedGSpace.{0} G) [CompactSpace K] [T2Space K] [ContinuousSMul G K]

/-- **The transfers in stable equivariant homotopy**: the theory `ω_nᴳ(K; (X, A))`, for a compact
Lie group `G` and a compact Hausdorff pointed `G`-space `K`, is a theory with transfers. -/
def stablePairTheoryTransfers :
    (stablePairTheoryOver (le_refl (continuous G)) K).OrbitTransfers :=
  (stemExtensionStableHomologyOver (continuous G) ⊤ K).orbitTransfers _

theorem isRestrictionCompatible_stablePairTheoryTransfers :
    (stablePairTheoryTransfers K).IsRestrictionCompatible :=
  UnstableHomologyTheory.StemExtension.isRestrictionCompatible_orbitTransfers _ _

/-- **The restriction** `ω_nᴳ(K; G/U × (X, A)) → ω_nᴳ(K; G/L × (X, A))` is the composition with the
transfer map of `G/L → G/U`, a stable `G`-map between the mapping cones of the pairs. -/
theorem res_stablePairTheoryTransfers {L U : SubgroupSpace G}
    (hLU : L.toSubgroup ≤ U.toSubgroup) (n : ℤ) (P : GTopPair G)
    (x : GradedStableClassesOver (continuous G) K.smul_pt (orbitProd U P).coneSpace.smul_pt n) :
    (stablePairTheoryTransfers K).res hLU n P x =
      GradedStableClassesOver.stableMap K.smul_pt (orbitTransfer P.coneSpace.smul_pt
        (isInduced_orbitConeMap U P) (orbitProd L P).coneSpace.smul_pt (orbitConeMap L P)) n x :=
  congrArg (fun f ↦ f.hom x) (onStable_stableHomologyExtension (continuous G) ⊤ K n
    (UnstableHomologyTheory.topObj (orbitProd U P).coneSpace)
    (UnstableHomologyTheory.topObj (orbitProd L P).coneSpace) _)

/-- **The action of the Burnside ring** on `ω_nᴳ(K; (X, A))`: the element `y ∈ A(G)` acts by the
composition with `f ∧ id`, where `[f] ∈ ω₀ᴳ` is the image of `y` under `A(G) ≅ ω₀ᴳ`. -/
theorem act_stablePairTheoryTransfers (n : ℤ) (P : GTopPair G) (y : LieBurnsideRing G)
    (x : GradedStableClassesOver (continuous G) K.smul_pt P.coneSpace.smul_pt n) :
    (stablePairTheoryTransfers K).act n P y x =
      GradedStableClassesOver.stableMap K.smul_pt
        (stemHom (continuous G) P.coneSpace.smul_pt (burnsideStemEquivLie G y)) n x :=
  congrArg (fun f ↦ f.hom x) (onStable_stableHomologyExtension (continuous G) ⊤ K n
    (UnstableHomologyTheory.topObj P.coneSpace) (UnstableHomologyTheory.topObj P.coneSpace) _)

variable (G) in
/-- **The transfers in the equivariant stable homotopy groups of pairs** `ω_nᴳ(X, A)`. -/
def stableHomotopyPairsTransfers : (stableHomotopyPairs G).OrbitTransfers :=
  stablePairTheoryTransfers (pointedZeroSphere G)

variable (G) in
theorem isRestrictionCompatible_stableHomotopyPairsTransfers :
    (stableHomotopyPairsTransfers G).IsRestrictionCompatible :=
  isRestrictionCompatible_stablePairTheoryTransfers _

end Homotopy

/-! ### Stable homology theories -/

namespace StableHomologyTheoryOver

variable {A : Type*} [AddCommGroup A] (T : StableHomologyTheoryOver.{0, 0, w} (continuous G)
  (⊤ : ObjectProperty (PointedGSpace.{0} G)) A) (a : A) (hT : (T.unstable a).IsConeExcisive)

/-- **The transfers in a stable equivariant homology theory** of a compact Lie group: if the
unstable theory `h_{a+n}`, `n ∈ ℤ`, satisfies excision for mapping cones, the theory on pairs which
belongs to it is a theory with transfers. -/
def orbitTransfers : ((T.unstable a).pairTheory hT).OrbitTransfers :=
  (T.stemExtension (fun _ _ _ _ ↦ trivial) (fun _ _ ↦ trivial) a).orbitTransfers hT

theorem isRestrictionCompatible_orbitTransfers :
    (T.orbitTransfers a hT).IsRestrictionCompatible :=
  UnstableHomologyTheory.StemExtension.isRestrictionCompatible_orbitTransfers _ _

end StableHomologyTheoryOver

end TopComb
