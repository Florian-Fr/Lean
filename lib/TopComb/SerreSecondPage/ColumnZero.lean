module

public import TopComb.SerreSecondPage.Pages

/-!
# The column `p = 0`: values on the vertices and restriction to the fibres

Let `x` be a relative cochain of the Borel pair `(X_G, A_G)` whose coboundary vanishes over the
one-skeleton of `BG`. The value of `x` on a vertex `e` of Milnor's space `EG` is the restriction to
the fibre over `e` of the class of `x` over the one-skeleton
(`TopComb.firstPageValue_zero_apply`). Hence the identification of `E₂^{0,q}` in
`TopComb.exists_secondPageEquiv` agrees on representatives with the one in
`TopComb.SerrePages.exists_secondPageEquiv_borelTower`: the cocycle of the values is the constant
function with the invariant class `TopComb.SerrePages.fiberRestriction` as value on the base vertex.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Set Topology TauCeti HomologicalComplex TopCat
  AlgebraicTopology

namespace TopComb

attribute [local instance] universalGSpaceVertexOrder

variable {G : Type} [Group G]

variable (G) in
/-- The vertices of `EG` as points of the first stage of the filtration. -/
def universalVertex : universalCells G 0 ⟶ skeletonPair G 0 :=
  (simplexZeroIso (universalCells G 0)).hom ≫ universalCharacteristicMap G 0

/-- The isomorphism `h^q(S_0) ≅ h^q(EG_1, EG_0)` is the inverse of the map induced by the vertices.
-/
theorem EquivariantCohomologyTheory.pull_universalVertex {E : EquivariantCohomologyTheory.{0, 0} G}
    (q : ℤ) (c : (E.h q).obj (op (universalCells G 0))) :
    E.pull q (universalVertex G) (E.universalCellClass q 0 c) = c := by
  refine E.ev_ext q fun χ ↦ ?_
  refine Eq.trans ?_ (E.ev_universalCellClass q 0 χ c)
  exact congrArg (E.ev q (E.universalCellClass q 0 c))
    (E.characterDual.push_push q (simplexZeroIso (universalCells G 0)).hom
      (universalCharacteristicMap G 0) χ).symm

variable {X : Type} [TopologicalSpace X] [MulAction G X] {A : SubMulAction G X} {k : Type}
  [CommRing k] [ContinuousConstSMul G X]

/-! ### Restriction of cochains to the fibres -/

variable (A) in
/-- The inclusion `x ↦ [e, x]` of `(X, A)` into the subset pair `(X_G, A_G)`. -/
def borelFiberMap (e : universalGSpace G) : TopPair.ofSubset (X := TopCat.of X) (A : Set X) ⟶
    TopPair.ofSubset (borelRange A) :=
  borelPairFiberInclAt A e ≫ (borelRangeIso A).hom

theorem borelFiberMap_fst_apply (e : universalGSpace G) (x : X) :
    TopPair.Hom.fst (borelFiberMap A e) x = borelMk G e x :=
  TopPair.isoOfSubsetRange_hom_fst_apply (borelPair A) (borelMk G e x)

/-- The comparison of the subset pairs `(X_G, A_G)` and `(EG ×_G X, EG ×_G A)`. -/
theorem singularCochainComplexMap_cochainToPair {n : ℕ} (e : universalGSpace G)
    (x : (borelCochains A k).X n) :
    (TopPair.singularCochainComplexMap (fiberPairMap A (universalPair G) e)).f n
        (cochainToPair A k (universalPair G) n (universalCochain n x)) =
      (TopPair.singularCochainComplexMap (borelFiberMap A e)).f n x := by
  let u : ((balancedChains A k).obj (universalPair G)).X n ⟶ ModuleCat.of k k :=
    universalCochain n x
  have hfst : TopPair.Hom.fst (fiberPairMap A (universalPair G) e) =
      TopPair.Hom.fst (borelFiberMap A e) := TopCat.ext fun x ↦
    (fiberPairMap_fst_apply (universalPair G) e (show X from x)).trans
      (borelFiberMap_fst_apply e (show X from x)).symm
  have h : TopPair.toSSetPair.map (fiberPairMap A (universalPair G) e) ≫ ofSubsetToUnionPair
      (balancedFiberSub A (universalPair G)) true subset_rfl
        (S := balancedBaseSub X (universalPair G)) =
      TopPair.toSSetPair.map (borelFiberMap A e) ≫ ofSubsetToUnionPair (borelRange A) true
        (borelRange_subset A) (S := balancedBaseSub X (universalPair G)) :=
    unionPair_hom_ext (congrArg (fun φ ↦ toSSet.map φ ≫ 𝟙 _) hfst)
  have h₁ := congrArg (fun φ ↦ (SSetPair.chainComplexMap φ (ModuleCat.of k k)).f n) h
  have hcomp {P Q R : SSetPair.{0}} (f : P ⟶ Q) (g : Q ⟶ R) :
      (SSetPair.chainComplexMap (f ≫ g) (ModuleCat.of k k)).f n =
        (SSetPair.chainComplexMap f (ModuleCat.of k k)).f n ≫
          (SSetPair.chainComplexMap g (ModuleCat.of k k)).f n :=
    congrArg (fun φ ↦ HomologicalComplex.Hom.f φ n)
      (Functor.map_comp ((SSetPair.chainComplexFunctor _).obj (ModuleCat.of k k)) f g)
  have h₂ := (hcomp _ _).symm.trans (h₁.trans (hcomp _ _))
  refine (Category.assoc _ _ u).symm.trans ((congrArg (· ≫ u) h₂).trans ?_)
  refine (Category.assoc _ _ u).trans ?_
  exact congrArg (((TopPair.singularChainComplexMap (borelFiberMap A e)
    (ModuleCat.of k k)).f n) ≫ ·) (universalCochain_eq x)

theorem singularCochainComplexMap_relCochain (p : ℕ) {n : ℕ} (x : (borelCochains A k).X n) (hx)
    (y : (skeletonPair G p).carrier) :
    (TopPair.singularCochainComplexMap (fiberPairMap A (skeletonPair G p) y)).f n
        (cochainToPair A k (skeletonPair G p) n (relCochain p x hx)) =
      (TopPair.singularCochainComplexMap (borelFiberMap A y.1)).f n x := by
  rw [← singularCochainComplexMap_cochainToPair]
  have key {P Q : GSpacePair G} (f : P ⟶ Q) (y : P.carrier) (z : (balancedCochains A k Q).X n) :
      (TopPair.singularCochainComplexMap (fiberPairMap A P y)).f n
          (cochainToPair A k P n (cochainPull f n z)) =
        (TopPair.singularCochainComplexMap (fiberPairMap A Q (f.toMap y))).f n
          (cochainToPair A k Q n z) := by
    rw [cochainToPair_pull, ← fiberPairMap_comp, TopPair.singularCochainComplexMap_comp]
    rfl
  refine (key (skeletonPair G p).toPairMap y _).symm.trans ?_
  rw [cochainPull_relCochain]
  exact key (skeletonIncl G p) y _

/-- **The restriction to the fibres** of the class of a relative cochain. -/
theorem fiberRes_skeletonClass (p : ℕ) {n : ℕ} (x : (borelCochains A k).X n) (hx hdx)
    (y : (skeletonPair G p).carrier)
    (h : (TopPair.singularCochainComplex (TopPair.ofSubset (X := TopCat.of X) (A : Set X))
      (ModuleCat.of k k) k (ModuleCat.of k k)).d n (n + 1)
        ((TopPair.singularCochainComplexMap (borelFiberMap A y.1)).f n x) = 0) :
    fiberRes (skeletonPair G p) y n (skeletonClass p x hx hdx) =
      kerClass ((TopPair.singularCochainComplexMap (borelFiberMap A y.1)).f n x) h := by
  rw [fiberRes_apply, skeletonClass, absoluteClass_balancedClass]
  refine (homologyMap_kerClass _ _ _).trans ?_
  exact kerClass_congr (singularCochainComplexMap_relCochain p x hx y) _

/-- The point of `EG` of a vertex. -/
def vertexPoint (c : UniversalCell G 0) : universalGSpace G := (universalVertex G).toMap c |>.1

theorem vertexPoint_mem (c : UniversalCell G 0) : classifyingSpaceProj G (vertexPoint c) ∈
    skeletonStage (of (classifyingSpace G)) 0 := by
  refine (classifyingSpaceProj_mem_skeletonStage_iff _ 0).2 ?_
  exact_mod_cast mem_universalSkeleton.1 ((universalVertex G).toMap c).2

/-- **The column `p = 0`**: the value of a relative cochain `x` on a vertex `e` of `EG` is the
restriction to the fibre over `e` of the class of `x` over the one-skeleton of `BG`. -/
theorem firstPageValue_zero_apply (q : ℕ) (x : (borelCochains A k).X q)
    (hx : x ∈ (SerrePages.borelTower A k).pageCochains 1 (0 : ℕ) (q + 0))
    (hx' : x ∈ (SerrePages.borelTower A k).edgeCochains q) (c : UniversalCell G 0) :
    (firstPageValue A k 0 q ⟨x, hx⟩).1 c = TopPair.singularCohomologyMap
      (fiberOver A (vertexPoint c)
        (monotone_skeletonStage (of (classifyingSpace G)) zero_le_one (vertexPoint_mem c))) q
          ((SerrePages.borelTower A k).edgeClass q ⟨x, hx'⟩) := by
  have hdx : ((SerrePages.borelTower A k).res (0 : ℕ)).f (q + 1)
      ((borelCochains A k).d q (q + 1) x) = 0 :=
    (SerrePages.borelTower A k).res_eq_zero_of_le zero_le_one _ hx'
  let u := cellClassOf (A := A) (k := k) 0 q x hx.1 hdx
  have h₁ : (balancedTheory A k).universalCellClass q 0 u = skeletonClass 0 x hx.1 hdx :=
    cellIso_cellClassOf 0 q x hx.1 hdx
  have h₂ : u = (balancedTheory A k).pull q (universalVertex G)
      (skeletonClass (n := q) 0 x hx.1 hdx) := by
    rw [← h₁]
    exact (EquivariantCohomologyTheory.pull_universalVertex q u).symm
  have h₃ : (firstPageValue A k 0 q ⟨x, hx⟩).1 c = fiberRes (skeletonPair G 0)
      ((universalVertex G).toMap c) q (skeletonClass (n := q) 0 x hx.1 hdx) :=
    (congrArg (fiberRes (universalCells G 0) c q) h₂).trans (fiberRes_pull (universalVertex G) c _)
  have hw : ((SerrePages.borelTower A k).obj 1).d q (q + 1)
      (((SerrePages.borelTower A k).res 1).f q x) = 0 := by
    rw [← RestrictionTower.res_d]
    exact hx'
  have h₄ : (SerrePages.borelTower A k).edgeClass q ⟨x, hx'⟩ =
      kerClass (((SerrePages.borelTower A k).res 1).f q x) hw :=
    (SerrePages.borelTower A k).edgeClass_eq _ _ (iCycles_moduleCatCyclesMk ..)
  have he := monotone_skeletonStage (of (classifyingSpace G)) zero_le_one (vertexPoint_mem c)
  have h₅ : (TopPair.singularCochainComplexMap (fiberOver A (vertexPoint c) he)).f q
      (((SerrePages.borelTower A k).res 1).f q x) =
        (TopPair.singularCochainComplexMap (borelFiberMap A (vertexPoint c))).f q x := by
    have h := TopPair.singularCochainComplexMap_comp (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (fiberOver A (vertexPoint c) he)
        (restrictPreimagePairMap (borelProjHom G X) (borelRange A) _)
    rw [fiberOver_restrictPreimagePairMap] at h
    exact (ConcreteCategory.congr_hom (congrArg (fun φ ↦ HomologicalComplex.Hom.f φ q) h) x).symm
  rw [h₃, h₄, fiberRes_skeletonClass 0 x hx.1 hdx _ (h₅ ▸ d_f_eq_zero _ hw)]
  refine Eq.trans ?_ (homologyMap_kerClass _ _ _).symm
  exact kerClass_congr h₅.symm _

/-- **Agreement with the column `p = 0`.** The function of the values on the vertices of a relative
cochain `x` whose coboundary vanishes over the one-skeleton is the constant function with value the
invariant class `fiberRestriction` which corresponds to `x` in
`TopComb.SerrePages.exists_secondPageEquiv_borelTower`. -/
theorem firstPageValue_zero_eq_fiberRestriction (q : ℕ) (x : (borelCochains A k).X q)
    (hx : x ∈ (SerrePages.borelTower A k).pageCochains 1 (0 : ℕ) (q + 0))
    (hx' : x ∈ (SerrePages.borelTower A k).edgeCochains q) (c : UniversalCell G 0) :
    (firstPageValue A k 0 q ⟨x, hx⟩).1 c = (SerrePages.fiberRestriction A k q
      ((SerrePages.borelTower A k).edgeClass q ⟨x, hx'⟩)).1 := by
  have hB := monotone_skeletonStage (of (classifyingSpace G)) zero_le_one
  rw [firstPageValue_zero_apply q x hx hx' c, SerrePages.singularCohomologyMap_fiberOver_eq A
    (SerrePages.joinedIn_oneSkeleton (vertexPoint c) (universalGSpaceBasepoint G)
      (hB (vertexPoint_mem c)) (hB SerrePages.mem_skeletonStage_basepoint)) _
        (hB SerrePages.mem_skeletonStage_basepoint)]
  rfl

end TopComb
