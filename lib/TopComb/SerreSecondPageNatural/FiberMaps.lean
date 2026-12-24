module

public import TopComb.SerreSecondPage.Pages

/-!
# Maps of the fibres and the values on the simplices of Milnor's space

Let `G` be a discrete group and `f : (X, A) → (Y, B)` a `G`-map of pairs. The maps
`P ×_G X → P ×_G Y`, `[z, x] ↦ [z, f x]`, for `G`-spaces `P` induce a transformation of the
equivariant cohomology theories `P ↦ H*(P ×_G Y, P ×_G B; k)` and `P ↦ H*(P ×_G X, P ×_G A; k)`
(`TopComb.balancedInduced`). For relative cochains of the Borel pairs this gives: the value of
`f^* x` on a simplex of Milnor's space `EG` is the image of the value of `x` under
`f^* : H^q(Y, B; k) → H^q(X, A; k)` (`TopComb.cellValue_borelCochainsMap`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial Set Topology TauCeti HomologicalComplex TopCat
  AlgebraicTopology

namespace TopComb

variable {G : Type} [Group G] {X Y : Type} [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace Y] [MulAction G Y] {A : SubMulAction G X} {B : SubMulAction G Y}
  (f : EquivariantMap G X Y) (hf : ∀ x ∈ A, f x ∈ B)

/-! ### Maps of balanced products in the second variable -/

/-- The map `P ×_G X → P ×_G Y`, `[z, x] ↦ [z, f x]`. -/
def balancedFiberMap (P : GSpacePair G) : balancedSpace X P ⟶ balancedSpace Y P :=
  TopCat.ofHom ⟨Quotient.map' (Prod.map id f) fun _ _ ⟨g, hg⟩ ↦
      ⟨g, by rw [← hg]; exact Prod.ext rfl (f.map_smul' g _).symm⟩,
    (continuous_id.prodMap f.continuous).quotient_map' _⟩

@[simp]
theorem balancedFiberMap_mk (P : GSpacePair G) (z : P.carrier) (x : X) :
    balancedFiberMap f P (balancedMk P z x) = balancedMk P z (f x) := rfl

theorem balancedFiberMap_naturality {P Q : GSpacePair G} (u : P ⟶ Q) :
    balancedMap X u ≫ balancedFiberMap f Q = balancedFiberMap f P ≫ balancedMap Y u :=
  TopCat.ext fun w ↦ by
    obtain ⟨z, x, rfl⟩ := balancedMk_surjective P w
    rfl

include hf in
theorem mapsTo_balancedFiberMap_fiberSub (P : GSpacePair G) :
    MapsTo (balancedFiberMap f P) (balancedFiberSub A P) (balancedFiberSub B P) := by
  rintro _ ⟨z, x, hx, rfl⟩
  exact ⟨z, f x, hf x hx, rfl⟩

theorem mapsTo_balancedFiberMap_baseSub (P : GSpacePair G) :
    MapsTo (balancedFiberMap f P) (balancedBaseSub X P) (balancedBaseSub Y P) := by
  rintro _ ⟨z, x, hz, rfl⟩
  exact ⟨z, f x, hz, rfl⟩

/-- The maps of the pairs of simplicial sets of the balanced products. -/
def balancedPairMap : balancedPair A ⟶ balancedPair B where
  app P := unionPairMap (balancedFiberMap f P) (mapsTo_balancedFiberMap_fiberSub f hf P)
    (mapsTo_balancedFiberMap_baseSub f P)
  naturality _ _ u := unionPair_hom_ext ((toSSet.map_comp _ _).symm.trans
    ((congrArg toSSet.map (balancedFiberMap_naturality f u)).trans (toSSet.map_comp _ _)))

variable (k : Type) [CommRing k]

/-- The maps of the relative chains of the balanced products. -/
def balancedChainsMap : balancedChains A k ⟶ balancedChains B k :=
  Functor.whiskerRight (balancedPairMap f hf) _

variable {k}

/-- The restriction of cochains of the balanced products along `f`. -/
def cochainFiber (P : GSpacePair G) (n : ℕ) :
    (balancedCochains B k P).X n →+ (balancedCochains A k P).X n where
  toFun z := ((balancedChainsMap f hf k).app P).f n ≫
    (show ((balancedChains B k).obj P).X n ⟶ ModuleCat.of k k from z)
  map_zero' := comp_zero
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _

theorem cochainFiber_d (P : GSpacePair G) (n m : ℕ) (z : (balancedCochains B k P).X n) :
    cochainFiber f hf P m ((balancedCochains B k P).d n m z) =
      (balancedCochains A k P).d n m (cochainFiber f hf P n z) := by
  let φ := (balancedChainsMap f hf k).app P
  let z' : ((balancedChains B k).obj P).X n ⟶ ModuleCat.of k k := z
  change φ.f m ≫ ((balancedChains B k).obj P).d m n ≫ z' = _ ≫ φ.f n ≫ z'
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ z') (φ.comm m n)).trans (Category.assoc _ _ _))

theorem cochainFiber_pull {P Q : GSpacePair G} (u : P ⟶ Q) (n : ℕ)
    (z : (balancedCochains B k Q).X n) :
    cochainFiber f hf P n (cochainPull u n z) = cochainPull u n (cochainFiber f hf Q n z) := by
  let z' : ((balancedChains B k).obj Q).X n ⟶ ModuleCat.of k k := z
  have h : ((balancedChains A k).map u).f n ≫ ((balancedChainsMap f hf k).app Q).f n =
      ((balancedChainsMap f hf k).app P).f n ≫ ((balancedChains B k).map u).f n :=
    congrArg (fun φ ↦ HomologicalComplex.Hom.f φ n) ((balancedChainsMap f hf k).naturality u)
  exact (Category.assoc _ _ z').symm.trans
    ((congrArg (· ≫ z') h.symm).trans (Category.assoc _ _ z'))

theorem d_cochainFiber_eq_zero {P : GSpacePair G} {n : ℕ} {z : (balancedCochains B k P).X n}
    (hz : (balancedCochains B k P).d n (n + 1) z = 0) :
    (balancedCochains A k P).d n (n + 1) (cochainFiber f hf P n z) = 0 := by
  rw [← cochainFiber_d, hz, map_zero]

variable [ContinuousConstSMul G X] [ContinuousConstSMul G Y]

/-! ### The transformation of the theories -/

/-- The homomorphisms of the groups of the theories induced by `f`. -/
def balancedInducedApp (q : ℤ) (P : GSpacePair G) :
    ((balancedTheory B k).h q).obj (op P) →+ ((balancedTheory A k).h q).obj (op P) :=
  match q with
  | Int.ofNat n => homologyAddMap (K := balancedCochains B k P) (L := balancedCochains A k P)
      (cochainFiber f hf P) (cochainFiber_d f hf P) n
  | Int.negSucc _ => 0

theorem balancedInducedApp_class {P : GSpacePair G} {n : ℕ}
    (z : (balancedCochains B k P).X n) (hz : (balancedCochains B k P).d n (n + 1) z = 0) :
    balancedInducedApp f hf n P (balancedClass z hz) =
      balancedClass (cochainFiber f hf P n z) (d_cochainFiber_eq_zero f hf hz) :=
  homologyAddMap_kerClass (cochainFiber f hf P) (cochainFiber_d f hf P) z hz

theorem balancedInducedApp_pull (n : ℕ) {P Q : GSpacePair G} (u : P ⟶ Q)
    (c : ((balancedTheory B k).h (n : ℤ)).obj (op Q)) :
    balancedInducedApp f hf n P ((balancedTheory B k).pull n u c) =
      (balancedTheory A k).pull n u (balancedInducedApp f hf n Q c) := by
  obtain ⟨z, hz, rfl⟩ := exists_balancedClass c
  rw [pull_balancedClass, balancedInducedApp_class, balancedInducedApp_class, pull_balancedClass]
  exact balancedClass_congr (cochainFiber_pull f hf u n z) _

theorem balancedInducedApp_cobd (n : ℕ) (P : GSpacePair G)
    (c : ((balancedTheory B k).h (n : ℤ)).obj (op ((GSpacePair.absSub G).obj P))) :
    balancedInducedApp f hf (n + 1 : ℕ) P ((balancedTheory B k).cobd n P c) =
      (balancedTheory A k).cobd n P (balancedInducedApp f hf n _ c) := by
  obtain ⟨z, hz, rfl⟩ := exists_balancedClass c
  obtain ⟨y, hy⟩ := surjective_cochainPull_inclMap P n z
  obtain ⟨x, hx⟩ := (exists_cochainPull_toPairMap_iff P _).2
    ((cochainPull_d P.inclMap (m := n + 1) y).trans ((congrArg _ hy).trans hz))
  have hdx : (balancedCochains B k P).d (n + 1) (n + 1 + 1) x = 0 :=
    injective_cochainPull_toPairMap P _ (by
      rw [cochainPull_d, hx, map_zero]
      exact HomologicalComplex.d_comp_d_apply _ _ _ _ y)
  refine (congrArg _ (cobd_balancedClass P z hz y hy x hx hdx)).trans ?_
  rw [balancedInducedApp_class, balancedInducedApp_class]
  refine (cobd_balancedClass P _ (d_cochainFiber_eq_zero f hf hz) (cochainFiber f hf _ n y) ?_
    (cochainFiber f hf _ _ x) ?_ (d_cochainFiber_eq_zero f hf hdx)).symm
  · rw [← cochainFiber_pull, hy]
  · rw [← cochainFiber_pull, hx, cochainFiber_d]

variable (k) in
/-- **The transformation of the theories of the balanced products** induced by a `G`-map of pairs
`(X, A) → (Y, B)`. -/
def balancedInduced : EquivariantCohomologyTheory.Transformation (balancedTheory B k)
    (balancedTheory A k) where
  app := balancedInducedApp f hf
  naturality q _ _ u c := match q with
    | Int.ofNat n => balancedInducedApp_pull f hf n u c
    | Int.negSucc _ => rfl
  app_δ q P c := match q with
    | Int.ofNat n => balancedInducedApp_cobd f hf n P c
    | Int.negSucc _ => map_zero _

theorem balancedInduced_class {P : GSpacePair G} {n : ℕ} (z : (balancedCochains B k P).X n)
    (hz : (balancedCochains B k P).d n (n + 1) z = 0) :
    (balancedInduced f hf k).app n P (balancedClass z hz) =
      balancedClass (cochainFiber f hf P n z) (d_cochainFiber_eq_zero f hf hz) :=
  balancedInducedApp_class f hf z hz

/-! ### Restriction to the fibres -/

omit [ContinuousConstSMul G X] [ContinuousConstSMul G Y] in
variable (A B) in
/-- The map of pairs `(X, A) → (Y, B)` given by `f`. -/
def fiberInducedMap : TopPair.ofSubset (X := TopCat.of X) (A : Set X) ⟶
    TopPair.ofSubset (X := TopCat.of Y) (B : Set Y) :=
  TopPair.ofSubsetMap (TopCat.ofHom f.toContinuousMap) hf

/-- **The homomorphism** `f^* : Hⁿ(Y, B; k) → Hⁿ(X, A; k)`. -/
abbrev pairCohomologyMap (n : ℕ) : pairCohomology B k n ⟶ pairCohomology A k n :=
  TopPair.singularCohomologyMap (fiberInducedMap A B f hf) n

omit [ContinuousConstSMul G X] [ContinuousConstSMul G Y] in
theorem cochainToPair_fiber (P : GSpacePair G) {n : ℕ} (z : (balancedCochains B k P).X n) :
    cochainToPair A k P n (cochainFiber f hf P n z) =
      (TopPair.singularCochainComplexMap (TopPair.ofSubsetMap (balancedFiberMap f P)
        (mapsTo_balancedFiberMap_fiberSub f hf P))).f n (cochainToPair B k P n z) := by
  have h := congrArg (fun φ ↦ (SSetPair.chainComplexMap φ (ModuleCat.of k k)).f n)
    (ofSubsetToUnionPair_naturality true subset_rfl subset_rfl (balancedFiberMap f P)
      (mapsTo_balancedFiberMap_fiberSub f hf P) (mapsTo_balancedFiberMap_baseSub f P)
      (mapsTo_balancedFiberMap_fiberSub f hf P))
  have h₁ := (congrArg (fun φ ↦ HomologicalComplex.Hom.f φ n) (Functor.map_comp
    ((SSetPair.chainComplexFunctor _).obj (ModuleCat.of k k)) _ _)).symm.trans
      (h.trans (congrArg (fun φ ↦ HomologicalComplex.Hom.f φ n) (Functor.map_comp
        ((SSetPair.chainComplexFunctor _).obj (ModuleCat.of k k)) _ _)))
  let z' : ((balancedChains B k).obj P).X n ⟶ ModuleCat.of k k := z
  refine (Category.assoc _ _ z').symm.trans ((congrArg (· ≫ z') h₁.symm).trans ?_)
  exact Category.assoc _ _ z'

omit [ContinuousConstSMul G X] [ContinuousConstSMul G Y] in
theorem fiberPairMap_balancedFiberMap (P : GSpacePair G) (y : P.carrier) :
    fiberPairMap A P y ≫ TopPair.ofSubsetMap (balancedFiberMap f P)
        (mapsTo_balancedFiberMap_fiberSub f hf P) =
      fiberInducedMap A B f hf ≫ fiberPairMap B P y :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
    let x' : X := x
    refine (congrArg (TopPair.Hom.fst (TopPair.ofSubsetMap (balancedFiberMap f P)
      (mapsTo_balancedFiberMap_fiberSub f hf P))) (fiberPairMap_fst_apply P y x')).trans ?_
    refine (TopPair.ofSubsetMap_fst_apply (balancedFiberMap f P)
      (mapsTo_balancedFiberMap_fiberSub f hf P) _).trans ?_
    refine Eq.trans ?_ (congrArg (TopPair.Hom.fst (fiberPairMap B P y))
      (TopPair.ofSubsetMap_fst_apply (TopCat.ofHom f.toContinuousMap) hf x')).symm
    exact (fiberPairMap_fst_apply P y (f x')).symm)

/-- The restriction to a fibre commutes with the homomorphisms induced by `f`. -/
theorem fiberRes_balancedInduced (P : GSpacePair G) (y : P.carrier) {n : ℕ}
    (c : ((balancedTheory B k).h (n : ℤ)).obj (op P)) :
    fiberRes P y n ((balancedInduced f hf k).app n P c) =
      pairCohomologyMap f hf n (fiberRes P y n c) := by
  obtain ⟨z, hz, rfl⟩ := exists_balancedClass c
  rw [balancedInduced_class, fiberRes_apply, fiberRes_apply, absoluteClass_balancedClass,
    absoluteClass_balancedClass, ← TopPair.singularCohomologyMap_comp_apply,
    ← fiberPairMap_balancedFiberMap, TopPair.singularCohomologyMap_comp_apply]
  refine congrArg _ ((kerClass_congr (cochainToPair_fiber f hf P z) _).trans ?_)
  exact (homologyMap_kerClass _ _ _).symm

/-! ### The Borel pairs -/

omit [ContinuousConstSMul G X] [ContinuousConstSMul G Y] in
include hf in
theorem mapsTo_borelMap_borelRange : MapsTo (borelMap f) (borelRange A) (borelRange B) := by
  intro w hw
  obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective w
  have h := (borelMk_mem_range_subMulActionIncl_iff B e (f x)).2
    (hf x ((borelMk_mem_range_subMulActionIncl_iff A e x).1 hw))
  rw [← borelMap_mk f] at h
  exact h

omit [ContinuousConstSMul G X] [ContinuousConstSMul G Y] in
variable (A B) in
/-- The map of pairs `(X_G, A_G) → (Y_G, B_G)`, `[e, x] ↦ [e, f x]`. -/
def borelInducedPair : TopPair.ofSubset (borelRange A) ⟶ TopPair.ofSubset (borelRange B) :=
  TopPair.ofSubsetMap (TopCat.ofHom (borelMap f)) (mapsTo_borelMap_borelRange f hf)

omit [ContinuousConstSMul G X] [ContinuousConstSMul G Y] in
variable (k) in
/-- The restriction of the relative cochains of the Borel pairs along `f`. -/
def borelCochainsMap : borelCochains B k ⟶ borelCochains A k :=
  TopPair.singularCochainComplexMap (borelInducedPair A B f hf)

omit [ContinuousConstSMul G X] [ContinuousConstSMul G Y] in
theorem universalCochain_eq_of_comp {n : ℕ} {x : (borelCochains A k).X n}
    {z : ((balancedChains A k).obj (universalPair G)).X n ⟶ ModuleCat.of k k}
    (h : (borelComparison A k).f n ≫ z = x) : universalCochain n x = z := by
  subst h
  refine (Category.assoc _ _ z).symm.trans ?_
  rw [← HomologicalComplex.comp_f, IsIso.inv_hom_id, HomologicalComplex.id_f]
  exact Category.id_comp z

omit [ContinuousConstSMul G X] [ContinuousConstSMul G Y] in
theorem borelMap_eq_balancedFiberMap :
    (TopCat.ofHom (borelMap f) : TopCat.of (borelSpace G X) ⟶ TopCat.of (borelSpace G Y)) =
      balancedFiberMap f (universalPair G) :=
  TopCat.ext fun w ↦ by
    obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective w
    exact borelMap_mk f e x

omit [ContinuousConstSMul G X] [ContinuousConstSMul G Y] in
theorem borelInducedPair_comp_union : TopPair.toSSetPair.map (borelInducedPair A B f hf) ≫
      ofSubsetToUnionPair (borelRange B) true (borelRange_subset B)
        (S := balancedBaseSub Y (universalPair G)) =
    ofSubsetToUnionPair (borelRange A) true (borelRange_subset A)
        (S := balancedBaseSub X (universalPair G)) ≫ (balancedPairMap f hf).app _ := by
  have key : ∀ (g : balancedSpace X (universalPair G) ⟶ balancedSpace Y (universalPair G))
      (_ : g = balancedFiberMap f (universalPair G)) (h : MapsTo g (borelRange A) (borelRange B)),
      TopPair.toSSetPair.map (TopPair.ofSubsetMap g h) ≫
        ofSubsetToUnionPair (borelRange B) true (borelRange_subset B)
          (S := balancedBaseSub Y (universalPair G)) =
      ofSubsetToUnionPair (borelRange A) true (borelRange_subset A)
        (S := balancedBaseSub X (universalPair G)) ≫ (balancedPairMap f hf).app _ := by
    rintro _ rfl h
    exact ofSubsetToUnionPair_naturality true (borelRange_subset A) (borelRange_subset B)
      (balancedFiberMap f (universalPair G))
      (mapsTo_balancedFiberMap_fiberSub f hf (universalPair G))
      (mapsTo_balancedFiberMap_baseSub f (universalPair G)) h
  exact key _ (borelMap_eq_balancedFiberMap f) (mapsTo_borelMap_borelRange f hf)

omit [ContinuousConstSMul G X] [ContinuousConstSMul G Y] in
/-- The cochains of the balanced product with `EG` and the restriction along `f`. -/
theorem universalCochain_borelCochainsMap (n : ℕ) (x : (borelCochains B k).X n) :
    universalCochain n ((borelCochainsMap f hf k).f n x) =
      cochainFiber f hf (universalPair G) n (universalCochain n x) := by
  refine universalCochain_eq_of_comp ?_
  have h := congrArg (fun φ ↦ (SSetPair.chainComplexMap φ (ModuleCat.of k k)).f n)
    (borelInducedPair_comp_union f hf)
  have h₁ := (congrArg (fun φ ↦ HomologicalComplex.Hom.f φ n) (Functor.map_comp
    ((SSetPair.chainComplexFunctor _).obj (ModuleCat.of k k)) _ _)).symm.trans
      (h.trans (congrArg (fun φ ↦ HomologicalComplex.Hom.f φ n) (Functor.map_comp
        ((SSetPair.chainComplexFunctor _).obj (ModuleCat.of k k)) _ _)))
  let z' : ((balancedChains B k).obj (universalPair G)).X n ⟶ ModuleCat.of k k :=
    universalCochain n x
  refine (Category.assoc _ _ z').symm.trans ((congrArg (· ≫ z') h₁.symm).trans ?_)
  refine (Category.assoc _ _ z').trans ?_
  exact congrArg ((TopPair.singularChainComplexMap (borelInducedPair A B f hf)
    (ModuleCat.of k k)).f n ≫ ·) (universalCochain_eq x)

/-- The restriction along `f` preserves the cochains that vanish over the skeleta of `BG`. -/
theorem res_borelCochainsMap_eq_zero (j : ℤ) (n : ℕ) (x : (borelCochains B k).X n)
    (hx : ((SerrePages.borelTower B k).res j).f n x = 0) :
    ((SerrePages.borelTower A k).res j).f n ((borelCochainsMap f hf k).f n x) = 0 := by
  rcases lt_or_ge j 0 with hj | hj
  · exact (SerrePages.borelTower A k).res_eq_zero_of_neg (SerrePages.isZero_borelTower A)
      (by lia) _
  · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    refine (cochainPull_skeletonIncl_eq_zero_iff p _).1 ?_
    rw [universalCochain_borelCochainsMap, ← cochainFiber_pull]
    exact (congrArg _ ((cochainPull_skeletonIncl_eq_zero_iff p x).2 hx)).trans (map_zero _)

theorem relCochain_borelCochainsMap (p : ℕ) {n : ℕ} (x : (borelCochains B k).X n)
    (hx : ((SerrePages.borelTower B k).res (p - 1)).f n x = 0) :
    relCochain p ((borelCochainsMap f hf k).f n x) (res_borelCochainsMap_eq_zero f hf _ n x hx) =
      cochainFiber f hf (skeletonPair G p) n (relCochain p x hx) :=
  relCochain_eq p _ _ _ (by
    rw [← cochainFiber_pull, cochainPull_relCochain, cochainFiber_pull,
      universalCochain_borelCochainsMap])

theorem res_d_borelCochainsMap_eq_zero {j : ℤ} {n : ℕ} {x : (borelCochains B k).X n}
    (hdx : ((SerrePages.borelTower B k).res j).f (n + 1)
      ((borelCochains B k).d n (n + 1) x) = 0) :
    ((SerrePages.borelTower A k).res j).f (n + 1) ((borelCochains A k).d n (n + 1)
      ((borelCochainsMap f hf k).f n x)) = 0 := by
  have h : (borelCochains A k).d n (n + 1) ((borelCochainsMap f hf k).f n x) =
      (borelCochainsMap f hf k).f (n + 1) ((borelCochains B k).d n (n + 1) x) :=
    ConcreteCategory.congr_hom ((borelCochainsMap f hf k).comm n (n + 1)) x
  rw [h]
  exact res_borelCochainsMap_eq_zero f hf j _ _ hdx

theorem cellClassOf_borelCochainsMap (p q : ℕ) (x : (borelCochains B k).X (q + p)) (hx hdx) :
    cellClassOf (A := A) (k := k) p q ((borelCochainsMap f hf k).f (q + p) x)
        (res_borelCochainsMap_eq_zero f hf _ _ x hx) (res_d_borelCochainsMap_eq_zero f hf hdx) =
      (balancedInduced f hf k).app q _ (cellClassOf p q x hx hdx) := by
  refine (AddEquiv.symm_apply_eq _).2 ?_
  rw [← EquivariantCohomologyTheory.Transformation.app_cellIso, cellIso_cellClassOf]
  refine (balancedClass_congr (relCochain_borelCochainsMap f hf p x hx) _).trans ?_
  exact (balancedInduced_class f hf _ _).symm

/-- **Naturality of the values on the simplices**: for a `G`-map of pairs `f : (X, A) → (Y, B)` and
a relative cochain `x` of the Borel pair of `(Y, B)`, the value of `f^* x` on a simplex of `EG` is
the image under `f^* : H^q(Y, B; k) → H^q(X, A; k)` of the value of `x`. -/
theorem cellValue_borelCochainsMap (p q : ℕ) (x : (borelCochains B k).X (q + p)) (hx hdx)
    (c : UniversalCell G p) :
    (cellValue (A := A) (k := k) p q ((borelCochainsMap f hf k).f (q + p) x)
        (res_borelCochainsMap_eq_zero f hf _ _ x hx)
        (res_d_borelCochainsMap_eq_zero f hf hdx)).1 c =
      pairCohomologyMap f hf q ((cellValue p q x hx hdx).1 c) :=
  (congrArg _ (cellClassOf_borelCochainsMap f hf p q x hx hdx)).trans
    (fiberRes_balancedInduced f hf _ _ _)

end TopComb
