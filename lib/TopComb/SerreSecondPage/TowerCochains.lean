module

public import TopComb.SerreSecondPage.BalancedClasses
public import TopComb.SerreSecondPage.UniversalCells
public import TopComb.SerrePages.Borel
public import TopComb.SerrePages.PageRepresentatives

/-!
# The tower of the Borel pair and the theory of the balanced products

Let `(X, A)` be a pair of a `G`-space and an invariant subset, for a discrete group `G`. The
relative cochains of `(X_G, A_G)` are the cochains of the balanced product of Milnor's `EG` with
`(X, A)`. A cochain `x` that vanishes over the `(p - 1)`-skeleton of `BG` gives a cochain of the
pair `(EG_{p+1}, EG_p)` of `TopComb.universalSkeleton` (`TopComb.relCochain`). If moreover `d x`
vanishes over the `p`-skeleton, it has a class in the theory `TopComb.balancedTheory A k`
(`TopComb.cellClassOf`). Every class arises in this way (`exists_cellClassOf`), the class vanishes
if and only if `x` agrees over the `p`-skeleton with the coboundary of a cochain that vanishes over
the `(p - 1)`-skeleton (`cellClassOf_eq_zero_iff`), and the class of `d x` is the image of the class
of `x` under the connecting homomorphism (`cellClassOf_d`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial Set Topology TauCeti HomologicalComplex TopCat
  AlgebraicTopology

namespace TopComb

/-! ### Cochains that vanish on the image of a map of pairs -/

theorem chainComplexMap_f_comp_eq_zero_iff {k : Type} [CommRing k] {P Q : SSetPair.{0}} (g : P ⟶ Q)
    {n : ℕ} {Y : ModuleCat.{0} k} (y : (Q.chainComplex (ModuleCat.of k k)).X n ⟶ Y) :
    (SSetPair.chainComplexMap g (ModuleCat.of k k)).f n ≫ y = 0 ↔
      ∀ σ ∈ range (g.right.app (op ⦋n⦌)), simplexGen (ModuleCat.of k k) Q σ ≫ y = 0 := by
  constructor
  · rintro h _ ⟨τ, rfl⟩
    rw [← simplexGen_map, Category.assoc, h, comp_zero]
  · intro h
    refine relativeChain_hom_ext fun τ ↦ ?_
    rw [simplexGen_map_assoc, h _ ⟨τ, rfl⟩, comp_zero]

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]
  (A : SubMulAction G X) (k : Type) [CommRing k]

/-! ### The cochains of the Borel pair -/

variable (G) in
/-- Milnor's universal space `EG` as a pair with empty subspace. -/
def universalPair : GSpacePair G where
  carrier := universalGSpace G
  sub := ∅
  smul_mem _ _ h := h.elim

/-- The relative cochains `C*(X_G, A_G; k)`. -/
abbrev borelCochains : CochainComplex (ModuleCat k) ℕ :=
  (TopPair.ofSubset (borelRange A)).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)

theorem borelRange_subset : borelRange A ⊆ balancedFiberSub A (universalPair G) := by
  rintro w hw
  obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective w
  exact ⟨e, x, (borelMk_mem_range_subMulActionIncl_iff A e x).1 hw, rfl⟩

theorem fiberSub_universalPair_subset : balancedFiberSub A (universalPair G) ⊆ borelRange A := by
  rintro _ ⟨e, x, hx, rfl⟩
  exact (borelMk_mem_range_subMulActionIncl_iff A e x).2 hx

/-- The comparison of the relative chains of `(X_G, A_G)` with those of the balanced product. -/
def borelComparison : (TopPair.ofSubset (borelRange A)).singularChainComplex (ModuleCat.of k k) ⟶
    (balancedChains A k).obj (universalPair G) :=
  SSetPair.chainComplexMap (ofSubsetToUnionPair (borelRange A) true (borelRange_subset A)
    (S := balancedBaseSub X (universalPair G))) (ModuleCat.of k k)

instance : IsIso (borelComparison A k) :=
  isIso_ofSubsetToUnionPair (ModuleCat.of k k) (borelRange A) true (borelRange_subset A)
    (fiberSub_universalPair_subset A) (by
      rw [balancedBaseSub_eq_empty (X := X) (P := universalPair G) rfl]
      exact empty_subset _)

variable {A k}

/-- A relative cochain of `(X_G, A_G)` as a cochain of the balanced product with `EG`. -/
def universalCochain (n : ℕ) :
    (borelCochains A k).X n →+ (balancedCochains A k (universalPair G)).X n where
  toFun x := (inv (borelComparison A k)).f n ≫ x
  map_zero' := comp_zero
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _

theorem universalCochain_eq {n : ℕ} (x : (borelCochains A k).X n) :
    (borelComparison A k).f n ≫ (show ((balancedChains A k).obj (universalPair G)).X n ⟶ _ from
      universalCochain n x) = x := by
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [← HomologicalComplex.comp_f, IsIso.hom_inv_id, HomologicalComplex.id_f]
  exact Category.id_comp _

theorem universalCochain_d (n m : ℕ) (x : (borelCochains A k).X n) :
    universalCochain m ((borelCochains A k).d n m x) =
      (balancedCochains A k (universalPair G)).d n m (universalCochain n x) := by
  let φ := inv (borelComparison A k)
  let x' : ((TopPair.ofSubset (borelRange A)).singularChainComplex (ModuleCat.of k k)).X n ⟶
    ModuleCat.of k k := x
  change φ.f m ≫ ((TopPair.ofSubset (borelRange A)).singularChainComplex (ModuleCat.of k k)).d m n ≫
    x' = _ ≫ φ.f n ≫ x'
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ x') (φ.comm m n)).trans (Category.assoc _ _ _))

theorem universalCochain_smul (r : k) (n : ℕ) (x : (borelCochains A k).X n) :
    universalCochain n (r • x) = cochainSmul r _ n (universalCochain n x) :=
  Linear.comp_smul _ _ _ ((inv (borelComparison A k)).f n) r
    (show ((TopPair.ofSubset (borelRange A)).singularChainComplex (ModuleCat.of k k)).X n ⟶
      ModuleCat.of k k from x)

theorem surjective_universalCochain (n : ℕ) :
    Function.Surjective (universalCochain (A := A) (k := k) n) := by
  intro z
  let z' : ((balancedChains A k).obj (universalPair G)).X n ⟶ ModuleCat.of k k := z
  refine ⟨(borelComparison A k).f n ≫ z', ?_⟩
  refine (Category.assoc _ _ z').symm.trans ?_
  rw [← HomologicalComplex.comp_f, IsIso.inv_hom_id, HomologicalComplex.id_f]
  exact Category.id_comp z'

theorem simplexGen_universalCochain {n : ℕ} (x : (borelCochains A k).X n)
    (σ : (toSSet.obj (balancedSpace X (universalPair G))) _⦋n⦌) :
    simplexGen (ModuleCat.of k k) ((balancedPair A).obj (universalPair G)) σ ≫
        (show ((balancedChains A k).obj (universalPair G)).X n ⟶ _ from universalCochain n x) =
      simplexGen (ModuleCat.of k k) (TopPair.toSSetPair.obj (TopPair.ofSubset (borelRange A))) σ ≫
        (show ((TopPair.ofSubset (borelRange A)).singularChainComplex (ModuleCat.of k k)).X n ⟶ _
          from x) := by
  refine Eq.trans ?_ (congrArg (simplexGen (ModuleCat.of k k)
    (TopPair.toSSetPair.obj (TopPair.ofSubset (borelRange A))) σ ≫ ·) (universalCochain_eq x))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (· ≫ (show ((balancedChains A k).obj (universalPair G)).X n ⟶ _ from
    universalCochain n x)) (simplexGen_map (ModuleCat.of k k) (ofSubsetToUnionPair (borelRange A)
      true (borelRange_subset A) (S := balancedBaseSub X (universalPair G))) σ).symm

variable [ContinuousConstSMul G X]

/-- **Vanishing over a subset of `BG`.** Let `f` be an equivariant embedding into `EG` whose image
is the preimage of `S ⊆ BG`. A relative cochain of `(X_G, A_G)` vanishes over `S` if and only if the
corresponding cochain vanishes on the balanced product of the source of `f`. -/
theorem cochainPull_universalCochain_eq_zero_iff {Q : GSpacePair G} (f : Q ⟶ universalPair G)
    (hf : IsEmbedding f.toMap) (S : Set (classifyingSpace G))
    (hS : ∀ e : universalGSpace G, (∃ y, f.toMap y = e) ↔ classifyingSpaceProj G e ∈ S) {n : ℕ}
    (x : (borelCochains A k).X n) :
    cochainPull f n (universalCochain n x) = 0 ↔ (TopPair.singularCochainComplexMap
      (restrictPreimagePairMap (borelProjHom G X) (borelRange A) S)).f n x = 0 := by
  have h₁ := chainComplexMap_f_comp_eq_zero_iff ((balancedPair A).map f)
    (show ((balancedChains A k).obj (universalPair G)).X n ⟶ ModuleCat.of k k from
      universalCochain n x)
  have h₂ := chainComplexMap_f_comp_eq_zero_iff (TopPair.toSSetPair.map
    (restrictPreimagePairMap (borelProjHom G X) (borelRange A) S)) (n := n)
    (show ((TopPair.ofSubset (borelRange A)).singularChainComplex (ModuleCat.of k k)).X n ⟶
      ModuleCat.of k k from x)
  refine h₁.trans (Iff.trans ?_ h₂.symm)
  have hr : range (balancedMap X f) = borelProjHom G X ⁻¹' S := by
    ext w
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨y, x, rfl⟩ := balancedMk_surjective _ w
      have h : borelBaseProj G X (borelMk G (f.toMap y) x) ∈ S := by
        have h' := borelBaseProj_mk (G := G) (show universalGSpace G from f.toMap y) x
        exact h'.symm ▸ (hS _).1 ⟨y, rfl⟩
      exact h
    · obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective w
      intro h
      obtain ⟨y, rfl⟩ := (hS e).2 ((borelBaseProj_mk (G := G) e x) ▸ h)
      exact ⟨balancedMk Q y x, rfl⟩
  have hiff (σ : (toSSet.obj (of (borelSpace G X))) _⦋n⦌) :
      σ ∈ range (((balancedPair A).map f).right.app (op ⦋n⦌)) ↔
        σ ∈ range ((TopPair.toSSetPair.map (restrictPreimagePairMap (borelProjHom G X)
          (borelRange A) S)).right.app (op ⦋n⦌)) := by
    refine ((isEmbedding_balancedMap f hf).isInducing.mem_range_toSSet_map_app_iff _ σ).trans ?_
    refine Iff.trans ?_ ((isEmbedding_fst_restrictPreimagePairMap (borelProjHom G X)
      (borelRange A) S).isInducing.mem_range_toSSet_map_app_iff _ σ).symm
    rw [hr]
    have h : range (TopPair.Hom.fst (restrictPreimagePairMap (borelProjHom G X)
        (borelRange A) S)) = borelProjHom G X ⁻¹' S := by
      rw [restrictPreimagePairMap_fst]
      exact Subtype.range_coe
    exact ⟨fun h' ↦ Subset.trans h' h.symm.subset, fun h' ↦ Subset.trans h' h.subset⟩
  constructor
  · intro h σ hσ
    exact (simplexGen_universalCochain x σ).symm.trans (h σ ((hiff σ).2 hσ))
  · intro h σ hσ
    exact (simplexGen_universalCochain x σ).trans (h σ ((hiff σ).1 hσ))

/-! ### The cochains of the pairs of skeleta -/

variable (G) in
/-- The pair `(EG_{p+1}, EG_p)`, whose cells are the simplices with `p + 1` vertices. -/
abbrev skeletonPair (p : ℕ) : GSpacePair G :=
  GSpacePair.subPair (universalSkeleton G (p + 1)) (universalSkeleton G p)

variable (G) in
/-- The inclusion of the skeleton `EG_{p+1}` into `EG`. -/
def skeletonIncl (p : ℕ) : (GSpacePair.absSpace G).obj (skeletonPair G p) ⟶ universalPair G :=
  ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ ↦ rfl, fun h ↦ h.elim⟩

theorem cochainPull_skeletonIncl_eq_zero_iff (p : ℕ) {n : ℕ} (x : (borelCochains A k).X n) :
    cochainPull (skeletonIncl G p) n (universalCochain n x) = 0 ↔
      ((SerrePages.borelTower A k).res p).f n x = 0 :=
  cochainPull_universalCochain_eq_zero_iff (skeletonIncl G p) IsEmbedding.subtypeVal _ (fun e ↦ by
    rw [classifyingSpaceProj_mem_skeletonStage_iff]
    refine Iff.trans ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun h ↦ ⟨⟨e, h⟩, rfl⟩⟩
      (mem_universalSkeleton.trans ?_)
    exact_mod_cast Iff.rfl) x

theorem cochainPull_inclMap_eq_zero_iff (p : ℕ) {n : ℕ} (x : (borelCochains A k).X n) :
    cochainPull (skeletonPair G p).inclMap n (cochainPull (skeletonIncl G p) n
      (universalCochain n x)) = 0 ↔ ((SerrePages.borelTower A k).res (p - 1)).f n x = 0 := by
  rw [← cochainPull_comp]
  have h₁ : IsEmbedding (skeletonIncl G p).toMap := IsEmbedding.subtypeVal
  have h₂ : IsEmbedding (skeletonPair G p).inclMap.toMap := IsEmbedding.subtypeVal
  refine cochainPull_universalCochain_eq_zero_iff _
    (IsEmbedding.comp (g := (skeletonIncl G p).toMap) (f := (skeletonPair G p).inclMap.toMap)
      h₁ h₂) _
    (fun e ↦ ?_) x
  rw [classifyingSpaceProj_mem_skeletonStage_iff, sub_add_cancel]
  refine Iff.trans ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun h ↦ ⟨⟨⟨e, universalSkeleton_mono p.le_succ h⟩, h⟩,
    rfl⟩⟩ (mem_universalSkeleton.trans ?_)
  exact_mod_cast Iff.rfl

theorem surjective_cochainPull_skeletonIncl (p n : ℕ) :
    Function.Surjective (cochainPull (A := A) (k := k) (skeletonIncl G p) n) := by
  let Q : GSpacePair G := (universalPair G).replaceSub {e | e ∈ universalSkeleton G (p + 1)}
    fun g x hx ↦ (universalSkeleton G (p + 1)).smul_mem g hx
  let a : (GSpacePair.absSpace G).obj (skeletonPair G p) ⟶ (GSpacePair.absSub G).obj Q :=
    ⟨⟨fun y ↦ ⟨y.1, y.2⟩, continuous_subtype_val.subtype_mk _⟩, fun _ _ ↦ rfl, fun h ↦ h.elim⟩
  let b : (GSpacePair.absSub G).obj Q ⟶ (GSpacePair.absSpace G).obj (skeletonPair G p) :=
    ⟨⟨fun y ↦ ⟨y.1, y.2⟩, continuous_subtype_val.subtype_mk _⟩, fun _ _ ↦ rfl, fun h ↦ h.elim⟩
  let c : (GSpacePair.absSpace G).obj Q ⟶ universalPair G :=
    ⟨.id _, fun _ _ ↦ rfl, fun h ↦ h.elim⟩
  let c' : universalPair G ⟶ (GSpacePair.absSpace G).obj Q :=
    ⟨.id _, fun _ _ ↦ rfl, fun h ↦ h.elim⟩
  intro z
  obtain ⟨y, hy⟩ := surjective_cochainPull_inclMap Q n (cochainPull b n z)
  refine ⟨cochainPull c' n y, ?_⟩
  have h₁ : skeletonIncl G p = a ≫ Q.inclMap ≫ c := rfl
  have h₂ : c ≫ c' = 𝟙 _ := rfl
  have h₃ : a ≫ b = 𝟙 _ := rfl
  rw [h₁, cochainPull_comp, cochainPull_comp, ← cochainPull_comp c c', h₂, cochainPull_id, hy,
    ← cochainPull_comp, h₃, cochainPull_id]

theorem exists_relCochain (p : ℕ) {n : ℕ} (x : (borelCochains A k).X n)
    (hx : ((SerrePages.borelTower A k).res (p - 1)).f n x = 0) :
    ∃ z, cochainPull (skeletonPair G p).toPairMap n z =
      cochainPull (skeletonIncl G p) n (universalCochain n x) :=
  (exists_cochainPull_toPairMap_iff _ _).2 ((cochainPull_inclMap_eq_zero_iff p x).2 hx)

/-- **The cochain of the pair `(EG_{p+1}, EG_p)`** given by a relative cochain of `(X_G, A_G)` that
vanishes over the `(p - 1)`-skeleton of `BG`. -/
def relCochain (p : ℕ) {n : ℕ} (x : (borelCochains A k).X n)
    (hx : ((SerrePages.borelTower A k).res (p - 1)).f n x = 0) :
    (balancedCochains A k (skeletonPair G p)).X n :=
  (exists_relCochain p x hx).choose

theorem cochainPull_relCochain (p : ℕ) {n : ℕ} (x : (borelCochains A k).X n)
    (hx : ((SerrePages.borelTower A k).res (p - 1)).f n x = 0) :
    cochainPull (skeletonPair G p).toPairMap n (relCochain p x hx) =
      cochainPull (skeletonIncl G p) n (universalCochain n x) :=
  (exists_relCochain p x hx).choose_spec

theorem relCochain_eq (p : ℕ) {n : ℕ} (x : (borelCochains A k).X n)
    (hx : ((SerrePages.borelTower A k).res (p - 1)).f n x = 0)
    (z : (balancedCochains A k (skeletonPair G p)).X n)
    (hz : cochainPull (skeletonPair G p).toPairMap n z =
      cochainPull (skeletonIncl G p) n (universalCochain n x)) : relCochain p x hx = z :=
  injective_cochainPull_toPairMap _ n ((cochainPull_relCochain p x hx).trans hz.symm)

theorem relCochain_d (p : ℕ) {n : ℕ} (x : (borelCochains A k).X n)
    (hx : ((SerrePages.borelTower A k).res (p - 1)).f n x = 0) (m : ℕ)
    (hdx : ((SerrePages.borelTower A k).res (p - 1)).f m ((borelCochains A k).d n m x) = 0) :
    relCochain p ((borelCochains A k).d n m x) hdx =
      (balancedCochains A k (skeletonPair G p)).d n m (relCochain p x hx) :=
  relCochain_eq p _ hdx _ (by
    rw [cochainPull_d, cochainPull_relCochain, universalCochain_d, cochainPull_d])

theorem relCochain_eq_zero_iff (p : ℕ) {n : ℕ} (x : (borelCochains A k).X n)
    (hx : ((SerrePages.borelTower A k).res (p - 1)).f n x = 0) :
    relCochain p x hx = 0 ↔ ((SerrePages.borelTower A k).res p).f n x = 0 := by
  rw [← cochainPull_skeletonIncl_eq_zero_iff, ← cochainPull_relCochain p x hx]
  exact ⟨fun h ↦ by rw [h, map_zero],
    fun h ↦ injective_cochainPull_toPairMap _ n (h.trans (map_zero _).symm)⟩

theorem exists_relCochain_eq (p : ℕ) {n : ℕ} (z : (balancedCochains A k (skeletonPair G p)).X n) :
    ∃ x hx, relCochain (A := A) (k := k) p x hx = z := by
  obtain ⟨y, hy⟩ := surjective_cochainPull_skeletonIncl p n
    (cochainPull (skeletonPair G p).toPairMap n z)
  obtain ⟨x, rfl⟩ := surjective_universalCochain n y
  have hx : ((SerrePages.borelTower A k).res (p - 1)).f n x = 0 := by
    rw [← cochainPull_inclMap_eq_zero_iff, hy]
    exact (exists_cochainPull_toPairMap_iff _ _).1 ⟨z, rfl⟩
  exact ⟨x, hx, relCochain_eq p x hx z hy.symm⟩

end TopComb
