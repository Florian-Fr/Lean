module

public import TopComb.SerreSecondPage.UnionPairs
public import TopComb.Mackey.CoefficientSystems.CoefficientCohomology
public import TauCeti.Topology.Covering.BalancedProduct.Basic
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# The equivariant cohomology theory of the balanced products with a pair

Let `(X, A)` be a pair of a `G`-space and an invariant subset, for a discrete group `G`. For a pair
`(Y, B)` of `G`-spaces the relative singular cohomology groups of `Y ×_G X` modulo `Y ×_G A` and
`B ×_G X`, with coefficients in a commutative ring `k`, are an equivariant cohomology theory
`TopComb.balancedTheory A k`. For a free `G`-space `Y` this is the cohomology of the bundle of pairs
with fibre `(X, A)` over the orbit space of `Y`.

* `TopComb.balancedChains A k`: the relative singular chains, a functor on the pairs of `G`-spaces;
* `TopComb.splitHomologicalFunctor_balancedChains`: exactness, homotopy invariance and excision.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial Set Topology TauCeti

namespace TopComb

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]

/-! ### The balanced products -/

variable (X) in
/-- The balanced product `Y ×_G X` for a pair `(Y, B)`. -/
def balancedSpace (P : GSpacePair G) : TopCat.{0} :=
  TopCat.of (BalancedProduct G P.carrier X)

/-- The class of `(y, x)`. -/
def balancedMk (P : GSpacePair G) (y : P.carrier) (x : X) : balancedSpace X P :=
  BalancedProduct.mk G y x

theorem balancedMk_eq_iff {P : GSpacePair G} {y y' : P.carrier} {x x' : X} :
    balancedMk P y x = balancedMk P y' x' ↔ ∃ g : G, g • y' = y ∧ g • x' = x :=
  BalancedProduct.mk_eq_mk_iff

theorem balancedMk_smul (P : GSpacePair G) (g : G) (y : P.carrier) (x : X) :
    balancedMk P (g • y) (g • x) = balancedMk P y x :=
  balancedMk_eq_iff.2 ⟨g, rfl, rfl⟩

theorem balancedMk_surjective (P : GSpacePair G) (w : balancedSpace X P) :
    ∃ y x, balancedMk P y x = w := by
  obtain ⟨⟨y, x⟩, rfl⟩ := Quotient.exists_rep w
  exact ⟨y, x, rfl⟩

theorem continuous_balancedMk (P : GSpacePair G) :
    Continuous fun p : P.carrier × X ↦ balancedMk P p.1 p.2 :=
  continuous_quotient_mk'

theorem isOpenQuotientMap_balancedMk [ContinuousConstSMul G X] (P : GSpacePair G) :
    IsOpenQuotientMap fun p : P.carrier × X ↦ balancedMk P p.1 p.2 :=
  ⟨Quotient.mk_surjective, continuous_quotient_mk', isOpenMap_quotient_mk'_mul⟩

variable (X) in
/-- The map of balanced products of a `G`-map. -/
def balancedMap {P Q : GSpacePair G} (f : P ⟶ Q) : balancedSpace X P ⟶ balancedSpace X Q :=
  TopCat.ofHom ⟨Quotient.map' (Prod.map f.toMap id) fun _ _ ⟨g, hg⟩ ↦
      ⟨g, by rw [← hg]; exact Prod.ext (f.map_smul g _).symm rfl⟩,
    (f.toMap.continuous.prodMap continuous_id).quotient_map' _⟩

@[simp]
theorem balancedMap_mk {P Q : GSpacePair G} (f : P ⟶ Q) (y : P.carrier) (x : X) :
    balancedMap X f (balancedMk P y x) = balancedMk Q (f.toMap y) x := rfl

theorem balancedMap_id (P : GSpacePair G) : balancedMap X (𝟙 P) = 𝟙 _ :=
  TopCat.ext fun w ↦ by
    obtain ⟨y, x, rfl⟩ := balancedMk_surjective P w
    rfl

theorem balancedMap_comp {P Q R : GSpacePair G} (f : P ⟶ Q) (g : Q ⟶ R) :
    balancedMap X (f ≫ g) = balancedMap X f ≫ balancedMap X g :=
  TopCat.ext fun w ↦ by
    obtain ⟨y, x, rfl⟩ := balancedMk_surjective P w
    rfl

/-- The map of balanced products of an embedding is an embedding. -/
theorem isEmbedding_balancedMap [ContinuousConstSMul G X] {P Q : GSpacePair G} (f : P ⟶ Q)
    (hf : IsEmbedding f.toMap) : IsEmbedding (balancedMap X f) := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.1 (balancedMap X f).hom.continuous)
    fun U hU ↦ ?_⟩, fun w w' h ↦ ?_⟩
  · have hU' : IsOpen ((fun p : P.carrier × X ↦ balancedMk P p.1 p.2) ⁻¹' U) :=
      hU.preimage (continuous_balancedMk P)
    obtain ⟨V, hV, hVU⟩ := (hf.isInducing.prodMap (.id (X := X))).isOpen_iff.1 hU'
    refine ⟨_, (isOpenQuotientMap_balancedMk Q).isOpenMap V hV, ?_⟩
    ext w
    obtain ⟨y, x, rfl⟩ := balancedMk_surjective P w
    constructor
    · rintro ⟨⟨z, x'⟩, hv, hz⟩
      obtain ⟨g, hg, rfl⟩ := balancedMk_eq_iff.1 (hz.trans (balancedMap_mk f y x))
      have h : (y, x) ∈ (fun p : P.carrier × X ↦ balancedMk P p.1 p.2) ⁻¹' U := by
        have h₁ : (g • y, g • x) ∈ (fun p : P.carrier × X ↦ balancedMk P p.1 p.2) ⁻¹' U := by
          rw [← hVU]
          change (f.toMap (g • y), g • x) ∈ V
          rw [f.map_smul, hg]
          exact hv
        change balancedMk P (g • y) (g • x) ∈ U at h₁
        rwa [balancedMk_smul] at h₁
      exact h
    · intro hw
      refine ⟨(f.toMap y, x), ?_, rfl⟩
      have h : (y, x) ∈ (fun p : P.carrier × X ↦ balancedMk P p.1 p.2) ⁻¹' U := hw
      rw [← hVU] at h
      exact h
  · obtain ⟨y, x, rfl⟩ := balancedMk_surjective P w
    obtain ⟨y', x', rfl⟩ := balancedMk_surjective P w'
    obtain ⟨g, hg, hx⟩ := balancedMk_eq_iff.1 h
    exact balancedMk_eq_iff.2 ⟨g, hf.injective ((f.map_smul g y').trans hg), hx⟩

variable (A : SubMulAction G X)

/-- The subset `Y ×_G A` of `Y ×_G X`. -/
def balancedFiberSub (P : GSpacePair G) : Set (balancedSpace X P) :=
  {w | ∃ y x, x ∈ A ∧ balancedMk P y x = w}

variable (X) in
/-- The subset `B ×_G X` of `Y ×_G X`. -/
def balancedBaseSub (P : GSpacePair G) : Set (balancedSpace X P) :=
  {w | ∃ y x, y ∈ P.sub ∧ balancedMk P y x = w}

@[simp]
theorem balancedMk_mem_fiberSub {P : GSpacePair G} {y : P.carrier} {x : X} :
    balancedMk P y x ∈ balancedFiberSub A P ↔ x ∈ A := by
  refine ⟨fun ⟨y', x', hx', h⟩ ↦ ?_, fun h ↦ ⟨y, x, h, rfl⟩⟩
  obtain ⟨g, -, rfl⟩ := balancedMk_eq_iff.1 h
  simpa using A.smul_mem g⁻¹ hx'

@[simp]
theorem balancedMk_mem_baseSub {P : GSpacePair G} {y : P.carrier} {x : X} :
    balancedMk P y x ∈ balancedBaseSub X P ↔ y ∈ P.sub := by
  refine ⟨fun ⟨y', x', hy', h⟩ ↦ ?_, fun h ↦ ⟨y, x, h, rfl⟩⟩
  obtain ⟨g, rfl, -⟩ := balancedMk_eq_iff.1 h
  simpa using P.smul_mem g⁻¹ hy'

theorem balancedMap_mem_fiberSub_iff {P Q : GSpacePair G} (f : P ⟶ Q) (w : balancedSpace X P) :
    balancedMap X f w ∈ balancedFiberSub A Q ↔ w ∈ balancedFiberSub A P := by
  obtain ⟨y, x, rfl⟩ := balancedMk_surjective P w
  rw [balancedMap_mk, balancedMk_mem_fiberSub, balancedMk_mem_fiberSub]

theorem mapsTo_balancedFiberSub {P Q : GSpacePair G} (f : P ⟶ Q) :
    MapsTo (balancedMap X f) (balancedFiberSub A P) (balancedFiberSub A Q) :=
  fun w hw ↦ (balancedMap_mem_fiberSub_iff A f w).2 hw

theorem mapsTo_balancedBaseSub {P Q : GSpacePair G} (f : P ⟶ Q) :
    MapsTo (balancedMap X f) (balancedBaseSub X P) (balancedBaseSub X Q) := by
  rintro _ ⟨y, x, hy, rfl⟩
  exact ⟨f.toMap y, x, f.mapsTo hy, rfl⟩

theorem balancedBaseSub_eq_empty {P : GSpacePair G} (h : P.sub = ∅) :
    balancedBaseSub X P = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨y, x, hy, -⟩
  rw [h] at hy
  exact hy

/-! ### The chains -/

/-- The singular simplices of `Y ×_G X` and those contained in `Y ×_G A` or in `B ×_G X`. -/
def balancedPair : GSpacePair G ⥤ SSetPair.{0} where
  obj P := unionPair (balancedSpace X P) (balancedFiberSub A P) (balancedBaseSub X P)
  map f := unionPairMap (balancedMap X f) (mapsTo_balancedFiberSub A f) (mapsTo_balancedBaseSub f)
  map_id P := unionPair_hom_ext (by
    rw [unionPairMap_right, balancedMap_id]
    exact TopCat.toSSet.map_id _)
  map_comp f g := unionPair_hom_ext (by
    rw [unionPairMap_right, balancedMap_comp]
    exact TopCat.toSSet.map_comp _ _)

variable (k : Type) [CommRing k]

/-- **The relative singular chains** of `Y ×_G X` modulo `Y ×_G A` and `B ×_G X`. -/
def balancedChains : GSpacePair G ⥤ ChainComplex (ModuleCat.{0} k) ℕ :=
  balancedPair A ⋙ (SSetPair.chainComplexFunctor _).obj (ModuleCat.of k k)

instance (P : GSpacePair G) (n : ℕ) : Projective (((balancedChains A k).obj P).X n) :=
  have : Projective ((((balancedPair A).obj P).right.chainComplex (ModuleCat.of k k)).X n) :=
    (IsProjective.iff_projective _).1 (SSet.projective_chainComplex_X _ (ModuleCat.of k k) n)
  SSetPair.projective_chainComplex_X (ModuleCat.of k k) ((balancedPair A).obj P) n

/-! ### Exactness -/

theorem balancedPair_map_toPairMap (P : GSpacePair G) :
    (balancedPair A).map P.toPairMap = unionPairIncl (W' := balancedSpace X P)
      (Z₁ := balancedFiberSub A P) (S₁ := balancedBaseSub X ((GSpacePair.absSpace G).obj P))
      (Z' := balancedFiberSub A P) (S' := balancedBaseSub X P) subset_rfl
      ((balancedBaseSub_eq_empty rfl).trans_subset (empty_subset _)) :=
  unionPair_hom_ext (congrArg TopCat.toSSet.map (balancedMap_id P))

theorem range_balancedMap_inclMap (P : GSpacePair G) :
    range (balancedMap X P.inclMap) = balancedBaseSub X P := by
  ext w
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨y, x, rfl⟩ := balancedMk_surjective _ w
    exact ⟨y.1, x, y.2, rfl⟩
  · rintro ⟨y, x, hy, rfl⟩
    exact ⟨balancedMk ((GSpacePair.absSub G).obj P) ⟨y, hy⟩ x, rfl⟩

theorem balancedChains_comp_eq_zero (P : GSpacePair G) :
    (balancedChains A k).map P.inclMap ≫ (balancedChains A k).map P.toPairMap = 0 := by
  refine (congrArg (fun φ ↦ (balancedChains A k).map P.inclMap ≫ SSetPair.chainComplexMap φ
    (ModuleCat.of k k)) (balancedPair_map_toPairMap A P)).trans ?_
  exact unionPair_comp_eq_zero (ModuleCat.of k k) (balancedMap X P.inclMap)
    (mapsTo_balancedFiberSub A P.inclMap) (mapsTo_balancedBaseSub P.inclMap) _ _
    (.inr (range_balancedMap_inclMap P).subset)

variable [ContinuousConstSMul G X]

theorem nonempty_balancedChains_splitting (P : GSpacePair G) (n : ℕ) :
    Nonempty ((ShortComplex.mk _ _ (balancedChains_comp_eq_zero A k P)).map
      (HomologicalComplex.eval _ _ n)).Splitting := by
  have key : ∀ (φ : (balancedPair A).obj ((GSpacePair.absSpace G).obj P) ⟶ (balancedPair A).obj P)
      (_ : φ = (balancedPair A).map P.toPairMap)
      (w : (SSetPair.chainComplexMap ((balancedPair A).map P.inclMap) (ModuleCat.of k k)).f n ≫
        (SSetPair.chainComplexMap φ (ModuleCat.of k k)).f n = 0),
      Nonempty (ShortComplex.mk _ _ w).Splitting := by
    rintro φ rfl
    rw [balancedPair_map_toPairMap]
    intro w
    refine nonempty_unionPairSplitting (ModuleCat.of k k) (balancedMap X P.inclMap)
      (isEmbedding_balancedMap _ IsEmbedding.subtypeVal)
      (mapsTo_balancedFiberSub A P.inclMap) (mapsTo_balancedBaseSub P.inclMap) _ _ n w
      (.inr (range_balancedMap_inclMap P).subset)
      (fun x ↦ (balancedMap_mem_fiberSub_iff A P.inclMap x).1) (fun x hx ↦ ?_)
      (.inl subset_rfl) (.inr (range_balancedMap_inclMap P).superset)
    have h : balancedBaseSub X ((GSpacePair.absSpace G).obj P) = ∅ := balancedBaseSub_eq_empty rfl
    have hx' : balancedMap X P.inclMap x ∈ balancedBaseSub X ((GSpacePair.absSpace G).obj P) := hx
    rw [h] at hx'
    exact hx'.elim
  exact key _ rfl _

/-! ### Homotopy invariance -/

/-- The contraction of the cylinder `(Y × [0, 1]) ×_G X` onto its bottom. -/
def balancedCylinderHomotopy (P : GSpacePair G) :
    TopCat.Homotopy (balancedMap X (P.cylinderProj ≫ P.cylinderIncl 0))
      (balancedMap X (𝟙 P.cylinder)) where
  toFun p := Quotient.map' (s₁ := MulAction.orbitRel G (P.cylinder.carrier × X))
    (s₂ := MulAction.orbitRel G (P.cylinder.carrier × X))
    (fun z ↦ (((z.1.1, p.1 * z.1.2) : P.carrier × unitInterval), z.2))
    (by rintro _ _ ⟨g, rfl⟩; exact ⟨g, rfl⟩) p.2
  continuous_toFun := by
    refine ((IsOpenQuotientMap.id (X := unitInterval)).prodMap
      (isOpenQuotientMap_balancedMk (X := X) P.cylinder)).isQuotientMap.continuous_iff.2 ?_
    refine (continuous_balancedMk P.cylinder).comp (f := fun q : unitInterval ×
      ((P.carrier × unitInterval) × X) ↦ (((q.2.1.1, q.1 * q.2.1.2) : P.carrier × unitInterval),
        q.2.2)) ?_
    fun_prop
  map_zero_left w := by
    obtain ⟨⟨y, t⟩, x, rfl⟩ := balancedMk_surjective _ w
    exact congrArg (fun s ↦ balancedMk P.cylinder ((y, s) : P.carrier × unitInterval) x)
      (zero_mul t)
  map_one_left w := by
    obtain ⟨⟨y, t⟩, x, rfl⟩ := balancedMk_surjective _ w
    exact congrArg (fun s ↦ balancedMk P.cylinder ((y, s) : P.carrier × unitInterval) x)
      (one_mul t)

theorem homotopyEquivalences_balancedChains_cylinderProj (P : GSpacePair G) :
    HomologicalComplex.homotopyEquivalences _ _ ((balancedChains A k).map P.cylinderProj) := by
  have H := (unionPairHomotopy (balancedCylinderHomotopy (X := X) P)
    (Z := balancedFiberSub A P.cylinder) (Z' := balancedFiberSub A P.cylinder)
    (S := balancedBaseSub X P.cylinder) (S' := balancedBaseSub X P.cylinder)
    (by
      rintro t _ ⟨⟨y, s⟩, x, hx, rfl⟩
      exact ⟨((y, t * s) : P.carrier × unitInterval), x, hx, rfl⟩)
    (by
      rintro t _ ⟨⟨y, s⟩, x, hy, rfl⟩
      exact ⟨((y, t * s) : P.carrier × unitInterval), x, hy, rfl⟩)
    (mapsTo_balancedFiberSub A _) (mapsTo_balancedBaseSub _)
    (mapsTo_balancedFiberSub A _) (mapsTo_balancedBaseSub _)).chainComplexMap (ModuleCat.of k k)
  exact ⟨{ hom := (balancedChains A k).map P.cylinderProj
           inv := (balancedChains A k).map (P.cylinderIncl 0)
           homotopyHomInvId := ((Homotopy.ofEq ((balancedChains A k).map_comp _ _).symm).trans
              H).trans (Homotopy.ofEq ((balancedChains A k).map_id _))
           homotopyInvHomId := Homotopy.ofEq (((balancedChains A k).map_comp _ _).symm.trans
              ((balancedChains A k).map_id _)) }, rfl⟩

/-! ### Excision -/

theorem homotopyEquivalences_balancedChains_exciseIncl (P : GSpacePair G) (T : Set P.carrier)
    (hT : ∀ (g : G), ∀ x ∈ T, g • x ∈ T) (h : closure T ⊆ interior P.sub) :
    HomologicalComplex.homotopyEquivalences _ _ ((balancedChains A k).map (P.exciseIncl T hT)) := by
  refine (ChainComplex.quasiIso_iff_of_projective _).1 ?_
  let q : P.carrier × X → balancedSpace X P := fun p ↦ balancedMk P p.1 p.2
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_balancedMk P
  have h₁ : balancedMap X (P.exciseIncl T hT) ⁻¹' balancedFiberSub A P =
      balancedFiberSub A (P.excise T hT) :=
    Set.ext fun w ↦ balancedMap_mem_fiberSub_iff A _ w
  have h₂ : balancedMap X (P.exciseIncl T hT) ⁻¹' balancedBaseSub X P =
      balancedBaseSub X (P.excise T hT) := by
    ext w
    obtain ⟨y, x, rfl⟩ := balancedMk_surjective _ w
    rw [mem_preimage, balancedMap_mk, balancedMk_mem_baseSub, balancedMk_mem_baseSub]
    rfl
  have key := quasiIso_unionPairMap_of_excisive (Z' := balancedFiberSub A P)
    (S' := balancedBaseSub X P) (ModuleCat.of k k) (balancedMap X (P.exciseIncl T hT))
    (isEmbedding_balancedMap _ IsEmbedding.subtypeVal)
    (U := q '' (interior P.sub ×ˢ univ)) (V := q '' ((closure T)ᶜ ×ˢ univ))
    (hq.isOpenMap _ (isOpen_interior.prod isOpen_univ))
    (hq.isOpenMap _ (isClosed_closure.isOpen_compl.prod isOpen_univ))
    (by
      have hu : interior P.sub ∪ (closure T)ᶜ = univ := eq_univ_of_forall fun y ↦
        (em (y ∈ closure T)).imp (fun hy ↦ h hy) id
      rw [← image_union, ← union_prod, hu, univ_prod_univ, image_univ, hq.surjective.range_eq])
    (by
      rintro _ ⟨⟨y, x⟩, hy, rfl⟩
      exact ⟨y, x, interior_subset hy.1, rfl⟩)
    (by
      rintro _ ⟨⟨y, x⟩, hy, rfl⟩
      exact ⟨balancedMk (P.excise T hT) ⟨y, fun h ↦ hy.1 (subset_closure h)⟩ x, rfl⟩)
  have h₃ : ∀ (Z S : Set (balancedSpace X (P.excise T hT))) (hZ : Z = balancedFiberSub A _)
      (hS : S = balancedBaseSub X _) (hZ' : MapsTo (balancedMap X (P.exciseIncl T hT)) Z
        (balancedFiberSub A P)) (hS' : MapsTo (balancedMap X (P.exciseIncl T hT)) S
          (balancedBaseSub X P)),
      QuasiIso (SSetPair.chainComplexMap (unionPairMap _ hZ' hS') (ModuleCat.of k k)) →
        QuasiIso ((balancedChains A k).map (P.exciseIncl T hT)) := by
    rintro _ _ rfl rfl _ _ h
    exact h
  exact h₃ _ _ h₁ h₂ _ _ key

/-- **The chains of the balanced products form a split homological functor.** -/
theorem splitHomologicalFunctor_balancedChains : SplitHomologicalFunctor (balancedChains A k) where
  comp_zero := balancedChains_comp_eq_zero A k
  splitting := nonempty_balancedChains_splitting A k
  cylinder := homotopyEquivalences_balancedChains_cylinderProj A k
  excision := homotopyEquivalences_balancedChains_exciseIncl A k

/-- **The equivariant cohomology theory of the balanced products with `(X, A)`**: its value on a
pair `(Y, B)` of `G`-spaces is the singular cohomology of `Y ×_G X` relative to `Y ×_G A` and
`B ×_G X`, with coefficients in `k`. -/
def balancedTheory : EquivariantCohomologyTheory.{0, 0} G :=
  (splitHomologicalFunctor_balancedChains A k).cohomologyTheory (ModuleCat.of k k)

end TopComb
