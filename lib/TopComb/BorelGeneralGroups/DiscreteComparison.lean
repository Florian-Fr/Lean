module

public import TopComb.BorelGeneralGroups.Restriction
public import TopComb.BorelGeneralGroups.TrivialActions
public import TopComb.Cohomology.BorelInduction
public import TopComb.Cohomology.BorelPairs
public import TauCeti.Algebra.BigOperators.Finprod
public import TauCeti.Algebra.Homology.DerivedCategory.KProjective
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.NDRPair

/-!
# The two models of Borel cohomology for discrete groups

For a discrete group `G` there are two models of the universal space in the library: the
realization of the countable join of copies of `G` in the weak topology
(`TauCeti.universalGSpace`), and Milnor's join with the coarse topology (`TopComb.MilnorJoin`),
which is used for arbitrary topological groups. The underlying `G`-sets are the same, and the
identity map from the first to the second model is continuous. For a pair `(X, A)` of `G`-spaces it
gives a map of Borel pairs

`(EG ×_G X, EG ×_G A) → (EG ×_G X, EG ×_G A)`

from the first to the second model, which induces isomorphisms in singular cohomology with all
coefficients, is natural in `(X, A)`, and is compatible with the actions of the cohomology of the
classifying spaces. So the definitions of equivariant cohomology agree for discrete groups; compare
T. tom Dieck, *Transformation Groups*, de Gruyter 1987, III.(1.2).

* `TopComb.JoinBorel.weakJoinMap`: the map of the universal spaces;
* `TopComb.JoinBorel.isQuotientCoveringMap_milnorJoin`: for discrete `G` the map `EG → BG` is a
  covering;
* `TopComb.JoinBorel.discreteComparison`, `TopComb.JoinBorel.discreteComparison_naturality`,
  `TopComb.JoinBorel.discreteComparison_proj`: the map of Borel pairs;
* `TopComb.JoinBorel.isIso_discreteComparison`: the isomorphism;
* `TopComb.JoinBorel.comparisonBase`, `TopComb.JoinBorel.isIso_comparisonBase`: the comparison of
  the classifying spaces;
* `TopComb.JoinBorel.discreteComparison_baseAct`: compatibility with the module structures.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set Topology MulAction TauCeti TopCat
  AlgebraicTopology Function

namespace TopComb.JoinBorel

open MilnorJoin

/-! ### The map of the universal spaces -/

section WeakJoin

variable {G : Type} (x : universalGSpace G)

/-- The sum of the barycentric coordinates of `x` at the vertices with first index `n`. -/
def joinWeight (n : ℕ) : ℝ := ∑ v ∈ x.1.support with v.1 = n, x.1 v

/-- The barycentric coordinates are not negative. -/
theorem coord_nonneg (v : Σ _ : ℕ, G) : 0 ≤ x.1 v := (mem_indexedJoin_realization_iff.1 x.2).1 v

/-- A vertex with positive coordinate has all the weight of its index. -/
theorem joinWeight_of_pos {n : ℕ} {g : G} (h : 0 < x.1 ⟨n, g⟩) : joinWeight x n = x.1 ⟨n, g⟩ := by
  refine (Finset.sum_eq_single_of_mem (⟨n, g⟩ : Σ _ : ℕ, G) ?_ fun v hv hvg ↦ ?_)
  · exact Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h.ne', rfl⟩
  · obtain ⟨hv, hvn⟩ := Finset.mem_filter.1 hv
    exact absurd ((mem_indexedJoin_realization_iff.1 x.2).2.2 v ⟨n, g⟩
      (Finsupp.mem_support_iff.1 hv) h.ne' hvn) hvg

/-- If the weight of the index `n` is positive, one of the vertices has a positive coordinate. -/
theorem exists_coord_pos {n : ℕ} (h : 0 < joinWeight x n) : ∃ g : G, 0 < x.1 ⟨n, g⟩ := by
  obtain ⟨⟨m, g⟩, hv, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  obtain rfl : m = n := (Finset.mem_filter.1 hv).2
  exact ⟨g, (coord_nonneg x _).lt_of_ne' hpos⟩

/-- The point of Milnor's join with the coarse topology that has the same coordinates. -/
def weakJoinFun : MilnorJoin G where
  weight := joinWeight x
  nonneg n := Finset.sum_nonneg fun v _ ↦ coord_nonneg x v
  finite := (x.1.support.image Sigma.fst).finite_toSet.subset fun n hn ↦ by
    obtain ⟨g, hg⟩ := exists_coord_pos x
      ((Finset.sum_nonneg fun v _ ↦ coord_nonneg x v).lt_of_ne' hn)
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨n, g⟩, Finsupp.mem_support_iff.2 hg.ne', rfl⟩)
  sum := by
    have h₁ : ∑ n ∈ x.1.support.image Sigma.fst, joinWeight x n = 1 :=
      (Finset.sum_fiberwise_of_maps_to (fun v hv ↦ Finset.mem_image_of_mem _ hv) _).trans
        (mem_indexedJoin_realization_iff.1 x.2).2.1
    rw [← h₁]
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ Finset.sum_eq_zero fun v hv ↦ ?_
    obtain ⟨hv, hvn⟩ := Finset.mem_filter.1 hv
    exact absurd (Finset.mem_image.2 ⟨v, hv, hvn⟩) hn
  label n h := (exists_coord_pos x h).choose

/-- The label of an index is `g` if the vertex `(n, g)` has a positive coordinate. -/
theorem label_weakJoinFun_eq_iff {n : ℕ} (h : 0 < joinWeight x n) (g : G) :
    (weakJoinFun x).label n h = g ↔ 0 < x.1 ⟨n, g⟩ := by
  have h₁ : 0 < x.1 ⟨n, (weakJoinFun x).label n h⟩ := (exists_coord_pos x h).choose_spec
  refine ⟨fun h' ↦ h' ▸ h₁, fun h' ↦ ?_⟩
  have h₂ := (mem_indexedJoin_realization_iff.1 x.2).2.2 _ _ h₁.ne' h'.ne' rfl
  simpa using h₂

variable [Group G]

/-- The map from the weak join to Milnor's join is equivariant. -/
theorem weakJoinFun_smul (g : G) : weakJoinFun (g • x) = g • weakJoinFun x := by
  have hw (n : ℕ) : joinWeight (g • x) n = joinWeight x n := by
    by_cases h : 0 < joinWeight x n
    · obtain ⟨a, ha⟩ := exists_coord_pos x h
      have h' : 0 < (g • x).1 ⟨n, g * a⟩ := by
        rwa [universalGSpace_smul_apply, inv_mul_cancel_left]
      rw [joinWeight_of_pos _ h', joinWeight_of_pos _ ha, universalGSpace_smul_apply,
        inv_mul_cancel_left]
    · by_contra hne
      have h₀ : 0 < joinWeight (g • x) n := by
        have h₁ : 0 ≤ joinWeight (g • x) n := Finset.sum_nonneg fun v _ ↦ coord_nonneg _ v
        have h₂ : 0 ≤ joinWeight x n := Finset.sum_nonneg fun v _ ↦ coord_nonneg _ v
        exact h₁.lt_of_ne' fun h₃ ↦ hne (h₃.trans (le_antisymm h₂ (not_lt.1 h)))
      obtain ⟨a, ha⟩ := exists_coord_pos _ h₀
      rw [universalGSpace_smul_apply] at ha
      exact h (by rwa [joinWeight_of_pos _ ha])
  refine MilnorJoin.ext hw fun n hx hy ↦ ?_
  refine (label_weakJoinFun_eq_iff (g • x) hx _).2 ?_
  have h₁ : 0 < x.1 ⟨n, (weakJoinFun x).label n hy⟩ := (label_weakJoinFun_eq_iff x hy _).1 rfl
  rw [universalGSpace_smul_apply]
  change 0 < x.1 ⟨n, g⁻¹ * (g * (weakJoinFun x).label n hy)⟩
  rwa [inv_mul_cancel_left]

omit [Group G] in
/-- The weights are continuous on the weak join. -/
theorem continuous_joinWeight (n : ℕ) : Continuous fun x : universalGSpace G ↦ joinWeight x n := by
  have h := (AbstractSimplicialComplex.openStarControl (indexedJoin fun _ : ℕ ↦ G)
    {v | v.1 = n}).continuous
  have h₁ : Continuous fun x : universalGSpace G ↦
      1 - ((AbstractSimplicialComplex.openStarControl (indexedJoin fun _ : ℕ ↦ G)
        {v | v.1 = n} x : unitInterval) : ℝ) :=
    continuous_const.sub (continuous_subtype_val.comp h)
  refine h₁.congr fun x ↦ ?_
  rw [AbstractSimplicialComplex.coe_openStarControl_apply, sub_sub_cancel]
  exact TauCeti.finsum_mem_eq_sum_filter_of_support_subset _ _ (Finsupp.fun_support_eq _).subset

variable [TopologicalSpace G] [DiscreteTopology G]

/-- **The comparison of the universal spaces** of a discrete group: the identity map from the
countable join with the weak topology to Milnor's join, as an equivariant map. -/
def weakJoinMap : EquivariantMap G (universalGSpace G) (MilnorJoin G) where
  toFun := weakJoinFun
  continuous_toFun := MilnorJoin.continuous continuous_joinWeight fun n ↦
    continuous_discrete_rng.2 fun g ↦ by
      have h := (indexedJoin fun _ : ℕ ↦ G).isOpen_openStarRealization ⟨n, g⟩
      refine (congrArg IsOpen (Set.ext fun z ↦ ?_)).mp (h.preimage continuous_subtype_val)
      exact (AbstractSimplicialComplex.mem_openStarRealization _).trans
        (label_weakJoinFun_eq_iff z.1 z.2 g).symm
  map_smul' g x := weakJoinFun_smul x g

/-- For a discrete group `G` the projection `EG → BG` of Milnor's join is a covering with group
`G`. -/
theorem isQuotientCoveringMap_milnorJoin :
    IsQuotientCoveringMap (Quotient.mk (orbitRel G (MilnorJoin G))) G := by
  refine isQuotientCoveringMap_quotientMk_of_smul_disjoint fun e ↦ ?_
  obtain ⟨n, hn⟩ := e.exists_pos
  let D : Set (MilnorJoin G) := {e | 0 < e.weight n}
  have hD : IsOpen D := isOpen_lt continuous_const (MilnorJoin.continuous_weight n)
  let U : Set (MilnorJoin G) := {a | a ∈ D ∧ columnLabel n a = columnLabel n e}
  have hU : IsOpen U := by
    have h := hD.isOpenMap_subtype_val _
      ((isOpen_discrete {columnLabel n e}).preimage (continuous_columnLabel (G := G) n))
    refine (congrArg IsOpen (Set.ext fun a ↦ ?_)).mp h
    exact ⟨fun ⟨b, hb, hba⟩ ↦ hba ▸ ⟨b.2, hb⟩, fun ha ↦ ⟨⟨a, ha.1⟩, ha.2, rfl⟩⟩
  refine ⟨U, hU.mem_nhds ⟨hn, rfl⟩, fun g hg ↦ ?_⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, hga⟩ := hg
  have h : columnLabel n (g • a) = columnLabel n e := hga.2
  rw [columnLabel_smul ha.1, ha.2] at h
  exact mul_eq_right.1 h

end WeakJoin

/-! ### The comparison of the Borel pairs -/

section Pairs

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] {X : Type}
  [TopologicalSpace X] [MulAction G X]

variable (G X) in
/-- The comparison map `EG ×_G X → EG ×_G X`, `[e, x] ↦ [e, x]`, from the weak to the coarse
model. -/
def comparisonMap : C(borelSpace G X, Space G X) :=
  ⟨Quotient.map' (fun p ↦ (weakJoinMap p.1, p.2)) fun _ _ ⟨g, hg⟩ ↦
    ⟨g, by rw [← hg]; exact Prod.ext (weakJoinMap.map_smul' g _).symm rfl⟩,
    Continuous.quotient_map' ((weakJoinMap.continuous_toFun.comp continuous_fst).prodMk
      continuous_snd) _⟩

/-- The comparison map on the class of a point. -/
theorem comparisonMap_mk (e : universalGSpace G) (x : X) :
    comparisonMap G X (borelMk G e x) = Quotient.mk _ (weakJoinMap e, x) := rfl

variable [ContinuousConstSMul G X] {S : Type*} [Ring S] (R : ModuleCat.{0} S) [Projective R]
  (k : Type*) [Ring k] [Linear k (ModuleCat.{0} S)] (M : ModuleCat.{0} S)

omit [TopologicalSpace G] [DiscreteTopology G] [MulAction G X] [ContinuousConstSMul G X]
  [Group G] in
/-- A weak homotopy equivalence induces isomorphisms in singular cohomology, for spaces which need
not have the homotopy type of a CW complex. -/
theorem isIso_cohomologyMap_of_weakEquivalence {Y : Type} [TopologicalSpace Y] {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquivalence) (n : ℕ) :
    IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (ofHom f) n) := by
  have := hf.quasiIso_chainComplexMap R
  have h : HomologicalComplex.homotopyEquivalences _ _
      (TopCat.singularCochainComplexMap (R := R) (k := k) (M := M) (TopCat.ofHom f)) :=
    ChainComplex.homotopyEquivalences_linearYonedaFunctor_map_of_projective _ k M
  have := (HomologicalComplex.mem_quasiIso_iff _).1 (homotopyEquivalences_le_quasiIso _ _ _ h)
  infer_instance

omit [TopologicalSpace G] [DiscreteTopology G] [MulAction G X] [ContinuousConstSMul G X]
  [Group G] [Projective R] in
/-- A homeomorphism induces isomorphisms in singular cohomology. -/
theorem isIso_cohomologyMap_homeomorph {Y : Type} [TopologicalSpace Y] (h : X ≃ₜ Y) (n : ℕ) :
    IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (ofHom (⟨h, h.continuous⟩ : C(X, Y))) n) :=
  h.toHomotopyEquiv.isIso_singularCohomologyMap R k M n

/-- The comparison map induces isomorphisms in singular cohomology. -/
theorem isIso_comparisonMap (n : ℕ) :
    IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (ofHom (comparisonMap G X))
      n) := by
  have hc : ContractibleSpace (MilnorJoin G) :=
    (isUniversalPrincipal_iff.1 (isUniversalPrincipal_milnorJoin (G := G))).2
  -- the space `W = EG ×_G (EG × X)` with its projections to both models
  let W := BalancedProduct G (MilnorJoin G) (universalGSpace G × X)
  let p₁ : C(W, borelSpace G X) :=
    BalancedProduct.quotientProj (MilnorJoin G) (isQuotientCoveringMap_borelMk G X)
  let p₂ : C(BalancedProduct G (universalGSpace G) (MilnorJoin G × X), Space G X) :=
    BalancedProduct.quotientProj (universalGSpace G)
      (BalancedProduct.isQuotientCoveringMap_mk X isQuotientCoveringMap_milnorJoin)
  let w : W ≃ₜ BalancedProduct G (universalGSpace G) (MilnorJoin G × X) := balancedProductSwap
  let s : C(borelSpace G X, W) :=
    ⟨Quotient.map' (fun p ↦ (weakJoinMap p.1, p)) fun _ _ ⟨g, hg⟩ ↦
      ⟨g, by rw [← hg]; exact Prod.ext (weakJoinMap.map_smul' g _).symm rfl⟩,
      Continuous.quotient_map' ((weakJoinMap.continuous_toFun.comp continuous_fst).prodMk
        continuous_id) _⟩
  have h₁ : IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (ofHom p₁) n) :=
    isIso_cohomologyMap_of_weakEquivalence R k M (isWeakHomotopyEquivalence_quotientProj
      (E := MilnorJoin G) (isQuotientCoveringMap_borelMk G X)) n
  have h₂ : IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (ofHom p₂) n) :=
    isIso_cohomologyMap_of_weakEquivalence R k M (isWeakHomotopyEquivalence_quotientProj
      (E := universalGSpace G)
      (BalancedProduct.isQuotientCoveringMap_mk X isQuotientCoveringMap_milnorJoin)) n
  have hw : IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (ofHom (⟨w, w.continuous⟩ : C(_, _))) n) := isIso_cohomologyMap_homeomorph R k M w n
  have hs₁ : ofHom s ≫ ofHom p₁ = 𝟙 _ := TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl
  have hs₂ : ofHom s ≫ ofHom (⟨w, w.continuous⟩ : C(_, _)) ≫ ofHom p₂ = ofHom (comparisonMap G X) :=
    TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl
  have hs : IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (ofHom s) n) := by
    have h₃ := TopCat.singularCohomologyMap_comp (R := R) (k := k) (M := M) (ofHom s) (ofHom p₁) n
    rw [hs₁, TopCat.singularCohomologyMap_id] at h₃
    exact (IsIso.eq_inv_of_hom_inv_id h₃.symm) ▸ inferInstance
  rw [← hs₂, TopCat.singularCohomologyMap_comp, TopCat.singularCohomologyMap_comp]
  infer_instance

variable (G) in
/-- The composite `EG → EG → BG` of the comparison of the universal spaces with the projection. -/
def weakJoinProj : C(universalGSpace G, MilnorJoin.Base G) :=
  ⟨fun e ↦ Quotient.mk _ (weakJoinMap e),
    continuous_quotient_mk'.comp weakJoinMap.continuous_toFun⟩

/-- The composite `EG → EG → BG` is constant on the orbits. -/
theorem factorsThrough_weakJoinProj :
    FactorsThrough (weakJoinProj G) (classifyingSpaceProj G) := fun e e' h ↦ by
  obtain ⟨g, rfl⟩ := classifyingSpaceProj_eq_iff.1 h
  exact Quotient.sound ⟨g, (weakJoinMap.map_smul' g _).symm⟩

variable (G) in
/-- The comparison map `BG → BG`, `[e] ↦ [e]`, of the classifying spaces. -/
def comparisonBase : C(classifyingSpace G, MilnorJoin.Base G) :=
  IsQuotientMap.lift (f := ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩)
    (isQuotientMap_classifyingSpaceProj G) (weakJoinProj G) factorsThrough_weakJoinProj

/-- The comparison map of the classifying spaces on the class of a point. -/
theorem comparisonBase_proj (e : universalGSpace G) :
    comparisonBase G (classifyingSpaceProj G e) = Quotient.mk _ (weakJoinMap e) :=
  DFunLike.congr_fun (g := weakJoinProj G)
    (IsQuotientMap.lift_comp (f := ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩)
      (isQuotientMap_classifyingSpaceProj G) _ factorsThrough_weakJoinProj) e

/-- The comparison map of the classifying spaces induces isomorphisms in singular cohomology. -/
theorem isIso_comparisonBase (n : ℕ) :
    IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (ofHom (comparisonBase G))
      n) := by
  let : MulAction G PUnit.{1} := { smul := fun _ x ↦ x, one_smul _ := rfl, mul_smul _ _ _ := rfl }
  have : ContinuousSMul G PUnit.{1} := ⟨continuous_const⟩
  have hX (g : G) (x : PUnit.{1}) : g • x = x := rfl
  let q : C(universalGSpace G, classifyingSpace G) :=
    ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩
  let j : C(universalGSpace G, borelSpace G PUnit.{1}) :=
    ⟨fun e ↦ borelMk G e PUnit.unit, (isOpenQuotientMap_borelMk (G := G)).continuous.comp
      (continuous_id.prodMk continuous_const)⟩
  have hj : FactorsThrough j q := fun e e' h ↦ by
    obtain ⟨g, rfl⟩ := classifyingSpaceProj_eq_iff.1 h
    exact borelMk_smul_diag g e' PUnit.unit
  let r : C(classifyingSpace G, borelSpace G PUnit.{1}) :=
    IsQuotientMap.lift (f := q) (isQuotientMap_classifyingSpaceProj G) j hj
  have hr (e : universalGSpace G) : r (classifyingSpaceProj G e) = borelMk G e PUnit.unit :=
    DFunLike.congr_fun (g := j) (IsQuotientMap.lift_comp (f := q)
      (isQuotientMap_classifyingSpaceProj G) j hj) e
  let a : borelSpace G PUnit.{1} ≃ₜ classifyingSpace G :=
    { toFun := borelBaseProj G PUnit.{1}
      invFun := r
      left_inv := fun z ↦ by
        obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
        exact (congrArg r (borelBaseProj_mk e x)).trans (hr e)
      right_inv := fun z ↦ by
        obtain ⟨e, rfl⟩ := classifyingSpaceProj_surjective G z
        exact (congrArg (borelBaseProj G PUnit.{1}) (hr e)).trans (borelBaseProj_mk e _) }
  let b : Space G PUnit.{1} ≃ₜ MilnorJoin.Base G := (trivialHomeomorph hX).trans
    (Homeomorph.prodPUnit _)
  have ha := isIso_cohomologyMap_homeomorph R k M a n
  have hb := isIso_cohomologyMap_homeomorph R k M b n
  have hc := isIso_comparisonMap (G := G) (X := PUnit.{1}) R k M n
  have h : ofHom (⟨a, a.continuous⟩ : C(_, _)) ≫ ofHom (comparisonBase G) =
      ofHom (comparisonMap G PUnit.{1}) ≫ ofHom (⟨b, b.continuous⟩ : C(_, _)) :=
    TopCat.ext fun z ↦ by
      obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
      exact (congrArg (comparisonBase G) (borelBaseProj_mk e x)).trans (comparisonBase_proj e)
  have h' := congrArg (fun f ↦ TopCat.singularCohomologyMap (R := R) (k := k) (M := M) f n) h
  simp only [TopCat.singularCohomologyMap_comp] at h'
  have h'' : IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (ofHom (comparisonBase G)) n ≫ TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
        (ofHom (⟨a, a.continuous⟩ : C(_, _))) n) := h' ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
        (ofHom (⟨a, a.continuous⟩ : C(_, _))) n)

end Pairs

section Comparison

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] {X Y : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] (A : SubMulAction G X) (B : SubMulAction G Y)

/-- **The comparison of the two models of the Borel pair of a discrete group**: the map
`(X_G, A_G) → (X_G, A_G)`, `[e, x] ↦ [e, x]`, from the model with the weak topology on `EG` to the
model with Milnor's topology. -/
def discreteComparison : borelPair A ⟶ pair A :=
  TopPair.ofHom (X := borelPair A) (Y := pair A) (ofHom (comparisonMap G X))
    (ofHom (comparisonMap G A)) (TopCat.ext fun z ↦ by
      obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
      exact (congrArg (comparisonMap G X) (borelMap_mk (Volovikov.subMulActionIncl A) e x)).symm)

/-- **The two models of equivariant cohomology agree for discrete groups** (T. tom Dieck,
*Transformation Groups*, III.(1.2)): the comparison map induces isomorphisms
`Hⁿ_G(X, A; M) ≅ Hⁿ_G(X, A; M)` from the model with Milnor's topology to the model with the weak
topology, for every module `M` of coefficients. -/
theorem isIso_discreteComparison {S : Type*} [Ring S] (R : ModuleCat.{0} S) [Projective R]
    (k : Type*) [Ring k] [Linear k (ModuleCat.{0} S)] (M : ModuleCat.{0} S) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (discreteComparison A) n) := by
  refine TopPair.isIso_singularCohomologyMap_of_forall_isIso (discreteComparison A)
    (fun m ↦ ?_) (fun m ↦ ?_) n
  · exact isIso_comparisonMap (G := G) (X := X) R k M m
  · exact isIso_comparisonMap (G := G) (X := A) R k M m

variable {A B} in
/-- The restriction `A → B` of an equivariant map of pairs `(X, A) → (Y, B)`. -/
def restrictMap (f : EquivariantMap G X Y) (hf : ∀ x ∈ A, f x ∈ B) : EquivariantMap G A B where
  toFun x := ⟨f x, hf x x.2⟩
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
  map_smul' g x := Subtype.ext (f.map_smul' g x)

variable {A B} in
/-- The map of Borel pairs of an equivariant map, in the model with the weak topology on `EG`. -/
def weakInducedPair (f : EquivariantMap G X Y) (hf : ∀ x ∈ A, f x ∈ B) :
    borelPair A ⟶ borelPair B :=
  TopPair.ofHom (X := borelPair A) (Y := borelPair B) (ofHom (AlgebraicTopology.borelMap f))
    (ofHom (AlgebraicTopology.borelMap (restrictMap f hf)))
    (TopCat.ext fun z ↦ by
      obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
      exact (congrArg (AlgebraicTopology.borelMap (Volovikov.subMulActionIncl B))
        (borelMap_mk _ e x)).trans
        ((borelMap_mk _ e _).trans ((congrArg (AlgebraicTopology.borelMap f)
          (borelMap_mk (Volovikov.subMulActionIncl A) e x)).trans
          (borelMap_mk f e _)).symm))

/-- The comparison of the two models is natural for equivariant maps of pairs. -/
theorem discreteComparison_naturality (f : EquivariantMap G X Y) (hf : ∀ x ∈ A, f x ∈ B) :
    weakInducedPair f hf ≫ discreteComparison B = discreteComparison A ≫ inducedPair A B f hf := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ ?_)
  obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
  refine (congrArg (comparisonMap G Y) (borelMap_mk f e x)).trans ?_
  exact Quotient.sound ⟨1, Prod.ext ((one_smul _ _).trans (MilnorJoin.mapHom_id _)) (one_smul _ _)⟩

/-- The comparison of the two models lies over the comparison of the classifying spaces. -/
theorem discreteComparison_proj :
    TopPair.Hom.fst (discreteComparison A) ≫ projHom G X =
      ofHom (borelBaseProj G X) ≫ ofHom (comparisonBase G) :=
  TopCat.ext fun z ↦ by
    obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
    exact ((congrArg (comparisonBase G) (borelBaseProj_mk e x)).trans (comparisonBase_proj e)).symm

omit [Group G] [TopologicalSpace G] [DiscreteTopology G] in
/-- The two notations for the product `g^*(x) ⌣ y` of a cohomology class `x` of `Z` and a class `y`
of a pair `P` along a map `g` from the ambient space of `P` to `Z`. -/
theorem pullbackCup_eq_cup {k : Type} [CommRing k] (P : TopPair.{0}) {Z : TopCat.{0}}
    (g : P.fst ⟶ Z) {p q n : ℕ} (h : p + q = n) (x : CohomologyGroup k Z p)
    (y : PairCohomology.Group k P q) :
    P.pullbackCup (ModuleCat.of k k) g q p n h y x =
      PairCohomology.cup h (cohomologyMap g p x) y := by
  rw [TopPair.pullbackCup_apply]
  exact SerrePages.pairSingularCup_rightUnitor_eq _ _ _

/-- **The comparison of the two models is compatible with the actions of the cohomology of the
classifying spaces**: it carries `x y`, for `x ∈ Hᵖ(BG; k)` and `y ∈ H^q_G(X, A; k)`, to the product
of the images of `x` and `y`. -/
theorem discreteComparison_baseAct {k : Type} [CommRing k] {p q n : ℕ} (h : p + q = n)
    (x : CohomologyGroup k (of (MilnorJoin.Base G)) p) (y : PairCohomology.Group k (pair A) q) :
    PairLocalization.rel (ModuleCat.of k k) (discreteComparison A) n (baseAct A h x y) =
      (borelPair A).pullbackCup (ModuleCat.of k k) (ofHom (borelBaseProj G X)) q p n h
        (PairLocalization.rel (ModuleCat.of k k) (discreteComparison A) q y)
        (cohomologyMap (ofHom (comparisonBase G)) p x) := by
  refine Eq.trans ?_ (TopPair.pullbackCup_naturality (discreteComparison A)
    (ofHom (borelBaseProj G X)) (projHom G X) (ofHom (comparisonBase G))
    (discreteComparison_proj A) h y x).symm
  refine congrArg (PairLocalization.rel (ModuleCat.of k k) (discreteComparison A) n) ?_
  exact (pullbackCup_eq_cup (pair A) (projHom G X) h x y).symm

end Comparison

end TopComb.JoinBorel
