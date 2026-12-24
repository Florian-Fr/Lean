module

public import TopComb.EquivariantHomotopy.StableSplittingLie.SplittingTheorem
public import TopComb.EquivariantHomotopy.StableStemSplittingLie.InfiniteWeylVanishing
public import TopComb.EquivariantHomotopy.StableStemSplittingLie.OrbitSplitting

/-!
# The splitting of the group `ω₀ᴳ(X⁺)`

Let `G` be a compact Lie group, `H` a closed subgroup and `W = NH/H`. For a `G`-space `X` with a
disjoint base point the space `E⁺ ∧ (X⁺)^H` is `(E × X^H)⁺`, and the splitting map (7.6) of T. tom
Dieck, *Transformation Groups*, de Gruyter, 1987, is a homomorphism
`ω₀ᵂ((E × X^H)⁺) → ω₀ᴳ(X⁺)` (`TopComb.LiePlusClasses.weylSplitting`).

* `TopComb.LiePlusClasses.bijective_sum_weylSplitting`: if `H_j`, `j ∈ J`, is a complete set of
  representatives of the conjugacy classes of closed subgroups and `E_j = EW_j`, then
  `⨁_j ω₀^{W_j}((EW_j × X^{H_j})⁺) → ω₀ᴳ(X⁺)` is an isomorphism, for Hausdorff `X`. For a point `X`
  this is II.(8.1), p. 156.
* `TopComb.LiePlusClasses.weylSummand_eq_zero`: the summand of `H` is zero, if `W` is infinite.
* `TopComb.LiePlusClasses.weylSplitting_map_unitOrbitClass`: for finite `W` the class of the orbit
  of `(e, x)` is mapped to the class of `x ∈ X^H`; compare II.(8.5), p. 157.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

open scoped ContDiff Manifold DirectSum

universe u v w

namespace TopComb

/-! ### The space `E⁺ ∧ (X⁺)^H` -/

section Space

variable {G : Type*} [Group G] (H : Subgroup G) (E : Type*) [TopologicalSpace E]
  [MulAction (NormalizerQuotient H) E] (X : Type*) [TopologicalSpace X] [MulAction G X]

/-- The pointed `W`-map `(E × X^H)⁺ → E⁺ ∧ (X⁺)^H`, `(e, x) ↦ e ∧ x`. -/
def prodHalfSmash : PointedEquivariantMap (NormalizerQuotient H)
    (AddBasepoint (E × fixedPoints H X))
      (HalfSmash E (fixedBase_fix H (AddBasepoint.smul_base (G := G) (Z := X)))) (Sum.inr ())
        Smash.base :=
  ⟨⟨⟨Sum.elim (fun p ↦ Smash.mk (Sum.inl p.1) ⟨Sum.inl p.2.1, fun h ↦ congrArg Sum.inl (p.2.2 h)⟩)
    fun _ ↦ Smash.base, (Collapse.continuous_mk.comp ((continuous_inl.comp continuous_fst).prodMk
      ((continuous_inl.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _))).sumElim
        continuous_const⟩, fun w t ↦ by
    rcases t with p | t
    · refine Eq.trans ?_ (Smash.smul_mk w (Sum.inl p.1) _).symm
      induction w using QuotientGroup.induction_on with
      | H n => rfl
    · exact (Smash.smul_base w).symm⟩, rfl⟩

/-- The map `(X^H)⁺ → X⁺` of the inclusion `X^H ⊆ X` is an embedding. -/
theorem isEmbedding_sumMap_val :
    Topology.IsEmbedding (Sum.map Subtype.val id : AddBasepoint (fixedPoints H X) →
      AddBasepoint X) := by
  refine (Topology.IsEmbedding.inl.comp .subtypeVal).sumElim_of_separatedNhds .inr
    ⟨range Sum.inl, range Sum.inr, isOpen_range_inl, isOpen_range_inr, ?_, subset_rfl, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x.1, rfl⟩
  · exact Set.isCompl_range_inl_range_inr.disjoint

/-- The homeomorphism `(X^H)⁺ ≅ (X⁺)^H`. -/
def addBasepointFixedPoints : AddBasepoint (fixedPoints H X) ≃ₜ fixedPoints H (AddBasepoint X) :=
  Topology.IsEmbedding.toHomeomorphOfSurjective
    (f := fun t : AddBasepoint (fixedPoints H X) ↦ (⟨Sum.map Subtype.val id t, fun h ↦ by
      rcases t with x | t
      · exact congrArg Sum.inl (x.2 h)
      · rfl⟩ : fixedPoints H (AddBasepoint X)))
    (.of_comp ((continuous_subtype_val.sumMap continuous_id).subtype_mk _) continuous_subtype_val
      (isEmbedding_sumMap_val H X)) (by
        rintro ⟨x | t, hx⟩
        · exact ⟨Sum.inl ⟨x, fun h ↦ Sum.inl_injective (hx h)⟩, rfl⟩
        · exact ⟨Sum.inr t, rfl⟩)

/-- The inverse of `(X^H)⁺ ≅ (X⁺)^H` at a point of `X^H`. -/
theorem addBasepointFixedPoints_symm_inl (x : X) (hx : (Sum.inl x : AddBasepoint X) ∈
    fixedPoints H (AddBasepoint X)) : (addBasepointFixedPoints H X).symm ⟨Sum.inl x, hx⟩ =
      Sum.inl ⟨x, fun h ↦ Sum.inl_injective (hx h)⟩ :=
  (addBasepointFixedPoints H X).symm_apply_eq.2 rfl

/-- The inverse of `(X^H)⁺ ≅ (X⁺)^H` at the base point. -/
theorem addBasepointFixedPoints_symm_inr (t : Unit) (hx : (Sum.inr t : AddBasepoint X) ∈
    fixedPoints H (AddBasepoint X)) : (addBasepointFixedPoints H X).symm ⟨Sum.inr t, hx⟩ =
      Sum.inr t :=
  (addBasepointFixedPoints H X).symm_apply_eq.2 rfl

/-- The map `E⁺ × Y⁺ → (E × Y)⁺`. -/
def _root_.TopComb.AddBasepoint.prodPair {E Y : Type*} :
    AddBasepoint E → AddBasepoint Y → AddBasepoint (E × Y) :=
  Sum.elim (fun e ↦ Sum.elim (fun y ↦ Sum.inl (e, y)) Sum.inr) fun t _ ↦ Sum.inr t

/-- The map `E⁺ × Y⁺ → (E × Y)⁺` is continuous. -/
theorem _root_.TopComb.AddBasepoint.continuous_prodPair {E Y : Type*} [TopologicalSpace E]
    [TopologicalSpace Y] :
    Continuous fun p : AddBasepoint E × AddBasepoint Y ↦ AddBasepoint.prodPair p.1 p.2 := by
  have h : Continuous (Sum.elim (Sum.elim Sum.inl fun _ ↦ Sum.inr ()) (fun _ ↦ Sum.inr ()) :
      ((E × Y) ⊕ (E × Unit)) ⊕ (Unit × AddBasepoint Y) → AddBasepoint (E × Y)) :=
    (continuous_inl.sumElim continuous_const).sumElim continuous_const
  refine (h.comp ((Homeomorph.prodSumDistrib.continuous.sumMap continuous_id).comp
    Homeomorph.sumProdDistrib.continuous)).congr fun p ↦ ?_
  obtain ⟨e | ⟨⟩, y | ⟨⟩⟩ := p <;> rfl

/-- The pointed `W`-map `E⁺ ∧ (X⁺)^H → (E × X^H)⁺`, inverse to `prodHalfSmash`. -/
def halfSmashProd : PointedEquivariantMap (NormalizerQuotient H)
    (HalfSmash E (fixedBase_fix H (AddBasepoint.smul_base (G := G) (Z := X))))
      (AddBasepoint (E × fixedPoints H X)) Smash.base (Sum.inr ()) :=
  Smash.desc _ _ AddBasepoint.smul_base
    (fun t x ↦ AddBasepoint.prodPair t ((addBasepointFixedPoints H X).symm x))
    (AddBasepoint.continuous_prodPair.comp
      (continuous_id.prodMap (addBasepointFixedPoints H X).symm.continuous))
    (fun w t x ↦ by
      obtain ⟨x | x, hx⟩ := x
      · have h1 : w • (⟨Sum.inl x, hx⟩ : fixedPoints H (AddBasepoint X)) =
            addBasepointFixedPoints H X (Sum.inl (w • ⟨x, fun h ↦ Sum.inl_injective (hx h)⟩)) := by
          induction w using QuotientGroup.induction_on with
          | H n => rfl
        rw [h1, Homeomorph.symm_apply_apply, addBasepointFixedPoints_symm_inl]
        rcases t with e | t <;> rfl
      · have h1 : w • (⟨Sum.inr x, hx⟩ : fixedPoints H (AddBasepoint X)) = ⟨Sum.inr x, hx⟩ := by
          induction w using QuotientGroup.induction_on with
          | H n => rfl
        rw [h1, addBasepointFixedPoints_symm_inr]
        rcases t with e | t <;> rfl) (fun x ↦ rfl) fun t ↦ by
        refine (congrArg (AddBasepoint.prodPair t)
          (addBasepointFixedPoints_symm_inr H X () _)).trans ?_
        rcases t with e | t <;> rfl

/-- The composite `(E × X^H)⁺ → E⁺ ∧ (X⁺)^H → (E × X^H)⁺` is the identity. -/
theorem halfSmashProd_comp :
    (halfSmashProd H E X).comp (prodHalfSmash H E X) = .id _ (Sum.inr ()) := by
  refine Subtype.ext (EquivariantMap.ext fun t ↦ ?_)
  rcases t with ⟨e, x⟩ | t
  · exact congrArg (AddBasepoint.prodPair (Sum.inl e)) (addBasepointFixedPoints_symm_inl H X x.1 _)
  · rfl

/-- The composite `E⁺ ∧ (X⁺)^H → (E × X^H)⁺ → E⁺ ∧ (X⁺)^H` is the identity. -/
theorem prodHalfSmash_comp :
    (prodHalfSmash H E X).comp (halfSmashProd H E X) = .id _ Smash.base := by
  refine Subtype.ext (EquivariantMap.ext fun z ↦ ?_)
  induction z using Smash.mk_induction with
  | h t x =>
    obtain ⟨x | x, hx⟩ := x
    · refine (congrArg (fun y ↦ (prodHalfSmash H E X).1 (AddBasepoint.prodPair t y))
        (addBasepointFixedPoints_symm_inl H X x hx)).trans ?_
      rcases t with e | t
      · rfl
      · exact (Smash.mk_left _).symm
    · refine (congrArg (fun y ↦ (prodHalfSmash H E X).1 (AddBasepoint.prodPair t y))
        (addBasepointFixedPoints_symm_inr H X x hx)).trans ?_
      refine Eq.trans ?_ (Smash.mk_right t).symm
      rcases t with e | t <;> rfl

end Space

/-! ### The splitting maps -/

namespace LiePlusClasses

section Weyl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ F M} [I.Boundaryless]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G] {H : Subgroup G} (A : NormalizerTangent I H)
  (E : Type) [TopologicalSpace E] [MulAction (NormalizerQuotient H) E]
  [ContinuousSMul (NormalizerQuotient H) E] (X : Type v) [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X]

variable (H) in
/-- The isomorphism `ω₀ᵂ((E × X^H)⁺) ≅ ω₀ᵂ(E⁺ ∧ (X⁺)^H)`. -/
def prodHalfSmashEquiv : LiePlusClasses (NormalizerQuotient H) (E × fixedPoints H X) ≃+
    StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H))
      (ZeroSphere.fix.{0} (NormalizerQuotient H))
        (HalfSmash.fix E (fixedBase_fix H (AddBasepoint.smul_base (G := G) (Z := X)))) where
  toFun := StableClassesOver.mapHom (.id _ _) (prodHalfSmash H E X)
  invFun := StableClassesOver.mapHom (.id _ _) (halfSmashProd H E X)
  left_inv z := by
    refine (StableClassesOver.mapHom_mapHom _ _ _ _ z).trans ?_
    rw [halfSmashProd_comp]
    exact DFunLike.congr_fun StableClassesOver.mapHom_id z
  right_inv z := by
    refine (StableClassesOver.mapHom_mapHom _ _ _ _ z).trans ?_
    rw [prodHalfSmash_comp]
    exact DFunLike.congr_fun StableClassesOver.mapHom_id z
  map_add' := map_add _

/-- **The splitting map** `ω₀ᵂ((E × X^H)⁺) → ω₀ᴳ(X⁺)`, `W = NH/H`, for a closed subgroup `H` of a
compact Lie group `G`: the map (7.6) of T. tom Dieck, *Transformation Groups*, p. 153, for the
pointed `G`-space `X⁺`. -/
def weylSplitting :
    LiePlusClasses (NormalizerQuotient H) (E × fixedPoints H X) →+ LiePlusClasses G X :=
  (weylSplittingLie A E (AddBasepoint.smul_base (G := G) (Z := X)) (.ofNat 0) :
    StableClassesOver _ _ _ →+ _).comp (prodHalfSmashEquiv H E X).toAddMonoidHom

omit [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [ContinuousSMul (NormalizerQuotient H) E] in
/-- **The summands with infinite** `W = NH/H` are zero. -/
theorem weylSummand_eq_zero [T2Space X] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [CompactSpace G] (hH : IsClosed (H : Set G)) [Infinite (NormalizerQuotient H)]
    (hE : IsFamilyClassifying (G := NormalizerQuotient H) {⊥} E)
    (z : LiePlusClasses (NormalizerQuotient H) (E × fixedPoints H X)) : z = 0 := by
  have := hG.isTopologicalGroup
  have := isCompact_iff_compactSpace.1 (Subgroup.isClosed_normalizer hH).isCompact
  have : CompactSpace (NormalizerQuotient H) :=
    (weylProj_surjective H).compactSpace (isOpenQuotientMap_weylProj H).continuous
  have := continuousSMul_weyl_fixedPoints H X
  have hW : TopologicalGroup.IsFiniteDimRealLieGroup (NormalizerQuotient H) :=
    isFiniteDimRealLieGroup_quotient (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _
      (Subgroup.isClosed_normalizer hH)) (hH.preimage continuous_subtype_val)
  exact eq_zero_of_classifying_prod hW hE z

section Points

variable [CompactSpace H] {hH : IsClosed (H : Set G)} {L : Type*} [NormedAddCommGroup L]
  [NormedSpace ℝ L] [FiniteDimensional ℝ L] [DistribMulAction H L] [SMulCommClass H ℝ L]
  {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H} (hL : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖)
  (hθ : letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ (h • l) = h • θ l)
  [DiscreteTopology (NormalizerQuotient H)] [Finite (NormalizerQuotient H)]
  {E X}

/-- **The splitting map on the class of a point**: for finite `W = NH/H`, `e ∈ E` and `x ∈ X^H` the
image in `ω₀ᵂ((E × X^H)⁺)` of the class of the orbit `W` under `w ↦ w(e, x)` is mapped to the
class of `x` in `ω₀ᴳ(X⁺)`, which is the element `x(f) = f_* tr_H(1)` of the map `f : G/H → X`,
`gH ↦ gx` (compare T. tom Dieck, *Transformation Groups*, (8.5), p. 157, and Exercise 7 of (8.13),
p. 160). -/
theorem weylSplitting_map_unitOrbitClass (e : E) (x : fixedPoints H X) :
    weylSplitting A E X (StableClassesOver.mapHom (.id _ _) (freeOrbitMap (e, x))
      (StableClassesOver.unitOrbitClass.{0} (NormalizerQuotient H))) =
        StableClassesOver.orbitPointClass.{0} hL hθ AddBasepoint.smul_base (Sum.inl x.1)
          fun h ↦ congrArg Sum.inl (x.2 h) := by
  have := A.compactSpace
  have h1 := A.continuousSMul_halfSmash E (AddBasepoint.smul_base (G := G) (Z := X))
  let β := (prodHalfSmash H E X).comp (freeOrbitMap (e, x))
  have h2 : prodHalfSmashEquiv H E X (StableClassesOver.mapHom (.id _ _) (freeOrbitMap (e, x))
      (StableClassesOver.unitOrbitClass.{0} (NormalizerQuotient H))) =
        StableClassesOver.mapHom (.id _ _) β
          (StableClassesOver.unitOrbitClass.{0} (NormalizerQuotient H)) :=
    StableClassesOver.mapHom_mapHom _ _ _ _ _
  refine (congrArg (weylSplittingLie A E (AddBasepoint.smul_base (G := G) (Z := X)) (.ofNat 0))
    h2).trans ?_
  refine (StableClassesOver.splittingLie_mapHom (hN := A.isClosed) A.norm_smul A.equiv_smul
    (SourceModel.zeroSphere.{0} H).proj (freeWeylMap H E AddBasepoint.smul_base) β _).trans ?_
  refine StableClassesOver.splittingLie_unitOrbitClass A.norm_smul A.equiv_smul hL hθ _ _
    (fun t ↦ rfl) _ ?_
  have h3 : (freeOrbitMap (e, x)).1 (Sum.inl (1 : NormalizerQuotient H)) = Sum.inl (e, x) :=
    (freeOrbitMap_inl (e, x) 1).trans (congrArg Sum.inl (one_smul _ (e, x)))
  exact congrArg (fun q ↦ (freeWeylMap H E (AddBasepoint.smul_base (G := G) (Z := X))).1
    (Inflated.of (weylProj H) ((prodHalfSmash H E X).1 q))) h3

end Points

end Weyl

section Sum

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ F M} [I.Boundaryless]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G] {J : Type w} [DecidableEq J] {H : J → Subgroup G}
  (A : ∀ j, NormalizerTangent I (H j)) (E : J → Type) [∀ j, TopologicalSpace (E j)]
  [∀ j, MulAction (NormalizerQuotient (H j)) (E j)]
  [∀ j, ContinuousSMul (NormalizerQuotient (H j)) (E j)]
  (X : Type v) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **The splitting of** `ω₀ᴳ(X⁺)` for a compact Lie group `G` and a Hausdorff `G`-space `X`: for a
complete set `H_j` of representatives of the conjugacy classes of closed subgroups and classifying
spaces `E_j` of the family `{1}` of `W_j = NH_j/H_j` the map
`⨁_j ω₀^{W_j}((E_j × X^{H_j})⁺) → ω₀ᴳ(X⁺)` is an isomorphism (T. tom Dieck, *Transformation Groups*,
Theorem II.(7.7), p. 154, for the pointed space `X⁺`). -/
theorem bijective_sum_weylSplitting [T2Space X] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosedConjugacyRepresentatives H)
    (hE : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (E j)) :
    Function.Bijective (DirectSum.toAddMonoid fun j ↦ weylSplitting (A j) (E j) X) := by
  refine bijective_toAddMonoid_of_bijective
    (f := fun j ↦ weylSplittingLie (A j) (E j) (AddBasepoint.smul_base (G := G) (Z := X))
      (.ofNat 0))
    (fun j ↦ (prodHalfSmashEquiv (H j) (E j) X).symm.toAddMonoidHom)
    (fun j ↦ (prodHalfSmashEquiv (H j) (E j) X).symm.bijective) (.id _) Function.bijective_id
    (fun j z ↦ ?_) (bijective_weylSplittingSumLie A (AddBasepoint.smul_base (G := G) (Z := X)) E hG
      hH hE (.ofNat 0))
  exact congrArg (weylSplittingLie (A j) (E j) _ (.ofNat 0))
    ((prodHalfSmashEquiv (H j) (E j) X).apply_symm_apply z)

end Sum

end LiePlusClasses

end TopComb
