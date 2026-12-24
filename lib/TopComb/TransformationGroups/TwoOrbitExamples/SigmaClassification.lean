module

public import TopComb.TransformationGroups.TwoOrbitExamples.SigmaInvariant
public import TopComb.TransformationGroups.TwoOrbitExamples.UnitaryManifold
public import TopComb.TransformationGroups.KnotSpaceExhaust
public import TopComb.TransformationGroups.SigmaSelfEquivalenceManifold
public import TopComb.TransformationGroups.SigmaSpaceSpheres

/-!
# The `O(n)`-spaces over `D²` and their invariant in `ℕ`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.6.3
(pp. 257–260). Let `n ≥ 2` and let `W` be a Hausdorff `O(n)`-space over `D²` with orbit type
`O(n)/O(n - 1)` over the boundary circle and `O(n)/O(n - 2)` inside.

* `TopComb.orthogonalOverDisk_isProper`: `W` is proper.
* `TopComb.orthogonalOverDisk_isLocallySmooth`, `TopComb.orthogonalOverDisk_isLocallyEuclidean`:
  `W` is a `(2n - 1)`-manifold with locally smooth action.
* `TopComb.secondClassification_orthogonal_sigma`: the bijection of the classes of proper
  `O(n)`-spaces over `D²` with `ℕ` takes the class of `Σ_k^{2n-1}` to `|k|`.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix unitInterval TauCeti

open scoped TopComb.SecondClassification

namespace TopComb

/-! ### All spaces with one regular bundle -/

section General

universe u

attribute [local instance] balancedProductSMulLeft

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K)
  {B X : Type u} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  {τ : X → OrbitType G}
  {P : Type u} [TopologicalSpace P] [T2Space P] [MulAction (NormalizerQuotient H) P]
  {pP : P → c.regular} (hP : HasEquivariantCharts (NormalizerQuotient H) pP)
  (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)

/-- **The regular bundle over a contractible space is `G/H ×_N P`** for each principal `N`-bundle
`P` over `X₁` (Bredon, *Introduction to Compact Transformation Groups*, p. 257). -/
theorem restrict_regular_equivalent_regularSpaceOver [T2Space X]
    [ContractibleSpace c.regular] (hX₁ : HereditarilyParacompact c.regular)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) {W : Type*} [TopologicalSpace W] [MulAction G W]
    [ContinuousSMul G W] [T2Space W] (s : SpaceOver τ W) :
    (s.restrict c.regular).Equivalent
      (regularSpaceOver c hP (orbitType_regular_of_forall_ne c hτH)) := by
  have := continuousSMul_regularSpace c hP
  have := hP.continuousSMul
  have := t2Space_balancedProduct (E := P) hH
  exact ((s.restrict c.regular).equivalent_productSpaceOver hG hH hX₁
    (orbitType_regular_of_forall_ne c hτH)).trans
      ((regularSpaceOver c hP _).equivalent_productSpaceOver hG hH hX₁
        (orbitType_regular_of_forall_ne c hτH)).symm

end General

/-! ### `O(n)`-spaces over `D²` -/

variable {n : ℕ}

theorem diskOrbitStructure_bottom (z : Circle) :
    diskOrbitStructure n (diskCollar.bottom z) = OrbitType.mk (orthogonalStabilizer n 1) :=
  diskOrbitStructure_onI_zero z

instance contractibleSpace_diskTwo : ContractibleSpace (closedBall (0 : ℂ) 1) :=
  (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩

section Spaces

variable (hn : 2 ≤ n) {W : Type} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W] [T2Space W]

include hn in
/-- **Every `O(n)`-space over `D²` is proper** (Bredon, *Introduction to Compact Transformation
Groups*, Example V.6.3 (p. 257)): `(O(n)/O(n - 1))^{O(n - 2)} = S¹` is connected. -/
theorem orthogonalOverDisk_isProper (s : SpaceOver (diskOrbitStructure n) W) :
    IsProper.{0, 0, 0, 0} (orthogonalStabilizer_two_le_one hn) diskCollar s :=
  isProper_of_connected hn diskCollar diskOrbitStructure_onI_zero
    diskOrbitStructure_of_forall_ne s

include hn in
/-- **An `O(n)`-space over `D²` is locally equivalent to `Σ_k^{2n-1}`** for each `k`. -/
theorem exists_equivalent_restrict_sigmaSpace (s : SpaceOver (diskOrbitStructure n) W) (k : ℤ)
    (x : closedBall (0 : ℂ) 1) : ∃ O : Set (closedBall (0 : ℂ) 1), IsOpen O ∧ x ∈ O ∧
      (s.restrict O).Equivalent ((sigmaSpaceOver hn k).restrict O) := by
  have hmem : ∀ x : closedBall (0 : ℂ) 1, x ∈ range diskCollar.bottom ↔ ‖(x : ℂ)‖ = 1 := by
    intro x
    constructor
    · rintro ⟨z, rfl⟩
      exact (congrArg norm (coe_diskCollar_onI_zero z)).trans (Circle.norm_coe z)
    · intro h
      exact ⟨⟨x, mem_sphere_zero_iff_norm.2 h⟩, Subtype.ext (coe_diskCollar_onI_zero _)⟩
  have hB : (range diskCollar.bottom)ᶜ = Subtype.val ⁻¹' ball (0 : ℂ) 1 := by
    ext x
    rw [mem_compl_iff, hmem, mem_preimage, mem_ball_zero_iff]
    exact ⟨(mem_closedBall_zero_iff.1 x.2).lt_of_ne, fun h => h.ne⟩
  have hcontr : ContractibleSpace ↥(range diskCollar.bottom)ᶜ := by
    rw [hB]
    have := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    refine (Homeomorph.contractibleSpace (Y := ball (0 : ℂ) 1)
      ⟨⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, ball_subset_closedBall x.2⟩, x.2⟩,
        fun _ => rfl, fun _ => rfl⟩, ?_, ?_⟩)
    · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    · exact (continuous_subtype_val.subtype_mk _).subtype_mk _
  exact exists_equivalent_restrict_of_collar diskCollar (isFiniteDimRealLieGroup_orthogonalGroup n)
    (orthogonalStabilizer_two_le_one hn) (isClosed_orthogonalStabilizer_two hn)
    (isClosed_orthogonalStabilizer_one hn) (isPreconnected_fixedPointsNormalizer_orthogonal hn)
    HereditarilyParacompact.of_metrizableSpace diskCollar.isClosedEmbedding_bottom.isClosed_range
    HereditarilyParacompact.of_metrizableSpace diskOrbitStructure_bottom
    (fun x hx => diskOrbitStructure_of_forall_ne x fun z hz => hx ⟨z, hz.symm⟩)
    s (sigmaSpaceOver hn k) x

include hn in
/-- **An `O(n)`-space over `D²` is a `(2n - 1)`-manifold** (Bredon, *Introduction to Compact
Transformation Groups*, Example V.6.3 (p. 257)): it is locally Euclidean of dimension `2n - 1`. -/
theorem orthogonalOverDisk_isLocallyEuclidean (s : SpaceOver (diskOrbitStructure n) W) :
    Cech.IsLocallyEuclidean (2 * n - 1) W :=
  .of_locally_equivalent (exists_equivalent_restrict_sigmaSpace hn s 1)
    (SigmaSpace.isLocallyEuclidean 1 hn)

/-- `O(n)` acting on `ℝⁿ × ℝⁿ` by `g (u, v) = (g u, g v)`. -/
def orthogonalPairRep (n : ℕ) : Representation ℝ (orthogonalGroup (Fin n) ℝ)
    (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) where
  toFun A :=
    { toFun := fun x => WithLp.toLp 2 (A • x.fst, A • x.snd)
      map_add' := fun x y => by
        refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
        · exact smul_add A x.fst y.fst
        · exact smul_add A x.snd y.snd
      map_smul' := fun r x => by
        refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
        · exact smul_comm A r x.fst
        · exact smul_comm A r x.snd }
  map_one' := LinearMap.ext fun x =>
    congrArg (WithLp.toLp 2) (Prod.ext (one_smul _ x.fst) (one_smul _ x.snd))
  map_mul' A B := LinearMap.ext fun x =>
    congrArg (WithLp.toLp 2) (Prod.ext (mul_smul A B x.fst) (mul_smul A B x.snd))

instance continuousSMul_roundSphere :
    ContinuousSMul (orthogonalGroup (Fin n) ℝ) (RoundSphere n) :=
  have := continuousSMul_orthogonalGroup_euclideanSpace n
  ⟨RoundSphere.continuous_mk (continuous_fst.smul
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
    (continuous_fst.smul (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))) _⟩

/-- **The linear action of `O(n)` on `S^{2n-1} ⊆ ℝⁿ × ℝⁿ` is locally smooth** (Bredon,
*Introduction to Compact Transformation Groups*, p. 171). -/
theorem isLocallySmooth_roundSphere :
    IsLocallySmooth (orthogonalGroup (Fin n) ℝ) (RoundSphere n) := by
  have := continuousSMul_orthogonalGroup_euclideanSpace n
  have hns : ∀ x : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2
  have hcont : Continuous fun p : orthogonalGroup (Fin n) ℝ ×
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
        orthogonalPairRep n p.1 p.2 := by
    have h2 : Continuous fun p : orthogonalGroup (Fin n) ℝ ×
        WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) => WithLp.ofLp p.2 :=
      (WithLp.prod_continuous_ofLp 2 _ _).comp continuous_snd
    exact (WithLp.prod_continuous_toLp 2 _ _).comp
      ((continuous_fst.smul (continuous_fst.comp h2)).prodMk
        (continuous_fst.smul (continuous_snd.comp h2)))
  have h1 : ∀ p : RoundSphere n, WithLp.toLp 2 p.val ∈
      sphere (0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) 1 := fun p => by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, hns, one_pow]
    exact p.val_mem
  have h2 : ∀ x : sphere (0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) 1,
      ‖x.1.fst‖ ^ 2 + ‖x.1.snd‖ ^ 2 = 1 := fun x => by
    rw [← hns, mem_sphere_zero_iff_norm.1 x.2, one_pow]
  let e : RoundSphere n ≃ₜ
      sphere (0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) 1 :=
    { toFun := fun p => ⟨WithLp.toLp 2 p.val, h1 p⟩
      invFun := fun x => RoundSphere.mk x.1.fst x.1.snd (h2 x)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((WithLp.prod_continuous_toLp 2 _ _).comp
        continuous_subtype_val).subtype_mk h1
      continuous_invFun := RoundSphere.continuous_mk
        (continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_subtype_val))
        (continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_subtype_val))
        h2 }
  refine isLocallySmooth_of_unitSphere (isFiniteDimRealLieGroup_orthogonalGroup n)
    (orthogonalPairRep n) (fun A x => ?_) hcont e fun _ _ => rfl
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hns, hns]
  change ‖A • x.fst‖ ^ 2 + ‖A • x.snd‖ ^ 2 = _
  rw [norm_orthogonalGroup_smul, norm_orthogonalGroup_smul]

include hn in
/-- **The action of `O(n)` on an `O(n)`-space over `D²` is locally smooth** (Bredon, *Introduction
to Compact Transformation Groups*, Example V.6.3 (p. 257)): near each point of `D²` it is
equivalent to `Σ_1^{2n-1} ≅ S^{2n-1}` with the linear action. -/
theorem orthogonalOverDisk_isLocallySmooth (s : SpaceOver (diskOrbitStructure n) W) :
    IsLocallySmooth (orthogonalGroup (Fin n) ℝ) W :=
  .of_locally_equivalent (exists_equivalent_restrict_sigmaSpace hn s 1)
    ((isLocallySmooth_congr SigmaSpace.oneEquiv.toHomeomorph SigmaSpace.oneEquiv.map_smul).2
      isLocallySmooth_roundSphere)

end Spaces

/-! ### The invariant of `Σ_k^{2n-1}` -/

section Invariant

variable (hn : 2 ≤ n)
  {P : Type} [TopologicalSpace P] [T2Space P]
  [MulAction (NormalizerQuotient (orthogonalStabilizer n 2)) P] {pP : P → diskCollar.regular}
  (hP : HasEquivariantCharts (NormalizerQuotient (orthogonalStabilizer n 2)) pP)

/-- **An `O(n)`-space over `D²` as a proper `O(n)`-space with regular bundle `ρ`** (Bredon,
*Introduction to Compact Transformation Groups*, Example V.6.3 (p. 257)): it is proper, and its
part over the contractible `X₁` is `ρ`. -/
def orthogonalProperSpace {W : Type} [TopologicalSpace W]
    [MulAction (orthogonalGroup (Fin n) ℝ) W] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
    [T2Space W] (s : SpaceOver (diskOrbitStructure n) W) :
    ProperSpaceOver (orthogonalStabilizer_two_le_one hn) diskCollar hP
      diskOrbitStructure_of_forall_ne :=
  have : ContractibleSpace diskCollar.regular := diskCollar.contractibleSpace_regular
  ⟨W, s, orthogonalOverDisk_isProper hn s,
    restrict_regular_equivalent_regularSpaceOver diskCollar hP diskOrbitStructure_of_forall_ne
      HereditarilyParacompact.of_metrizableSpace (isFiniteDimRealLieGroup_orthogonalGroup n)
      (isClosed_orthogonalStabilizer_two hn) s⟩

/-- **The invariant of `Σ_k^{2n-1}` is `|k|`** (Bredon, *Introduction to Compact Transformation
Groups*, Example V.6.3 (pp. 257–258)), `n ≥ 2`. For `G = O(n)`, `K = O(n - 1)`, `H = O(n - 2)` and
a principal `N`-bundle `P` over `X₁ ⊆ D²`, there is a bijection `Ψ` of the classes of proper
`O(n)`-spaces over `D²` with regular bundle `ρ` with `ℕ`, taking the class of `Y(ρ, (Q, f))` to the
absolute value of the degree of the map `g : S¹ → N ⧸ S ≅ S¹` of `f`
(`TopComb.secondClassification_orthogonal`), and the class of `Σ_k^{2n-1}` to `|k|`, `k ∈ ℤ`. -/
theorem secondClassification_orthogonal_sigma :
    ∃ Ψ : ProperSpaceClasses (orthogonalStabilizer_two_le_one hn) diskCollar hP
        diskOrbitStructure_of_forall_ne ≃ ℕ,
      (∀ (e : NormalizerQuotient (orthogonalStabilizer n 2) × diskCollar.regular ≃ₜ P),
        (∀ m m' x, e (m * m', x) = m • e (m', x)) → (∀ m x, pP (e (m, x)) = x) →
        ∀ {Q : Type} [TopologicalSpace Q] [T2Space Q]
          [MulAction (normalizerInfQuotient (orthogonalStabilizer_two_le_one hn)) Q]
          {pQ : Q → Circle} {f : Q → regularTop diskCollar hP}
          (hf : IsReduction (normalizerInfQuotient (orthogonalStabilizer_two_le_one hn)) pQ
            (regularTopProj diskCollar hP) f)
          (g : C(Circle, OrthogonalNormalizerCosets hn)),
          (∀ q, g (pQ q) = (((e.symm (f q : P)).1⁻¹ :
            NormalizerQuotient (orthogonalStabilizer n 2)) : OrthogonalNormalizerCosets hn)) →
          Ψ (Quotient.mk _ (ProperSpaceOver.ofReduction (orthogonalStabilizer_two_le_one hn)
              diskCollar hP diskOrbitStructure_of_forall_ne
              (isFiniteDimRealLieGroup_orthogonalGroup n) (isClosed_orthogonalStabilizer_two hn)
              (isClosed_orthogonalStabilizer_one hn) diskOrbitStructure_onI_zero hf)) =
            (circleMapDegree (orthogonalCircle hn) g).natAbs) ∧
      (∀ {W : Type} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
        [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W] [T2Space W]
        (s : SpaceOver (diskOrbitStructure n) W) (x : C(closedBall (0 : ℂ) 1, W))
        (g : C(Circle, OrthogonalNormalizerCosets hn)),
        s.IsCrossSection (orthogonalStabilizer_two_le_one hn) diskCollar x g →
          Ψ (Quotient.mk _ (orthogonalProperSpace hn hP s)) =
            (circleMapDegree (orthogonalCircle hn) g).natAbs) ∧
      ∀ k : ℤ, Ψ (Quotient.mk _ (orthogonalProperSpace hn hP (sigmaSpaceOver hn k))) =
        k.natAbs := by
  obtain ⟨Ψ, hΨ⟩ := secondClassification_orthogonal hn hP
  obtain ⟨e, he, hep⟩ := exists_regular_trivialization diskCollar hP
    HereditarilyParacompact.of_metrizableSpace
  have key : ∀ {W : Type} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
      [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W] [T2Space W]
      (s : SpaceOver (diskOrbitStructure n) W) (x : C(closedBall (0 : ℂ) 1, W))
      (g : C(Circle, OrthogonalNormalizerCosets hn)),
      s.IsCrossSection (orthogonalStabilizer_two_le_one hn) diskCollar x g →
        Ψ (Quotient.mk _ (orthogonalProperSpace hn hP s)) =
          (circleMapDegree (orthogonalCircle hn) g).natAbs := by
    intro W _ _ _ _ s x g hx
    obtain ⟨Q, _, _, _, pQ, f, hf, hg, hY⟩ := hx.exists_ofReduction_equivalent _ _ hP
      diskOrbitStructure_of_forall_ne (isFiniteDimRealLieGroup_orthogonalGroup n)
      (isClosed_orthogonalStabilizer_two hn) (isClosed_orthogonalStabilizer_one hn)
      diskOrbitStructure_onI_zero e he hep
    rw [← hΨ e he hep hf g hg]
    exact congrArg Ψ (Quotient.sound hY.symm)
  refine ⟨Ψ, hΨ, key, fun k => ?_⟩
  rw [key _ _ _ (isCrossSection_sigmaSection hn k), circleMapDegree_sigmaBoundaryMap,
    Int.natAbs_neg]

end Invariant

end TopComb
