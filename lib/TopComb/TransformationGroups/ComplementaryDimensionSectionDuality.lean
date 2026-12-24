module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
public import TopComb.Cohomology.AlexanderDuality.Complement
public import TopComb.TransformationGroups.ComplementaryDimensionSectionCech
public import TopComb.TransformationGroups.ComplementaryDimensionSectionChart
public import TopComb.TransformationGroups.ComplementaryDimensionSectionOrientation

/-!
# The homology of the nonfixed points is that of a small ball

In the situation of Theorem V.2.1 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 230, let `B = M^G`, let `D` be a round open ball of a split chart at a
fixed point and `C = M - D`. The closed sets `C` and `B ∩ C` are the complements of balls in the
manifolds `M` and `B`, which are integral Čech cohomology spheres, so they are acyclic and
`Ȟⁱ(M, B ∪ C; ℤ) → Ȟⁱ(M, B; ℤ)` is bijective. By duality in the orientable manifold `M` the
inclusion `D - B → M - B` induces isomorphisms in integral singular homology.

## Main results

* `TopComb.SplitChart.isAcyclic_compl_ball`, `TopComb.SplitChart.isAcyclic_fixedPoints_compl_ball`:
  the acyclicity of `C` and of `B ∩ C`.
* `TopComb.SplitChart.isIso_singularHomology_ball`: the inclusion `D - B → M - B` is an isomorphism
  in integral singular homology.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Set Topology MulAction Module TauCeti

namespace TopComb.SplitChart

variable {G : Type*} [Group G] [TopologicalSpace G] {M : Type} [TopologicalSpace M]
  [MulAction G M] {d m : ℕ} {x : M} (c : SplitChart G M d m x)

/-- **The round unit ball of a split chart.** -/
def ball : Set M := c.θ '' roundBall d m

theorem isOpen_ball : IsOpen c.ball := c.isOpenEmbedding.isOpenMap _ isOpen_roundBall

theorem mem_ball_iff (u : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin m)) :
    c.θ (u, v) ∈ c.ball ↔ ‖u‖ ^ 2 + ‖v‖ ^ 2 < 1 :=
  c.isOpenEmbedding.injective.mem_set_image

variable [T2Space M] [CompactSpace M] [SecondCountableTopology M]

/-- **The complement of the ball in `M` is acyclic.** -/
theorem isAcyclic_compl_ball (hM : Cech.IsLocallyEuclidean (m + d + 1) M)
    (hS : Cech.IsIntCohomologySphere M (m + d + 1)) : Cech.IsAcyclic (c.ballᶜ : Set M) := by
  obtain ⟨φ, hφ, hb⟩ := c.exists_isOpenEmbedding_ball (Cech.EuclideanLift.{0} (m + d + 1))
    (Cech.finrank_euclideanLift _)
  rw [ball, ← hb]
  exact Cech.isAcyclic_compl_ball_of_ne_zero hM (Nat.succ_ne_zero _) hS hφ

/-- **The fixed points of the chart**: `v ↦ θ(0, v)` as an open embedding `ℝᵐ → M^G`. -/
def fixedChart (v : EuclideanSpace ℝ (Fin m)) : fixedPoints G M :=
  ⟨c.θ (0, v), (c.mem_fixedPoints_iff 0 v).2 rfl⟩

omit [T2Space M] [CompactSpace M] [SecondCountableTopology M] in
theorem isOpenEmbedding_fixedChart : IsOpenEmbedding c.fixedChart := by
  have h₁ : IsEmbedding fun v => (c.fixedChart v : M) :=
    c.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkRight 0)
  refine ⟨.of_comp (by
    exact (c.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _)
    continuous_subtype_val h₁, ?_⟩
  have h₂ : range c.fixedChart = Subtype.val ⁻¹' range c.θ := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨(0, v), congrArg Subtype.val hv⟩
    · rintro ⟨⟨u, v⟩, rfl⟩
      obtain rfl := (c.mem_fixedPoints_iff u v).1 hy
      exact ⟨v, rfl⟩
  rw [h₂]
  exact c.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val

omit [CompactSpace M] in
/-- **The complement of the ball in `M^G` is acyclic.** -/
theorem isAcyclic_fixedPoints_compl_ball [CompactSpace (fixedPoints G M)] (hm : m ≠ 0)
    (hB : Cech.IsLocallyEuclidean m (fixedPoints G M))
    (hS : Cech.IsIntCohomologySphere (fixedPoints G M) m) :
    Cech.IsAcyclic (Subtype.val ⁻¹' fixedPoints G M : Set (c.ballᶜ : Set M)) := by
  let L : Cech.EuclideanLift.{0} m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Equiv.ulift
  have h := Cech.isAcyclic_compl_ball_of_ne_zero hB hm hS
    (c.isOpenEmbedding_fixedChart.comp L.toHomeomorph.isOpenEmbedding)
  have hset : ((c.fixedChart ∘ L.toHomeomorph) '' Metric.ball 0 1)ᶜ =
      (Subtype.val ⁻¹' (c.ballᶜ) : Set (fixedPoints G M)) := by
    rw [preimage_compl, compl_inj_iff, image_comp]
    have hL : L.toHomeomorph '' Metric.ball 0 1 = Metric.ball 0 1 := by
      have := L.image_ball 0 1
      rwa [_root_.map_zero] at this
    rw [hL]
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨v, hv, h⟩
      rw [← h]
      refine (c.mem_ball_iff 0 v).2 ?_
      rw [mem_ball_zero_iff] at hv
      rw [norm_zero, zero_pow two_ne_zero, zero_add, sq_lt_one_iff₀ (norm_nonneg _)]
      exact hv
    · rintro ⟨⟨u, v⟩, hp, rfl⟩
      obtain rfl := (c.mem_fixedPoints_iff u v).1 hy
      have hv : ‖(0 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 + ‖v‖ ^ 2 < 1 := hp
      rw [norm_zero, zero_pow two_ne_zero, zero_add, sq_lt_one_iff₀ (norm_nonneg _)] at hv
      exact ⟨v, mem_ball_zero_iff.2 hv, rfl⟩
  rw [hset] at h
  exact h.of_homeomorph
    { toFun := fun y => ⟨⟨y.1.1, y.2⟩, y.1.2⟩
      invFun := fun y => ⟨⟨y.1.1, y.2⟩, y.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- **The nonfixed points of the ball carry the homology of the nonfixed points.** For a compact
`(m + d + 1)`-manifold `M` which is an integral Čech cohomology sphere and whose fixed set is an
integral Čech cohomology `m`-sphere, locally Euclidean of dimension `m ≥ 1`, the inclusion
`D - M^G → M - M^G` induces isomorphisms in integral singular homology. -/
theorem isIso_singularHomology_ball [ChartedSpace (EuclideanSpace ℝ (Fin (m + d + 1))) M]
    (hS : Cech.IsIntCohomologySphere M (m + d + 1)) (hm : m ≠ 0)
    (hBc : IsClosed (fixedPoints G M)) (hB : Cech.IsLocallyEuclidean m (fixedPoints G M))
    (hBS : Cech.IsIntCohomologySphere (fixedPoints G M) m) (q : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (AlexanderDuality.complInclusion hBc
        (hBc.union c.isOpen_ball.isClosed_compl) subset_union_left))) := by
  have hCc := c.isOpen_ball.isClosed_compl
  have hUc : IsClosed (fixedPoints G M ∪ c.ballᶜ) := hBc.union hCc
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin (m + d + 1))) = m + d + 1 :=
    finrank_euclideanSpace_fin
  rcases Nat.lt_or_ge (m + d + 1) q with hq | hq
  · have h₁ := isZero_singularHomology_of_lt (M := AlexanderDuality.complOpens hUc)
      (E := EuclideanSpace ℝ (Fin (m + d + 1))) (ModuleCat.of ℤ ℤ) hn hq
    have h₂ := isZero_singularHomology_of_lt (M := AlexanderDuality.complOpens hBc)
      (E := EuclideanSpace ℝ (Fin (m + d + 1))) (ModuleCat.of ℤ ℤ) hn hq
    exact ⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩
  have : CompactSpace (fixedPoints G M) := isCompact_iff_compactSpace.1 hBc.isCompact
  obtain ⟨o⟩ := nonempty_homologicalOrientation_of_isIntCohomologySphere
    (E := EuclideanSpace ℝ (Fin (m + d + 1))) hn (by omega) hS
  have hr := Cech.bijective_restrictMap_union hBc hCc
    (c.isAcyclic_compl_ball (Cech.isLocallyEuclidean_of_chartedSpace) hS)
    (c.isAcyclic_fixedPoints_compl_ball hm hB hBS) (m + d + 1 - q)
  have hpq : m + d + 1 - q + q = m + d + 1 := Nat.sub_add_cancel hq
  have hnat := AlexanderDuality.complDuality_naturality o hn Cech.intCoeff.{0} hBc
    (m + d + 1 - q) q hUc subset_union_left hpq
  have i₁ := (ConcreteCategory.isIso_iff_bijective _).2 hr
  have i₂ := (ConcreteCategory.isIso_iff_bijective _).2
    (AlexanderDuality.bijective_complDuality o hn Cech.intCoeff.{0} hBc (m + d + 1 - q) q hpq)
  have i₃ := (ConcreteCategory.isIso_iff_bijective _).2
    (AlexanderDuality.bijective_complDuality o hn Cech.intCoeff.{0} hUc (m + d + 1 - q) q hpq)
  have i₄ : IsIso (AlexanderDuality.complDuality o hn Cech.intCoeff.{0} hUc (m + d + 1 - q) q hpq ≫
      AlexanderDuality.singularHomologyMap Cech.intCoeff.{0} q (TopCat.ofHom
        (AlexanderDuality.complInclusion hBc hUc subset_union_left))) :=
    hnat ▸ IsIso.comp_isIso
  have i₅ := IsIso.of_isIso_comp_left
    (AlexanderDuality.complDuality o hn Cech.intCoeff.{0} hUc (m + d + 1 - q) q hpq)
    (AlexanderDuality.singularHomologyMap Cech.intCoeff.{0} q (TopCat.ofHom
      (AlexanderDuality.complInclusion hBc hUc subset_union_left)))
  exact (NatIso.isIso_map_iff ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso) _).1 i₅

end TopComb.SplitChart
