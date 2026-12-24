module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix
public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
public import TopComb.LieGroups.Finiteness.ClosedDerivedSeries
public import TopComb.TransformationGroups.OrthogonalAction
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Topology.Algebra.Group.Connected
import TopComb.CompactLie.LieBridge
import TopComb.LieGroups.BoundedWeylGroups.FiniteSubgroups
import TopComb.LieGroups.BoundedWeylGroups.MaximalRank
import TopComb.LieGroups.Finiteness.ConnectedSolvable
import TopComb.LieGroups.Finiteness.DerivedLength
import TopComb.LieGroups.Finiteness.Jordan
import TopComb.LieGroups.Finiteness.QuotientLieGroup
import TopComb.LieGroups.SubgroupLimits.NormalizerComponents
import TopComb.TransformationGroups.ClosedSubgroupInduction
import TopComb.TransformationGroups.Homogeneous
import TopComb.TransformationGroups.HomogeneousRetract
import TopComb.TransformationGroups.MaximalRankOrbits

/-!
# A uniform bound for finite groups `N(H)/H`

For all `d` and `c` there is a number `b` with the following property: if `G` is a compact Lie group
of dimension at most `d` with at most `c` components and `H` is a closed subgroup of `G` for which
`N(H)/H` is finite, then `|N(H)/H| ≤ b`
(`exists_forall_relIndex_normalizer_le_of_isClosed_uniform`).
In T. tom Dieck, *Transformation Groups*, proof of IV.(6.9), p. 265, this is derived from the
finiteness theorem IV.(6.5) for compact Lie groups, which is not used here.

Let `C` be the identity component of `H`. Then `N(H) ≤ N(C)`, and `N(H)/H` is the group `N(F)/F` for
the finite subgroup `F = H/C` of `U = N(C)/C`. The dimension of `U` is at most `d`, and the number
of components of `U` is bounded in terms of `d` and `c`, since this holds for `N(C)`
(`exists_forall_relIndex_component_normalizer_le`). For finite subgroups the bound is
`exists_forall_relIndex_normalizer_le`.
-/

@[expose] public section

open Set Topology Module TauCeti.Lie
open scoped ContDiff Manifold commutatorElement

namespace TopComb

/-- A closed connected subgroup of finite index in `N` is normalized by `N`. -/
theorem le_normalizer_of_isConnected_of_relIndex_ne_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {D N : Subgroup G} (hD : IsClosed (D : Set G))
    (hDc : IsConnected (D : Set G)) (hDN : D ≤ N) (hi : D.relIndex N ≠ 0) :
    N ≤ Subgroup.normalizer (D : Set G) := fun g hg => by
  have hemb := isClosedEmbedding_conj (G := G) g
  have hgN := map_conj_eq_self_of_mem hg
  refine mem_normalizer_of_map_conj_eq (eq_of_isConnected_of_relIndex_ne_zero (N := N)
    (hemb.isClosedMap _ hD) (hDc.image _ hemb.continuous.continuousOn) ?_ ?_ hD hDc hDN hi)
  · conv_rhs => rw [← hgN]
    exact Subgroup.map_mono hDN
  · conv_lhs => rw [← hgN]
    rwa [Subgroup.relIndex_map_map_of_injective _ _ hemb.injective]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace MG G] [Group G] [LieGroup I ∞ G]

/-- The dimension of the Lie algebra of a subgroup is at most the dimension of the group. -/
theorem finrank_lieSubalgebraOfSubgroup_le [T2Space G] (K : Subgroup G) :
    finrank ℝ (lieSubalgebraOfSubgroup (I := I) K).toSubmodule ≤ finrank ℝ E := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  exact (Submodule.finrank_le _).trans (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
    (I := I) (G := G)).toLinearEquiv.finrank_eq.le

/-- Let `ψ` be a continuous homomorphism from a compact Lie group `G` to an orthogonal group whose
kernel is the centralizer of the identity component `G₀`. Then the image of `G₀` is semisimple. -/
theorem closedDerivedSeries_map_connectedComponentOfOne [CompactSpace G] [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {n : ℕ}
    (ψ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (hψ : Continuous ψ)
    (hker : ∀ g, ψ g = 1 ↔
      g ∈ Subgroup.centralizer (Subgroup.connectedComponentOfOne G : Set G)) :
    closedDerivedSeries ((Subgroup.connectedComponentOfOne G).map ψ) 1 =
      (Subgroup.connectedComponentOfOne G).map ψ := by
  set G₀ := Subgroup.connectedComponentOfOne G
  have hcl : IsClosed (G₀ : Set G) := isClosed_connectedComponent
  have hO := isFiniteDimRealLieGroup_orthogonalGroup n
  have hKcl : IsClosed (G₀.map ψ : Set (Matrix.orthogonalGroup (Fin n) ℝ)) :=
    (hcl.isCompact.image hψ).isClosed
  have hKc : IsConnected (G₀.map ψ : Set (Matrix.orthogonalGroup (Fin n) ℝ)) :=
    isConnected_connectedComponent.image _ hψ.continuousOn
  have hJ := isFiniteDimRealLieGroup_subgroup_of_isClosed hG G₀ hcl
  have : CompactSpace G₀ := isCompact_iff_compactSpace.1 hcl.isCompact
  have : ConnectedSpace G₀ := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : CompactSpace (G₀.map ψ) := isCompact_iff_compactSpace.1 hKcl.isCompact
  have : ConnectedSpace (G₀.map ψ) := isConnected_iff_connectedSpace.1 hKc
  rw [← isSemisimpleLieGroup_subgroup_iff hO hKcl hKc, isSemisimpleLieGroup_iff_finite_center
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hO _ hKcl)]
  -- the elements of `G₀` whose image is central are central
  let f : G₀ →* G₀.map ψ := ψ.subgroupMap G₀
  have hf : ∀ x : G₀, f x = 1 → x ∈ Subgroup.center G₀ := fun x hx => by
    have h1 : ψ x = 1 := congrArg Subtype.val hx
    refine Subgroup.mem_center_iff.2 fun y => Subtype.ext ?_
    exact Subgroup.mem_centralizer_iff.1 ((hker x).1 h1) y y.2
  have h1 : ∀ x : G₀, ∀ y ∈ (Subgroup.center (G₀.map ψ)).comap f, ⁅x, y⁆ ∈ Subgroup.center G₀ :=
    fun x y hy => hf _ (by
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.2 (Subgroup.mem_center_iff.1 hy (f x)))
  have h2 := le_center_of_forall_commute_commutator hJ.hasNoSmallSubgroups
    (D := (Subgroup.center (G₀.map ψ)).comap f)
    fun x y _ y' hy' => Subgroup.mem_center_iff.1 (h1 x y' hy') y
  have h3 : Subgroup.center (G₀.map ψ) = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun k hk => ?_
    obtain ⟨x, rfl⟩ := ψ.subgroupMap_surjective G₀ k
    have h4 := h2 (show x ∈ (Subgroup.center (G₀.map ψ)).comap f from hk)
    refine Subtype.ext ((hker x).2 (Subgroup.mem_centralizer_iff.2 fun y hy => ?_))
    exact congrArg Subtype.val (Subgroup.mem_center_iff.1 h4 ⟨y, hy⟩)
  rw [h3]
  infer_instance

end Lie

/-- **Components of normalizers of connected subgroups.** For all `d` and `c` there is a number `b`
with the following property. Let `G` be a compact Lie group of dimension at most `d` with at most
`c` components, let `C` be a closed connected subgroup of `G` and `D` the identity component of its
normalizer. Then `D` has index at most `b` in the normalizer of `C`. -/
theorem exists_forall_relIndex_component_normalizer_le (d c : ℕ) :
    ∃ b : ℕ, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
      (G : Type*) [TopologicalSpace G] [ChartedSpace MG G] [Group G]
      [LieGroup I ∞ G] [CompactSpace G] [IsTopologicalGroup G], finrank ℝ E ≤ d →
        (Subgroup.connectedComponentOfOne G).index ≤ c → ∀ C : Subgroup G, IsClosed (C : Set G) →
          IsConnected (C : Set G) → ∀ D : Subgroup G, IsClosed (D : Set G) →
            IsConnected (D : Set G) → D ≤ Subgroup.normalizer (C : Set G) →
              D.relIndex (Subgroup.normalizer (C : Set G)) ≠ 0 →
                D.relIndex (Subgroup.normalizer (C : Set G)) ≤ b := by
  choose B hB using exists_forall_relIndex_component_commutant_le
  refine ⟨(3 ^ d).factorial ^ d * (∑ k ∈ Finset.range (d + 1), B k) * c, ?_⟩
  intro E _ _ _ MG _ I G _ _ _ _ _ _ hd hc C hC hCc D hD hDc hDN hi
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  set N := Subgroup.normalizer (C : Set G) with hNdef
  set G₀ := Subgroup.connectedComponentOfOne G with hG₀
  have hcl : IsClosed (G₀ : Set G) := isClosed_connectedComponent
  obtain ⟨n, hn, ψ, hψ, hker, hP⟩ := exists_adjoint_orthogonalHom I (G := G)
  obtain ⟨P, hP⟩ := hP C hC hCc
  let M := N ⊓ G₀
  have hMN : M ≤ N := inf_le_left
  have hDG : D ≤ G₀ := hDc.isPreconnected.subset_connectedComponent D.one_mem
  have hDM : D ≤ M := le_inf hDN hDG
  have hiM : D.relIndex M ≠ 0 := fun h => hi (by
    rw [← Subgroup.relIndex_mul_relIndex D M N hDM hMN, h, zero_mul])
  -- the restriction of `ψ` to `M`
  let f : M →* Matrix.orthogonalGroup (Fin n) ℝ := ψ.comp M.subtype
  let D' := D.subgroupOf M
  have hD'n : D'.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hDM).2
    (hMN.trans (le_normalizer_of_isConnected_of_relIndex_ne_zero hD hDc hDN hi))
  have hD'0 : D'.index ≠ 0 := hiM
  have hsplit : D'.index = D'.relIndex f.ker * (D' ⊔ f.ker).index := by
    rw [← Subgroup.relIndex_mul_index (le_sup_left : D' ≤ D' ⊔ f.ker), Subgroup.relIndex_sup_left]
  have hfD : D'.map f = D.map ψ := by
    rw [← Subgroup.map_map, Subgroup.map_subgroupOf_eq_of_le hDM]
  have hfM : (⊤ : Subgroup M).map f = M.map ψ := by
    rw [← Subgroup.map_map, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  -- the part in the orthogonal group
  have h1 : (D' ⊔ f.ker).index ≤ ∑ k ∈ Finset.range (d + 1), B k := by
    have h2 : (D.map ψ).relIndex (M.map ψ) = (D' ⊔ f.ker).index := by
      rw [← hfD, ← hfM, Subgroup.relIndex_map_map, top_sup_eq, Subgroup.relIndex_top_right]
    have h3 : (D' ⊔ f.ker).index ≠ 0 := fun h => hD'0 (by rw [hsplit, h, mul_zero])
    have hS : ∀ h, h ∈ M.map ψ ↔ h ∈ G₀.map ψ ∧
        ∀ x ∈ ({P} : Set (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))),
          Commute (orthogonalOp (MonoidHom.id _) h) x := fun h => by
      constructor
      · rintro ⟨g, ⟨hg, hg₀⟩, rfl⟩
        refine ⟨⟨g, hg₀, rfl⟩, fun x hx => ?_⟩
        rw [mem_singleton_iff.1 hx]
        exact (hP g).1 hg
      · rintro ⟨⟨g, hg₀, rfl⟩, hx⟩
        exact ⟨g, ⟨(hP g).2 (hx P rfl), hg₀⟩, rfl⟩
    have h4 := hB n (G₀.map ψ) (hcl.isCompact.image hψ).isClosed
      (isConnected_connectedComponent.image _ hψ.continuousOn)
      (closedDerivedSeries_map_connectedComponentOfOne hG ψ hψ hker) {P} (M.map ψ) hS (D.map ψ)
      (hD.isCompact.image hψ).isClosed (hDc.image _ hψ.continuousOn) (Subgroup.map_mono hDM)
      (by rwa [h2])
    rw [h2] at h4
    exact h4.trans (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (hn.le.trans hd))))
  -- the part in the centre of the identity component
  have h2 : D'.relIndex f.ker ≤ (3 ^ d).factorial ^ d := by
    have : CompactSpace G₀ := isCompact_iff_compactSpace.1 hcl.isCompact
    have : ConnectedSpace G₀ := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    obtain ⟨dat⟩ := nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed
      (I := I) hcl
    have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    let _ : ChartedSpace (lieSubalgebraOfSubgroup (I := I) G₀).toSubmodule G₀ := dat.chartedSpace
    let _ : LieGroup 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) G₀).toSubmodule) ∞ G₀ := dat.lieGroup
    obtain ⟨Z, hZ, hZcl, hZc, -, hZi⟩ := exists_identity_component
      (isFiniteDimRealLieGroup_subgroup_of_isClosed hG G₀ hcl)
      (H := Subgroup.center G₀) Subgroup.isClosed_center
    have h3 := relIndex_component_center_le
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) G₀).toSubmodule) (G := G₀)
      ((finrank_lieSubalgebraOfSubgroup_le I G₀).trans hd) hZcl hZ hZi
    have hcent : ∀ x ∈ Subgroup.center G₀,
        (x : G) ∈ Subgroup.centralizer (G₀ : Set G) := fun x hx =>
      Subgroup.mem_centralizer_iff.2 fun y hy =>
        congrArg Subtype.val (Subgroup.mem_center_iff.1 hx ⟨y, hy⟩)
    have hcentN : Subgroup.centralizer (G₀ : Set G) ≤ N :=
      (Subgroup.centralizer_le (hCc.isPreconnected.subset_connectedComponent C.one_mem)).trans
        (Subgroup.centralizer_le_normalizer _)
    have hkerM : f.ker.map M.subtype = (Subgroup.center G₀).map G₀.subtype := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨⟨y, y.2.2⟩, Subgroup.mem_center_iff.2 fun z => Subtype.ext ?_, rfl⟩
        exact Subgroup.mem_centralizer_iff.1 ((hker y).1 hy) z z.2
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hcentN (hcent y hy), y.2⟩, (hker y).2 (hcent y hy), rfl⟩
    have hZD : Z.map G₀.subtype ≤ D := inf_eq_right.1 (le_of_isConnected_of_relIndex_ne_zero
      (hZc.image _ continuous_subtype_val.continuousOn) (by
        rintro _ ⟨z, hz, rfl⟩
        exact hcentN (hcent z (hZ hz))) hD hi)
    have h4 : (Z.map G₀.subtype).relIndex ((Subgroup.center G₀).map G₀.subtype) =
        Z.relIndex (Subgroup.center G₀) :=
      Subgroup.relIndex_map_map_of_injective _ _ G₀.subtype_injective
    rw [← Subgroup.relIndex_map_map_of_injective _ _ M.subtype_injective, hkerM,
      Subgroup.map_subgroupOf_eq_of_le hDM]
    exact (Subgroup.relIndex_le_of_le_left hZD (by rwa [h4])).trans (h4.le.trans h3)
  have h3 : M.relIndex N ≤ c := by
    have h4 : M.relIndex N = G₀.relIndex N := Subgroup.inf_relIndex_left N G₀
    rw [h4]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (index_connectedComponentOfOne_ne_zero I))
      (Subgroup.relIndex_dvd_index_of_normal G₀ N)).trans hc
  rw [← Subgroup.relIndex_mul_relIndex D M N hDM hMN]
  refine Nat.mul_le_mul ?_ h3
  change D'.index ≤ _
  rw [hsplit]
  exact Nat.mul_le_mul h2 h1

/-- **Finite groups `N(H)/H` modulo a normal subgroup, uniformly.** For all `d` and `c` there is a
number `b` with the following property. Let `G` be a compact Lie group of dimension at most `d` with
at most `c` components, `C` a closed normal subgroup of `G` and `H ≥ C` a subgroup such that `H/C`
and `N(H)/H` are finite. Then `|N(H)/H| ≤ b`. -/
theorem exists_forall_relIndex_normalizer_le_modulo_normal_uniform (d c : ℕ) :
    ∃ b : ℕ, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG) [I.Boundaryless]
      (G : Type*) [TopologicalSpace G] [ChartedSpace MG G] [Group G]
      [LieGroup I ∞ G] [CompactSpace G] [IsTopologicalGroup G], finrank ℝ E ≤ d →
        (Subgroup.connectedComponentOfOne G).index ≤ c → ∀ C : Subgroup G, C.Normal →
          IsClosed (C : Set G) → ∀ H : Subgroup G, C ≤ H → C.relIndex H ≠ 0 →
            H.relIndex (Subgroup.normalizer (H : Set G)) ≠ 0 →
              H.relIndex (Subgroup.normalizer (H : Set G)) ≤ b := by
  obtain ⟨b, hb⟩ := exists_forall_relIndex_normalizer_le d c
  refine ⟨b, ?_⟩
  intro E _ _ _ MG _ I _ G _ _ _ _ _ _ hd hc C hCn hC H hCH hi hW
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hC
  have := lieGroup_quotientOfIsClosed I hC
  have hdim : finrank ℝ (Subgroup.QuotientModelSpace I C) ≤ d :=
    (finrank_quotientModelSpace_le I hC).trans hd
  have hcomp : (Subgroup.connectedComponentOfOne (G ⧸ C)).index ≤ c := by
    refine le_trans ?_ hc
    have h0 := index_connectedComponentOfOne_ne_zero I (G := G)
    rw [index_connectedComponentOfOne] at h0 ⊢
    rw [index_connectedComponentOfOne]
    have : Finite (ConnectedComponents G) := Nat.finite_of_card_ne_zero h0
    exact Nat.card_le_card_of_surjective _ (Continuous.connectedComponentsMap_surjective
      (f := (QuotientGroup.mk : G → G ⧸ C)) QuotientGroup.continuous_mk
      QuotientGroup.mk_surjective)
  let f := QuotientGroup.mk' C
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective C
  have hHF : (H.map f).comap f = H := by
    rw [QuotientGroup.comap_map_mk', sup_eq_right.2 hCH]
  have hF : Finite (H.map f) := by
    refine Nat.finite_of_card_ne_zero ?_
    rwa [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
  have hN : (Subgroup.normalizer (H : Set G)).map f =
      Subgroup.normalizer (H.map f : Set (G ⧸ C)) := by
    have h1 := Subgroup.comap_normalizer_eq_of_surjective (H.map f) hf
    rw [hHF] at h1
    rw [← h1, Subgroup.map_comap_eq_self_of_surjective hf]
  have hidx : H.relIndex (Subgroup.normalizer (H : Set G)) =
      (H.map f).relIndex (Subgroup.normalizer (H.map f : Set (G ⧸ C))) := by
    conv_lhs => rw [← hHF]
    rw [Subgroup.relIndex_comap, hHF, hN]
  rw [hidx] at hW ⊢
  have hNf : Finite (Subgroup.normalizer (H.map f : Set (G ⧸ C))) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [← Subgroup.relIndex_mul_card (H.map f), inf_eq_left.2 Subgroup.le_normalizer]
    exact mul_ne_zero hW Nat.card_pos.ne'
  have hZf : Finite (Subgroup.centralizer (H.map f : Set (G ⧸ C))) :=
    Finite.of_injective _ (Subgroup.inclusion_injective (Subgroup.centralizer_le_normalizer _))
  exact hb 𝓘(ℝ, Subgroup.QuotientModelSpace I C) (G ⧸ C) hdim hcomp (H.map f) hF hZf

/-- **A uniform bound for finite groups `N(H)/H`** (T. tom Dieck, *Transformation Groups*, proof of
IV.(6.9), p. 265). For all `d` and `c` there is a number `b` with the following property. Let `G`
be a compact Lie group of dimension at most `d` with at most `c` components. Then `|N(H)/H| ≤ b` for
all closed subgroups `H` of `G` for which `N(H)/H` is finite. -/
theorem exists_forall_relIndex_normalizer_le_of_isClosed_uniform (d c : ℕ) :
    ∃ b : ℕ, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
      (G : Type*) [TopologicalSpace G] [ChartedSpace MG G] [Group G]
      [LieGroup I ∞ G] [CompactSpace G] [IsTopologicalGroup G], finrank ℝ E ≤ d →
        (Subgroup.connectedComponentOfOne G).index ≤ c → ∀ H : Subgroup G, IsClosed (H : Set G) →
          H.relIndex (Subgroup.normalizer (H : Set G)) ≠ 0 →
            H.relIndex (Subgroup.normalizer (H : Set G)) ≤ b := by
  obtain ⟨c', hc'⟩ := exists_forall_relIndex_component_normalizer_le d c
  obtain ⟨b, hb⟩ := exists_forall_relIndex_normalizer_le_modulo_normal_uniform d c'
  refine ⟨b, ?_⟩
  intro E _ _ _ MG _ I G _ _ _ _ _ _ hd hc H hH hW
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  obtain ⟨C, hCH, hC, hCc, hHC, hi⟩ := exists_identity_component hG hH
  set N := Subgroup.normalizer (C : Set G) with hNdef
  have hNc : IsClosed (N : Set G) := isClosed_normalizer hC
  have : CompactSpace N := isCompact_iff_compactSpace.1 hNc.isCompact
  -- `N(H)` normalizes the identity component of `H`
  have hHN : Subgroup.normalizer (H : Set G) ≤ N := fun g hg => by
    have hemb := isClosedEmbedding_conj (G := G) g
    have hgH := map_conj_eq_of_mem_normalizer hg
    refine mem_normalizer_of_map_conj_eq (eq_of_isConnected_of_relIndex_ne_zero (N := H)
      (hemb.isClosedMap _ hC) (hCc.image _ hemb.continuous.continuousOn) ?_ ?_ hC hCc hCH hi)
    · conv_rhs => rw [← hgH]
      exact Subgroup.map_mono hCH
    · conv_lhs => rw [← hgH]
      rwa [Subgroup.relIndex_map_map_of_injective _ _ hemb.injective]
  -- the number of components of `N`
  have hcomp : (Subgroup.connectedComponentOfOne N).index ≤ c' := by
    let D := (Subgroup.connectedComponentOfOne N).map N.subtype
    have hDN : D ≤ N := Subgroup.map_subtype_le _
    have hsub : D.subgroupOf N = Subgroup.connectedComponentOfOne N :=
      Subgroup.comap_map_eq_self_of_injective N.subtype_injective _
    have hidx : D.relIndex N = (Subgroup.connectedComponentOfOne N).index := by
      rw [← hsub]
      rfl
    by_cases h0 : (Subgroup.connectedComponentOfOne N).index = 0
    · rw [h0]
      exact Nat.zero_le _
    rw [← hidx]
    exact hc' I G hd hc C hC hCc D
      (hNc.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent)
      (isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn) hDN
      (by rwa [hidx])
  obtain ⟨dat⟩ := nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed
    (I := I) hNc
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : ChartedSpace (lieSubalgebraOfSubgroup (I := I) N).toSubmodule N := dat.chartedSpace
  let _ : LieGroup 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) N).toSubmodule) ∞ N := dat.lieGroup
  have hHN' : H ≤ N := Subgroup.le_normalizer.trans hHN
  have hidx : (H.subgroupOf N).relIndex (Subgroup.normalizer (H.subgroupOf N : Set N)) =
      H.relIndex (Subgroup.normalizer (H : Set G)) := by
    rw [← Subgroup.subgroupOf_normalizer_eq hHN', Subgroup.relIndex_subgroupOf hHN]
  have := hb 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) N).toSubmodule) N
    ((finrank_lieSubalgebraOfSubgroup_le I N).trans hd) hcomp (C.subgroupOf N)
    ((Subgroup.normal_subgroupOf_iff_le_normalizer (hCH.trans hHN')).2 le_rfl)
    (hC.preimage continuous_subtype_val) (H.subgroupOf N) (Subgroup.comap_mono hCH)
    (by rwa [Subgroup.relIndex_subgroupOf hHN']) (by rwa [hidx])
  rwa [hidx] at this

end TopComb
