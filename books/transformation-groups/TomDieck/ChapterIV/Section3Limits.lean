module

public import TomDieck.ChapterIV.Section3Extensions
public import TopComb.BurnsideRingLie.OrthogonalGroupTwo
public import TopComb.TransformationGroups.SubgroupSpaceLimits.FiniteRetractions
public import TopComb.TransformationGroups.SubgroupSpaceLimits.LeastSubgroup
public import TopComb.TransformationGroups.SubgroupSpaceLimits.ProperSubgroups
public import TopComb.TransformationGroups.SubgroupSpaceLimits.WeylTori

/-!
# Chapter IV, Section 3: limits of proper subgroups and Exercises (3.8)

T. tom Dieck, *Transformation Groups*, IV §3, Proposition (3.7) (p. 250) and Exercises (3.8) 3–7
(p. 251). As in `Section3.lean`, the space `S(G)` of closed subgroups is `TopComb.SubgroupSpace G`,
the space `ψ(G)` of conjugacy classes is `TopComb.SubgroupClassSpace G`, and `φ(G)` is
`TopComb.finiteWeylClasses G`. Subgroups are closed.

* (3.7): a compact connected Lie group is called semi-simple if it has no nontrivial closed
  connected commutative normal subgroup (`TopComb.IsSemisimpleLieGroup`); see
  `TopComb.isSemisimpleLieGroup_tfae` for equivalent conditions, for example that the Lie algebra is
  semisimple. The trivial group is semi-simple.
* Exercise 4: `m_S(H)` is `TopComb.SubgroupSpace.leastAbove S H`. The map `m_S` is continuous
  exactly when `S` is invariant under conjugation by the elements of the component of `e`
  (`exercise_IV_3_8_4`); for this reason the continuity is stated with this condition, which holds
  in particular when `S` is closed with respect to conjugation. `exercise_IV_3_8_4_example` is a set
  `S` for `G = O(2)` without this property.
* Exercise 6: `NH/H` can have several maximal tori. In `exercise_IV_3_8_6` the subgroup `τ(H)` is
  the preimage in `NH` of the component of the unit element of `NH/H`; this component is the maximal
  torus of `NH/H` whenever the maximal torus is unique (`exercise_IV_3_8_6_torus`). For arbitrary
  choices of maximal tori the class `(τ(H))` depends only on `(H)`, and `(H) ↦ (τ(H))` is a
  continuous retraction of `ψ(G)` onto `φ(G)` (`exercise_IV_3_8_6_maximalTori`).
-/

@[expose] public section

open Set Topology Filter Manifold TopComb

open scoped ContDiff

namespace TomDieck

/-! ### Proposition (3.7) and Exercise 3 -/

section Limits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace MG G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [CompactSpace G]

include I

/-- **Proposition IV(3.7)** (p. 250). A compact Lie group `G` is the limit in `S(G)` of a sequence
of proper closed subgroups if and only if `G₀`, the component of `e ∈ G`, is not semi-simple. -/
theorem proposition_IV_3_7 :
    (∃ H : ℕ → SubgroupSpace G, (∀ n, H n ≠ ⊤) ∧ Tendsto H atTop (𝓝 ⊤)) ↔
      ¬ IsSemisimpleLieGroup (Subgroup.connectedComponentOfOne G) :=
  exists_tendsto_top_iff_not_isSemisimpleLieGroup (isFiniteDimRealLieGroup_of_lieGroup I G)

/-- **Proposition IV(3.7)** (p. 250), in terms of the topology of `S(G)`: the compact Lie group `G`
is an isolated point of `S(G)` if and only if `G₀` is semi-simple. -/
theorem proposition_IV_3_7_isolated :
    IsOpen {(⊤ : SubgroupSpace G)} ↔ IsSemisimpleLieGroup (Subgroup.connectedComponentOfOne G) :=
  isOpen_singleton_top_iff_isSemisimpleLieGroup (isFiniteDimRealLieGroup_of_lieGroup I G)

/-- **Exercise IV(3.8) 3** (p. 251): an extension of a torus by a finite `p`-group is a limit of
finite `p`-groups. The exact sequence `1 → T → P → F → 1` of compact Lie groups, with a torus `T`
and a finite `p`-group `F`, is given by `i : T → P` and `π : P → F` as in `proposition_IV_3_6`. -/
theorem exercise_IV_3_8_3 {T : Type*} [CommGroup T] [TopologicalSpace T] [CompactSpace T]
    [ConnectedSpace T] {F : Type*} [Group F] [Finite F] {i : T →* G} (hi : Continuous i)
    {π : G →* F} (hπ : Function.Surjective π) (hex : π.ker = i.range) {p : ℕ} (hp : p.Prime)
    (hF : IsPGroup p F) :
    ∃ H : ℕ → SubgroupSpace G,
      (∀ n, Finite (H n).toSubgroup ∧ IsPGroup p (H n).toSubgroup) ∧ Tendsto H atTop (𝓝 ⊤) := by
  have : Fact p.Prime := ⟨hp⟩
  have : i.range.Normal := hex ▸ inferInstance
  let e : (G ⧸ i.range) ≃* F := (QuotientGroup.quotientMulEquivOfEq hex.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective π hπ)
  have : Finite (G ⧸ i.range) := Finite.of_equiv _ e.symm.toEquiv
  have : i.range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact exists_isPGroup_tendsto_top (isFiniteDimRealLieGroup_of_lieGroup I G) i.range
    (isTorus_range_IV_3_6 hi) (hF.of_equiv e.symm)

end Limits

/-! ### Exercise 4 -/

section LeastSubgroup

/-- **Exercise IV(3.8) 4** (p. 251), the minimal element. Let `G` be a compact group and `S ⊆ S(G)`
a closed subset which contains `G` and, with `K` and `L`, also `K ∩ L`. For each `H ∈ S(G)` the set
`{K | K ⊇ H, K ∈ S}` has the least element `m_S(H)`; it is the only minimal element. -/
theorem exercise_IV_3_8_4_least {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] {S : Set (SubgroupSpace G)} (hS : IsClosed S) (htop : ⊤ ∈ S)
    (hinf : ∀ K ∈ S, ∀ L ∈ S, K ⊓ L ∈ S) (H : SubgroupSpace G) :
    IsLeast {K | K ∈ S ∧ H ≤ K} (SubgroupSpace.leastAbove S H) ∧
      ∀ K, Minimal (fun K => K ∈ S ∧ H ≤ K) K → K = SubgroupSpace.leastAbove S H :=
  have h := SubgroupSpace.isLeast_leastAbove hS htop hinf H
  ⟨h, fun _ hK => (h.2 hK.prop).antisymm' (hK.le_of_le h.1 (h.2 hK.prop))⟩

/-- **Exercise IV(3.8) 4** (p. 251), the relation `m_T m_S = m_T` for a subset `T ⊆ S`. -/
theorem exercise_IV_3_8_4_comp {G : Type*} [Group G] [TopologicalSpace G]
    {S T : Set (SubgroupSpace G)} (hTS : T ⊆ S) :
    SubgroupSpace.leastAbove T ∘ SubgroupSpace.leastAbove S = SubgroupSpace.leastAbove T :=
  funext (SubgroupSpace.leastAbove_leastAbove hTS)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace MG G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] {S : Set (SubgroupSpace G)}

include I

/-- **Exercise IV(3.8) 4** (p. 251), continuity. Let `G` be a compact Lie group and `S ⊆ S(G)` a
closed subset which contains `G` and, with `K` and `L`, also `K ∩ L`. Then `m_S(H) ∈ S` for all `H`,
and `m_S : S(G) → S` is continuous if and only if `g K g⁻¹ ∈ S` for all `K ∈ S` and all `g` in the
component of `e ∈ G`. -/
theorem exercise_IV_3_8_4 (hS : IsClosed S) (htop : ⊤ ∈ S) (hinf : ∀ K ∈ S, ∀ L ∈ S, K ⊓ L ∈ S) :
    ∃ m : SubgroupSpace G → S, (∀ H, m H = SubgroupSpace.leastAbove S H) ∧
      (Continuous m ↔ ∀ g ∈ Subgroup.connectedComponentOfOne G, ∀ K ∈ S, g • K ∈ S) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.t2Space
  refine ⟨fun H => ⟨_, (SubgroupSpace.isLeast_leastAbove hS htop hinf H).1.1⟩, fun _ => rfl, ?_⟩
  rw [← SubgroupSpace.continuous_leastAbove_iff hG hS htop hinf]
  exact continuous_induced_rng

/-- **Exercise IV(3.8) 4** (p. 251), conjugacy classes. Let `S ⊆ S(G)` be as in `exercise_IV_3_8_4`
and closed with respect to conjugation. Then `m_S : S(G) → S` is continuous and induces a continuous
map `ψ(G) → S/G`, `(H) ↦ (m_S(H))`, which is the identity on `S/G`. Here `S/G` is the subspace of
`ψ(G)` that consists of the classes of the elements of `S`. -/
theorem exercise_IV_3_8_4_classes (hS : IsClosed S) (htop : ⊤ ∈ S)
    (hinf : ∀ K ∈ S, ∀ L ∈ S, K ⊓ L ∈ S) (hconj : ∀ (g : G), ∀ K ∈ S, g • K ∈ S) :
    Continuous (SubgroupSpace.leastAbove S) ∧
      ∃ m : SubgroupClassSpace G → SubgroupClassSpace.mk '' S, Continuous m ∧
        (∀ H, (m (.mk H) : SubgroupClassSpace G) = .mk (SubgroupSpace.leastAbove S H)) ∧
          ∀ c, m c.1 = c := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.t2Space
  have hmem := fun H => (SubgroupSpace.isLeast_leastAbove hS htop hinf H).1.1
  have hmem' : ∀ c, SubgroupClassSpace.leastAbove hconj c ∈ SubgroupClassSpace.mk '' S := by
    intro c
    obtain ⟨H, rfl⟩ := SubgroupClassSpace.mk_surjective c
    exact ⟨_, hmem H, rfl⟩
  refine ⟨SubgroupSpace.continuous_leastAbove hG hS htop hinf fun g _ => hconj g,
    fun c => ⟨_, hmem' c⟩,
    (SubgroupClassSpace.continuous_leastAbove hG hS htop hinf hconj).subtype_mk _, fun _ => rfl, ?_⟩
  rintro ⟨_, K, hK, rfl⟩
  exact Subtype.ext (congrArg SubgroupClassSpace.mk (SubgroupSpace.leastAbove_eq_self hK))

end LeastSubgroup

/-- **Exercise IV(3.8) 4** (p. 251), an example for the role of conjugation: there is a closed
subset `S` of `S(O(2))` that contains `O(2)` and, with `K` and `L`, also `K ∩ L`, for which `m_S` is
not continuous. It consists of `O(2)` and a subgroup of order two generated by a reflection. -/
theorem exercise_IV_3_8_4_example :
    ∃ S : Set (SubgroupSpace OrthogonalTwo), IsClosed S ∧ ⊤ ∈ S ∧
      (∀ K ∈ S, ∀ L ∈ S, K ⊓ L ∈ S) ∧ ¬ Continuous (SubgroupSpace.leastAbove S) := by
  have hG := OrthogonalTwo.fact_isFiniteDimRealLieGroup.out
  let D : SubgroupSpace OrthogonalTwo :=
    .mk (OrthogonalTwo.dihedral 1) (OrthogonalTwo.isClosed_dihedral 1)
  obtain ⟨z, hz⟩ := Cech.exists_orderOf_eq_circle (n := 3) three_ne_zero
  have hz0 : OrthogonalTwo.rotation z ∈ Subgroup.connectedComponentOfOne OrthogonalTwo :=
    (isPreconnected_range OrthogonalTwo.continuous_rotation).subset_connectedComponent
      ⟨1, map_one _⟩ ⟨z, rfl⟩
  have hne : OrthogonalTwo.rotation z • D ≠ D := fun h => by
    have h1 : OrthogonalTwo.rotation z * (OrthogonalTwo.rotation 1 * OrthogonalTwo.reflection) *
        (OrthogonalTwo.rotation z)⁻¹ ∈ OrthogonalTwo.rotation z • D :=
      ⟨_, OrthogonalTwo.rotation_mul_reflection_mem_dihedral_iff.2 (one_pow 1), rfl⟩
    rw [h, OrthogonalTwo.rotation_conj] at h1
    have h2 := OrthogonalTwo.rotation_mul_reflection_mem_dihedral_iff.1 h1
    rw [mul_one, pow_one] at h2
    have h3 := orderOf_dvd_of_pow_eq_one h2
    rw [hz] at h3
    norm_num at h3
  refine ⟨{D, ⊤}, (toFinite _).isClosed, by simp, ?_,
    SubgroupSpace.not_continuous_leastAbove_pair hG hz0 hne⟩
  rintro K (rfl | rfl) L (rfl | rfl) <;> simp

/-! ### Exercise 5 -/

/-- **Exercise IV(3.8) 5** (p. 251): let `H = lim H_i` and `K = lim K_i` in `S(G)`, for a compact
group `G`. If `K_i` is a normal subgroup of `H_i` for all `i`, then `K` is a normal subgroup
of `H`. -/
theorem exercise_IV_3_8_5 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] {H' K' : ℕ → SubgroupSpace G} {H K : SubgroupSpace G}
    (hH : Tendsto H' atTop (𝓝 H)) (hK : Tendsto K' atTop (𝓝 K))
    (h : ∀ i, K' i ≤ H' i ∧ ((K' i).toSubgroup.subgroupOf (H' i).toSubgroup).Normal) :
    K ≤ H ∧ (K.toSubgroup.subgroupOf H.toSubgroup).Normal := by
  have hle : K ≤ H := le_of_tendsto_of_tendsto' hK hH fun i => (h i).1
  refine ⟨hle, (Subgroup.normal_subgroupOf_iff_le_normalizer hle).2 ?_⟩
  exact SubgroupSpace.isClosed_setOf_le_normalizer.mem_of_tendsto (hK.prodMk_nhds hH)
    (Eventually.of_forall fun i => (Subgroup.normal_subgroupOf_iff_le_normalizer (h i).1).1 (h i).2)

/-! ### Exercises 6 and 7 -/

section Retractions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace MG G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [CompactSpace G]

include I

/-- **Exercise IV(3.8) 6** (p. 251), for the component of the unit element. For `H ∈ S(G)`, where
`G` is a compact Lie group, let `τ(H) ⊆ NH` be the preimage of the component of the unit element of
`NH/H`. Then `τ : S(G) → S(G)` is continuous. Its values lie in `T(G) = {H | NH/H is finite}`, and
`τ(H) = H` for `H ∈ T(G)`. -/
theorem exercise_IV_3_8_6 :
    ∃ τ : SubgroupSpace G → SubgroupSpace G,
      (∀ H, (τ H).toSubgroup = ((Subgroup.connectedComponentOfOne (NormalizerQuotient
        H.toSubgroup)).comap (QuotientGroup.mk' _)).map
          (Subgroup.normalizer (H.toSubgroup : Set G)).subtype) ∧
      Continuous τ ∧ (∀ H, Finite (NormalizerQuotient (τ H).toSubgroup)) ∧
        ∀ H : SubgroupSpace G, Finite (NormalizerQuotient H.toSubgroup) → τ H = H := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.t2Space
  exact ⟨SubgroupSpace.weylComponent, fun _ => rfl, SubgroupSpace.continuous_weylComponent hG,
    SubgroupSpace.finite_normalizerQuotient_weylComponent hG,
    fun H => (SubgroupSpace.weylComponent_eq_self_iff hG (H := H)).2⟩

/-- **Exercise IV(3.8) 6** (p. 251), the case of a unique maximal torus: if the component of the
unit element of `NH/H` is commutative, then it is the only maximal torus of `NH/H`. -/
theorem exercise_IV_3_8_6_torus (H : SubgroupSpace G)
    (hc : IsMulCommutative (Subgroup.connectedComponentOfOne (NormalizerQuotient H.toSubgroup)))
    (T : Subgroup (NormalizerQuotient H.toSubgroup)) :
    TauCeti.Lie.IsMaximalTorus T ↔
      T = Subgroup.connectedComponentOfOne (NormalizerQuotient H.toSubgroup) := by
  have hW := SubgroupSpace.isFiniteDimRealLieGroup_normalizerQuotient
    (isFiniteDimRealLieGroup_of_lieGroup I G) H
  have := hW.1
  have h0 : TauCeti.Lie.IsTorus
      (Subgroup.connectedComponentOfOne (NormalizerQuotient H.toSubgroup)) :=
    ⟨isClosed_connectedComponent.isCompact, isConnected_connectedComponent, hc⟩
  have hle : ∀ S : Subgroup (NormalizerQuotient H.toSubgroup), TauCeti.Lie.IsTorus S →
      S ≤ Subgroup.connectedComponentOfOne (NormalizerQuotient H.toSubgroup) := fun S hS =>
    hS.isConnected.isPreconnected.subset_connectedComponent (one_mem S)
  constructor
  · exact fun hT => hT.eq_of_le h0 (hle T hT.isTorus)
  · rintro rfl
    exact TauCeti.Lie.isMaximalTorus_iff.2 ⟨h0, fun S hS _ => hle S hS⟩

/-- **Exercise IV(3.8) 6** (p. 251), the retractions: for a compact Lie group `G` there are
continuous retractions `S(G) → T(G)` and `ψ(G) → φ(G)`, where `T(G) = {H | NH/H is finite}`. -/
theorem exercise_IV_3_8_6_retractions :
    (∃ r : SubgroupSpace G → {H : SubgroupSpace G | Finite (NormalizerQuotient H.toSubgroup)},
      Continuous r ∧ ∀ H, r H.1 = H) ∧
    ∃ r : SubgroupClassSpace G → finiteWeylClasses G, Continuous r ∧ ∀ c, r c.1 = c := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.t2Space
  exact ⟨⟨fun H => ⟨H.weylComponent, H.finite_normalizerQuotient_weylComponent hG⟩,
      (SubgroupSpace.continuous_weylComponent hG).subtype_mk _,
      fun H => Subtype.ext ((SubgroupSpace.weylComponent_eq_self_iff hG).2 H.property)⟩,
    ⟨fun c => ⟨SubgroupClassSpace.weylComponent hG c, SubgroupClassSpace.weylComponent_mem hG c⟩,
      (SubgroupClassSpace.continuous_weylComponent hG).subtype_mk _,
      fun c => Subtype.ext (SubgroupClassSpace.weylComponent_eq_self hG c.property)⟩⟩

/-- **Exercise IV(3.8) 6** (p. 251), for maximal tori. Choose for every `H ∈ S(G)` a maximal torus
`T_H` of `NH/H`, and let `τ(H) ⊆ NH` be its preimage. Then the class `(τ(H))` depends only on `(H)`,
and `(H) ↦ (τ(H))` is a continuous retraction of `ψ(G)` onto `φ(G)`. It does not depend on the
choices. -/
theorem exercise_IV_3_8_6_maximalTori :
    ∃ r : SubgroupClassSpace G → finiteWeylClasses G, Continuous r ∧ (∀ c, r c.1 = c) ∧
      ∀ (H P : SubgroupSpace G) (T : Subgroup (NormalizerQuotient H.toSubgroup)),
        TauCeti.Lie.IsMaximalTorus T → P.toSubgroup = (T.comap (QuotientGroup.mk' _)).map
          (Subgroup.normalizer (H.toSubgroup : Set G)).subtype →
            (r (.mk H) : SubgroupClassSpace G) = .mk P := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  exact ⟨fun c => ⟨SubgroupClassSpace.weylTorus hG c, SubgroupClassSpace.weylTorus_mem hG c⟩,
    (SubgroupClassSpace.continuous_weylTorus hG).subtype_mk _,
    fun c => Subtype.ext (SubgroupClassSpace.weylTorus_eq_self hG c.property),
    fun _ _ T hT hP => SubgroupClassSpace.weylTorus_mk hG ⟨T, hT, hP⟩⟩

/-- **Exercise IV(3.8) 7** (p. 251). For a compact Lie group `G` the space `φ(G)` is an inverse
limit of continuous retractions `φ(G) → F_i` onto finite sets `F₁ ⊆ F₂ ⊆ …`: there are an increasing
sequence of finite subsets `F_n` of `φ(G)` and continuous retractions `r_n : φ(G) → F_n` with
`r_m r_n = r_m` for `m ≤ n` such that `x ↦ (r_n(x))` is a homeomorphism of `φ(G)` onto the inverse
limit of the `F_n`. -/
theorem exercise_IV_3_8_7 :
    ∃ R : FiniteRetractions (finiteWeylClasses G), IsHomeomorph R.toLimit :=
  exists_finiteRetractions_finiteWeylClasses (isFiniteDimRealLieGroup_of_lieGroup I G)

/-- **Exercise IV(3.8) 7** (p. 251), the statement for `ψ(G)`. -/
theorem exercise_IV_3_8_7_psi :
    ∃ R : FiniteRetractions (SubgroupClassSpace G), IsHomeomorph R.toLimit :=
  exists_finiteRetractions_subgroupClassSpace (isFiniteDimRealLieGroup_of_lieGroup I G)

end Retractions

end TomDieck
