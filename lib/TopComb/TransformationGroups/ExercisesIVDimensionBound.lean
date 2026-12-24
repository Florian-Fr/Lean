module

public import TopComb.TransformationGroups.ExercisesIVConnectedFixedSets
public import TopComb.TransformationGroups.FixedTorusSphere
public import TopComb.TransformationGroups.SmoothActions.DimensionBound
public import TopComb.TransformationGroups.SmoothNormalBundles.NormalRepresentationMaps
public import TopComb.EquivariantHomotopy.TorusRep.RationalSpheres

/-!
# The dimension of a compact Lie group acting on a sphere or a Euclidean space

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Exercise IV.2
(p. 222). Let a compact Lie group `G` act effectively and locally smoothly on `Sⁿ⁻¹` or on `ℝⁿ`,
with principal isotropy group `H`, and let `r = rank G - rank H`. Then
`dim G ≤ (n - r) (n - r + 1) / 2`.

Theorem IV.5.3, applied to the fixed set of a maximal torus, which is a cohomology sphere or empty,
respectively acyclic, gives `dim G/H ≤ n - r`. The identity component `G₀` acts effectively and
locally smoothly as well, so it is effective on its principal orbit `G₀/H₀` (Theorem IV.5.4), a
connected manifold of dimension at most `d = dim G/H`; hence `dim G ≤ d (d + 1) / 2`.

* `coveringDim_eq_finrank_of_lieGroup`: `dim G` is the dimension of the model space of `G`;
* `coveringDim_le_of_faithfulSMul_quotient`: `dim G ≤ d (d + 1) / 2` for `G` effective on the
  connected manifold `G/H` of dimension `d`;
* `coveringDim_connectedComponentOfOne_quotient_eq`: the dimensions of `G/S` and `G₀/(S ∩ G₀)`;
* `coveringDim_le_of_isPrincipalIsotropy`: `dim G ≤ d (d + 1) / 2` for an effective, locally smooth
  action on a connected space with principal orbits of dimension `d`;
* `lieRank_le_and_coveringDim_le_euclideanSpace`, `lieRank_le_and_coveringDim_le_sphere`: the
  exercise.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Module
open scoped Manifold ContDiff

namespace TopComb

/-- Nonempty spaces have dimension at least zero. -/
theorem zero_le_coveringDim (X : Type*) [TopologicalSpace X] [Nonempty X] : 0 ≤ coveringDim X := by
  rcases h : coveringDim X with - | m
  · exact ((coveringDim_eq_bot_iff.1 h).false (Classical.arbitrary X)).elim
  · exact WithBot.coe_le_coe.2 zero_le

/-- **The dimension of a Lie group** `G` with a smooth structure `LieGroup I ∞ G` is the dimension
of the model space. -/
theorem coveringDim_eq_finrank_of_lieGroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [CompactSpace G] : coveringDim G = finrank ℝ E := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  have : IsManifold I 1 G := IsManifold.of_le (n := ∞) (by simp)
  have : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  let cs : ChartedSpace E G := TauCeti.BoundarylessModel.interiorChartedSpace I (M := G)
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  exact coveringDim_eq_of_chartedSpace

section Homogeneous

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- **Compact Lie groups acting effectively on a connected homogeneous space.** If the compact Lie
group `G` acts effectively on the connected space `G/H` of dimension `d`, then
`dim G ≤ d (d + 1) / 2`. -/
theorem coveringDim_le_of_faithfulSMul_quotient (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) [ConnectedSpace (G ⧸ H)] [FaithfulSMul G (G ⧸ H)]
    {d : ℕ} (hd : coveringDim (G ⧸ H) = d) : coveringDim G ≤ (d * (d + 1) / 2 : ℕ) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨-, N, cs, hlie⟩ := hG
  have : LieGroup (𝓡 N) ∞ G := hlie
  have : SecondCountableTopology G :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin N)) G
  have : IsClosed (H : Set G) := hH
  let _ := Subgroup.quotientChartedSpaceOfIsClosed (𝓡 N) hH
  have := Subgroup.isManifold_quotientOfIsClosed (I := 𝓡 N) hH
  have := Subgroup.contMDiffSMul_quotientOfIsClosed (I := 𝓡 N) hH
  have h1 := finrank_le_of_faithfulSMul (𝓡 N) (G := G)
    𝓘(ℝ, Subgroup.QuotientModelSpace (𝓡 N) H) (M := G ⧸ H)
  have h2 : coveringDim (G ⧸ H) = finrank ℝ (Subgroup.QuotientModelSpace (𝓡 N) H) :=
    coveringDim_eq_of_chartedSpace
  have h3 : finrank ℝ (Subgroup.QuotientModelSpace (𝓡 N) H) = d := by
    exact_mod_cast h2.symm.trans hd
  rw [h3] at h1
  rw [coveringDim_eq_of_chartedSpace (E := EuclideanSpace ℝ (Fin N))]
  exact_mod_cast h1

/-- **Homogeneous spaces of the identity component.** For a closed subgroup `S` of a compact Lie
group `G` with identity component `G₀`, the spaces `G₀/(S ∩ G₀)` and `G/S` have the same
dimension. -/
theorem coveringDim_connectedComponentOfOne_quotient_eq
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [IsTopologicalGroup G] {S : Subgroup G}
    (hS : IsClosed (S : Set G)) :
    coveringDim (Subgroup.connectedComponentOfOne G ⧸
      S.subgroupOf (Subgroup.connectedComponentOfOne G)) = coveringDim (G ⧸ S) := by
  have := hG.t2Space
  set G₀ := Subgroup.connectedComponentOfOne G
  have hG₀ : IsClosed (G₀ : Set G) := isClosed_connectedComponent
  have : LocallyConnectedSpace G := by
    obtain ⟨-, d, cs, -⟩ := hG
    exact ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin d)) G
  have : G₀.FiniteIndex := (finiteIndex_iff_connectedComponentOfOne_le hG₀).2 le_rfl
  have h1 := coveringDim_quotient_eq_add hG
    (hS.inter hG₀ : IsClosed ((S ⊓ G₀ : Subgroup G) : Set G)) hG₀ inf_le_right
  have h2 := (finite_quotient_iff_coveringDim_eq hG
    (hS.inter hG₀ : IsClosed ((S ⊓ G₀ : Subgroup G) : Set G)) hS inf_le_left).1.1 (by
      rw [Subgroup.inf_subgroupOf_left]
      exact Subgroup.finite_quotient_of_finiteIndex)
  have h3 : coveringDim (G ⧸ G₀) = 0 := by
    have : Finite (G ⧸ G₀) := Subgroup.finite_quotient_of_finiteIndex
    exact coveringDim_eq_zero_of_finite_of_t1Space _
  rw [h2, h3, zero_add, Subgroup.inf_subgroupOf_right] at h1
  exact h1.symm

/-- The identity component has the dimension of the group. -/
theorem coveringDim_connectedComponentOfOne (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [IsTopologicalGroup G] : coveringDim (Subgroup.connectedComponentOfOne G) = coveringDim G := by
  have := hG.t2Space
  have : CompactSpace (Subgroup.connectedComponentOfOne G) :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have h := coveringDim_connectedComponentOfOne_quotient_eq hG (S := ⊥)
    (by rw [Subgroup.coe_bot]; exact isClosed_singleton)
  rwa [Subgroup.bot_subgroupOf, coveringDim_quotient_bot, coveringDim_quotient_bot] at h

/-- **The dimension of a compact Lie group acting effectively and locally smoothly.** Let `G` act
effectively and locally smoothly on the connected space `X` with principal orbits of dimension `d`.
Then `dim G ≤ d (d + 1) / 2`. -/
theorem coveringDim_le_of_isPrincipalIsotropy {X : Type*} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [T2Space X] [PreconnectedSpace X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [FaithfulSMul G X] {H : Subgroup G} (hH : IsPrincipalIsotropy G X H) {d : ℕ}
    (hd : coveringDim (G ⧸ H) = d) : coveringDim G ≤ (d * (d + 1) / 2 : ℕ) := by
  have := hG.isTopologicalGroup
  obtain ⟨z₀, -⟩ := hH.1
  have : Nonempty X := ⟨z₀⟩
  set G₀ := Subgroup.connectedComponentOfOne G with hG₀def
  have hG₀ : IsClosed (G₀ : Set G) := isClosed_connectedComponent
  have hL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG G₀ hG₀
  have : CompactSpace G₀ := isCompact_iff_compactSpace.1 hG₀.isCompact
  have : ConnectedSpace G₀ := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : FaithfulSMul G₀ X :=
    ⟨fun {a b} h => Subtype.ext (FaithfulSMul.eq_of_smul_eq_smul (α := X) fun x => h x)⟩
  have : PreconnectedSpace (orbitRel.Quotient G₀ X) :=
    Quotient.mk_surjective.denseRange.preconnectedSpace continuous_quotient_mk'
  have hX₀ := hX.subgroup hG G₀ hG₀
  obtain ⟨H₀, hH₀, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hL hX₀
  have := faithfulSMul_quotient_of_isPrincipalIsotropy hL hX₀ hH₀
  have : ConnectedSpace (G₀ ⧸ H₀) :=
    QuotientGroup.mk_surjective.connectedSpace continuous_quotient_mk'
  obtain ⟨e, he, -⟩ := exists_coveringDim_quotient_eq hL hH₀.isClosed
  have hed : e ≤ d := by
    obtain ⟨z, rfl⟩ := hH₀.1
    have h1 := coveringDim_connectedComponentOfOne_quotient_eq hG
      (isClosed_stabilizer_of_continuousSMul z : IsClosed (stabilizer G z : Set G))
    have h2 := coveringDim_orbit_le_of_isPrincipalIsotropy hG hH z
    rw [coveringDim_orbit, ← h1, hd] at h2
    exact_mod_cast he.symm.le.trans h2
  have h3 := coveringDim_le_of_faithfulSMul_quotient hL hH₀.isClosed he
  rw [hG₀def, coveringDim_connectedComponentOfOne hG] at h3
  refine h3.trans ?_
  exact_mod_cast Nat.div_le_div_right (Nat.mul_le_mul hed (Nat.succ_le_succ hed))

/-- The bound in terms of the ranks: `dim G/H ≤ n - r` and `dim G ≤ d (d + 1) / 2` give the
exercise. -/
theorem lieRank_le_and_coveringDim_le (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) {n : ℕ}
    (h1 : coveringDim (G ⧸ H) + lieRank (⊤ : Subgroup G) ≤ n + lieRank H)
    (h2 : ∀ d : ℕ, coveringDim (G ⧸ H) = d → coveringDim G ≤ (d * (d + 1) / 2 : ℕ)) :
    lieRank (⊤ : Subgroup G) - lieRank H ≤ n ∧
      coveringDim G ≤ ((n - (lieRank (⊤ : Subgroup G) - lieRank H)) *
        (n - (lieRank (⊤ : Subgroup G) - lieRank H) + 1) / 2 : ℕ) := by
  obtain ⟨d, hd, -⟩ := exists_coveringDim_quotient_eq hG hH
  have h3 := lieRank_mono hG (le_top : H ≤ ⊤)
  rw [hd] at h1
  have h4 : d + lieRank (⊤ : Subgroup G) ≤ n + lieRank H := by exact_mod_cast h1
  refine ⟨by omega, (h2 d hd).trans ?_⟩
  have h5 : d ≤ n - (lieRank (⊤ : Subgroup G) - lieRank H) := by omega
  exact_mod_cast Nat.div_le_div_right (Nat.mul_le_mul h5 (Nat.succ_le_succ h5))

end Homogeneous

section Round

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {n : ℕ}

/-- **Exercise IV.2 on `ℝⁿ`** (Bredon, *Introduction to Compact Transformation Groups*, p. 222). Let
the compact Lie group `G` act effectively and locally smoothly on `ℝⁿ` with principal isotropy group
`H`, and let `r = rank G - rank H`. Then `r ≤ n` and `dim G ≤ (n - r) (n - r + 1) / 2`. -/
theorem lieRank_le_and_coveringDim_le_euclideanSpace
    [MulAction G (EuclideanSpace ℝ (Fin n))] [ContinuousSMul G (EuclideanSpace ℝ (Fin n))]
    [FaithfulSMul G (EuclideanSpace ℝ (Fin n))]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G (EuclideanSpace ℝ (Fin n))) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G (EuclideanSpace ℝ (Fin n)) H) :
    lieRank (⊤ : Subgroup G) - lieRank H ≤ n ∧
      coveringDim G ≤ ((n - (lieRank (⊤ : Subgroup G) - lieRank H)) *
        (n - (lieRank (⊤ : Subgroup G) - lieRank H) + 1) / 2 : ℕ) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : PreconnectedSpace (orbitRel.Quotient G (EuclideanSpace ℝ (Fin n))) :=
    Quotient.mk_surjective.denseRange.preconnectedSpace continuous_quotient_mk'
  refine lieRank_le_and_coveringDim_le hG hH.isClosed ?_
    fun d hd => coveringDim_le_of_isPrincipalIsotropy hG hX hH hd
  obtain ⟨T, hT⟩ : ∃ T : Subgroup G, TauCeti.Lie.IsMaximalTorus T := by
    obtain ⟨-, d, cs, hd⟩ := hG
    have : LieGroup (𝓡 d) ∞ G := hd
    exact TauCeti.Lie.exists_isMaximalTorus (𝓡 d)
  -- the fixed set of a maximal torus is acyclic, hence nonempty
  have hTc : IsClosed (T : Set G) := hT.isTorus.isCompact.isClosed
  have hTL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG T hTc
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isTorus.isCompact
  have : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.isTorus.isConnected
  have : IsMulCommutative T := hT.isTorus.isMulCommutative
  let _ : CommGroup T := { (inferInstance : Group T) with mul_comm := fun a b => mul_comm' a b }
  have h : Cech.IsAcyclic (fixedPoints T (EuclideanSpace ℝ (Fin n))) :=
    isAcyclic_fixedPoints_of_connectedSpace hTL (hX.subgroup hG T hTc) (n := n)
      Cech.isAcyclic_of_contractibleSpace
  have h1 := (Cech.IsModCohomologyDisk.connectedSpace 2
    (h.forall_isModCohomologyDisk 2 Nat.prime_two)).toNonempty
  have h2 := coveringDim_fixedPoints_add_le hG hX (n := n)
    (fun x => by
      simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x) hH hT
  refine le_trans ?_ h2
  gcongr
  exact le_add_of_nonneg_left (zero_le_coveringDim _)

/-- **Exercise IV.2 on `Sⁿ⁻¹`** (Bredon, *Introduction to Compact Transformation Groups*, p. 222).
Let the compact Lie group `G` act effectively and locally smoothly on the unit sphere `Sⁿ⁻¹` of `ℝⁿ`
with principal isotropy group `H`, and let `r = rank G - rank H`. Then `r ≤ n` and
`dim G ≤ (n - r) (n - r + 1) / 2`. -/
theorem lieRank_le_and_coveringDim_le_sphere
    [MulAction G (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)]
    [ContinuousSMul G (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)]
    [FaithfulSMul G (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) H) :
    lieRank (⊤ : Subgroup G) - lieRank H ≤ n ∧
      coveringDim G ≤ ((n - (lieRank (⊤ : Subgroup G) - lieRank H)) *
        (n - (lieRank (⊤ : Subgroup G) - lieRank H) + 1) / 2 : ℕ) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨z, -⟩ := hH.1
  rcases n with - | m
  · -- the unit sphere of `ℝ⁰` is empty
    have h1 := z.2
    rw [mem_sphere_zero_iff_norm, Subsingleton.elim (z : EuclideanSpace ℝ (Fin 0)) 0,
      norm_zero] at h1
    exact absurd h1 zero_ne_one
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- `S⁰` is finite and discrete, so the identity component acts trivially
    have h2 : ∀ a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1,
        b = a ∨ (b : EuclideanSpace ℝ (Fin (0 + 1))) = -a := fun a b =>
      (eq_or_eq_neg_of_norm_eq_one (norm_eq_of_mem_sphere a)
        (norm_eq_of_mem_sphere b)).imp Subtype.ext id
    have h3 : Finite (Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) := by
      refine Set.Finite.to_subtype
        (((finite_singleton (-(z : EuclideanSpace ℝ (Fin (0 + 1))))).insert ↑z).subset
          fun b hb => ?_)
      exact (h2 z ⟨b, hb⟩).imp (congrArg Subtype.val) id
    have h4 : Subgroup.connectedComponentOfOne G = ⊥ := by
      refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => FaithfulSMul.eq_of_smul_eq_smul
        (α := Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) fun x => ?_
      exact (isPreconnected_connectedComponent.image (fun g : G => g • x)
        (by fun_prop)).subsingleton (mem_image_of_mem _ hg)
          (mem_image_of_mem _ (mem_connectedComponent (x := (1 : G))))
    have h5 : coveringDim G = 0 := by
      rw [← coveringDim_connectedComponentOfOne hG, h4]
      exact coveringDim_eq_zero_of_finite_of_t1Space _
    have h6 : lieRank (⊤ : Subgroup G) = 0 := by
      obtain ⟨S, -, hS, h⟩ := exists_isTorus_coveringDim_eq_lieRank hG ⊤
      have h7 := coveringDim_le_of_le hG hS
      have h8 : coveringDim (⊤ : Subgroup G) = coveringDim G :=
        (Homeomorph.Set.univ G).coveringDim_congr
      rw [h, h8, h5] at h7
      exact Nat.le_zero.1 (by exact_mod_cast h7)
    rw [h5, h6]
    exact ⟨by omega, by exact_mod_cast Nat.zero_le _⟩
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis, Fintype.card_fin]
      exact_mod_cast Nat.lt_add_of_pos_left hm) 0 zero_le_one)
  have : PreconnectedSpace
      (orbitRel.Quotient G (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) :=
    Quotient.mk_surjective.denseRange.preconnectedSpace continuous_quotient_mk'
  have hloc : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      IsLocallyEuclideanAt x m := fun x => by
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin m)) x
  refine lieRank_le_and_coveringDim_le hG hH.isClosed ?_
    fun d hd => coveringDim_le_of_isPrincipalIsotropy hG hX hH hd
  obtain ⟨T, hT⟩ : ∃ T : Subgroup G, TauCeti.Lie.IsMaximalTorus T := by
    obtain ⟨-, d, cs, hd⟩ := hG
    have : LieGroup (𝓡 d) ∞ G := hd
    exact TauCeti.Lie.exists_isMaximalTorus (𝓡 d)
  rcases (fixedPoints T (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).eq_empty_or_nonempty
    with h | h
  · exact_mod_cast coveringDim_quotient_add_le_of_fixedPoints_eq_empty hG hX hloc
      (TorusRep.isRatCohomologySphere_sphere (by simp)) hH hT h
  · have := h.to_subtype
    have h2 := coveringDim_fixedPoints_add_le hG hX hloc hH hT
    refine le_trans ?_ (h2.trans ?_)
    · gcongr
      exact le_add_of_nonneg_left (zero_le_coveringDim _)
    · gcongr
      exact_mod_cast Nat.le_succ m

end Round

end TopComb
