module

public import TopComb.EquivariantHomotopy.Suspension.EquivariantFreudenthal
public import TopComb.EquivariantHomotopy.SuspensionLie.LoopLifting

/-!
# The equivariant suspension theorem for compact Lie groups

Let `V` be a representation of a compact Lie group `G` and `Y` a pointed `G`-space whose base point
has the homotopy extension property in `Y^K` for each closed subgroup `K`. Let `Hur(B)` be the
largest `k` with `πᵢ(B) = 0` for `i < k`, and let `ν` be a function on the subgroups of `G` with

* `ν(H) ≤ 2 Hur(Y^H) - 1` for closed `H` with `dim V^H > 0`, and
* `ν(H) ≤ Hur(Y^K) - 1` for closed `K ⊆ H` with `dim V^K > dim V^H`.

Then the unit `η : Y → Ω^V Σ^V Y`, `η(y)(s) = s ∧ y`, is a `ν`-equivalence
(`TopComb.isNuEquivalence_suspensionUnit`). This is Theorem II (2.10) of T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, p. 108, with the conditions (2.9).

The second condition is only needed in the weaker form

* `ν(H) ≤ Hur(Y^K) + dim W_H K - 1` for the isotropy groups `K = H ∩ G_v` of the points
  `v ∈ V ∖ V^H`, where `W_H K = N_H(K)/K`

(`TopComb.isNuEquivalence_suspensionUnit_of_weylDim`), since the orbit space of the points of type
`H/K` in `S^V` has dimension at most `dim V^K - dim W_H K`.

The proof follows the book, p. 108-109: on `H`-fixed points `η` is compared with the unit of the
nonequivariant suspension by `S^{V^H}`, and the restriction from `H`-maps on `S^V` to maps on
`S^{V^H}` is treated by obstruction theory. For compact Lie groups the obstruction theory used here
is that of `TopComb.IsGENR.hasExtensionLifting`, for the `H`-ENR `S^V` and the dimensions of the
orbit spaces of its strata. A `G`-complex structure on `S^V` is not used.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

universe u v w

namespace TopComb

section Unit

variable {G : Type v} [Group G] {V : Type u} [NormedAddCommGroup V] [DistribMulAction G V]
  {Y : Type w} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)
  [ContinuousConstSMul G (OnePoint V)] [ContinuousConstSMul G (RepSuspension G V hy₀)]

variable (G V) in
/-- The unit `η : Y → Ω^V Σ^V Y`, `η(y)(s) = s ∧ y`, as a continuous map, for a topological group
`G`. -/
def suspensionUnit : C(Y, RepLoopSuspension G V hy₀) :=
  (smashUnit onePoint_smul_infty hy₀).1.toContinuousMap

theorem suspensionUnit_smul (g : G) (y : Y) :
    suspensionUnit G V hy₀ (g • y) = g • suspensionUnit G V hy₀ y :=
  (smashUnit onePoint_smul_infty hy₀).1.map_smul g y

/-- For finite groups `TopComb.suspensionUnit` is the map `TopComb.repUnit`. -/
theorem repUnit_eq_suspensionUnit [TopologicalSpace G] [DiscreteTopology G] [Finite G]
    [ContinuousSMul G Y] [ContinuousConstSMul G V] :
    repUnit G V hy₀ = suspensionUnit G V hy₀ := rfl

variable [NormedSpace ℝ V] [SMulCommClass G ℝ V] [FiniteDimensional ℝ V] [T2Space Y]
  [TopologicalSpace G] [ContinuousSMul G Y]

/-- **Reduction of the suspension theorem to the restriction to the fixed sphere.** If the
restriction from pointed `H`-maps `S^V → Σ^V Y` to pointed maps `S^{V^H} → (Σ^V Y)^H` has the disk
lifting property in dimensions `≤ n + 1`, and `n ≤ 2 Hur(Y^H) - 1` if `dim V^H > 0`, then `η^H` is
`n`-connected (T. tom Dieck, *Transformation Groups*, p. 109). The group `G` is any topological
group. -/
theorem isNConnected_fixedSetMap_of_restrictFixed (H : Subgroup G) {n : ℕ}
    (hc : HasHomotopyExtensionProperty ({fixedBase H hy₀} : Set (MulAction.fixedPoints H Y)))
    (h1 : 0 < finrank ℝ (repFixed V H) →
      ∃ m, PiVanishBelow m (MulAction.fixedPoints H Y) ∧ n < 2 * m)
    (h2 : ∀ q ≤ n + 1, HasDiskLifting (LoopRestriction.restrictFixed (B := RepSuspension G V hy₀)
      (s₀ := (∞ : OnePoint V)) onePoint_smul_infty Smash.smul_base H) q) :
    (fixedSetMap (suspensionUnit G V hy₀) (suspensionUnit_smul hy₀) H).IsNConnected n := by
  let b : MulAction.fixedPoints H (RepSuspension G V hy₀) :=
    ⟨Smash.base, fun g ↦ Smash.smul_base (g : G)⟩
  let e := relMapsCollapse (fixedCube V H) (fixedInfty H)
    (fun z ↦ (fixedCube_eq_infty_iff H z).symm) (eq_fixedInfty_or_exists H)
    (fun _ _ ↦ fixedCube_eq H) b
  let ρ := LoopRestriction.restrictFixed (B := RepSuspension G V hy₀) (s₀ := (∞ : OnePoint V))
    onePoint_smul_infty Smash.smul_base H
  have hadj : (isRelSmash_fixedSmash (V := V) H hy₀).adj.IsNConnected n := by
    rcases Nat.eq_zero_or_pos (finrank ℝ (repFixed V H)) with h0 | h0
    · have : IsEmpty (Fin (finrank ℝ (repFixed V H))) := by
        rw [h0]
        infer_instance
      have hB : Cube.boundary (Fin (finrank ℝ (repFixed V H))) = ∅ :=
        eq_empty_of_forall_notMem fun z hz ↦ hz.elim fun i _ ↦ isEmptyElim i
      exact (isRelSmash_fixedSmash H hy₀).isNConnected_adj_of_unique hB n
    · obtain ⟨m, hm, hn⟩ := h1 h0
      exact (isRelSmash_fixedSmash H hy₀).isNConnected_adj (.cube _) isClosed_singleton hc hm hn
  let e' : C(RelMaps ({fixedInfty H} : Set (MulAction.fixedPoints H (OnePoint V))) _,
      RelMaps (Cube.boundary (Fin (finrank ℝ (repFixed V H)))) fun _ ↦ b) := ⟨e, e.continuous⟩
  have hcomp : (e'.comp ρ).comp (fixedSetMap (suspensionUnit G V hy₀)
      (suspensionUnit_smul hy₀) H) = (isRelSmash_fixedSmash (V := V) H hy₀).adj :=
    ContinuousMap.ext fun y ↦ Subtype.ext (ContinuousMap.ext fun z ↦ Subtype.ext rfl)
  exact isNConnected_of_comp (g := e'.comp ρ) (hcomp ▸ hadj)
    (isNConnected_of_hasDiskLifting fun q hq ↦ (h2 q hq).homeomorph_comp (Homeomorph.refl _) e)

end Unit

/-- The isotropy group `H ∩ G_v` of a point `v` in a closed subgroup `H` is a closed subgroup of
`G`. -/
theorem isClosed_map_stabilizer {G : Type*} [Group G] [TopologicalSpace G] {X : Type*}
    [TopologicalSpace X] [T1Space X] [MulAction G X] [ContinuousSMul G X] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (x : X) :
    IsClosed (((MulAction.stabilizer H x).map H.subtype : Subgroup G) : Set G) := by
  have h : IsClosed (MulAction.stabilizer H x : Set H) := isClosed_stabilizer_of_continuousSMul x
  exact hH.isClosedEmbedding_subtypeVal.isClosedMap _ h

section CompactLie

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V]

include hG in
/-- For the isotropy group `K` of a vector `v` one has `dim WK ≤ dim V^K`. -/
theorem weylDim_stabilizer_le_finrank (v : V) :
    weylDim (MulAction.stabilizer G v) ≤ finrank ℝ (repFixed V (MulAction.stabilizer G v)) := by
  have hM := isGENR_onePoint G V
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  have := hM.secondCountableTopology
  have hA : IsClosed (inftySubMulAction G V : Set (OnePoint V)) := isClosed_singleton
  refine (hasCoveringDimLE_stratum hG ((isLocallySmooth_onePoint V hG).complSubMulAction hA)
    (isClosed_stabilizer_of_continuousSMul v)
    (hasCoveringDimLE_fixedPoints_sdiff (hasCoveringDimLE_fixedPoints_onePoint _) _)).2
      ⟨(v : OnePoint V), ?_, OnePoint.coe_ne_infty v⟩
  exact congrArg OrbitType.mk (stabilizer_onePoint_coe v)

variable {Y : Type w} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)
  [T2Space Y] [ContinuousSMul G Y]

include hG

/-- **The equivariant suspension theorem for one closed subgroup `H` of a compact Lie group.** For
the isotropy groups `K` in `H` of the points of `V ∖ V^H` let `πᵢ(Y^K) = 0` for `i < m`, where
`n + 1 ≤ m + dim W_H K`; if `dim V^H > 0`, let `πᵢ(Y^H) = 0` for `i < m`, where `n < 2m`. Then
`η^H : Y^H → (Ω^V Σ^V Y)^H` is `n`-connected. -/
theorem isNConnected_fixedSetMap_suspensionUnit (H : Subgroup G) (hH : IsClosed (H : Set G)) {n : ℕ}
    (hc : ∀ K ≤ H, IsClosed (K : Set G) → HasHomotopyExtensionProperty
      ({fixedBase K hy₀} : Set (MulAction.fixedPoints K Y)))
    (h1 : 0 < finrank ℝ (repFixed V H) →
      ∃ m, PiVanishBelow m (MulAction.fixedPoints H Y) ∧ n < 2 * m)
    (h2 : ∀ v : V, v ∉ MulAction.fixedPoints H V →
      ∃ m, PiVanishBelow m (MulAction.fixedPoints (MulAction.stabilizer H v) Y) ∧
        n + 1 ≤ m + weylDim (MulAction.stabilizer H v)) :
    (fixedSetMap (suspensionUnit G V hy₀) (suspensionUnit_smul hy₀) H).IsNConnected n := by
  have hHG := isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hH
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  refine isNConnected_fixedSetMap_of_restrictFixed hy₀ H (hc H le_rfl hH) h1 fun q hq ↦
    hasDiskLifting_restrictFixed_onePoint hG H hH fun v hv ↦ ?_
  obtain ⟨m, hm, hnm⟩ := h2 v hv
  have hle := weylDim_stabilizer_le_finrank hHG v
  have hcl := isClosed_map_stabilizer hH v
  rw [fixedPoints_map] at hm ⊢
  rw [repFixed_map] at hle ⊢
  exact (piVanishBelow_repSuspension (V := V) hy₀ _ (hc _ (Subgroup.map_subtype_le _) hcl) hm).mono
    (by omega)

/-- **The equivariant suspension theorem for compact Lie groups, with the dimensions of the Weyl
groups.** Let `V` be a representation of the compact Lie group `G` and `Y` a Hausdorff pointed
`G`-space such that the base point has the homotopy extension property in `Y^K` for closed `K`. If
`ν(H) ≤ 2 Hur(Y^H) - 1` for closed `H` with `dim V^H > 0`, and `ν(H) ≤ Hur(Y^K) + dim W_H K - 1` for
closed `H` and the isotropy groups `K = H ∩ G_v` of the points `v ∈ V ∖ V^H`, then
`η : Y → Ω^V Σ^V Y` is a `ν`-equivalence. -/
theorem isNuEquivalence_suspensionUnit_of_weylDim {ν : Subgroup G → ℕ∞}
    (hc : ∀ K : Subgroup G, IsClosed (K : Set G) → HasHomotopyExtensionProperty
      ({fixedBase K hy₀} : Set (MulAction.fixedPoints K Y)))
    (h1 : ∀ H : Subgroup G, IsClosed (H : Set G) → 0 < finrank ℝ (repFixed V H) →
      ν H + 1 ≤ 2 * hurewiczIndex (MulAction.fixedPoints H Y))
    (h2 : ∀ H : Subgroup G, IsClosed (H : Set G) → ∀ v : V, v ∉ MulAction.fixedPoints H V →
      ν H + 1 ≤ hurewiczIndex (MulAction.fixedPoints (MulAction.stabilizer H v) Y) +
        weylDim (MulAction.stabilizer H v)) :
    IsNuEquivalence (suspensionUnit G V hy₀) (suspensionUnit_smul hy₀) ν := by
  intro H hH n hn
  have hne : ∀ K : Subgroup G, Nonempty (MulAction.fixedPoints K Y) := fun K ↦ ⟨fixedBase K hy₀⟩
  have hn1 : ((n + 1 : ℕ) : ℕ∞) ≤ ν H + 1 := by
    push_cast
    gcongr
  refine isNConnected_fixedSetMap_suspensionUnit hG hy₀ H hH (fun K _ ↦ hc K) (fun h0 ↦ ?_)
    fun v hv ↦ ?_
  · have h3 := hn1.trans (h1 H hH h0)
    generalize hk : hurewiczIndex (MulAction.fixedPoints H Y) = k at h3
    cases k with
    | top => exact ⟨n + 1, le_hurewiczIndex_iff.1 (hk ▸ le_top), by omega⟩
    | coe k =>
      refine ⟨k, le_hurewiczIndex_iff.1 hk.ge, ?_⟩
      have : n + 1 ≤ 2 * k := by exact_mod_cast h3
      omega
  · have h3 := hn1.trans (h2 H hH v hv)
    have : Nonempty (MulAction.fixedPoints (MulAction.stabilizer H v) Y) :=
      ⟨⟨y₀, fun g ↦ hy₀ (g : H)⟩⟩
    generalize hk : hurewiczIndex (MulAction.fixedPoints (MulAction.stabilizer H v) Y) = k at h3
    cases k with
    | top => exact ⟨n + 1, le_hurewiczIndex_iff.1 (hk ▸ le_top), by omega⟩
    | coe k => exact ⟨k, le_hurewiczIndex_iff.1 hk.ge, by exact_mod_cast h3⟩

/-- **The equivariant suspension theorem for compact Lie groups** (T. tom Dieck, *Transformation
Groups*, II (2.10), p. 108). Let `V` be a representation of the compact Lie group `G` and `Y` a
Hausdorff pointed `G`-space such that the base point has the homotopy extension property in `Y^K`
for closed `K`. If `ν(H) ≤ 2 Hur(Y^H) - 1` for closed `H` with `dim V^H > 0`, and
`ν(H) ≤ Hur(Y^K) - 1` for closed `K ⊆ H` with `dim V^K > dim V^H`, then `η : Y → Ω^V Σ^V Y` is a
`ν`-equivalence. For finite groups this is `TopComb.isNuEquivalence_repUnit`. -/
theorem isNuEquivalence_suspensionUnit {ν : Subgroup G → ℕ∞}
    (hc : ∀ K : Subgroup G, IsClosed (K : Set G) → HasHomotopyExtensionProperty
      ({fixedBase K hy₀} : Set (MulAction.fixedPoints K Y)))
    (h1 : ∀ H : Subgroup G, IsClosed (H : Set G) → 0 < finrank ℝ (repFixed V H) →
      ν H + 1 ≤ 2 * hurewiczIndex (MulAction.fixedPoints H Y))
    (h2 : ∀ K H : Subgroup G, IsClosed (K : Set G) → IsClosed (H : Set G) → K ≤ H →
      finrank ℝ (repFixed V H) < finrank ℝ (repFixed V K) →
        ν H + 1 ≤ hurewiczIndex (MulAction.fixedPoints K Y)) :
    IsNuEquivalence (suspensionUnit G V hy₀) (suspensionUnit_smul hy₀) ν := by
  refine isNuEquivalence_suspensionUnit_of_weylDim hG hy₀ hc h1 fun H hH v hv ↦ ?_
  have hcl := isClosed_map_stabilizer hH v
  have hle : (MulAction.stabilizer H v).map H.subtype ≤ H := Subgroup.map_subtype_le _
  rw [fixedPoints_map]
  refine (h2 _ H hcl hH hle (Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne (fun w hw g hg ↦ hw g (hle hg)) fun h ↦ hv ?_))).trans le_self_add
  have h3 : v ∈ repFixed V ((MulAction.stabilizer H v).map H.subtype) := by
    rintro _ ⟨g, hg, rfl⟩
    exact hg
  rw [← h] at h3
  exact fun g ↦ h3 g g.2

end CompactLie

end TopComb
