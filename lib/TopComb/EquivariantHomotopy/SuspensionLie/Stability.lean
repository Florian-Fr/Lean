module

public import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.RepresentationExcision
public import TopComb.EquivariantHomotopy.SuspensionLie.PointedClasses

/-!
# Stability of the suspension maps for compact Lie groups

Let `U` and `V` be representations of a compact Lie group `G`, let `X` be a pointed `G`-complex of
dimension `< N` and `Y` a pointed `G`-space. If

* `N < dim V^H` for closed `H` with `dim U^H > 0`, and
* `N + dim V^H < dim V^K` for closed `K ⊆ H` with `dim U^K > dim U^H`,

then `Σ^U : [Σ^V X, Σ^V Y]⁰_G → [Σ^U Σ^V X, Σ^U Σ^V Y]⁰_G` is bijective
(`TopComb.repSuspensionClasses_stable_surjective_and_bijective`), and the same holds for `X = S^W`
if `dim W^K - dim WK < N` for the isotropy groups `K` of the points of `W`
(`TopComb.repSuspensionClasses_stable_onePoint`). This is Exercise II (2.11), 3 of T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, p. 110.

For finite groups there is a representation `V` which satisfies the conditions for all `U`. For
compact Lie groups the conditions hold simultaneously for all representations `U` which are
subrepresentations of multiples of a given representation `W`: one can take the sum of `N + 1`
copies of `W ⊕ ℝ` (`TopComb.LargeRep.lt_finrank`, `TopComb.LargeRep.add_finrank_lt`,
`TopComb.bijective_repSuspensionClasses_of_linearMap`). The dependence on `W` is necessary, see
`TopComb.EquivariantHomotopy.SuspensionLie.LargeRepresentationExample`.

If `U = V` and `V` is replaced by the sum of `r` copies of `V`, the conditions hold for `r > N`.
This gives Exercise II (2.11), 9, p. 111 (`TopComb.bijective_repSuspensionClasses_multiple_lie`).
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

universe u v w

namespace TopComb

section Stable

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [DistribMulAction G U] [SMulCommClass G ℝ U]
  [FiniteDimensional ℝ U] [ContinuousSMul G U]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
  [FiniteDimensional ℝ V] [ContinuousSMul G V]
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)
  [T2Space Y] [ContinuousSMul G Y]

variable (U V) in
/-- The unit `η : Σ^V Y → Ω^U Σ^U Σ^V Y` as a pointed `G`-map, for a topological group `G`. -/
def suspensionUnitSuspension : PointedEquivariantMap G (RepSuspension G V hy₀)
    (RepLoopSuspension G U (Smash.smul_base :
      ∀ g : G, g • (Smash.base : RepSuspension G V hy₀) = Smash.base)) Smash.base
    PointedMaps.const :=
  smashUnit onePoint_smul_infty Smash.smul_base

include hG

/-- **Stability on fixed point sets.** If `V` is large with respect to `U` and `N`, then the map
`Ω^V η : Ω^V Σ^V Y → Ω^V Ω^U Σ^U Σ^V Y` is an `N`-equivalence. -/
theorem isNuEquivalence_loopMap_suspensionUnitSuspension {N : ℕ}
    (hc : ∀ K : Subgroup G, IsClosed (K : Set G) → HasHomotopyExtensionProperty
      ({fixedBase K hy₀} : Set (MulAction.fixedPoints K Y)))
    (h1 : ∀ H : Subgroup G, IsClosed (H : Set G) → 0 < finrank ℝ (repFixed U H) →
      N < finrank ℝ (repFixed V H))
    (h2 : ∀ K H : Subgroup G, IsClosed (K : Set G) → IsClosed (H : Set G) → K ≤ H →
      finrank ℝ (repFixed U H) < finrank ℝ (repFixed U K) →
        N + finrank ℝ (repFixed V H) < finrank ℝ (repFixed V K)) :
    IsNuEquivalence (loopMap (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint V) = ∞)
        Smash.smul_base PointedMaps.smul_const
        (suspensionUnitSuspension U V hy₀)).1.toContinuousMap
      (loopMap onePoint_smul_infty Smash.smul_base PointedMaps.smul_const
        (suspensionUnitSuspension U V hy₀)).1.map_smul fun _ ↦ (N : ℕ∞) := by
  intro H hH n hn
  have hnN : n ≤ N := Nat.cast_le.1 (hn : (n : ℕ∞) ≤ (N : ℕ∞))
  have hT : T2Space (RepSuspension G V hy₀) := Smash.t2Space _ _
  refine isNConnected_of_hasDiskLifting fun q hq ↦ ?_
  refine hasDiskLifting_loopMap_onePoint hG H hH _ fun v m hm ↦ ?_
  refine HasDiskLifting.fixedSetMap_of_map (suspensionUnitSuspension U V hy₀).1.map_smul H _ ?_
  have hJ := isClosed_map_stabilizer hH v
  rw [repFixed_map] at hm
  replace hm := hm.trans (Nat.sub_le _ _)
  generalize (MulAction.stabilizer H v).map H.subtype = J at hm hJ
  -- The homotopy groups of `(Σ^V Y)^L` vanish below `dim V^L`.
  have hπ : ∀ L : Subgroup G, IsClosed (L : Set G) → PiVanishBelow (finrank ℝ (repFixed V L))
      (MulAction.fixedPoints L (RepSuspension G V hy₀)) := fun L hL ↦ by
    have : Nonempty (MulAction.fixedPoints L Y) := ⟨fixedBase L hy₀⟩
    have := piVanishBelow_repSuspension (V := V) hy₀ L (hc L hL) (piVanishBelow_zero _)
    rwa [zero_add] at this
  refine (isNConnected_fixedSetMap_suspensionUnit hG (V := U)
    (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hy₀) = Smash.base) J hJ
    (n := N + finrank ℝ (repFixed V J))
    (fun L _ hL ↦ (isRelSmash_fixedSmash L hy₀).hasHomotopyExtensionProperty (.cube _)
      isClosed_singleton (hc L hL))
    (fun h0 ↦ ⟨_, hπ J hJ, by
      have := h1 J hJ h0
      omega⟩)
    (fun u hu ↦ ?_)).hasDiskLifting (by omega)
  have hL := isClosed_map_stabilizer hJ u
  have hle : (MulAction.stabilizer J u).map J.subtype ≤ J := Subgroup.map_subtype_le _
  rw [fixedPoints_map]
  refine ⟨_, hπ _ hL, le_add_right (h2 _ J hL hJ hle (Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne (fun w hw g hg ↦ hw g (hle hg)) fun h ↦ hu ?_)))⟩
  have h3 : u ∈ repFixed U ((MulAction.stabilizer J u).map J.subtype) := by
    rintro _ ⟨g, hg, rfl⟩
    exact hg
  rw [← h] at h3
  exact fun g ↦ h3 g g.2

omit hG [T2Space Y] [SMulCommClass G ℝ U] [SMulCommClass G ℝ V] in
/-- The suspension map `Σ^U` on `[Σ^V X, Σ^V Y]⁰_G` is composition with `Ω^V η`, up to the
adjunctions. -/
theorem repSuspensionClasses_repSuspension_eq {X : Type*} [TopologicalSpace X] [MulAction G X]
    {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) : repSuspensionClasses (G := G) U
      (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hx₀) = Smash.base)
      (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hy₀) = Smash.base) =
      (smashAdjClasses onePoint_smul_infty Smash.smul_base Smash.smul_base).symm ∘
        (smashAdjClasses onePoint_smul_infty hx₀ PointedMaps.smul_const).symm ∘
          pointedPostcomp (loopMap onePoint_smul_infty Smash.smul_base PointedMaps.smul_const
            (suspensionUnitSuspension U V hy₀)) ∘
              smashAdjClasses onePoint_smul_infty hx₀ Smash.smul_base := by
  funext c
  refine (congrFun (smashClasses_eq onePoint_smul_infty Smash.smul_base Smash.smul_base) c).trans
    (congrArg (smashAdjClasses onePoint_smul_infty Smash.smul_base Smash.smul_base).symm ?_)
  refine (Equiv.eq_symm_apply _).2 ?_
  exact smashAdjClasses_pointedPostcomp _ _ _ _ (suspensionUnitSuspension U V hy₀) c

/-- **Stability of the suspension maps for compact Lie groups** (T. tom Dieck, *Transformation
Groups*, Exercise II (2.11), 3, p. 110). Let `X` be a pointed `G`-complex and let `V` be large with
respect to `U` and `N`. The map `Σ^U : [Σ^V X, Σ^V Y]⁰_G → [Σ^U Σ^V X, Σ^U Σ^V Y]⁰_G` is surjective
if `Dim X ≤ N` and bijective if `Dim X < N`. -/
theorem repSuspensionClasses_stable_surjective_and_bijective {X : Type u}
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
    (K : RelGCWComplex G (univ : Set X) {x₀}) {N : ℕ}
    (hc : ∀ K : Subgroup G, IsClosed (K : Set G) → HasHomotopyExtensionProperty
      ({fixedBase K hy₀} : Set (MulAction.fixedPoints K Y)))
    (h1 : ∀ H : Subgroup G, IsClosed (H : Set G) → 0 < finrank ℝ (repFixed U H) →
      N < finrank ℝ (repFixed V H))
    (h2 : ∀ K H : Subgroup G, IsClosed (K : Set G) → IsClosed (H : Set G) → K ≤ H →
      finrank ℝ (repFixed U H) < finrank ℝ (repFixed U K) →
        N + finrank ℝ (repFixed V H) < finrank ℝ (repFixed V K)) :
    ((K.DimLE fun _ ↦ (N : ℕ∞)) → Function.Surjective (repSuspensionClasses (G := G) U
        (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hx₀) = Smash.base)
        (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hy₀) = Smash.base))) ∧
      ((K.DimLT fun _ ↦ (N : ℕ∞)) → Function.Bijective (repSuspensionClasses (G := G) U
        (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hx₀) = Smash.base)
        (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hy₀) = Smash.base))) := by
  have hν := isNuEquivalence_loopMap_suspensionUnitSuspension hG (U := U) (V := V) hy₀ hc h1 h2
  rw [repSuspensionClasses_repSuspension_eq hy₀ hx₀]
  exact ⟨fun hK ↦ (Equiv.surjective _).comp ((Equiv.surjective _).comp
      ((K.surjective_pointedPostcomp hK _ PointedMaps.smul_const hν).comp (Equiv.surjective _))),
    fun hK ↦ (Equiv.bijective _).comp ((Equiv.bijective _).comp
      ((K.bijective_pointedPostcomp hK _ PointedMaps.smul_const hν).comp (Equiv.bijective _)))⟩

/-- **Stability of the suspension maps for `X = S^W`.** Let `U`, `V` and `W` be representations of
the compact Lie group `G` such that `V` is large with respect to `U` and `N`. The map
`Σ^U : [Σ^V S^W, Σ^V Y]⁰_G → [Σ^U Σ^V S^W, Σ^U Σ^V Y]⁰_G` is surjective if `dim W^K - dim WK ≤ N`
for the isotropy groups `K` of the points of `W`, and bijective if `dim W^K - dim WK < N` for these
`K`. -/
theorem repSuspensionClasses_stable_onePoint {W : Type u}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction G W]
    [SMulCommClass G ℝ W] [ContinuousSMul G W] {N : ℕ}
    (hc : ∀ K : Subgroup G, IsClosed (K : Set G) → HasHomotopyExtensionProperty
      ({fixedBase K hy₀} : Set (MulAction.fixedPoints K Y)))
    (h1 : ∀ H : Subgroup G, IsClosed (H : Set G) → 0 < finrank ℝ (repFixed U H) →
      N < finrank ℝ (repFixed V H))
    (h2 : ∀ K H : Subgroup G, IsClosed (K : Set G) → IsClosed (H : Set G) → K ≤ H →
      finrank ℝ (repFixed U H) < finrank ℝ (repFixed U K) →
        N + finrank ℝ (repFixed V H) < finrank ℝ (repFixed V K)) :
    ((∀ w : W, finrank ℝ (repFixed W (MulAction.stabilizer G w)) -
        weylDim (MulAction.stabilizer G w) ≤ N) →
      Function.Surjective (repSuspensionClasses (G := G) U
        (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V
          (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint W) = ∞)) = Smash.base)
        (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hy₀) = Smash.base))) ∧
    ((∀ w : W, finrank ℝ (repFixed W (MulAction.stabilizer G w)) -
        weylDim (MulAction.stabilizer G w) < N) →
      Function.Bijective (repSuspensionClasses (G := G) U
        (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V
          (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint W) = ∞)) = Smash.base)
        (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hy₀) = Smash.base))) := by
  have hν := isNuEquivalence_loopMap_suspensionUnitSuspension hG (U := U) (V := V) hy₀ hc h1 h2
  have hlift : ∀ w : W, ∀ q ≤ N, HasDiskLifting (fixedSetMap (loopMap (S := OnePoint V)
      onePoint_smul_infty Smash.smul_base PointedMaps.smul_const
        (suspensionUnitSuspension U V hy₀)).1.toContinuousMap (loopMap onePoint_smul_infty
      Smash.smul_base PointedMaps.smul_const (suspensionUnitSuspension U V hy₀)).1.map_smul
        (MulAction.stabilizer G w)) q := fun w q hq ↦
    (hν _ (isClosed_stabilizer_of_continuousSMul w) q (Nat.cast_le.2 hq)).hasDiskLifting le_rfl
  rw [repSuspensionClasses_repSuspension_eq hy₀ onePoint_smul_infty]
  exact ⟨fun hW ↦ (Equiv.surjective _).comp ((Equiv.surjective _).comp
      ((surjective_pointedPostcomp_onePoint hG _ PointedMaps.smul_const
        fun w q hq ↦ hlift w q (hq.trans (hW w))).comp (Equiv.surjective _))),
    fun hW ↦ (Equiv.bijective _).comp ((Equiv.bijective _).comp
      ((bijective_pointedPostcomp_onePoint hG _ PointedMaps.smul_const
        fun w q hq ↦ hlift w q (hq.trans (hW w))).comp (Equiv.bijective _)))⟩

end Stable

/-! ### Large representations -/

section Large

variable {G : Type v} [Group G]
  {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W]
  [FiniteDimensional ℝ W]

variable (G W) in
/-- The sum of `N + 1` copies of the representation `ℝ ⊕ W`, where `G` acts trivially on `ℝ`. -/
def LargeRep (N : ℕ) : Type u := Fin (N + 1) → TrivialRep G 1 × W

namespace LargeRep

variable (N : ℕ)

instance : NormedAddCommGroup (LargeRep G W N) :=
  inferInstanceAs (NormedAddCommGroup (Fin (N + 1) → TrivialRep G 1 × W))

instance : NormedSpace ℝ (LargeRep G W N) :=
  inferInstanceAs (NormedSpace ℝ (Fin (N + 1) → TrivialRep G 1 × W))

instance : FiniteDimensional ℝ (LargeRep G W N) :=
  inferInstanceAs (FiniteDimensional ℝ (Fin (N + 1) → TrivialRep G 1 × W))

instance : DistribMulAction G (LargeRep G W N) :=
  inferInstanceAs (DistribMulAction G (Fin (N + 1) → TrivialRep G 1 × W))

instance : SMulCommClass G ℝ (LargeRep G W N) :=
  inferInstanceAs (SMulCommClass G ℝ (Fin (N + 1) → TrivialRep G 1 × W))

instance [TopologicalSpace G] [ContinuousSMul G W] : ContinuousSMul G (LargeRep G W N) :=
  have : ContinuousSMul G (TrivialRep G 1) := ⟨continuous_snd⟩
  inferInstanceAs (ContinuousSMul G (Fin (N + 1) → TrivialRep G 1 × W))

theorem finrank_repFixed (H : Subgroup G) :
    finrank ℝ (repFixed (LargeRep G W N) H) = (N + 1) * (1 + finrank ℝ (repFixed W H)) :=
  (finrank_repFixed_pi (V := TrivialRep G 1 × W) (N + 1) H).trans
    (congrArg _ (finrank_repFixed_trivialRep_prod 1 H))

/-- The fixed spaces of the sum of `N + 1` copies of `ℝ ⊕ W` have dimension greater than `N`. -/
theorem lt_finrank (H : Subgroup G) : N < finrank ℝ (repFixed (LargeRep G W N) H) := by
  rw [finrank_repFixed]
  nlinarith

/-- Let the representation `U` be a subrepresentation of a multiple of `W`. If `K ⊆ H` and
`dim U^K > dim U^H`, then the dimensions of the fixed spaces of `K` and `H` in the sum of `N + 1`
copies of `ℝ ⊕ W` differ by more than `N`. -/
theorem add_finrank_lt {U : Type*} [AddCommGroup U] [Module ℝ U]
    [DistribMulAction G U] [SMulCommClass G ℝ U] {k : ℕ}
    (φ : U →ₗ[ℝ] Fin k → W) (hφ : Function.Injective φ) (hφG : ∀ (g : G) u, φ (g • u) = g • φ u)
    {K H : Subgroup G} (hKH : K ≤ H)
    (h : finrank ℝ (repFixed U H) < finrank ℝ (repFixed U K)) :
    N + finrank ℝ (repFixed (LargeRep G W N) H) < finrank ℝ (repFixed (LargeRep G W N) K) := by
  have hle : repFixed W H ≤ repFixed W K := fun w hw g hg ↦ hw g (hKH hg)
  have hlt : finrank ℝ (repFixed W H) < finrank ℝ (repFixed W K) := by
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle fun he ↦ h.ne ?_)
    have h1 : repFixed U H = repFixed U K := by
      refine le_antisymm (fun u hu g hg ↦ hu g (hKH hg)) fun u hu g hg ↦ hφ ?_
      rw [hφG]
      funext i
      have h2 : φ u i ∈ repFixed W K := fun g hg ↦
        (congrFun (hφG g u) i).symm.trans (congrArg (fun u ↦ φ u i) (hu g hg))
      rw [← he] at h2
      exact h2 g hg
    rw [h1]
  rw [finrank_repFixed, finrank_repFixed]
  nlinarith

end LargeRep

instance [TopologicalSpace G] (n : ℕ) : ContinuousSMul G (TrivialRep G n) := ⟨continuous_snd⟩

variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [ContinuousSMul G W]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
include hG

variable (W) in
/-- **One representation which is large for many suspensions** (T. tom Dieck, *Transformation
Groups*, Exercise II (2.11), 3, p. 110). Let `W` be a representation of the compact Lie group `G`,
and let `V` be the sum of `N + 1` copies of `ℝ ⊕ W`. For all subrepresentations `U` of multiples of
`W`, all pointed `G`-complexes `X` of dimension `< N` and all Hausdorff pointed `G`-spaces `Y` whose
base point has the homotopy extension property in the fixed point sets, the map
`Σ^U : [Σ^V X, Σ^V Y]⁰_G → [Σ^U Σ^V X, Σ^U Σ^V Y]⁰_G` is bijective. -/
theorem bijective_repSuspensionClasses_of_linearMap {N : ℕ} {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [DistribMulAction G U] [SMulCommClass G ℝ U] [FiniteDimensional ℝ U]
    [ContinuousSMul G U] {k : ℕ} (φ : U →ₗ[ℝ] Fin k → W) (hφ : Function.Injective φ)
    (hφG : ∀ (g : G) u, φ (g • u) = g • φ u) {X : Type*} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
    (K : RelGCWComplex G (univ : Set X) {x₀}) (hK : K.DimLT fun _ ↦ (N : ℕ∞)) {Y : Type*}
    [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀) [T2Space Y]
    [ContinuousSMul G Y] (hc : ∀ K : Subgroup G, IsClosed (K : Set G) → HasHomotopyExtensionProperty
      ({fixedBase K hy₀} : Set (MulAction.fixedPoints K Y))) :
    Function.Bijective (repSuspensionClasses (G := G) U
      (Smash.smul_base : ∀ g : G, g • (Smash.base :
        RepSuspension G (LargeRep G W N) hx₀) = Smash.base)
      (Smash.smul_base : ∀ g : G, g • (Smash.base :
        RepSuspension G (LargeRep G W N) hy₀) = Smash.base)) :=
  (repSuspensionClasses_stable_surjective_and_bijective hG hy₀ hx₀ K hc
    (fun H _ _ ↦ LargeRep.lt_finrank N H)
    fun _ _ _ _ hKH h ↦ LargeRep.add_finrank_lt N φ hφ hφG hKH h).2 hK

variable (W) in
/-- **Maps between spheres of multiples of a representation, for compact Lie groups** (T. tom Dieck,
*Transformation Groups*, Exercise II (2.11), 9, p. 111). For `n + 2 ≤ r` the suspension map
`Σ^W : [S^{rW} ∧ S^n, S^{rW} ∧ S⁰]⁰_G → [S^W ∧ S^{rW} ∧ S^n, S^W ∧ S^{rW} ∧ S⁰]⁰_G` is bijective.
For finite groups this is `TopComb.bijective_repSuspensionClasses_multiple`. -/
theorem bijective_repSuspensionClasses_multiple_lie {n r : ℕ} (hnr : n + 2 ≤ r) :
    Function.Bijective (repSuspensionClasses (G := G) W
      (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G (Fin r → W)
        (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint (TrivialRep G n)) = ∞)) = Smash.base)
      (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G (Fin r → W)
        (onePoint_smul_infty : ∀ g : G, g • (∞ : SphereZero G) = ∞)) = Smash.base)) := by
  have hY : ∀ g : G, g • (∞ : SphereZero G) = ∞ := onePoint_smul_infty
  have hc : ∀ K : Subgroup G, IsClosed (K : Set G) → HasHomotopyExtensionProperty
      ({fixedBase K hY} : Set (MulAction.fixedPoints K (SphereZero G))) := fun K _ ↦
    (isGENR_onePoint G (TrivialRep G 0)).hasHomotopyExtensionProperty_fixedPoints hG hY K
  have h1 : ∀ H : Subgroup G, IsClosed (H : Set G) → 0 < finrank ℝ (repFixed W H) →
      n + 1 < finrank ℝ (repFixed (Fin r → W) H) := fun H _ h0 ↦ by
    rw [finrank_repFixed_pi]
    nlinarith
  have h2 : ∀ K H : Subgroup G, IsClosed (K : Set G) → IsClosed (H : Set G) → K ≤ H →
      finrank ℝ (repFixed W H) < finrank ℝ (repFixed W K) →
        n + 1 + finrank ℝ (repFixed (Fin r → W) H) < finrank ℝ (repFixed (Fin r → W) K) :=
    fun K H _ _ _ hlt ↦ by
      rw [finrank_repFixed_pi, finrank_repFixed_pi]
      nlinarith
  exact (repSuspensionClasses_stable_onePoint hG (U := W) (V := Fin r → W) (W := TrivialRep G n)
    hY hc h1 h2).2 fun w ↦
      Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (TrivialRep.finrank_repFixed_le _))

end Large

end TopComb
