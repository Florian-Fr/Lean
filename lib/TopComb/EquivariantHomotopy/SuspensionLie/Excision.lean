module

public import TopComb.EquivariantHomotopy.SuspensionLie.Stability

/-!
# Excision for homotopy groups indexed by representations of compact Lie groups

Let `G` be a compact Lie group, let the `G`-space `X` be the union of the invariant subspaces `X₁`
and `X₂` such that `(X₁, X₁ ∩ X₂)` and `(X₂, X₁ ∩ X₂)` are relative `G`-complexes, and let
`a₀ ∈ X₁ ∩ X₂` be a fixed point. Suppose that `π_i(X₁^H, X₁^H ∩ X₂^H) = 0` for `0 < i < p_H` and
`π_i(X₂^H, X₁^H ∩ X₂^H) = 0` for `0 < i < q_H`, for all closed subgroups `H`. For a representation
`V` the map

`[I ∧ S^V, ∂I ∧ S^V; X₂, X₁ ∩ X₂]⁰_G → [I ∧ S^V, ∂I ∧ S^V; X, X₁]⁰_G`

is surjective if `dim V^K - dim WK + 2 < p_K + q_K` for the isotropy groups `K` of the points of
`V`, and bijective if `dim V^K - dim WK + 3 < p_K + q_K` for these `K`
(`TopComb.surjective_coneClasses_excision_lie`, `TopComb.bijective_coneClasses_excision_lie`). In
particular this holds if `dim V^H + 2 < p_H + q_H`, respectively `dim V^H + 3 < p_H + q_H`, for all
closed subgroups `H`. The maps `π^G_{(n+1)+V}(X₂, X₁ ∩ X₂) → π^G_{(n+1)+V}(X, X₁)` are treated in
`TopComb.RelRepHomotopyGroup.surjective_excision_lie` and
`TopComb.RelRepHomotopyGroup.bijective_excision_lie`. See T. tom Dieck, *Transformation Groups*, de
Gruyter, 1987, (2.11), Exercise 8 (p. 111).

As for finite groups, the set of classes is `[S^V, P(X, X₁)]⁰_G` for the space `P(X, X₁)` of paths
from `X₁` to the base point, and `P(X₂, X₁ ∩ X₂) → P(X, X₁)` is highly connected on fixed point sets
by the theorem of Blakers and Massey. The space `S^V` is used as a `G`-ENR.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

universe u v w

namespace TopComb

/-! ### The map of path spaces -/

section General

variable {G : Type v} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {X₁ X₂ : SubMulAction G X} {a₀ : X}

variable {S : Type w} [TopologicalSpace S] [MulAction G S] {s₀ : S} [ContinuousConstSMul G X]

/-- The excision map on relative classes is composition with the map of path spaces
`P(X₂, X₁ ∩ X₂) → P(X, X₁)`. -/
theorem coneExcision_eq (ha₀ : ∀ g : G, g • a₀ = a₀) (h₁ : a₀ ∈ X₁) (h₂ : a₀ ∈ X₂) :
    coneExcision (X₁ := X₁) (X₂ := X₂) s₀ h₁ h₂ =
      (coneClassesEquivPaths s₀ fun g ↦ Subtype.ext (ha₀ g)).symm ∘
        pointedPostcomp (pathExcision ha₀ h₁ h₂) ∘
          coneClassesEquivPaths s₀ fun g ↦ Subtype.ext (Subtype.ext (ha₀ g)) :=
  funext fun c ↦ (Equiv.eq_symm_apply _).2 (coneClassesEquivPaths_map
    (fun g ↦ Subtype.ext (Subtype.ext (ha₀ g))) (fun g ↦ Subtype.ext (ha₀ g))
      (excisionInclusion h₁ h₂) (fun _ h ↦ h) c)

end General

section Connectivity

variable {G : Type v} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {X₁ X₂ : SubMulAction G X} {a₀ : X}

/-- The map `P(X₂, X₁ ∩ X₂) → P(X, X₁)` on the fixed point sets of one subgroup `H` has the disk
lifting property in dimensions `n` with `n + 2 < p + q`, if `π_i(X₁^H, X₁^H ∩ X₂^H) = 0` for
`0 < i < p` and `π_i(X₂^H, X₁^H ∩ X₂^H) = 0` for `0 < i < q`. -/
theorem hasDiskLifting_pathExcision (K₁ : RelGCWComplex G (X₁ : Set X) (X₁ ∩ X₂))
    (K₂ : RelGCWComplex G (X₂ : Set X) (X₁ ∩ X₂)) (hcov : (X₁ : Set X) ∪ X₂ = univ)
    (ha₀ : ∀ g : G, g • a₀ = a₀) (h₁ : a₀ ∈ X₁) (h₂ : a₀ ∈ X₂) {H : Subgroup G} {p q n : ℕ}
    (hp : FixedPairVanishes (X₁ : Set X) (X₁ ∩ X₂) H p)
    (hq : FixedPairVanishes (X₂ : Set X) (X₁ ∩ X₂) H q) (hn : n + 2 < p + q) :
    HasDiskLifting (fixedSetMap (pathExcision ha₀ h₁ h₂).1.toContinuousMap
      (pathExcision ha₀ h₁ h₂).1.map_smul H) n := by
  refine hasDiskLifting_fixedSetMap_pathExcision ha₀ h₁ h₂ H ?_
  have e₁ : (Subtype.val ⁻¹' fixedSlice H (X₁ ∩ X₂ : Set X) : Set (fixedSlice H (X₁ : Set X))) =
      Subtype.val ⁻¹' fixedSlice H (X₂ : Set X) := ext fun x ↦ ⟨And.right, fun h ↦ ⟨x.2, h⟩⟩
  have e₂ : (Subtype.val ⁻¹' fixedSlice H (X₁ ∩ X₂ : Set X) : Set (fixedSlice H (X₂ : Set X))) =
      Subtype.val ⁻¹' fixedSlice H (X₁ : Set X) := ext fun x ↦ ⟨And.left, fun h ↦ ⟨h, x.2⟩⟩
  exact hasDiskLifting_pathInclusion_of_isClosed (p := p - 1) (q := q - 1)
    (K₁.isClosed.preimage continuous_subtype_val) (K₂.isClosed.preimage continuous_subtype_val)
    (by rw [← preimage_union, hcov, preimage_univ])
    (e₁ ▸ K₁.hasCollarDeformation_fixedPoints H) (e₂ ▸ K₂.hasCollarDeformation_fixedPoints H)
    h₁ h₂ (fun k hk hk' ↦ e₁ ▸ hp.hasDiskLifting hk (by omega))
    (fun k hk hk' ↦ e₂ ▸ hq.hasDiskLifting hk (by omega)) (by omega)

end Connectivity

/-! ### Spheres of representations -/

section Lie

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (V : Type w) [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V]
  [SMulCommClass G ℝ V] [FiniteDimensional ℝ V] [ContinuousSMul G V]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {X₁ X₂ : SubMulAction G X} {a₀ : X} {p q : Subgroup G → ℕ}
  (K₁ : RelGCWComplex G (X₁ : Set X) (X₁ ∩ X₂)) (K₂ : RelGCWComplex G (X₂ : Set X) (X₁ ∩ X₂))
include hG K₁ K₂

/-- **Excision for the relative homotopy sets of a representation of a compact Lie group,
surjectivity.** Let `X = X₁ ∪ X₂` and let `(X₁, X₁ ∩ X₂)`, `(X₂, X₁ ∩ X₂)` be relative
`G`-complexes with `π_i(X₁^H, X₁^H ∩ X₂^H) = 0` for `0 < i < p_H` and `π_i(X₂^H, X₁^H ∩ X₂^H) = 0`
for `0 < i < q_H`, for all closed `H`. Then
`[I ∧ S^V, ∂I ∧ S^V; X₂, X₁ ∩ X₂]⁰_G → [I ∧ S^V, ∂I ∧ S^V; X, X₁]⁰_G` is surjective if
`dim V^K - dim WK + 2 < p_K + q_K` for the isotropy groups `K` of the points of `V`. -/
theorem surjective_coneClasses_excision_lie (hcov : (X₁ : Set X) ∪ X₂ = univ)
    (ha₀ : ∀ g : G, g • a₀ = a₀) (h₁ : a₀ ∈ X₁) (h₂ : a₀ ∈ X₂)
    (hp : ∀ H : Subgroup G, IsClosed (H : Set G) →
      FixedPairVanishes (X₁ : Set X) (X₁ ∩ X₂) H (p H))
    (hq : ∀ H : Subgroup G, IsClosed (H : Set G) →
      FixedPairVanishes (X₂ : Set X) (X₁ ∩ X₂) H (q H))
    (hV : ∀ v : V, finrank ℝ (repFixed V (MulAction.stabilizer G v)) -
        weylDim (MulAction.stabilizer G v) + 2 <
      p (MulAction.stabilizer G v) + q (MulAction.stabilizer G v)) :
    Function.Surjective (coneExcision (X₁ := X₁) (X₂ := X₂) (∞ : OnePoint V) h₁ h₂) := by
  have := hG.isTopologicalGroup
  rw [coneExcision_eq ha₀]
  refine (Equiv.surjective _).comp ((surjective_pointedPostcomp_onePoint hG _ (smul_endPathBase _)
    fun v n hn ↦ ?_).comp (Equiv.surjective _))
  have hv : IsClosed (MulAction.stabilizer G v : Set G) := isClosed_stabilizer_of_continuousSMul v
  exact hasDiskLifting_pathExcision K₁ K₂ hcov ha₀ h₁ h₂ (hp _ hv) (hq _ hv) (by
    have := hV v
    omega)

/-- **Excision for the relative homotopy sets of a representation of a compact Lie group,
bijectivity.** In the situation of `TopComb.surjective_coneClasses_excision_lie` the map
`[I ∧ S^V, ∂I ∧ S^V; X₂, X₁ ∩ X₂]⁰_G → [I ∧ S^V, ∂I ∧ S^V; X, X₁]⁰_G` is bijective if
`dim V^K - dim WK + 3 < p_K + q_K` for the isotropy groups `K` of the points of `V`. -/
theorem bijective_coneClasses_excision_lie (hcov : (X₁ : Set X) ∪ X₂ = univ)
    (ha₀ : ∀ g : G, g • a₀ = a₀) (h₁ : a₀ ∈ X₁) (h₂ : a₀ ∈ X₂)
    (hp : ∀ H : Subgroup G, IsClosed (H : Set G) →
      FixedPairVanishes (X₁ : Set X) (X₁ ∩ X₂) H (p H))
    (hq : ∀ H : Subgroup G, IsClosed (H : Set G) →
      FixedPairVanishes (X₂ : Set X) (X₁ ∩ X₂) H (q H))
    (hV : ∀ v : V, finrank ℝ (repFixed V (MulAction.stabilizer G v)) -
        weylDim (MulAction.stabilizer G v) + 3 <
      p (MulAction.stabilizer G v) + q (MulAction.stabilizer G v)) :
    Function.Bijective (coneExcision (X₁ := X₁) (X₂ := X₂) (∞ : OnePoint V) h₁ h₂) := by
  have := hG.isTopologicalGroup
  rw [coneExcision_eq ha₀]
  refine (Equiv.bijective _).comp ((bijective_pointedPostcomp_onePoint hG _ (smul_endPathBase _)
    fun v n hn ↦ ?_).comp (Equiv.bijective _))
  have hv : IsClosed (MulAction.stabilizer G v : Set G) := isClosed_stabilizer_of_continuousSMul v
  exact hasDiskLifting_pathExcision K₁ K₂ hcov ha₀ h₁ h₂ (hp _ hv) (hq _ hv) (by
    have := hV v
    omega)

namespace RelRepHomotopyGroup

omit hG K₁ K₂ in
/-- The isotropy group of a vector `(x, v)` of `ℝⁿ ⊕ V` is that of `v`. -/
theorem stabilizer_trivialRep_prod {G : Type*} [Group G] {V : Type*} [AddCommGroup V]
    [DistribMulAction G V] {n : ℕ} (z : TrivialRep G n × V) :
    MulAction.stabilizer G z = MulAction.stabilizer G z.2 := by
  ext g
  exact ⟨fun h ↦ congrArg Prod.snd h, fun h ↦ Prod.ext rfl h⟩

/-- **Excision for the homotopy groups indexed by representations of a compact Lie group,
surjectivity.** In the situation of `TopComb.surjective_coneClasses_excision_lie` the map
`π^G_{(n+1)+V}(X₂, X₁ ∩ X₂) → π^G_{(n+1)+V}(X, X₁)` is surjective if
`n + dim V^K - dim WK + 2 < p_K + q_K` for the isotropy groups `K` of the points of `V`. -/
theorem surjective_excision_lie (n : ℕ) (hcov : (X₁ : Set X) ∪ X₂ = univ)
    (ha₀ : ∀ g : G, g • a₀ = a₀) (h₁ : a₀ ∈ X₁) (h₂ : a₀ ∈ X₂)
    (hp : ∀ H : Subgroup G, IsClosed (H : Set G) →
      FixedPairVanishes (X₁ : Set X) (X₁ ∩ X₂) H (p H))
    (hq : ∀ H : Subgroup G, IsClosed (H : Set G) →
      FixedPairVanishes (X₂ : Set X) (X₁ ∩ X₂) H (q H))
    (hV : ∀ v : V, n + finrank ℝ (repFixed V (MulAction.stabilizer G v)) -
        weylDim (MulAction.stabilizer G v) + 2 <
      p (MulAction.stabilizer G v) + q (MulAction.stabilizer G v)) :
    Function.Surjective (excision V n ha₀ h₁ h₂) :=
  surjective_coneClasses_excision_lie hG (TrivialRep G n × V) K₁ K₂ hcov ha₀ h₁ h₂ hp hq fun z ↦ by
    rw [finrank_repFixed_trivialRep_prod, stabilizer_trivialRep_prod]
    exact hV z.2

/-- **Excision for the homotopy groups indexed by representations of a compact Lie group,
bijectivity.** In the situation of `TopComb.surjective_coneClasses_excision_lie` the map
`π^G_{(n+1)+V}(X₂, X₁ ∩ X₂) → π^G_{(n+1)+V}(X, X₁)` is bijective if
`n + dim V^K - dim WK + 3 < p_K + q_K` for the isotropy groups `K` of the points of `V`. -/
theorem bijective_excision_lie (n : ℕ) (hcov : (X₁ : Set X) ∪ X₂ = univ)
    (ha₀ : ∀ g : G, g • a₀ = a₀) (h₁ : a₀ ∈ X₁) (h₂ : a₀ ∈ X₂)
    (hp : ∀ H : Subgroup G, IsClosed (H : Set G) →
      FixedPairVanishes (X₁ : Set X) (X₁ ∩ X₂) H (p H))
    (hq : ∀ H : Subgroup G, IsClosed (H : Set G) →
      FixedPairVanishes (X₂ : Set X) (X₁ ∩ X₂) H (q H))
    (hV : ∀ v : V, n + finrank ℝ (repFixed V (MulAction.stabilizer G v)) -
        weylDim (MulAction.stabilizer G v) + 3 <
      p (MulAction.stabilizer G v) + q (MulAction.stabilizer G v)) :
    Function.Bijective (excision V n ha₀ h₁ h₂) :=
  bijective_coneClasses_excision_lie hG (TrivialRep G n × V) K₁ K₂ hcov ha₀ h₁ h₂ hp hq fun z ↦ by
    rw [finrank_repFixed_trivialRep_prod, stabilizer_trivialRep_prod]
    exact hV z.2

end RelRepHomotopyGroup

end Lie

end TopComb
