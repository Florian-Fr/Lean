module

public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Commutator.Basic
import TopComb.TransformationGroups.SliceTheorem
import TopComb.TransformationGroups.ClosedSubgroupInduction
import TopComb.TransformationGroups.HomogeneousRetract

/-!
# Weyl groups and centralizers in compact Lie groups

Let `H` be a closed subgroup of a compact Lie group `G`, with normalizer `NH` and centralizer `ZH`.

* `centralizer_sup_relIndex_normalizer_ne_zero`: `ZH · H` has finite index in `NH`. In the usual
  proof this is the statement that `Aut H / Inn H` is discrete. Here it is deduced from the theorem
  of Montgomery and Zippin on nearby subgroups, applied to the diagonal of `H × H`: for `g ∈ NH`
  near the identity the graph of `h ↦ g h g⁻¹` is near the diagonal, so it is conjugate into the
  diagonal by an element `(a, b)`, and then `a⁻¹ b g` centralizes `H`.
* `finite_weyl_iff_finite_centralizer_quotient`: `WH = NH/H` is finite if and only if
  `ZH/(ZH ∩ H)` is finite.
* `finite_normalizer_quotient_centralizer_sup`: `ZH · H` has finite index in its own normalizer.

Reference: T. tom Dieck, *Transformation Groups* (1987), IV(6.10), (6.11).
-/

@[expose] public section

open Topology Filter
open scoped commutatorElement Pointwise

namespace TopComb

variable {G : Type*} [Group G]

/-- **Elements near the identity have small commutators with a compact set.** For a compact subset
`K` of a topological group and a neighbourhood `V` of `1`, all `g` near `1` have `[g, k] ∈ V` for
all `k ∈ K`. -/
theorem eventually_forall_commutator_mem [TopologicalSpace G] [IsTopologicalGroup G] {K V : Set G}
    (hK : IsCompact K) (hV : V ∈ 𝓝 (1 : G)) : ∀ᶠ g in 𝓝 (1 : G), ∀ k ∈ K, ⁅g, k⁆ ∈ V := by
  refine hK.eventually_forall_of_forall_eventually fun k _ => ?_
  have hc : Continuous fun z : G × G => ⁅z.1, z.2⁆ := by
    simp only [commutatorElement_def]
    fun_prop
  exact hc.continuousAt.preimage_mem_nhds (by simpa using hV)

section Compact

variable [TopologicalSpace G] [CompactSpace G]

/-- **Elements of the normalizer near the identity.** For a closed subgroup `H` of a compact Lie
group, the elements of `NH` near the identity lie in `ZH · H`. -/
theorem eventually_mem_centralizer_sup (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∀ᶠ g in 𝓝 (1 : G), g ∈ Subgroup.normalizer (H : Set G) →
      g ∈ Subgroup.centralizer (H : Set G) ⊔ H := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hHL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hH
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  -- the diagonal of `H × H`
  let Δ : Subgroup (H × H) := (MonoidHom.eqLocus (MonoidHom.fst H H) (MonoidHom.snd H H))
  have hΔ : IsClosed (Δ : Set (H × H)) := isClosed_eq continuous_fst continuous_snd
  obtain ⟨W, hW, -, hWK⟩ := subconjugateNear_of_isFiniteDimRealLieGroup
    (isFiniteDimRealLieGroup_prod hHL hHL) Δ hΔ Set.univ univ_mem
  have hW' : {x : H | ((1 : H), x) ∈ W} ∈ 𝓝 (1 : H) :=
    (Continuous.prodMk continuous_const continuous_id).continuousAt.preimage_mem_nhds
      hW
  obtain ⟨V, hV, hVW⟩ := mem_nhds_subtype _ _ _ |>.1 hW'
  filter_upwards [eventually_forall_commutator_mem hH.isCompact hV] with g hg hgN
  have hgH : ∀ h : H, g * h * g⁻¹ ∈ H := fun h => (Subgroup.mem_normalizer_iff.1 hgN h).1 h.2
  -- the graph of conjugation by `g`
  let c : H →* H := (((MulAut.conj g).toMonoidHom.comp H.subtype).codRestrict H hgH)
  have hc : ∀ h : H, ((c h : H) : G) = g * h * g⁻¹ := fun h => rfl
  let Γ : Subgroup (H × H) := ((MonoidHom.id H).prod c).range
  obtain ⟨⟨a, b⟩, -, hab⟩ := hWK Γ (by
    rintro _ ⟨h, rfl⟩
    refine Set.mem_mul.2 ⟨(1, c h * h⁻¹), hVW ?_, (h, h), rfl, ?_⟩
    · change ((c h * h⁻¹ : H) : G) ∈ V
      exact hg h h.2
    · ext <;> simp)
  -- so `a⁻¹ b g` centralizes `H`, up to the inverses in the convention for conjugation
  have key : ∀ h : H, (a⁻¹ * h * a : H) = b⁻¹ * c h * b := fun h => by
    have h1 : (a, b)⁻¹ * (h, c h) * (a, b) ∈ Δ :=
      hab ⟨(h, c h), ⟨h, rfl⟩, by simp⟩
    exact h1
  have hz : (a : G) * (b : G)⁻¹ * g ∈ Subgroup.centralizer (H : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    have h1 := congrArg (Subtype.val : H → G) (key ⟨h, hh⟩)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, hc] at h1
    have h2 : h = a * (b : G)⁻¹ * (g * h * g⁻¹) * b * (a : G)⁻¹ := by
      calc h = a * ((a : G)⁻¹ * h * a) * (a : G)⁻¹ := by group
        _ = _ := by rw [h1]; group
    calc h * (a * (b : G)⁻¹ * g) =
          (a * (b : G)⁻¹ * (g * h * g⁻¹) * b * (a : G)⁻¹) * (a * (b : G)⁻¹ * g) := by rw [← h2]
      _ = a * (b : G)⁻¹ * g * h := by group
  have h3 : g = (b * (a : G)⁻¹) * (a * (b : G)⁻¹ * g) := by group
  rw [h3]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (H.mul_mem b.2 (H.inv_mem a.2)))
    (Subgroup.mem_sup_left hz)

/-- **`ZH · H` has finite index in `NH`** for every closed subgroup `H` of a compact Lie group. -/
theorem centralizer_sup_relIndex_normalizer_ne_zero
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    (Subgroup.centralizer (H : Set G) ⊔ H).relIndex (Subgroup.normalizer (H : Set G)) ≠ 0 := by
  have := hG.isTopologicalGroup
  have hN : IsClosed (Subgroup.normalizer (H : Set G) : Set G) := isClosed_normalizer hH
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.mp hN.isCompact
  have hopen : IsOpen (((Subgroup.centralizer (H : Set G) ⊔ H).subgroupOf
      (Subgroup.normalizer (H : Set G)) : Subgroup (Subgroup.normalizer (H : Set G))) :
        Set (Subgroup.normalizer (H : Set G))) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    have h1 : ∀ᶠ g : Subgroup.normalizer (H : Set G) in 𝓝 1,
        (g : G) ∈ Subgroup.normalizer (H : Set G) →
          (g : G) ∈ Subgroup.centralizer (H : Set G) ⊔ H :=
      (continuous_subtype_val.tendsto (1 : Subgroup.normalizer (H : Set G))).eventually
        (eventually_mem_centralizer_sup hG hH)
    filter_upwards [h1] with g hg
    exact hg g.2
  have := Subgroup.quotient_finite_of_isOpen _ hopen
  exact Nat.card_pos.ne'

/-- The quotient of `NH` by `ZH · H` is finite, for every closed subgroup `H` of a compact Lie
group. -/
theorem finite_normalizer_quotient (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    Finite (Subgroup.normalizer (H : Set G) ⧸
      (Subgroup.centralizer (H : Set G) ⊔ H).subgroupOf (Subgroup.normalizer (H : Set G))) :=
  Nat.finite_of_card_ne_zero (centralizer_sup_relIndex_normalizer_ne_zero hG hH)

end Compact

/-- **The index of `H` in `NH`** is the product of the indices of `ZH · H` in `NH` and of `ZH ∩ H` in
`ZH`, for every subgroup `H` of a group. -/
theorem relIndex_normalizer_eq (H : Subgroup G) :
    H.relIndex (Subgroup.normalizer (H : Set G)) =
      H.relIndex (Subgroup.centralizer (H : Set G)) *
        (Subgroup.centralizer (H : Set G) ⊔ H).relIndex (Subgroup.normalizer (H : Set G)) := by
  set N := Subgroup.normalizer (H : Set G) with hN
  set Z := Subgroup.centralizer (H : Set G) with hZ
  have hHN : H ≤ N := Subgroup.le_normalizer
  have hZN : Z ≤ N := Subgroup.centralizer_le_normalizer _
  have h1 : H.relIndex (Z ⊔ H) = H.relIndex Z := by
    have hn : (H.subgroupOf N).Normal := Subgroup.normal_in_normalizer
    have h2 := Subgroup.relIndex_sup_right (H := Z.subgroupOf N) (K := H.subgroupOf N)
    rwa [← Subgroup.subgroupOf_sup hZN hHN, Subgroup.relIndex_subgroupOf (sup_le hZN hHN),
      Subgroup.relIndex_subgroupOf hZN] at h2
  rw [← h1, Subgroup.relIndex_mul_relIndex _ _ _ le_sup_right (sup_le hZN hHN)]

variable [TopologicalSpace G] [CompactSpace G]

/-- **Finite Weyl groups and centralizers.** For a closed subgroup `H` of a compact Lie group, the
group `WH = NH/H` is finite if and only if `ZH/(ZH ∩ H)` is finite. -/
theorem finite_weyl_iff_finite_centralizer_quotient
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    Finite (Subgroup.normalizer (H : Set G) ⧸ H.subgroupOf (Subgroup.normalizer (H : Set G))) ↔
      Finite (Subgroup.centralizer (H : Set G) ⧸
        H.subgroupOf (Subgroup.centralizer (H : Set G))) := by
  have hiff : ∀ K : Subgroup G, Finite (K ⧸ H.subgroupOf K) ↔ H.relIndex K ≠ 0 := fun K =>
    ⟨fun h => Nat.card_pos.ne', fun h => Nat.finite_of_card_ne_zero h⟩
  rw [hiff, hiff, relIndex_normalizer_eq, mul_ne_zero_iff]
  exact ⟨And.left, fun h => ⟨h, centralizer_sup_relIndex_normalizer_ne_zero hG hH⟩⟩

omit [CompactSpace G] in
/-- The product `ZH · H` of a closed subgroup of a compact group with its centralizer is closed. -/
theorem isClosed_centralizer_sup [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    IsClosed ((Subgroup.centralizer (H : Set G) ⊔ H : Subgroup G) : Set G) := by
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ (Subgroup.centralizer_le_normalizer _)]
  exact ((Set.isClosed_centralizer (H : Set G)).isCompact.mul hH.isCompact).isClosed

/-- **`ZH · H` has finite index in its normalizer**, for every closed subgroup `H` of a compact Lie
group: the centralizer of `ZH · H` lies in `ZH`. -/
theorem finite_normalizer_quotient_centralizer_sup
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    Finite (Subgroup.normalizer ((Subgroup.centralizer (H : Set G) ⊔ H : Subgroup G) : Set G) ⧸
      (Subgroup.centralizer (H : Set G) ⊔ H).subgroupOf
        (Subgroup.normalizer ((Subgroup.centralizer (H : Set G) ⊔ H : Subgroup G) : Set G))) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have h1 := finite_normalizer_quotient hG (isClosed_centralizer_sup hH)
  have h2 : Subgroup.centralizer ((Subgroup.centralizer (H : Set G) ⊔ H : Subgroup G) : Set G) ≤
      Subgroup.centralizer (H : Set G) ⊔ H :=
    (Subgroup.centralizer_le (show (H : Set G) ⊆ _ from
      (le_sup_right : H ≤ Subgroup.centralizer (H : Set G) ⊔ H))).trans le_sup_left
  rwa [sup_eq_right.2 h2] at h1

end TopComb
