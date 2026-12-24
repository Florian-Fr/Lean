module

public import TopComb.LieGroups.Finiteness.ClosedDerivedSeries
import TopComb.CompactLie.LieBridge
import TopComb.LieGroups.BoundedWeylGroups.FiniteSubgroups
import TopComb.LieGroups.BoundedWeylGroups.MaximalRank
import TopComb.LieGroups.Finiteness.ConjugacyClasses
import TopComb.LieGroups.Finiteness.DerivedLength
import TopComb.LieGroups.Finiteness.Jordan
import TopComb.LieGroups.Finiteness.QuotientLieGroup
import TopComb.LieGroups.Finiteness.WeylCentralizer
import TopComb.TransformationGroups.ClosedSubgroupInduction
import TopComb.TransformationGroups.MaximalRankOrbits
import TopComb.TransformationGroups.PrincipalOrbit

/-!
# The numbers of components of the groups `N(H)/H`

Let `G` be a compact Lie group. For a closed subgroup `H` write `WH = N(H)/H` and `ZH` for the
centralizer of `H`.

* `exists_forall_relIndex_normalizer_le_of_isClosed`: there is a number `b` with `|WH| ≤ b` for all
  closed subgroups `H` with `WH` finite.
* `exists_forall_relIndex_centralizer_sup_le`: there is a number `b` with `|N(H)/(ZH · H)| ≤ b` for
  all closed subgroups `H`.
* `exists_forall_index_weylGroup_le`: there is a number `b` with `|WH : (WH)₀| ≤ b` for all closed
  subgroups `H` (T. tom Dieck, *Transformation Groups*, IV.(6.9)).

For the first statement let `C` be the identity component of `H` and `U = N(C)/C`. Then
`N(H) ≤ N(C)`, and `WH` is the group `N(F)/F` for the finite subgroup `F = H/C` of `U`. The
dimensions of the groups `U` are at most `dim G`, and their numbers of components are bounded,
because only finitely many normalizers `N(C)` occur up to conjugation. So
`exists_forall_relIndex_normalizer_le`, which is uniform in dimension and number of components,
applies. No induction and no classification of compact Lie groups are needed.

The second statement follows because `ZH · H` has finite index in its normalizer, which contains
`N(H)`. For the third one, `(ZH)₀ · H / H` is contained in `(WH)₀`, and the groups `ZH/(ZH)₀` have
bounded order, because only finitely many centralizers occur up to conjugation.
-/

@[expose] public section

open Module Set Topology
open scoped ContDiff Manifold Pointwise

namespace TopComb

section Uniform

variable {G : Type*} [Group G]

/-- **Uniform bounds over finitely many conjugacy classes.** Let `𝒦` be a set of subgroups with
finitely many conjugacy classes, and let `p K b` be a property that is preserved if `b` increases
and if `K` is replaced by a conjugate. If every `K ∈ 𝒦` has some `b` with `p K b`, then some `b`
serves all `K ∈ 𝒦`. -/
theorem exists_forall_of_finite_orbitType {𝒦 : Set (Subgroup G)}
    (hfin : (OrbitType.mk '' 𝒦).Finite) {p : Subgroup G → ℕ → Prop}
    (hmono : ∀ K b b', b ≤ b' → p K b → p K b')
    (hconj : ∀ K b (g : G), p K b → p (K.map (MulAut.conj g).toMonoidHom) b)
    (h : ∀ K ∈ 𝒦, ∃ b, p K b) : ∃ b, ∀ K ∈ 𝒦, p K b := by
  choose! b hb using h
  obtain ⟨𝒩, h𝒩, h𝒩j, h𝒩i⟩ := (Set.surjOn_image OrbitType.mk 𝒦).exists_subset_injOn_image_eq
  have h𝒩f : 𝒩.Finite := Set.Finite.of_finite_image (h𝒩i ▸ hfin) h𝒩j
  refine ⟨∑ N ∈ h𝒩f.toFinset, b N, fun K hK => ?_⟩
  obtain ⟨N, hN, hNK⟩ : OrbitType.mk K ∈ OrbitType.mk '' 𝒩 := by
    rw [h𝒩i]
    exact ⟨K, hK, rfl⟩
  obtain ⟨g, rfl⟩ := orbitType_mk_eq_mk_iff.1 hNK
  exact hconj N _ g (hmono N _ _ (Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _)
    (h𝒩f.mem_toFinset.2 hN)) (hb N (h𝒩 hN)))

/-- If `g` normalizes `H`, then it normalizes the centralizer of `H`. -/
theorem normalizer_le_normalizer_centralizer (H : Subgroup G) :
    Subgroup.normalizer (H : Set G) ≤
      Subgroup.normalizer (Subgroup.centralizer (H : Set G) : Set G) := by
  have key : ∀ g ∈ Subgroup.normalizer (H : Set G), ∀ x ∈ Subgroup.centralizer (H : Set G),
      g * x * g⁻¹ ∈ Subgroup.centralizer (H : Set G) := fun g hg x hx => by
    refine Subgroup.mem_centralizer_iff.2 fun h hh => ?_
    have h1 : g⁻¹ * h * g ∈ H := by
      simpa using (Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ hg) h).1 hh
    have h2 := Subgroup.mem_centralizer_iff.1 hx _ h1
    calc h * (g * x * g⁻¹) = g * (g⁻¹ * h * g * x) * g⁻¹ := by group
      _ = g * (x * (g⁻¹ * h * g)) * g⁻¹ := by rw [h2]
      _ = g * x * g⁻¹ * h := by group
  intro g hg
  refine Subgroup.mem_normalizer_iff.2 fun x => ⟨key g hg x, fun hx => ?_⟩
  have := key g⁻¹ (Subgroup.inv_mem _ hg) _ hx
  simpa [mul_assoc] using this

/-- The normalizer of `H` is contained in the normalizer of `ZH · H`. -/
theorem normalizer_le_normalizer_centralizer_sup (H : Subgroup G) :
    Subgroup.normalizer (H : Set G) ≤
      Subgroup.normalizer ((Subgroup.centralizer (H : Set G) ⊔ H : Subgroup G) : Set G) :=
  fun g hg => mem_normalizer_of_map_conj_eq (by
    rw [Subgroup.map_sup, map_conj_eq_of_mem_normalizer hg,
      map_conj_eq_of_mem_normalizer (normalizer_le_normalizer_centralizer H hg)])

end Uniform

section Lie

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

/-! ### Subgroups with finite `WH` -/

/-- **One ambient group.** For a compact Lie group `N` there is a number `b` with `|N(H)/H| ≤ b` for
all closed normal subgroups `C` of `N` and all subgroups `H ≥ C` with `H/C` and `N(H)/H` finite. -/
theorem exists_forall_relIndex_normalizer_le_modulo_normal
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ b : ℕ, ∀ C : Subgroup G, C.Normal → IsClosed (C : Set G) → ∀ H : Subgroup G, C ≤ H →
      C.relIndex H ≠ 0 → H.relIndex (Subgroup.normalizer (H : Set G)) ≠ 0 →
        H.relIndex (Subgroup.normalizer (H : Set G)) ≤ b := by
  have hG' := hG
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨-, d, cs, hd⟩ := hG'
  let _ := cs
  have : LieGroup (𝓡 d) ∞ G := hd
  obtain ⟨b, hb⟩ := exists_forall_relIndex_normalizer_le d
    (Subgroup.connectedComponentOfOne G).index
  refine ⟨b, fun C hCn hC H hCH hi hW => ?_⟩
  let _ := Subgroup.quotientChartedSpaceOfIsClosed (𝓡 d) hC
  have := lieGroup_quotientOfIsClosed (𝓡 d) hC
  have hdim : finrank ℝ (Subgroup.QuotientModelSpace (𝓡 d) C) ≤ d := by
    simpa only [finrank_euclideanSpace_fin] using finrank_quotientModelSpace_le (𝓡 d) hC
  have hcomp : (Subgroup.connectedComponentOfOne (G ⧸ C)).index ≤
      (Subgroup.connectedComponentOfOne G).index := by
    have h0 := index_connectedComponentOfOne_ne_zero (𝓡 d) (G := G)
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
    have h1 : C.relIndex H = Nat.card (H.map f) := by
      rw [← Subgroup.relIndex_bot_left, ← Subgroup.relIndex_comap, MonoidHom.comap_bot,
        QuotientGroup.ker_mk']
    rwa [← h1]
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
  exact hb 𝓘(ℝ, Subgroup.QuotientModelSpace (𝓡 d) C) (G ⧸ C) hdim hcomp (H.map f) hF hZf

/-- **Subgroups with finite `N(H)/H`.** For every compact Lie group `G` there is a number `b` such
that `|N(H)/H| ≤ b` for all closed subgroups `H` for which `N(H)/H` is finite. -/
theorem exists_forall_relIndex_normalizer_le_of_isClosed
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ b : ℕ, ∀ H : Subgroup G, IsClosed (H : Set G) →
      H.relIndex (Subgroup.normalizer (H : Set G)) ≠ 0 →
        H.relIndex (Subgroup.normalizer (H : Set G)) ≤ b := by
  have hG' := hG
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨-, d, cs, hd⟩ := hG'
  let _ := cs
  have : LieGroup (𝓡 d) ∞ G := hd
  -- The bound for the subgroups `H` whose identity component `C` is normal in `N`.
  obtain ⟨b, hb⟩ := exists_forall_of_finite_orbitType
    (𝒦 := {N : Subgroup G | ∃ K : Subgroup G, IsClosed (K : Set G) ∧ IsConnected (K : Set G) ∧
      N = Subgroup.normalizer (K : Set G)})
    (p := fun N b => ∀ H C : Subgroup G, IsClosed (C : Set G) → C ≤ H →
      N ≤ Subgroup.normalizer (C : Set G) → Subgroup.normalizer (H : Set G) ≤ N →
      C.relIndex H ≠ 0 → H.relIndex (Subgroup.normalizer (H : Set G)) ≠ 0 →
        H.relIndex (Subgroup.normalizer (H : Set G)) ≤ b)
    (finite_orbitType_normalizers (𝓡 d) (G := G))
    (fun N b b' hbb' h H C h1 h2 h3 h4 h5 h6 => (h H C h1 h2 h3 h4 h5 h6).trans hbb')
    (fun N b g h H C hC hCH hNC hHN hi hW => by
      -- conjugate by the inverse of `g`
      let c := (MulAut.conj g⁻¹).toMonoidHom
      have hemb := isClosedEmbedding_conj (G := G) g⁻¹
      have hinj : Function.Injective c := hemb.injective
      have hNN : (N.map (MulAut.conj g).toMonoidHom).map c = N := by
        rw [map_conj_map_conj, inv_mul_cancel, map_conj_one]
      have hnorm : ∀ K : Subgroup G, (Subgroup.normalizer (K : Set G)).map c =
          Subgroup.normalizer (K.map c : Set G) := fun K =>
        Subgroup.map_equiv_normalizer_eq K (MulAut.conj g⁻¹)
      have hidx : (H.map c).relIndex (Subgroup.normalizer (H.map c : Set G)) =
          H.relIndex (Subgroup.normalizer (H : Set G)) := by
        rw [← hnorm, Subgroup.relIndex_map_map_of_injective _ _ hinj]
      rw [← hidx]
      refine h (H.map c) (C.map c) (hemb.isClosedMap _ hC) (Subgroup.map_mono hCH) ?_ ?_ ?_ ?_
      · rw [← hNN, ← hnorm]
        exact Subgroup.map_mono hNC
      · rw [← hNN, ← hnorm]
        exact Subgroup.map_mono hHN
      · rwa [Subgroup.relIndex_map_map_of_injective _ _ hinj]
      · rwa [hidx])
    (by
      rintro N ⟨K, hK, -, rfl⟩
      set N := Subgroup.normalizer (K : Set G)
      have hNc : IsClosed (N : Set G) := isClosed_normalizer hK
      have hNL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG N hNc
      have : CompactSpace N := isCompact_iff_compactSpace.mp hNc.isCompact
      obtain ⟨b, hb⟩ := exists_forall_relIndex_normalizer_le_modulo_normal hNL
      refine ⟨b, fun H C hC hCH hNC hHN hi hW => ?_⟩
      have hHN' : H ≤ N := Subgroup.le_normalizer.trans hHN
      have hidx : (H.subgroupOf N).relIndex (Subgroup.normalizer (H.subgroupOf N : Set N)) =
          H.relIndex (Subgroup.normalizer (H : Set G)) := by
        rw [← Subgroup.subgroupOf_normalizer_eq hHN', Subgroup.relIndex_subgroupOf hHN]
      have := hb (C.subgroupOf N)
        ((Subgroup.normal_subgroupOf_iff_le_normalizer (hCH.trans hHN')).2 hNC)
        (hC.preimage continuous_subtype_val) (H.subgroupOf N) (Subgroup.comap_mono hCH)
        (by rwa [Subgroup.relIndex_subgroupOf hHN']) (by rwa [hidx])
      rwa [hidx] at this)
  refine ⟨b, fun H hH hW => ?_⟩
  obtain ⟨C, hCH, hC, hCc, hHC, hi⟩ := exists_identity_component hG hH
  refine hb _ ⟨C, hC, hCc, rfl⟩ H C hC hCH le_rfl (fun g hg => ?_) hi hW
  -- `N(H)` normalizes the identity component of `H`.
  have hemb := isClosedEmbedding_conj (G := G) g
  have hgH := map_conj_eq_of_mem_normalizer hg
  refine mem_normalizer_of_map_conj_eq (eq_of_isConnected_of_relIndex_ne_zero (N := H)
    (hemb.isClosedMap _ hC) (hCc.image _ hemb.continuous.continuousOn) ?_ ?_ hC hCc hCH hi)
  · conv_rhs => rw [← hgH]
    exact Subgroup.map_mono hCH
  · conv_lhs => rw [← hgH]
    rwa [Subgroup.relIndex_map_map_of_injective _ _ hemb.injective]

/-! ### The groups `N(H)/(ZH · H)` -/

/-- **A bound for `|N(H)/(ZH · H)|`.** For every compact Lie group `G` there is a number `b` such
that the index of `ZH · H` in `N(H)` is finite and at most `b` for all closed subgroups `H`. -/
theorem exists_forall_relIndex_centralizer_sup_le
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ b : ℕ, ∀ H : Subgroup G, IsClosed (H : Set G) →
      (Subgroup.centralizer (H : Set G) ⊔ H).relIndex (Subgroup.normalizer (H : Set G)) ≠ 0 ∧
      (Subgroup.centralizer (H : Set G) ⊔ H).relIndex (Subgroup.normalizer (H : Set G)) ≤ b := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨b, hb⟩ := exists_forall_relIndex_normalizer_le_of_isClosed hG
  refine ⟨b, fun H hH => ?_⟩
  set M := Subgroup.centralizer (H : Set G) ⊔ H with hM
  have hfin : Finite (Subgroup.normalizer (M : Set G) ⧸
      M.subgroupOf (Subgroup.normalizer (M : Set G))) :=
    finite_normalizer_quotient_centralizer_sup hG hH
  have h0 : M.relIndex (Subgroup.normalizer (M : Set G)) ≠ 0 :=
    Subgroup.index_ne_zero_of_finite (H := M.subgroupOf (Subgroup.normalizer (M : Set G)))
  have hle := normalizer_le_normalizer_centralizer_sup H
  exact ⟨fun h => h0 (Subgroup.relIndex_eq_zero_of_le_right hle h),
    (Subgroup.relIndex_le_of_le_right hle h0).trans (hb M (isClosed_centralizer_sup hH) h0)⟩

/-! ### The components of `WH` -/

/-- **Components of centralizers.** For every compact Lie group `G` there is a number `b` such that
the index of the identity component `C` of the centralizer of a subset is at most `b`. -/
theorem exists_forall_relIndex_component_centralizer_le
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ b : ℕ, ∀ (S : Set G) (C : Subgroup G), IsClosed (C : Set G) → IsConnected (C : Set G) →
      C ≤ Subgroup.centralizer S → C.relIndex (Subgroup.centralizer S) ≠ 0 →
        C.relIndex (Subgroup.centralizer S) ≤ b := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨b, hb⟩ := exists_forall_of_finite_orbitType
    (𝒦 := {K : Subgroup G | ∃ S : Set G, K = Subgroup.centralizer S})
    (p := fun K b => ∀ C : Subgroup G, IsClosed (C : Set G) → IsConnected (C : Set G) →
      C ≤ K → C.relIndex K ≠ 0 → C.relIndex K ≤ b)
    ((finite_orbitType_centralizers hG).subset (by
      rintro _ ⟨_, ⟨S, rfl⟩, rfl⟩
      exact ⟨_, ⟨S, rfl⟩, rfl⟩))
    (fun K b b' hbb' h C h1 h2 h3 h4 => (h C h1 h2 h3 h4).trans hbb')
    (fun K b g h C hC hCc hCK hi => by
      let c := (MulAut.conj g⁻¹).toMonoidHom
      have hemb := isClosedEmbedding_conj (G := G) g⁻¹
      have hinj : Function.Injective c := hemb.injective
      have hKK : (K.map (MulAut.conj g).toMonoidHom).map c = K := by
        rw [map_conj_map_conj, inv_mul_cancel, map_conj_one]
      have hidx : (C.map c).relIndex K = C.relIndex (K.map (MulAut.conj g).toMonoidHom) := by
        conv_lhs => rw [← hKK]
        exact Subgroup.relIndex_map_map_of_injective _ _ hinj
      rw [← hidx]
      refine h (C.map c) (hemb.isClosedMap _ hC) (hCc.image _ hemb.continuous.continuousOn) ?_
        (by rwa [hidx])
      rw [← hKK]
      exact Subgroup.map_mono hCK)
    (by
      rintro K ⟨S, rfl⟩
      obtain ⟨C₀, hC₀K, hC₀, hC₀c, -, hi₀⟩ :=
        exists_identity_component hG (H := Subgroup.centralizer S) (Set.isClosed_centralizer S)
      refine ⟨C₀.relIndex (Subgroup.centralizer S), fun C hC hCc hCK hi => ?_⟩
      rw [eq_of_isConnected_of_relIndex_ne_zero hC hCc hCK hi hC₀ hC₀c hC₀K hi₀])
  exact ⟨b, fun S C hC hCc hCS hi => hb _ ⟨S, rfl⟩ C hC hCc hCS hi⟩

/-- **The groups `WH` have boundedly many components.** For every compact Lie group `G` there is a
number `b` such that for every closed subgroup `H` the identity component of `WH = N(H)/H` has
finite index at most `b` in `WH`. -/
theorem exists_forall_index_weylGroup_le [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ b : ℕ, ∀ H : Subgroup G, IsClosed (H : Set G) →
      (Subgroup.connectedComponentOfOne (Subgroup.normalizer (H : Set G) ⧸
        H.subgroupOf (Subgroup.normalizer (H : Set G)))).index ≠ 0 ∧
      (Subgroup.connectedComponentOfOne (Subgroup.normalizer (H : Set G) ⧸
        H.subgroupOf (Subgroup.normalizer (H : Set G)))).index ≤ b := by
  have := hG.t2Space
  obtain ⟨b₁, hb₁⟩ := exists_forall_relIndex_centralizer_sup_le hG
  obtain ⟨b₂, hb₂⟩ := exists_forall_relIndex_component_centralizer_le hG
  refine ⟨b₂ * b₁, fun H hH => ?_⟩
  set N := Subgroup.normalizer (H : Set G)
  set Z := Subgroup.centralizer (H : Set G)
  obtain ⟨h1, h1'⟩ := hb₁ H hH
  obtain ⟨C, hCZ, hC, hCc, hZC, hi⟩ :=
    exists_identity_component hG (H := Z) (Set.isClosed_centralizer (H : Set G))
  have h2 : C.relIndex Z ≤ b₂ := hb₂ _ C hC hCc hCZ hi
  have hZN : Z ≤ N := Subgroup.centralizer_le_normalizer _
  have hHN : H ≤ N := Subgroup.le_normalizer
  have hCN : C ≤ N := hCZ.trans hZN
  -- The index of `C · H` in `Z · H` is at most the index of `C` in `Z`.
  have h3 : (C ⊔ H).relIndex (Z ⊔ H) ∣ C.relIndex Z := by
    have hle : C ⊔ H ≤ Z ⊔ H := sup_le_sup_right hCZ H
    have hZZ : Z ≤ Z ⊔ H := le_sup_left
    have hn : ((C ⊔ H).subgroupOf (Z ⊔ H)).Normal := by
      refine (Subgroup.normal_subgroupOf_iff_le_normalizer hle).2 fun g hg => ?_
      have hgC : g ∈ Subgroup.normalizer (C : Set G) := by
        refine sup_le hZC (fun h hh => ?_) hg
        refine Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.2 fun x hx => ?_)
        exact (Subgroup.mem_centralizer_iff.1 (hCZ hx) h hh).symm
      have hgH : g ∈ Subgroup.normalizer (H : Set G) := sup_le hZN hHN hg
      refine mem_normalizer_of_map_conj_eq ?_
      rw [Subgroup.map_sup, map_conj_eq_of_mem_normalizer hgC, map_conj_eq_of_mem_normalizer hgH]
    have h4 := Subgroup.relIndex_sup_right (Z.subgroupOf (Z ⊔ H)) ((C ⊔ H).subgroupOf (Z ⊔ H))
    have h5 : Z.subgroupOf (Z ⊔ H) ⊔ (C ⊔ H).subgroupOf (Z ⊔ H) = ⊤ := by
      rw [← Subgroup.subgroupOf_sup hZZ hle, Subgroup.subgroupOf_eq_top]
      exact sup_le_sup_left le_sup_right Z
    rw [h5, Subgroup.relIndex_top_right, Subgroup.relIndex_subgroupOf hZZ] at h4
    change (C ⊔ H).relIndex (Z ⊔ H) = _ at h4
    rw [h4]
    exact Subgroup.relIndex_dvd_of_le_left Z le_sup_left
  have h4 : (C ⊔ H).relIndex N = (C ⊔ H).relIndex (Z ⊔ H) * (Z ⊔ H).relIndex N :=
    (Subgroup.relIndex_mul_relIndex _ _ _ (sup_le_sup_right hCZ H) (sup_le hZN hHN)).symm
  have h5 : (C ⊔ H).relIndex N ≠ 0 := by
    rw [h4]
    exact mul_ne_zero (ne_zero_of_dvd_ne_zero hi h3) h1
  have h6 : (C ⊔ H).relIndex N ≤ b₂ * b₁ := by
    rw [h4]
    exact Nat.mul_le_mul ((Nat.le_of_dvd (Nat.pos_of_ne_zero hi) h3).trans h2) h1'
  -- The image of `C` in `WH` is connected, so it lies in the identity component.
  let q := QuotientGroup.mk' (H.subgroupOf N)
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have h7 : (C.subgroupOf N).map q ≤ Subgroup.connectedComponentOfOne (N ⧸ H.subgroupOf N) := by
    have hcon : IsPreconnected ((C.subgroupOf N).map q : Set (N ⧸ H.subgroupOf N)) := by
      have : ConnectedSpace C := isConnected_iff_connectedSpace.mp hCc
      have h8 : ((C.subgroupOf N).map q : Set (N ⧸ H.subgroupOf N)) =
          Set.range fun x : C => q (Subgroup.inclusion hCN x) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨⟨x, hx⟩, rfl⟩
        · rintro ⟨x, rfl⟩
          exact ⟨_, x.2, rfl⟩
      rw [h8]
      exact isPreconnected_range
        (QuotientGroup.continuous_mk.comp (continuous_inclusion hCN))
    exact hcon.subset_connectedComponent (one_mem _)
  have h8 : ((C.subgroupOf N).map q).index = (C ⊔ H).relIndex N := by
    rw [Subgroup.index_map, QuotientGroup.ker_mk', MonoidHom.range_eq_top.2 hq,
      Subgroup.index_top, mul_one, ← Subgroup.subgroupOf_sup hCN hHN]
    rfl
  have h9 := Subgroup.index_dvd_of_le h7
  rw [h8] at h9
  exact ⟨ne_zero_of_dvd_ne_zero h5 h9, (Nat.le_of_dvd (Nat.pos_of_ne_zero h5) h9).trans h6⟩

end Lie

end TopComb
