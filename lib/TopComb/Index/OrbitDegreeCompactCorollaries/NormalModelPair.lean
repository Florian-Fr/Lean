module

public import TopComb.Index.OrbitDegreeCompact.NormalModelCompact
public import TopComb.Index.OrbitDegreeCorollaries.ChainModels
public import TopComb.Index.OrbitDegreeCompactCorollaries.IsotropyCongruence

/-!
# Normal models for a pair of subgroups of a compact Lie group

Let `K ⊆ L` be closed subgroups of a compact Lie group, with `K` normal in `L`, and consider a
linear chart for `L`. The map of the normal directions for `L` can be composed of an equivariant map
which depends on the directions fixed by `K` only, and of a map of the normal directions for `K`.
This gives normal models for `L` and `K` whose coefficients satisfy `α(L, H) = α(L, K) α(K, H)`, as
in Corollary 3.9 of Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*
(pp. 52 and 74). For finite groups see
`TopComb.OrbitDegree.LinearTube.IsTube.exists_normalModel_chain`.

* `TopComb.OrbitDegreeCompact.exists_equivariant_map_of_finrank_le_compact`: equivariant maps
  between invariant subspaces of representations;
* `TopComb.OrbitDegreeCompact.exists_stabilizer_iff_of_finite`: the isotropy groups of the vectors
  of a linear chart;
* `TopComb.OrbitDegreeCompact.exists_isNormalMap_add_compact`: the step from `P` to `K`;
* `TopComb.OrbitDegreeCompact.exists_normalModel_pair`: the two normal models.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric Module TauCeti MulAction TopologicalSpace

namespace TopComb.OrbitDegreeCompact

open OrbitDegree EquivHopf

section Representations

variable {Q : Type*} [Group Q] [TopologicalSpace Q] [CompactSpace Q] {E V : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- **Equivariant maps between invariant subspaces.** Let `W ⊆ E` and `U ⊆ V` be invariant subspaces
of two orthogonal representations of a compact Lie group, and let `dim (W ∩ E^L) ≤ dim (U ∩ V^L)`
for the isotropy groups `L` of the nonzero vectors of `W`. There is an equivariant map from `E` to
`U` which depends on the component in `W` only, and which vanishes only if this component is
zero. -/
theorem exists_equivariant_map_of_finrank_le_compact
    (hQ : TopologicalGroup.IsFiniteDimRealLieGroup Q) (θ : Q →* (E ≃ₗᵢ[ℝ] E))
    (η : Q →* (V ≃ₗᵢ[ℝ] V)) (hθ : Continuous fun p : Q × E => θ p.1 p.2)
    (hη : Continuous fun p : Q × V => η p.1 p.2)
    {W : Submodule ℝ E} (hW : ∀ g, ∀ v ∈ W, θ g v ∈ W) {U : Submodule ℝ V}
    (hU : ∀ g, ∀ v ∈ U, η g v ∈ U)
    (h : ∀ t ∈ W, t ≠ 0 → ∀ L : Subgroup Q, (∀ g, g ∈ L ↔ θ g t = t) →
      finrank ℝ ↥(W ⊓ fixedVec θ L) ≤ finrank ℝ ↥(U ⊓ fixedVec η L)) :
    ∃ c : C(E, V), (∀ g t, c (θ g t) = η g (c t)) ∧ (∀ t, c t ∈ U) ∧
      (∀ t u, u ∈ Wᗮ → c (t + u) = c t) ∧ ∀ t, c t = 0 → t ∈ Wᗮ := by
  let θ' := restrictInvariant θ W hW
  let η' := restrictInvariant η U hU
  obtain ⟨F, hF⟩ := exists_sphere_map_of_isotropy hQ θ' η' (Continuous.subtype_mk (hθ.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _)
    (Continuous.subtype_mk (hη.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))) _) fun t ht L hL => by
    rw [finrank_fixedVec_restrictInvariant, finrank_fixedVec_restrictInvariant]
    exact h t t.2 (fun h => ht (Subtype.ext h)) L fun k => (hL k).trans Subtype.ext_iff
  have hcone (k : Q) (x : W) : normalCone F (θ' k x) = η' k (normalCone F x) := by
    by_cases hx : x = 0
    · rw [hx, map_zero, normalCone_zero, map_zero]
    · let z : sphere (0 : W) 1 := ⟨NormedSpace.normalize x,
        mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hx)⟩
      let z' : sphere (0 : W) 1 := ⟨θ' k z, by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp z.2⟩
      have hxz : x = ‖x‖ • (z : W) := (NormedSpace.norm_smul_normalize x).symm
      have hxz' : θ' k x = ‖x‖ • (z' : W) := by
        conv_lhs => rw [hxz, map_smul]
      rw [hxz', normalCone_smul_coe F (norm_nonneg _)]
      conv_rhs => rw [hxz, normalCone_smul_coe F (norm_nonneg _), map_smul]
      exact congrArg _ (hF k z z' rfl)
  let p : E →L[ℝ] W := W.orthogonalProjectionOnto
  have hp (t : E) : p t = 0 ↔ t ∈ Wᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff
  refine ⟨⟨fun t => (normalCone F (p t) : V), by fun_prop⟩, fun g t => ?_,
    fun t => (normalCone F (p t)).2, fun t u hu => ?_, fun t ht => ?_⟩
  · have h₁ : p (θ g t) = θ' g (p t) := Subtype.ext (starProjection_invariant θ W hW g t)
    change (normalCone F (p (θ g t)) : V) = _
    rw [h₁, hcone]
    rfl
  · change (normalCone F (p (t + u)) : V) = normalCone F (p t)
    rw [map_add, (hp u).mpr hu, add_zero]
  · exact (hp t).mp ((normalCone_eq_zero_iff F _).mp (Subtype.ext ht))

end Representations

section Step

variable {G : Type*} [Group G] [TopologicalSpace G] {M T V : Type} [TopologicalSpace M]
  [MulAction G M] [ContinuousSMul G M] [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [FiniteDimensional ℝ T] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {L : Subgroup G} [CompactSpace L] {a : M} {τ : LinearTube M T L a} {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

/-- **The step from `P` to `K`.** Let `P ⊆ K` be normal subgroups of the compact Lie group `L`, and
let `dim T^J - dim T^{JK} ≤ dim V^J - dim V^{JK}` for the isotropy groups `J` of vectors of `T`
which contain `P` but not `K`. The sum of a map of the normal directions for `P` and of an
equivariant map which depends on the component in `T^P` only is a map of the normal directions for
`K`. -/
theorem exists_isNormalMap_add_compact (hL : TopologicalGroup.IsFiniteDimRealLieGroup L)
    (hρ : Continuous fun p : G × V => ρ p.1 p.2) {P K : Subgroup L} [P.Normal] [K.Normal]
    (hPK : P ≤ K) (h : ∀ (t : T) (J : Subgroup L), (∀ l, l ∈ J ↔ τ.rep l t = t) → P ≤ J → ¬ K ≤ J →
      finrank ℝ (fixedVec τ.rep J) + finrank ℝ (fixedVec (ρ.comp L.subtype) (J ⊔ K)) ≤
        finrank ℝ (fixedVec (ρ.comp L.subtype) J) + finrank ℝ (fixedVec τ.rep (J ⊔ K)))
    {c : C(T, V)} (hc : τ.IsNormalMap ρ P c) :
    ∃ c' : C(T, V), τ.IsNormalMap ρ K c' ∧
      ∀ t, c' t = c' ((fixedVec τ.rep P).starProjection t) + c t := by
  let η : L →* (V ≃ₗᵢ[ℝ] V) := ρ.comp L.subtype
  let W : Submodule ℝ T := fixedVec τ.rep P ⊓ (fixedVec τ.rep K)ᗮ
  let U : Submodule ℝ V := fixedVec η P ⊓ (fixedVec η K)ᗮ
  obtain ⟨b, hb, hbU, hbadd, hb0⟩ := exists_equivariant_map_of_finrank_le_compact hL τ.rep η
    (continuous_rep τ) (hρ.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)) (W := W) (U := U) (fun g _ hv => ⟨rep_mem_fixedVec_of_normal _ g hv.1,
      rep_mem_orthogonal_of_normal _ g hv.2⟩) (fun g _ hv => ⟨rep_mem_fixedVec_of_normal _ g hv.1,
        rep_mem_orthogonal_of_normal _ g hv.2⟩) fun t ht ht0 J hJ => by
      have hPJ : P ≤ J := fun g hg => (hJ g).mpr (ht.1 g hg)
      have hKJ : ¬ K ≤ J := fun hKJ => ht0 (Submodule.disjoint_def.mp
        (Submodule.orthogonal_disjoint _) t (fun g hg => (hJ g).mp (hKJ hg)) ht.2)
      have h₁ : W ⊓ fixedVec τ.rep J = fixedVec τ.rep J ⊓ (fixedVec τ.rep K)ᗮ := by
        have := fixedVec_anti τ.rep hPJ
        ext v
        exact ⟨fun hv => ⟨hv.2, hv.1.2⟩, fun hv => ⟨⟨this hv.1, hv.2⟩, hv.1⟩⟩
      have h₂ : U ⊓ fixedVec η J = fixedVec η J ⊓ (fixedVec η K)ᗮ := by
        have := fixedVec_anti η hPJ
        ext v
        exact ⟨fun hv => ⟨hv.2, hv.1.2⟩, fun hv => ⟨⟨this hv.1, hv.2⟩, hv.1⟩⟩
      rw [h₁, h₂]
      have h₃ := finrank_fixedVec_inf_orthogonal τ.rep (J := J) (K := K)
      have h₄ := finrank_fixedVec_inf_orthogonal η (J := J) (K := K)
      have h₅ := h t J hJ hPJ hKJ
      change _ + finrank ℝ (fixedVec η (J ⊔ K)) ≤ finrank ℝ (fixedVec η J) + _ at h₅
      omega
  have hT : fixedVec τ.rep K ≤ fixedVec τ.rep P := fixedVec_anti _ hPK
  have hV : fixedVec η K ≤ fixedVec η P := fixedVec_anti _ hPK
  have hbP (t : T) (ht : t ∈ (fixedVec τ.rep P)ᗮ) (s : T) : b (s + t) = b s :=
    hbadd s t (Submodule.orthogonal_le inf_le_left ht)
  have hbK (s u : T) (hu : u ∈ fixedVec τ.rep K) : b (s + u) = b s :=
    hbadd s u (Submodule.orthogonal_le inf_le_right (Submodule.le_orthogonal_orthogonal _ hu))
  refine ⟨b + c, ⟨fun l t => ?_, fun t => ?_, fun t u hu => ?_, fun t ht => ?_⟩, fun t => ?_⟩
  · change b _ + c _ = ρ l (b t + c t)
    rw [hb, hc.equivariant, map_add]
    rfl
  · exact add_mem (hbU t).2 (Submodule.orthogonal_le hV (hc.mem t))
  · change b _ + c _ = b t + c t
    rw [hbK t u hu, hc.add t u (hT hu)]
  · have h₁ : b t = -c t := eq_neg_of_add_eq_zero_left ht
    have h₂ : b t = 0 := Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint (fixedVec η P)) _
      (hbU t).1 (h₁ ▸ Submodule.neg_mem _ (hc.mem t))
    have h₃ : t ∈ fixedVec τ.rep P := hc.mem_of_eq_zero t (by rwa [h₂, zero_eq_neg] at h₁)
    have h₄ : t - (fixedVec τ.rep K).starProjection t ∈ W :=
      ⟨sub_mem h₃ (hT (Submodule.starProjection_apply_mem _ t)),
        (fixedVec τ.rep K).sub_starProjection_mem_orthogonal t⟩
    have h₅ : t - (fixedVec τ.rep K).starProjection t = 0 := by
      have h₆ : t - (fixedVec τ.rep K).starProjection t ∈ Wᗮ :=
        sub_mem (hb0 t h₂) (Submodule.orthogonal_le inf_le_right
          (Submodule.le_orthogonal_orthogonal _ (Submodule.starProjection_apply_mem _ t)))
      exact Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint W) _ h₄ h₆
    rw [sub_eq_zero.mp h₅]
    exact Submodule.starProjection_apply_mem _ t
  · change b t + c t = b _ + c _ + c t
    rw [hc.apply_eq_zero (Submodule.starProjection_apply_mem _ t), add_zero]
    congr 1
    have h₁ := hbP _ ((fixedVec τ.rep P).sub_starProjection_mem_orthogonal t)
      ((fixedVec τ.rep P).starProjection t)
    rwa [add_sub_cancel] at h₁

end Step

section Pair

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {M T V : Type} [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K L : Subgroup G} {a : M} {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

omit [CompactSpace G] in
/-- **Isotropy groups of vectors and of points.** Suppose that `M` has only finitely many isotropy
groups. The isotropy group in `L` of each vector of a linear chart at a point with isotropy group
`L` is the isotropy group of a point of `M`. -/
theorem exists_stabilizer_iff_of_finite [T2Space M]
    (hf : (stabilizer G '' (fixedSubMulAction (⊥ : Subgroup G) M : Set M)).Finite)
    (ha : stabilizer G a = L) (τ : LinearTube M T L a) (t : T) :
    ∃ x : M, ∀ g, g ∈ stabilizer G x ↔ ∃ hg : g ∈ L, τ.rep ⟨g, hg⟩ t = t := by
  have hbot (y : M) : y ∈ fixedSubMulAction (⊥ : Subgroup G) M := fun g hg => by
    rw [Subgroup.mem_bot.mp hg, one_smul]
  have h₁ : Tendsto (fun l : ℝ => τ.e (l • t)) (𝓝 0) (𝓝 a) := by
    have h : Continuous fun l : ℝ => τ.e (l • t) := by fun_prop
    have h₂ := h.tendsto 0
    rwa [zero_smul, τ.apply_zero] at h₂
  obtain ⟨l, hl, hl₀⟩ := (((h₁.eventually (eventually_stabilizer_le hf a)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  have hle := hl (hbot _)
  rw [ha] at hle
  have hmem {g : G} (hg : g ∈ L) :
      g ∈ stabilizer G (τ.e (l • t)) ↔ τ.rep ⟨g, hg⟩ t = t := by
    rw [mem_stabilizer_iff, ← τ.apply_smul ⟨g, hg⟩, τ.isOpenEmbedding.injective.eq_iff, map_smul]
    exact (smul_right_injective T (show l ≠ 0 from hl₀)).eq_iff
  exact ⟨τ.e (l • t), fun g => ⟨fun hg => ⟨hle hg, (hmem (hle hg)).mp hg⟩,
    fun ⟨hg, h⟩ => (hmem hg).mpr h⟩⟩

include hG

/-- **Normal models for a pair of subgroups.** Let `K ⊆ L` be closed subgroups of a compact Lie
group, with `K` normal in `L`, let the dimensions of the fixed spaces of `K` and of `L` in a linear
chart for `L` be one less than those in `V`, and let `dim T^J + 1 ≤ dim V^J`
for the isotropy groups `J` in `L` of the vectors of the chart, and `dim V^{JK} ≤ dim T^{JK} + 1` if
`J` does not contain `K`. There are normal models
`D` for `L` and `D'` for `K` such that `α(K, K) α(L, H) = α(K, H) α(L, K)` for all subgroups `H` of
`K`. -/
theorem exists_normalModel_pair [T2Space M] [CompactSpace M]
    (hρ : Continuous fun p : G × V => ρ p.1 p.2) (hLc : IsClosed (L : Set G)) (hKL : K ≤ L)
    (hn : (K.subgroupOf L).Normal) (τ : LinearTube M T L a)
    (hK : finrank ℝ (τ.restrict hKL).fix + 1 = finrank ℝ (fixedVec ρ K))
    (hL : finrank ℝ (τ.restrict (le_refl L)).fix + 1 = finrank ℝ (fixedVec ρ L))
    (h : ∀ (t : T) (J : Subgroup G),
      (∀ g, g ∈ J ↔ ∃ hg : g ∈ L, τ.rep ⟨g, hg⟩ t = t) →
        finrank ℝ (τ.fixAt J 1) + 1 ≤ finrank ℝ (fixedVec ρ J) ∧ (¬ K ≤ J →
          finrank ℝ (fixedVec ρ (J ⊔ K)) ≤ finrank ℝ (τ.fixAt (J ⊔ K) 1) + 1)) :
    ∃ (D : NormalModel (τ.restrict (le_refl L)) ρ) (D' : NormalModel (τ.restrict hKL) ρ),
      ∀ (H : Subgroup G) (r : FixedRow ρ M H) (r' : FixedRow ρ M K)
        (h₁ : ∀ g ∈ K, (1 : G)⁻¹ * g * 1 ∈ K) (h₂ : ∀ g ∈ K, (1 : G)⁻¹ * g * 1 ∈ L)
        (h₃ : ∀ g ∈ H, (1 : G)⁻¹ * g * 1 ∈ K) (h₄ : ∀ g ∈ H, (1 : G)⁻¹ * g * 1 ∈ L),
        r'.coeff D' h₁ * r.coeff D h₄ = r.coeff D' h₃ * r'.coeff D h₂ := by
  have := hG.isTopologicalGroup
  have : CompactSpace L := isCompact_iff_compactSpace.mp hLc.isCompact
  have hLL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG L hLc
  have hLn : (L.subgroupOf L).Normal := by
    rw [Subgroup.subgroupOf_self]
    infer_instance
  have hT (N : Subgroup G) : fixedVec τ.rep (N.subgroupOf L) = τ.fixAt N 1 := by
    ext v
    refine forall_congr' fun l => ?_
    have : l ∈ N.subgroupOf L ↔ (1 : G) * l * 1⁻¹ ∈ N := by simp [Subgroup.mem_subgroupOf]
    exact imp_congr this Iff.rfl
  have hV {N : Subgroup G} (hN : N ≤ L) :
      fixedVec (ρ.comp L.subtype) (N.subgroupOf L) = fixedVec ρ N := Submodule.ext fun v =>
    ⟨fun h g hg => h ⟨g, hN hg⟩ hg, fun h l hl => h l hl⟩
  have hmem (J : Subgroup L) (t : T) (hJ : ∀ l, l ∈ J ↔ τ.rep l t = t) (g : G) :
      g ∈ J.map L.subtype ↔ ∃ hg : g ∈ L, τ.rep ⟨g, hg⟩ t = t := by
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l.2, (hJ l).mp hl⟩
    · rintro ⟨hg, h₁⟩
      exact ⟨⟨g, hg⟩, (hJ _).mpr h₁, rfl⟩
  -- the inequality of the dimensions for a subgroup `N` of `L`
  have hstep {N : Subgroup G} (hNL : N ≤ L) (t : T) (J : Subgroup L)
      (hJ : ∀ l, l ∈ J ↔ τ.rep l t = t)
      (hN : finrank ℝ (fixedVec ρ (J.map L.subtype ⊔ N)) ≤
        finrank ℝ (τ.fixAt (J.map L.subtype ⊔ N) 1) + 1) :
      finrank ℝ (fixedVec τ.rep J) + finrank ℝ (fixedVec (ρ.comp L.subtype) (J ⊔ N.subgroupOf L)) ≤
        finrank ℝ (fixedVec (ρ.comp L.subtype) J) +
          finrank ℝ (fixedVec τ.rep (J ⊔ N.subgroupOf L)) := by
    have hJL : J.map L.subtype ≤ L := Subgroup.map_subtype_le J
    have hJJ : (J.map L.subtype).subgroupOf L = J :=
      Subgroup.comap_map_eq_self_of_injective L.subtype_injective J
    have h₁ := (h t (J.map L.subtype) (hmem J t hJ)).1
    have hsup : J ⊔ N.subgroupOf L = (J.map L.subtype ⊔ N).subgroupOf L := by
      rw [Subgroup.subgroupOf_sup hJL hNL, hJJ]
    have h₂ : fixedVec τ.rep J = τ.fixAt (J.map L.subtype) 1 := by rw [← hT, hJJ]
    have h₃ : fixedVec (ρ.comp L.subtype) J = fixedVec ρ (J.map L.subtype) := by
      rw [← hV hJL, hJJ]
    rw [hsup, hT, hV (sup_le hJL hNL), h₂, h₃]
    omega
  -- the two steps
  obtain ⟨c, hc, -⟩ := exists_isNormalMap_add_compact hLL hρ (P := ⊥) (K := K.subgroupOf L) bot_le
    (fun t J hJ _ hKJ => hstep hKL t J hJ
      ((h t (J.map L.subtype) (hmem J t hJ)).2 fun h₁ => hKJ fun l hl => by
        obtain ⟨l', hl', h₂⟩ := h₁ hl
        exact Subtype.ext h₂ ▸ hl')) (τ.isNormalMap_bot ρ)
  obtain ⟨c', hc', hcc⟩ := exists_isNormalMap_add_compact hLL hρ (P := K.subgroupOf L)
    (K := L.subgroupOf L)
    (Subgroup.comap_mono hKL) (fun t J hJ _ _ => hstep le_rfl t J hJ (by
      rw [sup_eq_right.mpr (Subgroup.map_subtype_le J), fixAt_one_eq_fix_restrict τ le_rfl]
      exact hL.ge)) hc
  refine ⟨hc'.model le_rfl hL, hc.model hKL hK, fun H r r' h₁ h₂ h₃ h₄ => ?_⟩
  refine r.coeff_mul_coeff_eq (τ := τ.restrict (le_refl L)) hKL r' (hc'.model le_rfl hL)
    (hc.model hKL hK) (fun t => ?_) h₁ h₂ h₃ h₄
  refine (hcc t).trans ?_
  have h₇ : fixedVec τ.rep (K.subgroupOf L) = (τ.restrict hKL).fix := by
    rw [hT, fixAt_one_eq_fix_restrict τ hKL]
  rw [h₇]
  rfl

end Pair

end TopComb.OrbitDegreeCompact
