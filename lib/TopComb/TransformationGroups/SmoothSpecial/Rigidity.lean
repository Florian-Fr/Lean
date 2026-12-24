module

public import TopComb.TransformationGroups.SmoothSpecial.SelfEquivalences

/-!
# Linear and rigid transitive representations

Let `K` be a closed subgroup of a compact Lie group `G` and let `ρ : K → O(n)` be transitive on the
unit sphere. This file studies two conditions of linearity.

* `TopComb.HasLinearSphereConjugations ρ` is the condition of Bredon, *Introduction to Compact
  Transformation Groups*, Section VI.6, p. 326, for the representation `ρ`. If the slices of a
  special `G`-manifold `M` satisfy it (`TopComb.IsLinearSpecialManifold`), then `M` is comparable
  with itself (`TopComb.IsLinearSpecialManifold.hasComparableSlices`).
* `TopComb.IsRigidPair H`, for a subgroup `H` of `K`, compares two representations of `K` that are
  transitive on spheres with the isotropy group `H`: the resulting equivariant homeomorphism of the
  spheres is linear. It implies the first condition for the representations with this isotropy group
  (`TopComb.IsRigidPair.hasLinearSphereConjugations`). If the slices of the special `G`-manifold `M`
  satisfy it (`TopComb.IsRigidSpecialManifold`), then `M` is comparable with every special
  `G`-manifold that is equivalent to `M` over `X` (`TopComb.IsMapOver.hasComparableSlices`).
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Filter

open scoped ContDiff Manifold

namespace TopComb

/-! ### The isotropy groups near a singular orbit -/

section Isotropy

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [MulAction G N]
  {K : Subgroup G} {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [DistribMulAction K V] [DistribMulAction K V']
  {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {σ : V × E → M} {σ' : V' × E' → N}

/-- The isotropy group of `σ(v, y)` is the group `K_v`. -/
theorem IsProductSlice.mem_stabilizer_iff (hσ : IsProductSlice I IM K σ) (g : G) (v : V) (y : E) :
    g ∈ stabilizer G (σ (v, y)) ↔ ∃ k : K, (k : G) = g ∧ k • v = v := by
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    obtain ⟨k, hk, hv, -⟩ := hσ.snd_eq h
    exact ⟨k, hk, hv⟩
  · rintro ⟨k, rfl, hk⟩
    rw [← hσ.smul, hk]

theorem IsProductSlice.coe_mem_stabilizer_iff (hσ : IsProductSlice I IM K σ) (k : K) (v : V)
    (y : E) : (k : G) ∈ stabilizer G (σ (v, y)) ↔ k • v = v := by
  rw [hσ.mem_stabilizer_iff]
  exact ⟨fun ⟨k', h, h'⟩ ↦ Subtype.ext h ▸ h', fun h ↦ ⟨k, rfl, h⟩⟩

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space N] [ContinuousSMul G N]
  [FiniteDimensional ℝ V'] [SMulCommClass K ℝ V]
  [SMulCommClass K ℝ V'] [ContinuousSMul K V']

include I in
/-- **Common isotropy groups.** Let `h : M → N` be an injective equivariant map, and let `σ` and
`σ'` be slices for representations of the same group `K` on `V` and on `V'`, where the
representation on `V'` is transitive on the unit sphere, with `h(σ(0, 0)) = σ'(0, 0)`, such that `h`
maps no point `σ(v, y)`, `v ≠ 0`, into the orbit of a point `σ'(0, y')`. Then every isotropy group
`K_v`, `v ≠ 0`, of the first representation is the isotropy group of a unit vector of the second
one. -/
theorem IsProductSlice.exists_unit_vector (hσ : IsProductSlice I IM K σ)
    (hσ' : IsProductSlice I IN K σ')
    (ht : ∀ u w : V', ‖u‖ = 1 → ‖w‖ = 1 → ∃ k : K, k • u = w) {h : M → N} (hc : Continuous h)
    (hG : ∀ (g : G) p, h (g • p) = g • h p) (hinj : Injective h) (h0 : h (σ (0, 0)) = σ' (0, 0))
    (hne : ∀ (v : V) (y : E) (g : G) (y' : E'), h (σ (v, y)) = g • σ' (0, y') → v = 0) {v : V}
    (hv : v ≠ 0) : ∃ u : V', ‖u‖ = 1 ∧ ∀ k : K, k • v = v ↔ k • u = u := by
  obtain ⟨U, hU, s, hs, hsU, hsσ⟩ := hσ'.exists_section (0, 0)
  have hsc : ContinuousAt s (σ' (0, 0)) := hsU.continuousOn.continuousAt hU
  -- The points `h(σ(r v, 0)) = a σ'(w, y)` for `r → 0`.
  let p : ℝ → N := fun r ↦ h (σ (r • v, 0))
  have hp : Tendsto p (𝓝[>] 0) (𝓝 (σ' (0, 0))) := by
    have h1 : Continuous p := hc.comp (hσ.contMDiff.continuous.comp (by fun_prop))
    have h2 : Tendsto p (𝓝 0) (𝓝 (p 0)) := h1.tendsto 0
    have h3 : p 0 = σ' (0, 0) := by simp only [p, zero_smul, h0]
    rw [h3] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  let a : ℝ → G := fun r ↦ (s (p r)).1
  let w : ℝ → V' := fun r ↦ (s (p r)).2.1
  let y : ℝ → E' := fun r ↦ (s (p r)).2.2
  have ha : Tendsto a (𝓝[>] 0) (𝓝 1) := by
    have h1 := (hsc.tendsto.comp hp).fst_nhds
    rwa [hs] at h1
  have hgood : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ a r • σ' (w r, y r) = h (σ (r • v, 0)) ∧ w r ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, hp hU] with r hr hrU
    have h1 : a r • σ' (w r, y r) = h (σ (r • v, 0)) := hsσ _ hrU
    refine ⟨hr, h1, fun h2 ↦ ?_⟩
    rw [h2] at h1
    exact smul_ne_zero (ne_of_gt hr) hv (hne _ _ _ _ h1.symm)
  let u : ℝ → V' := fun r ↦ ‖w r‖⁻¹ • w r
  have hu : ∀ r, w r ≠ 0 → ‖u r‖ = 1 := fun r hr ↦ by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hr)]
  have hsv : ∀ (k : K) {c : ℝ}, c ≠ 0 → ∀ x : V, k • c • x = c • x ↔ k • x = x := fun k c hc x ↦ by
    rw [smul_comm, smul_right_injective V hc |>.eq_iff]
  have hsv' : ∀ (k : K) {c : ℝ}, c ≠ 0 → ∀ x : V', k • c • x = c • x ↔ k • x = x :=
    fun k c hc x ↦ by rw [smul_comm, smul_right_injective V' hc |>.eq_iff]
  have hst : ∀ q, stabilizer G (h q) = stabilizer G q := fun q ↦ by
    ext g
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← hG, hinj.eq_iff]
  -- A limit of the unit vectors.
  let l : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] (0 : ℝ))
  have hl : (l : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have hgl : ∀ᶠ r : ℝ in (l : Filter ℝ), 0 < r ∧ a r • σ' (w r, y r) = h (σ (r • v, 0)) ∧ w r ≠ 0 :=
    hl hgood
  obtain ⟨u₀, hu₀, hlu⟩ := (isCompact_sphere (0 : V') 1).ultrafilter_le_nhds (l.map u)
    (le_principal_iff.2 (show ∀ᶠ r in (l : Filter ℝ), u r ∈ Metric.sphere (0 : V') 1 from
      hgl.mono fun r hr ↦ mem_sphere_zero_iff_norm.2 (hu r hr.2.2)))
  have hlu' : Tendsto u l (𝓝 u₀) := hlu
  have hu₀1 : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.1 hu₀
  have hle : ∀ k : K, k • v = v → k • u₀ = u₀ := by
    intro k hk
    have h1 : ∀ᶠ r in (l : Filter ℝ), ∃ k' : K, (k' : G) = (a r)⁻¹ * k * a r ∧ k' • u r = u r := by
      filter_upwards [hgl] with r ⟨hr, hr1, hr2⟩
      have h2 : (k : G) • h (σ (r • v, 0)) = h (σ (r • v, 0)) := by
        rw [← hG, ← hσ.smul, (hsv k (ne_of_gt hr) v).2 hk]
      have h3 : ((a r)⁻¹ * k * a r) • σ' (w r, y r) = σ' (w r, y r) := by
        rw [mul_smul, mul_smul, hr1, h2, ← hr1, inv_smul_smul]
      obtain ⟨k', hk', hk'w, -⟩ := hσ'.snd_eq h3
      exact ⟨k', hk', (hsv' k' (inv_ne_zero (norm_ne_zero_iff.2 hr2)) _).2 hk'w⟩
    classical
    let c : ℝ → K := fun r ↦ if hr : ∃ k' : K, (k' : G) = (a r)⁻¹ * k * a r ∧ k' • u r = u r
      then hr.choose else 1
    have hc1 : ∀ᶠ r in (l : Filter ℝ), (c r : G) = (a r)⁻¹ * k * a r ∧ c r • u r = u r := by
      filter_upwards [h1] with r hr
      simp only [c, dite_eq_left hr]
      exact hr.choose_spec
    have hc2 : Tendsto c l (𝓝 k) := by
      rw [tendsto_subtype_rng]
      have h4 : Tendsto (fun r ↦ (a r)⁻¹ * k * a r) l (𝓝 ((1 : G)⁻¹ * k * 1)) :=
        (((ha.mono_left hl).inv).mul_const _).mul (ha.mono_left hl)
      rw [inv_one, one_mul, mul_one] at h4
      exact h4.congr' (hc1.mono fun r hr ↦ hr.1.symm)
    exact tendsto_nhds_unique ((hc2.smul hlu').congr' (hc1.mono fun r hr ↦ hr.2)) hlu'
  refine ⟨u₀, hu₀1, fun k ↦ ⟨hle k, fun hk ↦ ?_⟩⟩
  -- The two isotropy groups are conjugate in `G`, hence they agree.
  obtain ⟨r, hr, hr1, hr2⟩ := hgl.exists
  obtain ⟨k₁, hk₁⟩ := ht (u r) u₀ (hu r hr2) hu₀1
  have hS1 : stabilizer G (σ' (w r, y r)) = stabilizer G (σ' (u r, 0)) := by
    ext g
    rw [hσ'.mem_stabilizer_iff, hσ'.mem_stabilizer_iff]
    exact exists_congr fun k' ↦ and_congr_right fun _ ↦
      (hsv' k' (inv_ne_zero (norm_ne_zero_iff.2 hr2)) _).symm
  have hS2 : stabilizer G (σ (r • v, 0)) = stabilizer G (σ (v, 0)) := by
    ext g
    rw [hσ.mem_stabilizer_iff, hσ.mem_stabilizer_iff]
    exact exists_congr fun k' ↦ and_congr_right fun _ ↦ hsv k' (ne_of_gt hr) _
  have hconj : (stabilizer G (σ' (u₀, 0))).map (MulAut.conj (a r * (k₁ : G)⁻¹)).toMonoidHom =
      stabilizer G (σ (v, 0)) := by
    rw [← stabilizer_smul_eq_stabilizer_map_conj, mul_smul, ← hk₁, hσ'.smul, inv_smul_smul,
      stabilizer_smul_eq_stabilizer_map_conj, ← hS1, ← stabilizer_smul_eq_stabilizer_map_conj, hr1,
      hst, hS2]
  have hcl : IsClosed (stabilizer G (σ (v, 0)) : Set G) := by
    rw [← hst]
    exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
  have heq := eq_of_le_of_map_conj_eq hcl (fun g hg ↦ by
    obtain ⟨k', rfl, hk'⟩ := (hσ.mem_stabilizer_iff g v 0).1 hg
    exact (hσ'.coe_mem_stabilizer_iff k' u₀ 0).2 (hle k' hk')) hconj
  rw [← hσ.coe_mem_stabilizer_iff k v 0]
  have h5 := (hσ'.coe_mem_stabilizer_iff k u₀ 0).2 hk
  rwa [heq] at h5

end Isotropy

/-! ### Rigid representations -/

section Rigid

variable {K : Type*} [Group K] [TopologicalSpace K]

/-- **Rigid pairs.** Let `H` be a subgroup of `K`. Let `ρ : K → O(n)` and `ρ' : K → O(n')` be
representations that are transitive on the unit spheres, and let `v` and `v'` be unit vectors with
isotropy group `H`. Then the map `ρ(k) v ↦ ρ'(k) v'` of the unit spheres is linear. -/
def IsRigidPair (H : Subgroup K) : Prop :=
  ∀ (n n' : ℕ) (ρ : K →* Matrix.orthogonalGroup (Fin n) ℝ)
    (ρ' : K →* Matrix.orthogonalGroup (Fin n') ℝ), Continuous ρ → Continuous ρ' →
    IsSphereTransitive ρ → IsSphereTransitive ρ' →
    ∀ (v : EuclideanSpace ℝ (Fin n)) (v' : EuclideanSpace ℝ (Fin n')), ‖v‖ = 1 → ‖v'‖ = 1 →
      (∀ k, orthogonalOp ρ k v = v ↔ k ∈ H) → (∀ k, orthogonalOp ρ' k v' = v' ↔ k ∈ H) →
      ∃ T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n'),
        ∀ k, T (orthogonalOp ρ k v) = orthogonalOp ρ' k v'

omit [TopologicalSpace K] in
/-- A linear map `T` with `T(ρ(k) v) = ρ'(k) v'` on the unit sphere is an equivariant linear
isometry. -/
theorem IsSphereTransitive.exists_linearIsometryEquiv {n n' : ℕ}
    {ρ : K →* Matrix.orthogonalGroup (Fin n) ℝ} {ρ' : K →* Matrix.orthogonalGroup (Fin n') ℝ}
    (ht : IsSphereTransitive ρ) (ht' : IsSphereTransitive ρ') {v : EuclideanSpace ℝ (Fin n)}
    {v' : EuclideanSpace ℝ (Fin n')} (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n'))
    (hT : ∀ k, T (orthogonalOp ρ k v) = orthogonalOp ρ' k v') :
    ∃ Θ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n'), (∀ u, Θ u = T u) ∧
      ∀ k u, Θ (orthogonalOp ρ k u) = orthogonalOp ρ' k (Θ u) := by
  -- Every vector is a multiple of a vector `ρ(k) v`.
  have h1 : ∀ u : EuclideanSpace ℝ (Fin n), ∃ (c : ℝ) (k : K), u = c • orthogonalOp ρ k v := by
    intro u
    rcases eq_or_ne u 0 with rfl | hu
    · exact ⟨0, 1, (zero_smul _ _).symm⟩
    · obtain ⟨k, hk⟩ := ht v (‖u‖⁻¹ • u) hv (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)])
      exact ⟨‖u‖, k, by rw [hk, smul_inv_smul₀ (norm_ne_zero_iff.2 hu)]⟩
  have h2 : ∀ u, ‖T u‖ = ‖u‖ := by
    intro u
    obtain ⟨c, k, rfl⟩ := h1 u
    rw [map_smul, hT, norm_smul, norm_smul, norm_orthogonalOp_apply, norm_orthogonalOp_apply, hv,
      hv']
  let A : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n') := ⟨T, h2⟩
  have h3 : Surjective A := by
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨0, map_zero A⟩
    · obtain ⟨k, hk⟩ := ht' v' (‖w‖⁻¹ • w) hv' (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)])
      refine ⟨‖w‖ • orthogonalOp ρ k v, ?_⟩
      rw [map_smul]
      change ‖w‖ • T (orthogonalOp ρ k v) = w
      rw [hT, hk, smul_inv_smul₀ (norm_ne_zero_iff.2 hw)]
  refine ⟨LinearIsometryEquiv.ofSurjective A h3, fun u ↦ rfl, fun k u ↦ ?_⟩
  change T (orthogonalOp ρ k u) = orthogonalOp ρ' k (T u)
  obtain ⟨c, l, rfl⟩ := h1 u
  rw [map_smul, map_smul, map_smul, map_smul, hT, ← orthogonalOp_mul_apply, hT,
    orthogonalOp_mul_apply]

/-- The endomorphism `k ↦ s⁻¹ k s` of `K` for `s ∈ N(H) ∩ N(K)`. -/
def conjElementHom {G : Type*} [Group G] {H K : Subgroup G}
    (s : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G))) : K →* K :=
  MonoidHom.mk' (conjElement s) (conjElement_mul s)

/-- The representation `k ↦ ρ(s⁻¹ k s)` is transitive on the unit sphere if `ρ` is. -/
theorem IsSphereTransitive.comp_conjElementHom {G : Type*} [Group G] {H K : Subgroup G} {n : ℕ}
    {ρ : K →* Matrix.orthogonalGroup (Fin n) ℝ} (ht : IsSphereTransitive ρ)
    (s : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G))) :
    IsSphereTransitive (ρ.comp (conjElementHom s)) := by
  intro u w hu hw
  obtain ⟨k, hk⟩ := ht u w hu hw
  refine ⟨⟨_, (Subgroup.mem_normalizer_iff.1 (Subgroup.mem_inf.1 s.2).2 (k : G)).1 k.2⟩, ?_⟩
  rw [← hk]
  change orthogonalOp ρ (conjElement s _) u = _
  congr 2
  refine Subtype.ext ?_
  change (s : G)⁻¹ * ((s : G) * k * (s : G)⁻¹) * s = k
  group

/-- **The condition of p. 326 follows from the rigidity of `(K, H)`.** -/
theorem IsRigidPair.hasLinearSphereConjugations {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {K : Subgroup G} {H : Subgroup K}
    (hK : IsRigidPair H) {n : ℕ} {ρ : K →* Matrix.orthogonalGroup (Fin n) ℝ} (hρ : Continuous ρ)
    (ht : IsSphereTransitive ρ) {v₀ : EuclideanSpace ℝ (Fin n)} (hv₀ : ‖v₀‖ = 1)
    (hH : ∀ k, orthogonalOp ρ k v₀ = v₀ ↔ k ∈ H) : HasLinearSphereConjugations ρ := by
  let _ := orthogonalDistribMulAction ρ
  refine ⟨v₀, hv₀, fun s ↦ ?_⟩
  have hc : Continuous (conjElementHom s) := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hsH : ∀ k : K, k • v₀ = v₀ ↔ conjElement s k • v₀ = v₀ := by
    intro k
    have h1 : ∀ l : K, l • v₀ = v₀ ↔ (l : G) ∈ (stabilizer K v₀).map K.subtype := fun l ↦ by
      refine ⟨fun h ↦ ⟨l, h, rfl⟩, ?_⟩
      rintro ⟨l', hl', hll'⟩
      rwa [← Subtype.ext hll']
    rw [h1, h1, coe_conjElement]
    have h2 := Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ (Subgroup.mem_inf.1 s.2).1) (k : G)
    rwa [inv_inv] at h2
  obtain ⟨T, hT⟩ := hK n n ρ (ρ.comp (conjElementHom s)) hρ (hρ.comp hc) ht
    (ht.comp_conjElementHom s) v₀ v₀ hv₀ hv₀ hH fun k ↦ (hsH k).symm.trans (hH k)
  exact ⟨T, hT⟩

end Rigid

/-! ### Comparable manifolds -/

section Comparable

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [MulAction G N] [ContMDiffSMul I IN ∞ G N]
  {X : Type*} [TopologicalSpace X] {φ : M → X} {ψ : N → X} {m : ℕ}

omit [LieGroup I ∞ G] [ContMDiffSMul I IM ∞ G M] in
/-- A product slice composed with an equivariant linear isometry. -/
theorem IsProductSlice.comp_linearIsometryEquiv {K : Subgroup G} {V V' E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [DistribMulAction K V] [DistribMulAction K V']
    {σ : V' × E → M} (hσ : IsProductSlice I IM K σ) (Θ : V ≃ₗᵢ[ℝ] V')
    (hΘ : ∀ (k : K) (v : V), Θ (k • v) = k • Θ v) :
    IsProductSlice I IM K fun q : V × E ↦ σ (Θ q.1, q.2) where
  contMDiff := by
    have h1 : ContDiff ℝ ∞ fun q : V × E ↦ (Θ q.1, q.2) :=
      (Θ.contDiff.comp contDiff_fst).prodMk contDiff_snd
    exact hσ.contMDiff.comp h1.contMDiff
  smul k v y := by
    rw [hΘ, hσ.smul]
  inj := by
    rintro g ⟨v, y⟩ ⟨v', y'⟩ h
    obtain ⟨k, hk, hv, hy⟩ := hσ.snd_eq h
    exact ⟨k, hk, Prod.ext (Θ.injective (by rw [hΘ]; exact hv)) hy⟩
  exists_section := by
    rintro ⟨v, y⟩
    obtain ⟨U, hU, s, hs, hsU, hsσ⟩ := hσ.exists_section (Θ v, y)
    have h1 : ContDiff ℝ ∞ fun q : V' × E ↦ (Θ.symm q.1, q.2) :=
      (Θ.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd
    refine ⟨U, hU, fun p ↦ ((s p).1, (Θ.symm (s p).2.1, (s p).2.2)), ?_, ?_, fun p hp ↦ ?_⟩
    · beta_reduce
      rw [hs]
      exact Prod.ext rfl (Prod.ext (Θ.symm_apply_apply v) rfl)
    · exact (contMDiff_fst.comp_contMDiffOn hsU).prodMk
        (h1.contMDiff.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hsU))
    · rw [Θ.apply_symm_apply]
      exact hsσ p hp

variable [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless] [CompactSpace G] [T2Space M]
  [T2Space N]

variable (I G IM) in
/-- **Special singular points with the condition of p. 326** (Bredon, *Introduction to Compact
Transformation Groups*, Section VI.6). The point `x` is a special singular point as in
`TopComb.IsSpecialOrbitPoint`, with a representation `ρ : K → O(n)` for which `N(H) ∩ N(K)`,
`H = K_{v₀}`, acts linearly. -/
def IsLinearSpecialOrbitPoint (m : ℕ) (x : M) : Prop :=
  ∃ (n : ℕ) (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin n) ℝ) (hρ : Continuous ρ),
    0 < n ∧ IsSphereTransitive ρ ∧ HasLinearSphereConjugations ρ ∧
      letI := specialDistribMulAction ρ m
      ∃ φ : TwistedProduct (stabilizer G x)
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → M,
        IsSmoothTube I IM (isSmoothSubgroupAction_special I
          (isClosed_stabilizer_of_contMDiffSMul I IM x) ρ hρ m) φ ∧ φ (TwistedProduct.mk 1 0) = x

variable (I G IM M) in
/-- **Special `G`-manifolds with the condition of p. 326** (Bredon, *Introduction to Compact
Transformation Groups*, Section VI.6): every point is regular or a special singular point such that
`N(H) ∩ N(K)` acts linearly. -/
def IsLinearSpecialManifold (m : ℕ) : Prop :=
  ∀ x : M, IsRegularOrbitPoint I G EM m x ∨ IsLinearSpecialOrbitPoint I G IM m x

theorem IsLinearSpecialOrbitPoint.isSpecialOrbitPoint {x : M}
    (hx : IsLinearSpecialOrbitPoint I G IM m x) : IsSpecialOrbitPoint I G IM m x := by
  obtain ⟨n, ρ, hρ, hn, ht, -, h⟩ := hx
  exact ⟨n, ρ, hρ, hn, ht, h⟩

theorem IsLinearSpecialManifold.isSpecialManifold (hM : IsLinearSpecialManifold I G IM M m) :
    IsSpecialManifold I G IM M m :=
  fun x ↦ (hM x).imp id fun h ↦ h.isSpecialOrbitPoint

omit [TopologicalSpace X] in
/-- **A special `G`-manifold with the condition of p. 326 is comparable with itself.** -/
theorem IsLinearSpecialManifold.hasComparableSlices (hM : IsLinearSpecialManifold I G IM M m) :
    HasComparableSlices I G IM IM φ φ m := by
  intro x
  refine ⟨x, rfl, (hM x).imp (fun h ↦ ⟨h, h, rfl⟩) ?_⟩
  rintro ⟨n, ρ, hρ, hn, ht, hlin, τ, hτ, hτx⟩
  let _ := specialDistribMulAction ρ m
  let _ := orthogonalDistribMulAction ρ
  have h1 := hτ.isProductSlice fun k v y ↦ rfl
  exact ⟨n, ρ, hρ, hn, ht, hlin, ⟨_, h1, hτx⟩, ⟨_, h1, hτx⟩⟩

variable (I G IM) in
/-- **Special singular points with a rigid representation.** The point `x` is a special singular
point as in `TopComb.IsSpecialOrbitPoint`, with a representation `ρ : K → O(n)` and a unit vector
`v₀` such that the pair `(K, K_{v₀})` is rigid. -/
def IsRigidSpecialOrbitPoint (m : ℕ) (x : M) : Prop :=
  ∃ (n : ℕ) (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin n) ℝ) (hρ : Continuous ρ),
    0 < n ∧ IsSphereTransitive ρ ∧
      (∃ (v₀ : EuclideanSpace ℝ (Fin n)) (H : Subgroup (stabilizer G x)), ‖v₀‖ = 1 ∧
        (∀ k, orthogonalOp ρ k v₀ = v₀ ↔ k ∈ H) ∧ IsRigidPair H) ∧
      letI := specialDistribMulAction ρ m
      ∃ φ : TwistedProduct (stabilizer G x)
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → M,
        IsSmoothTube I IM (isSmoothSubgroupAction_special I
          (isClosed_stabilizer_of_contMDiffSMul I IM x) ρ hρ m) φ ∧ φ (TwistedProduct.mk 1 0) = x

variable (I G IM M) in
/-- **Special `G`-manifolds with rigid representations**: every point is regular or a special
singular point such that the pair of the singular and the principal isotropy group is rigid. -/
def IsRigidSpecialManifold (m : ℕ) : Prop :=
  ∀ x : M, IsRegularOrbitPoint I G EM m x ∨ IsRigidSpecialOrbitPoint I G IM m x

/-- A special singular point with a rigid representation satisfies the condition of p. 326. -/
theorem IsRigidSpecialOrbitPoint.isLinearSpecialOrbitPoint {x : M}
    (hx : IsRigidSpecialOrbitPoint I G IM m x) : IsLinearSpecialOrbitPoint I G IM m x := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨n, ρ, hρ, hn, ht, ⟨v₀, H, hv₀, hH, hr⟩, h⟩ := hx
  exact ⟨n, ρ, hρ, hn, ht, hr.hasLinearSphereConjugations hρ ht hv₀ hH, h⟩

theorem IsRigidSpecialManifold.isLinearSpecialManifold (hM : IsRigidSpecialManifold I G IM M m) :
    IsLinearSpecialManifold I G IM M m :=
  fun x ↦ (hM x).imp id fun h ↦ h.isLinearSpecialOrbitPoint

/-- The slice at a special singular point, for a group that is equal to the isotropy group. -/
theorem IsSpecialOrbitPoint.exists_isProductSlice_of_eq {x : M}
    (hx : IsSpecialOrbitPoint I G IM m x) {K : Subgroup G} (hK : stabilizer G x = K) :
    ∃ (n : ℕ) (ρ : K →* Matrix.orthogonalGroup (Fin n) ℝ),
      Continuous ρ ∧ 0 < n ∧ IsSphereTransitive ρ ∧
      letI := orthogonalDistribMulAction ρ
      ∃ σ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → M,
        IsProductSlice I IM K σ ∧ σ (0, 0) = x := by
  subst hK
  exact hx.exists_isProductSlice

variable [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M]
  [SecondCountableTopology M] [FiniteDimensional ℝ EN] [IN.Boundaryless] [IsManifold IN ∞ N]
  [SecondCountableTopology N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]

/-- **Equivalent special `G`-manifolds over `X` are comparable**, if the representations in the
slices of `M` are rigid. Here an injective equivariant map `h : M → N` over `X` is
sufficient. This is the place where the representations of `K` in slices of `M` and of `N` are
compared. -/
theorem IsMapOver.hasComparableSlices {h : M → N} (hh : IsMapOver G φ ψ h) (hinj : Injective h)
    (hM : IsRigidSpecialManifold I G IM M m) (hN : IsSpecialManifold I G IN N m)
    (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ) (hψ : IsSmoothOrbitMap G IN (𝓡∂ (m + 1)) ψ) :
    HasComparableSlices I G IM IN φ ψ m := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G N := ContMDiffSMul.continuousSMul (I := I) (I' := IN) ∞
  intro x
  have hst := hh.stabilizer_eq_of_injective hinj x
  refine ⟨h x, hh.comp_eq x, ?_⟩
  by_cases hb : (𝓡∂ (m + 1)).IsBoundaryPoint (φ x)
  · right
    have hx := (hM x).resolve_left fun hx ↦
      ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hx.isInteriorPoint hφ) hb
    have hx' : IsSpecialOrbitPoint I G IN m (h x) :=
      (hN.isBoundaryPoint_iff hψ (h x)).1 (by rw [hh.comp_eq]; exact hb)
    obtain ⟨n, ρ, hρ, hn, ht, ⟨v, H, hv, hH, hr⟩, τ, hτ, hτx⟩ := hx
    obtain ⟨σ, hσ, hσx⟩ : letI := orthogonalDistribMulAction ρ
        ∃ σ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → M,
          IsProductSlice I IM (stabilizer G x) σ ∧ σ (0, 0) = x :=
      letI := specialDistribMulAction ρ m
      letI := orthogonalDistribMulAction ρ
      ⟨_, hτ.isProductSlice fun k v y ↦ rfl, hτx⟩
    obtain ⟨n', ρ', hρ', hn', ht', σ', hσ', hσx'⟩ := hx'.exists_isProductSlice_of_eq hst
    obtain ⟨u, hu, huv⟩ : ∃ u : EuclideanSpace ℝ (Fin n'), ‖u‖ = 1 ∧
        ∀ k, orthogonalOp ρ k v = v ↔ orthogonalOp ρ' k u = u := by
      let _ := orthogonalDistribMulAction ρ
      let _ := orthogonalDistribMulAction ρ'
      have := smulCommClass_orthogonalDistribMulAction ρ
      have := smulCommClass_orthogonalDistribMulAction ρ'
      have := continuousSMul_orthogonalMulAction ρ' hρ'
      refine hσ.exists_unit_vector hσ' ht' hh.continuous hh.map_smul hinj (by rw [hσx, hσx'])
        (fun w y g y' hw ↦ ?_) (v := v) (fun h0 ↦ by simp [h0] at hv)
      refine (hσ.isBoundaryPoint_iff hn ht hφ w y).1 ?_
      rw [← hh.comp_eq, hw, hψ.map_smul]
      exact (hσ'.isBoundaryPoint_iff hn' ht' hψ 0 y').2 rfl
    obtain ⟨T, hT⟩ := hr n n' ρ ρ' hρ hρ' ht ht' v u hv hu hH fun k ↦ (huv k).symm.trans (hH k)
    obtain ⟨Θ, -, hΘ⟩ := ht.exists_linearIsometryEquiv ht' hv hu T hT
    have hnn : n = n' := by simpa using Θ.toLinearEquiv.finrank_eq
    let _ := orthogonalDistribMulAction ρ
    let _ := orthogonalDistribMulAction ρ'
    exact ⟨n, ρ, hρ, hn, ht, hr.hasLinearSphereConjugations hρ ht hv hH, ⟨σ, hσ, hσx⟩, _,
      hσ'.comp_linearIsometryEquiv Θ hΘ, by rw [map_zero, hσx']⟩
  · left
    have hx := (hM x).resolve_right fun hx ↦
      hb (hx.isLinearSpecialOrbitPoint.isSpecialOrbitPoint.isBoundaryPoint hφ)
    have hx' := (hN (h x)).resolve_right fun hx ↦ hb (by
      rw [← hh.comp_eq]
      exact hx.isBoundaryPoint hψ)
    exact ⟨hx, hx', hst⟩

variable [T2Space X]

/-- **Topologically equivalent special `G`-manifolds over `X` are smoothly equivalent** (Bredon,
*Introduction to Compact Transformation Groups*, Theorem VI.6.3 (p. 331), uniqueness). If the slices
of `M` are rigid, every equivalence `h : M → N` over `X` is isotopic over `X` to a smooth
equivalence. -/
theorem IsRigidSpecialManifold.exists_isDiffeoOver (hM : IsRigidSpecialManifold I G IM M m)
    (hN : IsSpecialManifold I G IN N m) (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ)
    (hψ : IsSmoothOrbitMap G IN (𝓡∂ (m + 1)) ψ) {h : M → N} (hh : IsHomeoOver G φ ψ h) :
    ∃ h' : M → N, IsDiffeoOver G IM IN φ ψ h' ∧ IsIsotopicOver G φ ψ h' h := by
  obtain ⟨k, -, hk, -⟩ := hh.exists_inverse
  exact (hh.toIsMapOver.hasComparableSlices hk.injective hM hN hφ hψ).exists_isDiffeoOver hφ hψ hh

omit [FiniteDimensional ℝ EN] [IN.Boundaryless] in
/-- **Smooth and topological self-equivalences** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem VI.6.4 (p. 332)). For a special `G`-manifold `M` over `X` with the condition of
p. 326, the forgetful map `π₀Diffeo_X^G(M) → π₀Homeo_X^G(M)` is bijective. -/
theorem IsLinearSpecialManifold.bijective_forgetSmooth (hM : IsLinearSpecialManifold I G IM M m)
    (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ) : Bijective (forgetSmooth G IM φ) :=
  hM.hasComparableSlices.bijective_forgetSmooth hφ

end Comparable

end TopComb
