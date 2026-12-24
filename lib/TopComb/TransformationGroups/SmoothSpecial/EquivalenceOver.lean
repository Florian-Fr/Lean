module

public import TopComb.TransformationGroups.SmoothSpecial.ComparableSlices
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Equivariant diffeomorphisms over the orbit space

Let `φ : M → X` and `ψ : N → X` be orbit maps, and let `h : M → N` be an equivariant map over `X`.

* `TopComb.IsMapOver.bijective`: if `h` preserves the isotropy groups, it is bijective, and by
  `TopComb.IsMapOver.continuous_leftInverse` it is a homeomorphism;
* `TopComb.IsMapOver.stabilizer_eq`: if there is an injective equivariant map over `X`, then all
  equivariant maps over `X` preserve the isotropy groups;
* `TopComb.HasComparableSlices.contMDiffOn_leftInverse`: for comparable special `G`-manifolds the
  inverse of a smooth equivariant homeomorphism over `X` is smooth.

These facts are used for the classification of special `G`-manifolds in Section VI.6 of
G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Filter

open scoped ContDiff Manifold

namespace TopComb

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X]
  {M : Type*} [TopologicalSpace M] [MulAction G M]
  {N : Type*} [TopologicalSpace N] [MulAction G N]
  {φ : M → X} {ψ : N → X} {h h' : M → N}

/-- An equivariant map over `X` that preserves the isotropy groups is bijective. -/
theorem IsMapOver.bijective (hh : IsMapOver G φ ψ h) (hφ : IsOrbitMap G φ) (hψ : IsOrbitMap G ψ)
    (hst : ∀ p, stabilizer G (h p) = stabilizer G p) : Bijective h := by
  refine ⟨fun p q hpq ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := hφ.exists_smul_eq (x := p) (y := q) (by
      rw [← hh.comp_eq, ← hh.comp_eq q, hpq])
    rw [hh.map_smul] at hpq
    have h1 : g ∈ stabilizer G q := by
      rw [← hst]
      exact hpq
    exact h1
  · obtain ⟨p, hp⟩ := hφ.surjective (ψ n)
    obtain ⟨g, hg⟩ := hψ.exists_smul_eq (x := n) (y := h p) (by rw [hh.comp_eq, hp])
    exact ⟨g • p, by rw [hh.map_smul, hg]⟩

omit [TopologicalSpace X] in
/-- Injective equivariant maps preserve the isotropy groups. -/
theorem IsMapOver.stabilizer_eq_of_injective (hh : IsMapOver G φ ψ h) (hinj : Injective h) (p : M) :
    stabilizer G (h p) = stabilizer G p := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hh.map_smul, hinj.eq_iff]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- If there is an injective equivariant map over `X`, then all equivariant maps over `X` preserve
the isotropy groups, for the actions of a compact group. -/
theorem IsMapOver.stabilizer_eq [T2Space M] [ContinuousSMul G M] (hh : IsMapOver G φ ψ h)
    (hinj : Injective h) (hψ : IsOrbitMap G ψ)
    (hh' : IsMapOver G φ ψ h') (p : M) : stabilizer G (h' p) = stabilizer G p := by
  have hst := hh.stabilizer_eq_of_injective hinj p
  obtain ⟨g, hg⟩ := hψ.exists_smul_eq (x := h' p) (y := h p) (by rw [hh.comp_eq, hh'.comp_eq])
  have hle : stabilizer G p ≤ stabilizer G (h' p) := fun a ha ↦ by
    rw [mem_stabilizer_iff, ← hh'.map_smul, mem_stabilizer_iff.1 ha]
  have h1 : (stabilizer G (h' p)).map (MulAut.conj g⁻¹).toMonoidHom = stabilizer G p := by
    rw [← hst, ← hg, stabilizer_smul_eq_stabilizer_map_conj]
    ext a
    simp [Subgroup.mem_map, mul_assoc]
  exact eq_of_le_of_map_conj_eq
    (isClosed_eq (continuous_id.smul continuous_const) continuous_const) hle h1

omit [IsTopologicalGroup G] in
/-- **Equivariant bijections over the orbit space are homeomorphisms.** -/
theorem IsMapOver.continuous_leftInverse [LocallyCompactSpace M] [T2Space N] [ContinuousSMul G M]
    (hh : IsMapOver G φ ψ h) (hφ : IsOrbitMap G φ) (hψ : IsOrbitMap G ψ) {k : N → M}
    (hkh : ∀ p, k (h p) = p) (hhk : ∀ n, h (k n) = n) : Continuous k := by
  refine continuous_iff_ultrafilter.2 fun n l hl ↦ ?_
  have hφk : ∀ n, φ (k n) = ψ n := fun n ↦ by rw [← hh.comp_eq, hhk]
  obtain ⟨A, hA, hAn⟩ := exists_compact_mem_nhds (k n)
  have hGA : IsCompact ((fun z : G × M ↦ z.1 • z.2) '' (univ ×ˢ A)) :=
    (isCompact_univ.prod hA).image continuous_smul
  have h1 : ∀ᶠ n' in (l : Filter N), k n' ∈ (fun z : G × M ↦ z.1 • z.2) '' (univ ×ˢ A) := by
    have h2 : φ '' A ∈ 𝓝 (ψ n) := by
      rw [← hφk]
      exact hφ.isOpenQuotientMap.isOpenMap.image_mem_nhds hAn
    filter_upwards [hl (hψ.continuous.continuousAt h2)] with n' hn'
    obtain ⟨p, hp, hpn⟩ := hn'
    obtain ⟨g, hg⟩ := hφ.exists_smul_eq (x := k n') (y := p) (by rw [hφk, hpn])
    exact ⟨(g, p), ⟨mem_univ _, hp⟩, hg⟩
  obtain ⟨p, -, hp⟩ := hGA.ultrafilter_le_nhds (l.map k) (le_principal_iff.2 h1)
  have hp' : Tendsto k l (𝓝 p) := hp
  have h3 : h p = n := by
    refine tendsto_nhds_unique (((hh.continuous.tendsto p).comp hp').congr fun n' ↦ hhk n') hl
  rwa [← hkh p, h3] at hp'

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  [ChartedSpace HG G] [LieGroup I ∞ G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [ChartedSpace HM M] [ContMDiffSMul I IM ∞ G M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [ChartedSpace HN N] [ContMDiffSMul I IN ∞ G N]

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **Smoothness of the inverse, in a slice.** Let `σ` and `σ'` be slices of `M` and `N` with the
same coordinates in `X`, where `K` acts on `V` by isometries. If the equivariant map `h` over `X` is
smooth near `σ(0, y₀)`, then a left inverse of `h` is smooth at `h(σ(0, y₀))`. -/
theorem IsProductSlice.contMDiffAt_leftInverse {K : Subgroup G} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction K V]
    (hnorm : ∀ (k : K) (v : V), ‖k • v‖ = ‖v‖)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {σ : V × E → M} {σ' : V × E → N} (hσ : IsProductSlice I IM K σ) (hσ' : IsProductSlice I IN K σ')
    (hψ : IsOrbitMap G ψ) (hσσ' : ∀ q, ψ (σ' q) = φ (σ q)) (hh : IsMapOver G φ ψ h) {k : N → M}
    (hkh : ∀ p, k (h p) = p) {y₀ : E} {O : Set M} (hO : IsOpen O) (hy₀ : σ (0, y₀) ∈ O)
    (hhO : ContMDiffOn IM IN ∞ h O) : ContMDiffAt IN IM ∞ k (h (σ (0, y₀))) := by
  have hrel : ∀ q, ∃ g : G, h (σ q) = g • σ' q := fun q ↦
    let ⟨g, hg⟩ := hψ.exists_smul_eq (x := h (σ q)) (y := σ' q) (by rw [hh.comp_eq, hσσ'])
    ⟨g, hg.symm⟩
  obtain ⟨g₀, hg₀⟩ := hrel (0, y₀)
  obtain ⟨U₁, hU₁, hpU₁, a, q, ha₀, hq₀, ha, hq, haq⟩ := hσ'.exists_lift g₀ (0, y₀)
  rw [← hg₀] at hpU₁ ha₀ hq₀
  -- The map `h` in the coordinates of the slices.
  let u : V × E → V × E := fun x ↦ q (h (σ x))
  have hB : IsOpen (σ ⁻¹' O ∩ (fun x ↦ h (σ x)) ⁻¹' U₁) :=
    (hO.preimage hσ.contMDiff.continuous).inter
      (hU₁.preimage (hh.continuous.comp hσ.contMDiff.continuous))
  set B := σ ⁻¹' O ∩ (fun x ↦ h (σ x)) ⁻¹' U₁
  have hx₀ : ((0 : V), y₀) ∈ B := ⟨hy₀, hpU₁⟩
  have hhσ : ∀ x ∈ B, ContMDiffAt 𝓘(ℝ, V × E) IN ∞ (fun x ↦ h (σ x)) x := fun x hx ↦
    ContMDiffAt.comp x (hhO.contMDiffAt (hO.mem_nhds hx.1)) hσ.contMDiff.contMDiffAt
  have hu : ContDiffAt ℝ ∞ u (0, y₀) := by
    have h1 : ContMDiffAt 𝓘(ℝ, V × E) 𝓘(ℝ, V × E) ∞ u (0, y₀) :=
      ContMDiffAt.comp (g := q) (0, y₀) (hq.contMDiffAt (hU₁.mem_nhds hpU₁)) (hhσ _ hx₀)
    exact h1.contDiffAt
  have huB : ∀ x ∈ B, ‖(u x).1‖ = ‖x.1‖ ∧ (u x).2 = x.2 := by
    intro x hx
    obtain ⟨g, hg⟩ := hrel x
    have h1 := haq _ hx.2
    have h2 : (g⁻¹ * a (h (σ x))) • σ' ((u x).1, (u x).2) = σ' (x.1, x.2) := by
      change (g⁻¹ * a (h (σ x))) • σ' (q (h (σ x))) = σ' x
      rw [mul_smul, h1]
      exact inv_smul_eq_iff.2 hg
    obtain ⟨l, -, hl, hl'⟩ := hσ'.snd_eq h2
    exact ⟨by rw [← hl, hnorm], hl'⟩
  -- Its derivative is invertible.
  have hinf : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hud := ContDiffAt.hasStrictFDerivAt hu (hu.differentiableAt hinf).hasFDerivAt hinf
  set D := fderiv ℝ u (0, y₀)
  have hDinj : Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun z hz ↦ ?_
    have h1 : HasDerivAt (fun t : ℝ ↦ u ((0, y₀) + t • z)) (D z) 0 := by
      have h2 : HasDerivAt (fun t : ℝ ↦ ((0 : V), y₀) + t • z) z 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add ((0 : V), y₀)
      exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hud.hasFDerivAt h2 (by simp)
    rw [hz] at h1
    have hev : ∀ᶠ t : ℝ in 𝓝 0, ((0 : V), y₀) + t • z ∈ B := by
      have h2 : Continuous fun t : ℝ ↦ ((0 : V), y₀) + t • z := by fun_prop
      exact h2.continuousAt.preimage_mem_nhds (hB.mem_nhds (by simpa using hx₀))
    have h3 : z.2 = 0 := by
      have h4 : HasDerivAt (fun t : ℝ ↦ y₀ + t • z.2) (0 : V × E).2 0 := by
        have h2 := (ContinuousLinearMap.snd ℝ V E).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
        refine h2.congr_of_eventuallyEq ?_
        filter_upwards [hev] with t ht
        exact (huB _ ht).2.symm
      have h5 : HasDerivAt (fun t : ℝ ↦ y₀ + t • z.2) z.2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z.2).const_add y₀
      exact h5.unique h4
    have h6 : z.1 = 0 := by
      have h7 : HasDerivAt (fun t : ℝ ↦ (u ((0, y₀) + t • z)).1) (0 : V × E).1 0 :=
        (ContinuousLinearMap.fst ℝ V E).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
      have h8 := h7.tendsto_slope_zero.norm
      have h9 : Tendsto (fun t : ℝ ↦ ‖z.1‖) (𝓝[≠] 0) (𝓝 ‖(0 : V × E).1‖) := by
        refine h8.congr' ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds hev, self_mem_nhdsWithin] with t ht ht0
        have h10 : (u ((0, y₀) + (0 : ℝ) • z)).1 = 0 := by
          have h11 := (huB _ hev.self_of_nhds).1
          rw [← norm_eq_zero, h11]
          simp
        have h12 := (huB _ ht).1
        rw [zero_add, h10, sub_zero, norm_smul, h12, norm_inv]
        simp only [Prod.fst_add, Prod.smul_fst, zero_add, norm_smul]
        exact inv_mul_cancel_left₀ (norm_ne_zero_iff.2 ht0) _
      have h13 := tendsto_nhds_unique tendsto_const_nhds h9
      rwa [Prod.fst_zero, norm_zero, norm_eq_zero] at h13
    exact Prod.ext h6 h3
  let De : (V × E) ≃L[ℝ] V × E :=
    (LinearEquiv.ofInjectiveEndo D.toLinearMap hDinj).toContinuousLinearEquiv
  have hDe : (De : V × E →L[ℝ] V × E) = D := rfl
  have hud' : HasFDerivAt u (De : V × E →L[ℝ] V × E) (0, y₀) := hud.hasFDerivAt
  have hus : HasStrictFDerivAt u (De : V × E →L[ℝ] V × E) (0, y₀) := hud
  -- The formula for the inverse.
  let r := hu.localInverse hud' hinf
  have hr : ContDiffAt ℝ ∞ r (u (0, y₀)) := hu.to_localInverse hud' hinf
  have hr₀ : r (u (0, y₀)) = (0, y₀) := hu.localInverse_apply_image hud' hinf
  have hur : ∀ᶠ z in 𝓝 (u (0, y₀)), u (r z) = z := hus.eventually_right_inverse
  let b : N → V × E := fun n ↦ r (q n)
  have hb : ContMDiffAt IN 𝓘(ℝ, V × E) ∞ b (h (σ (0, y₀))) :=
    ContMDiffAt.comp (g := r) (h (σ (0, y₀))) hr.contMDiffAt
      (hq.contMDiffAt (hU₁.mem_nhds hpU₁))
  have hb₀ : b (h (σ (0, y₀))) = (0, y₀) := hr₀
  have hbB : ContMDiffAt IN IN ∞ (fun n ↦ h (σ (b n))) (h (σ (0, y₀))) := by
    refine ContMDiffAt.comp (g := fun x ↦ h (σ x)) (h (σ (0, y₀))) ?_ hb
    rw [hb₀]
    exact hhσ _ hx₀
  have ha1 : ContMDiffAt IN I ∞ (fun n ↦ a (h (σ (b n)))) (h (σ (0, y₀))) := by
    refine ContMDiffAt.comp (g := a) (h (σ (0, y₀))) ?_ hbB
    rw [hb₀]
    exact ha.contMDiffAt (hU₁.mem_nhds hpU₁)
  have hF : ContMDiffAt IN IM ∞ (fun n ↦ (a n * (a (h (σ (b n))))⁻¹) • σ (b n))
      (h (σ (0, y₀))) :=
    ((ha.contMDiffAt (hU₁.mem_nhds hpU₁)).mul ha1.inv).smul
      (ContMDiffAt.comp (g := σ) (h (σ (0, y₀))) hσ.contMDiff.contMDiffAt hb)
  refine hF.congr_of_eventuallyEq ?_
  have hqc : ContinuousAt q (h (σ (0, y₀))) := hq.continuousOn.continuousAt (hU₁.mem_nhds hpU₁)
  filter_upwards [hU₁.mem_nhds hpU₁, hqc.eventually hur,
    hb.continuousAt.preimage_mem_nhds (hB.mem_nhds (hb₀.symm ▸ hx₀))] with n hn hnr hnB
  have h1 : a (h (σ (b n))) • σ' (q n) = h (σ (b n)) := by
    have h2 := haq _ hnB.2
    rwa [show q (h (σ (b n))) = q n from hnr] at h2
  have h2 : h ((a n * (a (h (σ (b n))))⁻¹) • σ (b n)) = n := by
    rw [hh.map_smul, ← h1, mul_smul]
    conv_lhs => rw [h1]
    conv_rhs => rw [← haq n hn]
    congr 1
    rw [inv_smul_eq_iff, h1]
  rw [← h2, hkh]
  rw [h2]

variable [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless] [T2Space M] [T2Space N]
  [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M]
  [SecondCountableTopology M] [FiniteDimensional ℝ EN] [IN.Boundaryless] [IsManifold IN ∞ N]
  [SecondCountableTopology N] {m : ℕ}
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]

omit [IsTopologicalGroup G] in
/-- **Smoothness of the inverse.** Let `M` and `N` be comparable special `G`-manifolds over `X`. If
the equivariant bijection `h : M → N` over `X` is smooth over the open subset `O` of `X`, then so is
its inverse. -/
theorem HasComparableSlices.contMDiffOn_leftInverse (hMN : HasComparableSlices I G IM IN φ ψ m)
    (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ) (hψ : IsSmoothOrbitMap G IN (𝓡∂ (m + 1)) ψ)
    (hh : IsMapOver G φ ψ h) {k : N → M} (hkh : ∀ p, k (h p) = p) (hhk : ∀ n, h (k n) = n)
    {O : Set X} (hO : IsOpen O) (hhO : ContMDiffOn IM IN ∞ h (φ ⁻¹' O)) :
    ContMDiffOn IN IM ∞ k (ψ ⁻¹' O) := by
  intro n hn
  refine ContMDiffAt.contMDiffWithinAt ?_
  obtain ⟨K, d, e, ρ, hK, hρ, -, σ, σ', hσ, hσ', hσσ', hσb, -⟩ := hMN.exists_slices hφ hψ (ψ n)
  let _ := orthogonalDistribMulAction ρ
  have h1 : ContMDiffAt IN IM ∞ k (h (σ (0, 0))) :=
    hσ.contMDiffAt_leftInverse (fun l v ↦ norm_orthogonalOp_apply ρ l v) hσ' hψ.toIsOrbitMap hσσ' hh
      hkh (hO.preimage hφ.continuous) (by rw [mem_preimage, hσb]; exact hn) hhO
  obtain ⟨g, hg⟩ := hψ.exists_smul_eq (x := n) (y := h (σ (0, 0))) (by rw [hh.comp_eq, hσb])
  have hk : ∀ (g : G) (n : N), k (g • n) = g • k n := fun g n ↦ by
    rw [← hkh (g • k n), hh.map_smul, hhk]
  have h2 : k = fun n ↦ g • k (g⁻¹ • n) := by
    funext n
    rw [← hk, smul_inv_smul]
  rw [h2]
  have h3 : ContMDiffAt IN IN ∞ (fun n : N ↦ g⁻¹ • n) n :=
    (contMDiffAt_const : ContMDiffAt IN I ∞ (fun _ : N ↦ g⁻¹) n).smul contMDiffAt_id
  have h4 : ContMDiffAt IN IM ∞ k (g⁻¹ • n) := by rwa [← hg, inv_smul_smul]
  exact (contMDiffAt_const : ContMDiffAt IN I ∞ (fun _ : N ↦ g) n).smul (h4.comp n h3)

end TopComb
