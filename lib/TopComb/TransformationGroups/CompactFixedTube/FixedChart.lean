module

public import TopComb.TransformationGroups.CylinderBundleSubgroup
public import TopComb.TransformationGroups.NonprincipalImages.Dimension
public import TopComb.TransformationGroups.SmoothActions.SliceTheorem
public import TopComb.TransformationGroups.SmoothBundles.NormalizerQuotient

/-!
# Coordinates of the fixed point set in a slice

Let a compact Lie group `G` act smoothly on the manifold `M`, let `H` be a closed subgroup and let
`x` be a point of `M^H` with the isotropy group `K`. A linear slice at `x` is an orthogonal
representation `S` of `K` with a smooth map `σ : S → M`, `σ(0) = x` (`IsLinearSliceMap`). Near `x`
there are smooth maps `g : M → G` and `v : M → S` with `y = g(y) σ(v(y))` (`exists_linearSliceMap`).

The main result (`exists_fixedSliceCoordinates`) is a smooth map `p : M → S`, defined near `x`, with
`p(σ(s)) = s` for small `s`, such that every point `y` of `M^H` near `x` has the form `n σ(p(y))`
with `n` in the normalizer `N(H)`, where `p(y)` is fixed by `H`. The proof uses that the orbits of
`N(H)` on `(G/K)^H` are open (G. E. Bredon, *Introduction to Compact Transformation Groups*,
Academic Press, 1972, Corollary II.5.7), and a linear slice for the action of `N(H)` on `M`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Manifold Filter
open scoped ContDiff

namespace TopComb.CompactFixedTube

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- A linear slice at `x`: a smooth map `σ` from an orthogonal representation of the isotropy group
`K` of `x` to `M` with `σ(0) = x`, equivariant under `K`, such that `g σ(s) = σ(s')` only for the
elements `g` of `K` with `g s = s'`. -/
structure IsLinearSliceMap {EM HM M G : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [TopologicalSpace M] [ChartedSpace HM M]
    [Group G] [MulAction G M] (x : M) {m : ℕ}
    (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ)
    (σ : EuclideanSpace ℝ (Fin m) → M) : Prop where
  smooth : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) IM ∞ σ
  zero : σ 0 = x
  smul : ∀ k s, σ (orthogonalOp ρ k s) = (k : G) • σ s
  exists_eq : ∀ (g : G) s s', g • σ s = σ s' → ∃ k : stabilizer G x, (k : G) = g ∧
    orthogonalOp ρ k s = s'

section Stabilizer

variable {EM HM M G : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M] [Group G] [MulAction G M]
  {x : M} {m : ℕ} {ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ}
  {σ : EuclideanSpace ℝ (Fin m) → M}

/-- The isotropy group of `σ(s)` consists of the elements of `K` that fix `s`. -/
theorem IsLinearSliceMap.mem_stabilizer_iff (h : IsLinearSliceMap IM x ρ σ) {g : G}
    {s : EuclideanSpace ℝ (Fin m)} :
    g ∈ stabilizer G (σ s) ↔ ∃ k : stabilizer G x, (k : G) = g ∧ orthogonalOp ρ k s = s := by
  refine ⟨fun hg => h.exists_eq g s s hg, ?_⟩
  rintro ⟨k, rfl, hk⟩
  rw [MulAction.mem_stabilizer_iff, ← h.smul, hk]

end Stabilizer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

/-- **Linear slices with smooth coordinates.** Near `x` every point is `g(y) σ(v(y))` with smooth
maps `g` and `v`. -/
theorem exists_linearSliceMap (x : M) :
    ∃ (m : ℕ) (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ)
      (σ : EuclideanSpace ℝ (Fin m) → M) (g : M → G) (v : M → EuclideanSpace ℝ (Fin m)),
      Continuous ρ ∧ IsLinearSliceMap IM x ρ σ ∧ ContMDiffAt IM I ∞ g x ∧
      ContMDiffAt IM 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ v x ∧ g x = 1 ∧ v x = 0 ∧
      ∀ᶠ y in 𝓝 x, g y • σ (v y) = y := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  obtain ⟨m, ρ, hρ, φ, hφ, h0⟩ := exists_isSmoothTube I IM (G := G) x
  let _ := orthogonalDistribMulAction ρ
  let S := EuclideanSpace ℝ (Fin m)
  let σ : S → M := fun s => φ (TwistedProduct.mk 1 s)
  let hS := isSmoothSubgroupAction_orthogonal I (isClosed_stabilizer_of_contMDiffSMul I IM x) ρ hρ
  let _ := TwistedProduct.smoothChartedSpace I hS
  obtain ⟨O, hO, hvO, s, hs1, hs, hsec⟩ :=
    (TwistedProduct.isSubmersion_mk' I hS).exists_contMDiffOn_section ((1 : G), (0 : S))
  have hvO' : TwistedProduct.mk 1 (0 : S) ∈ O := hvO
  have hs1' : s (TwistedProduct.mk 1 (0 : S)) = (1, 0) := hs1
  have hl := hφ.isLocalDiffeomorph (TwistedProduct.mk 1 (0 : S))
  have hl0 : hl.localInverse x = TwistedProduct.mk 1 (0 : S) := by
    have h1 := hl.localInverse_left_inv hl.localInverse_mem_target
    rwa [h0] at h1
  have hls : ContMDiffAt IM 𝓘(ℝ, TwistedProduct.SmoothModelSpace I (stabilizer G x) S) ∞
      hl.localInverse x := by
    have h1 := hl.contMDiffAt_localInverse
    rwa [h0] at h1
  have hsl : ContMDiffAt IM (I.prod 𝓘(ℝ, S)) ∞ (s ∘ hl.localInverse) x :=
    ContMDiffAt.comp x (hl0.symm ▸ hs.contMDiffAt (hO.mem_nhds hvO')) hls
  have hsl1 : s (hl.localInverse x) = (1, 0) := by rw [hl0, hs1']
  refine ⟨m, ρ, σ, fun y => (s (hl.localInverse y)).1, fun y => (s (hl.localInverse y)).2, hρ,
    ⟨hφ.contMDiff_mk_one, h0, fun k s => ?_, fun g s s' h => ?_⟩, contMDiffAt_fst.comp x hsl,
    contMDiffAt_snd.comp x hsl, congrArg Prod.fst hsl1, congrArg Prod.snd hsl1, ?_⟩
  · change φ (TwistedProduct.mk 1 (k • s)) = _ • φ _
    rw [TwistedProduct.mk_one_smul, hφ.equivariant]
  · have h₁ : TwistedProduct.mk g s = TwistedProduct.mk 1 s' :=
      hφ.injective ((hφ.apply_mk g s).trans h)
    obtain ⟨l, hl, hv⟩ := TwistedProduct.mk_eq_mk_iff.mp h₁.symm
    exact ⟨l, by rw [hl, one_mul], hv.symm⟩
  · have h2 : ∀ᶠ z in 𝓝 x, hl.localInverse z ∈ O := hls.continuousAt.eventually (by
      rw [hl0]
      exact hO.mem_nhds hvO')
    have h3 := hl.localInverse_eventuallyEq_right
    rw [h0] at h3
    filter_upwards [h2, h3] with z h4 h5
    change _ • φ _ = z
    rw [← hφ.apply_mk]
    have h6 : TwistedProduct.mk (s (hl.localInverse z)).1 (s (hl.localInverse z)).2 =
        hl.localInverse z := hsec _ h4
    rw [h6]
    exact h5

/-- **Smooth sections along an orbit.** There is a smooth map `a` from a neighbourhood of `x` to
the group with `a(x) = 1` and `a(z) x = z` for the points `z` of the orbit near `x`. -/
theorem exists_orbit_section (x : M) :
    ∃ a : M → G, ContMDiffAt IM I ∞ a x ∧ a x = 1 ∧
      ∀ᶠ z in 𝓝 x, z ∈ orbit G x → a z • x = z := by
  obtain ⟨m, ρ, σ, g, v, -, hσ, hg, -, hg1, -, h⟩ := exists_linearSliceMap I IM (G := G) x
  refine ⟨g, hg, hg1, ?_⟩
  filter_upwards [h] with z hz
  rintro ⟨b, hb⟩
  change b • x = z at hb
  have h1 : ((g z)⁻¹ * b) • σ 0 = σ (v z) := by
    rw [hσ.zero, mul_smul, hb, inv_smul_eq_iff, hz]
  obtain ⟨k, -, hk⟩ := hσ.exists_eq _ _ _ h1
  rw [map_zero] at hk
  rwa [← hk, hσ.zero] at hz

include I in
/-- **Coordinates of the fixed point set in a slice.** Let `H` be a closed subgroup of the isotropy
group of `x`. There is a smooth map `p` from a neighbourhood of `x` to the slice with `p(σ(s)) = s`
for small `s` such that every point `y` of `M^H` near `x` has the form `n σ(p(y))` with `n` in the
normalizer of `H`, where `p(y)` is fixed by `H`. -/
theorem exists_fixedSliceCoordinates {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : M}
    (hx : H ≤ stabilizer G x) :
    ∃ (m : ℕ) (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ)
      (σ : EuclideanSpace ℝ (Fin m) → M) (p : M → EuclideanSpace ℝ (Fin m)),
      IsLinearSliceMap IM x ρ σ ∧ ContMDiffAt IM 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ p x ∧
      (∀ᶠ s in 𝓝 0, p (σ s) = s) ∧
      ∀ᶠ y in 𝓝 x, H ≤ stabilizer G y →
        (∀ k : stabilizer G x, (k : G) ∈ H → orthogonalOp ρ k (p y) = p y) ∧
        ∃ n ∈ Subgroup.normalizer (H : Set G), n • σ (p y) = y := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  obtain ⟨m, ρ, σ, g, v, hρ, hσ, hg, hv, hg1, hv0, hgv⟩ :=
    exists_linearSliceMap I IM (G := G) x
  have hK : IsClosed (stabilizer G x : Set G) := isClosed_stabilizer_of_contMDiffSMul I IM x
  -- the action of the normalizer
  let N := Subgroup.normalizer (H : Set G)
  have hN : IsClosed (N : Set G) := Subgroup.isClosed_normalizer hH
  let _ := subgroupChartedSpace I hN
  have := lieGroup_subgroupChartedSpace I hN
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  have : ContMDiffSMul 𝓘(ℝ, SubgroupModelSpace I N) IM ∞ N M := isSmoothSubgroupAction_restrict I hN
  obtain ⟨a, ha, ha1, hao⟩ := exists_orbit_section 𝓘(ℝ, SubgroupModelSpace I N) IM (G := N) x
  have hNval : ContMDiff 𝓘(ℝ, SubgroupModelSpace I N) I ∞ (fun n : N => (n : G)) :=
    (TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I)
      hN).isSmoothEmbedding_subtypeVal.contMDiff
  -- the retraction to the isotropy group
  let _ := subgroupChartedSpace I hK
  obtain ⟨κ, hκ, hκK⟩ := exists_contMDiffAt_retraction_subgroup I hK 1
  let _ := orthogonalDistribMulAction ρ
  let S := EuclideanSpace ℝ (Fin m)
  have hS : ContMDiffSMul 𝓘(ℝ, SubgroupModelSpace I (stabilizer G x)) 𝓘(ℝ, S) ∞
    (stabilizer G x) S := isSmoothSubgroupAction_orthogonal I hK ρ hρ
  -- the coordinate in the slice
  let l : M → S := fun w => κ (g w) • v w
  have hl : ContMDiffAt IM 𝓘(ℝ, S) ∞ l x :=
    (ContMDiffAt.comp x (show ContMDiffAt I 𝓘(ℝ, SubgroupModelSpace I (stabilizer G x)) ∞ κ (g x) by
      rw [hg1]
      exact hκ) hg).smul hv
  have hσt : Tendsto σ (𝓝 0) (𝓝 x) := by
    have h1 := hσ.smooth.continuous.tendsto 0
    rwa [hσ.zero] at h1
  have hgt : Tendsto g (𝓝 x) (𝓝 1) := by
    have h1 := hg.continuousAt.tendsto
    rwa [hg1] at h1
  have hlσ : ∀ᶠ s in 𝓝 (0 : S), ∃ k : stabilizer G x, (k : G) = g (σ s) ∧ l (σ s) = s := by
    filter_upwards [hσt.eventually hgv, hσt.eventually (hgt.eventually hκK)] with s h1 h2
    obtain ⟨k, hk, hks⟩ := hσ.exists_eq _ _ _ h1
    refine ⟨k, hk, ?_⟩
    change κ (g (σ s)) • v (σ s) = s
    rw [h2 k hk]
    exact hks
  -- the element of the normalizer
  let q : M → M := fun y => g y • x
  have hqx : q x = x := by
    change g x • x = x
    rw [hg1, one_smul]
  have hq : ContMDiffAt IM IM ∞ q x := hg.smul contMDiffAt_const
  let n : M → N := fun y => a (q y)
  have hn : ContMDiffAt IM 𝓘(ℝ, SubgroupModelSpace I N) ∞ n x :=
    ContMDiffAt.comp x (hqx.symm ▸ ha) hq
  have hn1 : n x = 1 := by
    change a (q x) = 1
    rw [hqx, ha1]
  let b : M → M := fun y => ((n y : G))⁻¹ • y
  have hbx : b x = x := by
    change ((n x : G))⁻¹ • x = x
    rw [hn1, Subgroup.coe_one, inv_one, one_smul]
  have hb : ContMDiffAt IM IM ∞ b x :=
    ((hNval.contMDiffAt.comp x hn).inv).smul contMDiffAt_id
  refine ⟨m, ρ, σ, l ∘ b, hσ, ContMDiffAt.comp x (hbx.symm ▸ hl) hb, ?_, ?_⟩
  · filter_upwards [hlσ] with s ⟨k, hk, hks⟩
    have h1 : q (σ s) = x := by
      change g (σ s) • x = x
      rw [← hk]
      exact k.2
    have h2 : b (σ s) = σ s := by
      change ((a (q (σ s)) : G))⁻¹ • σ s = σ s
      rw [h1, ha1, Subgroup.coe_one, inv_one, one_smul]
    rw [Function.comp_apply, h2, hks]
  · -- the points of `M^H`
    obtain ⟨O, hO, h1O, hOn⟩ := exists_isOpen_fixed_subset_orbit_normalizer
      (isFiniteDimRealLieGroup_of_lieGroup I G) hH hK ((1 : G) : G ⧸ stabilizer G x) (by
        rw [mem_fixedPointsNormalizer_mk_iff]
        intro k hk
        rw [inv_one, one_mul, mul_one]
        exact hx hk)
    have hgO : ∀ᶠ y in 𝓝 x, ((g y : G) : G ⧸ stabilizer G x) ∈ O :=
      (((QuotientGroup.continuous_mk).tendsto (1 : G)).comp hgt).eventually (hO.mem_nhds h1O)
    have hqt : Tendsto q (𝓝 x) (𝓝 x) := by
      have h1 := hq.continuousAt.tendsto
      rwa [hqx] at h1
    obtain ⟨ε, hε, hεl⟩ := Metric.eventually_nhds_iff.mp hlσ
    have hvε : ∀ᶠ y in 𝓝 x, ‖v y‖ < ε := by
      have h1 := hv.continuousAt.norm.tendsto
      rw [hv0, norm_zero] at h1
      exact h1.eventually (gt_mem_nhds hε)
    filter_upwards [hgv, hgO, hqt.eventually hao, hvε] with y h1 h2 h3 h4 hy
    -- the coset of `g(y)` is in the orbit of the normalizer
    obtain ⟨n₀, hn₀, hn₀g⟩ := hOn _ h2 (by
      rw [mem_fixedPointsNormalizer_mk_iff]
      intro k hk
      have h5 : ((g y)⁻¹ * k * g y) • σ (v y) = σ (v y) := by
        rw [mul_smul, mul_smul, h1, hy hk, inv_smul_eq_iff, h1]
      obtain ⟨k', hk', -⟩ := hσ.exists_eq _ _ _ h5
      exact hk' ▸ k'.2)
    have h5 : n₀ • x = q y := by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.eq] at hn₀g
      change n₀ • x = g y • x
      rw [← inv_smul_eq_iff, smul_smul]
      have h6 := (stabilizer G x).inv_mem hn₀g
      rwa [mul_inv_rev, inv_inv] at h6
    have h6 : (n y : G) • x = g y • x := h3 ⟨⟨n₀, hn₀⟩, h5⟩
    let k : stabilizer G x := ⟨(n y : G)⁻¹ * g y, by
      rw [mem_stabilizer_iff, mul_smul, ← h6, inv_smul_smul]⟩
    have h7 : b y = σ (orthogonalOp ρ k (v y)) := by
      rw [hσ.smul]
      change (n y : G)⁻¹ • y = ((n y : G)⁻¹ * g y) • σ (v y)
      rw [mul_smul, h1]
    have h8 : l (b y) = orthogonalOp ρ k (v y) := by
      rw [h7]
      obtain ⟨-, -, h9⟩ := hεl (y := orthogonalOp ρ k (v y)) (by
        rwa [dist_zero_right, norm_orthogonalOp_apply])
      exact h9
    have h9 : (n y : G) • σ (l (b y)) = y := by
      rw [h8, ← h7]
      exact smul_inv_smul _ _
    refine ⟨fun k' hk' => ?_, n y, (n y).2, h9⟩
    have h10 : (n y : G) * k' * (n y : G)⁻¹ ∈ H :=
      (Subgroup.mem_normalizer_iff.mp (n y).2 k').mp hk'
    have h11 : (k' : G) • σ (l (b y)) = σ (l (b y)) := by
      have h12 : ((n y : G) * k' * (n y : G)⁻¹) • y = y := hy h10
      rw [mul_smul, mul_smul, inv_smul_eq_iff.mpr h9.symm] at h12
      exact smul_left_cancel _ (h12.trans h9.symm)
    obtain ⟨k'', h12, h13⟩ := hσ.exists_eq _ _ _ h11
    rwa [Subtype.ext h12] at h13

end TopComb.CompactFixedTube
