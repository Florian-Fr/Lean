module

public import TopComb.Dimension.ManifoldDimension
public import TopComb.TransformationGroups.NonprincipalImages.SlicePieces
public import TopComb.TransformationGroups.PrincipalOrbit

/-!
# The dimension of the set of orbits through fixed vectors

Let the compact Lie group `G` act smoothly on `M`, and let `σ : V → M` be a slice for a closed
subgroup `K`. For an isotropy group `L` of `K` on `V` the orbits through the points of `σ(V^L)` near
a point of type `L` form a set of dimension at least `dim G ⧸ N_K(L) + dim V^L`: a neighbourhood of
a point of `G ×_N V^L` is mapped homeomorphically to it.

* `IsPrincipalOrbit.of_stabilizer_le`: if `G_z ⊆ G_y` and the orbit of `y` is principal, so is the
  orbit of `z`;
* `eventually_stabilizer_eq`: near a point the isotropy groups which contain the isotropy group of
  this point are equal to it;
* `finrank_add_finrank_le_of_coveringDim_le`: the estimate of the dimension.
-/

@[expose] public section

noncomputable section

open Set Topology Module MulAction Manifold Filter Metric TopologicalSpace
open scoped ContDiff

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section Stabilizers

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace M] [T1Space M] [MulAction G M] [ContinuousSMul G M]

/-- If the isotropy group of `z` is contained in the isotropy group of a point `y` of a principal
orbit, the orbit of `z` is principal. -/
theorem IsPrincipalOrbit.of_stabilizer_le {y z : M} (hy : IsPrincipalOrbit G y)
    (h : stabilizer G z ≤ stabilizer G y) : IsPrincipalOrbit G z := by
  obtain ⟨H, hH, hle⟩ := IsPrincipalIsotropy.exists_le hy z
  have h₁ := (isPrincipalOrbit_iff_eq hH (hle.trans h)).mp hy
  exact (isPrincipalOrbit_iff_eq hH hle).mpr (hle.antisymm (h.trans_eq h₁.symm))

/-- For a locally smooth action the isotropy groups near a point `y` which contain `G_y` are equal
to `G_y`. -/
theorem eventually_stabilizer_eq (hM : IsLocallySmooth G M) (y : M) :
    ∀ᶠ z in 𝓝 y, stabilizer G y ≤ stabilizer G z → stabilizer G z = stabilizer G y := by
  obtain ⟨S, hS⟩ := hM y
  obtain ⟨-, ho, -⟩ := (isSlice_iff hS.1.mem).mp hS.1
  filter_upwards [ho.mem_nhds (subset_saturation S hS.1.mem)] with z hz hle
  have hcl := isClosed_stabilizer_of_continuousSMul (G := G) y
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.mp (orbitType_mk_eq_of_le_of_le hcl
    (orbitType_mk_mono hle) (orbitTypeOf_le_of_mem_isSlice hS.1 hz)).symm
  exact eq_of_le_of_map_conj_eq hcl hle ha

end Stabilizers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [MetrizableSpace M] [MulAction G M] [ContinuousSMul G M]
  {K : Subgroup G} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContinuousSMul K V] {σ : V → M}

/-- **The dimension of the set of orbits through fixed vectors.** Let `σ : V → M` be continuous and
equivariant for `K` such that `g σ(v) = σ(v')` holds only for `g ∈ K` with `g v = v'`. If the set
`A` contains all points `g σ(w)` for the vectors `w` fixed by the isotropy group `L` of `v₀` in `K`,
then `dim G ⧸ N_K(L) + dim V^L ≤ dim A`. -/
theorem finrank_add_finrank_le_of_coveringDim_le (hM : IsLocallySmooth G M)
    (hK : IsClosed (K : Set G)) (hσ : Continuous σ)
    (hequi : ∀ (h : K) (v : V), σ (h • v) = (h : G) • σ v)
    (hinj : ∀ (g : G) (v v' : V), g • σ v = σ v' → ∃ h : K, (h : G) = g ∧ h • v = v') {A : Set M}
    (v₀ : V) (hA : ∀ g : G, ∀ w ∈ fixedVectorSubspace (stabilizer K v₀) V, g • σ w ∈ A) {k : ℕ}
    (hk : coveringDim A ≤ k) :
    finrank ℝ (Subgroup.QuotientModelSpace I (normalizerIn K (stabilizer K v₀))) +
      finrank ℝ (fixedVectorSubspace (stabilizer K v₀) V) ≤ k := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set L := stabilizer K v₀
  let F := fixedVectorSubspace L V
  have hL : IsClosed (L : Set K) := isClosed_stabilizer_of_continuousSMul v₀
  let Q := Subgroup.QuotientModelSpace I (normalizerIn K L)
  obtain ⟨W, s, hW, h0W, -, hs, hsi, -⟩ : ∃ (W : Set Q) (s : Q → G), _ :=
    exists_cosetParametrization I (isClosed_normalizerIn I hK hL)
  have hv₀ : v₀ ∈ F := fun l => l.2
  -- the isotropy groups of the points `σ(v)`
  have hst (v : V) : stabilizer G (σ v) = (stabilizer K v).map K.subtype := by
    ext g
    constructor
    · intro hg
      obtain ⟨h, rfl, hh⟩ := hinj g v v hg
      exact ⟨h, hh, rfl⟩
    · rintro ⟨h, hh, rfl⟩
      exact (hequi h v).symm.trans (congrArg σ hh)
  let τ : F → V := fun w => v₀ + w
  have hτ : Continuous τ := by fun_prop
  have hev : ∀ᶠ w : F in 𝓝 0, stabilizer K (τ w) = L := by
    have h₀ : Tendsto (fun w => σ (τ w)) (𝓝 0) (𝓝 (σ v₀)) :=
      (congrArg σ (add_zero v₀) : σ (τ 0) = σ v₀) ▸ (hσ.comp hτ).tendsto 0
    filter_upwards [h₀.eventually (eventually_stabilizer_eq hM (σ v₀))] with w hw
    have hle : L ≤ stabilizer K (τ w) := fun l hl => F.add_mem hv₀ w.2 ⟨l, hl⟩
    have h₁ := hw (by
      rw [hst, hst]
      exact Subgroup.map_mono hle)
    rw [hst, hst] at h₁
    exact Subgroup.map_injective K.subtype_injective h₁
  -- the parametrization
  let Θ : Q × F → M := fun p => s p.1 • σ (τ p.2)
  have hΘA (p : Q × F) : Θ p ∈ A := hA _ _ (F.add_mem hv₀ p.2.2)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (show W ×ˢ {w : F | stabilizer K (τ w) = L} ∈
    𝓝 ((0 : Q), (0 : F)) from prod_mem_nhds (hW.mem_nhds h0W) hev)
  have hsub : closedBall ((0 : Q), (0 : F)) (r / 2) ⊆ W ×ˢ {w : F | stabilizer K (τ w) = L} :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hc : ContinuousOn Θ (closedBall ((0 : Q), (0 : F)) (r / 2)) := by
    have h₁ : ContinuousOn (fun p : Q × F => s p.1) (closedBall ((0 : Q), (0 : F)) (r / 2)) :=
      hs.continuousOn.comp continuous_fst.continuousOn fun p hp => (hsub hp).1
    exact h₁.smul (hσ.comp (hτ.comp continuous_snd)).continuousOn
  have hi : InjOn Θ (closedBall ((0 : Q), (0 : F)) (r / 2)) := by
    rintro ⟨u, w⟩ hp ⟨u', w'⟩ hp' h
    obtain ⟨hu, hw⟩ := hsub hp
    obtain ⟨hu', hw'⟩ := hsub hp'
    change stabilizer K (τ w) = L at hw
    change stabilizer K (τ w') = L at hw'
    have h₁ : ((s u')⁻¹ * s u) • σ (τ w) = σ (τ w') := by
      rw [mul_smul, show s u • σ (τ w) = s u' • σ (τ w') from h, inv_smul_smul]
    obtain ⟨n, hn, hnw⟩ := hinj _ _ _ h₁
    have hnN : n ∈ Subgroup.normalizer (L : Set K) := by
      rw [Subgroup.mem_normalizer_iff]
      intro l
      have h₂ : stabilizer K (τ w') = (stabilizer K (τ w)).map (MulAut.conj n).toMonoidHom := by
        rw [← hnw, stabilizer_smul_eq_stabilizer_map_conj]
      rw [hw, hw'] at h₂
      constructor
      · intro hl
        rw [h₂]
        exact ⟨l, hl, rfl⟩
      · intro hl
        rw [h₂] at hl
        obtain ⟨l', hl', he⟩ := hl
        obtain rfl : l' = l := mul_left_cancel (mul_right_cancel he)
        exact hl'
    have hq : u' = u := hsi hu' hu (QuotientGroup.eq.mpr ⟨n, hnN, hn⟩)
    subst hq
    have hn1 : n = 1 := Subtype.ext (hn.trans (inv_mul_cancel _))
    rw [hn1, one_smul] at hnw
    exact Prod.ext rfl (Subtype.ext (add_left_cancel hnw))
  -- the dimension
  let B := closedBall ((0 : Q), (0 : F)) (r / 2)
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f : B → A := fun p => ⟨Θ p, hΘA p⟩
  have hf : Continuous f := (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _
  have hfe : IsEmbedding f := (hf.isClosedEmbedding fun p q h =>
    Subtype.ext (hi p.2 q.2 (congrArg Subtype.val h))).isEmbedding
  let U : Set (Q × F) := ball ((0 : Q), (0 : F)) (r / 2)
  let j : U → B := inclusion ball_subset_closedBall
  have hU : IsLocallyEuclideanAt (⟨0, mem_ball_self (half_pos hr)⟩ : U) (finrank ℝ (Q × F)) :=
    .of_map isOpen_ball.isOpenEmbedding_subtypeVal (isLocallyEuclideanAt_finiteDimensional _)
  have h := (hU.le_coveringDim_of_isEmbedding
    (hfe.comp (IsEmbedding.inclusion ball_subset_closedBall))).trans hk
  rw [finrank_prod] at h
  exact_mod_cast h

end TopComb
