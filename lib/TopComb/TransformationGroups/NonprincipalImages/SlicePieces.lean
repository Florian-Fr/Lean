module

public import TopComb.TransformationGroups.NonprincipalImages.SphereImages
public import TopComb.TransformationGroups.SmoothActions.Strata

/-!
# The orbits through fixed vectors of a slice as images of spheres

Let the compact Lie group `G` act smoothly on `M`, let `K` be a closed subgroup with a
representation `V`, and let `σ : V → M` be a smooth `K`-equivariant map, for example a slice. For a
closed subgroup `L` of `K` the group `N = N_K(L)` acts on the space `V^L` of the fixed vectors, and
the orbits through the points of `σ(V^L)` form the image of `G ×_N V^L`, which has the dimension
`dim G ⧸ N + dim V^L`.

* `exists_cosetParametrization`: a smooth parametrization of the cosets of a closed subgroup near
  the identity, with a decomposition of the elements of `G`;
* `normalizerIn`: the normalizer of `L` in `K`, as a subgroup of `G`;
* `exists_sphere_piece`: near a point `(g, w)` of `G × V^L` the values `g σ(w)` belong to a smooth
  image of the sphere `Sᵏ`, for `k ≥ dim G ⧸ N + dim V^L`;
* `sphereCovered_smul_fixedVectors`: the orbits through a compact part of `σ(V^L)` are covered by
  finitely many smooth images of `Sᵏ`.
-/

@[expose] public section

noncomputable section

open Set Topology Module MulAction Manifold Filter
open scoped ContDiff

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]

/-- **Smooth parametrization of cosets.** For a closed subgroup `N` of a compact Lie group `G` there
is a smooth map `s` from a neighbourhood `W` of `0` in the model space of `G ⧸ N` to `G` with
`s(0) = 1` such that the cosets `s(u) N` are different, and each element of `G` near `1` is a
product `s(u) n` with small `u` and with `n ∈ N` near `1`. -/
theorem exists_cosetParametrization {N : Subgroup G} (hN : IsClosed (N : Set G)) :
    ∃ (W : Set (Subgroup.QuotientModelSpace I N)) (s : Subgroup.QuotientModelSpace I N → G),
      IsOpen W ∧ 0 ∈ W ∧ s 0 = 1 ∧
      ContMDiffOn 𝓘(ℝ, Subgroup.QuotientModelSpace I N) I ∞ s W ∧
      InjOn (fun u => (s u : G ⧸ N)) W ∧
      ∀ O ∈ 𝓝 (0 : Subgroup.QuotientModelSpace I N), ∀ O' ∈ 𝓝 (1 : G),
        ∀ᶠ g in 𝓝 (1 : G), ∃ u ∈ O, ∃ n ∈ N, n ∈ O' ∧ g = s u * n := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hN
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hN
  have hπ := Subgroup.isSubmersion_quotientMk (I := I) hN
  obtain ⟨U, hU, h1U, s, hs1, hs, hsec⟩ := hπ.exists_contMDiffOn_section (1 : G)
  set Q := Subgroup.QuotientModelSpace I N
  let q₀ : G ⧸ N := ((1 : G) : G ⧸ N)
  let c := extChartAt 𝓘(ℝ, Q) q₀
  let a : Q → Q := fun u => u + c q₀
  have ha : ContDiff ℝ ∞ a := contDiff_id.add contDiff_const
  have ha0 : a 0 = c q₀ := zero_add _
  have hc0 : c.symm (c q₀) = q₀ := extChartAt_to_inv q₀
  have htar : IsOpen c.target := isOpen_extChartAt_target q₀
  have hsymm : ContMDiffOn 𝓘(ℝ, Q) 𝓘(ℝ, Q) ∞ c.symm c.target := contMDiffOn_extChartAt_symm q₀
  let W : Set Q := a ⁻¹' (c.target ∩ c.symm ⁻¹' U)
  have hW : IsOpen W := (hsymm.continuousOn.isOpen_inter_preimage htar hU).preimage ha.continuous
  have h0W : (0 : Q) ∈ W := by
    refine ⟨ha0 ▸ mem_extChartAt_target q₀, ?_⟩
    change c.symm (a 0) ∈ U
    rw [ha0, hc0]
    exact h1U
  refine ⟨W, fun u => s (c.symm (a u)), hW, h0W, ?_, ?_, ?_, ?_⟩
  · change s (c.symm (a 0)) = 1
    rw [ha0, hc0]
    exact hs1
  · exact hs.comp (hsymm.comp ha.contMDiff.contMDiffOn fun u hu => hu.1) fun u hu => hu.2
  · intro u hu u' hu' h
    have h₁ : c.symm (a u) = c.symm (a u') := (hsec _ hu.2).symm.trans (h.trans (hsec _ hu'.2))
    exact add_right_cancel (c.symm.injOn hu.1 hu'.1 h₁)
  · intro O hO O' hO'
    have hmk : ContinuousAt (fun g : G => (g : G ⧸ N)) 1 := continuous_quotient_mk'.continuousAt
    -- the coordinate of a coset
    let v : G → Q := fun g => c (g : G ⧸ N) - c q₀
    have hcc : ContinuousAt c q₀ := continuousAt_extChartAt q₀
    have hv : Tendsto v (𝓝 1) (𝓝 0) := by
      have h : ContinuousAt v 1 := (ContinuousAt.comp (f := fun g : G => (g : G ⧸ N)) (x := 1)
        hcc hmk).sub continuousAt_const
      have h' : v 1 = 0 := sub_self _
      exact h' ▸ h.tendsto
    have hsc : ContinuousAt s q₀ := hs.continuousOn.continuousAt (hU.mem_nhds h1U)
    have hn : Tendsto (fun g : G => (s (g : G ⧸ N))⁻¹ * g) (𝓝 1) (𝓝 1) := by
      have h : ContinuousAt (fun g : G => (s (g : G ⧸ N))⁻¹ * g) 1 :=
        (ContinuousAt.comp (f := fun g : G => (g : G ⧸ N)) (x := 1) hsc hmk).inv.mul continuousAt_id
      have h' : (s ((1 : G) : G ⧸ N))⁻¹ * 1 = 1 := by rw [hs1, inv_one, one_mul]
      simpa only [ContinuousAt, h'] using h
    filter_upwards [hv hO, hn hO', hmk (hU.mem_nhds h1U),
      hmk (extChartAt_source_mem_nhds (I := 𝓘(ℝ, Q)) q₀)] with g h₁ h₂ h₃ h₄
    have h₅ : c.symm (a (v g)) = (g : G ⧸ N) := by
      change c.symm (c (g : G ⧸ N) - c q₀ + c q₀) = _
      rw [sub_add_cancel]
      exact c.left_inv h₄
    refine ⟨v g, h₁, (s (g : G ⧸ N))⁻¹ * g, QuotientGroup.eq.mp (hsec _ h₃), h₂, ?_⟩
    rw [h₅, mul_inv_cancel_left]

/-- The normalizer in `K` of a subgroup `L` of `K`, as a subgroup of `G`. -/
def normalizerIn {G : Type*} [Group G] (K : Subgroup G) (L : Subgroup K) : Subgroup G :=
  (Subgroup.normalizer (L : Set K)).map K.subtype

/-- The normalizer of `L` preserves the vectors fixed by `L`. -/
theorem smul_mem_fixedVectors_of_mem_normalizer {K V : Type*} [Group K] [AddCommGroup V]
    [Module ℝ V] [DistribMulAction K V] [SMulCommClass K ℝ V] {L : Subgroup K} {n : K}
    (hn : n ∈ Subgroup.normalizer (L : Set K)) {w : V} (hw : w ∈ fixedVectorSubspace L V) :
    n • w ∈ fixedVectorSubspace L V := fun l => by
  have h := hw ⟨n⁻¹ * l * n, (Subgroup.mem_normalizer_iff.mp hn _).mpr (by simp [mul_assoc])⟩
  change (l : K) • n • w = n • w
  conv_rhs => rw [← show (n⁻¹ * (l : K) * n) • w = w from h]
  rw [smul_smul, smul_smul]
  congr 1
  group

variable {K : Subgroup G} {L : Subgroup K}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
include I in
theorem isClosed_normalizerIn (hK : IsClosed (K : Set G)) (hL : IsClosed (L : Set K)) :
    IsClosed (normalizerIn K L : Set G) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have h : IsClosed (Subgroup.normalizer (L : Set K) : Set K) := Subgroup.isClosed_normalizer hL
  exact hK.isClosedMap_subtype_val _ h

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] {σ : V → M}

variable [ContinuousSMul K V]

/-- **Pieces of the set of orbits through fixed vectors.** Let `σ : V → M` be a smooth map which is
equivariant for the closed subgroup `K` of `G`, and let `L` be a closed subgroup of `K` with
`dim G ⧸ N_K(L) + dim V^L ≤ k`. Near each point `(g₀, w₀)` of `G × V^L` the values `g σ(w)` belong
to the image of one smooth map from `Sᵏ` to `M`, and this image consists of points of this form. -/
theorem exists_sphere_piece (hK : IsClosed (K : Set G)) (hL : IsClosed (L : Set K))
    (hσ : ContMDiff 𝓘(ℝ, V) IM ∞ σ) (hequi : ∀ (h : K) (v : V), σ (h • v) = (h : G) • σ v) {k : ℕ}
    (hk : finrank ℝ (Subgroup.QuotientModelSpace I (normalizerIn K L)) +
      finrank ℝ (fixedVectorSubspace L V) ≤ k) {A : Set M}
    (hA : ∀ g : G, ∀ w ∈ fixedVectorSubspace L V, g • σ w ∈ A) (g₀ : G) {w₀ : V}
    (hw₀ : w₀ ∈ fixedVectorSubspace L V) :
    ∃ f : StandardSphere k → M, ContMDiff (𝓡 k) IM ∞ f ∧ range f ⊆ A ∧
      ∀ᶠ p in 𝓝 (g₀, w₀), p.2 ∈ fixedVectorSubspace L V → p.1 • σ p.2 ∈ range f := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let Q := Subgroup.QuotientModelSpace I (normalizerIn K L)
  obtain ⟨W, s, hW, h0W, -, hs, -, hdec⟩ : ∃ (W : Set Q) (s : Q → G), _ :=
    exists_cosetParametrization I (isClosed_normalizerIn I hK hL)
  let F := fixedVectorSubspace L V
  have hdim : finrank ℝ (Q × F) ≤ k := by rwa [finrank_prod]
  obtain ⟨θ, hθ, hθW, hθ0⟩ := exists_contMDiff_sphere_range_mem_nhds hdim
    ((hW.prod (isOpen_univ (X := F))).mem_nhds (show ((0 : Q), (0 : F)) ∈ W ×ˢ univ from
      ⟨h0W, mem_univ _⟩))
  let Θ : Q × F → M := fun p => (g₀ * s p.1) • σ (w₀ + p.2)
  have hΘ : ContMDiffOn 𝓘(ℝ, Q × F) IM ∞ Θ (W ×ˢ univ) := by
    have h₁ : ContMDiffOn 𝓘(ℝ, Q × F) I ∞ (fun p : Q × F => g₀ * s p.1) (W ×ˢ univ) :=
      contMDiffOn_const.mul (hs.comp contDiff_fst.contMDiff.contMDiffOn fun p hp => hp.1)
    have h₂ : ContMDiff 𝓘(ℝ, Q × F) 𝓘(ℝ, V) ∞ (fun p : Q × F => w₀ + (p.2 : V)) :=
      (contDiff_const.add (F.subtypeL.contDiff.comp contDiff_snd)).contMDiff
    exact h₁.smul (hσ.comp h₂).contMDiffOn
  refine ⟨fun z => Θ (θ z), hΘ.comp_contMDiff hθ fun z => hθW ⟨z, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact hA _ _ (F.add_mem hw₀ (θ z).2.2)
  -- the neighbourhoods
  obtain ⟨O, hO, P, hP, hOP⟩ := mem_nhds_prod_iff.mp (show range θ ∈ 𝓝 ((0 : Q), (0 : F)) from hθ0)
  obtain ⟨P', hP', hPP'⟩ := mem_nhds_induced ((↑) : F → V) 0 P |>.mp hP
  have hact : ContinuousAt (fun p : K × V => p.1 • p.2 - w₀) (1, w₀) := by fun_prop
  have hact0 : (fun p : K × V => p.1 • p.2 - w₀) (1, w₀) = ((0 : F) : V) := by simp
  obtain ⟨B, hB, C, hC, hBC⟩ := mem_nhds_prod_iff.mp (hact (hact0 ▸ hP'))
  obtain ⟨B', hB', hBB'⟩ := mem_nhds_induced ((↑) : K → G) 1 B |>.mp hB
  have hg : Tendsto (fun p : G × V => g₀⁻¹ * p.1) (𝓝 (g₀, w₀)) (𝓝 1) := by
    have h : Continuous fun p : G × V => g₀⁻¹ * p.1 := by fun_prop
    simpa using h.tendsto (g₀, w₀)
  filter_upwards [hg (hdec O hO B' hB'), continuous_snd.continuousAt.preimage_mem_nhds hC]
    with p hp hpC hpF
  obtain ⟨u, hu, n, hnN, hnB, hpn⟩ := hp
  obtain ⟨n, hn, rfl⟩ := hnN
  have hnw := smul_mem_fixedVectors_of_mem_normalizer hn hpF
  have h₁ : n • p.2 - w₀ ∈ P' := hBC (show (n, p.2) ∈ B ×ˢ C from ⟨hBB' hnB, hpC⟩)
  obtain ⟨z, hz⟩ := hOP (show (u, (⟨n • p.2 - w₀, F.sub_mem hnw hw₀⟩ : F)) ∈ O ×ˢ P from
    ⟨hu, hPP' h₁⟩)
  refine ⟨z, ?_⟩
  change Θ (θ z) = _
  rw [hz]
  change (g₀ * s u) • σ (w₀ + (n • p.2 - w₀)) = p.1 • σ p.2
  have h₂ : p.1 = g₀ * (s u * (n : G)) := by
    rw [← show g₀⁻¹ * p.1 = s u * (n : G) from hpn, mul_inv_cancel_left]
  rw [add_sub_cancel, hequi, h₂, smul_smul, mul_assoc]

/-- **The orbits through fixed vectors are covered by smooth spheres.** In the situation of
`exists_sphere_piece` the orbits through the points of `σ(C)`, for a compact subset `C` of `V^L`,
are covered by finitely many smooth images of `Sᵏ` which consist of points `g σ(w)`, `w ∈ V^L`. -/
theorem sphereCovered_smul_fixedVectors [CompactSpace G] (hK : IsClosed (K : Set G))
    (hL : IsClosed (L : Set K))
    (hσ : ContMDiff 𝓘(ℝ, V) IM ∞ σ) (hequi : ∀ (h : K) (v : V), σ (h • v) = (h : G) • σ v) {k : ℕ}
    (hk : finrank ℝ (Subgroup.QuotientModelSpace I (normalizerIn K L)) +
      finrank ℝ (fixedVectorSubspace L V) ≤ k) {A : Set M}
    (hA : ∀ g : G, ∀ w ∈ fixedVectorSubspace L V, g • σ w ∈ A) {C : Set V} (hC : IsCompact C)
    (hCF : C ⊆ fixedVectorSubspace L V) :
    SphereCovered IM k A ((fun p : G × V => p.1 • σ p.2) '' (univ ×ˢ C)) := by
  refine .of_isCompact (isCompact_univ.prod hC) _ fun p hp => ?_
  obtain ⟨f, hf, hfA, ht⟩ := exists_sphere_piece I hK hL hσ hequi hk hA p.1 (hCF hp.2)
  refine ⟨_, inter_mem_nhdsWithin _ ht, .of_range hf hfA ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact hq.2 (hCF hq.1.2)

end TopComb
