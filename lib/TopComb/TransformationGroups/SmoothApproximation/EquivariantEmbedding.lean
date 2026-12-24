module

public import TopComb.TransformationGroups.SmoothApproximation.LocalEmbedding
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Equivariant smooth embeddings near a compact set

Let the compact Lie group `G` act smoothly on the manifold `M`, let `K ⊆ M` be a compact invariant
set and let `N` be an open invariant neighbourhood of `K`. There are an orthogonal representation of
`G` on some `ℝᵐ` and an equivariant smooth map `θ : M → ℝᵐ` that is an embedding on a neighbourhood
of `K` and zero outside `N` (G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic
Press, 1972, Theorem VI.4.1, p. 315; due to G. D. Mostow and R. Palais).

* `isSmoothEmbedding_of_local_leftInverse`: a smooth map with local smooth left inverses is an
  embedding;
* `exists_equivariant_embedding_near_compact`: the theorem.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Module TauCeti TopologicalSpace Filter

open scoped ContDiff Manifold

namespace TopComb

section LeftInverse

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ EM] in
/-- **Embeddings from local left inverses.** Let `f : M → V` be a smooth map and let `U ⊆ M` be
open. If every value `f(y)`, `y ∈ U`, has an open neighbourhood `O` with a smooth map `L : O → M`
such that `L(f(y')) = y'` for the points `y' ∈ U` with `f(y') ∈ O`, then `f` restricts to a smooth
embedding of `U`. -/
theorem isSmoothEmbedding_of_local_leftInverse {f : M → V} (hf : ContMDiff IM 𝓘(ℝ, V) ∞ f)
    (U : Opens M) (h : ∀ y ∈ U, ∃ (O : Set V) (L : V → M), IsOpen O ∧ f y ∈ O ∧
      ContMDiffOn 𝓘(ℝ, V) IM ∞ L O ∧ ∀ y' ∈ U, f y' ∈ O → L (f y') = y') :
    IsSmoothEmbedding IM 𝓘(ℝ, V) ∞ fun y : U ↦ f y := by
  have hfU : ContMDiff IM 𝓘(ℝ, V) ∞ fun y : U ↦ f y := hf.comp contMDiff_subtype_val
  refine ⟨hfU.isImmersion_of_injective_mfderiv (by simp) fun y ↦ ?_, ⟨?_, fun y y' hyy' ↦ ?_⟩⟩
  · obtain ⟨O, L, hO, hyO, hL, hLf⟩ := h y y.2
    have h1 : (L ∘ fun y : U ↦ f y) =ᶠ[𝓝 y] (Subtype.val : U → M) := by
      filter_upwards [(hO.preimage hfU.continuous).mem_nhds hyO] with z hz using hLf z z.2 hz
    have h2 : Injective (mfderiv IM IM (Subtype.val : U → M) y) :=
      ((isLocalDiffeomorph_subtype_val (I := IM) (n := ∞) y).isInvertible_mfderiv
        (by simp)).injective
    have h3 := mfderiv_comp y ((hL.contMDiffAt (hO.mem_nhds hyO)).mdifferentiableAt (by simp))
      (hfU.mdifferentiable (by simp) y)
    rw [h1.mfderiv_eq] at h3
    have h4 : Injective ((mfderiv 𝓘(ℝ, V) IM L (f y)).comp
        (mfderiv IM 𝓘(ℝ, V) (fun y : U ↦ f y) y)) := by
      rw [← h3]
      exact (tangentSpaceCast IM _ _).injective.comp h2
    exact Injective.of_comp h4
  · refine isInducing_iff_nhds.2 fun y ↦ le_antisymm (hfU.continuous.tendsto y).le_comap ?_
    obtain ⟨O, L, hO, hyO, hL, hLf⟩ := h y y.2
    intro s hs
    rw [nhds_subtype_eq_comap, mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    have h1 : ContinuousAt L (f y) := (hL.contMDiffAt (hO.mem_nhds hyO)).continuousAt
    have h2 : L ⁻¹' t ∈ 𝓝 (f y) := h1.preimage_mem_nhds (by rwa [hLf y y.2 hyO])
    refine mem_comap.2 ⟨L ⁻¹' t ∩ O, inter_mem h2 (hO.mem_nhds hyO), fun z hz ↦ hts ?_⟩
    have h3 : L (f z) ∈ t := hz.1
    rwa [hLf z z.2 hz.2] at h3
  · obtain ⟨O, L, hO, hyO, hL, hLf⟩ := h y y.2
    have hyy'' : f y = f y' := hyy'
    exact Subtype.ext ((hLf y y.2 hyO).symm.trans
      ((congrArg L hyy'').trans (hLf y' y'.2 (hyy'' ▸ hyO))))

end LeftInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

include I in
/-- **Equivariant smooth embeddings (Bredon, *Introduction to Compact Transformation Groups*,
Theorem VI.4.1, p. 315).** Let the compact Lie group `G` act smoothly on `M`, let `K ⊆ M` be compact
and invariant and let `N ⊇ K` be open and invariant. There are an orthogonal representation `ρ` of
`G` on some `ℝᵐ` and an equivariant smooth map `θ : M → ℝᵐ` that is zero outside `N` and restricts
to a smooth embedding of an open invariant neighbourhood of `K`. -/
theorem exists_equivariant_embedding_near_compact {K N : Set M} (hK : IsCompact K)
    (hKi : ∀ (g : G), ∀ x ∈ K, g • x ∈ K) (hN : IsOpen N) (hNi : ∀ (g : G), ∀ x ∈ N, g • x ∈ N)
    (hKN : K ⊆ N) :
    ∃ (m : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (θ : M → EuclideanSpace ℝ (Fin m)),
      Continuous ρ ∧ ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ θ ∧
      (∀ (g : G) x, θ (g • x) = orthogonalOp ρ g (θ x)) ∧ (∀ x ∉ N, θ x = 0) ∧
      ∃ U : Opens M, K ⊆ U ∧ (∀ (g : G), ∀ x ∈ U, g • x ∈ U) ∧
        IsSmoothEmbedding IM 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ fun x : U ↦ θ x := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : LocallyCompactSpace HM := IM.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace HM M
  choose m η ψ τ O L hη hψ hψe hτ hτe hτx hO hL hLψ using
    exists_embedding_near_orbit (G := G) (M := M) I IM
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x ↦ {y | τ x y ≠ 0}) fun x _ ↦
    (isOpen_ne_fun (hτ x).continuous continuous_const).mem_nhds (hτx x)
  let π : ∀ i : t, ContRepresentation ℝ G (EuclideanSpace ℝ (Fin (m i)) × ℝ) := fun i ↦
    prodContRep (orthogonalContRep (η i)) (.trivial ℝ G ℝ)
  obtain ⟨n, ρ, c, hρ, hc⟩ := exists_orthogonalOp_of_contRepresentation (piContRep π)
    (continuous_piContRep fun i ↦ continuous_prodContRep (continuous_orthogonalContRep (hη i))
      continuous_trivialContRep)
  let f : M → ∀ i : t, EuclideanSpace ℝ (Fin (m i)) × ℝ := fun y i ↦ (ψ i y, τ i y)
  have hf : ContMDiff IM 𝓘(ℝ, ∀ i : t, EuclideanSpace ℝ (Fin (m i)) × ℝ) ∞ f :=
    contMDiff_pi_module_iff.2 fun i ↦ (hψ i).prodMk_space (hτ i)
  have hfe (g : G) (y : M) : f (g • y) = piContRep π g (f y) := funext fun i ↦
    Prod.ext (hψe i g y) (hτe i g y)
  obtain ⟨χ, hχ, hχe, -, -, hχN, V, hV, hVi, hKV, hχV⟩ :=
    exists_invariant_contMDiff_cutoff I (IM := IM) hK.isClosed hKi hN hNi hKN
  let W : Set M := {y | ∃ i : t, τ i y ≠ 0}
  have hW : IsOpen W := by
    have : W = ⋃ i : t, {y | τ i y ≠ 0} := by
      ext y
      simp [W]
    rw [this]
    exact isOpen_iUnion fun i ↦ isOpen_ne_fun (hτ i).continuous continuous_const
  have hθ : ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ fun y ↦ χ y • c (f y) :=
    hχ.smul (c.contDiff.contMDiff.comp hf)
  refine ⟨n, ρ, fun y ↦ χ y • c (f y), hρ, hθ, fun g y ↦ ?_, fun y hy ↦ ?_,
    ⟨V ∩ W, hV.inter hW⟩, fun y hy ↦ ⟨hKV hy, ?_⟩, fun g y hy ↦ ⟨hVi g y hy.1, ?_⟩,
    isSmoothEmbedding_of_local_leftInverse hθ _ fun y hy ↦ ?_⟩
  · change χ (g • y) • c (f (g • y)) = orthogonalOp ρ g (χ y • c (f y))
    rw [hχe, hfe, hc, _root_.map_smul]
  · change χ y • c (f y) = 0
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hχN h), zero_smul]
  · obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht hy)
    exact ⟨⟨x, hx⟩, hxy⟩
  · obtain ⟨i, hi⟩ := hy.2
    exact ⟨i, by rwa [hτe]⟩
  · obtain ⟨i, hi⟩ := hy.2
    have hpr : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m i))) ∞
        fun w ↦ (c.symm w i).1 :=
      (contDiff_fst.comp ((contDiff_apply ℝ _ i).comp c.symm.contDiff)).contMDiff
    have hpr' : Continuous fun w ↦ (c.symm w i).2 := by fun_prop
    have h1 (y') (hy' : y' ∈ V ∩ W) : c.symm (χ y' • c (f y')) = f y' := by
      rw [hχV y' hy'.1, one_smul, c.symm_apply_apply]
    refine ⟨{w | (c.symm w i).1 ∈ O i ∧ (c.symm w i).2 ≠ 0}, fun w ↦ L i (c.symm w i).1,
      ((hO i).preimage hpr.continuous).inter (isOpen_ne_fun hpr' continuous_const), ?_,
      (hL i).comp hpr.contMDiffOn fun w hw ↦ hw.1, fun y' hy' hy'' ↦ ?_⟩
    · change (c.symm (χ y • c (f y)) i).1 ∈ O i ∧ (c.symm (χ y • c (f y)) i).2 ≠ 0
      rw [h1 y hy]
      exact ⟨(hLψ i y hi).1, hi⟩
    · have h2 : (c.symm (χ y' • c (f y')) i).2 ≠ 0 := hy''.2
      change L i (c.symm (χ y' • c (f y')) i).1 = y'
      rw [h1 y' hy'] at h2 ⊢
      exact (hLψ i y' h2).2

end TopComb
