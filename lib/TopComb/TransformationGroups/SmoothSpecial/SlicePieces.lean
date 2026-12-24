module

public import TopComb.TransformationGroups.SmoothSpecial.PieceUnion

/-!
# Special pieces from slices

Let `σ` be a slice of a smooth special `G`-manifold `C`, and let `σ₁ : V × E → M` be a continuous
map into a `G`-space `M` over `X` with the properties of a topological slice. The tube of `σ` is
`G`-homeomorphic to the tube of `σ₁`. If the smooth functions on `X` near the image of `σ₁` are the
functions whose composites with `φ ∘ σ₁` are smooth, this gives a special piece
(`TopComb.IsProductSlice.nonempty_specialPiece`). It is used for Theorem VI.6.3 of G. E. Bredon,
*Introduction to Compact Transformation Groups*, Academic Press, 1972.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Filter TauCeti TopologicalSpace

open scoped ContDiff Manifold

namespace TopComb

universe u v

/-- **Topological slices over `X`.** The properties of the restriction `σ₁ : V × E → M` of an
equivariant homeomorphism of `G ×_K (V × E)` onto the part of `M` over an open subset of `X`. -/
structure IsTopologicalSlice {G : Type*} [Group G] {M : Type*} [TopologicalSpace M] [MulAction G M]
    {X : Type*} [TopologicalSpace X] (φ : M → X) (K : Subgroup G) {V : Type*} [TopologicalSpace V]
    [MulAction K V] {E : Type*} [TopologicalSpace E] (σ₁ : V × E → M) : Prop where
  continuous : Continuous σ₁
  smul : ∀ (k : K) (v : V) (y : E), σ₁ (k • v, y) = (k : G) • σ₁ (v, y)
  inj : ∀ (g : G) (q q' : V × E), g • σ₁ q = σ₁ q' → ∃ k : K, (k : G) = g ∧ (k • q.1, q.2) = q'
  isOpenMap : IsOpenMap (φ ∘ σ₁)

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
  [CompactSpace G]
  {M : Type u} [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousSMul G M]
  {X : Type*} [TopologicalSpace X] {φ : M → X} {m D : ℕ}
  {C : Type v} [TopologicalSpace C] [ChartedSpace (EuclideanSpace ℝ (Fin D)) C] [MulAction G C]
  [ContMDiffSMul I (𝓡 D) ∞ G C] {K : Subgroup G} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [MulAction K V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {σ : V × E → C} {σ₁ : V × E → M}

/-- **The homeomorphism of tubes given by two slices.** -/
theorem IsProductSlice.exists_tubeMap (hσ : IsProductSlice I (𝓡 D) K σ)
    (hσ₁ : IsTopologicalSlice φ K σ₁) (hφ : IsOrbitMap G φ) (O : Opens C)
    (hO : (O : Set C) = {p | ∃ (g : G) (q : V × E), g • σ q = p}) :
    ∃ κ : O → M, IsOpenEmbedding κ ∧ (∀ (g : G) q (h : g • σ q ∈ O), κ ⟨g • σ q, h⟩ = g • σ₁ q) ∧
      range κ = φ ⁻¹' range (φ ∘ σ₁) := by
  have hmem : ∀ c : O, ∃ p : G × (V × E), p.1 • σ p.2 = c := fun c ↦ by
    obtain ⟨g, q, h⟩ := hO.subset c.2
    exact ⟨(g, q), h⟩
  choose r hr using hmem
  have hwd : ∀ (g g' : G) (q q' : V × E), g • σ q = g' • σ q' → g • σ₁ q = g' • σ₁ q' := by
    intro g g' q q' h
    obtain ⟨k, hk, hkq⟩ := hσ.inj (g'⁻¹ * g) q q' (by rw [mul_smul, h, inv_smul_smul])
    rw [← hkq, hσ₁.smul, hk, smul_smul, mul_inv_cancel_left]
  let κ : O → M := fun c ↦ (r c).1 • σ₁ (r c).2
  have hκ : ∀ (g : G) q (h : g • σ q ∈ O), κ ⟨g • σ q, h⟩ = g • σ₁ q := fun g q h ↦
    hwd _ _ _ _ (hr ⟨g • σ q, h⟩)
  have hinj : Injective κ := by
    intro c c' h
    obtain ⟨k, hk, hkq⟩ := hσ₁.inj ((r c').1⁻¹ * (r c).1) (r c).2 (r c').2
      (by rw [mul_smul, inv_smul_eq_iff]; exact h)
    refine Subtype.ext ?_
    rw [← hr c, ← hr c', ← hkq, hσ.smul, hk, smul_smul, mul_inv_cancel_left]
  have hcont : Continuous κ := by
    refine continuous_iff_continuousAt.2 fun c ↦ ?_
    obtain ⟨U, hU, hpU, a, q, -, -, hac, hqc, hsec⟩ := hσ.exists_lift (r c).1 (r c).2
    have hp := hU.mem_nhds hpU
    rw [hr c] at hp
    have h3 : ContinuousAt (fun p : O ↦ a p • σ₁ (q p)) c :=
      (((hac.contMDiffAt hp).continuousAt.comp continuousAt_subtype_val)).smul
        (hσ₁.continuous.continuousAt.comp
          ((hqc.contMDiffAt hp).continuousAt.comp continuousAt_subtype_val))
    refine h3.congr ?_
    filter_upwards [continuousAt_subtype_val.preimage_mem_nhds hp] with p hpU
    exact hwd _ _ _ _ ((hsec p hpU).trans (hr p).symm)
  refine ⟨κ, .of_continuous_injective_isOpenMap hcont hinj fun A hA ↦ ?_, hκ, ?_⟩
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨c, hcA, rfl⟩
    obtain ⟨A', hA', rfl⟩ := isOpen_induced_iff.1 hA
    -- the pairs near `(g', q)` with `g' σ₁(q) = κ(c)` have their images in `A`
    have h1 : ∀ g' : G, ∀ᶠ z : G × (V × E) × M in 𝓝 (g', (r c).2, κ c),
        z.1 • σ₁ z.2.1 = z.2.2 → z.1 • σ z.2.1 ∈ A' ∩ O := by
      intro g'
      by_cases hg' : g' • σ₁ (r c).2 = κ c
      · have h2 : g' • σ (r c).2 = c := by
          obtain ⟨k, hk, hkq⟩ := hσ₁.inj ((r c).1⁻¹ * g') (r c).2 (r c).2
            (by rw [mul_smul, inv_smul_eq_iff]; exact hg')
          rw [← hr c, ← inv_smul_eq_iff, ← mul_smul, ← hk]
          exact (hσ.smul k _ _).symm.trans (congrArg σ hkq)
        have h3 : ContinuousAt (fun z : G × (V × E) × M ↦ z.1 • σ z.2.1) (g', (r c).2, κ c) :=
          (hσ.contMDiff_smul.continuous.comp
            (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousAt
        filter_upwards [h3.preimage_mem_nhds ((hA'.inter O.2).mem_nhds (by
          change g' • σ (r c).2 ∈ _
          rw [h2]
          exact ⟨hcA, c.2⟩))] with z hz _
        exact hz
      · have h3 : ContinuousAt (fun z : G × (V × E) × M ↦ (z.1 • σ₁ z.2.1, z.2.2))
            (g', (r c).2, κ c) := by
          have := hσ₁.continuous
          fun_prop
        filter_upwards [h3.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hg')]
          with z hz hz'
        exact absurd hz' hz
    have h2 := isCompact_univ.eventually_forall_of_forall_eventually
      (x₀ := ((r c).2, κ c)) (P := fun (z : (V × E) × M) (g : G) ↦
        g • σ₁ z.1 = z.2 → g • σ z.1 ∈ A' ∩ O) fun g _ ↦ by
          have h := (continuous_swap (X := (V × E) × M) (Y := G)).tendsto (((r c).2, κ c), g)
          exact h.eventually (h1 g)
    rw [nhds_prod_eq] at h2
    obtain ⟨B, hB, B', hB', hBB'⟩ := mem_prod_iff.1 h2
    have h3 : φ ⁻¹' (φ ∘ σ₁ '' B) ∈ 𝓝 (κ c) := by
      refine hφ.continuous.continuousAt.preimage_mem_nhds ?_
      have h4 := hσ₁.isOpenMap.image_mem_nhds hB
      rwa [show φ (κ c) = (φ ∘ σ₁) (r c).2 from hφ.map_smul _ _]
    filter_upwards [h3, hB'] with x hx hxB'
    obtain ⟨q, hq, hqx⟩ := hx
    obtain ⟨g, hg⟩ := hφ.exists_smul_eq hqx.symm
    have h5 := hBB' (mk_mem_prod hq hxB') g (mem_univ g) hg
    exact ⟨⟨g • σ q, h5.2⟩, h5.1, (hκ g q h5.2).trans hg⟩
  · ext x
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨(r c).2, (hφ.map_smul _ _).symm⟩
    · rintro ⟨q, hq⟩
      obtain ⟨g, hg⟩ := hφ.exists_smul_eq hq.symm
      have h : g • σ q ∈ O := hO.superset ⟨g, q, rfl⟩
      exact ⟨⟨g • σ q, h⟩, (hκ g q h).trans hg⟩

/-- **Special pieces from slices.** -/
theorem IsProductSlice.nonempty_specialPiece [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless]
    [IsManifold (𝓡 D) ∞ C] [T2Space C] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
    (hC : IsRigidSpecialManifold I G (𝓡 D) C m) (hσ : IsProductSlice I (𝓡 D) K σ)
    (hσ₁ : IsTopologicalSlice φ K σ₁) (hφ : IsOrbitMap G φ)
    (hs : ∀ O ⊆ range (φ ∘ σ₁), IsOpen O → ∀ f : X → ℝ,
      ContMDiffOn (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f O ↔
        ContDiffOn ℝ ∞ (f ∘ φ ∘ σ₁) ((φ ∘ σ₁) ⁻¹' O)) :
    Nonempty (SpecialPiece.{u, v} I G m φ D (range (φ ∘ σ₁))) := by
  let O : Opens C := ⟨{p | ∃ (g : G) (q : V × E), g • σ q = p}, by
    simpa using hσ.isOpen_saturation isOpen_univ⟩
  have hO : ∀ (g : G) (c : C), c ∈ O → g • c ∈ O := by
    rintro g _ ⟨g', q, rfl⟩
    exact ⟨g * g', q, mul_smul g g' _⟩
  obtain ⟨κ, hκ, hκσ, hκr⟩ := hσ.exists_tubeMap hσ₁ hφ O rfl
  let _ := opensMulAction O hO
  have := contMDiffSMul_opens (I := I) (IM := 𝓡 D) O hO
  have hval := isOpenPiece_opens (IM := 𝓡 D) O hO
  obtain ⟨σ', hσ', hσσ'⟩ := hval.exists_isProductSlice hσ fun q ↦
    ⟨⟨σ q, 1, q, one_smul G _⟩, rfl⟩
  have hκσ' : ∀ (g : G) q, κ (g • σ' q) = g • σ₁ q := fun g q ↦ by
    have h : g • σ q ∈ O := ⟨g, q, rfl⟩
    rw [← hκσ g q h]
    exact congrArg κ (Subtype.ext (congrArg (g • ·) (hσσ' q)))
  have hex : ∀ c : O, ∃ (g : G) (q : V × E), g • σ' q = c := by
    rintro ⟨_, g, q, rfl⟩
    exact ⟨g, q, Subtype.ext (congrArg (g • ·) (hσσ' q))⟩
  refine ⟨{ C := O
            κ := κ
            isOpenEmbedding := hκ
            map_smul := fun g c ↦ ?_
            range_eq := hκr
            special := fun c ↦ (hC c.1).imp (hval.isRegularOrbitPoint_iff c).1
              (hval.isRigidSpecialOrbitPoint_iff c).1
            smooth_iff := fun O' hO' hO'o f ↦ ?_ }⟩
  · obtain ⟨g', q, rfl⟩ := hex c
    rw [smul_smul, hκσ', hκσ', mul_smul]
  · rw [hs O' hO' hO'o f]
    have hop : IsOpen ((φ ∘ κ) ⁻¹' O') := hO'o.preimage (hφ.continuous.comp hκ.continuous)
    have hopσ : IsOpen ((φ ∘ σ₁) ⁻¹' O') := hO'o.preimage (hφ.continuous.comp hσ₁.continuous)
    have h1 : ∀ (g : G) q, φ (κ (g • σ' q)) = φ (σ₁ q) := fun g q ↦ by rw [hκσ', hφ.map_smul]
    have h2 : ∀ q, φ (κ (σ' q)) = φ (σ₁ q) := fun q ↦ by simpa using h1 1 q
    constructor
    · intro h c hc
      obtain ⟨g, q, rfl⟩ := hex c
      refine (hσ'.contMDiffAt_of_comp_smul ?_).contMDiffWithinAt
      have h3 : ContMDiffAt 𝓘(ℝ, V × E) 𝓘(ℝ, ℝ) ∞ (f ∘ φ ∘ σ₁) q :=
        ((h.contDiffAt (hopσ.mem_nhds (by rw [mem_preimage, comp_apply, ← h1 g q]; exact hc)))
          ).contMDiffAt
      refine (ContMDiffAt.comp (g := f ∘ φ ∘ σ₁) (f := Prod.snd) (g, q) h3
        contMDiffAt_snd).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
      exact congrArg f (h1 p.1 p.2)
    · intro h
      rw [← contMDiffOn_iff_contDiffOn]
      refine (h.comp hσ'.contMDiff.contMDiffOn fun q hq ↦ ?_).congr fun q _ ↦
        (congrArg f (h2 q)).symm
      rw [mem_preimage, mem_preimage, comp_apply, h2]
      exact hq

end TopComb
