module

public import TopComb.TransformationGroups.SmoothActions.SmoothTube
public import TopComb.TransformationGroups.SmoothSpecial.OrbitMap

/-!
# Slices of the form `V × E`

Let `K` be a subgroup of the Lie group `G` that acts linearly on `V`, and let `K` act on `V × E`
through the first factor. A smooth tube `G ×_K (V × E) → M` is determined by its restriction
`σ : V × E → M`, `σ(v, y) = φ[e, (v, y)]`. Such a restriction is a **product slice**: a smooth
equivariant map for which `g σ(q) = σ(q')` holds only for `g ∈ K`, `q' = g q`, and for which
`G × (V × E) → M`, `(g, q) ↦ g σ(q)`, has smooth local sections. Smoothness of equivariant maps out
of `M` near the image of `σ` is tested on `V × E`.

* `TopComb.IsProductSlice`: the notion;
* `TopComb.IsProductSlice.exists_lift`: smooth local lifts `p = g(p) σ(q(p))`;
* `TopComb.IsProductSlice.isOpen_saturation`: the set `G σ(O)` is open for open `O`;
* `TopComb.IsProductSlice.contMDiffAt_of_comp`, `TopComb.IsProductSlice.exists_equivariant_map`:
  equivariant maps out of `M`.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology

open scoped ContDiff Manifold

namespace TopComb

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM)
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M]
  (K : Subgroup G) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MulAction K V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Product slices.** The restriction `σ : V × E → M` to the fibre over `K` of a smooth tube
`G ×_K (V × E) → M`, where `K` acts on the first factor. -/
structure IsProductSlice (σ : V × E → M) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, V × E) IM ∞ σ
  smul : ∀ (k : K) (v : V) (y : E), σ (k • v, y) = (k : G) • σ (v, y)
  inj : ∀ (g : G) (q q' : V × E), g • σ q = σ q' → ∃ k : K, (k : G) = g ∧ (k • q.1, q.2) = q'
  exists_section : ∀ q : V × E, ∃ U ∈ 𝓝 (σ q), ∃ s : M → G × (V × E), s (σ q) = (1, q) ∧
    ContMDiffOn IM (I.prod 𝓘(ℝ, V × E)) ∞ s U ∧ ∀ p ∈ U, (s p).1 • σ (s p).2 = p

namespace IsProductSlice

variable {I IM K} {σ : V × E → M}

/-- Points of one orbit have second coordinates that agree, and first coordinates on one orbit. -/
theorem snd_eq (h : IsProductSlice I IM K σ) {g : G} {v v' : V} {y y' : E}
    (hg : g • σ (v, y) = σ (v', y')) : ∃ k : K, (k : G) = g ∧ k • v = v' ∧ y = y' := by
  obtain ⟨k, hk, hq⟩ := h.inj g _ _ hg
  exact ⟨k, hk, congrArg Prod.fst hq, congrArg Prod.snd hq⟩

variable [LieGroup I ∞ G] [ContMDiffSMul I IM ∞ G M]

/-- **Smooth local lifts.** Through every point `(g₀, q₀)` there is a smooth local section
`p ↦ (g(p), q(p))` of `(g, q) ↦ g σ(q)`. -/
theorem exists_lift (h : IsProductSlice I IM K σ) (g₀ : G) (q₀ : V × E) :
    ∃ U : Set M, IsOpen U ∧ g₀ • σ q₀ ∈ U ∧ ∃ (a : M → G) (q : M → V × E),
      a (g₀ • σ q₀) = g₀ ∧ q (g₀ • σ q₀) = q₀ ∧ ContMDiffOn IM I ∞ a U ∧
        ContMDiffOn IM 𝓘(ℝ, V × E) ∞ q U ∧ ∀ p ∈ U, a p • σ (q p) = p := by
  obtain ⟨U, hU, s, hs, hsm, hsec⟩ := h.exists_section q₀
  obtain ⟨U', hU'U, hU', hq⟩ := mem_nhds_iff.1 hU
  have hg : ContMDiff IM IM ∞ (fun p : M ↦ g₀⁻¹ • p) :=
    ContMDiffSMul.contMDiff_const_smul (I := I) (I' := IM) (n := ∞) g₀⁻¹
  have hmaps : MapsTo (fun p : M ↦ g₀⁻¹ • p) ((fun p : M ↦ g₀⁻¹ • p) ⁻¹' U') U := fun p hp ↦ hU'U hp
  have h1 := (hsm.comp hg.contMDiffOn hmaps)
  refine ⟨(fun p : M ↦ g₀⁻¹ • p) ⁻¹' U', hU'.preimage hg.continuous, by simpa using hq,
    fun p ↦ g₀ * (s (g₀⁻¹ • p)).1, fun p ↦ (s (g₀⁻¹ • p)).2, by simp [hs], by simp [hs],
    ?_, ?_, fun p hp ↦ ?_⟩
  · exact contMDiffOn_const.mul (contMDiff_fst.comp_contMDiffOn h1)
  · exact contMDiff_snd.comp_contMDiffOn h1
  · rw [mul_smul, hsec _ (hU'U hp), smul_inv_smul]

omit [LieGroup I ∞ G] in
/-- The map `(g, q) ↦ g σ(q)` is smooth. -/
theorem contMDiff_smul (h : IsProductSlice I IM K σ) :
    ContMDiff (I.prod 𝓘(ℝ, V × E)) IM ∞ (fun p : G × (V × E) ↦ p.1 • σ p.2) :=
  contMDiff_fst.smul (h.contMDiff.comp contMDiff_snd)

/-- The map `(g, q) ↦ g σ(q)` is open. -/
theorem isOpenMap_smul (h : IsProductSlice I IM K σ) :
    IsOpenMap (fun p : G × (V × E) ↦ p.1 • σ p.2) := by
  refine IsOpenMap.of_nhds_le fun p ↦ ?_
  obtain ⟨U, hU, hpU, a, q, ha, hq, hac, hqc, hsec⟩ := h.exists_lift p.1 p.2
  have hp := hU.mem_nhds hpU
  have hc : ContinuousAt (fun m ↦ (a m, q m)) (p.1 • σ p.2) :=
    (hac.contMDiffAt hp).continuousAt.prodMk (hqc.contMDiffAt hp).continuousAt
  intro W hW
  have h1 : Prod.mk (a (p.1 • σ p.2)) (q (p.1 • σ p.2)) = p := Prod.ext ha hq
  rw [ContinuousAt, h1] at hc
  filter_upwards [hc hW, hp] with m hm hmU
  have h2 : a m • σ (q m) ∈ W := hm
  rwa [hsec m hmU] at h2

/-- The saturation `G σ(O)` of an open set is open. -/
theorem isOpen_saturation (h : IsProductSlice I IM K σ) {O : Set (V × E)} (hO : IsOpen O) :
    IsOpen {p : M | ∃ g : G, ∃ q ∈ O, g • σ q = p} := by
  have h1 := h.isOpenMap_smul _ (isOpen_univ.prod hO)
  convert h1 using 1
  ext p
  constructor
  · rintro ⟨g, q, hq, rfl⟩
    exact ⟨(g, q), ⟨mem_univ _, hq⟩, rfl⟩
  · rintro ⟨⟨g, q⟩, hq, rfl⟩
    exact ⟨g, q, hq.2, rfl⟩

section Maps

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- **Smoothness of maps out of `M`** is tested on `G × (V × E)`. -/
theorem contMDiffAt_of_comp_smul (h : IsProductSlice I IM K σ) {f : M → N} {g₀ : G} {q₀ : V × E}
    (hf : ContMDiffAt (I.prod 𝓘(ℝ, V × E)) IN ∞ (fun p : G × (V × E) ↦ f (p.1 • σ p.2))
      (g₀, q₀)) : ContMDiffAt IM IN ∞ f (g₀ • σ q₀) := by
  obtain ⟨U, hU, hpU, a, q, ha, hq, hac, hqc, hsec⟩ := h.exists_lift g₀ q₀
  have hp := hU.mem_nhds hpU
  have h1 : ContMDiffAt IM (I.prod 𝓘(ℝ, V × E)) ∞ (fun m ↦ (a m, q m)) (g₀ • σ q₀) :=
    (hac.contMDiffAt hp).prodMk (hqc.contMDiffAt hp)
  have h2 : ContMDiffAt IM IN ∞ ((fun p : G × (V × E) ↦ f (p.1 • σ p.2)) ∘ fun m ↦ (a m, q m))
      (g₀ • σ q₀) := by
    refine ContMDiffAt.comp _ ?_ h1
    rwa [ha, hq]
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hp] with m hm
  rw [comp_apply, hsec m hm]

variable [MulAction G N] [ContMDiffSMul I IN ∞ G N]

/-- **Smoothness of equivariant maps out of `M`** is tested on the slice. -/
theorem contMDiffAt_of_comp (h : IsProductSlice I IM K σ) {f : M → N}
    (hf : ∀ (g : G) (p : M), f (g • p) = g • f p) {q₀ : V × E}
    (hfσ : ContMDiffAt 𝓘(ℝ, V × E) IN ∞ (f ∘ σ) q₀) (g₀ : G) :
    ContMDiffAt IM IN ∞ f (g₀ • σ q₀) := by
  refine h.contMDiffAt_of_comp_smul ?_
  simp only [hf]
  exact contMDiffAt_fst.smul (ContMDiffAt.comp (g₀, q₀) (g := f ∘ σ) (f := Prod.snd) hfσ
    contMDiffAt_snd)

end Maps

section Modification

variable {N : Type*} [TopologicalSpace N] [MulAction G N] [ContinuousSMul G N]

/-- **Modification of equivariant maps on a tube.** Let `f : M → N` be an equivariant map and let
`f₁ : V × E → N` be a `K`-equivariant map that agrees with `f ∘ σ` off `σ⁻¹(Z)`, where `Z` is a
closed invariant subset of `M` contained in the tube `G σ(V × E)`. Then there is an equivariant map
`f'` with `f' ∘ σ = f₁` that agrees with `f` off `Z`. -/
theorem exists_equivariant_map (h : IsProductSlice I IM K σ) {f : M → N} (hfc : Continuous f)
    (hf : ∀ (g : G) (p : M), f (g • p) = g • f p) {f₁ : V × E → N} (hf₁c : Continuous f₁)
    (hf₁ : ∀ (k : K) (v : V) (y : E), f₁ (k • v, y) = (k : G) • f₁ (v, y)) {Z : Set M}
    (hZ : IsClosed Z) (hZG : ∀ (g : G) (p : M), p ∈ Z → g • p ∈ Z)
    (hZσ : ∀ p ∈ Z, ∃ (g : G) (q : V × E), g • σ q = p) (hff₁ : ∀ q, σ q ∉ Z → f₁ q = f (σ q)) :
    ∃ f' : M → N, Continuous f' ∧ (∀ (g : G) (p : M), f' (g • p) = g • f' p) ∧
      (∀ q, f' (σ q) = f₁ q) ∧ ∀ p ∉ Z, f' p = f p := by
  classical
  let f' : M → N := fun p ↦ if hp : ∃ x : G × (V × E), x.1 • σ x.2 = p then
    hp.choose.1 • f₁ hp.choose.2 else f p
  have h1 (g : G) (q : V × E) : f' (g • σ q) = g • f₁ q := by
    have hp : ∃ x : G × (V × E), x.1 • σ x.2 = g • σ q := ⟨(g, q), rfl⟩
    have h2 : f' (g • σ q) = hp.choose.1 • f₁ hp.choose.2 := dite_eq_left hp
    rw [h2]
    have h3 := hp.choose_spec
    set x := hp.choose
    have h4 : (g⁻¹ * x.1) • σ x.2 = σ q := by rw [mul_smul, h3, inv_smul_smul]
    obtain ⟨k, hk, hkq⟩ := h.inj _ _ _ h4
    rw [← hkq, hf₁, hk, smul_smul, mul_inv_cancel_left]
  have h2 : ∀ p ∉ Z, f' p = f p := fun p hp ↦ by
    by_cases hx : ∃ x : G × (V × E), x.1 • σ x.2 = p
    · obtain ⟨⟨g, q⟩, rfl⟩ := hx
      have hq : σ q ∉ Z := fun hq ↦ hp (hZG g _ hq)
      change f' (g • σ q) = f (g • σ q)
      rw [h1, hff₁ q hq, hf]
    · exact dite_eq_right hx
  refine ⟨f', continuous_iff_continuousAt.2 fun p ↦ ?_, fun g p ↦ ?_, fun q ↦ ?_, h2⟩
  · by_cases hx : ∃ x : G × (V × E), x.1 • σ x.2 = p
    · obtain ⟨⟨g, q⟩, rfl⟩ := hx
      obtain ⟨U, hU, hpU, a, r, ha, hr, hac, hrc, hsec⟩ := h.exists_lift g q
      have hp := hU.mem_nhds hpU
      have h3 : ContinuousAt (fun m ↦ a m • f₁ (r m)) (g • σ q) :=
        (hac.contMDiffAt hp).continuousAt.smul
          (hf₁c.continuousAt.comp (hrc.contMDiffAt hp).continuousAt)
      refine h3.congr ?_
      filter_upwards [hp] with m hm
      rw [← h1, hsec m hm]
    · have hpZ : p ∉ Z := fun hp ↦ hx (by
        obtain ⟨g, q, hq⟩ := hZσ p hp
        exact ⟨(g, q), hq⟩)
      refine hfc.continuousAt.congr ?_
      filter_upwards [hZ.isOpen_compl.mem_nhds hpZ] with m hm
      exact (h2 m hm).symm
  · by_cases hx : ∃ x : G × (V × E), x.1 • σ x.2 = p
    · obtain ⟨⟨g', q⟩, rfl⟩ := hx
      change f' (g • g' • σ q) = g • f' (g' • σ q)
      rw [smul_smul, h1, h1, mul_smul]
    · have hpZ : p ∉ Z := fun hp ↦ hx (by
        obtain ⟨g, q, hq⟩ := hZσ p hp
        exact ⟨(g, q), hq⟩)
      have hpZ' : g • p ∉ Z := fun hp ↦ hpZ (by simpa using hZG g⁻¹ _ hp)
      rw [h2 _ hpZ, h2 _ hpZ', hf]
  · have h3 := h1 1 q
    rwa [one_smul, one_smul] at h3

end Modification

end IsProductSlice

end TopComb
