module

public import TopComb.TransformationGroups.SmoothKnots.OrbitStructure
public import TopComb.TransformationGroups.SmoothKnots.FibreDiffeo

/-!
# Base tubes and diffeomorphisms of the orbit space

A tube `ℂⁿ × N` of the fixed point set of a knot manifold over `(X, Σ)` gives a tubular
neighbourhood `κ : (ℝ₊ × ℂ) × N → X` of `Σ` in `X` (G. E. Bredon, *Introduction to Compact
Transformation Groups*, Academic Press, 1972, pp. 334-336).

* `TopComb.IsBaseTube`: these tubular neighbourhoods;
* `TopComb.IsBaseTube.exists_diffeomorph`: families of diffeomorphisms of `ℝ₊ × ℂ` with compact
  support give diffeomorphisms of `X`;
* `TopComb.exists_contMDiff_extension_halfSpace`: extension of smooth maps on `(ℝ₊ × ℂ) × N`.
-/

@[expose] public section

noncomputable section

open Set Function Metric Manifold Topology Module Filter TauCeti Matrix MulAction

open scoped ContDiff Manifold NNReal

namespace TopComb

/-! ### Extension -/

section Extension

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Local extensions at boundary points** of a smooth map on a part of `(ℝ₊ × ℂ) × N`. -/
theorem exists_local_extension_halfSpace {f : (ℝ × ℂ) × N → F} {U : Set ((ℝ × ℂ) × N)}
    (hU : IsOpen U) (hf : ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod J) 𝓘(ℝ, F) ∞ f (U ∩ {q | 0 ≤ q.1.1}))
    {q₀ : (ℝ × ℂ) × N} (hq₀ : q₀ ∈ U) (h0 : 0 ≤ q₀.1.1) :
    ∃ V ∈ 𝓝 q₀, ∃ g : (ℝ × ℂ) × N → F, ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod J) 𝓘(ℝ, F) ∞ g V ∧
      ∀ q ∈ V, 0 ≤ q.1.1 → g q = f q := by
  let c := extChartAt J q₀.2
  let ψ : ℝ × (ℂ × EN) → (ℝ × ℂ) × N := fun z ↦ ((z.1, z.2.1), c.symm z.2.2)
  let T : Set (ℝ × (ℂ × EN)) := {z | z.2.2 ∈ c.target}
  have hT : IsOpen T := (isOpen_extChartAt_target q₀.2).preimage (by fun_prop)
  have hψ : ContMDiffOn 𝓘(ℝ, ℝ × (ℂ × EN)) (𝓘(ℝ, ℝ × ℂ).prod J) ∞ ψ T := by
    refine ContMDiffOn.prodMk ?_ ((contMDiffOn_extChartAt_symm q₀.2).comp ?_ fun z hz ↦ hz)
    · exact (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contMDiff.contMDiffOn
    · exact (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn
  let O : Set (ℝ × (ℂ × EN)) := T ∩ ψ ⁻¹' U
  have hO : IsOpen O := hψ.continuousOn.isOpen_inter_preimage hT hU
  have h1 : ContDiffOn ℝ ∞ ((f ∘ ψ) ∘ Whitney.normSqMap (V := ℝ)) (Whitney.normSqMap ⁻¹' O) := by
    refine ContMDiffOn.contDiffOn ?_
    exact hf.comp (hψ.comp Whitney.contDiff_normSqMap.contMDiff.contMDiffOn fun z hz ↦ hz.1)
      fun z hz ↦ ⟨hz.2, Whitney.normSqMap_nonneg z⟩
  let a : (ℝ × ℂ) × N → ℝ × (ℂ × EN) := fun q ↦ (q.1.1, (q.1.2, c q.2))
  have ha : ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod J) 𝓘(ℝ, ℝ × (ℂ × EN)) ∞ a {q | q.2 ∈ c.source} := by
    refine ContMDiffOn.prodMk_space ?_ (ContMDiffOn.prodMk_space ?_ ?_)
    · exact (contDiff_fst.contMDiff.comp contMDiff_fst).contMDiffOn
    · exact (contDiff_snd.contMDiff.comp contMDiff_fst).contMDiffOn
    · refine ContMDiffOn.comp (t := c.source) ?_ contMDiffOn_snd fun q hq ↦ hq
      change ContMDiffOn _ _ _ (extChartAt J q₀.2) (extChartAt J q₀.2).source
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
  have hψa : ∀ q : (ℝ × ℂ) × N, q.2 ∈ c.source → ψ (a q) = q := fun q hq ↦
    Prod.ext rfl (c.left_inv hq)
  have hcs : IsOpen {q : (ℝ × ℂ) × N | q.2 ∈ c.source} :=
    (isOpen_extChartAt_source q₀.2).preimage continuous_snd
  have hq₀s : q₀.2 ∈ c.source := mem_extChartAt_source q₀.2
  have haO : a q₀ ∈ O := ⟨c.map_source hq₀s, by rw [mem_preimage, hψa q₀ hq₀s]; exact hq₀⟩
  obtain ⟨V, hV, g, hg, hfg⟩ := (Whitney.smoothOnHalf_iff_contDiffOn_comp hO).2 h1 (a q₀) haO h0
  refine ⟨{q | q.2 ∈ c.source} ∩ a ⁻¹' interior V,
    (ha.continuousOn.isOpen_inter_preimage hcs isOpen_interior).mem_nhds
      ⟨hq₀s, mem_interior_iff_mem_nhds.2 hV⟩, g ∘ a,
    (hg.mono interior_subset).contMDiffOn.comp (ha.mono inter_subset_left) fun q hq ↦ hq.2,
    fun q hq hq0 ↦ ?_⟩
  rw [Function.comp_apply, ← hfg (a q) (interior_subset hq.2) hq0, Function.comp_apply, hψa q hq.1]

variable [T2Space N] [SigmaCompactSpace N]

/-- **Extension of smooth maps from the half-space.** A smooth map on the points `(p, y)` of
`(ℝ₊ × ℂ) × N` with `‖p‖ < r` has for every `r' < r` a smooth extension from the points with
`‖p‖ ≤ r'` to `(ℝ × ℂ) × N`. -/
theorem exists_contMDiff_extension_halfSpace {f : (ℝ × ℂ) × N → F} {r r' : ℝ} (hr : r' < r)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod J) 𝓘(ℝ, F) ∞ f {q | ‖q.1‖ < r ∧ 0 ≤ q.1.1}) :
    ∃ g : (ℝ × ℂ) × N → F, ContMDiff (𝓘(ℝ, ℝ × ℂ).prod J) 𝓘(ℝ, F) ∞ g ∧
      ∀ p y, ‖p‖ ≤ r' → 0 ≤ p.1 → g (p, y) = f (p, y) := by
  have hn : Continuous fun q : (ℝ × ℂ) × N ↦ ‖q.1‖ := continuous_norm.comp continuous_fst
  have h1 : Continuous fun q : (ℝ × ℂ) × N ↦ q.1.1 := continuous_fst.comp continuous_fst
  have hcl : IsClosed {q : (ℝ × ℂ) × N | ‖q.1‖ ≤ r' ∧ 0 ≤ q.1.1} :=
    (isClosed_Iic.preimage hn).inter (isClosed_Ici.preimage h1)
  have hU : IsOpen {q : (ℝ × ℂ) × N | ‖q.1‖ < r} := isOpen_Iio.preimage hn
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞))
    (𝓘(ℝ, ℝ × ℂ).prod J)
    (t := fun q : (ℝ × ℂ) × N ↦ {c : F | ‖q.1‖ ≤ r' → 0 ≤ q.1.1 → c = f q}) (fun q ↦ by
      intro a ha b hb s t _ _ hst h1 h2
      rw [ha h1 h2, hb h1 h2, ← add_smul, hst, one_smul]) (by
      intro q
      by_cases hq : ‖q.1‖ ≤ r' ∧ 0 ≤ q.1.1
      · obtain ⟨V, hV, g, hg, hgf⟩ := exists_local_extension_halfSpace hU hf
          (q₀ := q) (hq.1.trans_lt hr) hq.2
        exact ⟨V, hV, g, hg, fun z hz _ h2 ↦ hgf z hz h2⟩
      · exact ⟨_, hcl.isOpen_compl.mem_nhds hq, fun _ ↦ 0, contMDiffOn_const,
          fun z hz h1 h2 ↦ (hz ⟨h1, h2⟩).elim⟩)
  exact ⟨g, g.contMDiff, fun p y h1 h2 ↦ hg (p, y) h1 h2⟩

end Extension

/-! ### Base tubes -/

section BaseTube

variable {n k : ℕ} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X]

/-- **Tubular neighbourhoods of `Σ` in `X`.** The map `κ : (ℝ₊ × ℂ) × N → X` is a diffeomorphism
onto an open subset of `X`, it maps `0 × N` onto `Σ`, and the points over `∂X` are those with
`p₀ = 0` for `p = (p₀, w) ∈ ℝ₊ × ℂ`. -/
structure IsBaseTube (Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)) {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] (κ : (ℝ × ℂ) × N → X) : Prop where
  contMDiffOn :
    ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) (𝓡∂ (k + 2 + 1)) ∞ κ {p | 0 ≤ p.1.1}
  isOpen_image : IsOpen (κ '' {p | 0 ≤ p.1.1})
  exists_inverse : ∃ κ' : X → (ℝ × ℂ) × N,
    ContMDiffOn (𝓡∂ (k + 2 + 1)) (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) ∞ κ' (κ '' {p | 0 ≤ p.1.1}) ∧
      ∀ p : (ℝ × ℂ) × N, 0 ≤ p.1.1 → κ' (κ p) = p
  range_zero : range (fun y : N ↦ κ (0, y)) = Subtype.val '' Z
  mem_boundary_iff : ∀ (p : ℝ × ℂ) (y : N), 0 ≤ p.1 →
    (κ (p, y) ∈ (𝓡∂ (k + 2 + 1)).boundary X ↔ p.1 = 0)

variable {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  {κ : (ℝ × ℂ) × N → X}

/-- The tube of a knot manifold gives a tubular neighbourhood of `Σ`. -/
theorem IsKnotTube.isBaseTube {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
    {φ : M → X} {τ : FramePair n × N → M} (h : IsKnotTube Z φ τ κ) (hφ : IsKnotOrbitMap n Z φ)
    (hn : 2 ≤ n) : IsBaseTube Z κ := by
  refine ⟨h.contMDiffOn_base, h.isOpen_base, h.exists_base_inverse, h.range_zero,
    fun p y hp ↦ ?_⟩
  obtain ⟨v, rfl⟩ := exists_gramTheta_eq hn hp
  have h1 : stabilizer (orthogonalGroup (Fin n) ℝ) (τ (v, y)) =
      stabilizer (orthogonalGroup (Fin n) ℝ) v := by
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff, ← h.map_smul, h.injective.eq_iff, Prod.mk_left_inj]
  have h2 : knotStructure n ((𝓡∂ (k + 2 + 1)).boundary X) (Subtype.val '' Z)
      (κ (gramTheta v, y)) = coneStructure n (pairGram v) := by
    rw [← h.proj_eq, ← hφ.orbitTypeOf_eq, ← orbitTypeOf_framePair hn, orbitTypeOf, orbitTypeOf, h1]
  have h3 : ‖(pairGram v).2‖ ≤ (pairGram v).1 := pairGram_mem v
  have h4 : (gramTheta v).1 = (pairGram v).1 ^ 2 - ‖(pairGram v).2‖ ^ 2 := by
    rw [gramTheta_fst, Complex.normSq_eq_norm_sq]
  have h5 : (gramTheta v).1 = 0 ↔ ‖(pairGram v).2‖ = (pairGram v).1 := by
    rw [h4, sub_eq_zero, eq_comm, pow_left_inj₀ (norm_nonneg _) ((norm_nonneg _).trans h3)
      two_ne_zero]
  have hne : ∀ B A : Set ℕ, (0 : ℕ) ∉ A → knotStructure n B A 0 ≠ OrbitType.mk ⊤ := fun B A hA h ↦
    hA ((knotStructure_eq_top_iff hn).1 h)
  rw [h5]
  constructor
  · intro hb
    refine h3.antisymm (not_lt.1 fun h6 ↦ ?_)
    rw [coneStructure_interior h6, knotStructure] at h2
    split_ifs at h2 with h7
    · refine hne ∅ ∅ (notMem_empty _) (Eq.trans ?_ h2.symm)
      rw [knotStructure, ite_eq_right (notMem_empty _), ite_eq_right (notMem_empty _)]
    · exact orbitType_orthogonalStabilizer_ne hn h2
  · intro h6
    by_contra hb
    have h7 : κ (gramTheta v, y) ∉ Subtype.val '' Z := by
      rintro ⟨z, -, hz⟩
      exact hb (hz ▸ z.2)
    rw [knotStructure, ite_eq_right h7, ite_eq_right hb, coneStructure, ite_eq_left h6] at h2
    split_ifs at h2 with h8
    · refine hne ∅ ∅ (notMem_empty _) (Eq.trans ?_ h2)
      rw [knotStructure, ite_eq_right (notMem_empty _), ite_eq_right (notMem_empty _)]
    · exact orbitType_orthogonalStabilizer_ne hn h2.symm

namespace IsBaseTube

variable (h : IsBaseTube Z κ)

include h

theorem mem_zero (y : N) : κ (0, y) ∈ Subtype.val '' Z := by
  rw [← h.range_zero]
  exact mem_range_self y

/-- The parameter manifold `N` is homeomorphic to `Σ`: it is compact if `Σ` is. -/
theorem compactSpace (hZ : IsCompact (Subtype.val '' Z : Set X)) : CompactSpace N := by
  obtain ⟨κ', hκ', hκκ⟩ := h.exists_inverse
  refine ⟨?_⟩
  have h1 : (fun x ↦ (κ' x).2) '' (Subtype.val '' Z) = univ := by
    refine eq_univ_of_forall fun y ↦ ⟨κ (0, y), h.mem_zero y, ?_⟩
    beta_reduce
    rw [hκκ (0, y) le_rfl]
  rw [← h1]
  refine hZ.image_of_continuousOn (continuous_snd.comp_continuousOn
    (hκ'.continuousOn.mono ?_))
  rw [← h.range_zero]
  rintro _ ⟨y, rfl⟩
  exact ⟨(0, y), le_refl (0 : ℝ), rfl⟩

theorem connectedSpace (hZ : IsConnected (Subtype.val '' Z : Set X)) : ConnectedSpace N := by
  obtain ⟨κ', hκ', hκκ⟩ := h.exists_inverse
  rw [connectedSpace_iff_univ]
  have h1 : (fun x ↦ (κ' x).2) '' (Subtype.val '' Z) = univ := by
    refine eq_univ_of_forall fun y ↦ ⟨κ (0, y), h.mem_zero y, ?_⟩
    beta_reduce
    rw [hκκ (0, y) le_rfl]
  rw [← h1]
  refine hZ.image _ (continuous_snd.comp_continuousOn (hκ'.continuousOn.mono ?_))
  rw [← h.range_zero]
  rintro _ ⟨y, rfl⟩
  exact ⟨(0, y), le_refl (0 : ℝ), rfl⟩

theorem t2Space [T2Space X] : T2Space N := by
  obtain ⟨κ', hκ', hκκ⟩ := h.exists_inverse
  have h1 : Continuous fun y : N ↦ κ (0, y) :=
    h.contMDiffOn.continuousOn.comp_continuous (by fun_prop) fun y ↦ le_refl (0 : ℝ)
  refine T2Space.of_injective_continuous (fun y y' hy ↦ ?_) h1
  have h2 := congrArg κ' hy
  beta_reduce at h2
  rw [hκκ _ (le_refl (0 : ℝ)), hκκ _ (le_refl (0 : ℝ))] at h2
  exact congrArg Prod.snd h2

/-- **Diffeomorphisms of `X` with support in a tubular neighbourhood.** -/
theorem exists_diffeomorph [T2Space X] [CompactSpace N] {ε : ℝ} {F F' : (ℝ × ℂ) × N → ℝ × ℂ}
    (hF : IsFibreDiffeo (𝓡 k) ε F F') :
    ∃ g : X ≃ₘ⟮𝓡∂ (k + 2 + 1), 𝓡∂ (k + 2 + 1)⟯ X,
      (∀ p y, 0 ≤ p.1 → g (κ (p, y)) = κ (F (p, y), y)) ∧
      ∀ x ∈ (Subtype.val '' Z : Set X), g x = x := by
  classical
  obtain ⟨κ', hκ', hκκ⟩ := h.exists_inverse
  let V : Set X := κ '' {p | 0 ≤ p.1.1}
  let g : ((ℝ × ℂ) × N → ℝ × ℂ) → X → X := fun F x ↦
    if x ∈ V then κ (F (κ' x), (κ' x).2) else x
  have hg : ∀ F p y, 0 ≤ p.1 → g F (κ (p, y)) = κ (F (p, y), y) := fun F p y hp ↦ by
    change ite _ _ _ = _
    rw [ite_eq_left ⟨(p, y), hp, rfl⟩, hκκ _ hp]
  -- The maps are the identity off a compact subset of `V`.
  have hsm : ∀ {F F'}, IsFibreDiffeo (𝓡 k) ε F F' →
      ContMDiff (𝓡∂ (k + 2 + 1)) (𝓡∂ (k + 2 + 1)) ∞ (g F) := by
    intro F F' hF x
    by_cases hx : x ∈ V
    · have h1 : ContMDiffOn (𝓡∂ (k + 2 + 1)) (𝓡∂ (k + 2 + 1)) ∞
          (fun x ↦ κ (F (κ' x), (κ' x).2)) V := by
        refine h.contMDiffOn.comp ((hF.contMDiff.comp_contMDiffOn hκ').prodMk
          (contMDiff_snd.comp_contMDiffOn hκ')) ?_
        rintro _ ⟨q, hq, rfl⟩
        change 0 ≤ (F (κ' (κ q))).1
        rw [hκκ q hq]
        exact (hF.nonneg_iff _ _).2 hq
      refine ((h1.congr fun x hx ↦ ?_).contMDiffAt (h.isOpen_image.mem_nhds hx))
      exact ite_eq_left hx
    · let K : Set X := κ '' ({p | ‖p‖ ≤ ε ∧ 0 ≤ p.1} ×ˢ univ)
      have hK : IsCompact K := by
        refine IsCompact.image_of_continuousOn ?_ (h.contMDiffOn.continuousOn.mono
          fun q hq ↦ hq.1.2)
        refine IsCompact.prod ?_ isCompact_univ
        have h2 := (isCompact_closedBall (0 : ℝ × ℂ) ε).inter_right
          (isClosed_le (continuous_const (y := (0 : ℝ))) (continuous_fst (X := ℝ) (Y := ℂ)))
        convert h2 using 1
        ext p
        simp
      have hxK : x ∉ K := fun ⟨q, hq, hqx⟩ ↦ hx ⟨q, hq.1.2, hqx⟩
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with x' hx'
      by_cases hxV : x' ∈ V
      · obtain ⟨⟨p, y⟩, hp, rfl⟩ := hxV
        rw [hg F p y hp, hF.eq_self p y]
        · rfl
        · by_contra h3
          exact hx' ⟨(p, y), ⟨⟨(not_le.1 h3).le, hp⟩, mem_univ y⟩, rfl⟩
      · exact ite_eq_right hxV
  have hinv : ∀ {F F'}, IsFibreDiffeo (𝓡 k) ε F F' → LeftInverse (g F') (g F) := by
    intro F F' hF x
    by_cases hxV : x ∈ V
    · obtain ⟨⟨p, y⟩, hp, rfl⟩ := hxV
      rw [hg F p y hp, hg F' _ y ((hF.nonneg_iff _ _).2 hp), hF.left_inv]
    · have h1 : ∀ F, g F x = x := fun F ↦ ite_eq_right hxV
      rw [h1, h1]
  refine ⟨⟨⟨g F, g F', hinv hF, hinv hF.symm⟩, hsm hF, hsm hF.symm⟩, hg F, ?_⟩
  rw [← h.range_zero]
  rintro _ ⟨y, rfl⟩
  refine (hg F 0 y le_rfl).trans ?_
  rw [hF.map_zero]

end IsBaseTube

end BaseTube

end TopComb
