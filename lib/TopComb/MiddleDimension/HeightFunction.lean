module

public import TopComb.MiddleDimension.LineProduct
public import TopComb.MiddleDimension.GluedMaps
public import TopComb.MiddleDimension.TameFlows
public import DifferentialGeometry.Topology.Manifold.OpenSubtype

@[expose] public section

/-!
# The height function of a replacement in `X × ℝ`

Let `Z` be the replacement of a tube in `X × ℝ` whose points have heights in `(-1, 1)`. There is a
smooth function `f : Z → ℝ` that is equal to the projection to `ℝ` outside of the tube
(`TopComb.MiddleDimension.exists_isHeight`).

* `TopComb.MiddleDimension.IsHeight.levelHomeomorph`: the levels `{f = c}` are copies of `X`, for
  `|c| ≥ 1`;
* `TopComb.MiddleDimension.IsHeight.mfderiv_ne_zero`: these levels are regular;
* `TopComb.MiddleDimension.IsHeight.tameStrip`: the strip `|f| ≤ 1` is tame;
* `TopComb.MiddleDimension.IsHeight.exists_retraction`: the strip is a retract of `Z`.
-/

noncomputable section

open Set Function Topology Manifold Module TauCeti Metric
open TopComb.FramedSurgery

open scoped ContDiff Manifold

namespace TopComb.MiddleDimension

attribute [local instance] lineCharts

variable {E X Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [TopologicalSpace Z]
  [ChartedSpace (E × ℝ) Z] {i l : ℕ}
  {φ : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1)) → X × ℝ}
  {h : IsSphereTube (E := E × ℝ) φ} {s₁ : h.compl → Z}
  {s₂ : EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l → Z}

/-- **Height functions.** The replacement `Z` of a tube in `X × ℝ` whose points have heights in
`(-1, 1)` has a smooth function that is equal to the projection to `ℝ` outside of the part
`‖v‖ < 1` of the tube, and has values in `(-1, 1)` on the inserted part. -/
structure IsHeight (h : IsSphereTube (E := E × ℝ) φ) (s₁ : h.compl → Z)
    (s₂ : EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l → Z) (f : Z → ℝ) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ) ∞ f
  apply_left : ∀ x : h.compl, (∀ p, φ p = x → 1 ≤ ‖p.2‖) → f (s₁ x) = (x : X × ℝ).2
  apply_right : ∀ q, ‖q.1‖ ≤ 1 → |f (s₂ q)| < 1

/-- **Existence of height functions.** -/
theorem exists_isHeight [FiniteDimensional ℝ E] [T2Space Z] [SigmaCompactSpace Z]
    [IsManifold 𝓘(ℝ, E × ℝ) ∞ Z] (r : IsReplacement h s₁ s₂) (hφ : ∀ p, |(φ p).2| < 1) :
    ∃ f : Z → ℝ, IsHeight h s₁ s₂ f := by
  let D : Set Z := s₂ '' (closedBall 0 (1 / 2) ×ˢ univ)
  let D' : Set Z := s₂ '' (ball 0 1 ×ˢ univ)
  have hD : IsClosed D := (((isCompact_closedBall _ _).prod isCompact_univ).image
    r.isOpenEmbedding_right.continuous).isClosed
  have hD' : IsOpen D' := r.isOpenEmbedding_right.isOpenMap _ (isOpen_ball.prod isOpen_univ)
  have hDD : D ⊆ D' := image_mono (prod_mono (closedBall_subset_ball (by norm_num)) subset_rfl)
  obtain ⟨χ, hχ₀, hχ₁, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, E × ℝ) hD
    hD'.isClosed_compl (disjoint_compl_right_iff_subset.2 hDD)
  let τ : Z → ℝ := extend s₁ (fun x ↦ (x : X × ℝ).2) fun _ ↦ 0
  have hτ (x) : τ (s₁ x) = (x : X × ℝ).2 := r.isOpenEmbedding_left.injective.extend_apply _ _ _
  refine ⟨fun z ↦ χ z * τ z, ⟨fun z ↦ ?_, fun x hx ↦ ?_, fun q hq ↦ ?_⟩⟩
  · by_cases hz : z ∈ range s₁
    · obtain ⟨x, rfl⟩ := hz
      refine (χ.contMDiff _).mul ?_
      refine ((r.isLocalDiffeomorph_left x).contMDiffAt_comp_iff (g := τ) le_rfl).1 ?_
      exact ((contMDiff_line_snd (E := E) (X := X)).contMDiffAt.comp x
        contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq (.of_forall hτ)
    · obtain ⟨q, rfl⟩ := (r.mem_range_or z).resolve_left hz
      have hq : q.1 = 0 := by
        by_contra h0
        have h1 : (polarInv i l q).2 ≠ 0 := polarMap_fst_ne_zero (p := q.swap) h0
        have h2 : polarMap i l (polarInv i l q) = q :=
          congrArg Prod.swap (polarInv_polarMap (p := q.swap) h0)
        exact hz ⟨h.toCompl (polarInv i l q), (r.left_toCompl h1).trans (congrArg s₂ h2)⟩
      refine contMDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      have hU : IsOpen (s₂ '' (ball 0 (1 / 2) ×ˢ univ)) :=
        r.isOpenEmbedding_right.isOpenMap _ (isOpen_ball.prod isOpen_univ)
      filter_upwards [hU.mem_nhds ⟨q, ⟨by simp [hq], mem_univ _⟩, rfl⟩] with w hw
      have h1 : χ w = 0 := hχ₀ (image_mono (prod_mono ball_subset_closedBall subset_rfl) hw)
      rw [h1, zero_mul]
  · have h1 : χ (s₁ x) = 1 := hχ₁ fun ⟨q, hq, hqx⟩ ↦ by
      obtain ⟨p, hp, hpx, rfl⟩ := (r.eq_iff x q).1 hqx.symm
      have h2 := mem_ball_zero_iff.1 hq.1
      rw [norm_polarMap_fst] at h2
      exact (hx p hpx).not_gt h2
    change χ (s₁ x) * τ (s₁ x) = _
    rw [h1, one_mul, hτ]
  · have h1 := hχ (s₂ q)
    by_cases hz : s₂ q ∈ range s₁
    · obtain ⟨x, hx⟩ := hz
      obtain ⟨p, -, hp, -⟩ := (r.eq_iff x q).1 hx
      rw [← hx, hτ, ← hp, abs_mul, abs_of_nonneg (hx ▸ h1.1)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hx ▸ h1.2)).trans_lt (hφ p)
    · have h2 : τ (s₂ q) = 0 := extend_apply' _ _ _ hz
      rw [h2, mul_zero, abs_zero]
      exact one_pos

section Properties

variable {f : Z → ℝ}

/-- The regular part of `Z`, where the height is the projection to `ℝ`. -/
theorem IsHeight.exists_left (r : IsReplacement h s₁ s₂) (hf : IsHeight h s₁ s₂ f) {z : Z}
    (hz : 1 ≤ |f z|) : ∃ x : h.compl, s₁ x = z ∧ ∀ p, φ p = x → 1 ≤ ‖p.2‖ :=
  (r.exists_or z).resolve_right fun ⟨q, hq, hq'⟩ ↦ (hq ▸ hf.apply_right q hq').not_ge hz

theorem mem_compl_of_height (hφ : ∀ p, |(φ p).2| < 1) (x : X) {c : ℝ} (hc : 1 ≤ |c|) :
    (x, c) ∈ h.compl :=
  h.mem_compl_of_notMem_range fun ⟨p, hp⟩ ↦ (hφ p).not_ge (by rw [hp]; exact hc)

/-- The inclusion of `X × c` in `Z`, for `|c| ≥ 1`. -/
def heightSlice (h : IsSphereTube (E := E × ℝ) φ) (s₁ : h.compl → Z) (hφ : ∀ p, |(φ p).2| < 1)
    {c : ℝ} (hc : 1 ≤ |c|) (x : X) : Z := s₁ ⟨(x, c), mem_compl_of_height hφ x hc⟩

theorem IsHeight.height_slice (hf : IsHeight h s₁ s₂ f) (hφ : ∀ p, |(φ p).2| < 1) {c : ℝ}
    (hc : 1 ≤ |c|) (x : X) : f (heightSlice h s₁ hφ hc x) = c :=
  hf.apply_left _ fun p hp ↦ ((hφ p).not_ge (by rw [hp]; exact hc)).elim

theorem isEmbedding_heightSlice (r : IsReplacement h s₁ s₂) (hφ : ∀ p, |(φ p).2| < 1) {c : ℝ}
    (hc : 1 ≤ |c|) : IsEmbedding (heightSlice h s₁ hφ hc) :=
  r.isOpenEmbedding_left.isEmbedding.comp
    ((isEmbedding_prodMkLeft c).codRestrict (h.compl : Set (X × ℝ)) _)

theorem IsHeight.range_slice (r : IsReplacement h s₁ s₂) (hf : IsHeight h s₁ s₂ f)
    (hφ : ∀ p, |(φ p).2| < 1) {c : ℝ} (hc : 1 ≤ |c|) :
    range (heightSlice h s₁ hφ hc) = f ⁻¹' {c} := by
  refine Subset.antisymm (range_subset_iff.2 (hf.height_slice hφ hc)) fun z hz ↦ ?_
  have hz' : f z = c := hz
  obtain ⟨x, rfl, hx⟩ := hf.exists_left r (hz'.symm ▸ hc)
  refine ⟨x.1.1, congrArg s₁ (Subtype.ext (Prod.ext rfl ?_))⟩
  exact ((hf.apply_left x hx).symm.trans hz').symm

/-- The level `{f = c}` is homeomorphic to `X`, for `|c| ≥ 1`. -/
def IsHeight.levelHomeomorph (r : IsReplacement h s₁ s₂) (hf : IsHeight h s₁ s₂ f)
    (hφ : ∀ p, |(φ p).2| < 1) {c : ℝ} (hc : 1 ≤ |c|) : X ≃ₜ (f ⁻¹' {c} : Set Z) :=
  (isEmbedding_heightSlice r hφ hc).toHomeomorph.trans
    (Homeomorph.setCongr (hf.range_slice r hφ hc))

theorem IsHeight.coe_levelHomeomorph (r : IsReplacement h s₁ s₂) (hf : IsHeight h s₁ s₂ f)
    (hφ : ∀ p, |(φ p).2| < 1) {c : ℝ} (hc : 1 ≤ |c|) (x : X) :
    (hf.levelHomeomorph r hφ hc x : Z) = heightSlice h s₁ hφ hc x := rfl

/-- The differential of the height is the coordinate of `ℝ` outside of the part `‖v‖ ≤ 1` of the
tube. -/
theorem IsHeight.mfderiv_left (r : IsReplacement h s₁ s₂) (hf : IsHeight h s₁ s₂ f) {x : h.compl}
    (hx : (x : X × ℝ) ∉ φ '' (univ ×ˢ closedBall 0 1)) (ζ : E × ℝ) :
    (mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ) f (s₁ x)
      (mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) s₁ x ζ) : ℝ) = ζ.2 := by
  have hs := (r.isLocalDiffeomorph_left.contMDiff x).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp x ((hf.contMDiff (s₁ x)).mdifferentiableAt (by simp)) hs
  have hC : IsClosed (φ '' (univ ×ˢ closedBall 0 1)) :=
    h.isClosed_image (isCompact_univ.prod (isCompact_closedBall _ _))
  have hO : (fun y : h.compl ↦ f (s₁ y)) =ᶠ[𝓝 x] fun y ↦ (y : X × ℝ).2 := by
    filter_upwards [(hC.isOpen_compl.preimage continuous_subtype_val).mem_nhds hx] with y hy
    refine hf.apply_left y fun p hp ↦ ?_
    by_contra hp'
    exact hy ⟨p, ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_le.1 hp').le⟩, hp⟩
  have h2 := hO.mfderiv_eq (I := 𝓘(ℝ, E × ℝ)) (I' := 𝓘(ℝ, ℝ))
  have hv := DifferentialGeometry.hasMFDerivAt_subtype_val (I := 𝓘(ℝ, E × ℝ)) h.compl x
  have h3 := (((contMDiff_line_snd (E := E) (X := X)) (x : X × ℝ)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp x hv
  refine (DFunLike.congr_fun h1 ζ).symm.trans ((DFunLike.congr_fun h2 ζ).trans ?_)
  exact (DFunLike.congr_fun h3.mfderiv ζ).trans (mfderiv_line_snd _ ζ)

theorem IsHeight.notMem_tube (r : IsReplacement h s₁ s₂) (hf : IsHeight h s₁ s₂ f) {x : h.compl}
    (hx : 1 ≤ |f (s₁ x)|) : (x : X × ℝ) ∉ φ '' (univ ×ˢ closedBall 0 1) := by
  rintro ⟨p, ⟨-, hp⟩, hpx⟩
  have h0 : p.2 ≠ 0 := h.apply_mem_compl.1 (hpx ▸ x.2)
  have h3 : s₁ x = s₂ (polarMap i l p) := (r.eq_iff _ _).2 ⟨p, h0, hpx, rfl⟩
  refine (hf.apply_right (polarMap i l p) ?_).not_ge (h3 ▸ hx)
  rw [norm_polarMap_fst]
  exact mem_closedBall_zero_iff.1 hp

/-- The levels `{f = c}` are regular, for `|c| ≥ 1`. -/
theorem IsHeight.mfderiv_ne_zero (r : IsReplacement h s₁ s₂) (hf : IsHeight h s₁ s₂ f)
    {z : Z} (hz : 1 ≤ |f z|) : mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ) f z ≠ 0 := by
  obtain ⟨x, rfl, -⟩ := hf.exists_left r hz
  intro h0
  have h1 := hf.mfderiv_left r (hf.notMem_tube r hz) (0, 1)
  rw [h0] at h1
  exact zero_ne_one (α := ℝ) h1

/-! ### Tameness -/

omit [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The translation of the points of `X × ℝ` by `-ψ(x) s`. -/
theorem isConstantOnTube_flow {ψ : X → ℝ} (hψ : ∀ p, ψ (φ p).1 = 0) :
    IsConstantOnTube φ fun q : ℝ × (X × ℝ) ↦ (q.2.1, q.2.2 - ψ q.2.1 * q.1) := by
  refine ⟨fun a p ↦ Prod.ext rfl (by simp [hψ]), fun a x hx ⟨p, hp⟩ ↦ hx ⟨p, ?_⟩⟩
  replace hp : φ p = (x.1, x.2 - ψ x.1 * a) := hp
  have h1 : (φ p).1 = x.1 := by rw [hp]
  have h2 : (φ p).2 = x.2 - ψ x.1 * a := by rw [hp]
  exact Prod.ext h1 (by rw [h2, ← h1, hψ, zero_mul, sub_zero])

/-- **The strip `|f| ≤ 1` is tame.** -/
theorem IsHeight.tameStrip [FiniteDimensional ℝ E] [SigmaCompactSpace X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [T2Space Z] [IsManifold 𝓘(ℝ, E × ℝ) ∞ Z] (r : IsReplacement h s₁ s₂)
    (hf : IsHeight h s₁ s₂ f) {K : Set (X × ℝ)} (hK : IsCompact K) (hφ : range φ ⊆ K) :
    DifferentialGeometry.Topology.TameStrip 𝓘(ℝ, E × ℝ) f (-1) 1 := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨K', hK', hKK⟩ := exists_compact_superset (hK.image continuous_fst)
  obtain ⟨ψ, hψ₀, hψ₁, hψ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, E)
    (hK.image continuous_fst).isClosed isOpen_interior.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hKK)
  have h0 (p) : ψ (φ p).1 = 0 := hψ₀ ⟨φ p, hφ (mem_range_self p), rfl⟩
  let Ψ : ℝ × (X × ℝ) → X × ℝ := fun q ↦ (q.2.1, q.2.2 - ψ q.2.1 * q.1)
  have hΨ : IsConstantOnTube φ Ψ := isConstantOnTube_flow h0
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × ℝ)) 𝓘(ℝ, E × ℝ) ∞ Ψ := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × ℝ)) 𝓘(ℝ, E) ∞ fun q : ℝ × (X × ℝ) ↦ q.2.1 :=
      contMDiff_line_fst.comp contMDiff_snd
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × ℝ)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × (X × ℝ) ↦ q.2.2 :=
      (contMDiff_line_snd (E := E)).comp contMDiff_snd
    exact fun q ↦ contMDiffAt_to_line_iff.2
      ⟨h1 q, (h2 q).sub (((ψ.contMDiff.comp h1) q).mul (contMDiff_fst q))⟩
  let L : Set (X × ℝ) := (K' ×ˢ Icc (-1) 1) \ φ '' (univ ×ˢ ball 0 1)
  have hL : IsCompact L := (hK'.prod isCompact_Icc).diff
    (h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball))
  have hL' : L ⊆ range (Subtype.val : h.compl → X × ℝ) := fun x hx ↦ by
    refine ⟨⟨x, fun ⟨y, hy⟩ ↦ hx.2 ⟨(y, 0), ⟨mem_univ _, by simp⟩, hy⟩⟩, rfl⟩
  let D : Set Z := s₂ '' (closedBall 0 1 ×ˢ univ) ∪ s₁ '' (Subtype.val ⁻¹' L)
  have hD : IsCompact D :=
    (((isCompact_closedBall _ _).prod isCompact_univ).image
      r.isOpenEmbedding_right.continuous).union
      ((IsInducing.subtypeVal.isCompact_preimage' hL hL').image r.isOpenEmbedding_left.continuous)
  refine tameStrip_of_flow (G := glue h s₁ hΨ) (contMDiff_glue hΨ r hc) (fun z ↦ ?_)
    (fun s t z ↦ ?_) hf.contMDiff hD hD.isClosed fun z hz ↦ ?_
  · rcases r.mem_range_or z with ⟨x, rfl⟩ | ⟨q, rfl⟩
    · refine (glue_left hΨ r 0 x).trans (congrArg s₁ (Subtype.ext (Prod.ext rfl ?_)))
      exact (congrArg (_ - ·) (mul_zero _)).trans (sub_zero _)
    · exact glue_right hΨ r 0 q
  · rcases r.mem_range_or z with ⟨x, rfl⟩ | ⟨q, rfl⟩
    · rw [glue_left hΨ r, glue_left hΨ r, glue_left hΨ r]
      refine congrArg s₁ (Subtype.ext (Prod.ext rfl ?_))
      change _ - ψ _ * _ = _ - ψ _ * _ - ψ _ * _
      ring
    · rw [glue_right hΨ r, glue_right hΨ r, glue_right hΨ r]
  · obtain ⟨x, rfl, hx⟩ := (r.exists_or z).resolve_right fun ⟨q, hq, hq'⟩ ↦
      hz (.inl ⟨q, ⟨mem_closedBall_zero_iff.2 hq', mem_univ _⟩, hq⟩)
    have hfx := hf.apply_left x hx
    refine ⟨ψ (x : X × ℝ).1, (hψ _).1, (hψ _).2, fun hx' ↦ hψ₁ fun hx₂ ↦ ?_, fun s ↦ ?_⟩
    · refine hz (.inr ⟨x, ⟨⟨interior_subset hx₂, hfx ▸ hx'⟩, ?_⟩, rfl⟩)
      rintro ⟨p, ⟨-, hp⟩, hpx⟩
      exact (hx p hpx).not_gt (mem_ball_zero_iff.1 hp)
    · rw [glue_left hΨ r, hfx]
      refine hf.apply_left _ fun p hp ↦ hx p ?_
      by_contra hp'
      have h5 := hΨ.apply_of_mem s (mem_range_self p)
      by_cases h6 : (x : X × ℝ) ∈ range φ
      · exact hp' (hp.trans (hΨ.apply_of_mem s h6))
      · exact hΨ.notMem s _ h6 ⟨p, hp⟩

/-! ### The retraction to the strip -/

omit [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem isConstantOnTube_clamp (hφ : ∀ p, |(φ p).2| < 1) :
    IsConstantOnTube φ fun q : Unit × (X × ℝ) ↦ (q.2.1, max (-1) (min 1 q.2.2)) := by
  have h1 (t : ℝ) (ht : |t| < 1) : max (-1) (min 1 t) = t := by
    rw [min_eq_right (abs_lt.1 ht).2.le, max_eq_right (abs_lt.1 ht).1.le]
  refine ⟨fun a p ↦ Prod.ext rfl (h1 _ (hφ p)), fun a x hx ⟨p, hp⟩ ↦ hx ⟨p, ?_⟩⟩
  replace hp : φ p = (x.1, max (-1) (min 1 x.2)) := hp
  have h2 := hφ p
  rw [hp] at h2 ⊢
  refine Prod.ext rfl ?_
  rcases le_total x.2 (-1) with h3 | h3
  · have h4 : max (-1) (min 1 x.2) = -1 := by
      rw [min_eq_right (h3.trans (by norm_num)), max_eq_left h3]
    norm_num [h4] at h2
  rcases le_total 1 x.2 with h5 | h5
  · have h4 : max (-1) (min 1 x.2) = 1 := by
      rw [min_eq_left h5, max_eq_right (by norm_num)]
    norm_num [h4] at h2
  · change max (-1) (min 1 x.2) = x.2
    rw [min_eq_right h5, max_eq_right h3]

/-- **The strip `|f| ≤ 1` is a retract of `Z`.** -/
theorem IsHeight.exists_retraction (r : IsReplacement h s₁ s₂) (hf : IsHeight h s₁ s₂ f)
    (hφ : ∀ p, |(φ p).2| < 1) :
    ∃ ρ : C(Z, f ⁻¹' Icc (-1) 1), ∀ z : f ⁻¹' Icc (-1) 1, ρ z = z := by
  let Ψ : Unit × (X × ℝ) → X × ℝ := fun q ↦ (q.2.1, max (-1) (min 1 q.2.2))
  have hΨ : IsConstantOnTube φ Ψ := isConstantOnTube_clamp hφ
  have hc : Continuous Ψ := by fun_prop
  have h1 (z : Z) : glue h s₁ hΨ ((), z) ∈ f ⁻¹' Icc (-1) 1 ∧
      (f z ∈ Icc (-1) 1 → glue h s₁ hΨ ((), z) = z) := by
    rcases r.exists_or z with ⟨x, rfl, hx⟩ | ⟨q, rfl, hq⟩
    · rw [glue_left hΨ r, hf.apply_left x hx]
      constructor
      · have h2 : f (s₁ ⟨Ψ ((), x), hΨ.mem_compl () x⟩) = max (-1) (min 1 (x : X × ℝ).2) := by
          refine hf.apply_left _ fun p hp ↦ hx p ?_
          by_cases h6 : (x : X × ℝ) ∈ range φ
          · exact hp.trans (hΨ.apply_of_mem () h6)
          · exact (hΨ.notMem () _ h6 ⟨p, hp⟩).elim
        change f _ ∈ Icc (-1 : ℝ) 1
        rw [h2]
        exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      · intro h3
        refine congrArg s₁ (Subtype.ext (Prod.ext rfl ?_))
        change max (-1) (min 1 (x : X × ℝ).2) = _
        rw [min_eq_right h3.2, max_eq_right h3.1]
    · rw [glue_right hΨ r]
      exact ⟨abs_le.1 (hf.apply_right q hq).le, fun _ ↦ rfl⟩
  refine ⟨⟨fun z ↦ ⟨glue h s₁ hΨ ((), z), (h1 z).1⟩, ?_⟩, fun z ↦ Subtype.ext ((h1 z).2 z.2)⟩
  exact ((continuous_glue hΨ r hc).comp (by fun_prop)).subtype_mk _


end Properties

end TopComb.MiddleDimension
