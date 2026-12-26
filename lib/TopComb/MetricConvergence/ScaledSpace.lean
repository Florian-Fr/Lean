module

public import TopComb.GromovHausdorff.SpaceTopology
public import TopComb.MetricConvergence.ApproxIsometry
public import Mathlib.Topology.MetricSpace.DilationEquiv

/-!
# Scaled metric spaces

For a metric space `X` and a real number `c`, the space `cX` is the set `X` with all distances
multiplied by `c`. Here `ScaledSpace c X` is a type synonym of `X` whose distance is
`|c| * dist x y`, so that it is a pseudometric space for every real number `c`; it is a metric space
for `c ≠ 0`, which is asked as an instance `[NeZero c]`. A family of scaled spaces such as
`fun c : ℝ ↦ ScaledSpace c X` is therefore defined for all `c`, without a hypothesis.

## Main definitions

* `ScaledSpace c X`, with the identity map `toScaled c : X ≃ ScaledSpace c X`; `dist_toScaled`.
* `mapScaled c f : ScaledSpace c X → ScaledSpace c Y` for a map `f : X → Y`.
* `scaledHomeomorph`, `scaledDilationEquiv`: the identity map for `c ≠ 0`.
* `scaledOne`, `scaledScaled`, `scaledCongr`, `normedScaled`: the isometries `1X ≃ X`,
  `c(dX) ≃ (cd)X`, `cX ≃ cY` for `X ≃ Y`, and `E ≃ cE` for a normed space `E`.

## Main results

* `closedBall_toScaled`, `ball_toScaled`, `diam_scaledSpace`; instances for compact, proper,
  complete, bounded, nonempty and finite spaces.
* `IsApproxIsometry.mapScaled`: an `ε`-isometry `X → Y` is a `|c|ε`-isometry `cX → cY`.
* `correspondenceEGHDist_scaledSpace`: `d_GH(cX, cY) = |c| d_GH(X, Y)` for all metric spaces and
  `c ≠ 0`. `correspondenceEGHDist_scaledSpace_scaledSpace_le`: for a bounded space
  `d_GH(cX, dX) ≤ |c - d| diam X / 2`.
* `toGHSpace_scaledSpace`: for compact spaces this is the scaling `TopComb.GHSpace.scale` of the
  Gromov–Hausdorff space.
-/

@[expose] public section

open Filter Metric Set Topology GromovHausdorff
open scoped ENNReal NNReal

namespace TopComb.MetricConvergence

variable {X Y : Type*}

/-! ### Definition -/

/-- The **scaled space** `cX`: the set `X` with all distances multiplied by `|c|`. -/
@[nolint unusedArguments]
def ScaledSpace (_c : ℝ) (X : Type*) : Type _ := X

/-- The identity map from `X` to the scaled space `cX`. -/
def toScaled (c : ℝ) : X ≃ ScaledSpace c X := Equiv.refl X

/-- The map `cX → cY` given by a map `f : X → Y`. -/
def mapScaled (c : ℝ) (f : X → Y) (x : ScaledSpace c X) : ScaledSpace c Y :=
  toScaled c (f ((toScaled c).symm x))

variable (c d : ℝ)

@[simp]
theorem mapScaled_toScaled (f : X → Y) (x : X) :
    mapScaled c f (toScaled c x) = toScaled c (f x) := rfl

@[simp]
theorem toScaled_symm_mapScaled (f : X → Y) (x : ScaledSpace c X) :
    (toScaled c).symm (mapScaled c f x) = f ((toScaled c).symm x) := rfl

theorem mapScaled_id : mapScaled c (id : X → X) = id := rfl

theorem mapScaled_comp {Z : Type*} (g : Y → Z) (f : X → Y) :
    mapScaled c (g ∘ f) = mapScaled c g ∘ mapScaled c f := rfl

instance [Nonempty X] : Nonempty (ScaledSpace c X) := (toScaled c).nonempty_congr.1 ‹_›

instance [Finite X] : Finite (ScaledSpace c X) := Finite.of_equiv X (toScaled c)

instance [Subsingleton X] : Subsingleton (ScaledSpace c X) := (toScaled c).symm.subsingleton

instance [Nontrivial X] : Nontrivial (ScaledSpace c X) := (toScaled c).symm.nontrivial

section Pseudo

variable [PseudoMetricSpace X] [PseudoMetricSpace Y]

instance : PseudoMetricSpace (ScaledSpace c X) where
  dist x y := |c| * dist ((toScaled c).symm x) ((toScaled c).symm y)
  dist_self x := by simp
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (abs_nonneg c)

theorem dist_scaledSpace (x y : ScaledSpace c X) :
    dist x y = |c| * dist ((toScaled c).symm x) ((toScaled c).symm y) := rfl

@[simp]
theorem dist_toScaled (x y : X) : dist (toScaled c x) (toScaled c y) = |c| * dist x y := rfl

theorem edist_toScaled (x y : X) : edist (toScaled c x) (toScaled c y) = ‖c‖ₑ * edist x y := by
  rw [edist_dist, edist_dist, dist_toScaled, ENNReal.ofReal_mul (abs_nonneg c),
    Real.eNorm_eq_ofReal_abs]

theorem lipschitzWith_toScaled : LipschitzWith ‖c‖₊ (toScaled c : X → ScaledSpace c X) :=
  fun x y ↦ (edist_toScaled c x y).le

theorem continuous_toScaled : Continuous (toScaled c : X → ScaledSpace c X) :=
  (lipschitzWith_toScaled c).continuous

instance [CompactSpace X] : CompactSpace (ScaledSpace c X) :=
  (toScaled c).surjective.compactSpace (continuous_toScaled c)

instance [BoundedSpace X] : BoundedSpace (ScaledSpace c X) := by
  refine ⟨isBounded_iff.2 ⟨|c| * diam (univ : Set X), fun _ _ _ _ ↦ ?_⟩⟩
  exact mul_le_mul_of_nonneg_left
    (dist_le_diam_of_mem (Bornology.IsBounded.all univ) (mem_univ _) (mem_univ _)) (abs_nonneg c)

end Pseudo

instance [NeZero c] [MetricSpace X] : MetricSpace (ScaledSpace c X) where
  eq_of_dist_eq_zero h := (toScaled c).symm.injective <| dist_eq_zero.1 <|
    (mul_eq_zero.1 h).resolve_left (abs_ne_zero.2 (NeZero.ne c))

section Pseudo

variable [PseudoMetricSpace X] [PseudoMetricSpace Y] {c d}

/-! ### The identity map -/

/-- For `c ≠ 0` the identity map `X → cX` is a dilation. -/
noncomputable def scaledDilationEquiv (hc : c ≠ 0) : X ≃ᵈ ScaledSpace c X where
  toEquiv := toScaled c
  edist_eq' := ⟨‖c‖₊, by simpa using hc, edist_toScaled c⟩

/-- For `c ≠ 0` the identity map `X → cX` is a homeomorphism. -/
noncomputable def scaledHomeomorph (hc : c ≠ 0) : X ≃ₜ ScaledSpace c X :=
  (scaledDilationEquiv hc).toHomeomorph

@[simp]
theorem coe_scaledDilationEquiv (hc : c ≠ 0) :
    ⇑(scaledDilationEquiv hc : X ≃ᵈ ScaledSpace c X) = toScaled c := rfl

@[simp]
theorem coe_scaledHomeomorph (hc : c ≠ 0) :
    ⇑(scaledHomeomorph hc : X ≃ₜ ScaledSpace c X) = toScaled c := rfl

@[simp]
theorem coe_scaledHomeomorph_symm (hc : c ≠ 0) :
    ⇑(scaledHomeomorph hc : X ≃ₜ ScaledSpace c X).symm = (toScaled c).symm := rfl

theorem isUniformInducing_toScaled (hc : c ≠ 0) :
    IsUniformInducing (toScaled c : X → ScaledSpace c X) :=
  Dilation.isUniformInducing (scaledDilationEquiv hc : X ≃ᵈ ScaledSpace c X)

theorem closedBall_toScaled (hc : c ≠ 0) (x : X) (r : ℝ) :
    closedBall (toScaled c x) r = toScaled c '' closedBall x (r / |c|) := by
  rw [Equiv.image_eq_preimage_symm]
  ext y
  rw [mem_closedBall, mem_preimage, mem_closedBall, le_div_iff₀ (abs_pos.2 hc), mul_comm]
  rfl

theorem ball_toScaled (hc : c ≠ 0) (x : X) (r : ℝ) :
    ball (toScaled c x) r = toScaled c '' ball x (r / |c|) := by
  rw [Equiv.image_eq_preimage_symm]
  ext y
  rw [mem_ball, mem_preimage, mem_ball, lt_div_iff₀ (abs_pos.2 hc), mul_comm]
  rfl

theorem isCompact_image_toScaled_iff (hc : c ≠ 0) {s : Set X} :
    IsCompact (toScaled c '' s) ↔ IsCompact s :=
  (scaledHomeomorph hc).isCompact_image

instance [NeZero c] [ProperSpace X] : ProperSpace (ScaledSpace c X) := by
  refine ⟨fun x r ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (toScaled c).surjective x
  rw [closedBall_toScaled (NeZero.ne c)]
  exact (isCompact_closedBall _ _).image (continuous_toScaled c)

instance [NeZero c] [CompleteSpace X] : CompleteSpace (ScaledSpace c X) :=
  (isUniformInducing_toScaled (NeZero.ne c)).completeSpace_congr
    (toScaled c).surjective |>.1 ‹_›

theorem ediam_image_toScaled (c : ℝ) (s : Set X) :
    ediam (toScaled c '' s) = ‖c‖ₑ * ediam s := by
  simp only [ediam, iSup_image, edist_toScaled, ENNReal.mul_iSup]

theorem diam_image_toScaled (c : ℝ) (s : Set X) : diam (toScaled c '' s) = |c| * diam s := by
  rw [diam, ediam_image_toScaled, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs, diam]

theorem diam_scaledSpace (c : ℝ) :
    diam (univ : Set (ScaledSpace c X)) = |c| * diam (univ : Set X) := by
  rw [← diam_image_toScaled, image_univ_of_surjective (toScaled c).surjective]

/-! ### Isometries -/

/-- Scaling by one changes nothing. -/
def scaledOne : ScaledSpace 1 X ≃ᵢ X where
  toEquiv := (toScaled 1).symm
  isometry_toFun := .of_dist_eq fun x y ↦ by simp [dist_scaledSpace]

/-- Scaling by `d` and then by `c` is scaling by `cd`. -/
def scaledScaled (c d : ℝ) : ScaledSpace c (ScaledSpace d X) ≃ᵢ ScaledSpace (c * d) X where
  toEquiv := (toScaled c).symm.trans ((toScaled d).symm.trans (toScaled (c * d)))
  isometry_toFun := .of_dist_eq fun x y ↦ by simp [dist_scaledSpace, abs_mul, mul_assoc]

/-- An isometry `X ≃ Y` is an isometry `cX ≃ cY`. -/
def scaledCongr (c : ℝ) (e : X ≃ᵢ Y) : ScaledSpace c X ≃ᵢ ScaledSpace c Y where
  toEquiv := (toScaled c).symm.trans (e.toEquiv.trans (toScaled c))
  isometry_toFun := .of_dist_eq fun x y ↦ by simp [dist_scaledSpace, e.dist_eq]

@[simp]
theorem scaledOne_toScaled (x : X) : scaledOne (toScaled 1 x) = x := rfl

@[simp]
theorem scaledScaled_toScaled (c d : ℝ) (x : X) :
    scaledScaled c d (toScaled c (toScaled d x)) = toScaled (c * d) x := rfl

@[simp]
theorem scaledCongr_toScaled (c : ℝ) (e : X ≃ᵢ Y) (x : X) :
    scaledCongr c e (toScaled c x) = toScaled c (e x) := rfl

/-- A normed space is isometric to its scaled spaces, by `v ↦ c⁻¹ v`. The origin is fixed. -/
noncomputable def normedScaled {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (hc : c ≠ 0) : E ≃ᵢ ScaledSpace c E where
  toFun v := toScaled c (c⁻¹ • v)
  invFun v := c • (toScaled c).symm v
  left_inv v := by simp [smul_smul, hc]
  right_inv v := by simp [smul_smul, hc]
  isometry_toFun := .of_dist_eq fun v w ↦ by
    rw [dist_toScaled, dist_smul₀, Real.norm_eq_abs, abs_inv, ← mul_assoc,
      mul_inv_cancel₀ (abs_ne_zero.2 hc), one_mul]

@[simp]
theorem normedScaled_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (hc : c ≠ 0) (v : E) : normedScaled hc v = toScaled c (c⁻¹ • v) := rfl

/-! ### Approximate isometries and the Gromov–Hausdorff distance -/

/-- An `ε`-isometry `X → Y` is a `|c|ε`-isometry `cX → cY`. -/
theorem IsApproxIsometry.mapScaled {ε : ℝ} {f : X → Y} (hf : IsApproxIsometry ε f) (c : ℝ) :
    IsApproxIsometry (|c| * ε) (mapScaled c f) where
  abs_dist_sub_le x x' := by
    rw [dist_scaledSpace, dist_scaledSpace, ← mul_sub, abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_left (hf.abs_dist_sub_le _ _) (abs_nonneg c)
  exists_dist_le y := by
    obtain ⟨x, hx⟩ := hf.exists_dist_le ((toScaled c).symm y)
    exact ⟨toScaled c x, mul_le_mul_of_nonneg_left hx (abs_nonneg c)⟩

theorem isApproxIsometry_mapScaled_iff {ε : ℝ} {f : X → Y} (hc : c ≠ 0) :
    IsApproxIsometry (|c| * ε) (mapScaled c f) ↔ IsApproxIsometry ε f := by
  refine ⟨fun h ↦ ⟨fun x x' ↦ ?_, fun y ↦ ?_⟩, fun h ↦ h.mapScaled c⟩
  · have := h.abs_dist_sub_le (toScaled c x) (toScaled c x')
    rw [mapScaled_toScaled, mapScaled_toScaled, dist_toScaled, dist_toScaled, ← mul_sub, abs_mul,
      abs_abs] at this
    exact le_of_mul_le_mul_left this (abs_pos.2 hc)
  · obtain ⟨x, hx⟩ := h.exists_dist_le (toScaled c y)
    obtain ⟨x, rfl⟩ := (toScaled c).surjective x
    exact ⟨x, le_of_mul_le_mul_left hx (abs_pos.2 hc)⟩

/-- For a space of diameter at most `D`, the identity map `cX → dX` is a `|c - d| D`-isometry. -/
theorem isApproxIsometry_toScaled_toScaled (c d : ℝ) {D : ℝ} (hD : ∀ x y : X, dist x y ≤ D)
    (hD0 : 0 ≤ D) :
    IsApproxIsometry (|c - d| * D) fun x : ScaledSpace c X ↦ toScaled d ((toScaled c).symm x) :=
  ((toScaled c).symm.trans (toScaled d)).surjective.isApproxIsometry (by positivity) fun x y ↦ by
    simp only [Equiv.trans_apply]
    rw [dist_toScaled, dist_scaledSpace, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg,
      abs_sub_comm c]
    exact mul_le_mul (abs_abs_sub_abs_le_abs_sub d c) (hD _ _) dist_nonneg (abs_nonneg _)

/-- The relation between `cX` and `cY` given by a relation between `X` and `Y` has the distortion
multiplied by `|c|`. -/
theorem edistortion_image_toScaled (c : ℝ) (R : Set (X × Y)) :
    edistortion (Prod.map (toScaled c) (toScaled c) '' R) = ‖c‖ₑ * edistortion R := by
  simp only [edistortion_def, iSup_image, ENNReal.mul_iSup]
  refine iSup_congr fun p ↦ iSup_congr fun _ ↦ iSup_congr fun q ↦ iSup_congr fun _ ↦ ?_
  rw [Prod.map_fst, Prod.map_fst, Prod.map_snd, Prod.map_snd, dist_toScaled, dist_toScaled,
    edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_abs,
    ENNReal.ofReal_mul (abs_nonneg c), Real.eNorm_eq_ofReal_abs]

omit [PseudoMetricSpace X] [PseudoMetricSpace Y] in
theorem isCorrespondence_image_toScaled_iff (c : ℝ) {R : Set (X × Y)} :
    IsCorrespondence (Prod.map (toScaled c) (toScaled c) '' R) ↔ IsCorrespondence R := by
  simp only [isCorrespondence_iff, (toScaled c).surjective.forall, (toScaled c).surjective.exists,
    ← Prod.map_apply, ((toScaled c).injective.prodMap (toScaled c).injective).mem_set_image]

/-- **The Gromov–Hausdorff distance of scaled spaces**: `d_GH(cX, cY) = |c| d_GH(X, Y)` for `c ≠ 0`,
for all metric spaces. -/
theorem correspondenceEGHDist_scaledSpace (hc : c ≠ 0) :
    correspondenceEGHDist (ScaledSpace c X) (ScaledSpace c Y) =
      ‖c‖ₑ * correspondenceEGHDist X Y := by
  rw [correspondenceEGHDist_def, correspondenceEGHDist_def, ← mul_div_assoc]
  congr 1
  have h0 : ‖c‖ₑ ≠ 0 := by simpa using hc
  simp only [ENNReal.mul_iInf_of_ne h0 eNorm_ne_top]
  have hs : Function.Surjective fun R : Set (X × Y) ↦ Prod.map (toScaled c) (toScaled c) '' R :=
    ((toScaled c).surjective.prodMap (toScaled c).surjective).image_surjective
  refine (hs.iInf_congr _ fun R ↦ ?_).symm
  rw [edistortion_image_toScaled]
  exact iInf_congr_Prop (isCorrespondence_image_toScaled_iff c) fun _ ↦ rfl

/-- For a bounded space, `d_GH(cX, dX) ≤ |c - d| diam X / 2`. -/
theorem correspondenceEGHDist_scaledSpace_scaledSpace_le [BoundedSpace X] (c d : ℝ) :
    correspondenceEGHDist (ScaledSpace c X) (ScaledSpace d X) ≤
      ENNReal.ofReal (|c - d| * diam (univ : Set X) / 2) := by
  have hD (x y : X) : dist x y ≤ diam (univ : Set X) :=
    dist_le_diam_of_mem (Bornology.IsBounded.all univ) (mem_univ _) (mem_univ _)
  have h := isApproxIsometry_toScaled_toScaled c d hD diam_nonneg
  refine Metric.IsCorrespondence.correspondenceEGHDist_le
    (R := range fun x : X ↦ (toScaled c x, toScaled d x))
    ⟨fun x ↦ ⟨toScaled d ((toScaled c).symm x), (toScaled c).symm x, rfl⟩,
      fun x ↦ ⟨toScaled c ((toScaled d).symm x), (toScaled d).symm x, rfl⟩⟩ (by positivity) ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  have := h.abs_dist_sub_le (toScaled c x) (toScaled c y)
  rw [abs_sub_comm] at this
  exact this.trans (by linarith)

end Pseudo

/-- For compact spaces, the class of `cX` is the class of `X` scaled in the Gromov–Hausdorff
space. -/
theorem toGHSpace_scaledSpace [MetricSpace X] [CompactSpace X] [Nonempty X] [NeZero c] :
    toGHSpace (ScaledSpace c X) = GHSpace.scale c (toGHSpace X) := by
  obtain ⟨e⟩ := GHSpace.nonempty_isometryEquiv_rep (X := X)
  let f (x : ScaledSpace c X) := GHSpace.scalePoint c (e.symm ((toScaled c).symm x))
  have hf : Function.Surjective f := (GHSpace.scalePoint_surjective c).comp
    (e.symm.surjective.comp (toScaled c).symm.surjective)
  refine toGHSpace_eq_toGHSpace_iff_isometryEquiv.2
    ⟨IsometryEquiv.mk' f (Function.surjInv hf) (Function.surjInv_eq hf)
      (.of_dist_eq fun x y ↦ ?_)⟩
  rw [GHSpace.dist_scalePoint, e.symm.dist_eq, dist_scaledSpace]

end TopComb.MetricConvergence
