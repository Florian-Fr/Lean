module

public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.FinslerVolume.NormVolume
public import SymRestr.Lib.BodyEncoding
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Minkowski functionals, support functions and the Hausdorff distance

For a convex body `K` in a Euclidean space with `0` in its interior, `‖y‖_K` is Mathlib's Minkowski
functional `gauge K y`; it is the least `t ≥ 0` with `y ∈ tK` (`SymRestr.isLeast_gauge`).

* `SymRestr.IsSublinear f`: the function `f` is positively homogeneous and subadditive, and bounded
  by a multiple of the norm;
* `SymRestr.dualBody`: the convex body `{z : ⟨z, y⟩ ≤ f(y) for all y}` of a sublinear function, with
  the support function `f` (`SymRestr.innerSupportFun_dualBody`); for `f = ‖·‖_K` it is the polar
  body of `K`;
* `SymRestr.symmSeminorm`: the norm `S(y) = ½(‖y‖_K + ‖-y‖_K)`;
* `SymRestr.eventually_gauge_le`: the functional `‖·‖_K` depends continuously on `K` in the
  Hausdorff metric, in the sense that `‖·‖_K ≤ C ‖·‖_{K₀}` and `‖·‖_{K₀} ≤ C ‖·‖_K` for `K` near
  `K₀` and any `C > 1`.
-/

@[expose] public section

noncomputable section

open Set Metric RealInnerProductSpace Topology Filter TopComb.FinslerVolume
open scoped Pointwise

namespace SymRestr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Sublinear functions and their convex bodies -/

/-- The function `f` is positively homogeneous and subadditive, and it is bounded by a multiple of
the norm. -/
structure IsSublinear (f : E → ℝ) : Prop where
  map_smul : ∀ c : ℝ, 0 ≤ c → ∀ x, f (c • x) = c * f x
  map_add_le : ∀ x y, f (x + y) ≤ f x + f y
  bound : ∃ R : ℝ, ∀ x, f x ≤ R * ‖x‖

namespace IsSublinear

variable {f : E → ℝ}

theorem map_zero (hf : IsSublinear f) : f 0 = 0 := by
  simpa using hf.map_smul 0 le_rfl 0

theorem exists_inner_eq [FiniteDimensional ℝ E] (hf : IsSublinear f) (y : E) :
    ∃ z : E, (∀ x, ⟪z, x⟫ ≤ f x) ∧ ⟪z, y⟫ = f y := by
  suffices h : ∃ g : E →ₗ[ℝ] ℝ, (∀ x, g x ≤ f x) ∧ g y = f y by
    obtain ⟨g, hg, hy⟩ := h
    refine ⟨(InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap g),
      fun x => ?_, ?_⟩
    · rw [InnerProductSpace.toDual_symm_apply]
      exact hg x
    · rw [InnerProductSpace.toDual_symm_apply]
      exact hy
  rcases eq_or_ne y 0 with rfl | hy
  · obtain ⟨g, -, hg⟩ := exists_extension_of_le_sublinear (⊥ : E →ₗ.[ℝ] ℝ) f
      (fun c hc x => hf.map_smul c hc.le x) hf.map_add_le fun x => by
        have hx : (x : E) = 0 := (Submodule.mem_bot ℝ).1 x.2
        have hx' : x = 0 := Subtype.ext hx
        rw [hx', LinearPMap.map_zero]
        exact hf.map_zero.ge
    exact ⟨g, hg, by rw [_root_.map_zero, hf.map_zero]⟩
  · obtain ⟨g, hgy, hg⟩ := exists_extension_of_le_sublinear
      (LinearPMap.mkSpanSingleton y (f y) hy) f
      (fun c hc x => hf.map_smul c hc.le x) hf.map_add_le fun x => by
        obtain ⟨x, hx⟩ := x
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
        refine (LinearPMap.mkSpanSingleton'_apply y (f y) _ c hx).trans_le ?_
        change c • f y ≤ f (c • y)
        rcases le_total 0 c with hc | hc
        · rw [hf.map_smul c hc, smul_eq_mul]
        · have h1 := hf.map_add_le (c • y) ((-c) • y)
          rw [neg_smul, add_neg_cancel, hf.map_zero, ← neg_smul,
            hf.map_smul (-c) (neg_nonneg.2 hc)] at h1
          rw [smul_eq_mul]
          linarith
    refine ⟨g, hg, ?_⟩
    have h := hgy ⟨y, Submodule.mem_span_singleton_self y⟩
    rw [h]
    exact LinearPMap.mkSpanSingleton_apply ℝ ℝ hy (f y)

theorem comp (hf : IsSublinear f) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : F →L[ℝ] E) : IsSublinear fun y => f (T y) where
  map_smul c hc x := by rw [_root_.map_smul, hf.map_smul c hc]
  map_add_le x y := by rw [_root_.map_add]; exact hf.map_add_le _ _
  bound := by
    obtain ⟨R, hR⟩ := hf.bound
    refine ⟨|R| * ‖T‖, fun x => (hR _).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self R) (T.le_opNorm x) (norm_nonneg _) (abs_nonneg R)

end IsSublinear

theorem norm_le_of_inner_le {f : E → ℝ} {R : ℝ} (hR₀ : 0 ≤ R) (hR : ∀ x, f x ≤ R * ‖x‖) {z : E}
    (hz : ∀ y, ⟪z, y⟫ ≤ f y) : ‖z‖ ≤ R := by
  have h := (hz z).trans (hR z)
  rw [real_inner_self_eq_norm_sq, sq] at h
  rcases (norm_nonneg z).eq_or_lt with h0 | h0
  · rwa [← h0]
  · exact le_of_mul_le_mul_right h h0

variable [FiniteDimensional ℝ E]

/-- The convex body `{z : ⟨z, y⟩ ≤ f(y) for all y}` of a sublinear function `f`. For the Minkowski
functional `f = ‖·‖_K` this is the polar body of `K`. -/
def dualBody (f : E → ℝ) (hf : IsSublinear f) : ConvexBody E where
  carrier := {z | ∀ y, ⟪z, y⟫ ≤ f y}
  convex' := by
    intro z hz z' hz' a b ha hb hab y
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    calc a * ⟪z, y⟫ + b * ⟪z', y⟫ ≤ a * f y + b * f y :=
          add_le_add (mul_le_mul_of_nonneg_left (hz y) ha) (mul_le_mul_of_nonneg_left (hz' y) hb)
      _ = f y := by rw [← add_mul, hab, one_mul]
  isCompact' := by
    obtain ⟨R, hR⟩ := hf.bound
    refine isCompact_of_isClosed_isBounded ?_ ((isBounded_closedBall (x := (0 : E))
      (r := max R 0)).subset fun z hz => ?_)
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun y => isClosed_le (continuous_id.inner continuous_const)
        continuous_const
    · refine mem_closedBall_zero_iff.2 (norm_le_of_inner_le (le_max_right R 0) (fun x => ?_) hz)
      exact (hR x).trans (mul_le_mul_of_nonneg_right (le_max_left R 0) (norm_nonneg x))
  nonempty' := let ⟨z, hz, _⟩ := hf.exists_inner_eq 0; ⟨z, hz⟩

theorem mem_dualBody {f : E → ℝ} {hf : IsSublinear f} {z : E} :
    z ∈ dualBody f hf ↔ ∀ y, ⟪z, y⟫ ≤ f y := Iff.rfl

/-- The support function of the body of a sublinear function `f` is `f`. -/
theorem innerSupportFun_dualBody {f : E → ℝ} (hf : IsSublinear f) (y : E) :
    (dualBody f hf).innerSupportFun y = f y := by
  refine le_antisymm (ConvexBody.innerSupportFun_le_iff.2 fun z hz => hz y) ?_
  obtain ⟨z, hz, h⟩ := hf.exists_inner_eq y
  rw [← h]
  exact ConvexBody.inner_le_innerSupportFun y hz

/-- The distance of the bodies of two sublinear functions is at most the distance of the functions
on the unit sphere. -/
theorem dist_dualBody_le {f f' : E → ℝ} (hf : IsSublinear f) (hf' : IsSublinear f') {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ u : E, ‖u‖ = 1 → |f u - f' u| ≤ r) :
    dist (dualBody f hf) (dualBody f' hf') ≤ r :=
  (dist_le_iff_innerSupportFun _ _ hr).2 fun u hu => by
    rw [innerSupportFun_dualBody, innerSupportFun_dualBody]
    exact h u hu

theorem abs_sub_le_dist_dualBody {f f' : E → ℝ} (hf : IsSublinear f) (hf' : IsSublinear f')
    (u : E) : |f u - f' u| ≤ dist (dualBody f hf) (dualBody f' hf') * ‖u‖ := by
  simpa only [innerSupportFun_dualBody] using
    abs_innerSupportFun_sub_le (dualBody f hf) (dualBody f' hf') u

/-- The body of `f ∘ g`, for a linear isometry `g`, is `g⁻¹` of the body of `f`. -/
theorem dualBody_comp {f f' : E → ℝ} (hf : IsSublinear f) (hf' : IsSublinear f') (g : E ≃ₗᵢ[ℝ] E)
    (h : ∀ y, f' y = f (g y)) :
    dualBody f' hf' = (dualBody f hf).map (g.symm : E →L[ℝ] E) := by
  refine SetLike.ext fun z => ?_
  rw [ConvexBody.mem_map, mem_dualBody]
  constructor
  · refine fun hz => ⟨g z, fun y => ?_, g.symm_apply_apply z⟩
    have h1 := hz (g.symm y)
    rwa [h, g.apply_symm_apply, ← g.inner_map_map, g.apply_symm_apply] at h1
  · rintro ⟨w, hw, rfl⟩ y
    rw [h, ← g.inner_map_map]
    exact (congrArg (⟪·, g y⟫) (g.apply_symm_apply w)).trans_le (hw (g y))

/-! ### The Minkowski functional of a convex body -/

section Gauge

variable {K K' : ConvexBody E}

omit [FiniteDimensional ℝ E] in
theorem absorbent_body (h : 0 ∈ interior (K : Set E)) : Absorbent ℝ (K : Set E) :=
  absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 h)

omit [FiniteDimensional ℝ E] in
theorem isSublinear_gauge (h : 0 ∈ interior (K : Set E)) : IsSublinear (gauge (K : Set E)) where
  map_smul c hc x := gauge_smul_of_nonneg hc x
  map_add_le := gauge_add_le K.convex (absorbent_body h)
  bound := by
    obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h)
    refine ⟨r⁻¹, fun x => ?_⟩
    rw [le_inv_mul_iff₀ hr]
    exact mul_gauge_le_norm hr'

omit [FiniteDimensional ℝ E] in
theorem gauge_body_pos (h : 0 ∈ interior (K : Set E)) {x : E} (hx : x ≠ 0) :
    0 < gauge (K : Set E) x :=
  (gauge_pos (absorbent_body h) (NormedSpace.isVonNBounded_iff ℝ |>.2 K.isBounded)).2 hx

omit [FiniteDimensional ℝ E] in
/-- `‖y‖_K` is the least `t ≥ 0` with `y ∈ tK`. -/
theorem isLeast_gauge (h : 0 ∈ interior (K : Set E)) (y : E) :
    IsLeast {t : ℝ | 0 ≤ t ∧ y ∈ t • (K : Set E)} (gauge (K : Set E) y) := by
  refine ⟨⟨gauge_nonneg y, ?_⟩, fun t ht => gauge_le_of_mem ht.1 ht.2⟩
  rcases eq_or_ne y 0 with rfl | hy
  · rw [gauge_zero]
    exact ⟨0, interior_subset h, by simp⟩
  · have hpos := gauge_body_pos h hy
    refine ⟨(gauge (K : Set E) y)⁻¹ • y, ?_, smul_inv_smul₀ hpos.ne' y⟩
    have h1 : gauge (K : Set E) ((gauge (K : Set E) y)⁻¹ • y) ≤ 1 := by
      rw [gauge_smul_of_nonneg (by positivity), smul_eq_mul, inv_mul_cancel₀ hpos.ne']
    rw [gauge_le_one_iff_mem_closure K.convex (mem_interior_iff_mem_nhds.1 h),
      K.isClosed.closure_eq] at h1
    exact h1

omit [FiniteDimensional ℝ E] in
theorem gauge_map_isometry {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (K : ConvexBody E) (g : E ≃ₗᵢ[ℝ] F) (y : F) :
    gauge (K.map (g : E →L[ℝ] F) : Set F) y = gauge (K : Set E) (g.symm y) := by
  rw [gauge_def', gauge_def', ConvexBody.coe_map]
  congr 1
  ext r
  refine and_congr_right fun _ => ?_
  rw [← map_smul]
  refine ⟨?_, fun h => ⟨_, h, g.apply_symm_apply _⟩⟩
  rintro ⟨x, hx, hxy⟩
  rw [← hxy]
  exact (g.symm_apply_apply x).symm ▸ hx

omit [FiniteDimensional ℝ E] in
theorem zero_mem_interior_map {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (h : 0 ∈ interior (K : Set E)) (g : E ≃ₗᵢ[ℝ] F) :
    0 ∈ interior (K.map (g : E →L[ℝ] F) : Set F) := by
  have h1 : (K.map (g : E →L[ℝ] F) : Set F) = g.toHomeomorph '' (K : Set E) :=
    ConvexBody.coe_map _ _
  rw [h1, ← g.toHomeomorph.image_interior]
  exact ⟨0, h, map_zero g⟩

/-- If `h_K ≤ c h_{K'}` for `c > 0`, then `‖·‖_{K'} ≤ c ‖·‖_K`. -/
theorem gauge_le_of_innerSupportFun_le (h : 0 ∈ interior (K : Set E)) {c : ℝ} (hc : 0 < c)
    (hle : ∀ u, K.innerSupportFun u ≤ c * K'.innerSupportFun u) (y : E) :
    gauge (K' : Set E) y ≤ c * gauge (K : Set E) y := by
  have h1 : (K : Set E) ⊆ c • (K' : Set E) := by
    rw [← ConvexBody.coe_smul, ConvexBody.coe_subset_iff_forall_supportFun_le]
    intro f
    obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective f
    rw [ConvexBody.supportFun_smul_eq_mul_of_nonneg hc.le,
      ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
      ← ConvexBody.innerSupportFun_eq_supportFun_toDual]
    exact hle v
  have h2 := gauge_mono (absorbent_body h) h1 y
  rwa [gauge_smul_left_of_nonneg hc.le, Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hc] at h2

/-- **Continuity of the Minkowski functional in the Hausdorff metric.** For convex bodies `K` near a
convex body `K₀` with `0` in its interior, `‖·‖_K ≤ C ‖·‖_{K₀}` and `‖·‖_{K₀} ≤ C ‖·‖_K`, for any
`C > 1`. -/
theorem eventually_gauge_le {K₀ : ConvexBody E} (h₀ : 0 ∈ interior (K₀ : Set E)) {C : ℝ}
    (hC : 1 < C) : ∀ᶠ K : ConvexBody E in 𝓝 K₀, 0 ∈ interior (K : Set E) → ∀ y,
      gauge (K : Set E) y ≤ C * gauge (K₀ : Set E) y ∧
        gauge (K₀ : Set E) y ≤ C * gauge (K : Set E) y := by
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h₀)
  have hsupp (u : E) : r / 2 * ‖u‖ ≤ K₀.innerSupportFun u := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    have hu' := norm_pos_iff.2 hu
    have h1 : (r / 2 * ‖u‖⁻¹) • u ∈ K₀ := hr' (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
        inv_mul_cancel₀ hu'.ne']
      linarith)
    refine le_trans (le_of_eq ?_) (ConvexBody.inner_le_innerSupportFun u h1)
    rw [inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
    field_simp
  -- the allowed distance
  set η := (C - 1) / C * (r / 2) with hη
  have hC0 : 0 < C := by linarith
  have hη0 : 0 < η := by have := sub_pos.2 hC; positivity
  have hηr : C * η = (C - 1) * (r / 2) := by rw [hη]; field_simp
  filter_upwards [Metric.ball_mem_nhds K₀ hη0] with K hK hK0 y
  have hd (u : E) : |K.innerSupportFun u - K₀.innerSupportFun u| ≤ η * ‖u‖ :=
    (abs_innerSupportFun_sub_le K K₀ u).trans
      (mul_le_mul_of_nonneg_right (mem_ball.1 hK).le (norm_nonneg u))
  constructor
  · refine gauge_le_of_innerSupportFun_le h₀ hC0 (fun u => ?_) y
    have h1 := (abs_sub_le_iff.1 (hd u)).2
    have h2 := mul_le_mul_of_nonneg_left (hsupp u) (sub_pos.2 hC).le
    have h3 : C * (η * ‖u‖) = (C - 1) * (r / 2 * ‖u‖) := by rw [← mul_assoc, hηr, mul_assoc]
    nlinarith
  · refine gauge_le_of_innerSupportFun_le hK0 hC0 (fun u => ?_) y
    have h1 := (abs_sub_le_iff.1 (hd u)).1
    have h2 := mul_le_mul_of_nonneg_left (hsupp u) (sub_pos.2 hC).le
    have h3 : C * (η * ‖u‖) = (C - 1) * (r / 2 * ‖u‖) := by rw [← mul_assoc, hηr, mul_assoc]
    have h4 : η * ‖u‖ ≤ C * (η * ‖u‖) := le_mul_of_one_le_left (by positivity) hC.le
    linarith

omit [FiniteDimensional ℝ E] in
/-- The norm `S(y) = ½(‖y‖_K + ‖-y‖_K)`. -/
def symmSeminorm (K : ConvexBody E) (h : 0 ∈ interior (K : Set E)) : Seminorm ℝ E :=
  Seminorm.of (fun y => (gauge (K : Set E) y + gauge (K : Set E) (-y)) / 2)
    (fun x y => by
      have h1 := (isSublinear_gauge h).map_add_le x y
      have h2 := (isSublinear_gauge h).map_add_le (-x) (-y)
      rw [← neg_add] at h2
      linarith)
    fun c x => by
      have hs := (isSublinear_gauge h).map_smul
      rcases le_total 0 c with hc | hc
      · rw [← smul_neg, hs c hc, hs c hc, Real.norm_of_nonneg hc]
        ring
      · have h1 := hs (-c) (neg_nonneg.2 hc)
        have h2 : c • x = (-c) • (-x) := by rw [smul_neg, neg_smul, neg_neg]
        rw [← neg_smul, h1, h2, h1, Real.norm_of_nonpos hc]
        ring

omit [FiniteDimensional ℝ E] in
theorem symmSeminorm_apply (h : 0 ∈ interior (K : Set E)) (y : E) : symmSeminorm K h y =
    (gauge (K : Set E) y + gauge (K : Set E) (-y)) / 2 := rfl

omit [FiniteDimensional ℝ E] in
theorem isDefinite_symmSeminorm (h : 0 ∈ interior (K : Set E)) :
    IsDefinite (symmSeminorm K h) := fun y hy => by
  by_contra hne
  have h1 := gauge_body_pos h hne
  have h2 : 0 ≤ gauge (K : Set E) (-y) := gauge_nonneg _
  rw [symmSeminorm_apply] at hy
  linarith

omit [FiniteDimensional ℝ E] in
theorem gauge_le_two_mul (h : 0 ∈ interior (K : Set E)) (y : E) :
    gauge (K : Set E) y ≤ 2 * symmSeminorm K h y := by
  have h2 : 0 ≤ gauge (K : Set E) (-y) := gauge_nonneg _
  rw [symmSeminorm_apply]
  linarith

end Gauge

end SymRestr
