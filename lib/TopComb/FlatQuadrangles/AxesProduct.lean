module

public import TopComb.FlatQuadrangles.Axes
public import TopComb.FlatStrips.ParallelSet

/-!
# The union of the axes of an isometry as a product

Let `γ` be an axis of an isometry `g` of a CAT(0) space with the translation length `l ≠ 0`. The
union `axesSet g l` of the axes with this translation length is a union of lines parallel to `γ`.
Let `Y = axesSection g l γ` be the set of its points whose nearest point on `γ` is `γ 0`.

* `axesSplitting`: the set `axesSet g l` is isometric to `ℝ × Y` with the Euclidean product metric,
  where the lines `ℝ × {y}` correspond to the axes.
* `apply_axesSplitting`: under this isometry `g` is the translation `(t, y) ↦ (t + l, y)`.
* `isGeodConvex_axesSection`, `isClosed_axesSection`, `isCATZeroSpace_axesSection`: for `l > 0` the
  set `Y` is convex and closed, and it is a CAT(0) space.
* `exists_isometryEquiv_of_commute`: an isometry `h` that commutes with `g` acts on the product by
  `(t, y) ↦ (t + c, k y)`, where `c` is a number and `k` is an isometry of `Y`.

For the set of all lines parallel to a line `γ` the corresponding statements are in
`TopComb.FlatStrips.ParallelSet`; `isGeodConvex_crossSection` and `isClosed_crossSection` add that
the second factor is a convex and closed subset of the space.

The sources are D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Theorem 9.2.31, and M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature* (1999),
Theorem II.6.8.
-/

@[expose] public section

open Set TauCeti TopComb.LengthSpaces TopComb.SplittingTheorem TopComb.FlatStrips

namespace TopComb.FlatQuadrangles

variable {X : Type*} [MetricSpace X]

/-- The points on axes of `g` with translation length `l` whose nearest point on the axis `γ` is
`γ 0`. -/
def axesSection (g : X → X) (l : ℝ) (γ : ℝ → X) : Set X :=
  {x | x ∈ axesSet g l ∧ footParam γ x = 0}

variable [IsCATZeroSpace X]

section Function

variable {g : X → X} {l : ℝ} {γ : ℝ → X}

omit [IsCATZeroSpace X] in
/-- The axes of an isometry are parallel to each other. -/
theorem IsAxis.axesSet_subset (hγ : IsAxis g l γ) (hg : Isometry g) (hl : l ≠ 0) :
    axesSet g l ⊆ parallelSet γ := by
  rintro x ⟨σ, hσ, hx⟩
  exact ⟨σ, hσ.isometry, hγ.exists_dist_le hg hl hσ, hx⟩

/-- The line parallel to `γ` through a point of an axis is an axis. -/
theorem IsAxis.isAxis_alignedLine (hγ : IsAxis g l γ) (hg : Isometry g) (hl : l ≠ 0)
    {p : parallelSet γ} (hp : p.1 ∈ axesSet g l) : IsAxis g l (alignedLine hγ.isometry p) := by
  obtain ⟨σ, hσ, r, hr⟩ := hp
  obtain ⟨a, c, -, h⟩ := exists_dist_sq_eq_of_bounded hγ.isometry hσ.isometry
    (hγ.exists_dist_le hg hl hσ)
  have h1 : IsAlignedWith (fun t => σ (t + -a)) γ :=
    ⟨(hσ.comp_add _).isometry, fun s t => by rw [h, h]; ring⟩
  rw [h1.eq_alignedLine hγ.isometry (p := p) (t := r + a)
    ((congrArg σ (add_neg_cancel_right r a)).trans hr)]
  exact hσ.comp_add _

private theorem alignedLine_zero {γ : ℝ → X} (hγ : Isometry γ) (p : parallelSet γ)
    (h : footParam γ p.1 = 0) : alignedLine hγ p 0 = p.1 :=
  (congrArg (alignedLine hγ p) h.symm).trans (alignedLine_footParam hγ p)

/-- **The union of the axes is a product.** The isometry takes `(t, y)` to the point with parameter
`t` on the axis through `y`. -/
noncomputable def axesSplitting (hγ : IsAxis g l γ) (hg : Isometry g) (hl : l ≠ 0) :
    WithLp 2 (ℝ × axesSection g l γ) ≃ᵢ axesSet g l where
  toFun x := ⟨alignedLine hγ.isometry ⟨x.snd.1, hγ.axesSet_subset hg hl x.snd.2.1⟩ x.fst,
    (hγ.isAxis_alignedLine hg hl x.snd.2.1).apply_mem _⟩
  invFun p := WithLp.toLp 2 (footParam γ p.1,
    ⟨alignedLine hγ.isometry ⟨p.1, hγ.axesSet_subset hg hl p.2⟩ 0,
      (hγ.isAxis_alignedLine hg hl p.2).apply_mem _,
      (isAlignedWith_alignedLine hγ.isometry _).footParam_apply 0⟩)
  left_inv x := by
    have hl := isAlignedWith_alignedLine hγ.isometry
      ⟨x.snd.1, hγ.axesSet_subset hg hl x.snd.2.1⟩
    refine WithLp.ofLp_injective 2 (Prod.ext (hl.footParam_apply _) (Subtype.ext ?_))
    exact (congrFun (hl.eq_alignedLine hγ.isometry (t := x.fst) rfl) 0).trans
      (alignedLine_zero hγ.isometry _ x.snd.2.2)
  right_inv p := Subtype.ext ((congrFun ((isAlignedWith_alignedLine hγ.isometry
    ⟨p.1, hγ.axesSet_subset hg hl p.2⟩).eq_alignedLine hγ.isometry (t := 0) rfl) _).trans
      (alignedLine_footParam hγ.isometry ⟨p.1, hγ.axesSet_subset hg hl p.2⟩))
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
    rw [Subtype.dist_eq, (isAlignedWith_alignedLine hγ.isometry _).dist_sq
      (isAlignedWith_alignedLine hγ.isometry _), prod_dist_sq,
      alignedLine_zero hγ.isometry _ x.snd.2.2, alignedLine_zero hγ.isometry _ y.snd.2.2,
      Real.dist_eq, sq_abs]
    rfl

variable (hγ : IsAxis g l γ) (hg : Isometry g) (hl : l ≠ 0)

/-- The lines `ℝ × {y}` correspond to the axes. -/
theorem isAxis_axesSplitting (y : axesSection g l γ) :
    IsAxis g l fun t => (axesSplitting hγ hg hl (WithLp.toLp 2 (t, y))).1 :=
  hγ.isAxis_alignedLine hg hl (p := ⟨y.1, hγ.axesSet_subset hg hl y.2.1⟩) y.2.1

/-- **The isometry is a translation of the first factor**, `(t, y) ↦ (t + l, y)`. -/
theorem apply_axesSplitting (t : ℝ) (y : axesSection g l γ) :
    g (axesSplitting hγ hg hl (WithLp.toLp 2 (t, y))).1 =
      (axesSplitting hγ hg hl (WithLp.toLp 2 (t + l, y))).1 :=
  (isAxis_axesSplitting hγ hg hl y).apply_eq t

/-- The points `(0, y)` correspond to the points of the section. -/
@[simp]
theorem axesSplitting_zero (y : axesSection g l γ) :
    (axesSplitting hγ hg hl (WithLp.toLp 2 (0, y))).1 = y.1 :=
  alignedLine_zero hγ.isometry _ y.2.2

/-- The axis `γ` corresponds to the line `ℝ × {γ 0}`. -/
theorem axesSplitting_base {y : axesSection g l γ} (hy : y.1 = γ 0) (t : ℝ) :
    (axesSplitting hγ hg hl (WithLp.toLp 2 (t, y))).1 = γ t :=
  congrFun ((IsAlignedWith.refl hγ.isometry).eq_alignedLine hγ.isometry
    (p := ⟨y.1, hγ.axesSet_subset hg hl y.2.1⟩) (t := 0) hy.symm) t

omit [IsCATZeroSpace X] in
/-- The point `γ 0` is in the section. -/
theorem IsAxis.zero_mem_axesSection (hγ : IsAxis g l γ) : γ 0 ∈ axesSection g l γ :=
  ⟨hγ.apply_mem 0, footParam_apply hγ.isometry 0⟩

/-- **A commuting isometry acts on the product.** If the isometry `h` commutes with `g`, then there
are a number `c` and a distance-preserving map `k` of the second factor such that `h` corresponds to
`(t, y) ↦ (t + c, k y)`. -/
theorem exists_isometry_of_commute {h : X → X} (hh : Isometry h) (hc : ∀ x, h (g x) = g (h x)) :
    ∃ (c : ℝ) (k : axesSection g l γ → axesSection g l γ), Isometry k ∧ ∀ t y,
      h (axesSplitting hγ hg hl (WithLp.toLp 2 (t, y))).1 =
        (axesSplitting hγ hg hl (WithLp.toLp 2 (t + c, k y))).1 := by
  set e := axesSplitting hγ hg hl
  let F (t : ℝ) (y : axesSection g l γ) : X := (e (WithLp.toLp 2 (t, y))).1
  have hF (s t : ℝ) (y z : axesSection g l γ) :
      dist (F s y) (F t z) ^ 2 = (s - t) ^ 2 + dist y z ^ 2 := by
    rw [← Subtype.dist_eq, e.isometry.dist_eq, prod_dist_sq, Real.dist_eq, sq_abs]
    rfl
  -- the image of the line through `y`
  have key (y : axesSection g l γ) : ∃ (c : ℝ) (y' : axesSection g l γ), ∀ t,
      h (F t y) = F (t + c) y' := by
    have h1 := (isAxis_axesSplitting hγ hg hl y).comp_of_commute hh hc
    set p : axesSet g l := ⟨_, h1.apply_mem 0⟩ with hp
    set c := (e.symm p).fst
    set y' := (e.symm p).snd
    have h2 : F (0 + c) y' = h (F 0 y) := by
      rw [zero_add]
      exact congrArg Subtype.val (e.apply_symm_apply p)
    -- two axes with a common point are equal up to the parameter
    obtain ⟨a, b, hb, h3⟩ := exists_dist_sq_eq_of_bounded h1.isometry
      (isAxis_axesSplitting hγ hg hl y').isometry
      (h1.exists_dist_le hg hl (isAxis_axesSplitting hγ hg hl y'))
    have h4 := h3 0 (0 + c)
    rw [show ((e (WithLp.toLp 2 (0 + c, y'))).1 : X) = h (F 0 y) from h2, dist_self] at h4
    have h5 : b = 0 := by nlinarith [sq_nonneg (0 - (0 + c + a))]
    have h6 : c + a = 0 := by
      rw [h5] at h4
      have : (c + a) ^ 2 = 0 := by linear_combination -h4
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    refine ⟨c, y', fun t => dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)⟩
    refine (h3 t (t + c)).trans ?_
    rw [h5]
    linear_combination (c + a) * h6
  choose c k hk using key
  -- the shift does not depend on the line
  have hck (y z : axesSection g l γ) (r : ℝ) : r ^ 2 + dist y z ^ 2 =
      (r + (c y - c z)) ^ 2 + dist (k y) (k z) ^ 2 := by
    have h1 := hF (r + c y) (0 + c z) (k y) (k z)
    rw [← hk, ← hk, hh.dist_eq, hF] at h1
    linear_combination h1
  have hcc (y z : axesSection g l γ) : c y = c z := by linarith [hck y z 1, hck y z (-1)]
  refine ⟨c ⟨γ 0, hγ.zero_mem_axesSection⟩, k, Isometry.of_dist_eq fun y z => ?_, fun t y => ?_⟩
  · refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
    have h1 := hck y z 0
    rw [hcc y z] at h1
    linear_combination -h1
  · rw [hcc ⟨γ 0, hγ.zero_mem_axesSection⟩ y]
    exact hk y t

/-- **The group of the isometries that commute with `g` acts on the product.** If the isometry `h`
of the space onto itself commutes with `g`, then there are a number `c` and an isometry `k` of the
second factor onto itself such that `h` corresponds to `(t, y) ↦ (t + c, k y)`. -/
theorem exists_isometryEquiv_of_commute (h : X ≃ᵢ X) (hc : ∀ x, h (g x) = g (h x)) :
    ∃ (c : ℝ) (k : axesSection g l γ ≃ᵢ axesSection g l γ), ∀ t y,
      h (axesSplitting hγ hg hl (WithLp.toLp 2 (t, y))).1 =
        (axesSplitting hγ hg hl (WithLp.toLp 2 (t + c, k y))).1 := by
  obtain ⟨c, k, hk, hck⟩ := exists_isometry_of_commute hγ hg hl h.isometry hc
  refine ⟨c, ⟨Equiv.ofBijective k ⟨hk.injective, fun z => ?_⟩, hk⟩, hck⟩
  have h1 : h.symm z.1 ∈ axesSet g l := apply_mem_axesSet h.symm.isometry
    (fun x => h.injective (by rw [h.apply_symm_apply, hc, h.apply_symm_apply])) z.2.1
  set q := (axesSplitting hγ hg hl).symm ⟨_, h1⟩ with hq
  have h2 : axesSplitting hγ hg hl (WithLp.toLp 2 (q.fst, q.snd)) = ⟨_, h1⟩ :=
    (axesSplitting hγ hg hl).apply_symm_apply _
  have h3 := hck q.fst q.snd
  rw [h2, h.apply_symm_apply, ← axesSplitting_zero hγ hg hl z] at h3
  have h4 := (axesSplitting hγ hg hl).injective (Subtype.ext h3)
  exact ⟨q.snd, (congrArg (fun x => x.snd) h4).symm⟩

end Function

/-! ### Convexity of the second factor -/

section Convex

variable {γ : ℝ → X}

/-- The points of the parallel set of a line `γ` whose nearest point on `γ` is `γ 0` form a convex
set. This is the second factor in the product decomposition `parallelSetSplitting` (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 9.2.31). -/
theorem isGeodConvex_crossSection (hγ : Isometry γ) :
    IsGeodConvex {x | x ∈ parallelSet γ ∧ footParam γ x = 0} := by
  have := isCATZeroSpace_crossSection hγ
  have h : Isometry fun x : CrossSection γ => x.1 := fun _ _ => rfl
  have h1 : range (fun x : CrossSection γ => x.1) =
      {x | x ∈ parallelSet γ ∧ footParam γ x = 0} :=
    Subset.antisymm (range_subset_iff.2 fun x => x.2) fun x hx => ⟨⟨x, hx⟩, rfl⟩
  exact h1 ▸ isGeodConvex_range h

/-- The second factor in the product decomposition of the parallel set of a line in a complete
CAT(0) space is closed. -/
theorem isClosed_crossSection [CompleteSpace X] (hγ : Isometry γ) :
    IsClosed {x | x ∈ parallelSet γ ∧ footParam γ x = 0} :=
  (isClosed_parallelSet hγ).inter (isClosed_eq (continuous_footParam γ) continuous_const)

/-- A point of the parallel set of `γ` is in the second factor of the product decomposition if and
only if `γ 0` is its nearest point on `γ`. -/
theorem footParam_eq_zero_iff (hγ : Isometry γ) {p : X} (hp : p ∈ parallelSet γ) :
    footParam γ p = 0 ↔ ∀ t, dist p (γ 0) ≤ dist p (γ t) := by
  obtain ⟨l, hl, hlp⟩ := exists_isAlignedWith hγ hp
  have h (t : ℝ) : dist p (γ t) ^ 2 = (t - footParam γ p) ^ 2 + dist (γ 0) (l 0) ^ 2 := by
    rw [← hl.dist_sq_base, hlp, dist_comm]
  refine ⟨fun h0 t => ?_, fun h0 => ?_⟩
  · refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
    rw [h, h, h0]
    linarith [sq_nonneg (t - 0)]
  · have h1 := pow_le_pow_left₀ dist_nonneg (h0 (footParam γ p)) 2
    rw [h, h] at h1
    have h2 : (0 - footParam γ p) ^ 2 = 0 := by linarith [sq_nonneg (0 - footParam γ p)]
    linarith [pow_eq_zero_iff two_ne_zero |>.1 h2]

/-- In the product decomposition of the parallel set the point `(0, z)` corresponds to `z`. -/
theorem parallelSetSplitting_zero (hγ : Isometry γ) (z : CrossSection γ) :
    (parallelSetSplitting hγ (WithLp.toLp 2 (0, z))).1 = z.1 :=
  alignedLine_zero hγ ⟨z.1, z.2.1⟩ z.2.2

/-- In the product decomposition of the parallel set of `γ` the lines `ℝ × {z}` correspond to lines
parallel to `γ`, at the distance of `z` and `γ 0`. -/
theorem dist_parallelSetSplitting (hγ : Isometry γ) (t : ℝ) (z : CrossSection γ) :
    dist (γ t) (parallelSetSplitting hγ (WithLp.toLp 2 (t, z))).1 = dist (γ 0) z.1 := by
  rw [← parallelSetSplitting_zero hγ z]
  exact (isAlignedWith_alignedLine hγ ⟨z.1, z.2.1⟩).dist_apply t

variable {g : X ≃ᵢ X} {l : ℝ}

/-- The second factor in the product decomposition of the union of the axes is convex. -/
theorem isGeodConvex_axesSection (hl : 0 < l) (hγ : IsAxis g l γ) :
    IsGeodConvex (axesSection g l γ) := by
  have h : axesSection g l γ =
      axesSet g l ∩ {x | x ∈ parallelSet γ ∧ footParam γ x = 0} := by
    ext x
    exact ⟨fun h => ⟨h.1, hγ.axesSet_subset g.isometry hl.ne' h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [h]
  exact (isGeodConvex_axesSet hl).inter (isGeodConvex_crossSection hγ.isometry)

/-- The second factor in the product decomposition of the union of the axes is closed. -/
theorem isClosed_axesSection (hl : 0 < l) (γ : ℝ → X) :
    IsClosed (axesSection g l γ) :=
  (isClosed_axesSet hl).inter (isClosed_eq (continuous_footParam γ) continuous_const)

/-- The second factor in the product decomposition of the union of the axes is a CAT(0) space. -/
theorem isCATZeroSpace_axesSection (hl : 0 < l) (hγ : IsAxis g l γ) :
    IsCATZeroSpace (axesSection g l γ) :=
  have := isGeodesicSpace_of_isGeodConvex (isGeodConvex_axesSection hl hγ)
  .of_isometry isometry_subtype_coe

/-- **The product decomposition of the set of minimal displacement** (compare M. Bridson, A.
Haefliger, *Metric Spaces of Non-Positive Curvature*, 1999, Theorem II.6.8). Let `g` be an isometry
of a CAT(0) space `X` onto itself with an axis `γ` of translation length `l > 0`. Then there are a
convex and closed set `Y ⊆ X` that contains `γ 0`, and an isometry `e` from `ℝ × Y` with the
Euclidean product metric onto the set of the points with minimal displacement, such that `g (e (t,
y)) = e (t + l, y)`, `e (0, y) = y`, and `e (t, γ 0) = γ t`. -/
theorem IsAxis.exists_isometryEquiv_prod (hl : 0 < l) (hγ : IsAxis g l γ) :
    ∃ (Y : Set X) (h0 : γ 0 ∈ Y)
      (e : WithLp 2 (ℝ × Y) ≃ᵢ {x | IsMinOn (fun x => dist x (g x)) univ x}),
      IsGeodConvex Y ∧ IsClosed Y ∧
      (∀ t y, g (e (WithLp.toLp 2 (t, y))) = e (WithLp.toLp 2 (t + l, y))) ∧
      (∀ y, (e (WithLp.toLp 2 (0, y)) : X) = y) ∧
      ∀ t, (e (WithLp.toLp 2 (t, ⟨γ 0, h0⟩)) : X) = γ t := by
  rw [← hγ.axesSet_eq hl]
  exact ⟨axesSection g l γ, hγ.zero_mem_axesSection, axesSplitting hγ g.isometry hl.ne',
    isGeodConvex_axesSection hl hγ, isClosed_axesSection hl γ,
    apply_axesSplitting hγ g.isometry hl.ne', axesSplitting_zero hγ g.isometry hl.ne',
    axesSplitting_base hγ g.isometry hl.ne' rfl⟩

end Convex

end TopComb.FlatQuadrangles
