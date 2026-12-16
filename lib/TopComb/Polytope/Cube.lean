module

public import TopComb.Polytope.Connectivity
public import TopComb.Index.Conn

@[expose] public section

/-!
# The cube and its skeleta

The cube `[-1, 1]ⁿ` is `cube n`, the closed unit ball of `Fin n → ℝ` (sup norm), with the
involution `x ↦ -x`. It is a polytope (`isPolytope_cube`).

* `CubeFace n`: the faces of the cube as sign vectors `F : Fin n → SignType`; the face
  `F.toSet` fixes the coordinates `j` with `F j ≠ 0` to `F j` and leaves the others (the set
  `F.free`, of size `F.dim`) free in `[-1, 1]`. Faces are ordered by inclusion (`toSet_mono`), and
  `-F` is the antipodal face. Each `F.toSet` is an exposed face of the cube (`isFace_toSet`), of
  affine dimension `F.dim` (`affineDim_toSet`), the image of the cube of `Fin F.dim → ℝ` under
  the affine parametrization `F.param` (`image_param_closedBall`), with the left inverse
  `F.coord`.
* `⊤ : CubeFace n` is the cube itself (`CubeFace.dim_top`).
* `CubeFace.ofPoint x`: the smallest face containing `x`; every extreme subset of the cube
  containing `x` contains it (`toSet_ofPoint_subset`).
* `mem_skeleton_cube`: the `r`-skeleton of the cube consists of the points with at most `r`
  coordinates of absolute value below `1`; `connGE_skeleton_cube`: it is `(r - 1)`-connected.
  This is Lemma 18 of arXiv:2604.01510 (F. Frick, K. Hosseini, A. Vasileuski), cited there for the
  cube `[0, 1]ⁿ` (`connGE_skeleton_Icc`); both are cases of `connGE_skeleton` for polytopes
  (`TopComb.Polytope.isNConnected_skeleton`).
* The antipodal map preserves the skeleta (`neg_mem_skeleton_cube`, `skeletonNeg`) and is free on
  the `r`-skeleton for `r < n` (`neg_ne_self_of_mem_skeleton_cube`).
-/

noncomputable section

open Set Metric

namespace TopComb.Polytope

/-! ### Polytopes and connectivity of skeleta -/

/-- A box `[a, b]` in `Fin n → ℝ` with `a ≤ b` is a polytope. -/
theorem isPolytope_Icc {n : ℕ} {a b : Fin n → ℝ} (h : a ≤ b) : Convex.IsPolytope (Icc a b) := by
  refine (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.1 ⟨Set.nonempty_Icc.2 h,
    isCompact_Icc, ?_⟩).2
  rw [← pi_univ_Icc]
  exact TauCeti.isConvexPolyhedron_pi_Icc a b

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The `0`-skeleton of a nonempty polytope is nonempty. -/
theorem nonempty_skeleton_zero {P : Set E} (hP : Convex.IsPolytope P) (hne : P.Nonempty) :
    (skeleton P 0).Nonempty := by
  have hext : (P.extremePoints ℝ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hP.convexHull_extremePoints
    rw [h, convexHull_empty] at this
    exact hne.ne_empty this
  obtain ⟨e, he⟩ := hext
  refine ⟨e, mem_skeleton.2 ⟨{e}, ?_, singleton_nonempty e, by simp, mem_singleton e⟩⟩
  exact (hP.isFace_iff_isExtreme (convex_singleton e)).2
    (isExtreme_singleton.2 he)

/-- **The `r`-skeleton of a nonempty polytope is `(r - 1)`-connected.** -/
theorem connGE_skeleton {P : Set E} (hP : Convex.IsPolytope P) (hne : P.Nonempty) (r : ℕ) :
    ConnGE (skeleton P r) ((r : ℤ) - 1) := by
  rcases r with _ | k
  · rw [Nat.cast_zero, zero_sub, connGE_neg_one_iff]
    exact (nonempty_skeleton_zero hP hne).to_subtype
  · have := connGE_natCast_iff.2 (isNConnected_skeleton hP hne k)
    simpa using this

/-! ### The cube -/

/-- The cube `[-1, 1]ⁿ`: the closed unit ball of `Fin n → ℝ` for the sup norm. -/
def cube (n : ℕ) : Set (Fin n → ℝ) := closedBall 0 1

variable {n : ℕ}

theorem mem_cube {x : Fin n → ℝ} : x ∈ cube n ↔ ∀ j, |x j| ≤ 1 := by
  simp only [cube, mem_closedBall_zero_iff]
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  simp [Real.norm_eq_abs]

theorem cube_eq_Icc : cube n = Icc (-1) 1 := by
  ext x
  rw [mem_cube]
  simp only [mem_Icc, Pi.le_def, Pi.neg_apply, Pi.one_apply, abs_le]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩

theorem isPolytope_cube (n : ℕ) : Convex.IsPolytope (cube n) := by
  rw [cube_eq_Icc]
  exact isPolytope_Icc (a := -1) (b := 1) (fun _ => by norm_num)

theorem zero_mem_cube (n : ℕ) : (0 : Fin n → ℝ) ∈ cube n := mem_closedBall_self zero_le_one

theorem neg_mem_cube {x : Fin n → ℝ} (hx : x ∈ cube n) : -x ∈ cube n := by
  rw [mem_cube] at hx ⊢
  intro j
  simpa using hx j

theorem isClosed_cube (n : ℕ) : IsClosed (cube n) := isClosed_closedBall

/-! ### Faces of the cube -/

/-- The faces of the cube `[-1, 1]ⁿ`, as sign vectors: `F j ≠ 0` fixes the `j`-th coordinate to
`F j`, `F j = 0` leaves it free. -/
def CubeFace (n : ℕ) : Type := Fin n → SignType

namespace CubeFace

instance : Fintype (CubeFace n) := inferInstanceAs (Fintype (Fin n → SignType))

instance : DecidableEq (CubeFace n) := inferInstanceAs (DecidableEq (Fin n → SignType))

/-- The coordinates of a face have decidable equality (instance search does not unfold
`CubeFace n` to a function type under binders). -/
instance decidableEqApply (F : CubeFace n) (j : Fin n) (s : SignType) : Decidable (F j = s) :=
  instDecidableEqSignType _ _

/-- The antipodal face. -/
instance : Neg (CubeFace n) := ⟨fun F j => -(F j : SignType)⟩

theorem neg_apply (F : CubeFace n) (j : Fin n) : (-F) j = -F j := rfl

theorem neg_apply_ne_zero {F : CubeFace n} {j : Fin n} : (-F) j ≠ 0 ↔ F j ≠ 0 := by
  rw [neg_apply, ne_eq, SignType.neg_eq_zero_iff]

instance : InvolutiveNeg (CubeFace n) where
  neg_neg F := funext fun j => neg_neg (F j : SignType)

/-- Faces are ordered by inclusion: `F ≤ G` if `G` fixes fewer coordinates, to the same values. -/
instance : PartialOrder (CubeFace n) where
  le F G := ∀ j, G j ≠ 0 → F j = G j
  le_refl _ _ _ := rfl
  le_trans F G H hFG hGH j hj := (hFG j (by rwa [hGH j hj])).trans (hGH j hj)
  le_antisymm F G hFG hGF := funext fun j => by
    by_cases hG : G j = 0
    · by_cases hF : F j = 0
      · exact hF.trans hG.symm
      · exact (hGF j hF).symm
    · exact hFG j hG

theorem le_def {F G : CubeFace n} : F ≤ G ↔ ∀ j, G j ≠ 0 → F j = G j := Iff.rfl

theorem neg_le_neg {F G : CubeFace n} (h : F ≤ G) : -F ≤ -G := fun j hj => by
  rw [neg_apply, neg_apply, h j (neg_apply_ne_zero.1 hj)]

/-- The free coordinates of a face. -/
def free (F : CubeFace n) : Finset (Fin n) := Finset.univ.filter fun j => F j = 0

theorem mem_free {F : CubeFace n} {j : Fin n} : j ∈ F.free ↔ F j = 0 := by simp [free]

/-- The dimension of a face: the number of free coordinates. -/
def dim (F : CubeFace n) : ℕ := F.free.card

theorem dim_le (F : CubeFace n) : F.dim ≤ n := by
  simpa [dim] using Finset.card_le_univ F.free

@[simp] theorem free_neg (F : CubeFace n) : (-F).free = F.free := by
  ext j
  simp [mem_free, neg_apply]

@[simp] theorem dim_neg (F : CubeFace n) : (-F).dim = F.dim := by
  rw [dim, dim, free_neg]

theorem free_mono {F G : CubeFace n} (h : F ≤ G) : F.free ⊆ G.free := fun j hj => by
  rw [mem_free] at hj ⊢
  by_contra hG
  exact hG ((h j hG).symm.trans hj)

theorem dim_mono {F G : CubeFace n} (h : F ≤ G) : F.dim ≤ G.dim :=
  Finset.card_le_card (free_mono h)

/-- The cube itself is the largest face, with all coordinates free. -/
instance : OrderTop (CubeFace n) where
  top := fun _ => 0
  le_top _ _ h := absurd rfl h

theorem top_apply (j : Fin n) : (⊤ : CubeFace n) j = 0 := rfl

@[simp] theorem dim_top : (⊤ : CubeFace n).dim = n := by
  simp [dim, free, top_apply]

/-- The points of a face. -/
def toSet (F : CubeFace n) : Set (Fin n → ℝ) :=
  {x | x ∈ cube n ∧ ∀ j, F j ≠ 0 → x j = F j}

theorem mem_toSet {F : CubeFace n} {x : Fin n → ℝ} :
    x ∈ F.toSet ↔ x ∈ cube n ∧ ∀ j, F j ≠ 0 → x j = F j := Iff.rfl

theorem toSet_subset_cube (F : CubeFace n) : F.toSet ⊆ cube n := fun _ h => h.1

theorem toSet_mono {F G : CubeFace n} (h : F ≤ G) : F.toSet ⊆ G.toSet := fun x hx =>
  ⟨hx.1, fun j hj => by rw [hx.2 j (by rwa [h j hj]), h j hj]⟩

theorem neg_mem_toSet_neg {F : CubeFace n} {x : Fin n → ℝ} (hx : x ∈ F.toSet) :
    -x ∈ (-F).toSet :=
  ⟨neg_mem_cube hx.1, fun j hj => by
    simp [neg_apply, hx.2 j (neg_apply_ne_zero.1 hj)]⟩

theorem mem_toSet_neg {F : CubeFace n} {x : Fin n → ℝ} : x ∈ (-F).toSet ↔ -x ∈ F.toSet :=
  ⟨fun h => by simpa using neg_mem_toSet_neg h, fun h => by simpa using neg_mem_toSet_neg h⟩

theorem isClosed_toSet (F : CubeFace n) : IsClosed F.toSet := by
  change IsClosed (cube n ∩ {x : Fin n → ℝ | ∀ j, F j ≠ 0 → x j = F j})
  refine (isClosed_cube n).inter ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply j) continuous_const

private theorem abs_coe_le_one (s : SignType) : |(s : ℝ)| ≤ 1 := by
  cases s <;> simp

private theorem abs_coe_of_ne_zero {s : SignType} (h : s ≠ 0) : |(s : ℝ)| = 1 := by
  cases s <;> simp_all

/-- The center of a face: the free coordinates are `0`. -/
def center (F : CubeFace n) : Fin n → ℝ := fun j => (F j : ℝ)

theorem center_mem_toSet (F : CubeFace n) : F.center ∈ F.toSet :=
  ⟨mem_cube.2 fun _ => abs_coe_le_one _, fun _ _ => rfl⟩

theorem toSet_nonempty (F : CubeFace n) : F.toSet.Nonempty := ⟨_, F.center_mem_toSet⟩

/-! ### Faces are exposed -/

/-- The termwise inequality behind `isFace_toSet`. -/
private theorem coe_mul_le (s : SignType) {t : ℝ} (ht : |t| ≤ 1) : (s : ℝ) * t ≤ (s : ℝ) * s := by
  rw [abs_le] at ht
  cases s <;> simp <;> linarith [ht.1, ht.2]

private theorem eq_of_coe_mul_eq {s : SignType} {t : ℝ} (hs : s ≠ 0) (h : (s : ℝ) * t = s * s) :
    t = s := by
  have : (s : ℝ) ≠ 0 := by cases s <;> simp_all
  exact mul_left_cancel₀ this h

/-- The faces of the cube are convex. -/
theorem convex_toSet (F : CubeFace n) : Convex ℝ F.toSet := by
  intro x hx y hy a b ha hb hab
  refine ⟨(convex_closedBall (0 : Fin n → ℝ) 1) hx.1 hy.1 ha hb hab, fun j hj => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2 j hj, hy.2 j hj]
  rw [← add_mul, hab, one_mul]

/-- Every face of the cube is exposed: it maximizes `x ↦ ∑ⱼ F j * x j`. -/
theorem isFace_toSet (F : CubeFace n) : Convex.IsFace (cube n) F.toSet := by
  rw [Convex.isFace_iff]
  intro _
  let l : StrongDual ℝ (Fin n → ℝ) := ∑ j, (F j : ℝ) • ContinuousLinearMap.proj j
  have hl (x : Fin n → ℝ) : l x = ∑ j, (F j : ℝ) * x j := by simp [l]
  refine ⟨l, Set.ext fun x => ?_⟩
  simp only [mem_ofPred_eq, hl]
  constructor
  · rintro ⟨hx, hfix⟩
    refine ⟨hx, fun y hy => ?_⟩
    rw [mem_cube] at hy
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : F j = 0
    · simp [hj]
    · rw [hfix j hj]
      exact coe_mul_le _ (hy j)
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, fun j hj => ?_⟩
    have hc := hmax _ F.center_mem_toSet.1
    have hle : ∀ i ∈ Finset.univ, (F i : ℝ) * x i ≤ (F i : ℝ) * F.center i :=
      fun i _ => coe_mul_le _ (mem_cube.1 hx i)
    have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) hc)
    exact eq_of_coe_mul_eq hj (heq j (Finset.mem_univ j))

/-! ### The smallest face of a point -/

/-- The smallest face containing `x`: coordinates of absolute value below `1` are free. -/
def ofPoint (x : Fin n → ℝ) : CubeFace n := fun j => if |x j| < 1 then 0 else SignType.sign (x j)

theorem ofPoint_eq_zero_iff {x : Fin n → ℝ} {j : Fin n} : ofPoint x j = 0 ↔ |x j| < 1 := by
  simp only [ofPoint]
  split_ifs with h
  · simp [h]
  · simp only [sign_eq_zero_iff, h, iff_false]
    intro h0
    simp [h0] at h

theorem free_ofPoint (x : Fin n → ℝ) :
    (ofPoint x).free = Finset.univ.filter fun j => |x j| < 1 := by
  ext j
  simp [mem_free, ofPoint_eq_zero_iff]

theorem dim_ofPoint (x : Fin n → ℝ) :
    (ofPoint x).dim = (Finset.univ.filter fun j => |x j| < 1).card := by
  rw [dim, free_ofPoint]

theorem eq_ofPoint_of_not_lt {x : Fin n → ℝ} (hx : x ∈ cube n) {j : Fin n} (h : ¬ |x j| < 1) :
    x j = ofPoint x j := by
  have h1 : |x j| = 1 := le_antisymm (mem_cube.1 hx j) (not_lt.1 h)
  simp only [ofPoint, h, ite_false]
  rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h' | h' <;> rw [h'] <;> simp

theorem mem_toSet_ofPoint {x : Fin n → ℝ} (hx : x ∈ cube n) : x ∈ (ofPoint x).toSet :=
  ⟨hx, fun _ hj => eq_ofPoint_of_not_lt hx (fun h => hj (ofPoint_eq_zero_iff.2 h))⟩

private theorem sign_coe_of_ne_zero {s : SignType} (hs : s ≠ 0) : SignType.sign (s : ℝ) = s := by
  cases s <;> simp_all

/-- A point lies in a face if and only if its smallest face is below it. -/
theorem ofPoint_le_iff {x : Fin n → ℝ} (hx : x ∈ cube n) {F : CubeFace n} :
    ofPoint x ≤ F ↔ x ∈ F.toSet := by
  constructor
  · intro h
    exact toSet_mono h (mem_toSet_ofPoint hx)
  · intro h j hj
    have hxj := h.2 j hj
    have h1 : ¬ |x j| < 1 := by rw [hxj, abs_coe_of_ne_zero hj]; exact lt_irrefl 1
    have h2 : ofPoint x j = SignType.sign (x j) := by simp [ofPoint, h1]
    rw [h2, hxj, sign_coe_of_ne_zero hj]

theorem ofPoint_neg (x : Fin n → ℝ) : ofPoint (-x) = -ofPoint x := funext fun j => by
  simp only [ofPoint, neg_apply, Pi.neg_apply, abs_neg]
  split_ifs <;> simp [Left.sign_neg]

/-- **Every extreme subset of the cube containing `x` contains the smallest face of `x`**: a
point `y` of that face and a point `z = x + t (x - y)` (for small `t > 0`) of the cube have `x` in
their open segment. -/
theorem toSet_ofPoint_subset {G : Set (Fin n → ℝ)} (hG : IsExtreme ℝ (cube n) G)
    {x : Fin n → ℝ} (hx : x ∈ G) : (ofPoint x).toSet ⊆ G := by
  intro y hy
  have hxc : x ∈ cube n := hG.1 hx
  have hev : ∀ᶠ t in nhds (0 : ℝ), ∀ j, |x j| < 1 → |x j + t * (x j - y j)| < 1 := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : |x j| < 1
    · have hc : Continuous fun t : ℝ => |x j + t * (x j - y j)| := by fun_prop
      have h0 : (fun t : ℝ => |x j + t * (x j - y j)|) 0 < 1 := by simpa using hj
      exact (hc.continuousAt.eventually (Iio_mem_nhds h0)).mono fun t ht _ => ht
    · exact Filter.Eventually.of_forall fun t h => absurd h hj
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
  set z : Fin n → ℝ := x + t • (x - y) with hz
  have hzc : z ∈ cube n := by
    rw [mem_cube]
    intro j
    by_cases hj : |x j| < 1
    · simpa [hz] using (ht j hj).le
    · have hyj : y j = x j := by
        rw [hy.2 j (fun h => hj (ofPoint_eq_zero_iff.1 h)), eq_ofPoint_of_not_lt hxc hj]
      simpa [hz, hyj] using mem_cube.1 hxc j
  have ht0' : (0 : ℝ) < t := ht0
  have hseg : x ∈ openSegment ℝ y z := by
    refine ⟨t / (1 + t), 1 / (1 + t), by positivity, by positivity,
      by rw [← add_div, div_eq_one_iff_eq (by positivity)]; ring, ?_⟩
    rw [hz]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  exact hG.left_mem_of_mem_openSegment hy.1 hzc hx hseg

/-! ### Parametrization of a face -/

/-- Enumeration of the free coordinates of a face. -/
def freeEquiv (F : CubeFace n) : Fin F.dim ≃ F.free := F.free.equivFin.symm

/-- The linear part of the parametrization of a face. -/
def paramLinear (F : CubeFace n) : (Fin F.dim → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi fun j => if h : F j = 0 then LinearMap.proj (F.freeEquiv.symm ⟨j, mem_free.2 h⟩)
    else 0

/-- The coordinates of a point in a face: its free coordinates. -/
def coord (F : CubeFace n) : (Fin n → ℝ) →L[ℝ] (Fin F.dim → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (F.freeEquiv i).1

theorem coord_apply (F : CubeFace n) (x : Fin n → ℝ) (i : Fin F.dim) :
    F.coord x i = x (F.freeEquiv i).1 := rfl

theorem paramLinear_apply (F : CubeFace n) (y : Fin F.dim → ℝ) (j : Fin n) :
    F.paramLinear y j = if h : F j = 0 then y (F.freeEquiv.symm ⟨j, mem_free.2 h⟩) else 0 := by
  simp only [paramLinear, LinearMap.pi_apply]
  split_ifs <;> simp

/-- The parametrization `y ↦ F.center + F.paramLinear y` of a face by the cube of
`Fin F.dim → ℝ`. -/
def param (F : CubeFace n) : (Fin F.dim → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
  F.paramLinear.toAffineMap + AffineMap.const ℝ _ F.center

theorem param_apply (F : CubeFace n) (y : Fin F.dim → ℝ) (j : Fin n) :
    F.param y j = if h : F j = 0 then y (F.freeEquiv.symm ⟨j, mem_free.2 h⟩) else (F j : ℝ) := by
  change F.paramLinear y j + F.center j = _
  rw [paramLinear_apply]
  split_ifs with h <;> simp [center, h]

theorem coord_param (F : CubeFace n) (y : Fin F.dim → ℝ) : F.coord (F.param y) = y := by
  funext i
  rw [coord_apply, param_apply, dite_eq_left (mem_free.1 (F.freeEquiv i).2)]
  simp

theorem coord_paramLinear (F : CubeFace n) (y : Fin F.dim → ℝ) :
    F.coord (F.paramLinear y) = y := by
  funext i
  rw [coord_apply, paramLinear_apply, dite_eq_left (mem_free.1 (F.freeEquiv i).2)]
  simp

theorem param_coord {F : CubeFace n} {x : Fin n → ℝ} (hx : x ∈ F.toSet) :
    F.param (F.coord x) = x := by
  funext j
  rw [param_apply]
  split_ifs with h
  · rw [coord_apply, Equiv.apply_symm_apply]
  · exact (hx.2 j h).symm

theorem continuous_param (F : CubeFace n) : Continuous F.param :=
  F.param.continuous_of_finiteDimensional

theorem mem_closedBall_coord {F : CubeFace n} {x : Fin n → ℝ} (hx : x ∈ cube n) :
    F.coord x ∈ closedBall (0 : Fin F.dim → ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, coord_apply]
  exact mem_cube.1 hx _

theorem param_mem_toSet {F : CubeFace n} {y : Fin F.dim → ℝ}
    (hy : y ∈ closedBall (0 : Fin F.dim → ℝ) 1) : F.param y ∈ F.toSet := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at hy
  refine ⟨mem_cube.2 fun j => ?_, fun j hj => by rw [param_apply, dite_eq_right hj]⟩
  rw [param_apply]
  split_ifs
  · simpa [Real.norm_eq_abs] using hy _
  · exact abs_coe_le_one _

/-- A face is the image of the cube of its dimension under its parametrization. -/
theorem image_param_closedBall (F : CubeFace n) :
    F.param '' closedBall 0 1 = F.toSet := by
  refine Subset.antisymm (image_subset_iff.2 fun y hy => param_mem_toSet hy) fun x hx => ?_
  exact ⟨F.coord x, mem_closedBall_coord hx.1, param_coord hx⟩

/-- A face of the cube has affine dimension `F.dim`. -/
theorem affineDim_toSet (F : CubeFace n) : Convex.affineDim F.toSet = F.dim := by
  have hball : vectorSpan ℝ (closedBall (0 : Fin F.dim → ℝ) 1) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have := Convex.affineDim_closedBall_eq_finrank (0 : Fin F.dim → ℝ) zero_lt_one
    rwa [Convex.affineDim_def] at this
  have hinj : Function.Injective F.paramLinear := fun a b h => by
    rw [← coord_paramLinear F a, h, coord_paramLinear]
  rw [← image_param_closedBall, Convex.affineDim_def, ← AffineMap.map_vectorSpan, hball,
    Submodule.map_top]
  have hlin : F.param.linear = F.paramLinear := by
    simp [param]
  rw [hlin, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

end CubeFace

/-! ### Skeleta of the cube -/

open CubeFace

/-- **The skeleta of the cube.** A point lies in the `r`-skeleton of the cube if and only if it
lies in the cube and at most `r` of its coordinates have absolute value below `1`. -/
theorem mem_skeleton_cube {r : ℕ} {x : Fin n → ℝ} :
    x ∈ skeleton (cube n) r ↔ x ∈ cube n ∧ (Finset.univ.filter fun j => |x j| < 1).card ≤ r := by
  constructor
  · intro h
    obtain ⟨G, hG, -, hdim, hxG⟩ := mem_skeleton.1 h
    have hxc := hG.subset hxG
    refine ⟨hxc, ?_⟩
    have hsub := toSet_ofPoint_subset hG.isExtreme hxG
    have := (Convex.affineDim_mono hsub).trans hdim
    rwa [affineDim_toSet, dim_ofPoint] at this
  · rintro ⟨hx, hr⟩
    refine mem_skeleton.2 ⟨_, isFace_toSet (ofPoint x), toSet_nonempty _, ?_,
      mem_toSet_ofPoint hx⟩
    rwa [affineDim_toSet, dim_ofPoint]

/-- The `r`-skeleton of the cube is the union of the faces of dimension at most `r`. -/
theorem mem_skeleton_cube_iff_exists {r : ℕ} {x : Fin n → ℝ} :
    x ∈ skeleton (cube n) r ↔ ∃ F : CubeFace n, F.dim ≤ r ∧ x ∈ F.toSet := by
  constructor
  · intro h
    obtain ⟨hx, hr⟩ := mem_skeleton_cube.1 h
    exact ⟨ofPoint x, by rwa [dim_ofPoint], mem_toSet_ofPoint hx⟩
  · rintro ⟨F, hF, hx⟩
    refine mem_skeleton_cube.2 ⟨hx.1, ?_⟩
    rw [← dim_ofPoint]
    exact (dim_mono ((ofPoint_le_iff hx.1).2 hx)).trans hF

theorem toSet_subset_skeleton_cube {F : CubeFace n} {r : ℕ} (h : F.dim ≤ r) :
    F.toSet ⊆ skeleton (cube n) r :=
  fun _ hx => mem_skeleton_cube_iff_exists.2 ⟨F, h, hx⟩

theorem neg_mem_skeleton_cube {r : ℕ} {x : Fin n → ℝ} (hx : x ∈ skeleton (cube n) r) :
    -x ∈ skeleton (cube n) r := by
  rw [mem_skeleton_cube] at hx ⊢
  exact ⟨neg_mem_cube hx.1, by simpa using hx.2⟩

/-- The antipodal map is free on the `r`-skeleton of the cube for `r < n`. -/
theorem neg_ne_self_of_mem_skeleton_cube {r : ℕ} (hr : r < n) {x : Fin n → ℝ}
    (hx : x ∈ skeleton (cube n) r) : -x ≠ x := by
  intro h
  have h0 : x = 0 := by
    funext j
    have := congrFun h j
    simp only [Pi.neg_apply] at this
    simp only [Pi.zero_apply]
    linarith
  have := (mem_skeleton_cube.1 hx).2
  simp [h0] at this
  omega

/-- The antipodal map of the `r`-skeleton of the cube. -/
def skeletonNeg (n r : ℕ) : C(skeleton (cube n) r, skeleton (cube n) r) :=
  ⟨fun x => ⟨-x.1, neg_mem_skeleton_cube x.2⟩, by fun_prop⟩

@[simp] theorem coe_skeletonNeg (r : ℕ) (x : skeleton (cube n) r) :
    (skeletonNeg n r x : Fin n → ℝ) = -x.1 := rfl

theorem skeletonNeg_involutive (n r : ℕ) : Function.Involutive (skeletonNeg n r) :=
  fun x => Subtype.ext (neg_neg x.1)

/-- **Lemma 18 of arXiv:2604.01510**: the `r`-skeleton of the cube `[-1, 1]ⁿ` is
`(r - 1)`-connected. -/
theorem connGE_skeleton_cube (n r : ℕ) : ConnGE (skeleton (cube n) r) ((r : ℤ) - 1) :=
  connGE_skeleton (isPolytope_cube n) ⟨0, zero_mem_cube n⟩ r

/-- **Lemma 18 of arXiv:2604.01510**, for the cube `[0, 1]ⁿ` as printed: its `r`-skeleton is
`(r - 1)`-connected. -/
theorem connGE_skeleton_Icc (n r : ℕ) :
    ConnGE (skeleton (Icc (0 : Fin n → ℝ) 1) r) ((r : ℤ) - 1) :=
  connGE_skeleton (isPolytope_Icc zero_le_one) (Set.nonempty_Icc.2 zero_le_one) r

end TopComb.Polytope
