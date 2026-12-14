module

public import TopComb.Unknot.Pair
public import TopComb.PLMfd.Cone
public import TopComb.PLMfd.Sphere
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

@[expose] public section

/-!
# The cross-polytope model of the standard pairs

This file proves the facts about the models of `TopComb.Unknot.Pair` that the proofs of the
gluing statements for standard pairs (A3–A5) use. All of them are explicit convex geometry.

## Main results

* `TopComb.isCell_crossBall`, `TopComb.isPLBall_crossBall`, `TopComb.isPLSphere_crossSphere`: the
  cross-polytope is a cell and a PL `q`-ball, and its boundary `crossSphere (m+1)` is a PL
  `m`-sphere.
* `TopComb.plBoundary_eq_frontier`: the PL boundary of a PL `m`-ball in `ℝ^m` is its frontier
  (invariance of domain, `mem_interior_of_homeomorph`). Hence
  `plBoundary q (crossBall q) = crossSphere q`.
* `TopComb.zeroExt`, `TopComb.restrictFirst`: the coordinate inclusion `ℝ^n → ℝ^q` and its left
  inverse; `TopComb.MW.plEquivCrossBallSub` identifies `crossBall n` with the sub-ball
  `crossBall q ∩ coordSub q n`.
* `TopComb.coneSet_zero_crossSphere_inter`: the ball (and each sub-ball) is the cone from `0` on the
  sphere (respectively the subsphere); `TopComb.isConeInjective_zero_crossSphere`.
* `TopComb.coneSet_hemisphere`: the hemisphere `crossSphere (q+1) ∩ {s · x₀ ≥ 0}`, `s = ±1`, is the
  cone from `s · e₀` on the equator `crossSphere (q+1) ∩ {x₀ = 0}`, also for the trace on
  `coordSub (q+1) m`, `m ≥ 2`; `TopComb.isConeInjective_hemisphere`.
* `TopComb.plEquivEquator`: the equator is the model sphere `crossSphere q`, as a pair, through
  `x ↦ (0, x)`.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology* (1972), Ch. 1.
-/

noncomputable section

open Set Metric TauCeti

namespace TopComb

/-! ### The `ℓ¹` norm -/

/-- The `ℓ¹` norm `∑ |xᵢ|` on `ℝ^q` (the sup norm is the instance norm). -/
def l1Norm {q : ℕ} (x : Fin q → ℝ) : ℝ :=
  ∑ i, |x i|

variable {q n : ℕ}

theorem l1Norm_nonneg (x : Fin q → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem l1Norm_smul (t : ℝ) (x : Fin q → ℝ) : l1Norm (t • x) = |t| * l1Norm x := by
  simp [l1Norm, abs_mul, Finset.mul_sum]

theorem l1Norm_zero : l1Norm (0 : Fin q → ℝ) = 0 := by
  simp [l1Norm]

theorem continuous_l1Norm : Continuous (l1Norm : (Fin q → ℝ) → ℝ) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).abs

theorem abs_le_l1Norm (x : Fin q → ℝ) (i : Fin q) : |x i| ≤ l1Norm x :=
  Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem norm_le_l1Norm (x : Fin q → ℝ) : ‖x‖ ≤ l1Norm x :=
  (pi_norm_le_iff_of_nonneg (l1Norm_nonneg x)).2 fun i => by
    rw [Real.norm_eq_abs]
    exact abs_le_l1Norm x i

theorem l1Norm_eq_zero_iff {x : Fin q → ℝ} : l1Norm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have := norm_le_l1Norm x
    rw [h] at this
    exact norm_le_zero_iff.1 this
  · rintro rfl
    exact l1Norm_zero

/-- Splitting off the coordinate `0`. -/
theorem l1Norm_succ (x : Fin (q + 1) → ℝ) :
    l1Norm x = |x 0| + ∑ i : Fin q, |x i.succ| :=
  Fin.sum_univ_succ _

theorem mem_crossBall {x : Fin q → ℝ} : x ∈ crossBall q ↔ l1Norm x ≤ 1 :=
  Iff.rfl

theorem mem_crossSphere {x : Fin q → ℝ} : x ∈ crossSphere q ↔ l1Norm x = 1 :=
  Iff.rfl

theorem crossSphere_subset_crossBall : crossSphere q ⊆ crossBall q :=
  fun _ hx => le_of_eq hx

/-! ### The cross-polytope is a cell -/

/-- The linear functional `x ↦ ∑ ±xᵢ` for a choice of signs. -/
def signLinear (ε : Fin q → Bool) : (Fin q → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ∑ i, (if ε i then (1 : ℝ) else -1) * x i
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun t x => by simp [Finset.mul_sum, mul_left_comm] }

/-- The affine functional `x ↦ ∑ ±xᵢ − 1` for a choice of signs. -/
def signFunctional (ε : Fin q → Bool) : (Fin q → ℝ) →ᴬ[ℝ] ℝ :=
  (signLinear ε).toContinuousAffineMap + ContinuousAffineMap.const ℝ (Fin q → ℝ) (-1)

theorem signFunctional_apply (ε : Fin q → Bool) (x : Fin q → ℝ) :
    signFunctional ε x = ∑ i, (if ε i then (1 : ℝ) else -1) * x i - 1 := by
  simp [signFunctional, signLinear, sub_eq_add_neg]

theorem crossBall_eq_setOf_forall :
    crossBall q = {x | ∀ ε : Fin q → Bool, signFunctional ε x ≤ 0} := by
  ext x
  simp only [mem_ofPred_eq, signFunctional_apply, sub_nonpos]
  constructor
  · intro h ε
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
    split_ifs
    · rw [one_mul]
      exact le_abs_self _
    · rw [neg_one_mul]
      exact neg_le_abs _
  · intro h
    have h' := h fun i => decide (0 ≤ x i)
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) h'
    by_cases hi : 0 ≤ x i
    · simp [hi, abs_of_nonneg hi]
    · simp [hi, abs_of_neg (not_le.1 hi)]

theorem isClosed_crossBall (q : ℕ) : IsClosed (crossBall q) :=
  isClosed_le continuous_l1Norm continuous_const

theorem crossBall_subset_closedBall (q : ℕ) : crossBall q ⊆ closedBall 0 1 := fun x hx => by
  rw [mem_closedBall_zero_iff]
  exact (norm_le_l1Norm x).trans hx

theorem isCompact_crossBall (q : ℕ) : IsCompact (crossBall q) :=
  (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_crossBall q)
    (crossBall_subset_closedBall q)

theorem isCell_crossBall (q : ℕ) : IsConvexCell (crossBall q) :=
  ⟨by rw [crossBall_eq_setOf_forall]; exact isConvexPolyhedron_setOf_forall _,
    isCompact_crossBall q⟩

theorem interior_crossBall (q : ℕ) : interior (crossBall q) = {x | l1Norm x < 1} := by
  apply Subset.antisymm
  · intro x hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨ε, hε, hball⟩ := hx
    have hx1 : l1Norm x ≤ 1 := hball (mem_ball_self hε)
    by_contra hlt
    have hx1' : l1Norm x = 1 := le_antisymm hx1 (not_lt.1 hlt)
    set δ : ℝ := ε / (2 * (‖x‖ + 1)) with hδdef
    have hδ : 0 < δ := by positivity
    have hmem : (1 + δ) • x ∈ ball x ε := by
      rw [mem_ball, dist_eq_norm]
      have : (1 + δ) • x - x = δ • x := by rw [add_smul, one_smul, add_sub_cancel_left]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
      calc δ * ‖x‖ ≤ δ * (‖x‖ + 1) := by nlinarith
        _ = ε / 2 := by rw [hδdef]; field_simp
        _ < ε := by linarith
    have := hball hmem
    rw [mem_crossBall, l1Norm_smul, hx1', abs_of_pos (by linarith)] at this
    linarith
  · exact interior_maximal (fun x (hx : l1Norm x < 1) => (le_of_lt hx : l1Norm x ≤ 1))
      (isOpen_lt continuous_l1Norm continuous_const)

theorem zero_mem_interior_crossBall (q : ℕ) : (0 : Fin q → ℝ) ∈ interior (crossBall q) := by
  rw [interior_crossBall]
  simp [l1Norm_zero]

theorem frontier_crossBall (q : ℕ) : frontier (crossBall q) = crossSphere q := by
  rw [frontier, (isClosed_crossBall q).closure_eq, interior_crossBall]
  ext x
  simp only [mem_sdiff, mem_ofPred_eq, mem_crossBall, mem_crossSphere, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

theorem isPLBall_crossBall (q : ℕ) : IsPLBallE q (crossBall q) := by
  obtain ⟨φ, hφ, hinj, him, -⟩ :=
    isPLBall_of_zero_mem_interior (isCell_crossBall q) (zero_mem_interior_crossBall q)
  exact isPLBall_iff_isPLBallIn.2 ⟨φ, hφ, hinj, him⟩

theorem isPLSphere_crossSphere (m : ℕ) : IsPLSphere m (crossSphere (m + 1)) := by
  rw [← frontier_crossBall]
  exact isPLSphere_frontier_of_mem_interior (isCell_crossBall _) (zero_mem_interior_crossBall _)

theorem isCompactPolyhedron_crossBall (q : ℕ) : IsCompactPolyhedron (crossBall q) :=
  (isCell_crossBall q).isCompactPolyhedron

theorem isCompactPolyhedron_crossSphere (m : ℕ) : IsCompactPolyhedron (crossSphere (m + 1)) := by
  obtain ⟨e⟩ := isPLSphere_crossSphere m
  exact e.isCompactPolyhedron (isCompactPolyhedron_frontier_unitCube (m + 1))

/-! ### PL boundaries -/

open TopComb in
/-- **The PL boundary of a closed PL `m`-ball in `ℝ^m` is its frontier** (invariance of domain). -/
theorem plBoundary_eq_frontier {m : ℕ} {P : Set (Fin m → ℝ)} (hP : IsPLBallE m P)
    (hc : IsClosed P) : plBoundary m P = frontier P := by
  obtain ⟨e⟩ := hP
  have hU := (isCompact_unitCube m).isClosed
  rw [e.plBoundary_eq, hc.frontier_eq]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Subtype.coe_prop _, fun hint => ?_⟩
    have := mem_interior_of_homeomorph e.toHomeomorph.symm (x := e.toHomeomorph z) hint
    rw [Homeomorph.symm_apply_apply] at this
    rw [hU.frontier_eq] at hz
    exact hz.2 this
  · rintro ⟨hxP, hxi⟩
    refine ⟨e.toHomeomorph.symm ⟨x, hxP⟩, ?_, by simp⟩
    rw [hU.frontier_eq]
    refine ⟨Subtype.coe_prop _, fun hint => hxi ?_⟩
    have := mem_interior_of_homeomorph e.toHomeomorph hint
    simpa using this

theorem plBoundary_crossBall (q : ℕ) : plBoundary q (crossBall q) = crossSphere q := by
  rw [plBoundary_eq_frontier (isPLBall_crossBall q) (isClosed_crossBall q), frontier_crossBall]

section Boundary

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The PL boundary of the image of a PL ball under a PL homeomorphism is the image of the PL
boundary. -/
theorem PLEquiv.plBoundary_target {m : ℕ} {B : Set E} {B' : Set F} (hB : IsPLBallE m B)
    (φ : PLEquiv B B') :
    plBoundary m B' = {y | ∃ x : B, (x : E) ∈ plBoundary m B ∧ y = (φ.toHomeomorph x : F)} := by
  ext y
  constructor
  · intro hy
    have hyB : y ∈ B' := plBoundary_subset m B' hy
    refine ⟨φ.toHomeomorph.symm ⟨y, hyB⟩, ?_, by simp⟩
    rw [← φ.image_plBoundary hB]
    simpa using hy
  · rintro ⟨x, hx, rfl⟩
    exact (φ.image_plBoundary hB x).2 hx

/-- A PL homeomorphism of balls maps a point to the boundary iff the point is on the boundary
(`PLEquiv.image_plBoundary`, inverse direction). -/
theorem PLEquiv.symm_mem_plBoundary {m : ℕ} {B : Set E} {B' : Set F} (hB : IsPLBallE m B)
    (φ : PLEquiv B B') (y : B') :
    (φ.toHomeomorph.symm y : E) ∈ plBoundary m B ↔ (y : F) ∈ plBoundary m B' := by
  rw [← φ.image_plBoundary hB]
  simp

/-- Transport along equalities of sets does not change the map. -/
theorem PLEquiv.cast_apply {X X' : Set E} {Y Y' : Set F} (e : PLEquiv X Y) (hX : X = X')
    (hY : Y = Y') (x : X') :
    ((e.cast hX hY).toHomeomorph x : F) = e.toHomeomorph ⟨x, hX ▸ x.2⟩ := by
  subst hX hY
  rfl

theorem PLEquiv.MapsPair.cast {X X' : Set E} {Y Y' : Set F} {e : PLEquiv X Y} {A : Set E}
    {B : Set F} (h : e.MapsPair A B) (hX : X = X') (hY : Y = Y') :
    (e.cast hX hY).MapsPair A B := by
  subst hX hY
  exact h

end Boundary

/-! ### Coordinate subspaces -/

theorem zero_mem_coordSub : (0 : Fin q → ℝ) ∈ coordSub q n := fun _ _ => rfl

theorem add_mem_coordSub {x y : Fin q → ℝ} (hx : x ∈ coordSub q n) (hy : y ∈ coordSub q n) :
    x + y ∈ coordSub q n := fun i hi => by simp [hx i hi, hy i hi]

theorem smul_mem_coordSub (t : ℝ) {x : Fin q → ℝ} (hx : x ∈ coordSub q n) :
    t • x ∈ coordSub q n := fun i hi => by simp [hx i hi]

theorem sub_mem_coordSub {x y : Fin q → ℝ} (hx : x ∈ coordSub q n) (hy : y ∈ coordSub q n) :
    x - y ∈ coordSub q n := fun i hi => by simp [hx i hi, hy i hi]

theorem single_mem_coordSub {i : Fin q} (hi : (i : ℕ) < n) (a : ℝ) :
    Pi.single i a ∈ coordSub q n := fun j hj => by
  have : j ≠ i := fun h => by subst h; omega
  simp [this]

theorem coordSub_of_le {m : ℕ} (h : q ≤ m) : coordSub q m = univ :=
  eq_univ_of_forall fun _ i hi => absurd hi (by omega)

theorem coordSub_zero : coordSub q 0 = {0} := by
  ext x
  simp only [coordSub, mem_ofPred_eq, zero_le, true_implies, mem_singleton_iff]
  exact ⟨fun h => funext h, fun h i => by rw [h]; rfl⟩

/-- The inclusion `ℝ^n → ℝ^q`, `x ↦ (x, 0)`, for `n ≤ q`. -/
def zeroExt (_h : n ≤ q) : (Fin n → ℝ) →L[ℝ] (Fin q → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x i => if hi : (i : ℕ) < n then x ⟨i, hi⟩ else 0
      map_add' := fun x y => by
        funext i
        simp only [Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun t x => by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

theorem zeroExt_apply (h : n ≤ q) (x : Fin n → ℝ) (i : Fin q) :
    zeroExt h x i = if hi : (i : ℕ) < n then x ⟨i, hi⟩ else 0 :=
  rfl

theorem zeroExt_apply_castLE (h : n ≤ q) (x : Fin n → ℝ) (j : Fin n) :
    zeroExt h x (Fin.castLE h j) = x j := by
  simp [zeroExt_apply, j.2]

/-- The projection `ℝ^q → ℝ^n` onto the first `n` coordinates. -/
def restrictFirst (h : n ≤ q) : (Fin q → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.castLE h j)

theorem restrictFirst_apply (h : n ≤ q) (y : Fin q → ℝ) (j : Fin n) :
    restrictFirst h y j = y (Fin.castLE h j) :=
  rfl

theorem zeroExt_mem_coordSub (h : n ≤ q) (x : Fin n → ℝ) : zeroExt h x ∈ coordSub q n :=
  fun i hi => by simp [zeroExt_apply, not_lt.2 hi]

theorem restrictFirst_zeroExt (h : n ≤ q) (x : Fin n → ℝ) : restrictFirst h (zeroExt h x) = x := by
  funext j
  rw [restrictFirst_apply, zeroExt_apply_castLE]

theorem zeroExt_restrictFirst (h : n ≤ q) {y : Fin q → ℝ} (hy : y ∈ coordSub q n) :
    zeroExt h (restrictFirst h y) = y := by
  funext i
  rw [zeroExt_apply]
  split_ifs with hi
  · rfl
  · exact (hy i (not_lt.1 hi)).symm

theorem l1Norm_zeroExt (h : n ≤ q) (x : Fin n → ℝ) : l1Norm (zeroExt h x) = l1Norm x := by
  symm
  refine Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _
    (fun i hi => ?_) (fun j => by rw [zeroExt_apply_castLE])
  have : ¬ (i : ℕ) < n := fun hlt => hi ⟨⟨i, hlt⟩, Fin.ext rfl⟩
  simp [zeroExt_apply, this]

theorem image_zeroExt_crossBall (h : n ≤ q) :
    zeroExt h '' crossBall n = crossBall q ∩ coordSub q n := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by rw [mem_crossBall, l1Norm_zeroExt]; exact hx, zeroExt_mem_coordSub h x⟩
  · rintro ⟨hy, hyL⟩
    refine ⟨restrictFirst h y, ?_, zeroExt_restrictFirst h hyL⟩
    rw [mem_crossBall, ← l1Norm_zeroExt h, zeroExt_restrictFirst h hyL]
    exact hy

theorem image_zeroExt_crossSphere (h : n ≤ q) :
    zeroExt h '' crossSphere n = crossSphere q ∩ coordSub q n := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by rw [mem_crossSphere, l1Norm_zeroExt]; exact hx, zeroExt_mem_coordSub h x⟩
  · rintro ⟨hy, hyL⟩
    refine ⟨restrictFirst h y, ?_, zeroExt_restrictFirst h hyL⟩
    rw [mem_crossSphere, ← l1Norm_zeroExt h, zeroExt_restrictFirst h hyL]
    exact hy

/-- A PL homeomorphism `X ≅ zeroExt '' X` for `X ⊆ ℝ^n`, through the coordinate inclusion. -/
def plEquivZeroExt (h : n ≤ q) (X : Set (Fin n → ℝ)) : PLEquiv X (zeroExt h '' X) :=
  PLEquiv.ofInverse (zeroExt h) (restrictFirst h)
    (isPLOn_continuousAffineMap (zeroExt h).toContinuousAffineMap X)
    (isPLOn_continuousAffineMap (restrictFirst h).toContinuousAffineMap _)
    (mapsTo_image _ _)
    (by rintro _ ⟨x, hx, rfl⟩; rw [restrictFirst_zeroExt]; exact hx)
    (fun x _ => restrictFirst_zeroExt h x)
    (by rintro _ ⟨x, -, rfl⟩; rw [restrictFirst_zeroExt])

theorem plEquivZeroExt_apply (h : n ≤ q) (X : Set (Fin n → ℝ)) (x : X) :
    ((plEquivZeroExt h X).toHomeomorph x : Fin q → ℝ) = zeroExt h x :=
  rfl

/-- The sub-ball `crossBall q ∩ coordSub q n` is a PL `n`-ball. -/
theorem isPLBall_crossBall_inter (h : n ≤ q) : IsPLBallE n (crossBall q ∩ coordSub q n) := by
  rw [← image_zeroExt_crossBall h]
  exact (isPLBall_crossBall n).of_plEquiv (plEquivZeroExt h _)

/-- The subsphere `crossSphere (q+1) ∩ coordSub (q+1) (n+1)` is a PL `n`-sphere. -/
theorem isPLSphere_crossSphere_inter (h : n ≤ q) :
    IsPLSphere n (crossSphere (q + 1) ∩ coordSub (q + 1) (n + 1)) := by
  rw [← image_zeroExt_crossSphere (Nat.succ_le_succ h)]
  exact (isPLSphere_crossSphere n).of_plEquiv (plEquivZeroExt _ _)

/-- The PL boundary of the sub-ball is the subsphere. -/
theorem plBoundary_crossBall_inter (h : n ≤ q) :
    plBoundary n (crossBall q ∩ coordSub q n) = crossSphere q ∩ coordSub q n := by
  rw [← image_zeroExt_crossBall h, (plEquivZeroExt h _).plBoundary_target (isPLBall_crossBall n),
    plBoundary_crossBall, ← image_zeroExt_crossSphere h]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, crossSphere_subset_crossBall hx⟩, hx, rfl⟩

/-! ### Cones -/

/-- The trace of the ball on a cone `L` (closed under nonnegative scaling) is the cone from `0` on
the trace of the sphere, provided the latter is nonempty. -/
theorem coneSet_zero_crossSphere_inter {L : Set (Fin q → ℝ)}
    (hL : ∀ x ∈ L, ∀ t : ℝ, 0 ≤ t → t • x ∈ L) (hne : (crossSphere q ∩ L).Nonempty) :
    coneSet 0 (crossSphere q ∩ L) = crossBall q ∩ L := by
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hyL⟩, t, ht, rfl⟩
    rw [smul_zero, add_zero]
    refine ⟨?_, hL y hyL t ht.1⟩
    rw [mem_crossBall, l1Norm_smul, abs_of_nonneg ht.1, (mem_crossSphere.1 hy), mul_one]
    exact ht.2
  · rintro ⟨hx, hxL⟩
    by_cases hx0 : x = 0
    · obtain ⟨y, hy⟩ := hne
      exact ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp [hx0]⟩
    · have hs : 0 < l1Norm x := lt_of_le_of_ne (l1Norm_nonneg x)
        (Ne.symm (mt l1Norm_eq_zero_iff.1 hx0))
      refine ⟨(l1Norm x)⁻¹ • x, ⟨?_, hL x hxL _ (inv_nonneg.2 hs.le)⟩, l1Norm x,
        ⟨hs.le, hx⟩, ?_⟩
      · rw [mem_crossSphere, l1Norm_smul, abs_of_pos (inv_pos.2 hs), inv_mul_cancel₀ hs.ne']
      · rw [smul_zero, add_zero, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

/-- `Pi.single i 1` lies on the sphere. -/
theorem single_mem_crossSphere (i : Fin q) : (Pi.single i 1 : Fin q → ℝ) ∈ crossSphere q := by
  rw [mem_crossSphere, l1Norm, Finset.sum_eq_single i (fun j _ hj => by simp [hj])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

theorem crossSphere_nonempty (hq : 0 < q) : (crossSphere q).Nonempty :=
  ⟨Pi.single ⟨0, hq⟩ 1, single_mem_crossSphere _⟩

theorem coneSet_zero_crossSphere (hq : 0 < q) : coneSet 0 (crossSphere q) = crossBall q := by
  simpa using coneSet_zero_crossSphere_inter (L := univ) (fun _ _ _ _ => mem_univ _)
    (by simpa using crossSphere_nonempty hq)

theorem coneSet_zero_crossSphere_coordSub (hn : 0 < n) (h : n ≤ q) :
    coneSet 0 (crossSphere q ∩ coordSub q n) = crossBall q ∩ coordSub q n :=
  coneSet_zero_crossSphere_inter (fun x hx t _ => smul_mem_coordSub t hx)
    ⟨_, single_mem_crossSphere ⟨0, by omega⟩, single_mem_coordSub hn 1⟩

theorem isConeInjective_zero_crossSphere (q : ℕ) :
    IsConeInjective (0 : Fin q → ℝ) (crossSphere q) := by
  intro y hy y' hy' t ht t' ht' h
  simp only [smul_zero, add_zero] at h
  have hn := congrArg l1Norm h
  rw [l1Norm_smul, l1Norm_smul, abs_of_nonneg ht.1, abs_of_nonneg ht'.1, (mem_crossSphere.1 hy), (mem_crossSphere.1 hy'),
    mul_one, mul_one] at hn
  subst hn
  rcases eq_or_ne t 0 with rfl | ht0
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, smul_right_injective _ ht0 h⟩

/-! ### Hemispheres -/

/-- The equator `{x₀ = 0}` of `crossSphere (q+1)`. -/
def equator (q : ℕ) : Set (Fin (q + 1) → ℝ) :=
  crossSphere (q + 1) ∩ {x | x 0 = 0}

/-- The hemisphere `{s · x₀ ≥ 0}` of `crossSphere (q+1)`. -/
def hemisphere (q : ℕ) (s : ℝ) : Set (Fin (q + 1) → ℝ) :=
  crossSphere (q + 1) ∩ {x | 0 ≤ s * x 0}

theorem equator_subset_hemisphere (s : ℝ) : equator q ⊆ hemisphere q s :=
  fun x hx => ⟨hx.1, by rw [mem_ofPred_eq, hx.2, mul_zero]⟩

/-- The trace of the hemisphere on `L` is the cone from the pole `s • e₀` on the trace of the
equator, for `s = ±1`, when `L` is a linear subspace containing `e₀` and meeting the equator
on the sphere. -/
theorem coneSet_hemisphere_inter {s : ℝ} (hs : |s| = 1) {L : Set (Fin (q + 1) → ℝ)}
    (hL0 : (Pi.single 0 1 : Fin (q + 1) → ℝ) ∈ L) (hLadd : ∀ x ∈ L, ∀ y ∈ L, x + y ∈ L)
    (hLsmul : ∀ x ∈ L, ∀ t : ℝ, t • x ∈ L) (hne : (equator q ∩ L).Nonempty) :
    coneSet (s • Pi.single 0 1) (equator q ∩ L) = hemisphere q s ∩ L := by
  have hs2 : s * s = 1 := by
    rcases abs_eq (zero_le_one' ℝ) |>.1 hs with h | h <;> rw [h] <;> norm_num
  ext x
  constructor
  · rintro ⟨y, ⟨⟨hy, hy0⟩, hyL⟩, t, ht, rfl⟩
    have hy0 : y 0 = 0 := hy0
    have hyl : ∑ i : Fin q, |y i.succ| = 1 := by
      have := (mem_crossSphere.1 hy)
      rwa [l1Norm_succ, hy0, abs_zero, zero_add] at this
    refine ⟨⟨?_, ?_⟩, hLadd _ (hLsmul y hyL t) _ (hLsmul _ (hLsmul _ hL0 s) (1 - t))⟩
    · rw [mem_crossSphere, l1Norm_succ]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy0, mul_zero, zero_add,
        Pi.single_eq_same, mul_one, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
        Pi.single_eq_of_ne, add_zero, abs_mul, abs_of_nonneg ht.1, hs]
      rw [← Finset.mul_sum, hyl, abs_of_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t)]
      ring
    · simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy0, mul_zero,
        zero_add, Pi.single_eq_same, mul_one]
      nlinarith [ht.2]
  · rintro ⟨⟨hx, hx0⟩, hxL⟩
    have hx0 : 0 ≤ s * x 0 := hx0
    have hxl : |x 0| + ∑ i : Fin q, |x i.succ| = 1 := by rw [← l1Norm_succ]; exact (mem_crossSphere.1 hx)
    have habs : |x 0| = s * x 0 := by
      rw [← abs_of_nonneg hx0, abs_mul, hs, one_mul]
    by_cases h1 : s * x 0 = 1
    · -- `x` is the pole
      obtain ⟨y, hy⟩ := hne
      refine ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hrest : ∀ i : Fin q, x i.succ = 0 := by
        have hsum : ∑ i : Fin q, |x i.succ| = 0 := by linarith
        intro i
        exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 hsum i
          (Finset.mem_univ i))
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [zero_smul, sub_zero, one_smul, zero_add, Pi.smul_apply, Pi.single_eq_same,
          smul_eq_mul, mul_one]
        have : x 0 = s * (s * x 0) := by rw [← mul_assoc, hs2, one_mul]
        rw [h1, mul_one] at this
        exact this
      · simp [hrest i]
    · set t := 1 - s * x 0 with ht
      have ht0 : 0 < t := by
        have : s * x 0 ≤ 1 := by rw [← habs]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (x (Fin.succ i))]
        have : s * x 0 ≠ 1 := h1
        rw [ht]
        exact sub_pos.2 (lt_of_le_of_ne ‹_› this)
      set y := t⁻¹ • (x - x 0 • Pi.single 0 1) with hy
      have hy0 : y 0 = 0 := by simp [hy]
      have hysucc : ∀ i : Fin q, y i.succ = t⁻¹ * x i.succ := fun i => by
        simp [hy, Fin.succ_ne_zero]
      have hyL : y ∈ L := by
        rw [hy, sub_eq_add_neg, ← neg_smul]
        exact hLsmul _ (hLadd _ hxL _ (hLsmul _ hL0 _)) _
      refine ⟨y, ⟨⟨?_, hy0⟩, hyL⟩, t, ⟨ht0.le, ?_⟩, ?_⟩
      · rw [mem_crossSphere, l1Norm_succ, hy0, abs_zero, zero_add]
        simp only [hysucc, abs_mul, abs_of_pos (inv_pos.2 ht0)]
        rw [← Finset.mul_sum]
        have : ∑ i : Fin q, |x i.succ| = t := by rw [ht, ← habs]; linarith
        rw [this, inv_mul_cancel₀ ht0.ne']
      · rw [ht]
        linarith
      · rw [hy, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul, smul_smul, ht]
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
            mul_one, sub_self, zero_add]
          rw [sub_sub_cancel]
          linear_combination (-(x 0)) * hs2
        · simp [Fin.succ_ne_zero]

/-- The hemisphere is the cone from its pole on the equator. -/
theorem coneSet_hemisphere (hq : 0 < q) {s : ℝ} (hs : |s| = 1) :
    coneSet (s • Pi.single 0 1) (equator q) = hemisphere q s := by
  have := coneSet_hemisphere_inter (L := univ) hs (mem_univ _) (fun _ _ _ _ => mem_univ _)
    (fun _ _ _ => mem_univ _) ⟨Pi.single (⟨1, by omega⟩ : Fin (q + 1)) 1, ⟨single_mem_crossSphere _,
      by simp [Fin.ext_iff]⟩, mem_univ _⟩
  simpa using this

/-- The hemisphere of a subsphere is the cone from the pole on the equator of the subsphere
(`m ≥ 2`: the subsphere has dimension `≥ 1`). -/
theorem coneSet_hemisphere_coordSub {m : ℕ} (hm : 2 ≤ m) (hmq : m ≤ q + 1) {s : ℝ}
    (hs : |s| = 1) :
    coneSet (s • Pi.single 0 1) (equator q ∩ coordSub (q + 1) m) =
      hemisphere q s ∩ coordSub (q + 1) m :=
  coneSet_hemisphere_inter hs (single_mem_coordSub (by simp; omega) 1)
    (fun _ hx _ hy => add_mem_coordSub hx hy) (fun _ hx t => smul_mem_coordSub t hx)
    ⟨Pi.single (⟨1, by omega⟩ : Fin (q + 1)) 1, ⟨single_mem_crossSphere _,
      by simp [Fin.ext_iff]⟩, single_mem_coordSub (by simp; omega) 1⟩

theorem isConeInjective_hemisphere {s : ℝ} (hs : s ≠ 0) :
    IsConeInjective (s • Pi.single 0 1 : Fin (q + 1) → ℝ) (equator q) := by
  intro y hy y' hy' t ht t' ht' h
  have h0 := congrFun h 0
  have hy0 : y 0 = 0 := hy.2
  have hy0' : y' 0 = 0 := hy'.2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy0, hy0', Pi.single_eq_same,
    mul_one, mul_zero, zero_add] at h0
  have htt : t = t' := by
    have : (1 - t) * s = (1 - t') * s := h0
    have := mul_right_cancel₀ hs this
    linarith
  subst htt
  rcases eq_or_ne t 0 with rfl | ht0
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, smul_right_injective _ ht0 (add_right_cancel h)⟩

/-! ### The equator is the model sphere one dimension down -/

/-- `x ↦ (0, x)`, `ℝ^q → ℝ^(q+1)`. -/
def consZero (q : ℕ) : (Fin q → ℝ) →L[ℝ] (Fin (q + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => Fin.cons 0 x
      map_add' := fun x y => by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp
      map_smul' := fun t x => by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp }

/-- `x ↦ (x₁, …, x_q)`, `ℝ^(q+1) → ℝ^q`. -/
def dropZero (q : ℕ) : (Fin (q + 1) → ℝ) →L[ℝ] (Fin q → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

theorem consZero_apply_zero (x : Fin q → ℝ) : consZero q x 0 = 0 := rfl

theorem consZero_apply_succ (x : Fin q → ℝ) (i : Fin q) : consZero q x i.succ = x i := rfl

theorem dropZero_apply (y : Fin (q + 1) → ℝ) (i : Fin q) : dropZero q y i = y i.succ := rfl

theorem dropZero_consZero (x : Fin q → ℝ) : dropZero q (consZero q x) = x := rfl

theorem consZero_dropZero {y : Fin (q + 1) → ℝ} (hy : y 0 = 0) : consZero q (dropZero q y) = y := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact hy.symm
  · rfl

theorem l1Norm_consZero (x : Fin q → ℝ) : l1Norm (consZero q x) = l1Norm x := by
  rw [l1Norm_succ, consZero_apply_zero, abs_zero, zero_add]
  rfl

theorem image_consZero_crossSphere : consZero q '' crossSphere q = equator q := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by rw [mem_crossSphere, l1Norm_consZero]; exact hx, consZero_apply_zero x⟩
  · rintro ⟨hy, hy0⟩
    refine ⟨dropZero q y, ?_, consZero_dropZero hy0⟩
    rw [mem_crossSphere, ← l1Norm_consZero, consZero_dropZero hy0]
    exact hy

theorem consZero_mem_coordSub_iff {x : Fin q → ℝ} :
    consZero q x ∈ coordSub (q + 1) (n + 1) ↔ x ∈ coordSub q n := by
  constructor
  · intro h i hi
    have := h i.succ (by simp; omega)
    rwa [consZero_apply_succ] at this
  · intro h i hi
    induction i using Fin.cases with
    | zero => simp at hi
    | succ i =>
      rw [consZero_apply_succ]
      exact h i (by simp at hi; omega)

/-- The model sphere `crossSphere q` is the equator of `crossSphere (q+1)`, as a pair. -/
def plEquivEquator (q : ℕ) : PLEquiv (crossSphere q) (equator q) :=
  PLEquiv.ofInverse (consZero q) (dropZero q)
    (isPLOn_continuousAffineMap (consZero q).toContinuousAffineMap _)
    (isPLOn_continuousAffineMap (dropZero q).toContinuousAffineMap _)
    (fun x hx => image_consZero_crossSphere ▸ mem_image_of_mem _ hx)
    (fun y hy => by
      rw [← image_consZero_crossSphere] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rwa [dropZero_consZero])
    (fun x _ => dropZero_consZero x)
    (fun y hy => consZero_dropZero hy.2)

theorem plEquivEquator_apply (x : crossSphere q) :
    ((plEquivEquator q).toHomeomorph x : Fin (q + 1) → ℝ) = consZero q x :=
  rfl

theorem plEquivEquator_mapsPair :
    (plEquivEquator q).MapsPair (coordSub q n) (coordSub (q + 1) (n + 1)) := fun x => by
  rw [plEquivEquator_apply, consZero_mem_coordSub_iff]

theorem equator_inter_coordSub :
    equator q ∩ coordSub (q + 1) (n + 1) = consZero q '' (crossSphere q ∩ coordSub q n) := by
  rw [← image_consZero_crossSphere]
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, consZero_mem_coordSub_iff.1 hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxL⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, consZero_mem_coordSub_iff.2 hxL⟩

/-- The trace of the hemisphere on the first coordinate axis is its pole. -/
theorem hemisphere_inter_coordSub_one {s : ℝ} (hs : |s| = 1) :
    hemisphere q s ∩ coordSub (q + 1) 1 = {s • Pi.single 0 1} := by
  have hs2 : s * s = 1 := by
    rcases abs_eq (zero_le_one' ℝ) |>.1 hs with h | h <;> rw [h] <;> norm_num
  ext x
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx, hx0⟩, hxL⟩
    have hx0 : 0 ≤ s * x 0 := hx0
    have hrest : ∀ i : Fin q, x i.succ = 0 := fun i => hxL i.succ (by simp)
    have hl : |x 0| = 1 := by
      have := mem_crossSphere.1 hx
      rw [l1Norm_succ] at this
      simpa [hrest] using this
    have habs : |x 0| = s * x 0 := by
      rw [← abs_of_nonneg hx0, abs_mul, hs, one_mul]
    have hx0s : x 0 = s := by
      have : s * x 0 = 1 := by rw [← habs, hl]
      calc x 0 = (s * s) * x 0 := by rw [hs2, one_mul]
        _ = s * (s * x 0) := by ring
        _ = s := by rw [this, mul_one]
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hx0s]
    · simp [hrest i, Fin.succ_ne_zero]
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_crossSphere, l1Norm_succ]
      simp [hs, Fin.succ_ne_zero]
    · show 0 ≤ s * (s • (Pi.single 0 1 : Fin (q + 1) → ℝ)) 0
      simp [hs2]
    · intro i hi
      have : i ≠ 0 := fun h => by subst h; simp at hi
      simp [this]

end TopComb
