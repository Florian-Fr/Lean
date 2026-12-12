module

public import FewVertices.Defs

@[expose] public section

/-! # Polyhedra cut out by affine functionals with integer coefficients

An affine functional on `Point n` is given by its integer coefficients: the constant term first,
then one coefficient for each coordinate (`Polyhedron.eval`). The set where finitely many of them
are nonnegative (`Polyhedron.region`) is closed and convex. If every functional has a nonzero
linear part, its interior is the set where all of them are positive, and its frontier is the set
of its points where one of them vanishes (`Polyhedron.frontier_region`).
-/

noncomputable section
namespace FewVertices
namespace Polyhedron

open Set Finset Metric

variable {n : ℕ}

/-- The affine functional `y ↦ g 0 + ∑ i, g (i+1) * y i`. -/
def eval (g : Fin (n+1) → ℤ) (y : Point n) : ℝ := (g 0 : ℝ) + ∑ i, (g i.succ : ℝ) * y i

theorem continuous_eval (g : Fin (n+1) → ℤ) : Continuous (eval g) :=
  continuous_const.add (continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((EuclideanSpace.proj i : Point n →L[ℝ] ℝ).continuous))

theorem sum_smul_apply {ι : Type*} [Fintype ι] (x : ι → ℝ) (p : ι → Point n) (i : Fin n) :
    (∑ v, x v • p v) i = ∑ v, x v * p v i := by
  simp

/-- The value of a functional at a point with integer coordinates. -/
theorem eval_toLp_intCast (g : Fin (n+1) → ℤ) (c : Fin n → ℤ) :
    eval g (WithLp.toLp 2 fun i => (c i : ℝ)) = ((g 0 + ∑ i, g i.succ * c i : ℤ) : ℝ) := by
  simp [eval]

theorem eval_smul (g : Fin (n+1) → ℤ) (c : ℝ) (y : Point n) :
    eval g (c • y) = g 0 + c * (eval g y - g 0) := by
  simp only [eval, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

/-- An affine functional takes a convex combination to the convex combination of its values. -/
theorem eval_sum {ι : Type*} [Fintype ι] (g : Fin (n+1) → ℤ) (x : ι → ℝ) (p : ι → Point n)
    (hx : ∑ v, x v = 1) : eval g (∑ v, x v • p v) = ∑ v, x v * eval g (p v) := by
  simp only [eval, sum_smul_apply, mul_add, sum_add_distrib, ← sum_mul, hx, one_mul, mul_sum]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => by ring

theorem eval_add_smul_single (g : Fin (n+1) → ℤ) (y : Point n) (t : ℝ) (i : Fin n) :
    eval g (y + t • EuclideanSpace.single i 1) = eval g y + t * g i.succ := by
  simp only [eval, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_add,
    sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The polyhedron where all the given functionals are nonnegative. -/
def region {m : ℕ} (g : Fin m → Fin (n+1) → ℤ) : Set (Point n) := {y | ∀ k, 0 ≤ eval (g k) y}

variable {m : ℕ} (g : Fin m → Fin (n+1) → ℤ)

theorem isClosed_region : IsClosed (region g) := by
  have : region g = ⋂ k, {y | 0 ≤ eval (g k) y} := by ext; simp [region]
  rw [this]
  exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_eval (g k))

theorem convex_region : Convex ℝ (region g) := by
  intro y hy z hz a b ha hb hab k
  have h := eval_sum (g k) ![a, b] ![y, z] (by simpa using hab)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h]
  exact add_nonneg (mul_nonneg ha (hy k)) (mul_nonneg hb (hz k))

theorem strict_subset_interior : {y | ∀ k, 0 < eval (g k) y} ⊆ interior (region g) := by
  refine interior_maximal (fun y (hy : ∀ k, 0 < eval (g k) y) k => (hy k).le) ?_
  have : {y | ∀ k, 0 < eval (g k) y} = ⋂ k, {y | 0 < eval (g k) y} := by ext; simp
  rw [this]
  exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_eval (g k))

/-- In the interior of the polyhedron, every functional with a nonzero linear part is positive. -/
theorem pos_of_mem_interior {y : Point n} (hy : y ∈ interior (region g)) (k : Fin m)
    (hk : ∃ i : Fin n, g k i.succ ≠ 0) : 0 < eval (g k) y := by
  obtain ⟨i, hi⟩ := hk
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  by_contra hneg
  rw [not_lt] at hneg
  set c : ℝ := ((g k i.succ : ℤ) : ℝ)
  have hc : c ≠ 0 := by simpa [c] using hi
  set t : ℝ := if 0 < c then -(ε / 2) else ε / 2
  have ht : |t| = ε / 2 := by
    simp only [t]
    split_ifs <;> simp [abs_of_pos (half_pos hε)]
  have htc : t * c < 0 := by
    simp only [t]
    split_ifs with h
    · nlinarith
    · have : c < 0 := lt_of_le_of_ne (not_lt.mp h) hc
      nlinarith
  have hmem : y + t • EuclideanSpace.single i 1 ∈ ball y ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single,
      norm_one, mul_one, Real.norm_eq_abs, ht]
    linarith
  have := hball hmem k
  rw [eval_add_smul_single] at this
  linarith

/-- The frontier of a polyhedron whose functionals have nonzero linear parts consists of its
points where one of the functionals vanishes. -/
theorem frontier_region (hg : ∀ k, ∃ i : Fin n, g k i.succ ≠ 0) :
    frontier (region g) = {y | y ∈ region g ∧ ∃ k, eval (g k) y = 0} := by
  ext y
  rw [frontier, (isClosed_region g).closure_eq]
  constructor
  · rintro ⟨hy, hint⟩
    refine ⟨hy, ?_⟩
    by_contra h
    exact hint (strict_subset_interior g fun k => lt_of_le_of_ne (hy k) fun e => h ⟨k, e.symm⟩)
  · rintro ⟨hy, k, hk⟩
    exact ⟨hy, fun hint => (pos_of_mem_interior g hint k (hg k)).ne' hk⟩

end Polyhedron

/-- A set of points with uniformly bounded coordinates is bounded. -/
theorem isBounded_of_abs_le {n : ℕ} {S : Set (Point n)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y ∈ S, ∀ i, |y i| ≤ C) : Bornology.IsBounded S := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨n * C, fun y hy => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hR : 0 ≤ (n : ℝ) * C := mul_nonneg (Nat.cast_nonneg n) hC
  refine (sq_le_sq₀ (norm_nonneg y) hR).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i, ‖y i‖ ^ 2 ≤ ∑ _i : Fin n, C ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs, sq_abs]
          exact sq_le_sq' (abs_le.mp (h y hy i)).1 (abs_le.mp (h y hy i)).2
    _ = n * C ^ 2 := by simp
    _ ≤ (n * C) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_self_pow two_ne_zero n)
          (sq_nonneg C)

end FewVertices
