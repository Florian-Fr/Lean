module

public import TopComb.MetricEmbeddings.DistanceSums
public import TauCeti.Topology.MetricSpace.CATZero
public import Mathlib.InformationTheory.Hamming
import TopComb.Convex.CATZero

/-!
# The distortion of the Hamming cube

Let `f` map the vertices of the cube `{0, 1}^m`, written as `Fin m → Bool`, to a Euclidean space or,
more generally, to a CAT(0) space. The sum of the squares of the images of the long diagonals is at
most the sum of the squares of the images of the edges. The proof is an induction on `m`, with the
inequality between the diagonals and the sides of a quadrilateral. Consequently every map of the
cube with the Hamming metric to a Euclidean space has distortion at least `√m`. The inclusion
`{0, 1}^m ⊆ ℝ^m` has distortion `√m`.

## Main results

* `sum_dist_sq_compl_le`: the inequality between long diagonals and edges, in CAT(0) spaces.
* `sqrt_le_of_isDEmbeddingOf_hammingDist`: a `D`-embedding of the Hamming cube of dimension `m` in a
  CAT(0) space has `D ≥ √m`.
* `cubeInclusion`, `dist_cubeInclusion`, `isDEmbeddingOf_cubeInclusion`: the inclusion in `ℝ^m`.
* `distortion_cubeInclusion`: the inclusion has distortion `√m`.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Theorem 15.4.1.
* P. Enflo, *On the nonexistence of uniform homeomorphisms between `L_p`-spaces*, Ark. Mat. 8
  (1969), 103–105.
-/

@[expose] public section

open Function TauCeti

namespace TopComb.MetricEmbeddings

/-- Sums over the vertices of the cube of dimension `m + 1`, by the first coordinate. -/
private theorem sum_cube_succ {m : ℕ} (F : (Fin (m + 1) → Bool) → ℝ) :
    ∑ x, F x = ∑ y : Fin m → Bool, F (Fin.cons false y) + ∑ y : Fin m → Bool,
      F (Fin.cons true y) := by
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  rfl

private theorem compl_cons {m : ℕ} (b : Bool) (y : Fin m → Bool) :
    (Fin.cons b y : Fin (m + 1) → Bool)ᶜ = Fin.cons (!b) yᶜ := by
  ext i
  cases i using Fin.cases <;> simp

/-- **Long diagonals and edges of the cube.** For a map `f` from the vertices of the cube to a
CAT(0) space, for example a Euclidean space, the sum of the squares of the lengths of the long
diagonals is at most the sum of the squares of the lengths of the edges. Here every diagonal and
every edge is counted twice, once for each end (J. Matoušek, *Lectures on Discrete Geometry*, proof
of Theorem 15.4.1). -/
theorem sum_dist_sq_compl_le {X : Type*} [MetricSpace X] [IsCATZeroSpace X] {m : ℕ}
    (f : (Fin m → Bool) → X) :
    ∑ x, dist (f x) (f xᶜ) ^ 2 ≤ ∑ x, ∑ i, dist (f x) (f (update x i (!x i))) ^ 2 := by
  induction m with
  | zero =>
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Subsingleton.elim xᶜ x]
    simp
  | succ m ih =>
    let f₀ : (Fin m → Bool) → X := fun y => f (Fin.cons false y)
    let f₁ : (Fin m → Bool) → X := fun y => f (Fin.cons true y)
    have hc : ∀ F : (Fin m → Bool) → ℝ, ∑ y, F yᶜ = ∑ y, F y := fun F =>
      (compl_involutive.toPerm (compl : (Fin m → Bool) → _)).sum_comp Finset.univ F (by simp)
    -- the quadrilaterals of two opposite edges between the subcubes
    have h1 : ∑ y, dist (f₀ y) (f₁ yᶜ) ^ 2 + ∑ y, dist (f₁ y) (f₀ yᶜ) ^ 2 ≤
        ∑ y, dist (f₀ y) (f₀ yᶜ) ^ 2 + ∑ y, dist (f₁ y) (f₁ yᶜ) ^ 2 +
          (∑ y, dist (f₀ y) (f₁ y) ^ 2 + ∑ y, dist (f₁ y) (f₀ y) ^ 2) := by
      rw [← hc fun y => dist (f₁ y) (f₀ y) ^ 2, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      have := catZero_quadrilateral_inequality (f₀ y) (f₁ y) (f₀ yᶜ) (f₁ yᶜ)
      rw [dist_comm (f₁ yᶜ)]
      nlinarith [sq_nonneg (dist (f₀ y) (f₁ y) - dist (f₀ yᶜ) (f₁ yᶜ))]
    rw [sum_cube_succ, sum_cube_succ]
    simp only [compl_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero,
      ← Fin.cons_update, Finset.sum_add_distrib, Bool.not_false, Bool.not_true]
    have h2 := ih f₀
    have h3 := ih f₁
    simp only [f₀, f₁] at h1 h2 h3
    linarith

/-- The Hamming distance of a vertex of the cube from the opposite vertex. -/
theorem hammingDist_compl {m : ℕ} (x : Fin m → Bool) : hammingDist x xᶜ = m := by
  simp [hammingDist]

/-- The Hamming distance of two adjacent vertices of the cube. -/
theorem hammingDist_update_not {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    hammingDist x (update x i (!x i)) = 1 := by
  rw [hammingDist, Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- The Hamming distance as a metric. -/
theorem isMetric_hammingDist (m : ℕ) :
    IsMetric fun u v : Fin m → Bool => (hammingDist u v : ℝ) where
  self u := by simp
  comm u v := by rw [hammingDist_comm]
  triangle u v w := by exact_mod_cast hammingDist_triangle u v w
  eq_of_eq_zero h := by simpa using h

/-- **The Hamming cube is badly embeddable.** A `D`-embedding of the Hamming cube of dimension `m`
in a Euclidean space, or in a CAT(0) space, has `D ≥ √m`
(Enflo; J. Matoušek, *Lectures on Discrete Geometry*, Theorem 15.4.1). -/
theorem sqrt_le_of_isDEmbeddingOf_hammingDist {X : Type*} [MetricSpace X] [IsCATZeroSpace X]
    {m : ℕ} {D : ℝ} {f : (Fin m → Bool) → X}
    (h : IsDEmbeddingOf D (fun u v => (hammingDist u v : ℝ)) f) : √m ≤ D := by
  have hD := h.pos
  obtain ⟨-, r, hr, h⟩ := h
  rw [Real.sqrt_le_left hD.le]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using sq_nonneg D
  have h1 := sum_dist_sq_compl_le f
  have h2 : ∑ _x : Fin m → Bool, (r * m) ^ 2 ≤ ∑ x, dist (f x) (f xᶜ) ^ 2 := by
    gcongr with x _
    simpa [hammingDist_compl] using (h x xᶜ).1
  have h3 : ∑ x, ∑ i, dist (f x) (f (update x i (!x i))) ^ 2 ≤
      ∑ _x : Fin m → Bool, ∑ _i : Fin m, (D * r) ^ 2 := by
    gcongr with x _ i _
    simpa [hammingDist_update_not] using (h x (update x i (!x i))).2
  have h4 := h2.trans (h1.trans h3)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  have h5 := le_of_mul_le_mul_left h4 (by positivity)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h6 : r ^ 2 * m * m ≤ r ^ 2 * m * D ^ 2 := by linarith
  exact le_of_mul_le_mul_left h6 (by positivity)

/-! ### The inclusion in the Euclidean space -/

/-- The inclusion of the cube `{0, 1}^m` in the Euclidean space `ℝ^m`. -/
noncomputable def cubeInclusion (m : ℕ) (x : Fin m → Bool) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => if x i then 1 else 0

/-- The Euclidean distance of two vertices of the cube is the square root of the Hamming distance.
-/
theorem dist_cubeInclusion {m : ℕ} (x y : Fin m → Bool) :
    dist (cubeInclusion m x) (cubeInclusion m y) = √(hammingDist x y) := by
  rw [EuclideanSpace.dist_eq, hammingDist, Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cubeInclusion]
  cases x i <;> cases y i <;> simp

/-- The inclusion of the Hamming cube in the Euclidean space is a `√m`-embedding, for `m ≥ 1`. -/
theorem isDEmbeddingOf_cubeInclusion {m : ℕ} (hm : 1 ≤ m) :
    IsDEmbeddingOf (√m) (fun u v => (hammingDist u v : ℝ)) (cubeInclusion m) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : 0 < √(m : ℝ) := by positivity
  refine ⟨Real.one_le_sqrt.2 hm', (√m)⁻¹, by positivity, fun u v => ?_⟩
  rw [dist_cubeInclusion]
  have h0 : (0 : ℝ) ≤ hammingDist u v := by positivity
  have h1 : √(hammingDist u v : ℝ) * √(hammingDist u v) = hammingDist u v := Real.mul_self_sqrt h0
  constructor
  · rw [inv_mul_eq_div, div_le_iff₀ hs]
    have : √(hammingDist u v : ℝ) ≤ √m :=
      Real.sqrt_le_sqrt (by simpa using hammingDist_le_card_fintype (x := u) (y := v))
    nlinarith [Real.sqrt_nonneg (hammingDist u v : ℝ)]
  · rw [mul_inv_cancel₀ hs.ne', one_mul]
    rcases Nat.eq_zero_or_pos (hammingDist u v) with h | h
    · simp [h]
    · have h2 : 1 ≤ √(hammingDist u v : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast h)
      nlinarith

/-- **The inclusion of the cube is optimal.** The inclusion of the Hamming cube of dimension `m ≥ 1`
in the Euclidean space has distortion `√m`
(J. Matoušek, *Lectures on Discrete Geometry*, Theorem 15.4.1). -/
theorem distortion_cubeInclusion {m : ℕ} (hm : 1 ≤ m) :
    distortion (fun x : Hamming fun _ : Fin m => Bool => cubeInclusion m (Hamming.ofHamming x)) =
      ENNReal.ofReal (√m) :=
  le_antisymm (distortion_le_ofReal (isDEmbeddingOf_cubeInclusion hm))
    (le_distortion_iff.2 fun _ h => sqrt_le_of_isDEmbeddingOf_hammingDist h)

end TopComb.MetricEmbeddings
