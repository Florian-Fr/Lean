module

public import TopComb.MetricEmbeddings.Distortion
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Weighted sums of squared distances

For a function `ρ : V → V → ℝ` on a finite set `V` and weights `η : V → V → ℝ` let `sqSum η ρ` be
the sum of `η(u, v) ρ(u, v)²` over all ordered pairs. The ratio of two such sums changes under a
`D`-embedding at most by the factor `D²`. An inequality between two such sums that holds for all
maps of `V` to the line therefore gives a lower bound for the distortion of all maps of `V` to
Euclidean spaces.

## Main definitions

* `sqSum η ρ`: the sum of `η(u, v) ρ(u, v)²` over all ordered pairs `(u, v)`.
* `distanceRatio η φ ρ`: the square root of `sqSum φ ρ / sqSum η ρ`. For sets `E` and `F` of pairs
  the weights are the indicator functions `pairWeight E` and `pairWeight F`.

## Main results

* `IsDEmbeddingOf.sum_mul_pow_le`, `IsDEmbeddingOf.sqSum_le`: an inequality
  `∑ φ σ^p ≤ κ ∑ η σ^p` for the distances `σ` of the image of a `D`-embedding implies
  `∑ φ ρ^p ≤ D^p κ ∑ η ρ^p`.
* `IsDEmbeddingOf.distanceRatio_le`: the ratio grows at most by the factor `D`.
* `sqSum_le_of_real`: a linear inequality between squared distances holds in all inner product
  spaces if it holds on the line.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Sections 15.4 and 15.5.
-/

@[expose] public section

namespace TopComb.MetricEmbeddings

variable {V : Type*} [Fintype V] {Y : Type*} [PseudoMetricSpace Y]

/-- The sum of `η(u, v) ρ(u, v)²` over all ordered pairs `(u, v)`. -/
noncomputable def sqSum (η ρ : V → V → ℝ) : ℝ := ∑ u, ∑ v, η u v * ρ u v ^ 2

/-- The number `√(∑ φ(u, v) ρ(u, v)² / ∑ η(u, v) ρ(u, v)²)`; it is `0` if the denominator is `0`
(J. Matoušek, *Lectures on Discrete Geometry*, Sections 15.4 and 15.5). -/
noncomputable def distanceRatio (η φ ρ : V → V → ℝ) : ℝ := √(sqSum φ ρ / sqSum η ρ)

/-- The weights that count the pairs in a finite set. -/
def pairWeight [DecidableEq V] (E : Finset (V × V)) (u v : V) : ℝ := if (u, v) ∈ E then 1 else 0

omit [Fintype V] in
theorem pairWeight_nonneg [DecidableEq V] (E : Finset (V × V)) (u v : V) :
    0 ≤ pairWeight E u v := by
  unfold pairWeight
  split_ifs <;> simp

theorem sqSum_pairWeight [DecidableEq V] (E : Finset (V × V)) (ρ : V → V → ℝ) :
    sqSum (pairWeight E) ρ = ∑ e ∈ E, ρ e.1 e.2 ^ 2 := by
  rw [sqSum, ← Fintype.sum_prod_type' (f := fun u v => pairWeight E u v * ρ u v ^ 2)]
  simp [pairWeight, Finset.sum_ite_mem]

theorem sqSum_nonneg {η : V → V → ℝ} (hη : ∀ u v, 0 ≤ η u v) (ρ : V → V → ℝ) : 0 ≤ sqSum η ρ :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (hη u v) (sq_nonneg _)

variable {D : ℝ} {η φ ρ : V → V → ℝ}

/-- Let `f` be a `D`-embedding of the distances `ρ`, and let `σ` be the distances of the images. An
inequality `∑ φ σ^p ≤ κ ∑ η σ^p` with nonnegative weights implies `∑ φ ρ^p ≤ D^p κ ∑ η ρ^p`. -/
theorem IsDEmbeddingOf.sum_mul_pow_le {f : V → Y} (h : IsDEmbeddingOf D ρ f)
    (hρ : ∀ u v, 0 ≤ ρ u v) (hη : ∀ u v, 0 ≤ η u v) (hφ : ∀ u v, 0 ≤ φ u v) {κ : ℝ} (hκ : 0 ≤ κ)
    (p : ℕ) (hσ : ∑ u, ∑ v, φ u v * dist (f u) (f v) ^ p ≤
      κ * ∑ u, ∑ v, η u v * dist (f u) (f v) ^ p) :
    ∑ u, ∑ v, φ u v * ρ u v ^ p ≤ D ^ p * κ * ∑ u, ∑ v, η u v * ρ u v ^ p := by
  obtain ⟨hD, r, hr, h⟩ := h
  have hrp : 0 < r ^ p := by positivity
  refine le_of_mul_le_mul_left ?_ hrp
  calc r ^ p * ∑ u, ∑ v, φ u v * ρ u v ^ p = ∑ u, ∑ v, φ u v * (r * ρ u v) ^ p := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ u, ∑ v, φ u v * dist (f u) (f v) ^ p := by
        gcongr with u _ v _
        exacts [hφ u v, mul_nonneg hr.le (hρ u v), (h u v).1]
    _ ≤ κ * ∑ u, ∑ v, η u v * dist (f u) (f v) ^ p := hσ
    _ ≤ κ * ∑ u, ∑ v, η u v * (D * r * ρ u v) ^ p := by
        gcongr with u _ v _
        exacts [hη u v, (h u v).2]
    _ = r ^ p * (D ^ p * κ * ∑ u, ∑ v, η u v * ρ u v ^ p) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- The case `p = 2` of `IsDEmbeddingOf.sum_mul_pow_le`. -/
theorem IsDEmbeddingOf.sqSum_le {f : V → Y} (h : IsDEmbeddingOf D ρ f)
    (hρ : ∀ u v, 0 ≤ ρ u v) (hη : ∀ u v, 0 ≤ η u v) (hφ : ∀ u v, 0 ≤ φ u v) {κ : ℝ} (hκ : 0 ≤ κ)
    (hσ : sqSum φ (fun u v => dist (f u) (f v)) ≤ κ * sqSum η fun u v => dist (f u) (f v)) :
    sqSum φ ρ ≤ D ^ 2 * κ * sqSum η ρ := h.sum_mul_pow_le hρ hη hφ hκ 2 hσ

/-- **The ratio method**: if `f` is a `D`-embedding of the distances `ρ`, and `σ` are the distances
of the images, then the ratio of two weighted sums of squares satisfies `R(σ) ≥ R(ρ) / D`
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.4). -/
theorem IsDEmbeddingOf.distanceRatio_le {f : V → Y} (h : IsDEmbeddingOf D ρ f)
    (hρ : ∀ u v, 0 ≤ ρ u v) (hη : ∀ u v, 0 ≤ η u v) (hφ : ∀ u v, 0 ≤ φ u v) :
    distanceRatio η φ ρ ≤ D * distanceRatio η φ fun u v => dist (f u) (f v) := by
  set σ : V → V → ℝ := fun u v => dist (f u) (f v)
  have hD := h.pos
  rcases (sqSum_nonneg hη ρ).eq_or_lt with h0 | h0
  · rw [distanceRatio, ← h0, div_zero, Real.sqrt_zero]
    exact mul_nonneg hD.le (Real.sqrt_nonneg _)
  -- the sum of the images with the weights `η` is positive
  have h1 : 0 < sqSum η σ := by
    obtain ⟨-, r, hr, h⟩ := h
    refine lt_of_lt_of_le (mul_pos (pow_pos hr 2) h0) ?_
    simp only [sqSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    calc r ^ 2 * (η u v * ρ u v ^ 2) = η u v * (r * ρ u v) ^ 2 := by ring
      _ ≤ _ := by
        gcongr
        exacts [hη u v, mul_nonneg hr.le (hρ u v), (h u v).1]
  have h2 := h.sqSum_le hρ hη hφ (div_nonneg (sqSum_nonneg hφ σ) h1.le)
    (div_mul_cancel₀ _ h1.ne').ge
  rw [distanceRatio, distanceRatio, ← Real.sqrt_sq hD.le, ← Real.sqrt_mul (sq_nonneg D)]
  exact Real.sqrt_le_sqrt ((div_le_iff₀ h0).2 h2)

/-- **Reduction to the line.** A linear inequality between the squares of the distances of finitely
many points holds in every inner product space if it holds on the real line, since the square of the
distance is the sum of the squares of the differences of the coordinates
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.4). -/
theorem sqSum_le_of_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : ∀ g : V → ℝ, sqSum φ (fun u v => dist (g u) (g v)) ≤
      sqSum η fun u v => dist (g u) (g v)) (f : V → E) :
    sqSum φ (fun u v => dist (f u) (f v)) ≤ sqSum η fun u v => dist (f u) (f v) := by
  let S := Submodule.span ℝ (Set.range f)
  have hS : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  let b := stdOrthonormalBasis ℝ S
  let g : V → S := fun u => ⟨f u, Submodule.subset_span ⟨u, rfl⟩⟩
  have key : ∀ θ : V → V → ℝ, sqSum θ (fun u v => dist (f u) (f v)) =
      ∑ i, sqSum θ fun u v => dist (inner ℝ (b i) (g u)) (inner ℝ (b i) (g v)) := fun θ => by
    have h1 : ∀ u v, dist (f u) (f v) ^ 2 =
        ∑ i, dist (inner ℝ (b i) (g u)) (inner ℝ (b i) (g v)) ^ 2 := fun u v => by
      have h2 := b.sum_sq_norm_inner_right (g u - g v)
      simp only [inner_sub_right] at h2
      simp only [dist_eq_norm]
      rw [h2]
      rfl
    simp only [sqSum, h1, Finset.mul_sum]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset V))
      (t := (Finset.univ : Finset (Fin (Module.finrank ℝ S))))]
  rw [key, key]
  exact Finset.sum_le_sum fun i _ => h _

end TopComb.MetricEmbeddings
