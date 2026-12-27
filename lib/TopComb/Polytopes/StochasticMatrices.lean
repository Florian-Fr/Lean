module

public import TopComb.Polytopes.BirkhoffFacets
public import TopComb.Polytopes.PiFaces
public import TopComb.Basic.ProbabilitySimplex

/-!
# Stochastic matrices as affine maps between standard simplices

A matrix `M` with rows `M i` gives the linear map `x ↦ x ᵥ* M` that sends the `i`-th unit vector to
the `i`-th row. The maps between the hyperplanes "sum of the coordinates equal to one" are the
matrices with row sums `1`.

* `TopComb.Polytopes.existsUnique_matrix`: every affine map between the hyperplanes is given by
  exactly one matrix with row sums `1`.
* `TopComb.Polytopes.mapsTo_simplex_iff`: **the maps that send the standard simplex to the standard
  simplex are the matrices whose rows belong to the standard simplex**, so they form a product of
  simplices; `TopComb.Polytopes.setOf_mapsTo_simplex_eq_rowStochastic`: they are the row stochastic
  matrices.
* `TopComb.Polytopes.affineDim_pi_simplex`: the dimension of the product.
* `TopComb.Polytopes.setOf_mapsTo_barycenter_eq_doublyStochastic`: **the maps that also fix the
  barycenter are the doubly stochastic matrices**.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Examples 9.17.
-/

@[expose] public section

open Module Set Convex Matrix

namespace TopComb.Polytopes

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The sum of the coordinates of `x ᵥ* M` if `M` has the row sums `1`. -/
theorem sum_vecMul_of_row_sum {M : Matrix m n ℝ} (hM : ∀ i, ∑ j, M i j = 1) (x : m → ℝ) :
    ∑ j, (x ᵥ* M) j = ∑ i, x i := by
  simp only [vecMul, dotProduct]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hM, mul_one]

/-- **The affine maps between the hyperplanes** of the points with coordinate sum `1` correspond to
the matrices with row sums `1`. -/
theorem existsUnique_matrix (f : (m → ℝ) →ᵃ[ℝ] (n → ℝ))
    (hf : ∀ x, ∑ i, x i = 1 → ∑ j, f x j = 1) :
    ∃! M : Matrix m n ℝ, (∀ i, ∑ j, M i j = 1) ∧ ∀ x, ∑ i, x i = 1 → x ᵥ* M = f x := by
  classical
  have h1 : ∀ i, ∑ k, (Pi.single i 1 : m → ℝ) k = 1 := fun i => by simp
  refine ⟨Matrix.of fun i => f (Pi.single i 1), ⟨fun i => hf _ (h1 i), fun x hx => ?_⟩, ?_⟩
  · have h2 : f x = ∑ i, x i • f (Pi.single i 1) := by
      have h3 : x = Finset.univ.affineCombination ℝ (fun i => (Pi.single i 1 : m → ℝ)) x := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hx]
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [h3]
      rw [Finset.map_affineCombination _ _ _ hx,
        Finset.affineCombination_eq_linear_combination _ _ _ hx]
      rfl
    rw [h2]
    ext j
    simp [vecMul, dotProduct, Finset.sum_apply]
  · rintro M ⟨-, hM⟩
    ext i j
    rw [Matrix.of_apply, ← hM _ (h1 i), single_one_vecMul]
    rfl

/-- **The maps between standard simplices**: the matrix `M` sends the standard simplex to the
standard simplex if and only if every row of `M` belongs to the standard simplex. -/
theorem mapsTo_simplex_iff {M : Matrix m n ℝ} :
    MapsTo (fun x => x ᵥ* M) (simplex m) (simplex n) ↔ ∀ i, M i ∈ simplex n := by
  classical
  constructor
  · intro h i
    have h1 : (Pi.single i 1 : m → ℝ) ᵥ* M ∈ simplex n := h (single_mem_simplex i)
    rwa [single_one_vecMul] at h1
  · intro h x hx
    refine ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (hx.1 i) ((h i).1 j), ?_⟩
    rw [sum_vecMul_of_row_sum (fun i => (h i).2), hx.2]

/-- The matrices that send the standard simplex to the standard simplex form a product of standard
simplices. -/
theorem setOf_mapsTo_simplex :
    {M : Matrix m n ℝ | MapsTo (fun x => x ᵥ* M) (simplex m) (simplex n)} =
      univ.pi fun _ : m => simplex n := by
  ext M
  rw [mem_ofPred_eq, mapsTo_simplex_iff]
  exact ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩

/-- **The maps from the standard simplex to itself are the row stochastic matrices.** -/
theorem setOf_mapsTo_simplex_eq_rowStochastic [DecidableEq n] :
    {M : Matrix n n ℝ | MapsTo (fun x => x ᵥ* M) (simplex n) (simplex n)} =
      rowStochastic ℝ n := by
  ext M
  rw [mem_ofPred_eq, mapsTo_simplex_iff, SetLike.mem_coe, mem_rowStochastic_iff_sum]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩

/-- A standard simplex is a polytope. -/
theorem isPolytope_probabilitySimplex (n : Type*) [Fintype n] : IsPolytope (simplex n) := by
  classical
  refine ⟨Finset.univ.image fun i : n => (Pi.single i 1 : n → ℝ), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, image_univ, convexHull_range_single_eq_simplex]

/-- The dimension of a standard simplex is one less than the number of its vertices. -/
theorem affineDim_probabilitySimplex (n : Type*) [Fintype n] :
    affineDim (simplex n) = Fintype.card n - 1 := by
  classical
  rw [← convexHull_range_single_eq_simplex, affineDim_eq_finrank_direction_affineSpan,
    affineSpan_convexHull, direction_affineSpan]
  rcases isEmpty_or_nonempty n with h | h
  · simp
  · have hli : AffineIndependent ℝ fun i : n => (Pi.single i 1 : n → ℝ) := by
      have h1 := (Pi.basisFun ℝ n).linearIndependent.affineIndependent
      rwa [show ⇑(Pi.basisFun ℝ n) = fun i => Pi.single i 1 from
        funext fun i => Pi.basisFun_apply ℝ n i] at h1
    exact hli.finrank_vectorSpan (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm

/-- The dimension of the set of the maps between two standard simplices. -/
theorem affineDim_pi_simplex [Nonempty n] :
    affineDim (univ.pi fun _ : m => simplex n) = Fintype.card m * (Fintype.card n - 1) := by
  classical
  rw [affineDim_pi fun _ => ⟨_, single_mem_simplex (Classical.arbitrary n)⟩]
  simp [affineDim_probabilitySimplex]

/-- **The maps that fix the barycenter**: a matrix sends the standard simplex to itself and fixes
its barycenter if and only if it is doubly stochastic. -/
theorem setOf_mapsTo_barycenter_eq_doublyStochastic [DecidableEq n] :
    {M : Matrix n n ℝ | MapsTo (fun x => x ᵥ* M) (simplex n) (simplex n) ∧
      (fun _ => (Fintype.card n : ℝ)⁻¹) ᵥ* M = fun _ => (Fintype.card n : ℝ)⁻¹} =
      doublyStochastic ℝ n := by
  ext M
  rw [mem_ofPred_eq, mapsTo_simplex_iff, SetLike.mem_coe, mem_doublyStochastic_iff_sum]
  have h1 : ((fun _ => (Fintype.card n : ℝ)⁻¹) ᵥ* M = fun _ => (Fintype.card n : ℝ)⁻¹) ↔
      ∀ j, ∑ i, M i j = 1 := by
    rw [funext_iff]
    refine forall_congr' fun j => ?_
    have h2 : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨j⟩).ne'
    simp only [vecMul, dotProduct, ← Finset.mul_sum]
    exact mul_eq_left₀ (inv_ne_zero h2)
  rw [h1]
  exact ⟨fun h => ⟨fun i => (h.1 i).1, fun i => (h.1 i).2, h.2⟩,
    fun h => ⟨fun i => ⟨h.1 i, h.2.1 i⟩, h.2.2⟩⟩

end TopComb.Polytopes
