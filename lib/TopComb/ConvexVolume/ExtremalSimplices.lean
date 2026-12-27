module

public import TopComb.ConvexVolume.SimplexGradients
public import TopComb.ConvexVolume.SimplexDeterminant
public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TopComb.Rips.Critical.RegularSimplex

/-!
# The largest simplex in a ball and the smallest simplex about a ball

Among the `n`-dimensional simplices in a ball the regular inscribed simplices are those of largest
volume, and among the simplices that contain a ball the regular circumscribed simplices are those of
smallest volume.

Both proofs apply Hadamard's inequality to an `(n + 1) × (n + 1)` matrix. For a simplex with the
vertices `sᵢ` in the ball of radius `R` around `c` its rows are the vectors `(R / √n, sᵢ - c)`, of
squared length at most `(1 + 1 / n) R²`; the determinant is `R / √n` times `n!` times the volume. In
the case of equality the rows are pairwise orthogonal, that is, `⟪sᵢ - c, sⱼ - c⟫ = -R² / n`. For a
simplex that contains the ball of radius `r` around `c` the rows are `(λᵢ(c) / (r √n), gᵢ)` with the
barycentric coordinates `λᵢ` and their gradients `gᵢ`. This matrix is inverse to the transpose of
the first one with `r √n` instead of `R / √n`, its rows are bounded by `r ‖gᵢ‖ ≤ λᵢ(c)`, and `∏
λᵢ(c) ≤ (n + 1) ^ (-(n + 1))` by the inequality of the arithmetic and geometric means.

## Main results

* `TopComb.regularSimplexVolume`: the volume of the regular simplex inscribed in the unit ball.
* `TopComb.volume_simplex_le_regularSimplexVolume`,
  `TopComb.volume_simplex_eq_regularSimplexVolume_iff`: the largest simplex in a ball.
* `TopComb.regularSimplexVolume_mul_le_volume_simplex`,
  `TopComb.volume_simplex_eq_regularSimplexVolume_mul_iff`: the smallest simplex about a ball.
* `TopComb.exists_equilateral_simplex`, `TopComb.closedBall_subset_closedInterior_of_equilateral`:
  regular simplices exist, and the inradius of a regular simplex is at least its circumradius
  divided by `n`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 13.2
* L. Fejes Tóth, *Regular Figures*, 1964
-/

@[expose] public section

open Module Set Metric Affine
open scoped RealInnerProductSpace Nat Matrix

namespace TopComb

/-! ### Two inequalities with their cases of equality -/

section Hadamard

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix κ κ ℝ} {d : κ → ℝ}

omit [DecidableEq κ] in
private theorem inner_toLp_row (A : Matrix κ κ ℝ) (i j : κ) :
    ⟪WithLp.toLp 2 (A i), WithLp.toLp 2 (A j)⟫ = A i ⬝ᵥ A j := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- **Hadamard's inequality** with upper bounds `dᵢ` for the squared norms of the rows. -/
theorem det_sq_le_prod (h : ∀ i, A i ⬝ᵥ A i ≤ d i) : A.det ^ 2 ≤ ∏ i, d i := by
  have h1 := Matrix.re_det_gram_le_prod_norm_sq (𝕜 := ℝ) fun i ↦ WithLp.toLp 2 (A i)
  rw [Matrix.det_gram_toLp_eq_det_sq] at h1
  refine h1.trans (Finset.prod_le_prod₀ (fun i _ ↦ sq_nonneg _) fun i _ ↦ ?_)
  rw [← real_inner_self_eq_norm_sq, inner_toLp_row]
  exact h i

/-- Equality in Hadamard's inequality with positive bounds `dᵢ` for the squared norms of the rows:
the rows are pairwise orthogonal and have the squared norms `dᵢ`. -/
theorem det_sq_eq_prod_iff (hd : ∀ i, 0 < d i) (h : ∀ i, A i ⬝ᵥ A i ≤ d i) :
    A.det ^ 2 = ∏ i, d i ↔ ∀ i j, A i ⬝ᵥ A j = if i = j then d i else 0 := by
  refine ⟨fun heq ↦ ?_, fun hA ↦ ?_⟩
  · set v : κ → EuclideanSpace ℝ κ := fun i ↦ WithLp.toLp 2 (A i) with hv
    have h0 (i) : ‖v i‖ ^ 2 ≤ d i := by
      rw [← real_inner_self_eq_norm_sq, inner_toLp_row]
      exact h i
    have h1 : A.det ^ 2 ≤ ∏ i, ‖v i‖ ^ 2 := by
      have h1 := Matrix.re_det_gram_le_prod_norm_sq (𝕜 := ℝ) v
      rwa [Matrix.det_gram_toLp_eq_det_sq] at h1
    have h2 : ∏ i, ‖v i‖ ^ 2 ≤ ∏ i, d i :=
      Finset.prod_le_prod₀ (fun i _ ↦ sq_nonneg _) fun i _ ↦ h0 i
    have h3 (i) : ‖v i‖ ^ 2 = d i := by
      by_contra hne
      have hlt := lt_of_le_of_ne (h0 i) hne
      have hpos (j) : 0 < ‖v j‖ ^ 2 := by
        refine (sq_nonneg _).lt_of_ne fun h ↦ ?_
        have h4 : ∏ i, ‖v i‖ ^ 2 = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h.symm
        have h5 : 0 < ∏ i, d i := Finset.prod_pos fun i _ ↦ hd i
        linarith
      have := Finset.prod_lt_prod₀ (fun i _ ↦ hpos i) (fun i _ ↦ h0 i) ⟨i, Finset.mem_univ i, hlt⟩
      linarith
    have h4 : (Matrix.gram ℝ v).det = ∏ i, ‖v i‖ ^ 2 := by
      rw [Matrix.det_gram_toLp_eq_det_sq]
      linarith
    have h5 := (Matrix.det_gram_eq_prod_norm_sq_iff (𝕜 := ℝ) v).1 (by simpa using h4)
    intro i j
    split_ifs with hij
    · rw [← hij, ← inner_toLp_row, real_inner_self_eq_norm_sq]
      exact h3 i
    · rcases h5 with ⟨k, hk⟩ | h5
      · have := h3 k
        rw [hk, norm_zero] at this
        have := hd k
        norm_num at *
        linarith
      · rw [← inner_toLp_row]
        exact h5 hij
  · have h1 : A * Aᵀ = Matrix.diagonal d := by
      ext i j
      rw [Matrix.mul_apply', Matrix.diagonal_apply]
      exact hA i j
    rw [sq, ← Matrix.det_diagonal, ← h1, Matrix.det_mul, Matrix.det_transpose]

end Hadamard

private theorem prod_le_inv_pow {m : ℕ} (hm : m ≠ 0) {μ : Fin m → ℝ} (h0 : ∀ i, 0 ≤ μ i)
    (h1 : ∑ i, μ i = 1) : ∏ i, μ i ≤ (1 / m) ^ m ∧
      (∏ i, μ i = (1 / m) ^ m → ∀ i, μ i = 1 / m) := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hw : ∑ _i : Fin m, (1 / m : ℝ) = 1 := by simp [hm0.ne']
  have hsum : ∑ i, (1 / m : ℝ) * μ i = 1 / m := by rw [← Finset.mul_sum, h1, mul_one]
  have h2 := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (1 / m : ℝ)) μ
    (fun _ _ ↦ by positivity) hw fun i _ ↦ h0 i
  have h3 := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' Finset.univ (fun _ ↦ (1 / m : ℝ)) μ
    (fun _ _ ↦ by positivity) hw fun i _ ↦ h0 i
  have hP : 0 ≤ ∏ i, μ i := Finset.prod_nonneg fun i _ ↦ h0 i
  rw [Real.finsetProd_rpow _ _ fun i _ ↦ h0 i, hsum] at h2 h3
  have h4 : ((∏ i, μ i) ^ (1 / m : ℝ)) ^ m = ∏ i, μ i := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP, one_div_mul_cancel hm0.ne', Real.rpow_one]
  refine ⟨?_, fun h i ↦ h3.1 ?_ i (Finset.mem_univ i)⟩
  · rw [← h4]
    gcongr
  · refine (pow_left_inj₀ (Real.rpow_nonneg hP _) (by positivity) hm).1 ?_
    rw [h4, h]

/-! ### The volume of the regular simplex -/

/-- The volume `((n + 1) / n) ^ (n / 2) √(n + 1) / n!` of the regular `n`-dimensional simplex
inscribed in the unit ball. -/
noncomputable def regularSimplexVolume (n : ℕ) : ℝ :=
  ((n + 1 : ℝ) / n) ^ (n / 2 : ℝ) * √(n + 1) / n !

/-- The volume of the regular simplex is positive. -/
theorem regularSimplexVolume_pos (n : ℕ) : 0 < regularSimplexVolume n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [regularSimplexVolume]
  · unfold regularSimplexVolume
    positivity

/-- The square of the volume of the regular simplex. -/
theorem factorial_mul_regularSimplexVolume_sq (n : ℕ) :
    (n ! * regularSimplexVolume n) ^ 2 = (n + 1 : ℝ) ^ (n + 1) / n ^ n := by
  have h1 : (0 : ℝ) < n ! := by positivity
  have h2 : (((n + 1 : ℝ) / n) ^ (n / 2 : ℝ)) ^ 2 = ((n + 1 : ℝ) / n) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
      div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  rw [regularSimplexVolume, mul_div_cancel₀ _ h1.ne', mul_pow, h2, Real.sq_sqrt (by positivity),
    div_pow, pow_succ]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The inner products of the vectors `(t, sᵢ - c)`. -/
theorem dotProduct_liftedVertexMatrix (o : OrthonormalBasis (Fin n) ℝ E) (v : Fin (n + 1) → E)
    (c : E) (t : ℝ) (i j : Fin (n + 1)) :
    liftedVertexMatrix o v c t i ⬝ᵥ liftedVertexMatrix o v c t j = t ^ 2 + ⟪v i - c, v j - c⟫ := by
  rw [← o.sum_inner_mul_inner (v i - c) (v j - c)]
  simp only [liftedVertexMatrix, dotProduct, Matrix.of_apply, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, ← sq, real_inner_comm (v i - c)]

/-! ### The normal form of a regular simplex -/

/-- The vertices `sᵢ` of an `n`-dimensional simplex in an `n`-dimensional space have the inner
products `⟪sᵢ - c, sᵢ - c⟫ = R²` and `⟪sᵢ - c, sⱼ - c⟫ = -R² / n` for `i ≠ j` if and only if they
lie on the sphere of radius `R` around `c` and have equal distances. -/
theorem forall_inner_vertex_iff_equilateral (hn : n ≠ 0) (hE : finrank ℝ E = n)
    (s : Simplex ℝ E n) {c : E} {R : ℝ} (hR : 0 ≤ R) :
    (∀ i j, ⟪s.points i - c, s.points j - c⟫ = if i = j then R ^ 2 else -(R ^ 2 / n)) ↔
      (∀ i, ‖s.points i - c‖ = R) ∧ s.Equilateral := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hdist (i j) : dist (s.points i) (s.points j) ^ 2 = ‖s.points i - c‖ ^ 2 -
      2 * ⟪s.points i - c, s.points j - c⟫ + ‖s.points j - c‖ ^ 2 := by
    rw [← norm_sub_sq_real, sub_sub_sub_cancel_right, dist_eq_norm]
  constructor
  · intro h
    have h1 (i) : ‖s.points i - c‖ = R := by
      have h2 := h i i
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h2
      exact (pow_left_inj₀ (norm_nonneg _) hR two_ne_zero).1 h2
    refine ⟨h1, √(2 * R ^ 2 + 2 * (R ^ 2 / n)), fun i j hij ↦ ?_⟩
    rw [← Real.sqrt_sq (dist_nonneg (x := s.points i) (y := s.points j)), hdist, h1, h1, h i j,
      ite_eq_right hij]
    congr 1
    ring
  · rintro ⟨h1, d, hd⟩ i j
    have h2 (i j) (hij : i ≠ j) : ⟪s.points i - c, s.points j - c⟫ = R ^ 2 - d ^ 2 / 2 := by
      have h3 := hdist i j
      rw [hd i j hij, h1, h1] at h3
      linarith
    split_ifs with hij
    · rw [← hij, real_inner_self_eq_norm_sq, h1]
    set z := ∑ k, (s.points k - c) with hz
    have hzi (k) : ⟪z, s.points k - c⟫ = R ^ 2 + n * (R ^ 2 - d ^ 2 / 2) := by
      rw [hz, sum_inner, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        Finset.sum_congr rfl fun l hl ↦ h2 l k (Finset.ne_of_mem_erase hl),
        real_inner_self_eq_norm_sq, h1]
      simp only [Finset.sum_const, Finset.mem_univ, Finset.card_erase_of_mem, Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel_right, nsmul_eq_mul]
    have hz0 : z = 0 := by
      have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
      have h3 : vectorSpan ℝ (range s.points) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [s.independent.finrank_vectorSpan (Fintype.card_fin _), hE])
      have h4 : z ∈ vectorSpan ℝ (range s.points) := h3 ▸ Submodule.mem_top
      have h5 : ∀ x ∈ vectorSpan ℝ (range s.points), ⟪z, x⟫ = 0 := by
        intro x hx
        rw [vectorSpan_def] at hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨_, ⟨k, rfl⟩, _, ⟨l, rfl⟩, rfl⟩ := hx
          change ⟪z, s.points k - s.points l⟫ = 0
          rw [← sub_sub_sub_cancel_right _ _ c, inner_sub_right, hzi, hzi, sub_self]
        | zero => exact inner_zero_right _
        | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
        | smul a x _ hx => rw [real_inner_smul_right, hx, mul_zero]
      exact inner_self_eq_zero.1 (h5 z h4)
    have h3 := hzi 0
    rw [hz0, inner_zero_left] at h3
    rw [h2 i j hij, eq_neg_iff_add_eq_zero]
    field_simp
    linarith

/-! ### The largest simplex in a ball -/

private theorem pos_radius (hn : n ≠ 0) (s : Simplex ℝ E n) {c : E} {R : ℝ}
    (h : ∀ i, ‖s.points i - c‖ ≤ R) : 0 < R := by
  by_contra! hR
  have h1 (i) : s.points i = c := by
    have h2 := (norm_nonneg _).trans (h i)
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm ((h i).trans hR) (norm_nonneg _)))
  have h2 : (0 : Fin (n + 1)) = Fin.last n := s.independent.injective ((h1 _).trans (h1 _).symm)
  exact hn (by simpa using (congrArg Fin.val h2).symm)

private theorem volume_sq_le_and_iff (hn : n ≠ 0) (o : OrthonormalBasis (Fin n) ℝ E)
    (s : Simplex ℝ E n) {c : E} {R : ℝ} (h : ∀ i, ‖s.points i - c‖ ≤ R) :
    (n ! * s.volume) ^ 2 ≤ (n ! * (regularSimplexVolume n * R ^ n)) ^ 2 ∧
    ((n ! * s.volume) ^ 2 = (n ! * (regularSimplexVolume n * R ^ n)) ^ 2 ↔
      ∀ i j, ⟪s.points i - c, s.points j - c⟫ = if i = j then R ^ 2 else -(R ^ 2 / n)) := by
  have hR := pos_radius hn s h
  have hn0 : (0 : ℝ) < n := by positivity
  set A := liftedVertexMatrix o s.points c (R / √n) with hA
  have ht : (R / √n) ^ 2 = R ^ 2 / n := by rw [div_pow, Real.sq_sqrt hn0.le]
  have hdot (i j) : A i ⬝ᵥ A j = R ^ 2 / n + ⟪s.points i - c, s.points j - c⟫ := by
    rw [hA, dotProduct_liftedVertexMatrix, ht]
  set D : ℝ := R ^ 2 / n + R ^ 2 with hD
  have hle (i) : A i ⬝ᵥ A i ≤ D := by
    rw [hdot, real_inner_self_eq_norm_sq, hD]
    gcongr
    exact h i
  have hdet : A.det ^ 2 = R ^ 2 / n * (n ! * s.volume) ^ 2 := by
    rw [← sq_abs, hA, abs_det_liftedVertexMatrix, mul_pow, sq_abs, ht]
  have hprod : ∏ _i : Fin (n + 1), D =
      R ^ 2 / n * (n ! * (regularSimplexVolume n * R ^ n)) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc (n ! : ℝ),
      mul_pow (_ * _), factorial_mul_regularSimplexVolume_sq, hD,
      show R ^ 2 / n + R ^ 2 = R ^ 2 / n * (n + 1) by field_simp; ring, mul_pow,
      pow_succ (R ^ 2 / n), div_pow]
    ring
  have h0 : 0 < R ^ 2 / n := by positivity
  constructor
  · have h1 := det_sq_le_prod hle
    rw [hdet, hprod] at h1
    exact le_of_mul_le_mul_left h1 h0
  · have h1 := det_sq_eq_prod_iff (fun _ ↦ by positivity) hle
    rw [hdet, hprod, mul_right_inj' h0.ne'] at h1
    rw [h1]
    refine forall₂_congr fun i j ↦ ?_
    rw [hdot]
    split_ifs
    · rw [hD, add_right_inj]
    · rw [add_eq_zero_iff_neg_eq, eq_comm]

/-- **The largest simplex in a ball.** The volume of an `n`-dimensional simplex with vertices in a
ball of radius `R` is at most the volume of the regular simplex inscribed in an `n`-dimensional ball
of radius `R`. The dimension of the space is arbitrary. See J. Matoušek, *Lectures on Discrete
Geometry*, p. 317. -/
theorem volume_simplex_le_regularSimplexVolume (s : Simplex ℝ E n) {c : E} {R : ℝ}
    (h : ∀ i, ‖s.points i - c‖ ≤ R) : s.volume ≤ regularSimplexVolume n * R ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [regularSimplexVolume]
  have hR := pos_radius hn s h
  obtain ⟨b, f, hf⟩ := exists_affineBasis_comp_eq (Fintype.card_fin _) s.independent
  obtain ⟨c', hc'⟩ := exists_norm_sub_le_of_affineIsometry f c
  let s' : Simplex ℝ (EuclideanSpace ℝ (Fin n)) n := ⟨b, b.ind⟩
  have hs : s = s'.map f.toAffineMap f.injective := by
    ext i
    exact congrFun hf i
  have h1 := (volume_sq_le_and_iff hn (EuclideanSpace.basisFun _ ℝ) s' (c := c') (R := R) fun i ↦
    (hc' _).trans (by rw [← Function.comp_apply (f := f) (g := b), ← hf]; exact h i)).1
  rw [hs, s'.volume_map]
  have h2 := regularSimplexVolume_pos n
  exact le_of_mul_le_mul_left (le_of_sq_le_sq h1 (by positivity)) (by positivity)

private theorem factorial_mul_sq_eq_iff (s : Simplex ℝ E n) {R : ℝ} (hR : 0 ≤ R) :
    (n ! * s.volume) ^ 2 = (n ! * (regularSimplexVolume n * R ^ n)) ^ 2 ↔
      s.volume = regularSimplexVolume n * R ^ n := by
  have h2 := regularSimplexVolume_pos n
  have h3 := s.volume_pos
  rw [pow_left_inj₀ (by positivity) (by positivity) two_ne_zero, mul_right_inj' (by positivity)]

/-- **The regular simplex is the only largest simplex in a ball.** An `n`-dimensional simplex with
vertices in the ball of radius `R` around `c` in an `n`-dimensional space, `n ≥ 1`, has the maximal
volume if and only if its vertices lie on the boundary of the ball and have equal distances. See J.
Matoušek, *Lectures on Discrete Geometry*, p. 317. -/
theorem volume_simplex_eq_regularSimplexVolume_iff (hn : n ≠ 0) (hE : finrank ℝ E = n)
    (s : Simplex ℝ E n) {c : E} {R : ℝ} (h : ∀ i, ‖s.points i - c‖ ≤ R) :
    s.volume = regularSimplexVolume n * R ^ n ↔
      (∀ i, ‖s.points i - c‖ = R) ∧ s.Equilateral := by
  have hR := pos_radius hn s h
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  rw [← factorial_mul_sq_eq_iff s hR.le,
    (volume_sq_le_and_iff hn ((stdOrthonormalBasis ℝ E).reindex (finCongr hE)) s h).2,
    forall_inner_vertex_iff_equilateral hn hE s hR.le]

/-- The volume of a regular simplex inscribed in a ball of radius `R`. -/
theorem volume_simplex_eq_of_equilateral (hn : n ≠ 0) (hE : finrank ℝ E = n)
    (s : Simplex ℝ E n) {c : E} {R : ℝ} (h : ∀ i, ‖s.points i - c‖ = R) (hs : s.Equilateral) :
    s.volume = regularSimplexVolume n * R ^ n :=
  (volume_simplex_eq_regularSimplexVolume_iff hn hE s fun i ↦ (h i).le).2 ⟨h, hs⟩

/-! ### The smallest simplex about a ball -/

private theorem volume_sq_ge_and_iff (hn : n ≠ 0) (o : OrthonormalBasis (Fin n) ℝ E)
    (s : Simplex ℝ E n) {c : E} {r : ℝ} (hr : 0 < r) (h : closedBall c r ⊆ s.closedInterior) :
    (n ! * (regularSimplexVolume n * (n * r) ^ n)) ^ 2 ≤ (n ! * s.volume) ^ 2 ∧
    ((n ! * s.volume) ^ 2 = (n ! * (regularSimplexVolume n * (n * r) ^ n)) ^ 2 →
      ∀ i j, ⟪s.points i - c, s.points j - c⟫ =
        if i = j then (n * r) ^ 2 else -((n * r) ^ 2 / n)) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have : FiniteDimensional ℝ E := o.toBasis.finiteDimensional_of_finite
  have hE : finrank ℝ E = n := by rw [finrank_eq_card_basis o.toBasis, Fintype.card_fin]
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  let b : AffineBasis (Fin (n + 1)) ℝ E :=
    ⟨s.points, s.independent, s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.2
      (by rw [hE, Fintype.card_fin])⟩
  have hb (i) : b i = s.points i := rfl
  set g := coordGradient b with hg
  set μ : Fin (n + 1) → ℝ := fun i ↦ b.coord i c with hμ
  have hμg (i) : r * ‖g i‖ ≤ μ i := by
    rw [← s.convexHull_eq_closedInterior] at h
    exact (closedBall_subset_convexHull_range_iff b hr.le).1 h i
  have hμ0 (i) : 0 < μ i :=
    (mul_pos hr (norm_pos_iff.2 (coordGradient_ne_zero b i))).trans_le (hμg i)
  have hμ1 : ∑ i, μ i = 1 := b.sum_coord_apply_eq_one c
  set τ : ℝ := r * √n with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ2 : τ ^ 2 = n * r ^ 2 := by rw [hτ, mul_pow, Real.sq_sqrt hn0.le, mul_comm]
  set A := liftedVertexMatrix o s.points c τ with hA
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    .of fun j ↦ Fin.cons (τ⁻¹ * μ j) fun k ↦ ⟪o k, g j⟫
  have hAQ : A * Qᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply', Matrix.one_apply]
    have h1 := inner_coordGradient_vertex_sub b j i c
    rw [← hg, hb, ← o.sum_inner_mul_inner] at h1
    simp only [hA, Q, liftedVertexMatrix, dotProduct, Matrix.of_apply, Matrix.transpose_apply,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [mul_inv_cancel_left₀ hτ0.ne', ← eq_sub_iff_add_eq',
      show (if i = j then (1 : ℝ) else 0) = if j = i then 1 else 0 by simp only [eq_comm], ← h1]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm, real_inner_comm]
  have hQ (i j) : Q i ⬝ᵥ Q j = μ i * μ j / (n * r ^ 2) + ⟪g i, g j⟫ := by
    rw [← o.sum_inner_mul_inner (g i) (g j), ← hτ2]
    simp only [Q, dotProduct, Matrix.of_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    congr 1
    · field_simp
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm]
  set d : Fin (n + 1) → ℝ := fun i ↦ μ i ^ 2 * ((n + 1) / (n * r ^ 2)) with hd
  have hd0 (i) : 0 < d i := by have := hμ0 i; positivity
  have hle (i) : Q i ⬝ᵥ Q i ≤ d i := by
    have h1 : ‖g i‖ ^ 2 ≤ μ i ^ 2 / r ^ 2 := by
      rw [le_div_iff₀ (by positivity), ← mul_pow, mul_comm]
      exact pow_le_pow_left₀ (by positivity) (hμg i) 2
    rw [hQ, real_inner_self_eq_norm_sq, hd]
    refine (add_le_add_right h1 _).trans_eq ?_
    field_simp
    ring
  obtain ⟨hP1, hP2⟩ := prod_le_inv_pow n.succ_ne_zero (fun i ↦ (hμ0 i).le) hμ1
  push_cast at hP1 hP2
  have hP0 : 0 < ∏ i, μ i := Finset.prod_pos fun i _ ↦ hμ0 i
  have hprod : ∏ i, d i = (∏ i, μ i) ^ 2 * ((n + 1) / (n * r ^ 2)) ^ (n + 1) := by
    rw [hd, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  set K : ℝ := ((1 / (n + 1 : ℝ)) ^ (n + 1)) ^ 2 * ((n + 1) / (n * r ^ 2)) ^ (n + 1) with hK
  have hK0 : 0 < K := by positivity
  have hdK : ∏ i, d i ≤ K := by
    rw [hprod, hK]
    gcongr
  have hdet : n * r ^ 2 * (n ! * s.volume) ^ 2 * Q.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hAQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    have h2 := congrArg (· ^ 2) h1
    simp only [mul_pow, one_pow] at h2
    rwa [← sq_abs, hA, abs_det_liftedVertexMatrix, mul_pow, sq_abs, hτ2] at h2
  have hKv : n * r ^ 2 * (n ! * (regularSimplexVolume n * (n * r) ^ n)) ^ 2 * K = 1 := by
    rw [← mul_assoc (n ! : ℝ), mul_pow (_ * _), factorial_mul_regularSimplexVolume_sq, hK]
    have : (n + 1 : ℝ) ≠ 0 := by positivity
    simp only [div_pow, mul_pow, one_pow, pow_succ]
    field_simp
    rw [one_pow]
  have hle2 := det_sq_le_prod hle
  have hV0 : 0 < (n ! * s.volume) ^ 2 := by have := s.volume_pos; positivity
  constructor
  · have h1 : n * r ^ 2 * (n ! * (regularSimplexVolume n * (n * r) ^ n)) ^ 2 * K ≤
        n * r ^ 2 * (n ! * s.volume) ^ 2 * K := by
      rw [hKv, ← hdet]
      gcongr
      exact hle2.trans hdK
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_right h1 hK0) (by positivity)
  · intro heq
    rw [heq, ← hKv, mul_right_inj' (by
      intro h0
      rw [h0, zero_mul] at hKv
      exact zero_ne_one hKv)] at hdet
    have h1 : ∏ i, d i = K := le_antisymm hdK (hdet ▸ hle2)
    have h2 (i) : μ i = 1 / (n + 1) := by
      refine hP2 ?_ i
      rw [hprod, hK, mul_left_inj' (by positivity), pow_left_inj₀ hP0.le (by positivity)
        two_ne_zero] at h1
      exact h1
    have h3 := (det_sq_eq_prod_iff hd0 hle).1 (hdet.trans h1.symm)
    have h4 (i) : s.points i - c = (n * (n + 1) * r ^ 2) • g i := by
      rw [← sub_eq_zero]
      set w := s.points i - c - (n * (n + 1) * r ^ 2) • g i with hw
      have h5 (j) : ⟪g j, w⟫ = 0 := by
        rw [hw, inner_sub_right, real_inner_smul_right, ← hb, hg, inner_coordGradient_vertex_sub,
          ← hg]
        change _ - μ j - _ = 0
        have h6 := h3 j i
        rw [hQ, h2, h2] at h6
        rw [← eq_sub_iff_add_eq'] at h6
        rw [h6, h2]
        have : (n + 1 : ℝ) ≠ 0 := by positivity
        split_ifs
        · rw [hd]
          simp only [h2]
          field_simp
          ring
        · field_simp
          ring
      have h6 : c + w = c := b.ext_elem fun j ↦ by
        have := inner_coordGradient_sub b j (c + w) c
        rw [add_sub_cancel_left, ← hg, h5] at this
        linarith
      simpa using h6
    intro i j
    have h6 := h3 i j
    rw [hQ, h2, h2, ← eq_sub_iff_add_eq'] at h6
    rw [h4, h4, real_inner_smul_left, real_inner_smul_right, h6]
    have : (n + 1 : ℝ) ≠ 0 := by positivity
    split_ifs
    · rw [hd]
      simp only [h2]
      field_simp
      ring
    · field_simp
      ring

/-- **The smallest simplex about a ball.** An `n`-dimensional simplex in an `n`-dimensional space
that contains a ball of radius `r` has at least the volume of the regular simplex circumscribed
about this ball, whose vertices have the distance `n r` from the centre. See J. Matoušek, *Lectures
on Discrete Geometry*, p. 318. -/
theorem regularSimplexVolume_mul_le_volume_simplex (hE : finrank ℝ E = n) (s : Simplex ℝ E n)
    {c : E} {r : ℝ} (hr : 0 ≤ r) (h : closedBall c r ⊆ s.closedInterior) :
    regularSimplexVolume n * (n * r) ^ n ≤ s.volume := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [regularSimplexVolume]
  rcases hr.eq_or_lt with rfl | hr
  · rw [mul_zero, zero_pow hn, mul_zero]
    exact s.volume_pos.le
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have h1 := (volume_sq_ge_and_iff hn ((stdOrthonormalBasis ℝ E).reindex (finCongr hE)) s hr h).1
  have h2 := regularSimplexVolume_pos n
  have h3 := s.volume_pos
  exact le_of_mul_le_mul_left (le_of_sq_le_sq h1 (by positivity)) (by positivity)

/-- **The regular simplex is the only smallest simplex about a ball.** An `n`-dimensional simplex in
an `n`-dimensional space, `n ≥ 1`, that contains the ball of radius `r > 0` around `c` has the
minimal volume if and only if its vertices have the distance `n r` from `c` and equal distances from
each other. See J. Matoušek, *Lectures on Discrete Geometry*, p. 318. -/
theorem volume_simplex_eq_regularSimplexVolume_mul_iff (hn : n ≠ 0) (hE : finrank ℝ E = n)
    (s : Simplex ℝ E n) {c : E} {r : ℝ} (hr : 0 < r) (h : closedBall c r ⊆ s.closedInterior) :
    s.volume = regularSimplexVolume n * (n * r) ^ n ↔
      (∀ i, ‖s.points i - c‖ = n * r) ∧ s.Equilateral := by
  have hR : 0 ≤ n * r := by positivity
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ volume_simplex_eq_of_equilateral hn hE s h1.1 h1.2⟩
  rw [← factorial_mul_sq_eq_iff s hR] at h1
  exact (forall_inner_vertex_iff_equilateral hn hE s hR).1 ((volume_sq_ge_and_iff hn
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hE)) s hr h).2 h1)

/-! ### Regular simplices -/

/-- A regular `n`-dimensional simplex inscribed in the ball of radius `n r` around `c` contains the
ball of radius `r` around `c`, for `n ≥ 1`. -/
theorem closedBall_subset_closedInterior_of_equilateral (hn : n ≠ 0) (hE : finrank ℝ E = n)
    (s : Simplex ℝ E n) {c : E} {r : ℝ} (h : ∀ i, ‖s.points i - c‖ = n * r)
    (hs : s.Equilateral) : closedBall c r ⊆ s.closedInterior := by
  have hR := pos_radius hn s fun i ↦ (h i).le
  have hn0 : (0 : ℝ) < n := by positivity
  have hr : 0 < r := (mul_pos_iff_of_pos_left hn0).1 hR
  have h' := (forall_inner_vertex_iff_equilateral hn hE s hR.le).2 ⟨h, hs⟩
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  let b : AffineBasis (Fin (n + 1)) ℝ E :=
    ⟨s.points, s.independent, s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.2
      (by rw [hE, Fintype.card_fin])⟩
  intro x hx
  rw [← s.convexHull_eq_closedInterior]
  change x ∈ convexHull ℝ (range b)
  rw [b.convexHull_eq_nonneg_coord]
  intro j
  have h1 : x - c = ∑ i, b.coord i x • (s.points i - c) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, b.sum_coord_apply_eq_one,
      one_smul]
    exact congrArg (· - c) (b.linear_combination_coord_eq_self x).symm
  have h2 : ⟪s.points j - c, x - c⟫ = n * r ^ 2 * ((n + 1) * b.coord j x - 1) := by
    have h3 (i) : b.coord i x * ⟪s.points j - c, s.points i - c⟫ =
        (if j = i then (n + 1) * (n * r ^ 2) * b.coord i x else 0) - n * r ^ 2 * b.coord i x := by
      rw [h']
      split_ifs
      · ring
      · field_simp
        ring
    simp only [h1, inner_sum, real_inner_smul_right, h3, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, b.sum_coord_apply_eq_one]
    ring
  have h3 := neg_le_of_abs_le (abs_real_inner_le_norm (s.points j - c) (x - c))
  have h4 : ‖s.points j - c‖ * ‖x - c‖ ≤ n * r * r := by
    rw [h]
    gcongr
    simpa [dist_eq_norm] using hx
  have h5 : 0 ≤ n * r ^ 2 * ((n + 1) * b.coord j x) := by linarith
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h5 (by positivity)) (by positivity)

/-- There are regular `n`-dimensional simplices inscribed in the sphere of radius `R > 0` around
`c`, for `n ≥ 1`. -/
theorem exists_equilateral_simplex (hn : n ≠ 0) (hE : finrank ℝ E = n) (c : E) {R : ℝ}
    (hR : 0 < R) : ∃ s : Simplex ℝ E n, (∀ i, ‖s.points i - c‖ = R) ∧ s.Equilateral := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  let L := ((stdOrthonormalBasis ℝ E).reindex (finCongr hE)).repr.symm
  let v (i : Fin (m + 2)) : E := L (Rips.RegularSimplex.vertex m i).val
  have hv (i j) : ⟪v i, v j⟫ = if i = j then 1 else -1 / ((m : ℝ) + 1) := by
    rw [L.inner_map_map]
    split_ifs with hij
    · rw [hij, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 (Subtype.property _), one_pow]
    · exact Rips.RegularSimplex.inner_vertex_ne hij
  have hai : AffineIndependent ℝ fun i ↦ c + R • v i := by
    rw [affineIndependent_iff]
    intro s w hw hs i hi
    have h1 : ∑ j ∈ s, w j • v j = 0 := by
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw, zero_smul, zero_add,
        smul_comm _ R, ← Finset.smul_sum] at hs
      exact (smul_eq_zero.1 hs).resolve_left hR.ne'
    have h2 : ⟪∑ j ∈ s, w j • v j, v i⟫ = w i * (1 + 1 / ((m : ℝ) + 1)) := by
      have h3 (j) : w j * ⟪v j, v i⟫ =
          (if j = i then w j * (1 + 1 / ((m : ℝ) + 1)) else 0) - w j * (1 / ((m : ℝ) + 1)) := by
        rw [hv]
        split_ifs <;> ring
      simp only [sum_inner, real_inner_smul_left, h3, Finset.sum_sub_distrib, ← Finset.sum_mul, hw,
        Finset.sum_ite_eq', hi, ite_true, zero_mul, sub_zero]
    rw [h1, inner_zero_left, eq_comm] at h2
    exact (mul_eq_zero.1 h2).resolve_right (by positivity)
  refine ⟨⟨_, hai⟩, (forall_inner_vertex_iff_equilateral hn hE _ hR.le).1 fun i j ↦ ?_⟩
  simp only [add_sub_cancel_left, real_inner_smul_left, real_inner_smul_right, hv]
  split_ifs
  · ring
  · push_cast
    ring

end TopComb
