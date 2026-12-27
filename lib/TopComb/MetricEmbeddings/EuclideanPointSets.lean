module

public import TopComb.MetricEmbeddings.Distortion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Geometry.Euclidean.Basic
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Finite sets of points in Euclidean spaces: dimension and simple obstructions

## Main results

* `exists_dist_eq_euclideanSpace`: `n` points of an inner product space have a copy in the
  Euclidean space of dimension `n - 1` with the same distances.
* `affineIndependent_of_dist_eq`, `card_le_finrank_succ_of_dist_eq`: points with equal positive
  distances are affinely independent, so there are at most `d + 1` of them in dimension `d`.
* `card_le_pow_finrank_of_isDEmbeddingOf`: a `D`-embedding of `n` points with all distances `1` in
  a normed space of dimension `d` has `n ≤ (1 + 2 D)^d`.
* `sqrt_two_le_of_isDEmbeddingOf_quadrilateral`: a `D`-embedding of a quadrilateral with sides `1`
  and diagonals `2` in a Euclidean space has `D ≥ √2`.
* `le_sq_of_isDEmbeddingOf_star`: a `D`-embedding of a star with `k` leaves in a Euclidean space
  has `D² ≥ 2 (k - 1) / k`.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Sections 15.1–15.4.
-/

@[expose] public section

open Module Metric

namespace TopComb.MetricEmbeddings

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finitely many points `f v`, `v ∈ V`, of an inner product space have a copy in the Euclidean
space of dimension `|V| - 1` with the same distances: the span of the differences has at most this
dimension (J. Matoušek, *Lectures on Discrete Geometry*, Section 15.1). -/
theorem exists_dist_eq_euclideanSpace {V : Type*} [Fintype V] (f : V → E) :
    ∃ g : V → EuclideanSpace ℝ (Fin (Fintype.card V - 1)),
      ∀ u v, dist (g u) (g v) = dist (f u) (f v) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact ⟨fun _ => 0, fun u => isEmptyElim u⟩
  let S := vectorSpan ℝ (Set.range f)
  have hc : Fintype.card V = Fintype.card V - 1 + 1 :=
    (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨v₀⟩)).symm
  have hS : FiniteDimensional ℝ S := finiteDimensional_vectorSpan_range ℝ f
  obtain ⟨L⟩ : Nonempty (S →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card V - 1))) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.2 <| by
      rw [Fintype.card_fin]
      exact finrank_vectorSpan_range_le ℝ f hc
  refine ⟨fun v => L ⟨f v -ᵥ f v₀, vsub_mem_vectorSpan ℝ ⟨v, rfl⟩ ⟨v₀, rfl⟩⟩, fun u v => ?_⟩
  rw [L.dist_map, Subtype.dist_eq]
  simp

/-- Points with equal positive distances are affinely independent
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.2). -/
theorem affineIndependent_of_dist_eq {ι : Type*} [Fintype ι] {p : ι → E} {c : ℝ} (hc : 0 < c)
    (h : ∀ i j, i ≠ j → dist (p i) (p j) = c) : AffineIndependent ℝ p := by
  classical
  rw [affineIndependent_iff_of_fintype]
  intro w hw hp
  have h1 := EuclideanGeometry.inner_weightedVSub (V := E) p hw p hw
  rw [hp, inner_zero_left] at h1
  have h2 : ∀ i j, w i * w j * (dist (p i) (p j) * dist (p i) (p j)) =
      c ^ 2 * (w i * w j) - c ^ 2 * (if i = j then w i * w j else 0) := fun i j => by
    by_cases hij : i = j
    · simp [hij]
    · rw [h i j hij, ite_eq_right hij]
      ring
  simp only [h2, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, zero_sub, Finset.sum_neg_distrib, neg_neg] at h1
  have h3 : ∑ i, w i * w i = 0 := by
    have : c ^ 2 ≠ 0 := by positivity
    have h4 : c ^ 2 * ∑ i, w i * w i = 0 := by linarith
    exact (mul_eq_zero.1 h4).resolve_left this
  intro i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (w i)).1 h3 i
    (Finset.mem_univ i)
  exact mul_self_eq_zero.1 this

/-- In a Euclidean space of dimension `d` there are at most `d + 1` points with equal positive
distances (J. Matoušek, *Lectures on Discrete Geometry*, Section 15.2). -/
theorem card_le_finrank_succ_of_dist_eq [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {p : ι → E}
    {c : ℝ} (hc : 0 < c) (h : ∀ i j, i ≠ j → dist (p i) (p j) = c) :
    Fintype.card ι ≤ finrank ℝ E + 1 :=
  (affineIndependent_of_dist_eq hc h).card_le_finrank_succ.trans
    (Nat.succ_le_succ (Submodule.finrank_le _))

/-- **The quadrilateral.** Suppose that the four sides of a quadrilateral have length at most `1`
and both diagonals have length at least `2`. A `D`-embedding in a Euclidean space has `D ≥ √2`
(J. Matoušek, *Lectures on Discrete Geometry*, Sections 15.1 and 15.4). -/
theorem sqrt_two_le_of_isDEmbeddingOf_quadrilateral {V : Type*} {ρ : V → V → ℝ} {D : ℝ} {f : V → E}
    (h : IsDEmbeddingOf D ρ f) {a b c d : V} (hab : ρ a b ≤ 1) (hbc : ρ b c ≤ 1)
    (hcd : ρ c d ≤ 1) (hda : ρ d a ≤ 1) (hac : 2 ≤ ρ a c) (hbd : 2 ≤ ρ b d) : √2 ≤ D := by
  have hD := h.pos
  obtain ⟨-, r, hr, h⟩ := h
  have side : ∀ u v, ρ u v ≤ 1 → dist (f u) (f v) ^ 2 ≤ (D * r) ^ 2 := fun u v huv => by
    have : dist (f u) (f v) ≤ D * r * 1 := (h u v).2.trans (by gcongr)
    rw [mul_one] at this
    gcongr
  have diag : ∀ u v, 2 ≤ ρ u v → (r * 2) ^ 2 ≤ dist (f u) (f v) ^ 2 := fun u v huv => by
    have : r * 2 ≤ dist (f u) (f v) := le_trans (by gcongr) (h u v).1
    gcongr
  have key : dist (f a) (f c) ^ 2 + dist (f b) (f d) ^ 2 ≤ dist (f a) (f b) ^ 2 +
      dist (f b) (f c) ^ 2 + dist (f c) (f d) ^ 2 + dist (f d) (f a) ^ 2 := by
    have h := sq_nonneg ‖f a - f b + f c - f d‖
    simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_add_left, inner_add_right] at h ⊢
    linarith [real_inner_comm (f a) (f b), real_inner_comm (f a) (f c), real_inner_comm (f a) (f d),
      real_inner_comm (f b) (f c), real_inner_comm (f b) (f d), real_inner_comm (f c) (f d)]
  rw [Real.sqrt_le_left hD.le]
  have h1 := side a b hab
  have h2 := side b c hbc
  have h3 := side c d hcd
  have h4 := side d a hda
  have h5 := diag a c hac
  have h6 := diag b d hbd
  have h7 : r ^ 2 * 2 ≤ r ^ 2 * D ^ 2 := by linarith
  exact le_of_mul_le_mul_left h7 (by positivity)

/-- **The star.** Suppose that `k` points `a i` have distance at most `1` from a point `c` and
mutual distances at least `2`. A `D`-embedding in a Euclidean space has `2 (k - 1) ≤ k D²`; for
`k = 3` this is `D ≥ 2 / √3` (J. Matoušek, *Lectures on Discrete Geometry*, Exercise 15.4.1). -/
theorem le_sq_of_isDEmbeddingOf_star {V ι : Type*} [Fintype ι] {ρ : V → V → ℝ} {D : ℝ} {f : V → E}
    (h : IsDEmbeddingOf D ρ f) {c : V} {a : ι → V} (hc : ∀ i, ρ (a i) c ≤ 1)
    (ha : ∀ i j, i ≠ j → 2 ≤ ρ (a i) (a j)) :
    2 * ((Fintype.card ι : ℝ) - 1) ≤ Fintype.card ι * D ^ 2 := by
  classical
  have hD := h.pos
  obtain ⟨-, r, hr, h⟩ := h
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  let x : ι → E := fun i => f (a i) - f c
  have h1 : ∑ i, ∑ j, dist (f (a i)) (f (a j)) ^ 2 =
      2 * Fintype.card ι * ∑ i, ‖x i‖ ^ 2 - 2 * ‖∑ i, x i‖ ^ 2 := by
    have h2 : ∀ i j, dist (f (a i)) (f (a j)) ^ 2 =
        ‖x i‖ ^ 2 + ‖x j‖ ^ 2 - 2 * inner ℝ (x i) (x j) := fun i j => by
      rw [dist_eq_norm, ← sub_sub_sub_cancel_right _ _ (f c), norm_sub_sq_real]
      ring
    simp only [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum]
    ring
  have h3 : ∀ i, ‖x i‖ ^ 2 ≤ (D * r) ^ 2 := fun i => by
    have : dist (f (a i)) (f c) ≤ D * r * 1 := (h _ _).2.trans (by gcongr; exact hc i)
    rw [mul_one, dist_eq_norm] at this
    gcongr
  have h4 : ∀ i j, (if i = j then 0 else (r * 2) ^ 2) ≤ dist (f (a i)) (f (a j)) ^ 2 :=
    fun i j => by
      split_ifs with hij
      · positivity
      · have : r * 2 ≤ dist (f (a i)) (f (a j)) := le_trans (by gcongr; exact ha i j hij) (h _ _).1
        gcongr
  have hk : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h5 : ∑ i : ι, ∑ j : ι, (if i = j then 0 else (r * 2) ^ 2) =
      Fintype.card ι * ((Fintype.card ι - 1) * (r * 2) ^ 2) := by
    have h6 : ∀ i j : ι, (if i = j then 0 else (r * 2) ^ 2) =
        (r * 2) ^ 2 - if i = j then (r * 2) ^ 2 else 0 := fun i j => by split_ifs <;> simp
    simp only [h6, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have h7 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h4 i j
  have h8 : ∑ i, ‖x i‖ ^ 2 ≤ Fintype.card ι * (D * r) ^ 2 := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h3 i
  rw [h5, h1] at h7
  have h9 : (2 * Fintype.card ι * r ^ 2) * (2 * ((Fintype.card ι : ℝ) - 1)) ≤
      (2 * Fintype.card ι * r ^ 2) * (Fintype.card ι * D ^ 2) := by
    have := mul_le_mul_of_nonneg_left h8 (by positivity : (0 : ℝ) ≤ 2 * Fintype.card ι)
    nlinarith [sq_nonneg ‖∑ i, x i‖]
  exact le_of_mul_le_mul_left h9 (by positivity)

end Euclidean

/-- **The volume argument.** Let `V` be a set of `n` points with all distances equal to `1`. If `V`
has a `D`-embedding in a normed space of dimension `d`, then `n ≤ (1 + 2 D)^d`, so
`D ≥ (n^(1/d) - 1) / 2` (J. Matoušek, *Lectures on Discrete Geometry*, Section 15.3, remarks). The
points `f v` lie in a ball of radius `D r` and have mutual distances at least `r`. -/
theorem card_le_pow_finrank_of_isDEmbeddingOf {V : Type*} [Fintype V] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ρ : V → V → ℝ}
    (hρ : ∀ u v, u ≠ v → ρ u v = 1) {D : ℝ} {f : V → E} (h : IsDEmbeddingOf D ρ f) :
    (Fintype.card V : ℝ) ≤ (1 + 2 * D) ^ finrank ℝ E := by
  classical
  have hD := h.pos
  have hinj := h.injective fun u v huv => by rw [hρ u v huv]; exact one_pos
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · simp only [Fintype.card_eq_zero, Nat.cast_zero]
    positivity
  obtain ⟨-, r, hr, h⟩ := h
  -- separation strictly larger than `ε`, for every `ε < r`
  have key : ∀ ε : ℝ, 0 < ε → ε < r →
      (Fintype.card V : ℝ) ≤ (1 + 2 * (D * r) / ε) ^ finrank ℝ E := by
    intro ε hε hεr
    lift ε to NNReal using hε.le
    have h1 := TauCeti.card_le_of_isSeparated_of_subset_closedBall (E := E) (x := f v₀)
      (r := (D * r).toNNReal) (ε := ε) (s := Finset.univ.image f) (by exact_mod_cast hε.ne') ?_ ?_
    · rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ,
        Real.coe_toNNReal _ (by positivity)] at h1
    · intro x hx y hy hxy
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      have h2 := (h u v).1
      rw [hρ u v (fun e => hxy (by rw [e])), mul_one] at h2
      rw [edist_nndist]
      exact_mod_cast hεr.trans_le h2
    · intro x hx
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      rw [mem_closedBall, Real.coe_toNNReal _ (by positivity)]
      by_cases huv : u = v₀
      · rw [huv, dist_self]
        positivity
      · simpa [hρ u v₀ huv] using (h u v₀).2
  have hlim : Filter.Tendsto (fun ε : ℝ => (1 + 2 * (D * r) / ε) ^ finrank ℝ E)
      (nhdsWithin r (Set.Iio r)) (nhds ((1 + 2 * (D * r) / r) ^ finrank ℝ E)) := by
    refine Filter.Tendsto.mono_left (ContinuousAt.tendsto ?_) nhdsWithin_le_nhds
    fun_prop (disch := exact hr.ne')
  have h3 := ge_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsLT hr] with ε hε using key ε hε.1 hε.2)
  rwa [← mul_assoc, mul_div_cancel_right₀ _ hr.ne'] at h3

end TopComb.MetricEmbeddings
