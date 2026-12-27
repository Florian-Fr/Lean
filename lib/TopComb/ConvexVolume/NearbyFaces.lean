module

public import TopComb.ConvexVolume.OrthogonalNeighborhoods
public import TopComb.ConvexVolume.ExtremalSimplices
import TopComb.ConvexVolume.EmpiricalAverages
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Convex.Caratheodory

/-!
# Points of a simplex near its faces, and a covering bound for the volume of a polytope

Let `S` be an `n`-dimensional simplex in a ball of radius `1`. Each point `x` of `S` has a point
`x'` in a facet with `‖x - x'‖ ≤ 1 / n` and `x - x'` orthogonal to the facet. Going on in the facet,
one gets for each `k ≤ n` a set `J` of `k` vertices such that `x` lies in the orthogonal
neighbourhood of `conv J` of radius `ρ(n, k) = √(∑ i = k, …, n, 1 / i²)`. By Carathéodory's theorem
a polytope with the vertex set `V` in the unit ball is covered by such neighbourhoods, one for each
`k`-element subset of `V`, up to simplices with fewer than `k ≤ n` vertices, which have volume zero.

## Main results

* `TopComb.nearbyFaceRadius`: the radius `ρ(n, k)`, with `ρ(n, k)² ≤ 1 / (k - 1)` in
  `TopComb.nearbyFaceRadius_sq_le`.
* `TopComb.exists_subset_mem_orthogonalNeighborhood`: points of a simplex are near its faces.
* `TopComb.volume_real_convexHull_le_choose_mul`: the covering bound.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 13.2, Lemma 13.2.3 and Formula (13.2)
* I. Bárány, Z. Füredi, *Computing the volume is difficult*, 1987
-/

@[expose] public section

open Module Set Metric Affine MeasureTheory
open scoped RealInnerProductSpace
open TopComb.FinslerVolume

namespace TopComb

/-- The radius `ρ(n, k) = √(∑ i = k, …, n, 1 / i²)`. -/
noncomputable def nearbyFaceRadius (n k : ℕ) : ℝ :=
  √(∑ i ∈ Finset.Icc k n, 1 / (i : ℝ) ^ 2)

/-- The square of `ρ(n, k)`. -/
theorem nearbyFaceRadius_sq (n k : ℕ) :
    nearbyFaceRadius n k ^ 2 = ∑ i ∈ Finset.Icc k n, 1 / (i : ℝ) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- `ρ(n, k) ≥ 0`. -/
theorem nearbyFaceRadius_nonneg (n k : ℕ) : 0 ≤ nearbyFaceRadius n k := Real.sqrt_nonneg _

/-- `ρ(n, k)` is monotone in `n`. -/
theorem nearbyFaceRadius_mono {m n : ℕ} (h : m ≤ n) (k : ℕ) :
    nearbyFaceRadius m k ≤ nearbyFaceRadius n k := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right h) fun _ _ _ ↦ by positivity)

/-- `ρ(n, k)² ≤ 1 / (k - 1)` for `k ≥ 2`. -/
theorem nearbyFaceRadius_sq_le {n k : ℕ} (hk : 2 ≤ k) :
    nearbyFaceRadius n k ^ 2 ≤ 1 / ((k : ℝ) - 1) := by
  have hk1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [nearbyFaceRadius_sq]
  rcases lt_or_ge n k with h | h
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg zero_le_one (by linarith)
  suffices h1 : ∑ i ∈ Finset.Icc k n, 1 / (i : ℝ) ^ 2 ≤ 1 / ((k : ℝ) - 1) - 1 / n by
    have : (0 : ℝ) ≤ 1 / n := by positivity
    linarith
  induction n, h using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, div_sub_div _ _ (by linarith) (by linarith),
      div_le_div_iff₀ (by positivity) (by nlinarith)]
    nlinarith
  | succ m hm ih =>
    have hm1 : (2 : ℝ) ≤ m := hk1.trans (by exact_mod_cast hm)
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp)]
    have h2 : 1 / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / m - 1 / (m + 1 : ℕ) := by
      push_cast
      rw [div_sub_div _ _ (by linarith) (by linarith),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Points of a simplex are close to faces.** Let `T` be an affinely independent set of `m` points
in a ball of radius `R` and let `x` be a point of the simplex `conv T`. For `1 ≤ k ≤ m` there are
`k` points `J ⊆ T` such that `x` lies in the orthogonal neighbourhood of `conv J` of radius
`R √(∑ i = k, …, m - 1, 1 / i²)`. See J. Matoušek, *Lectures on Discrete Geometry*, Lemma 13.2.3. -/
theorem exists_subset_mem_orthogonalNeighborhood {k m : ℕ} (hk : k ≠ 0) (hkm : k ≤ m)
    {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = m) {c x : E} {R : ℝ}
    (hR : ∀ p ∈ T, ‖p - c‖ ≤ R) (hx : x ∈ convexHull ℝ (T : Set E)) :
    ∃ J ⊆ T, J.card = k ∧
      x ∈ orthogonalNeighborhood (convexHull ℝ (J : Set E)) (R * nearbyFaceRadius (m - 1) k) := by
  classical
  have hR0 (T : Finset E) (hR : ∀ p ∈ T, ‖p - c‖ ≤ R) (hT : T.card ≠ 0) : 0 ≤ R := by
    obtain ⟨p, hp⟩ := Finset.card_ne_zero.1 hT
    exact (norm_nonneg _).trans (hR p hp)
  induction m, hkm using Nat.le_induction generalizing T x with
  | base =>
    exact ⟨T, subset_rfl, hcard, subset_orthogonalNeighborhood _
      (mul_nonneg (hR0 T hR (by omega)) (nearbyFaceRadius_nonneg _ _)) hx⟩
  | succ m hkm ih =>
    obtain ⟨p, hp, x', hx', h1, h2⟩ :=
      exists_mem_facet_orthogonal hT (by omega : m ≠ 0) hcard hR hx
    have hR' := hR0 T hR (by omega)
    have hT' : AffineIndependent ℝ ((↑) : ↥(T.erase p) → E) :=
      hT.mono (Finset.erase_subset p T)
    rw [← Finset.coe_erase] at hx'
    obtain ⟨J, hJ, hJk, hxJ⟩ := ih hT' (by rw [Finset.card_erase_of_mem hp, hcard]; rfl)
      (fun q hq ↦ hR q (Finset.mem_of_mem_erase hq)) hx'
    refine ⟨J, hJ.trans (Finset.erase_subset p T), hJk, ?_⟩
    rw [mem_orthogonalNeighborhood_convexHull] at hxJ ⊢
    obtain ⟨y, hy, h3, h4⟩ := hxJ
    have h5 : ∀ a ∈ ((T.erase p : Finset E) : Set E), ∀ b ∈ ((T.erase p : Finset E) : Set E),
        ⟪x - x', a - b⟫ = 0 := fun a ha b hb ↦
      h1 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase ha)
        (Finset.ne_of_mem_erase hb)
    refine ⟨y, hy, fun a ha b hb ↦ ?_, ?_⟩
    · rw [← sub_add_sub_cancel x x' y, inner_add_left, h3 a ha b hb, h5 a (hJ ha) b (hJ hb),
        add_zero]
    · have h6 := forall_inner_sub_convexHull_eq_zero h5 x' hx' y
        (convexHull_mono (Finset.coe_subset.2 hJ) hy)
      refine le_of_sq_le_sq ?_ (mul_nonneg hR' (nearbyFaceRadius_nonneg _ _))
      have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have h7 : ‖x - x'‖ ^ 2 ≤ R ^ 2 * (1 / (m : ℝ) ^ 2) := by
        rw [mul_one_div, le_div_iff₀ (by positivity), ← mul_pow, mul_comm]
        exact pow_le_pow_left₀ (by positivity) h2 2
      have h8 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      rw [mul_pow, nearbyFaceRadius_sq] at h8
      obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
      rw [← sub_add_sub_cancel x x' y, norm_add_sq_real, h6, mul_zero, add_zero, mul_pow,
        nearbyFaceRadius_sq, Nat.add_sub_cancel,
        ← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp), mul_add]
      exact add_le_add h7 h8

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The volume of the orthogonal neighbourhood of a simplex with `k` vertices in a ball of radius
`R`. -/
theorem volume_real_orthogonalNeighborhood_le {k : ℕ} (hk : k ≠ 0) {J : Finset E}
    (hJ : AffineIndependent ℝ ((↑) : J → E)) (hcard : J.card = k) {c : E} {R ρ : ℝ} (hρ : 0 ≤ ρ)
    (hR : ∀ p ∈ J, ‖p - c‖ ≤ R) :
    volume.real (orthogonalNeighborhood (convexHull ℝ (J : Set E)) ρ) ≤
      regularSimplexVolume (k - 1) * R ^ (k - 1) * (ρ ^ (finrank ℝ E - (k - 1)) *
        euclideanBallVolume (finrank ℝ E - (k - 1))) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  let e : Fin (j + 1) ≃ J := (J.equivFinOfCardEq hcard).symm
  let s : Simplex ℝ E j := ⟨fun i ↦ (e i : E), hJ.comp_embedding e.toEmbedding⟩
  have hs : s.closedInterior = convexHull ℝ (J : Set E) := by
    rw [← s.convexHull_eq_closedInterior]
    congr 1
    change range (((↑) : J → E) ∘ e) = _
    rw [e.surjective.range_comp, Subtype.range_coe]
  rw [← hs, volume_real_orthogonalNeighborhood_simplex s hρ, Nat.succ_sub_one]
  have h1 := volume_simplex_le_regularSimplexVolume s (c := c) (R := R) fun i ↦ hR _ (e i).2
  have := euclideanBallVolume_pos (finrank ℝ E - j)
  gcongr

/-- **The covering bound for the volume of a polytope.** Let `V` be a finite set in a ball of radius
`R` in an `n`-dimensional space and `1 ≤ k ≤ n`. Then the volume of `conv V` is at most
`C(|V|, k) · M(k - 1) R ^ (k - 1) · (R ρ(n, k)) ^ (n - k + 1) · κ`, where `M(k - 1)` is the volume
of the regular `(k - 1)`-dimensional simplex inscribed in the unit ball and `κ` is the volume of the
`(n - k + 1)`-dimensional unit ball. See J. Matoušek, *Lectures on Discrete Geometry*, Formula
(13.2). -/
theorem volume_real_convexHull_le_choose_mul {V : Finset E} {c : E} {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ p ∈ V, ‖p - c‖ ≤ R) {k : ℕ} (hk : k ≠ 0) (hkn : k ≤ finrank ℝ E) :
    volume.real (convexHull ℝ (V : Set E)) ≤ V.card.choose k *
      (regularSimplexVolume (k - 1) * R ^ (k - 1) *
        ((R * nearbyFaceRadius (finrank ℝ E) k) ^ (finrank ℝ E - (k - 1)) *
          euclideanBallVolume (finrank ℝ E - (k - 1)))) := by
  classical
  set n := finrank ℝ E with hn
  set ρ := R * nearbyFaceRadius n k with hρ
  have hρ0 : 0 ≤ ρ := mul_nonneg hR0 (nearbyFaceRadius_nonneg _ _)
  set S : Finset (Finset E) :=
    {J ∈ V.powersetCard k | AffineIndependent ℝ ((↑) : J → E)} with hS
  set S' : Finset (Finset E) := {J ∈ V.powerset | J.card < k} with hS'
  have hcov : convexHull ℝ (V : Set E) ⊆
      (⋃ J ∈ S, orthogonalNeighborhood (convexHull ℝ (J : Set E)) ρ) ∪
        ⋃ J ∈ S', convexHull ℝ (J : Set E) := by
    intro x hx
    rw [convexHull_eq_union] at hx
    simp only [mem_iUnion] at hx
    obtain ⟨T, hTV, hT, hxT⟩ := hx
    have hTV' : T ⊆ V := Finset.coe_subset.1 hTV
    rcases lt_or_ge T.card k with h | h
    · refine Or.inr ?_
      simp only [mem_iUnion, hS']
      exact ⟨T, by simp [hTV', h], hxT⟩
    · refine Or.inl ?_
      obtain ⟨J, hJ, hJk, hxJ⟩ := exists_subset_mem_orthogonalNeighborhood hk h hT rfl
        (fun p hp ↦ hR p (hTV' hp)) hxT
      have hTn : T.card - 1 ≤ n := by
        have := hT.card_le_finrank_succ
        rw [Fintype.card_coe] at this
        have h2 := (vectorSpan ℝ (range ((↑) : T → E))).finrank_le
        omega
      simp only [mem_iUnion, hS]
      refine ⟨J, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨hJ.trans hTV', hJk⟩, hT.mono hJ⟩,
        orthogonalNeighborhood_mono _ ?_ hxJ⟩
      exact mul_le_mul_of_nonneg_left (nearbyFaceRadius_mono hTn k) hR0
  have hnull : volume (⋃ J ∈ S', convexHull ℝ (J : Set E)) = 0 := by
    refine (measure_biUnion_null_iff S'.countable_toSet).2 fun J hJ ↦ ?_
    refine volume_convexHull_eq_zero_of_card_le J.finite_toSet ?_
    rw [ncard_coe_finset]
    have : J.card < k := (Finset.mem_filter.1 hJ).2
    omega
  have hfin (J : Finset E) : volume (orthogonalNeighborhood (convexHull ℝ (J : Set E)) ρ) ≠ ⊤ :=
    (isBounded_orthogonalNeighborhood
      (isBounded_convexHull.2 J.finite_toSet.isBounded) ρ).measure_lt_top.ne
  have hU : volume (⋃ J ∈ S, orthogonalNeighborhood (convexHull ℝ (J : Set E)) ρ) ≠ ⊤ :=
    ((measure_biUnion_finset_le _ _).trans_lt
      (ENNReal.sum_lt_top.2 fun J _ ↦ (hfin J).lt_top)).ne
  set B := regularSimplexVolume (k - 1) * R ^ (k - 1) *
    (ρ ^ (n - (k - 1)) * euclideanBallVolume (n - (k - 1))) with hB
  have hle (J) (hJ : J ∈ S) :
      volume.real (orthogonalNeighborhood (convexHull ℝ (J : Set E)) ρ) ≤ B := by
    obtain ⟨hJ1, hJ2⟩ := Finset.mem_filter.1 hJ
    obtain ⟨hJV, hJk⟩ := Finset.mem_powersetCard.1 hJ1
    exact volume_real_orthogonalNeighborhood_le hk hJ2 hJk hρ0 fun p hp ↦ hR p (hJV hp)
  have hB0 : 0 ≤ B := by
    have h1 := regularSimplexVolume_pos (k - 1)
    have h2 := euclideanBallVolume_pos (n - (k - 1))
    positivity
  calc volume.real (convexHull ℝ (V : Set E))
      ≤ volume.real (⋃ J ∈ S, orthogonalNeighborhood (convexHull ℝ (J : Set E)) ρ) := by
        refine ENNReal.toReal_mono hU ((measure_mono hcov).trans
          ((measure_union_le _ _).trans_eq ?_))
        rw [hnull, add_zero]
    _ ≤ ∑ J ∈ S, volume.real (orthogonalNeighborhood (convexHull ℝ (J : Set E)) ρ) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _J ∈ S, B := Finset.sum_le_sum hle
    _ = S.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ V.card.choose k * B := by
        gcongr
        rw [← Finset.card_powersetCard]
        exact Finset.card_filter_le _ _

end TopComb
