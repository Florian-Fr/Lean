module

public import TopComb.Convex.Ellipsoids

/-!
# Spherical sections of ellipsoids

An ellipsoid of dimension at least `2k - 1` has a section by a `k`-dimensional flat through its
centre that is a ball. For norms this reads: if `S` is a linear map between Euclidean spaces whose
domain has dimension at least `2k - 1`, then `‖S x‖ = r ‖x‖` holds for all `x` in some
`k`-dimensional subspace.

Let `b₁, …, bₙ` be an orthonormal basis with `‖S x‖² = ∑ aᵢ² ⟪bᵢ, x⟫²` and `a₁ ≥ ⋯ ≥ aₙ`. For
every `i < k` the number `a_k²` lies between `aᵢ²` and `a_{2k-i}²`, hence it is the value of
`‖S x‖²` at a unit vector in the plane of `bᵢ` and `b_{2k-i}`. These vectors and `b_k` span the
subspace.

## Main results

* `TopComb.exists_submodule_norm_map_eq`: the statement for a linear map.
* `TopComb.exists_submodule_le_norm_map_eq`: the same inside a given subspace.
* `TopComb.exists_submodule_affineEllipsoid_inter_eq`: the statement for ellipsoids.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Lemma 14.4.1
-/

public section

open Module Set Metric InnerProductSpace
open scoped RealInnerProductSpace

namespace TopComb

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A number between `q²` and `p²` is a convex combination with coefficients `x²` and `y²`. -/
private theorem exists_sq_combination {p q r : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r) (hrp : r ≤ p) :
    ∃ x y : ℝ, x * x + y * y = 1 ∧ x * p * (x * p) + y * q * (y * q) = r * r := by
  rcases (hqr.trans hrp).eq_or_lt with h | h
  · obtain rfl : r = p := le_antisymm hrp (h ▸ hqr)
    exact ⟨1, 0, by ring, by ring⟩
  have hd : 0 < p ^ 2 - q ^ 2 := by nlinarith
  have hx : 0 ≤ (r ^ 2 - q ^ 2) / (p ^ 2 - q ^ 2) := div_nonneg (by nlinarith) hd.le
  have hy : 0 ≤ (p ^ 2 - r ^ 2) / (p ^ 2 - q ^ 2) := div_nonneg (by nlinarith) hd.le
  refine ⟨√((r ^ 2 - q ^ 2) / (p ^ 2 - q ^ 2)), √((p ^ 2 - r ^ 2) / (p ^ 2 - q ^ 2)), ?_, ?_⟩
  · rw [Real.mul_self_sqrt hx, Real.mul_self_sqrt hy]
    field_simp
    ring
  · rw [mul_mul_mul_comm, mul_mul_mul_comm
      (√((p ^ 2 - r ^ 2) / (p ^ 2 - q ^ 2))), Real.mul_self_sqrt hx,
      Real.mul_self_sqrt hy]
    field_simp
    ring

private theorem norm_sq_sum_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → E} {ρ : ℝ}
    (h : ∀ i j, ⟪v i, v j⟫ = if i = j then ρ else 0) (t : ι → ℝ) :
    ‖∑ i, t i • v i‖ ^ 2 = ρ * ∑ i, t i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [inner_sum, real_inner_smul_left, real_inner_smul_right, h]
  ring

/-- **Spherical sections, for linear maps.** If `S` is a linear map from a Euclidean space of
dimension at least `2k - 1` to a Euclidean space, then there are a `k`-dimensional subspace `L`
and `r ≥ 0` such that `‖S x‖ = r ‖x‖` for all `x ∈ L`. This is the content of J. Matoušek,
*Lectures on Discrete Geometry*, Lemma 14.4.1. -/
theorem exists_submodule_norm_map_eq [FiniteDimensional ℝ E] [CompleteSpace F] (S : E →L[ℝ] F)
    {k : ℕ} (hk : 2 * k ≤ finrank ℝ E + 1) :
    ∃ L : Submodule ℝ E, finrank ℝ L = k ∧ ∃ r : ℝ, 0 ≤ r ∧ ∀ x ∈ L, ‖S x‖ = r * ‖x‖ := by
  classical
  rcases k.eq_zero_or_pos with rfl | hk0
  · exact ⟨⊥, by simp, 0, le_rfl, by simp⟩
  obtain ⟨b, a, ha, ham, hS⟩ := exists_norm_apply_eq_diagonalMap S
  let lo : Fin k → Fin (finrank ℝ E) := fun i ↦ ⟨i, by omega⟩
  let hi : Fin k → Fin (finrank ℝ E) := fun i ↦ ⟨2 * k - 2 - i, by omega⟩
  let m : Fin (finrank ℝ E) := ⟨k - 1, by omega⟩
  have hex (i : Fin k) : ∃ x y : ℝ, x * x + y * y = 1 ∧
      x * a (lo i) * (x * a (lo i)) + y * a (hi i) * (y * a (hi i)) = a m * a m ∧
        (lo i = hi i → y = 0) := by
    by_cases h : lo i = hi i
    · have h1 : lo i = m := by
        simp only [lo, hi, m, Fin.mk.injEq] at h ⊢
        omega
      exact ⟨1, 0, by ring, by rw [h1]; ring, fun _ ↦ rfl⟩
    · obtain ⟨x, y, h1, h2⟩ := exists_sq_combination (ha (hi i))
        (ham (show m ≤ hi i from by simp only [m, hi, Fin.mk_le_mk]; omega))
        (ham (show lo i ≤ m from by simp only [m, lo, Fin.mk_le_mk]; omega))
      exact ⟨x, y, h1, h2, fun h' ↦ absurd h' h⟩
  choose x y hxy hxya hy0 using hex
  -- Inner products of vectors in the planes of `b (lo i)` and `b (hi i)`.
  have key (p q : Fin k → ℝ) (hq : ∀ i, lo i = hi i → q i = 0) (i j : Fin k) :
      ⟪p i • b (lo i) + q i • b (hi i), p j • b (lo j) + q j • b (hi j)⟫ =
        if i = j then p i * p i + q i * q i else 0 := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      b.inner_eq_ite]
    by_cases hij : i = j
    · subst hij
      by_cases h : lo i = hi i
      · simp [h, hq i h]
      · simp [h, Ne.symm h]
    · have h1 : lo i ≠ lo j := fun h ↦ hij (by simpa [lo, Fin.ext_iff] using h)
      have h2 : hi i ≠ hi j := fun h ↦ hij (by
        simp only [hi, Fin.mk.injEq] at h
        ext
        omega)
      have h3 : lo i ≠ hi j := fun h ↦ hij (by
        simp only [lo, hi, Fin.mk.injEq] at h
        ext
        omega)
      have h4 : hi i ≠ lo j := fun h ↦ hij (by
        simp only [lo, hi, Fin.mk.injEq] at h
        ext
        omega)
      simp [h1, h2, h3, h4, hij]
  let v : Fin k → E := fun i ↦ x i • b (lo i) + y i • b (hi i)
  have hv (i j : Fin k) : ⟪v i, v j⟫ = if i = j then 1 else 0 := by
    rw [key x y hy0 i j, hxy]
  have hDv (i j : Fin k) :
      ⟪diagonalMap b a (v i), diagonalMap b a (v j)⟫ = if i = j then a m * a m else 0 := by
    have h1 (i : Fin k) : diagonalMap b a (v i) =
        (x i * a (lo i)) • b (lo i) + (y i * a (hi i)) • b (hi i) := by
      simp [v, diagonalMap_basis, smul_smul]
    rw [h1, h1, key (fun i ↦ x i * a (lo i)) (fun i ↦ y i * a (hi i))
      (fun i h ↦ by simp [hy0 i h]) i j, hxya]
  have hlin : LinearIndependent ℝ v := (orthonormal_iff_ite.2 hv).linearIndependent
  refine ⟨Submodule.span ℝ (range v), by simp [finrank_span_eq_card hlin], a m, ha m,
    fun z hz ↦ ?_⟩
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hz
  rw [hS, ← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (ha m) (norm_nonneg _)), mul_pow,
    norm_sq_sum_smul hv]
  simp only [map_sum, map_smul]
  rw [norm_sq_sum_smul hDv]
  ring

/-- Spherical sections inside a given subspace `M` of dimension at least `2k - 1`. -/
theorem exists_submodule_le_norm_map_eq [CompleteSpace F] (M : Submodule ℝ E)
    [FiniteDimensional ℝ M] (S : M →L[ℝ] F) {k : ℕ} (hk : 2 * k ≤ finrank ℝ M + 1) :
    ∃ L : Submodule ℝ E, ∃ hLM : L ≤ M, finrank ℝ L = k ∧ ∃ r : ℝ, 0 ≤ r ∧
      ∀ (x : E) (hx : x ∈ L), ‖S ⟨x, hLM hx⟩‖ = r * ‖x‖ := by
  obtain ⟨L, hL, r, hr, h⟩ := exists_submodule_norm_map_eq S hk
  refine ⟨L.map M.subtype, Submodule.map_subtype_le M L, ?_, r, hr, ?_⟩
  · rw [Submodule.finrank_map_subtype_eq, hL]
  · rintro x hx
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hx
    exact h z hz

/-- **Ellipsoids have large spherical sections.** For every ellipsoid with centre `c` in a space of
dimension at least `2k - 1` there is a `k`-dimensional flat through `c` that intersects the
ellipsoid in a ball with centre `c`. See J. Matoušek, *Lectures on Discrete Geometry*,
Lemma 14.4.1. -/
theorem exists_submodule_affineEllipsoid_inter_eq [FiniteDimensional ℝ E] (c : E) (T : E ≃L[ℝ] E)
    {k : ℕ} (hk : 2 * k ≤ finrank ℝ E + 1) :
    ∃ L : Submodule ℝ E, finrank ℝ L = k ∧ ∃ r : ℝ, 0 < r ∧
      affineEllipsoid c (T : E →L[ℝ] E) ∩ AffineSubspace.mk' c L =
        closedBall c r ∩ AffineSubspace.mk' c L := by
  obtain ⟨L, hL, r, hr, h⟩ := exists_submodule_norm_map_eq (T.symm : E →L[ℝ] E) hk
  have key (R : ℝ) (hR : ∀ x ∈ L, r * ‖x‖ ≤ 1 ↔ ‖x‖ ≤ R) :
      affineEllipsoid c (T : E →L[ℝ] E) ∩ AffineSubspace.mk' c L =
        closedBall c R ∩ AffineSubspace.mk' c L := by
    ext z
    simp only [mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      mem_affineEllipsoid_equiv, mem_closedBall_iff_norm]
    refine and_congr_left fun hz ↦ ?_
    rw [← hR _ hz, ← h _ hz]
    rfl
  rcases hr.eq_or_lt with h0 | h0
  · refine ⟨L, hL, 1, one_pos, key 1 fun x hx ↦ ?_⟩
    have h1 := h x hx
    rw [← h0, zero_mul, norm_eq_zero] at h1
    have h2 : x = 0 := T.symm.injective (h1.trans (map_zero T.symm).symm)
    simp [h2]
  · refine ⟨L, hL, r⁻¹, inv_pos.2 h0, key _ fun x _ ↦ ?_⟩
    rw [inv_eq_one_div, le_div_iff₀' h0]

end TopComb
