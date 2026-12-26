module

public import TopComb.ManifoldFaceNumbers.EulerBound

/-!
# The upper bound theorem for manifolds of even dimension

Let `K` be a closed homology manifold of dimension `2 m ≥ 2` with `n` vertices that satisfies
Poincaré duality over a field, and let `β_i` be its reduced Betti numbers.

* `TopComb.ManifoldFaceNumbers.IsHomologyManifold.faceCount_le_of_middle_le`: if
  `β_m ≤ 2 ∑_{i < m} β_i`, then `K` has at most as many faces of each dimension as the cyclic
  polytope of dimension `2 m + 1` with `n` vertices.
* `TopComb.ManifoldFaceNumbers.IsHomologyManifold.faceCount_le_of_eulerChar_le`: the same conclusion
  if `(-1) ^ m (χ(K) - 2) ≤ 0`.
* `TopComb.ManifoldFaceNumbers.faceCount_le_of_chartedSpace_of_eulerChar`: **the upper bound theorem
  for closed topological manifolds of dimension `2 m`** with `(-1) ^ m (χ - 2) ≤ 0`.

Upper bound theorems of this kind are due to I. Novik, *Upper bound theorems for homology
manifolds*, Israel J. Math. 108 (1998), 45–82. The proof here uses the bound for the numbers `h'_m`
in `TopComb.ManifoldFaceNumbers.schenzelNumber_le_mul`: the Betti numbers below the middle dimension
lower the bound for `h'_m` by at least `(2m+1 choose m) ∑_{i < m - 1} β_i`.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.FaceRing TopComb.FaceNumbers
  TopComb.FaceRingLocalCohomology

namespace TopComb.ManifoldFaceNumbers

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {k : Type*} [Field k]
  {K : PreAbstractSimplicialComplex ι}

/-- **The lower Betti numbers lower the bound for `h'_i`.** Let `K` be a Buchsbaum complex of
dimension `d` with `n = M + d + 2` vertices and let `b_p = dim H̃_{p-1}(K; k)`. Then
`h'_i ≤ binom (M + i) i · (1 - ∑_{p < i} (d+1 choose p) b_p / binom (M + p) p)` for `i ≤ d`. -/
theorem schenzelNumber_le_mul (h : IsBuchsbaum k K) {d M : ℕ} (hpure : K.IsPure d) (hne : K ≠ ⊥)
    (hM : K.faceCount 0 = M + d + 2) {i : ℕ} (hi : i ≤ d) :
    (schenzelNumber k K (d + 1) i : ℚ) ≤ (M + i).choose i * (1 - ∑ p ∈ Finset.range i,
      ((d + 1).choose p : ℚ) * Module.finrank k (homologyOfCard k (augFaces K) p) /
        (M + p).choose p) := by
  have h1 := novikSwartzNumber_le_mul h hpure hne hM i hi
  have hpos : ((M + i).choose i : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  rw [novikSwartzNumber, ite_eq_left (by omega), Finset.sum_range_succ, ← sub_sub,
    mul_sub _ (1 - _), mul_div_cancel₀ _ hpos] at h1
  push_cast at h1
  linarith

/-- The bound for `h'_m` in dimension `2 m`, with `b_p = dim H̃_{p-1}(K; k)`:
`h'_m + (2m+1 choose m) ∑_{p < m} b_p ≤ binom (n - m - 2) m`. -/
theorem schenzelNumber_middle_add_le (h : IsBuchsbaum k K) {m : ℕ}
    (hpure : K.IsPure (2 * m)) (hne : K ≠ ⊥) :
    schenzelNumber k K (2 * m + 1) m + (2 * m + 1).choose m * ∑ p ∈ Finset.range m,
      (Module.finrank k (homologyOfCard k (augFaces K) p) : ℤ) ≤
        (K.faceCount 0 - (2 * m + 1) + m - 1).choose m := by
  rcases Nat.lt_or_ge (3 * m + 3) (K.faceCount 0) with hn | hn
  · obtain ⟨M, hM⟩ : ∃ M, K.faceCount 0 = M + 2 * m + 2 := ⟨K.faceCount 0 - 2 * m - 2, by omega⟩
    have h1 := schenzelNumber_le_mul h hpure hne hM (show m ≤ 2 * m by omega)
    have h2 : ((2 * m + 1).choose m : ℚ) * ∑ p ∈ Finset.range m,
        (Module.finrank k (homologyOfCard k (augFaces K) p) : ℚ) ≤
          (M + m).choose m * ∑ p ∈ Finset.range m, ((2 * m + 1).choose p : ℚ) *
            Module.finrank k (homologyOfCard k (augFaces K) p) / (M + p).choose p := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have h3 : (2 * m + 1).choose m * (M + p).choose p ≤ (M + m).choose m * (2 * m + 1).choose p :=
        mul_choose_le_mul_choose_of_le (by omega) (Nat.choose_le_choose m (by omega))
          (le_of_eq (mul_comm _ _)) (Finset.mem_range.mp hp).le
      have h3' : ((2 * m + 1).choose m : ℚ) * (M + p).choose p ≤
          (M + m).choose m * (2 * m + 1).choose p := by exact_mod_cast h3
      have hpos : (0 : ℚ) < (M + p).choose p := by exact_mod_cast Nat.choose_pos (by omega)
      rw [← mul_div_assoc, le_div_iff₀ hpos]
      have := mul_le_mul_of_nonneg_right h3'
        (Nat.cast_nonneg (α := ℚ) (Module.finrank k (homologyOfCard k (augFaces K) p)))
      linarith
    rw [show K.faceCount 0 - (2 * m + 1) + m - 1 = M + m by omega]
    have h4 : (schenzelNumber k K (2 * m + 1) m : ℚ) + (2 * m + 1).choose m * ∑ p ∈ Finset.range m,
        (Module.finrank k (homologyOfCard k (augFaces K) p) : ℚ) ≤ (M + m).choose m := by
      linarith
    exact_mod_cast h4
  · rw [Finset.sum_eq_zero fun p hp => by
      rw [finrank_homologyOfCard_eq_zero_of_faceCount_le h hpure hne hn (Finset.mem_range.mp hp),
        Nat.cast_zero], mul_zero, add_zero]
    exact schenzelNumber_le_choose h hpure hne m

/-- **The upper bound theorem for homology manifolds of even dimension.** Let `K` be a closed
homology manifold of dimension `2 m ≥ 2` with `n` vertices that satisfies Poincaré duality. If the
middle Betti number is at most twice the sum of the lower reduced Betti numbers, then `K` has at
most as many faces of each dimension as the cyclic polytope of dimension `2 m + 1` with `n`
vertices. -/
theorem IsHomologyManifold.faceCount_le_of_middle_le {m : ℕ} (hm : m ≠ 0)
    (h : IsHomologyManifold k K (2 * m)) (hb : HasBettiSymmetry k K (2 * m + 1)) (hne : K ≠ ⊥)
    (hmid : Module.finrank k (homologyOfCard k (augFaces K) (m + 1)) ≤
      2 * ∑ p ∈ Finset.range (m + 1), Module.finrank k (homologyOfCard k (augFaces K) p))
    {j : ℕ} (hj : j ≤ 2 * m) :
    K.faceCount j ≤ cyclicFaceNumber (K.faceCount 0) (2 * m + 1) (j + 1) := by
  set T : ℤ := ∑ p ∈ Finset.range m, (Module.finrank k (homologyOfCard k (augFaces K) p) : ℤ)
    with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun p _ => Int.natCast_nonneg _
  set σ : ℕ → ℤ := fun i => comparison k K (2 * m + 1) i + if i = m ∨ i = m + 1 then T else 0
    with hσ
  have hsub : 2 * m + 1 - (m + 1) = m := by omega
  have hσ' : ∀ i ≤ 2 * m + 1, (2 * m + 1).choose i * σ i ≤
      cyclicHNumber (K.faceCount 0) (2 * m + 1) i - K.hNumber (2 * m + 1) i := by
    intro i hi
    have h1 := schenzelNumber_middle_add_le h.isBuchsbaum h.isPure hne
    rw [schenzelNumber_eq, ← hT] at h1
    by_cases h2 : i = m ∨ i = m + 1
    · simp only [hσ]
      rw [ite_eq_left h2, comparison, cyclicHNumber]
      rcases h2 with rfl | rfl
      · rw [ite_eq_left (by omega), min_eq_left (by omega)]
        linarith
      · have h3 := h.isSemiEulerian.hNumber_sub_sub (show m ≤ 2 * m + 1 by omega)
        have h4 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := Nat.choose_symm_half m
        rw [show 2 * m + 1 - m = m + 1 by omega] at h3
        rw [ite_eq_right (by omega), hsub, min_eq_right (by omega), h4]
        linear_combination h1 + h3
    · simp only [hσ]
      rw [ite_eq_right h2, add_zero]
      exact choose_mul_comparison_le h hne hi
  have h1 := choose_mul_sum_le (Nat.succ_le_succ hj)
    (fun i => (cyclicHNumber (K.faceCount 0) (2 * m + 1) i : ℤ)) (fun i => K.hNumber (2 * m + 1) i)
    σ hσ'
  rw [← augFaceCount_eq_sum_hNumber (Nat.succ_le_succ hj), augFaceCount_succ] at h1
  have h2 : 0 ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℤ) * (σ i + σ (i + 1)) := by
    refine Finset.sum_nonneg fun i hi => mul_nonneg (Int.natCast_nonneg _) ?_
    have hi' := Finset.mem_range.mp hi
    have hext : ∀ i, 0 ≤ if i = m ∨ i = m + 1 then T else 0 := fun i => by
      split_ifs
      · exact hT0
      · exact le_rfl
    have h5 := hext i
    have h6 := hext (i + 1)
    rcases lt_trichotomy i m with him | rfl | him
    · have h3 := comparison_add_succ_of_lt (k := k) (K := K) (show 2 * (i + 1) ≤ 2 * m + 1 by omega)
      have h4 := Int.natCast_nonneg (Module.finrank k (homologyOfCard k (augFaces K) i))
      simp only [hσ]
      linarith
    · have h3 := h.isSemiEulerian.neg_one_pow_mul_eulerChar_sub hm hb hne
      have hD : (-1 : ℤ) ^ (2 * i + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      have h4 : (Module.finrank k (homologyOfCard k (augFaces K) (i + 1)) : ℤ) ≤
          2 * (T + Module.finrank k (homologyOfCard k (augFaces K) i)) := by
        rw [hT, ← Finset.sum_range_succ]
        exact_mod_cast hmid
      simp only [hσ, true_or, or_true, ↓reduceIte]
      rw [comparison, comparison, ite_eq_left (by omega : 2 * i ≤ 2 * i + 1),
        ite_eq_right (by omega : ¬ 2 * (i + 1) ≤ 2 * i + 1), hsub, hD]
      linarith
    · have h3 := comparison_add_succ_of_ge (k := k) h.isSemiEulerian (by omega : 2 * m + 1 ≤ 2 * i)
        (by omega)
      have h4 := Int.natCast_nonneg
        (Module.finrank k (homologyOfCard k (augFaces K) (2 * m + 1 - 1 - i)))
      simp only [hσ]
      linarith
  have h3 := mul_nonneg (Int.natCast_nonneg ((2 * m + 1).choose (j + 1))) h2
  rw [cyclicFaceNumber]
  zify
  linarith

/-- **The upper bound theorem and the Euler characteristic.** Let `K` be a closed homology manifold
of dimension `2 m ≥ 2` with `n` vertices that satisfies Poincaré duality, and suppose that
`(-1) ^ m (χ(K) - 2) ≤ 0`. Then `K` has at most as many faces of each dimension as the cyclic
polytope of dimension `2 m + 1` with `n` vertices. -/
theorem IsHomologyManifold.faceCount_le_of_eulerChar_le {m : ℕ} (hm : m ≠ 0)
    (h : IsHomologyManifold k K (2 * m)) (hb : HasBettiSymmetry k K (2 * m + 1)) (hne : K ≠ ⊥)
    (hchi : (-1) ^ m * (K.eulerChar - 2) ≤ 0) {j : ℕ} (hj : j ≤ 2 * m) :
    K.faceCount j ≤ cyclicFaceNumber (K.faceCount 0) (2 * m + 1) (j + 1) := by
  refine h.faceCount_le_of_middle_le hm hb hne ?_ hj
  rw [h.isSemiEulerian.neg_one_pow_mul_eulerChar_sub hm hb hne] at hchi
  have h1 := (neg_le_abs _).trans (abs_alternatingBetti_le_sum (k := k) (K := K) m)
  zify
  rw [Finset.sum_range_succ]
  linarith

/-- **The upper bound theorem for closed manifolds of even dimension.** Let `K` be a triangulation
with `n` vertices of a closed topological manifold of dimension `2 m ≥ 2` with
`(-1) ^ m (χ - 2) ≤ 0`. Then `K` has at most as many faces of each dimension as the cyclic polytope
of dimension `2 m + 1` with `n` vertices. -/
theorem faceCount_le_of_chartedSpace_of_eulerChar {ι : Type} [Fintype ι] [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {M : Type} [TopologicalSpace M] [T2Space M] {m : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * m))) M] (hm : m ≠ 0) (hne : K ≠ ⊥)
    (e : Nerve.Poly K ≃ₜ M) (hchi : (-1) ^ m * (K.eulerChar - 2) ≤ 0) {j : ℕ} (hj : j ≤ 2 * m) :
    K.faceCount j ≤ cyclicFaceNumber (K.faceCount 0) (2 * m + 1) (j + 1) :=
  have h := isHomologyManifold_of_chartedSpace_ringHom (ZMod 2) e
  h.faceCount_le_of_eulerChar_le hm (hasBettiSymmetry_of_charTwo h hne) hne hchi hj

end TopComb.ManifoldFaceNumbers
