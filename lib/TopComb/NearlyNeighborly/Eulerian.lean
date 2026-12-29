module

public import TopComb.FaceNumbers.Cyclic
public import TopComb.FaceNumbers.CyclicFaceNumbers
public import TopComb.NearlyNeighborly.Triangles

/-!
# Missing faces of nearly neighborly Eulerian complexes

A complex `K` with `n` vertices is `i`-neighborly if it has `binom n i` faces with `i` elements. An
Eulerian complex of dimension `d - 1` is nearly neighborly if it is `(⌊d/2⌋ - 1)`-neighborly. For
`d ∈ {2k, 2k + 1}` the equations of Dehn and Sommerville determine the number `f_k` of a nearly
neighborly Eulerian complex by `n` and `f_{k-1}`, and so the bound for the number `m_k` of missing
faces of dimension `k` can be written in terms of `n` and `f_{k-1}`.

* `TopComb.NearlyNeighborly.IsNeighborlyComplex`: `i`-neighborly complexes.
* `TopComb.NearlyNeighborly.IsEulerian`: Eulerian complexes of dimension `d - 1`.
* `TopComb.NearlyNeighborly.faceCount_eq_cyclic_sub`: `f_k` in terms of the cyclic polytope
  `C(d, n)` and the number of missing faces of dimension `k - 1`.
* `TopComb.NearlyNeighborly.le_missingFaceCount_of_isEulerian`: **the bound for nearly neighborly
  Eulerian complexes**.
* `TopComb.NearlyNeighborly.le_missingFaceCount_two_of_isEulerianSphere_four`,
  `TopComb.NearlyNeighborly.le_missingFaceCount_two_of_isEulerianSphere_five`: the bounds for the
  dimensions `3` and `4`.
* `TopComb.NearlyNeighborly.faceCount_one_lt_of_isFlag_four`,
  `TopComb.NearlyNeighborly.faceCount_one_lt_of_isFlag_five`: **upper bounds for the number of edges
  of flag Eulerian complexes** of dimension `3` and `4`.

## References

* I. Novik, H. Zheng, *Missing faces of neighborly and nearly neighborly polytopes and spheres*,
  arXiv:2505.20699, Section 5.2.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb.FaceNumbers TopComb.Polytope

namespace TopComb.NearlyNeighborly

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d k n : ℕ}

/-- A complex with `n` vertices is **`i`-neighborly** if it has `binom n i` faces with `i`
elements. -/
def IsNeighborlyComplex (K : PreAbstractSimplicialComplex ι) (i : ℕ) : Prop :=
  K.augFaceCount i = (K.faceCount 0).choose i

/-- An **Eulerian complex of dimension `d - 1`**: the largest faces have `d` elements, and the link
of every face `σ`, including the empty one, has the reduced Euler characteristic of a sphere of
dimension `d - 1 - |σ|`. -/
def IsEulerian [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  K.IsEulerianSphere d ∧ ∃ σ ∈ K, #σ = d

theorem isNeighborlyComplex_one : IsNeighborlyComplex K 1 := by
  rw [IsNeighborlyComplex, Nat.choose_one_right, augFaceCount_succ]

/-- In an `i`-neighborly complex every nonempty set of at most `i` vertices is a face. -/
theorem IsNeighborlyComplex.mem (h : IsNeighborlyComplex K k) (hK : K.faces.Finite)
    (hn : k ≤ K.faceCount 0) {s : Finset ι} (hs : s ⊆ vertexFinset K hK) (hne : s.Nonempty)
    (hc : #s ≤ k) : s ∈ K := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := card_pos.2 hne; omega⟩
  have h1 : facesOfCard K hK (j + 1) = (vertexFinset K hK).powersetCard (j + 1) := by
    refine eq_of_subset_of_card_le (filter_subset _ _) ?_
    rw [card_facesOfCard, card_powersetCard, card_vertexFinset]
    exact (h.symm.trans (augFaceCount_succ K j)).le
  obtain ⟨t, hst, htV, ht⟩ := exists_subsuperset_card_eq hs hc (by rwa [card_vertexFinset])
  have h2 : t ∈ facesOfCard K hK (j + 1) := h1 ▸ mem_powersetCard.2 ⟨htV, ht⟩
  exact (K.isRelLowerSet_faces (mem_filter.1 h2).2).2 hst hne

theorem IsNeighborlyComplex.mono (h : IsNeighborlyComplex K k) (hK : K.faces.Finite)
    (hn : k ≤ K.faceCount 0) {j : ℕ} (hj : j ≤ k) : IsNeighborlyComplex K j := by
  classical
  cases j with
  | zero => rw [IsNeighborlyComplex, augFaceCount_zero, Nat.choose_zero_right]
  | succ j =>
    have h1 : facesOfCard K hK (j + 1) = (vertexFinset K hK).powersetCard (j + 1) :=
      filter_true_of_mem fun s hs => by
        obtain ⟨hsV, hc⟩ := mem_powersetCard.1 hs
        exact h.mem hK hn hsV (card_pos.1 (by omega)) (by omega)
    rw [IsNeighborlyComplex, augFaceCount_succ, ← card_facesOfCard hK, h1, card_powersetCard,
      card_vertexFinset]

theorem IsEulerianSphere.finite [DecidableEq ι] (h : K.IsEulerianSphere d) : K.faces.Finite :=
  (isEulerianSphere_iff.1 h).1

section Eulerian

variable [DecidableEq ι]

/-- An Eulerian complex of dimension `d - 1 ≥ 0` has at least `d + 1` vertices. -/
theorem IsEulerian.lt_faceCount_zero (h : IsEulerian K d) (hd : 1 ≤ d) : d < K.faceCount 0 := by
  obtain ⟨hE, σ, hσ, hσd⟩ := h
  obtain ⟨hK, hc, hχ, -⟩ := isEulerianSphere_iff.1 hE
  have h1 := card_le_card (subset_vertexFinset hK hσ)
  rw [hσd, card_vertexFinset] at h1
  refine lt_of_le_of_ne h1 fun h2 => ?_
  -- otherwise the complex is a simplex
  have h3 : σ = vertexFinset K hK :=
    eq_of_subset_of_card_le (subset_vertexFinset hK hσ) (by rw [card_vertexFinset, hσd, h2])
  have h4 : insert ∅ hK.toFinset = σ.powerset := by
    ext τ
    rw [mem_insert, Set.Finite.mem_toFinset, mem_powerset]
    constructor
    · rintro (rfl | h)
      · exact empty_subset _
      · exact h3 ▸ subset_vertexFinset hK h
    · intro h
      rcases τ.eq_empty_or_nonempty with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ((K.isRelLowerSet_faces hσ).2 h hne)
  have h5 := sum_cofaces_neg_one_pow_eq_one_sub_eulerChar_link hK
    (Or.inl (rfl : (∅ : Finset ι) = ∅))
  have h6 : link K ∅ = K := by
    ext τ
    refine mem_link.trans ?_
    simp only [disjoint_empty_right, union_empty, true_and, and_self]
    exact Iff.rfl
  rw [h6, hχ, filter_true_of_mem fun _ _ => empty_subset _, h4] at h5
  simp only [card_empty, Nat.sub_zero] at h5
  rw [sum_powerset_neg_one_pow_card, ite_eq_right (card_pos.1 (hσd ▸ hd)).ne_empty] at h5
  exact absurd h5.symm (pow_ne_zero _ (by norm_num))

omit [DecidableEq ι] in
/-- The first `h`-numbers of a neighborly complex are those of a cyclic polytope. -/
theorem hNumber_eq_cyclicHNumber (hK : K.faces.Finite) (hd : d < K.faceCount 0)
    (h : IsNeighborlyComplex K k) (hk : 2 * k ≤ d) {i : ℕ} (hi : i ≤ k) :
    K.hNumber d i = cyclicHNumber (K.faceCount 0) d i := by
  rw [cyclicHNumber_of_two_mul_le (by omega)]
  exact (forall_hNumber_eq_choose_iff hd (l := k) (by omega)).2
    (fun j hj => h.mono hK (by omega) hj) i hi

/-- **The number `f_k` of a nearly neighborly Eulerian complex** of dimension `d - 1`,
`d ∈ {2k, 2k + 1}`, in terms of the cyclic polytope with the same dimension and the same number of
vertices. -/
theorem faceCount_eq_cyclicFaceNumber_sub (h : IsEulerian K d) (hk : 1 ≤ k)
    (hd : d = 2 * k ∨ d = 2 * k + 1) (hnb : IsNeighborlyComplex K (k - 1)) :
    (K.faceCount k : ℤ) = cyclicFaceNumber (K.faceCount 0) d (k + 1) -
      ((d / 2 : ℕ) + 1 + (-1) ^ (d - 1)) * ((K.faceCount 0).choose k - K.faceCount (k - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hnb ⊢
  have hn := h.lt_faceCount_zero (by omega)
  have hlow : ∀ i ≤ j, K.hNumber d i = cyclicHNumber (K.faceCount 0) d i := fun i hi =>
    hNumber_eq_cyclicHNumber (IsEulerianSphere.finite h.1) hn hnb (by omega) hi
  have hsymm := fun i (hi : i ≤ d) => h.1.hNumber_sub_eq hi
  -- the numbers `f_j` and `f_{j+1}` in terms of the `h`-numbers
  have h1 := augFaceCount_eq_sum_hNumber (K := K) (d := d) (j := j + 1) (by omega)
  have h2 := augFaceCount_eq_sum_hNumber (K := K) (d := d) (j := j + 2) (by omega)
  have h3 : ((K.faceCount 0).choose (j + 1) : ℤ) = ∑ i ∈ range (j + 2),
      ((d - i).choose (j + 1 - i) : ℤ) * cyclicHNumber (K.faceCount 0) d i := by
    rw [← sum_choose_mul_choose (d := d) (by omega) hn]
    push_cast
    refine sum_congr rfl fun i hi => ?_
    rw [cyclicHNumber_of_two_mul_le (by have := mem_range.1 hi; omega)]
  have h4 : (cyclicFaceNumber (K.faceCount 0) d (j + 2) : ℤ) = ∑ i ∈ range (j + 3),
      ((d - i).choose (j + 2 - i) : ℤ) * cyclicHNumber (K.faceCount 0) d i := by
    rw [cyclicFaceNumber]
    push_cast
    rfl
  rw [sum_range_succ, sum_congr rfl fun i hi => by rw [hlow i (by
    have := mem_range.1 hi; omega)]] at h1
  rw [sum_range_succ, sum_range_succ, sum_congr rfl fun i hi => by rw [hlow i (by
    have := mem_range.1 hi; omega)]] at h2
  rw [sum_range_succ] at h3
  rw [sum_range_succ, sum_range_succ] at h4
  rw [augFaceCount_succ] at h1 h2
  have e1 : j + 2 - (j + 1) = 1 := by omega
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul, e1,
    Nat.choose_one_right] at h1 h2 h3 h4
  rcases hd with rfl | rfl
  · -- `d = 2 k`
    have h5 := hsymm j (by omega)
    have h6 := cyclicHNumber_sub (n := K.faceCount 0) (d := 2 * (j + 1)) (i := j) (by omega)
    rw [show 2 * (j + 1) - j = j + 2 by omega] at h5 h6
    rw [h5, hlow j le_rfl] at h2
    rw [h6] at h4
    have e2 : 2 * (j + 1) - (j + 1) = j + 1 := by omega
    have e3 : 2 * (j + 1) / 2 = j + 1 := by omega
    have e4 : (-1 : ℤ) ^ (2 * (j + 1) - 1) = -1 := Odd.neg_one_pow ⟨j, by omega⟩
    rw [e2] at h2 h4
    rw [e3, e4]
    push_cast at h2 h4 ⊢
    linear_combination h2 - h4 - (j + 1 : ℤ) * h1 + (j + 1 : ℤ) * h3
  · -- `d = 2 k + 1`
    have h5 := hsymm (j + 1) (by omega)
    have h6 := cyclicHNumber_sub (n := K.faceCount 0) (d := 2 * (j + 1) + 1) (i := j + 1)
      (by omega)
    rw [show 2 * (j + 1) + 1 - (j + 1) = j + 2 by omega] at h5 h6
    rw [h5] at h2
    rw [h6] at h4
    have e2 : 2 * (j + 1) + 1 - (j + 1) = j + 2 := by omega
    have e3 : (2 * (j + 1) + 1) / 2 = j + 1 := by omega
    have e4 : (-1 : ℤ) ^ (2 * (j + 1) + 1 - 1) = 1 := Even.neg_one_pow ⟨j + 1, by omega⟩
    rw [e2] at h2 h4
    rw [e3, e4]
    push_cast at h2 h4 ⊢
    linear_combination h2 - h4 - (j + 3 : ℤ) * h1 + (j + 3 : ℤ) * h3

/-- The number `f_k` of a nearly neighborly Eulerian complex with `n` vertices and the number
`f_k(C(d, n))` of the cyclic polytope with the vertices `(t, t², …, t^d)`, `t = t_0 < … < t_N`,
where `n = N + 1`. -/
theorem faceCount_eq_cyclic_sub (h : IsEulerian K d) (hk : 1 ≤ k)
    (hd : d = 2 * k ∨ d = 2 * k + 1) (hnb : IsNeighborlyComplex K (k - 1)) {N : ℕ}
    (hN : K.faceCount 0 = N + 1) {t : Fin (N + 1) → ℝ} (ht : StrictMono t) :
    (K.faceCount k : ℤ) = (boundaryComplex (hull (cyclicPts d t))).faceCount k -
      ((d / 2 : ℕ) + 1 + (-1) ^ (d - 1)) * ((K.faceCount 0).choose k - K.faceCount (k - 1)) := by
  have hn := h.lt_faceCount_zero (by omega)
  rw [faceCount_cyclic ht (by omega) (by omega) (by omega), ← hN]
  exact faceCount_eq_cyclicFaceNumber_sub h hk hd hnb

/-- **A lower bound for the number of missing faces of nearly neighborly Eulerian complexes**
(I. Novik, H. Zheng, arXiv:2505.20699, Corollary 5.4). Let `k ≥ 1`, `d ∈ {2k, 2k + 1}`, and let `K`
be a `(k - 1)`-neighborly Eulerian complex of dimension `d - 1` with `n = N + 1` vertices. Then the
number `m_k` of missing faces of dimension `k` is at least
`k² / ((k + 1) binom n (k - 1)) f_{k-1}² - (n (k - 1) - k (k - 2)) / (k + 1) f_{k-1}
  - f_k(C(d, n)) + (⌊d/2⌋ + 1 + (-1)^(d-1)) (binom n k - f_{k-1})`. -/
theorem le_missingFaceCount_of_isEulerian (h : IsEulerian K d) (hk : 1 ≤ k)
    (hd : d = 2 * k ∨ d = 2 * k + 1) (hnb : IsNeighborlyComplex K (k - 1)) {N : ℕ}
    (hN : K.faceCount 0 = N + 1) {t : Fin (N + 1) → ℝ} (ht : StrictMono t) :
    (k : ℚ) ^ 2 / ((k + 1) * (K.faceCount 0).choose (k - 1)) * K.faceCount (k - 1) ^ 2 -
      ((K.faceCount 0 : ℚ) * (k - 1) - k * (k - 2)) / (k + 1) * K.faceCount (k - 1) -
        (boundaryComplex (hull (cyclicPts d t))).faceCount k +
        ((d / 2 : ℕ) + 1 + (-1) ^ (d - 1)) * ((K.faceCount 0).choose k - K.faceCount (k - 1)) ≤
      missingFaceCount K k := by
  have h1 := goodmanBound_le_missingFaceCount (IsEulerianSphere.finite h.1) hk
  have h2 := congrArg (Int.cast : ℤ → ℚ) (faceCount_eq_cyclic_sub h hk hd hnb hN ht)
  generalize d / 2 = q at h2 ⊢
  push_cast at h2
  linarith

/-! ### Eulerian complexes of dimension three and four -/

/-- `f₂ = 2 (f₁ - f₀)` for Eulerian complexes of dimension `3`. -/
theorem faceCount_two_of_isEulerianSphere_four (h : K.IsEulerianSphere 4) :
    (K.faceCount 2 : ℤ) = 2 * (K.faceCount 1 - K.faceCount 0) := by
  have h1 := h.hNumber_sub_eq (k := 1) (by norm_num)
  rw [hNumber_eq_sum (by norm_num), hNumber_eq_sum (by norm_num)] at h1
  simp only [sum_range_succ, range_zero, sum_empty, augFaceCount_succ, augFaceCount_zero] at h1
  norm_num [Nat.choose] at h1
  linarith

/-- `f₂ = 4 f₁ - 10 f₀ + 20` for Eulerian complexes of dimension `4`. -/
theorem faceCount_two_of_isEulerianSphere_five (h : K.IsEulerianSphere 5) :
    (K.faceCount 2 : ℤ) = 4 * K.faceCount 1 - 10 * K.faceCount 0 + 20 := by
  have h1 := h.hNumber_sub_eq (k := 2) (by norm_num)
  rw [hNumber_eq_sum (by norm_num), hNumber_eq_sum (by norm_num)] at h1
  simp only [sum_range_succ, range_zero, sum_empty, augFaceCount_succ, augFaceCount_zero] at h1
  norm_num [Nat.choose] at h1
  linarith

/-- **Missing triangles of Eulerian complexes of dimension three** (arXiv:2505.20699, Corollary
5.5). -/
theorem le_missingFaceCount_two_of_isEulerianSphere_four (h : K.IsEulerianSphere 4) :
    (K.faceCount 1 : ℚ) * (4 * K.faceCount 1 - K.faceCount 0 ^ 2) / (3 * K.faceCount 0) -
      2 * (K.faceCount 1 - K.faceCount 0) ≤ missingFaceCount K 2 := by
  have h1 := goodman_le_missingFaceCount_two (IsEulerianSphere.finite h)
  have h2 := congrArg (Int.cast : ℤ → ℚ) (faceCount_two_of_isEulerianSphere_four h)
  push_cast at h2
  linarith

/-- **Missing triangles of Eulerian complexes of dimension four** (arXiv:2505.20699, Corollary
5.5). -/
theorem le_missingFaceCount_two_of_isEulerianSphere_five (h : K.IsEulerianSphere 5) :
    (K.faceCount 1 : ℚ) * (4 * K.faceCount 1 - K.faceCount 0 ^ 2) / (3 * K.faceCount 0) -
      (4 * K.faceCount 1 - 10 * K.faceCount 0 + 20) ≤ missingFaceCount K 2 := by
  have h1 := goodman_le_missingFaceCount_two (IsEulerianSphere.finite h)
  have h2 := congrArg (Int.cast : ℤ → ℚ) (faceCount_two_of_isEulerianSphere_five h)
  push_cast at h2
  linarith

omit [DecidableEq ι] in
/-- A flag complex has no missing faces of dimension at least `2`. -/
theorem missingFaceCount_eq_zero_of_isFlag (h : K.IsFlag) (hk : 2 ≤ k) :
    missingFaceCount K k = 0 := by
  have h0 : {σ : Finset ι | K.IsMinimalNonFace σ ∧ σ.card = k + 1} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun σ hσ => by
      have h1 := isFlag_iff_card_le_two_of_isMinimalNonFace.1 h hσ.1
      have h2 := hσ.2
      omega
  rw [missingFaceCount, h0, Set.ncard_empty]

/-- **The number of edges of an Eulerian complex of dimension three without missing triangles**
(arXiv:2505.20699, Corollary 5.6): `f₁ < n² / 4 + 3 n / 2`. -/
theorem faceCount_one_lt_of_four (h : IsEulerian K 4) (hm : missingFaceCount K 2 = 0) :
    (K.faceCount 1 : ℚ) < (K.faceCount 0 : ℚ) ^ 2 / 4 + 3 * K.faceCount 0 / 2 := by
  have h1 := le_missingFaceCount_two_of_isEulerianSphere_four h.1
  have h2 : (5 : ℚ) ≤ K.faceCount 0 := by exact_mod_cast h.lt_faceCount_zero (by norm_num)
  rw [hm, Nat.cast_zero, sub_nonpos, div_le_iff₀ (by positivity)] at h1
  by_contra! h3
  set n : ℚ := (K.faceCount 0 : ℚ)
  set f : ℚ := (K.faceCount 1 : ℚ)
  nlinarith [mul_nonneg (sub_nonneg.2 h3) (by linarith : 0 ≤ n), mul_self_nonneg (f - n ^ 2 / 4),
    mul_nonneg (sub_nonneg.2 h3) (by nlinarith : (0 : ℚ) ≤ f)]

/-- **The number of edges of an Eulerian complex of dimension four without missing triangles**
(arXiv:2505.20699, Corollary 5.6): `f₁ < n² / 4 + 3 n`. -/
theorem faceCount_one_lt_of_five (h : IsEulerian K 5) (hm : missingFaceCount K 2 = 0) :
    (K.faceCount 1 : ℚ) < (K.faceCount 0 : ℚ) ^ 2 / 4 + 3 * K.faceCount 0 := by
  have h1 := le_missingFaceCount_two_of_isEulerianSphere_five h.1
  have h2 : (6 : ℚ) ≤ K.faceCount 0 := by exact_mod_cast h.lt_faceCount_zero (by norm_num)
  rw [hm, Nat.cast_zero, sub_nonpos, div_le_iff₀ (by positivity)] at h1
  by_contra! h3
  set n : ℚ := (K.faceCount 0 : ℚ)
  set f : ℚ := (K.faceCount 1 : ℚ)
  nlinarith [mul_nonneg (sub_nonneg.2 h3) (by linarith : 0 ≤ n), mul_self_nonneg (f - n ^ 2 / 4),
    mul_nonneg (sub_nonneg.2 h3) (by nlinarith : (0 : ℚ) ≤ f)]

/-- **The number of edges of a flag Eulerian complex of dimension three** with `n` vertices is less
than `n² / 4 + 3 n / 2` (arXiv:2505.20699, Corollary 5.6). -/
theorem faceCount_one_lt_of_isFlag_four (h : IsEulerian K 4) (hf : K.IsFlag) :
    (K.faceCount 1 : ℚ) < (K.faceCount 0 : ℚ) ^ 2 / 4 + 3 * K.faceCount 0 / 2 :=
  faceCount_one_lt_of_four h (missingFaceCount_eq_zero_of_isFlag hf le_rfl)

/-- **The number of edges of a flag Eulerian complex of dimension four** with `n` vertices is less
than `n² / 4 + 3 n` (arXiv:2505.20699, Corollary 5.6). -/
theorem faceCount_one_lt_of_isFlag_five (h : IsEulerian K 5) (hf : K.IsFlag) :
    (K.faceCount 1 : ℚ) < (K.faceCount 0 : ℚ) ^ 2 / 4 + 3 * K.faceCount 0 :=
  faceCount_one_lt_of_five h (missingFaceCount_eq_zero_of_isFlag hf le_rfl)

end Eulerian

end TopComb.NearlyNeighborly
