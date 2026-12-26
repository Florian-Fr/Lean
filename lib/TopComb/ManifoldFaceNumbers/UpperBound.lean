module

public import TopComb.FaceNumbers.UpperBound
public import TopComb.ManifoldFaceNumbers.Pairing

/-!
# Upper bounds for the face numbers of homology manifolds

Let `K` be a closed homology manifold of dimension `D - 1` with `n` vertices, and let
`b_p = dim H̃_{p-1}(K; k)`. The bounds compare the face numbers of `K` with those of the cyclic
polytope of dimension `D` with `n` vertices.

* `TopComb.ManifoldFaceNumbers.schenzelNumber_le_choose`: `h'_i ≤ binom (n - D + i - 1) i` for all
  Buchsbaum complexes.
* `TopComb.ManifoldFaceNumbers.IsHomologyManifold.faceCount_add_le_of_odd_dimension`: for even
  `D` the number of faces with `j` vertices is at most the number for the cyclic polytope minus
  `(D choose j) ∑_{i < j} (j - 1 choose i) b_{min(i, D-1-i)}`.
* `TopComb.ManifoldFaceNumbers.IsHomologyManifold.faceCount_le_of_odd_dimension`: **the upper bound
  theorem for closed homology manifolds of odd dimension**, a theorem of I. Novik.
* `TopComb.ManifoldFaceNumbers.IsHomologyManifold.faceCount_add_le_of_even_dimension`: the
  inequality for `D = 2 k + 1`, that is, dimension `2 k`, with the middle Betti number as a
  correction.
* `TopComb.ManifoldFaceNumbers.IsHomologyManifold.faceCount_le_of_even_dimension`: the upper bound
  theorem for closed homology manifolds of dimension `2 k` with `β_k ≤ 2 β_{k-1}` that satisfy
  Poincaré duality.
* `TopComb.ManifoldFaceNumbers.IsHomologyManifold.choose_mul_middle_le`: **the bound of W. Kühnel**:
  `(2k+1 choose k+1) β_k ≤ binom (n - k - 2) (k + 1)` for closed homology manifolds of dimension
  `2 k` that satisfy Poincaré duality.

The inequalities with the correction terms use only the bounds for the numbers `h'_i` and Klee's
formula. The bound for `β_k` uses the numbers `h''_i`.

## References

* I. Novik, *Upper bound theorems for homology manifolds*, Israel J. Math. 108 (1998), 45–82.
* I. Novik, E. Swartz, *Socles of Buchsbaum modules, complexes and posets*, Adv. Math. 222 (2009),
  2059–2084; arXiv:0711.0783.
* W. Kühnel, *Tight polyhedral submanifolds and tight triangulations*, Lecture Notes in Math. 1612,
  Springer, 1995.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb.FaceRing TopComb.FaceNumbers
  TopComb.FaceRingLocalCohomology TopComb.SimplicialPolytopes

namespace TopComb.ManifoldFaceNumbers

/-! ### A sum of binomial coefficients -/

theorem sum_choose_succ_mul (σ : ℕ → ℤ) (j : ℕ) :
    ∑ i ∈ range (j + 1 + 1), ((j + 1).choose i : ℤ) * σ i =
      ∑ i ∈ range (j + 1), (j.choose i : ℤ) * (σ i + σ (i + 1)) := by
  rw [sum_range_succ']
  have h1 : ∀ i, ((j + 1).choose (i + 1) : ℤ) = j.choose i + j.choose (i + 1) := fun i => by
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  have h2 := sum_range_succ (fun i => (j.choose i : ℤ) * σ i) (j + 1)
  rw [sum_range_succ', Nat.choose_succ_self] at h2
  simp only [h1, add_mul, mul_add, sum_add_distrib, Nat.choose_zero_right] at h2 ⊢
  push_cast at h2 ⊢
  linarith

/-- The passage from estimates for the h-vector to estimates for the f-vector. -/
theorem choose_mul_sum_le {D j : ℕ} (hj : j + 1 ≤ D) (c h σ : ℕ → ℤ)
    (hσ : ∀ i ≤ D, D.choose i * σ i ≤ c i - h i) :
    D.choose (j + 1) * ∑ i ∈ range (j + 1), (j.choose i : ℤ) * (σ i + σ (i + 1)) ≤
      ∑ i ∈ range (j + 1 + 1), ((D - i).choose (j + 1 - i) : ℤ) * c i -
        ∑ i ∈ range (j + 1 + 1), ((D - i).choose (j + 1 - i) : ℤ) * h i := by
  rw [← sum_choose_succ_mul, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi' : i ≤ j + 1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have h1 : (D.choose (j + 1) : ℤ) * (j + 1).choose i =
      D.choose i * (D - i).choose (j + 1 - i) := by
    exact_mod_cast Nat.choose_mul hi'
  have h2 := mul_le_mul_of_nonneg_left (hσ i (hi'.trans hj))
    (Int.natCast_nonneg ((D - i).choose (j + 1 - i)))
  calc (D.choose (j + 1) : ℤ) * ((j + 1).choose i * σ i)
      = ((D - i).choose (j + 1 - i) : ℤ) * (D.choose i * σ i) := by
        rw [← mul_assoc, h1]
        ring
    _ ≤ _ := h2.trans_eq (by ring)

/-! ### Homology manifolds -/

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {k : Type*} [Field k]
  {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **The upper bounds for the numbers `h'_i`** of a Buchsbaum complex with `n` vertices:
`h'_i ≤ binom (n - d - 1 + i - 1) i`. -/
theorem schenzelNumber_le_choose (h : IsBuchsbaum k K) (hpure : K.IsPure d) (hne : K ≠ ⊥) (i : ℕ) :
    schenzelNumber k K (d + 1) i ≤ (K.faceCount 0 - (d + 1) + i - 1).choose i := by
  obtain ⟨a, ha, has⟩ := exists_isMSequence_schenzelNumber h hpure hne
  obtain ⟨h0, h1⟩ := isMSequence_iff.mp ha
  have h2 := le_choose_of_le_pseudopower h0 h1 i
  have h3 := has 1
  rw [schenzelNumber_one hne, hNumber_one (Nat.succ_le_succ (Nat.zero_le d))] at h3
  rw [← has]
  have h4 : a 1 = K.faceCount 0 - (d + 1) := by omega
  rw [h4] at h2
  exact_mod_cast h2

variable (k K) in
/-- The alternating sum `∑_{p < i} (-1)^{i-p-1} dim H̃_{p-1}(K; k)`. -/
noncomputable def alternatingBetti (i : ℕ) : ℤ :=
  ∑ p ∈ range i, (-1) ^ (i - p - 1) * (Module.finrank k (homologyOfCard k (augFaces K) p) : ℤ)

omit [Fintype ι] in
theorem schenzelNumber_eq (D i : ℕ) : schenzelNumber k K D i =
    K.hNumber D i + D.choose i * alternatingBetti k K i := rfl

omit [Fintype ι] in
theorem alternatingBetti_succ (i : ℕ) : alternatingBetti k K (i + 1) =
    Module.finrank k (homologyOfCard k (augFaces K) i) - alternatingBetti k K i := by
  rw [alternatingBetti, sum_range_succ, alternatingBetti, Nat.add_sub_cancel_left, Nat.sub_self,
    pow_zero, one_mul, add_comm, sub_eq_add_neg, ← sum_neg_distrib]
  refine congrArg _ (sum_congr rfl fun p hp => ?_)
  have := mem_range.mp hp
  rw [show i + 1 - p - 1 = i - p - 1 + 1 by omega, pow_succ]
  ring

variable (k K) in
/-- The sequence that compares the h-vector of a homology manifold with that of a cyclic
polytope. -/
noncomputable def comparison (D i : ℕ) : ℤ :=
  if 2 * i ≤ D then alternatingBetti k K i
  else alternatingBetti k K (D - i) - (-1) ^ (D - i) * (K.eulerChar - (1 - (-1) ^ D))

theorem choose_mul_comparison_le (h : IsHomologyManifold k K d) (hne : K ≠ ⊥) {i : ℕ}
    (hi : i ≤ d + 1) : (d + 1).choose i * comparison k K (d + 1) i ≤
      cyclicHNumber (K.faceCount 0) (d + 1) i - K.hNumber (d + 1) i := by
  rw [comparison, cyclicHNumber]
  split_ifs with h2
  · have h1 := schenzelNumber_le_choose h.isBuchsbaum h.isPure hne i
    rw [schenzelNumber_eq] at h1
    rw [min_eq_left (by omega)]
    linarith
  · have h1 := schenzelNumber_le_choose h.isBuchsbaum h.isPure hne (d + 1 - i)
    have h3 := h.isSemiEulerian.hNumber_sub_sub (Nat.sub_le (d + 1) i)
    rw [Nat.sub_sub_self hi, Nat.choose_symm hi] at h3
    rw [schenzelNumber_eq, Nat.choose_symm hi] at h1
    rw [min_eq_right (by omega)]
    linear_combination h1 + h3

/-- **The general inequality for the face numbers of a homology manifold.** -/
theorem augFaceCount_add_le (h : IsHomologyManifold k K d) (hne : K ≠ ⊥) {j : ℕ} (hj : j ≤ d) :
    K.augFaceCount (j + 1) + (d + 1).choose (j + 1) * ∑ i ∈ range (j + 1), (j.choose i : ℤ) *
      (comparison k K (d + 1) i + comparison k K (d + 1) (i + 1)) ≤
        cyclicFaceNumber (K.faceCount 0) (d + 1) (j + 1) := by
  have h1 := choose_mul_sum_le (Nat.succ_le_succ hj)
    (fun i => (cyclicHNumber (K.faceCount 0) (d + 1) i : ℤ)) (fun i => K.hNumber (d + 1) i)
    (comparison k K (d + 1)) fun i hi => choose_mul_comparison_le h hne hi
  rw [← augFaceCount_eq_sum_hNumber (Nat.succ_le_succ hj)] at h1
  rw [cyclicFaceNumber]
  push_cast
  linarith

/-! ### Odd dimension -/

omit [Fintype ι] in
theorem comparison_add_succ_of_lt {D i : ℕ} (hi : 2 * (i + 1) ≤ D) :
    comparison k K D i + comparison k K D (i + 1) =
      Module.finrank k (homologyOfCard k (augFaces K) i) := by
  rw [comparison, comparison, ite_eq_left (by omega), ite_eq_left hi, alternatingBetti_succ]
  ring

theorem comparison_add_succ_of_ge {D : ℕ} (h : IsSemiEulerian K D) {i : ℕ} (hi : D ≤ 2 * i)
    (hiD : i < D) :
    comparison k K D i + comparison k K D (i + 1) =
      Module.finrank k (homologyOfCard k (augFaces K) (D - 1 - i)) := by
  have h1 := alternatingBetti_succ (k := k) (K := K) (D - 1 - i)
  rw [show D - 1 - i + 1 = D - i by omega] at h1
  have h2 : comparison k K D i = alternatingBetti k K (D - i) -
      (-1) ^ (D - i) * (K.eulerChar - (1 - (-1) ^ D)) := by
    rw [comparison]
    split_ifs with h3
    · have h4 : Even D := ⟨i, by omega⟩
      rw [h.eulerChar_eq_zero h4, h4.neg_one_pow, show D - i = i by omega]
      ring
    · rfl
  rw [h2, comparison, ite_eq_right (by omega), show D - (i + 1) = D - 1 - i by omega, h1,
    show D - i = D - 1 - i + 1 by omega, pow_succ]
  ring

/-- **Upper bounds for homology manifolds of odd dimension.** Let `K` be a closed homology manifold
of odd dimension `d` with `n` vertices. The number of faces of dimension `j` plus
`(d + 1 choose j + 1) ∑_{i ≤ j} (j choose i) dim H̃_{min(i, d - i) - 1}(K; k)` is at most the number
of `j`-dimensional faces of the cyclic polytope of dimension `d + 1` with `n` vertices. -/
theorem IsHomologyManifold.faceCount_add_le_of_odd_dimension (h : IsHomologyManifold k K d)
    (hne : K ≠ ⊥) (hd : Odd d) {j : ℕ} (hj : j ≤ d) :
    K.faceCount j + (d + 1).choose (j + 1) * ∑ i ∈ range (j + 1), j.choose i *
      Module.finrank k (homologyOfCard k (augFaces K) (min i (d - i))) ≤
        cyclicFaceNumber (K.faceCount 0) (d + 1) (j + 1) := by
  obtain ⟨m, rfl⟩ := hd
  have h1 := augFaceCount_add_le h hne hj
  rw [augFaceCount_succ] at h1
  have h2 : ∀ i ∈ range (j + 1), (j.choose i : ℤ) * (comparison k K (2 * m + 1 + 1) i +
      comparison k K (2 * m + 1 + 1) (i + 1)) = ((j.choose i * Module.finrank k
        (homologyOfCard k (augFaces K) (min i (2 * m + 1 - i))) : ℕ) : ℤ) := fun i hi => by
    have := mem_range.mp hi
    push_cast
    refine congrArg _ ?_
    rcases le_or_gt i m with him | him
    · rw [comparison_add_succ_of_lt (by omega), min_eq_left (by omega)]
    · rw [comparison_add_succ_of_ge h.isSemiEulerian (by omega) (by omega),
        min_eq_right (by omega), Nat.add_sub_cancel]
  rw [sum_congr rfl h2] at h1
  exact_mod_cast h1

/-- **The upper bound theorem for homology manifolds of odd dimension** (I. Novik, *Upper bound
theorems for homology manifolds*, Israel J. Math. 108, 1998). A closed homology manifold of odd
dimension `d` with `n` vertices has at most as many faces of each dimension as the cyclic polytope
of dimension `d + 1` with `n` vertices. -/
theorem IsHomologyManifold.faceCount_le_of_odd_dimension (h : IsHomologyManifold k K d)
    (hne : K ≠ ⊥) (hd : Odd d) {j : ℕ} (hj : j ≤ d) :
    K.faceCount j ≤ cyclicFaceNumber (K.faceCount 0) (d + 1) (j + 1) :=
  (Nat.le_add_right _ _).trans (h.faceCount_add_le_of_odd_dimension hne hd hj)

/-! ### Even dimension -/

/-- The Euler characteristic of a homology manifold of even dimension `2 m ≥ 2` with Poincaré
duality. -/
theorem IsSemiEulerian.neg_one_pow_mul_eulerChar_sub {m : ℕ} (hm : m ≠ 0)
    (h : IsSemiEulerian K (2 * m + 1)) (hb : HasBettiSymmetry k K (2 * m + 1)) (hne : K ≠ ⊥) :
    (-1) ^ m * (K.eulerChar - 2) = Module.finrank k (homologyOfCard k (augFaces K) (m + 1)) -
      2 * (Module.finrank k (homologyOfCard k (augFaces K) m) - alternatingBetti k K m) := by
  have h1 := h.novikSwartzNumber_sub hb hne (Nat.one_le_iff_ne_zero.mpr hm)
    (by omega : m < 2 * m + 1)
  have h2 := h.hNumber_sub_sub (by omega : m ≤ 2 * m + 1)
  have hD : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have h3 : 2 * m + 1 - m = m + 1 := by omega
  have h4 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    rw [← h3, Nat.choose_symm (by omega)]
  rw [h3, novikSwartzNumber, novikSwartzNumber, ite_eq_left (by omega), ite_eq_left (by omega),
    schenzelNumber_eq, schenzelNumber_eq, alternatingBetti_succ, h4] at h1
  rw [h3, hD] at h2
  have h5 : ((2 * m + 1).choose m : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  refine mul_left_cancel₀ h5 ?_
  linear_combination h1 - h2

/-- **Upper bounds for homology manifolds of even dimension.** Let `K` be a closed homology manifold
of dimension `2 m ≥ 2` with `n` vertices whose Betti numbers satisfy the equations of Poincaré
duality, and let `b_i = dim H̃_{i-1}(K; k)`. For the number of the faces of dimension `j`,
`f_j + (2m+1 choose j+1) (∑_{i ≤ j, i ≠ m} (j choose i) b_{min(i, 2m-i)} + 2 (j choose m) b_m)` is
at most the number for the cyclic polytope of dimension `2 m + 1` with `n` vertices plus
`(2m+1 choose j+1) (j choose m) b_{m+1}`. -/
theorem IsHomologyManifold.faceCount_add_le_of_even_dimension {m : ℕ} (hm : m ≠ 0)
    (h : IsHomologyManifold k K (2 * m)) (hb : HasBettiSymmetry k K (2 * m + 1)) (hne : K ≠ ⊥)
    {j : ℕ} (hj : j ≤ 2 * m) :
    K.faceCount j + (2 * m + 1).choose (j + 1) * ∑ i ∈ range (j + 1), j.choose i *
      ((if i = m then 2 else 1) *
        Module.finrank k (homologyOfCard k (augFaces K) (min i (2 * m - i)))) ≤
      cyclicFaceNumber (K.faceCount 0) (2 * m + 1) (j + 1) + (2 * m + 1).choose (j + 1) *
        (j.choose m * Module.finrank k (homologyOfCard k (augFaces K) (m + 1))) := by
  have h1 := augFaceCount_add_le h hne hj
  rw [augFaceCount_succ] at h1
  have h2 : ∀ i ∈ range (j + 1), (j.choose i : ℤ) * (comparison k K (2 * m + 1) i +
      comparison k K (2 * m + 1) (i + 1)) = ((j.choose i * ((if i = m then 2 else 1) *
        Module.finrank k (homologyOfCard k (augFaces K) (min i (2 * m - i)))) : ℕ) : ℤ) -
      if i = m then (j.choose m * Module.finrank k (homologyOfCard k (augFaces K) (m + 1)) : ℤ)
        else 0 := fun i hi => by
    have := mem_range.mp hi
    rcases lt_trichotomy i m with him | rfl | him
    · rw [comparison_add_succ_of_lt (by omega), min_eq_left (by omega), ite_eq_right him.ne,
        ite_eq_right him.ne, one_mul]
      push_cast
      ring
    · have h3 := h.isSemiEulerian.neg_one_pow_mul_eulerChar_sub hm hb hne
      have hD : (-1 : ℤ) ^ (2 * i + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [comparison, comparison, ite_eq_left (by omega), ite_eq_right (by omega),
        show 2 * i + 1 - (i + 1) = i by omega, hD, show 2 * i - i = i by omega, min_self,
        ite_eq_left rfl, ite_eq_left rfl]
      push_cast
      linear_combination (-(j.choose i : ℤ)) * h3
    · rw [comparison_add_succ_of_ge h.isSemiEulerian (by omega) (by omega),
        min_eq_right (by omega), Nat.add_sub_cancel, ite_eq_right him.ne', ite_eq_right him.ne',
        one_mul]
      push_cast
      ring
  rw [sum_congr rfl h2, sum_sub_distrib, sum_ite_eq'] at h1
  have h4 : (if m ∈ range (j + 1) then
      (j.choose m * Module.finrank k (homologyOfCard k (augFaces K) (m + 1)) : ℤ) else 0) =
        j.choose m * Module.finrank k (homologyOfCard k (augFaces K) (m + 1)) := by
    split_ifs with h5
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by simpa using h5), Nat.cast_zero, zero_mul]
  rw [h4, mul_sub, ← Nat.cast_sum] at h1
  have h5 := add_le_add_left h1 (((2 * m + 1).choose (j + 1) : ℤ) *
    (j.choose m * Module.finrank k (homologyOfCard k (augFaces K) (m + 1))))
  rw [add_assoc, sub_add_cancel] at h5
  exact_mod_cast h5

/-- **The upper bound theorem for homology manifolds of even dimension with a small middle Betti
number.** Let `K` be a closed homology manifold of dimension `2 m ≥ 2` that satisfies Poincaré
duality and `β_m ≤ 2 dim H̃_{m-1}(K; k)`. Then `K` has at most as many faces of each dimension as
the cyclic polytope of dimension `2 m + 1` with the same number of vertices. Manifolds with
`H_m(K; k) = 0` are a special case. -/
theorem IsHomologyManifold.faceCount_le_of_even_dimension {m : ℕ} (hm : m ≠ 0)
    (h : IsHomologyManifold k K (2 * m)) (hb : HasBettiSymmetry k K (2 * m + 1)) (hne : K ≠ ⊥)
    (hmid : Module.finrank k (homologyOfCard k (augFaces K) (m + 1)) ≤
      2 * Module.finrank k (homologyOfCard k (augFaces K) m)) {j : ℕ} (hj : j ≤ 2 * m) :
    K.faceCount j ≤ cyclicFaceNumber (K.faceCount 0) (2 * m + 1) (j + 1) := by
  have h1 := h.faceCount_add_le_of_even_dimension hm hb hne hj
  have h2 : j.choose m * Module.finrank k (homologyOfCard k (augFaces K) (m + 1)) ≤
      ∑ i ∈ range (j + 1), j.choose i * ((if i = m then 2 else 1) *
        Module.finrank k (homologyOfCard k (augFaces K) (min i (2 * m - i)))) := by
    rcases lt_or_ge j m with hjm | hjm
    · rw [Nat.choose_eq_zero_of_lt hjm, zero_mul]
      exact Nat.zero_le _
    · refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.lt_succ_of_le hjm)))
      rw [ite_eq_left rfl, show 2 * m - m = m by omega, min_self]
      exact Nat.mul_le_mul_left _ hmid
  have h3 := Nat.mul_le_mul_left ((2 * m + 1).choose (j + 1)) h2
  omega

/-! ### The middle Betti number -/

theorem pseudopower_strictMono (r : ℕ) : StrictMono (pseudopower (r + 1)) :=
  (pseudopower_mono (r + 1)).strictMono_of_injective fun m n h => by
    rw [← divisorBound_pseudopower r m, h, divisorBound_pseudopower]

theorem pseudopower_add_le {r m n : ℕ} (hmn : m ≤ n) :
    pseudopower (r + 1) m + n ≤ pseudopower (r + 1) n + m := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    have := pseudopower_strictMono r (Nat.lt_succ_self n)
    simp only [Nat.succ_eq_add_one] at this
    omega

/-- The upper bound for the numbers `h''_i`. -/
theorem novikSwartzNumber_le_choose (h : IsBuchsbaum k K) (hpure : K.IsPure d) (hne : K ≠ ⊥)
    (hd : d ≠ 0) (i : ℕ) :
    novikSwartzNumber k K (d + 1) i ≤ (K.faceCount 0 - (d + 1) + i - 1).choose i := by
  obtain ⟨a, ha, has⟩ := exists_isMSequence_novikSwartzNumber h hpure hne
  obtain ⟨h0, h1⟩ := isMSequence_iff.mp ha
  have h2 := le_choose_of_le_pseudopower h0 h1 i
  have h3 := has 1
  rw [novikSwartzNumber, ite_eq_left (by omega), schenzelNumber_one hne,
    hNumber_one (Nat.succ_le_succ (Nat.zero_le d))] at h3
  rw [← has]
  have h4 : a 1 ≤ K.faceCount 0 - (d + 1) := by
    have h5 : (0 : ℤ) ≤ (d + 1).choose 1 *
        Module.finrank k (homologyOfCard k (augFaces K) 1) := by positivity
    omega
  exact_mod_cast h2.trans (Nat.choose_le_choose i (by omega))

/-- **Kühnel's bound for the middle Betti number.** Let `K` be a closed homology manifold of
dimension `2 m ≥ 2` over the field `k` with `n` vertices whose Betti numbers satisfy the equations
of Poincaré duality. Then `(2m+1 choose m+1) β_m ≤ binom (n - m - 2) (m + 1)`. For orientable
homology manifolds this is Theorem 4.1 of I. Novik and E. Swartz, *Applications of Klee's
Dehn–Sommerville relations* (arXiv:0805.2773); it was conjectured by W. Kühnel. -/
theorem IsHomologyManifold.choose_mul_middle_le {m : ℕ} (hm : m ≠ 0)
    (h : IsHomologyManifold k K (2 * m)) (hb : HasBettiSymmetry k K (2 * m + 1)) (hne : K ≠ ⊥) :
    (2 * m + 1).choose (m + 1) * Module.finrank k (homologyOfCard k (augFaces K) (m + 1)) ≤
      (K.faceCount 0 - m - 2).choose (m + 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  simp only [Nat.succ_eq_add_one] at h hb ⊢
  have h1 := h.isSemiEulerian.novikSwartzNumber_sub hb hne (Nat.succ_le_succ (Nat.zero_le r))
    (by omega : r + 1 < 2 * (r + 1) + 1)
  have h2 := schenzelNumber_succ_le_pseudopower h.isBuchsbaum h.isPure hne (Nat.succ_ne_zero r)
  have h3 := novikSwartzNumber_le_choose h.isBuchsbaum h.isPure hne (by omega) (r + 1)
  obtain ⟨a, -, ha⟩ := exists_isMSequence_novikSwartzNumber h.isBuchsbaum h.isPure hne
  have h4 := ha (r + 1)
  have h5 := h4
  rw [novikSwartzNumber, ite_eq_left (by omega)] at h5
  rw [Nat.succ_eq_add_one, ← h5, Int.toNat_natCast] at h2
  rw [← h4] at h3
  have h6 : a (r + 1) ≤ (K.faceCount 0 - (2 * (r + 1) + 1) + (r + 1) - 1).choose (r + 1) := by
    exact_mod_cast h3
  have h7 := pseudopower_add_le (r := r) h6
  rw [pseudopower_choose] at h7
  rw [show 2 * (r + 1) + 1 - (r + 1) = r + 1 + 1 by omega, ← h4, novikSwartzNumber,
    ite_eq_left (by omega)] at h1
  have hn : 2 * (r + 1) + 1 ≤ K.faceCount 0 := by
    have h8 := novikSwartzNumber_nonneg h.isBuchsbaum h.isPure hne 1
    rw [novikSwartzNumber, ite_eq_left (by omega), schenzelNumber_one hne,
      hNumber_one (Nat.succ_le_succ (Nat.zero_le _))] at h8
    have h9 : (0 : ℤ) ≤ (2 * (r + 1) + 1).choose 1 *
        Module.finrank k (homologyOfCard k (augFaces K) 1) := by positivity
    push_cast at h8
    omega
  rw [show K.faceCount 0 - (2 * (r + 1) + 1) + (r + 1) - 1 = K.faceCount 0 - (r + 1) - 2 by omega,
    Nat.choose_succ_succ' _ (r + 1)] at h7
  zify at h7 ⊢
  linarith

/-! ### Homology manifolds over a field of characteristic two -/

section CharTwo

variable [CharP k 2]

/-- **Kühnel's bound in characteristic two** for all closed homology manifolds of dimension
`2 m ≥ 2`, without an assumption on orientability. -/
theorem IsHomologyManifold.choose_mul_middle_le_of_charTwo {m : ℕ} (hm : m ≠ 0)
    (h : IsHomologyManifold k K (2 * m)) (hne : K ≠ ⊥) :
    (2 * m + 1).choose (m + 1) * Module.finrank k (homologyOfCard k (augFaces K) (m + 1)) ≤
      (K.faceCount 0 - m - 2).choose (m + 1) :=
  h.choose_mul_middle_le hm (hasBettiSymmetry_of_charTwo h hne) hne

/-- The upper bound theorem for closed homology manifolds of even dimension with a small middle
Betti number, in characteristic two. -/
theorem IsHomologyManifold.faceCount_le_of_charTwo {m : ℕ} (hm : m ≠ 0)
    (h : IsHomologyManifold k K (2 * m)) (hne : K ≠ ⊥)
    (hmid : Module.finrank k (homologyOfCard k (augFaces K) (m + 1)) ≤
      2 * Module.finrank k (homologyOfCard k (augFaces K) m)) {j : ℕ} (hj : j ≤ 2 * m) :
    K.faceCount j ≤ cyclicFaceNumber (K.faceCount 0) (2 * m + 1) (j + 1) :=
  h.faceCount_le_of_even_dimension hm (hasBettiSymmetry_of_charTwo h hne) hne hmid hj

end CharTwo

end TopComb.ManifoldFaceNumbers
