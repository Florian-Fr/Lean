module

public import Mathlib.Data.Nat.Choose.Cast
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TopComb.BorsukPartition.FranklWilson
public import TopComb.BorsukPartition.Number

@[expose] public section

/-!
# The sets of Kahn and Kalai

J. Kahn and G. Kalai, *A counterexample to Borsuk's conjecture* (arXiv:math/9307229), consider the
partitions of a set with `4k` elements into two parts `A`, `Aᶜ` with `2k` elements, and the sets of
pairs that are separated by such a partition. In the coordinates `±1` (`+1` for the pairs inside a
part, `-1` for the separated pairs) this gives the vectors `(x_i x_j)_{i < j}`, where
`x ∈ {±1}^{4k}` is the sign vector of `A`.

* `TopComb.BorsukPartition.pairVector A`: the vector `(x_i x_j)_{i < j}` of a set `A`.
* `TopComb.BorsukPartition.dist_sq_pairVector`: for two sets with `2k` elements and `z` common
  elements the squared distance is `16 * k ^ 2 - 16 * (z - k) ^ 2`. The maximum `16 * k ^ 2` is
  attained exactly for `z = k`.
* `TopComb.BorsukPartition.exists_finset_card_le_choose`: for a prime power `k` and every
  `d ≥ (4k).choose 2 - 1` there is a set of `(4k).choose (2k) / 2` points in `ℝ^d` whose subsets of
  smaller diameter have at most `(4k - 1).choose (k - 1)` elements.
* `TopComb.BorsukPartition.exists_finset_choose_le_mul` and
  `TopComb.BorsukPartition.choose_le_euclideanBorsukNumber_mul`: the resulting lower bounds for the
  number of parts.

All vectors have the same sum of coordinates. This gives the dimension `(4k).choose 2 - 1`. From
`A` and `Aᶜ` the set that contains a fixed element is chosen; therefore the bound for families
through a point applies.
-/

noncomputable section

open Finset Metric
open scoped RealInnerProductSpace

namespace TopComb.BorsukPartition

/-! ### Sums over pairs -/

/-- The pairs `i < j` of elements of `Fin n`. -/
abbrev OrderedPair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- The square of a sum in terms of the sum over pairs. -/
theorem sq_sum_eq_sum_sq_add {n : ℕ} (a : Fin n → ℝ) :
    (∑ i, a i) ^ 2 = ∑ i, a i ^ 2 + 2 * ∑ p : OrderedPair n, a p.1.1 * a p.1.2 := by
  have h1 : ∑ p : OrderedPair n, a p.1.1 * a p.1.2 =
      ∑ i, ∑ j, if i < j then a i * a j else 0 := by
    rw [← Fintype.sum_prod_type' (f := fun i j => if i < j then a i * a j else 0),
      ← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) fun p : Fin n × Fin n => a p.1 * a p.2).symm
  have h2 : ∑ i, ∑ j, (if i < j then a i * a j else 0) =
      ∑ i, ∑ j, if j < i then a i * a j else 0 := by
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have h3 : ∑ i, a i ^ 2 = ∑ i, ∑ j, if i = j then a i * a j else 0 := by
    simp [sq]
  rw [two_mul, h1]
  nth_rewrite 2 [h2]
  rw [h3, sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

theorem card_orderedPair (n : ℕ) : Fintype.card (OrderedPair n) = n.choose 2 := by
  have h := sq_sum_eq_sum_sq_add (n := n) fun _ => 1
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_pow] at h
  have h' : ((n.choose 2 : ℕ) : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  exact_mod_cast (by rw [h']; linarith : (Fintype.card (OrderedPair n) : ℝ) = (n.choose 2 : ℕ))

/-! ### The vectors -/

/-- The sign vector of a set: `1` on the set and `-1` on the complement. -/
def signVector {n : ℕ} (A : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ A then 1 else -1

/-- The vector `(x_i x_j)_{i < j}`, where `x` is the sign vector of `A`. The coordinate is `-1` if
the pair `i, j` is separated by the partition `A`, `Aᶜ`, and `1` otherwise. -/
def pairVector {n : ℕ} (A : Finset (Fin n)) : EuclideanSpace ℝ (OrderedPair n) :=
  WithLp.toLp 2 fun p => signVector A p.1.1 * signVector A p.1.2

theorem signVector_sq {n : ℕ} (A : Finset (Fin n)) (i : Fin n) : signVector A i ^ 2 = 1 := by
  unfold signVector; split_ifs <;> norm_num

theorem sum_signVector {n : ℕ} (A : Finset (Fin n)) :
    ∑ i, signVector A i = 2 * (#A : ℝ) - n := by
  have : ∀ i, signVector A i = 2 * (if i ∈ A then 1 else 0) - 1 := fun i => by
    unfold signVector; split_ifs <;> norm_num
  simp [this, mul_comm]

theorem sum_signVector_mul {n : ℕ} (A B : Finset (Fin n)) :
    ∑ i, signVector A i * signVector B i = 4 * (#(A ∩ B) : ℝ) - 2 * #A - 2 * #B + n := by
  have : ∀ i, signVector A i * signVector B i = 4 * (if i ∈ A ∩ B then 1 else 0)
      - 2 * (if i ∈ A then 1 else 0) - 2 * (if i ∈ B then 1 else 0) + 1 := fun i => by
    by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> norm_num [signVector, h1, h2]
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole, filter_univ_mem]
  simp

theorem inner_pairVector {n : ℕ} (A B : Finset (Fin n)) :
    2 * ⟪pairVector A, pairVector B⟫ = (4 * (#(A ∩ B) : ℝ) - 2 * #A - 2 * #B + n) ^ 2 - n := by
  have h := sq_sum_eq_sum_sq_add fun i => signVector A i * signVector B i
  have h1 : ∑ i, (signVector A i * signVector B i) ^ 2 = (n : ℝ) := by
    simp [mul_pow, signVector_sq]
  have h2 : ⟪pairVector A, pairVector B⟫ = ∑ p : OrderedPair n,
      signVector A p.1.1 * signVector B p.1.1 * (signVector A p.1.2 * signVector B p.1.2) := by
    simp only [pairVector, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [h2, ← sum_signVector_mul, h, h1]
  ring

/-- The sum of the coordinates depends only on the number of elements of the set. -/
theorem sum_pairVector {n : ℕ} (A : Finset (Fin n)) :
    2 * ∑ p, pairVector A p = (2 * (#A : ℝ) - n) ^ 2 - n := by
  have h := sq_sum_eq_sum_sq_add (signVector A)
  simp only [signVector_sq, sum_signVector, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  simp only [pairVector]
  linarith

/-- The squared distance of the vectors of two `2k`-subsets of a set with `4k` elements. It is at
most `16 * k ^ 2`, and it is equal to `16 * k ^ 2` exactly if the sets have `k` common elements. -/
theorem dist_sq_pairVector {k : ℕ} {A B : Finset (Fin (4 * k))} (hA : #A = 2 * k)
    (hB : #B = 2 * k) : dist (pairVector A) (pairVector B) ^ 2 =
      16 * (k : ℝ) ^ 2 - 16 * ((#(A ∩ B) : ℝ) - k) ^ 2 := by
  have hAA := inner_pairVector A A
  have hBB := inner_pairVector B B
  have hAB := inner_pairVector A B
  rw [inter_self, real_inner_self_eq_norm_sq, hA] at hAA
  rw [inter_self, real_inner_self_eq_norm_sq, hB] at hBB
  rw [hA, hB] at hAB
  push_cast at hAA hBB hAB
  rw [dist_eq_norm, norm_sub_sq_real]
  linear_combination hAA / 2 + hBB / 2 - hAB

/-! ### The dimension -/

/-- There is an isometric copy of the vectors `pairVector A`, for the sets `A` with a fixed number
of elements, in `ℝ^d` for every `d ≥ n.choose 2 - 1`. -/
theorem exists_isometric_pairVector {n d : ℕ} (m : ℕ) (hd : n.choose 2 ≤ d + 1) :
    ∃ g : Finset (Fin n) → EuclideanSpace ℝ (Fin d), ∀ A B, #A = m → #B = m →
      dist (g A) (g B) = dist (pairVector A) (pairVector B) := by
  classical
  by_cases hex : ∃ A₀ : Finset (Fin n), #A₀ = m
  swap
  · exact ⟨fun _ => 0, fun A _ hA => (hex ⟨A, hA⟩).elim⟩
  obtain ⟨A₀, hA₀⟩ := hex
  let u : EuclideanSpace ℝ (OrderedPair n) := WithLp.toLp 2 fun _ => 1
  let W := (ℝ ∙ u)ᗮ
  have hmem : ∀ A, #A = m → pairVector A - pairVector A₀ ∈ W := by
    intro A hA
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have h1 := sum_pairVector A
    have h2 := sum_pairVector A₀
    rw [hA] at h1
    rw [hA₀] at h2
    simp only [u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_one, PiLp.sub_apply,
      Finset.sum_sub_distrib]
    linarith
  have hW : Module.finrank ℝ W ≤ d := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_euclideanSpace, card_orderedPair] at h
    change Module.finrank ℝ (ℝ ∙ u) + Module.finrank ℝ W = _ at h
    rcases Nat.eq_zero_or_pos (n.choose 2) with h0 | h0
    · have : Module.finrank ℝ W ≤ 0 := by omega
      omega
    · have hu : u ≠ 0 := by
        intro hu
        obtain ⟨p⟩ : Nonempty (OrderedPair n) :=
          Fintype.card_pos_iff.1 (by rwa [card_orderedPair])
        simpa [u] using congrArg (fun v => v p) hu
      rw [finrank_span_singleton hu] at h
      omega
  obtain ⟨L⟩ : Nonempty (EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) →ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin d)) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simpa using hW)
  let φ : W →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    L.comp (stdOrthonormalBasis ℝ W).repr.toLinearIsometry
  refine ⟨fun A => if h : #A = m then φ ⟨_, hmem A h⟩ else 0, fun A B hA hB => ?_⟩
  simp only [hA, hB, dite_eq_left, φ.dist_map, Subtype.dist_eq, dist_sub_right]

/-! ### The sets -/

/-- The number of `m`-subsets of `Fin (n + 1)` that contain a fixed element. -/
theorem card_filter_mem_powersetCard {n : ℕ} (m : ℕ) (e : Fin (n + 1)) :
    #{A ∈ powersetCard (m + 1) (univ : Finset (Fin (n + 1))) | e ∈ A} = n.choose m := by
  have h := card_filter_add_card_filter_not
    (s := powersetCard (m + 1) (univ : Finset (Fin (n + 1)))) (e ∈ ·)
  have h2 : {A ∈ powersetCard (m + 1) (univ : Finset (Fin (n + 1))) | e ∉ A} =
      powersetCard (m + 1) (univ.erase e) := by
    ext A
    simp [mem_powersetCard, subset_erase, and_comm]
  rw [h2, card_powersetCard, card_powersetCard, card_erase_of_mem (mem_univ e), card_univ,
    Fintype.card_fin, Nat.add_sub_cancel, Nat.choose_succ_succ'] at h
  omega

/-- **The sets of Kahn and Kalai** (Section 2 of arXiv:math/9307229). Let `k` be a prime power and
`d ≥ (4k).choose 2 - 1`. There is a finite set `K` of positive diameter in `ℝ^d` with
`(4k - 1).choose (2k - 1) = (4k).choose (2k) / 2` elements such that every subset of `K` of smaller
diameter has at most `(4k - 1).choose (k - 1)` elements. -/
theorem exists_finset_card_le_choose {k d : ℕ} (hk : IsPrimePow k)
    (hd : (4 * k).choose 2 ≤ d + 1) :
    ∃ K : Finset (EuclideanSpace ℝ (Fin d)), #K = (4 * k - 1).choose (2 * k - 1) ∧
      0 < diam (K : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∀ T ⊆ K, ediam (T : Set (EuclideanSpace ℝ (Fin d))) <
        ediam (K : Set (EuclideanSpace ℝ (Fin d))) → #T ≤ (4 * k - 1).choose (k - 1) := by
  classical
  have hk0 : 0 < k := hk.pos
  obtain ⟨g, hg⟩ := exists_isometric_pairVector (2 * k) hd
  let e : Fin (4 * k) := ⟨0, by omega⟩
  let F : Finset (Finset (Fin (4 * k))) := {A ∈ powersetCard (2 * k) univ | e ∈ A}
  have hF : ∀ A ∈ F, #A = 2 * k ∧ e ∈ A := fun A hA =>
    ⟨(mem_powersetCard.1 (mem_filter.1 hA).1).2, (mem_filter.1 hA).2⟩
  have hFcard : #F = (4 * k - 1).choose (2 * k - 1) := by
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    exact card_filter_mem_powersetCard (n := 4 * l + 3) (2 * l + 1) e
  have hdist : ∀ A ∈ F, ∀ B ∈ F, dist (g A) (g B) ^ 2 =
      16 * (k : ℝ) ^ 2 - 16 * ((#(A ∩ B) : ℝ) - k) ^ 2 := fun A hA B hB => by
    rw [hg A B (hF A hA).1 (hF B hB).1, dist_sq_pairVector (hF A hA).1 (hF B hB).1]
  have hle : ∀ A ∈ F, ∀ B ∈ F, dist (g A) (g B) ≤ 4 * k := fun A hA B hB => by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [hdist A hA B hB]
    nlinarith [sq_nonneg ((#(A ∩ B) : ℝ) - k)]
  have hinj : Set.InjOn g F := by
    intro A hA B hB hAB
    have h := hdist A hA B hB
    rw [hAB, dist_self] at h
    have hz : (#(A ∩ B) : ℝ) * (2 * k - #(A ∩ B)) = 0 := by nlinarith
    have hpos : 0 < #(A ∩ B) := card_pos.2 ⟨e, mem_inter.2 ⟨(hF A hA).2, (hF B hB).2⟩⟩
    have hz2 : #(A ∩ B) = 2 * k := by
      rcases mul_eq_zero.1 hz with h0 | h0
      · exact absurd h0 (by exact_mod_cast hpos.ne')
      · exact_mod_cast (by linarith : (#(A ∩ B) : ℝ) = 2 * k)
    have h1 : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by rw [hz2, (hF A hA).1])
    have h2 : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by rw [hz2, (hF B hB).1])
    rw [← h1, h2]
  have hKcard : #(F.image g) = (4 * k - 1).choose (2 * k - 1) := by
    rw [card_image_of_injOn hinj, hFcard]
  have hediam : ediam ((F.image g : Finset (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) ≤ ENNReal.ofReal (4 * k) := by
    refine ediam_le_of_forall_dist_le fun x hx y hy => ?_
    obtain ⟨A, hA, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨B, hB, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    exact hle A hA B hB
  refine ⟨F.image g, hKcard, diam_pos ?_ (finite_toSet _).isBounded, fun T hT hdiam => ?_⟩
  · refine Finset.one_lt_card_iff_nontrivial.1 ?_
    rw [hKcard]
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    have h1 : 0 < (4 * l + 2).choose (2 * l) := Nat.choose_pos (by omega)
    have h2 : 0 < (4 * l + 2).choose (2 * l + 1) := Nat.choose_pos (by omega)
    have h3 : (4 * (l + 1) - 1).choose (2 * (l + 1) - 1) =
      (4 * l + 2).choose (2 * l) + (4 * l + 2).choose (2 * l + 1) :=
        Nat.choose_succ_succ' (4 * l + 2) (2 * l)
    omega
  · have hsub : T = (F.filter (g · ∈ T)).image g := by
      ext x
      constructor
      · intro hx
        obtain ⟨A, hA, rfl⟩ := mem_image.1 (hT hx)
        exact mem_image_of_mem _ (mem_filter.2 ⟨hA, hx⟩)
      · intro hx
        obtain ⟨A, hA, rfl⟩ := mem_image.1 hx
        exact (mem_filter.1 hA).2
    rw [hsub]
    refine card_image_le.trans ?_
    have h := card_le_choose_of_forall_mem hk e (F.filter (g · ∈ T))
      (fun A hA => (hF A (mem_filter.1 hA).1).2) (fun A hA => (hF A (mem_filter.1 hA).1).1) ?_
    · simpa using h
    intro A hA B hB hAB
    have h := hdist A (mem_filter.1 hA).1 B (mem_filter.1 hB).1
    rw [hAB, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero] at h
    have h4 : dist (g A) (g B) = 4 * k :=
      (sq_eq_sq₀ dist_nonneg (by positivity)).1 (by rw [h]; ring)
    refine (hdiam.trans_le hediam).not_ge ?_
    rw [← h4, ← edist_dist]
    exact edist_le_ediam_of_mem (mem_coe.2 (mem_filter.1 hA).2) (mem_coe.2 (mem_filter.1 hB).2)

/-- If a finite set `K` whose subsets of smaller diameter have at most `M` elements is covered by
`n` sets of smaller diameter, then `K` has at most `n * M` elements. -/
theorem card_le_mul_of_isCoveredBySmaller {X : Type*} [PseudoMetricSpace X] {K : Finset X} {M n : ℕ}
    (hK : ∀ T ⊆ K, ediam (T : Set X) < ediam (K : Set X) → #T ≤ M)
    (h : IsCoveredBySmaller (K : Set X) n) : #K ≤ n * M := by
  classical
  obtain ⟨P, hP, hd⟩ := h
  have hsub : K ⊆ univ.biUnion fun i : Fin n => K.filter (· ∈ P i) := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hP hx)
    exact mem_biUnion.2 ⟨i, mem_univ i, mem_filter.2 ⟨hx, hi⟩⟩
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ M fun i _ => ?_).trans ?_)
  · refine hK _ (filter_subset _ _) ((ediam_mono fun x hx => ?_).trans_lt (hd i))
    exact (mem_filter.1 (mem_coe.1 hx)).2
  · simp

/-- **The lower bound of Kahn and Kalai for finite sets and covers** (Section 2 of
arXiv:math/9307229). Let `k` be a prime power and `d ≥ (4k).choose 2 - 1`. There is a finite set
of positive diameter in `ℝ^d` such that every cover by `n` sets of smaller diameter satisfies
`(4k - 1).choose (2k - 1) ≤ n * (4k - 1).choose (k - 1)`. -/
theorem exists_finset_choose_le_mul {k d : ℕ} (hk : IsPrimePow k)
    (hd : (4 * k).choose 2 ≤ d + 1) :
    ∃ K : Finset (EuclideanSpace ℝ (Fin d)), 0 < diam (K : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∀ n, IsCoveredBySmaller (K : Set (EuclideanSpace ℝ (Fin d))) n →
        (4 * k - 1).choose (2 * k - 1) ≤ n * (4 * k - 1).choose (k - 1) := by
  obtain ⟨K, hK, hpos, hT⟩ := exists_finset_card_le_choose hk hd
  exact ⟨K, hpos, fun n hn => hK ▸ card_le_mul_of_isCoveredBySmaller hT hn⟩

/-- The lower bound for the number `f(d)`: if `k` is a prime power and `d ≥ (4k).choose 2 - 1`, then
`(4k - 1).choose (2k - 1) ≤ f(d) * (4k - 1).choose (k - 1)`. -/
theorem choose_le_euclideanBorsukNumber_mul {k d : ℕ} (hk : IsPrimePow k)
    (hd : (4 * k).choose 2 ≤ d + 1) :
    (4 * k - 1).choose (2 * k - 1) ≤ euclideanBorsukNumber d * (4 * k - 1).choose (k - 1) := by
  obtain ⟨K, hpos, hK⟩ := exists_finset_choose_le_mul hk hd
  exact hK _ ((borsukNumber_le_iff hpos).1 (borsukNumber_le_euclideanBorsukNumber hpos))

/-- The lower bound for the number of parts as printed in Section 2 of arXiv:math/9307229: for a
prime power `k` and `d = (4k).choose 2 - 1`, the number `f(d)` is at least the quotient of
`(4k).choose (2k) / 2` and `2 * (4k - 1).choose (k - 1)`. -/
theorem choose_div_le_euclideanBorsukNumber {k : ℕ} (hk : IsPrimePow k) :
    (1 / 2 * (4 * k).choose (2 * k) : ℝ) / (2 * (4 * k - 1).choose (k - 1)) ≤
      euclideanBorsukNumber ((4 * k).choose 2 - 1) := by
  have hk0 : 0 < k := hk.pos
  have h := choose_le_euclideanBorsukNumber_mul (d := (4 * k).choose 2 - 1) hk (by omega)
  have h2 : (4 * k).choose (2 * k) = 2 * (4 * k - 1).choose (2 * k - 1) := by
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    have h3 : (4 * l + 3).choose (2 * l + 2) = (4 * l + 3).choose (2 * l + 1) :=
      Nat.choose_symm_of_eq_add (by omega)
    have h4 : (4 * (l + 1)).choose (2 * (l + 1)) =
      (4 * l + 3).choose (2 * l + 1) + (4 * l + 3).choose (2 * l + 2) :=
        Nat.choose_succ_succ' (4 * l + 3) (2 * l + 1)
    rw [h4, h3, ← two_mul]
    rfl
  have hpos : (0 : ℝ) < (4 * k - 1).choose (k - 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  rw [div_le_iff₀ (by positivity), h2]
  have h' : ((4 * k - 1).choose (2 * k - 1) : ℝ) ≤
      euclideanBorsukNumber ((4 * k).choose 2 - 1) * (4 * k - 1).choose (k - 1) := by
    exact_mod_cast h
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (euclideanBorsukNumber ((4 * k).choose 2 - 1)))
    hpos.le]

end TopComb.BorsukPartition
