module

public import TopComb.Piercing.BoxPairExamples

/-!
# The fractional Helly theorem for boxes

The results of I. Bárány, F. Fodor, A. Martínez-Pérez, L. Montejano, D. Oliveros and A. Pór for
families of open and closed axis-parallel boxes in `ℝ^d`. A family may contain open and closed
boxes, and boxes may be repeated. The proofs are in `TopComb.Piercing.IntersectingBoxPairs`, for
products of arbitrary intervals.

* `TopComb.Piercing.maxIntersectingPairs 𝓒 n k`: the largest number of intersecting pairs in a
  family of `n` members of `𝓒` such that no `k + 1` members of the family have a common point. For
  open or closed boxes in `ℝ^d` this is the number `T(n, k, d)`.
* `TopComb.Piercing.maxIntersectingPairs_lt`:
  `T(n, k, d) < (d - 1) / (2 d) n² + (2 k + d) / (2 d) n`.
* `TopComb.Piercing.maxIntersectingPairs_isOpenBox_one`,
  `TopComb.Piercing.maxIntersectingPairs_isClosedBox_one`: `T(n, k, 1) = (k - 1) n - C(k, 2)`.
* `TopComb.Piercing.exists_le_ncard_of_box`: `((d - 1) / (2 d) + ε) n²` intersecting pairs give a
  point in at least `d n ε - d / 2 + 1` of the boxes.
* `TopComb.Piercing.exists_pos_forall_box`: **the fractional Helly theorem for boxes**: for
  `1 - 1 / d < α ≤ 1` there is `β > 0` such that `α C(n, 2)` intersecting pairs give a point in at
  least `β n` of the boxes.
* `TopComb.Piercing.exists_one_sub_mul_sqrt_mul_le_ncard_of_box`: the bound `(1 - d √(1 - α)) n`.
* `TopComb.Piercing.exists_isOpenBox_forall_ncard_le`,
  `TopComb.Piercing.exists_isClosedBox_forall_ncard_le`: for `α ≤ 1 - 1 / d` and every `n` there are
  `n` boxes with at least `α C(n, 2)` intersecting pairs and without a point in more than `d` boxes.
* `TopComb.Piercing.exists_hasFractionalHelly_isOpenBox_iff`,
  `TopComb.Piercing.exists_hasFractionalHelly_isClosedBox_iff`: open boxes and closed boxes have the
  fractional Helly property for pairs with parameter `α` and some `β > 0` if and only if
  `α > 1 - 1 / d`.

## References

* I. Bárány, F. Fodor, A. Martínez-Pérez, L. Montejano, D. Oliveros, A. Pór, *A fractional Helly
  theorem for boxes*, Comput. Geom. 48 (2015), 221–224, arXiv:1410.0467.
-/

@[expose] public section

open Finset

namespace TopComb.Piercing

/-! ### The largest number of intersecting pairs -/

/-- The largest number of intersecting pairs in a family of `n` members of `𝓒`, possibly with
repetitions, such that no `k + 1` members of the family have a common point. If `𝓒` consists of the
open or of the closed boxes in `ℝ^d`, this is the number `T(n, k, d)` of arXiv:1410.0467. -/
noncomputable def maxIntersectingPairs {Y : Type*} (𝓒 : Set (Set Y)) (n k : ℕ) : ℕ :=
  sSup {m | ∃ F : Fin n → Set Y, (∀ v, F v ∈ 𝓒) ∧
    (∀ s : Finset (Fin n), #s = k + 1 → ¬(⋂ v ∈ s, F v).Nonempty) ∧
    (intersectionGraph F).edgeSet.ncard = m}

section General

variable {Y : Type*} {𝓒 : Set (Set Y)} {n k : ℕ}

/-- An upper bound for all families is an upper bound for `maxIntersectingPairs`. -/
theorem maxIntersectingPairs_le {m : ℕ}
    (h : ∀ F : Fin n → Set Y, (∀ v, F v ∈ 𝓒) → (∀ x, {v | x ∈ F v}.ncard ≤ k) →
      (intersectionGraph F).edgeSet.ncard ≤ m) : maxIntersectingPairs 𝓒 n k ≤ m := by
  refine csSup_le' ?_
  rintro _ ⟨F, hF, hk, rfl⟩
  exact h F hF (forall_card_eq_not_nonempty_iff.1 hk)

/-- The number of intersecting pairs of a family is at most `maxIntersectingPairs`. -/
theorem le_maxIntersectingPairs {F : Fin n → Set Y} (hF : ∀ v, F v ∈ 𝓒)
    (hk : ∀ x, {v | x ∈ F v}.ncard ≤ k) :
    (intersectionGraph F).edgeSet.ncard ≤ maxIntersectingPairs 𝓒 n k := by
  refine le_csSup ⟨Nat.card (Sym2 (Fin n)), ?_⟩ ⟨F, hF, forall_card_eq_not_nonempty_iff.2 hk, rfl⟩
  rintro _ ⟨F, -, -, rfl⟩
  exact Set.ncard_le_card _

/-- If there is a family of `n` members of `𝓒` without `k + 1` members with a common point, the
number `maxIntersectingPairs 𝓒 n k` is attained. -/
theorem exists_ncard_eq_maxIntersectingPairs
    (h : ∃ F : Fin n → Set Y, (∀ v, F v ∈ 𝓒) ∧ ∀ x, {v | x ∈ F v}.ncard ≤ k) :
    ∃ F : Fin n → Set Y, (∀ v, F v ∈ 𝓒) ∧ (∀ x, {v | x ∈ F v}.ncard ≤ k) ∧
      (intersectionGraph F).edgeSet.ncard = maxIntersectingPairs 𝓒 n k := by
  obtain ⟨F, hF, hk⟩ := h
  have hmem := Nat.sSup_mem (s := {m | ∃ F : Fin n → Set Y, (∀ v, F v ∈ 𝓒) ∧
      (∀ s : Finset (Fin n), #s = k + 1 → ¬(⋂ v ∈ s, F v).Nonempty) ∧
      (intersectionGraph F).edgeSet.ncard = m})
    ⟨_, F, hF, forall_card_eq_not_nonempty_iff.2 hk, rfl⟩ ⟨Nat.card (Sym2 (Fin n)), by
      rintro _ ⟨F, -, -, rfl⟩
      exact Set.ncard_le_card _⟩
  obtain ⟨F', hF', hk', h'⟩ := hmem
  exact ⟨F', hF', forall_card_eq_not_nonempty_iff.1 hk', h'⟩

end General

variable {n d k : ℕ}

theorem isIntervalProduct_of_box {B : Set (Fin d → ℝ)} (h : IsOpenBox B ∨ IsClosedBox B) :
    IsIntervalProduct B :=
  h.elim IsOpenBox.isIntervalProduct IsClosedBox.isIntervalProduct

theorem nonempty_of_box {B : Set (Fin d → ℝ)} (h : IsOpenBox B ∨ IsClosedBox B) : B.Nonempty :=
  h.elim IsOpenBox.nonempty IsClosedBox.nonempty

/-- **A Turán type bound for boxes with a smaller linear term**: for `n ≥ 0` and `k, d ≥ 1` the
largest number of intersecting pairs in a family of `n` products of `d` intervals without `k + 1`
members with a common point is at most `(d - 1) / (2 d) n² + (2 k + d - 3) / (2 d) n`. -/
theorem maxIntersectingPairs_le_of_isIntervalProduct {𝓒 : Set (Set (Fin d → ℝ))}
    (h𝓒 : ∀ B ∈ 𝓒, IsIntervalProduct B) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    (maxIntersectingPairs 𝓒 n k : ℝ) ≤
      (d - 1) / (2 * d) * n ^ 2 + (2 * k + d - 3) / (2 * d) * n := by
  have : NeZero d := ⟨by omega⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℝ) ≤ (d - 1) / (2 * d) * n ^ 2 + (2 * k + d - 3) / (2 * d) * n := by
    have h1 : (0 : ℝ) ≤ (d - 1) / (2 * d) := div_nonneg (by linarith) (by linarith)
    have h2 : (0 : ℝ) ≤ (2 * k + d - 3) / (2 * d) := div_nonneg (by linarith) (by linarith)
    positivity
  rw [← Nat.le_floor_iff h0]
  refine maxIntersectingPairs_le fun F hF hF' => Nat.le_floor ?_
  simpa using ncard_edgeSet_le_of_forall_ncard_le (fun v => h𝓒 _ (hF v)) hk hF'

/-- **A Turán type bound for boxes**: `T(n, k, d) < (d - 1) / (2 d) n² + (2 k + d) / (2 d) n`. This
is Theorem 1 of arXiv:1410.0467, there for `n ≥ k ≥ d`. The set `𝓒` may consist of the open boxes,
of the closed boxes, or of arbitrary products of `d` intervals. -/
theorem maxIntersectingPairs_lt {𝓒 : Set (Set (Fin d → ℝ))} (h𝓒 : ∀ B ∈ 𝓒, IsIntervalProduct B)
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (maxIntersectingPairs 𝓒 n k : ℝ) <
      (d - 1) / (2 * d) * n ^ 2 + (2 * k + d) / (2 * d) * n := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (maxIntersectingPairs_le_of_isIntervalProduct h𝓒 hd hk).trans_lt ?_
  gcongr
  linarith

/-- The bound `T(n, k, d) < (d - 1) / (2 d) n² + (2 k + d) / (2 d) n` for open boxes. This is
Theorem 1 of arXiv:1410.0467. -/
theorem maxIntersectingPairs_isOpenBox_lt (hd : 1 ≤ d) (hdk : d ≤ k) (hkn : k ≤ n) :
    (maxIntersectingPairs {B : Set (Fin d → ℝ) | IsOpenBox B} n k : ℝ) <
      (d - 1) / (2 * d) * n ^ 2 + (2 * k + d) / (2 * d) * n :=
  maxIntersectingPairs_lt (fun _ hB => hB.isIntervalProduct) hd (hd.trans hdk)
    (hd.trans (hdk.trans hkn))

/-- The bound `T(n, k, d) < (d - 1) / (2 d) n² + (2 k + d) / (2 d) n` for closed boxes. This is
Theorem 1 of arXiv:1410.0467. -/
theorem maxIntersectingPairs_isClosedBox_lt (hd : 1 ≤ d) (hdk : d ≤ k) (hkn : k ≤ n) :
    (maxIntersectingPairs {B : Set (Fin d → ℝ) | IsClosedBox B} n k : ℝ) <
      (d - 1) / (2 * d) * n ^ 2 + (2 * k + d) / (2 * d) * n :=
  maxIntersectingPairs_lt (fun _ hB => hB.isIntervalProduct) hd (hd.trans hdk)
    (hd.trans (hdk.trans hkn))

private theorem maxIntersectingPairs_one_eq {𝓒 : Set (Set (Fin 1 → ℝ))}
    (h𝓒 : ∀ B ∈ 𝓒, IsIntervalProduct B) (hk : 1 ≤ k) (hkn : k ≤ n)
    (h : ∃ F : Fin n → Set (Fin 1 → ℝ), (∀ v, F v ∈ 𝓒) ∧ (∀ x, {v | x ∈ F v}.ncard ≤ k) ∧
      (intersectionGraph F).edgeSet.ncard + k.choose 2 = (k - 1) * n) :
    (maxIntersectingPairs 𝓒 n k : ℤ) = (k - 1) * n - k.choose 2 := by
  obtain ⟨F, hF, hFk, hFe⟩ := h
  have h1 := le_maxIntersectingPairs hF hFk
  have h2 : maxIntersectingPairs 𝓒 n k ≤ (k - 1) * n - k.choose 2 :=
    maxIntersectingPairs_le fun F' hF' hF'k => by
      have := ncard_edgeSet_add_choose_two_le (Fintype.card_fin 1) (fun v => h𝓒 _ (hF' v)) hk
        (by simpa using hkn) hF'k
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
      omega
  have h3 : maxIntersectingPairs 𝓒 n k + k.choose 2 = (k - 1) * n := by omega
  have h4 : ((maxIntersectingPairs 𝓒 n k + k.choose 2 : ℕ) : ℤ) = ((k - 1) * n : ℕ) := by rw [h3]
  push_cast [Nat.cast_sub hk] at h4
  linarith

/-- **The largest number of intersecting pairs of open intervals**:
`T(n, k, 1) = (k - 1) n - C(k, 2)` for `1 ≤ k ≤ n`. This is Proposition 1 of arXiv:1410.0467. -/
theorem maxIntersectingPairs_isOpenBox_one (hk : 1 ≤ k) (hkn : k ≤ n) :
    (maxIntersectingPairs {B : Set (Fin 1 → ℝ) | IsOpenBox B} n k : ℤ) =
      (k - 1) * n - k.choose 2 := by
  obtain ⟨F, -, hF, -, hFk, hFe⟩ := exists_isOpenBox_card_edgeSet_eq hk hkn
  exact maxIntersectingPairs_one_eq (fun _ hB => hB.isIntervalProduct) hk hkn ⟨F, hF, hFk, hFe⟩

/-- **The largest number of intersecting pairs of closed intervals**:
`T(n, k, 1) = (k - 1) n - C(k, 2)` for `1 ≤ k ≤ n`. This is Proposition 1 of arXiv:1410.0467. -/
theorem maxIntersectingPairs_isClosedBox_one (hk : 1 ≤ k) (hkn : k ≤ n) :
    (maxIntersectingPairs {B : Set (Fin 1 → ℝ) | IsClosedBox B} n k : ℤ) =
      (k - 1) * n - k.choose 2 := by
  obtain ⟨F, -, hF, -, hFk, hFe⟩ := exists_isClosedBox_card_edgeSet_eq hk hkn
  exact maxIntersectingPairs_one_eq (fun _ hB => hB.isIntervalProduct) hk hkn ⟨F, hF, hFk, hFe⟩

/-! ### Points of large depth -/

/-- If at least `((d - 1) / (2 d) + ε) n²` pairs of `n ≥ 1` open or closed boxes in `ℝ^d` intersect,
some point lies in at least `d n ε - d / 2 + 1` of the boxes. This is Corollary 1 of
arXiv:1410.0467, there without the condition `n ≥ 1`. -/
theorem exists_le_ncard_of_box (hd : 1 ≤ d) (hn : 1 ≤ n) {F : Fin n → Set (Fin d → ℝ)}
    (hF : ∀ v, IsOpenBox (F v) ∨ IsClosedBox (F v)) {ε : ℝ} (hε : 0 < ε)
    (h : ((d - 1) / (2 * d) + ε) * n ^ 2 ≤ ((intersectionGraph F).edgeSet.ncard : ℝ)) :
    ∃ x, d * n * ε - d / 2 + 1 ≤ ({v | x ∈ F v}.ncard : ℝ) := by
  have : NeZero d := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  simpa using exists_le_ncard_of_mul_sq_le (fun v => isIntervalProduct_of_box (hF v)) hε
    (by simpa using h)

/-- **The fractional Helly theorem for boxes with an explicit constant.** Let `1 - 1 / d < α ≤ 1`.
If at least `α C(n, 2)` pairs of `n` open or closed boxes in `ℝ^d` intersect, some point lies in at
least `(α - (1 - 1 / d)) / 2 · n` of the boxes. -/
theorem exists_mul_le_ncard_of_box (hd : 1 ≤ d) {α : ℝ} (hα : α ∈ Set.Ioc (1 - 1 / d : ℝ) 1)
    {F : Fin n → Set (Fin d → ℝ)} (hF : ∀ v, IsOpenBox (F v) ∨ IsClosedBox (F v))
    (h : α * n.choose 2 ≤ ((intersectionGraph F).edgeSet.ncard : ℝ)) :
    ∃ x, (α - (1 - 1 / d)) / 2 * n ≤ ({v | x ∈ F v}.ncard : ℝ) := by
  have : NeZero d := ⟨by omega⟩
  simpa using exists_mul_le_ncard_of_mul_choose_two_le (fun v => isIntervalProduct_of_box (hF v))
    (fun v => nonempty_of_box (hF v)) (by simpa using hα.1) hα.2 (by simpa using h)

/-- **The fractional Helly theorem for boxes.** For every `α` with `1 - 1 / d < α ≤ 1` there is
`β > 0` such that in every family of `n` open or closed boxes in `ℝ^d` with at least `α C(n, 2)`
intersecting pairs some point lies in at least `β n` of the boxes. This is the main theorem of
arXiv:1410.0467. -/
theorem exists_pos_forall_box (hd : 1 ≤ d) {α : ℝ} (hα : α ∈ Set.Ioc (1 - 1 / d : ℝ) 1) :
    ∃ β : ℝ, 0 < β ∧ ∀ (n : ℕ) (F : Fin n → Set (Fin d → ℝ)),
      (∀ v, IsOpenBox (F v) ∨ IsClosedBox (F v)) →
      α * n.choose 2 ≤ ((intersectionGraph F).edgeSet.ncard : ℝ) →
      ∃ x, β * n ≤ ({v | x ∈ F v}.ncard : ℝ) :=
  ⟨(α - (1 - 1 / d)) / 2, by linarith [hα.1], fun _ _ hF h => exists_mul_le_ncard_of_box hd hα hF h⟩

/-- **Many intersecting pairs of boxes and depth close to `n`.** If at least `α C(n, 2)` pairs of
`n` open or closed boxes in `ℝ^d` intersect, some point lies in at least `(1 - d √(1 - α)) n` of the
boxes. This is Theorem 2 of arXiv:1410.0467, there for `1 - 1 / d² < α ≤ 1`; for smaller `α` the
bound is not positive. -/
theorem exists_one_sub_mul_sqrt_mul_le_ncard_of_box {α : ℝ} (hα : α ≤ 1)
    {F : Fin n → Set (Fin d → ℝ)} (hF : ∀ v, IsOpenBox (F v) ∨ IsClosedBox (F v))
    (h : α * n.choose 2 ≤ ((intersectionGraph F).edgeSet.ncard : ℝ)) :
    ∃ x, (1 - d * √(1 - α)) * n ≤ ({v | x ∈ F v}.ncard : ℝ) := by
  simpa using exists_one_sub_mul_sqrt_mul_le_ncard (fun v => isIntervalProduct_of_box (hF v))
    (fun v => nonempty_of_box (hF v)) hα (by simpa using h)

/-! ### The threshold `1 - 1 / d` -/

/-- **The threshold `1 - 1 / d` is best possible, for open boxes**: for `α ≤ 1 - 1 / d` and every
`n` there are `n` different open boxes in `ℝ^d` with at least `α C(n, 2)` intersecting pairs such
that no point lies in more than `d` of them. The intersection graph is the Turán graph `T(n, d)`.
This is the statement on Example 1 in the abstract of arXiv:1410.0467. -/
theorem exists_isOpenBox_forall_ncard_le (hd : 1 ≤ d) {α : ℝ} (hα : α ≤ 1 - 1 / d) (n : ℕ) :
    ∃ F : Fin n → Set (Fin d → ℝ), (∀ v, IsOpenBox (F v)) ∧ Function.Injective F ∧
      α * n.choose 2 ≤ ((intersectionGraph F).edgeSet.ncard : ℝ) ∧
      ∀ x, {v | x ∈ F v}.ncard ≤ d := by
  obtain ⟨F, hF, hinj, hG, hk⟩ := exists_isOpenBox_intersectionGraph_eq_turanGraph n hd
  refine ⟨F, hF, hinj, ?_, hk⟩
  rw [hG, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  exact (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _)).trans
    (one_sub_one_div_mul_choose_two_le_turanNumber n hd)

/-- **The threshold `1 - 1 / d` is best possible, for closed boxes**: for `α ≤ 1 - 1 / d` and every
`n` there are `n` different closed boxes in `ℝ^d` with at least `α C(n, 2)` intersecting pairs such
that no point lies in more than `d` of them. The intersection graph is the Turán graph `T(n, d)`.
This is the statement on Example 1 in the abstract of arXiv:1410.0467. -/
theorem exists_isClosedBox_forall_ncard_le (hd : 1 ≤ d) {α : ℝ} (hα : α ≤ 1 - 1 / d) (n : ℕ) :
    ∃ F : Fin n → Set (Fin d → ℝ), (∀ v, IsClosedBox (F v)) ∧ Function.Injective F ∧
      α * n.choose 2 ≤ ((intersectionGraph F).edgeSet.ncard : ℝ) ∧
      ∀ x, {v | x ∈ F v}.ncard ≤ d := by
  obtain ⟨F, hF, hinj, hG, hk⟩ := exists_isClosedBox_intersectionGraph_eq_turanGraph n hd
  refine ⟨F, hF, hinj, ?_, hk⟩
  rw [hG, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  exact (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _)).trans
    (one_sub_one_div_mul_choose_two_le_turanNumber n hd)

private theorem hasFractionalHelly_iff_of_examples (hd : 1 ≤ d) {𝓒 : Set (Set (Fin d → ℝ))}
    (h𝓒 : ∀ B ∈ 𝓒, IsIntervalProduct B)
    (hex : ∀ α : ℝ, α ≤ 1 - 1 / d → ∀ n : ℕ, ∃ F : Fin n → Set (Fin d → ℝ), (∀ v, F v ∈ 𝓒) ∧
      α * n.choose 2 ≤ ((intersectionGraph F).edgeSet.ncard : ℝ) ∧
      ∀ x, {v | x ∈ F v}.ncard ≤ d) {α : ℝ} :
    (∃ β : ℝ, 0 < β ∧ HasFractionalHelly 𝓒 2 α β) ↔ 1 - 1 / d < α := by
  have : NeZero d := ⟨by omega⟩
  constructor
  · rintro ⟨β, hβ, h⟩
    by_contra! hα
    obtain ⟨N, hN⟩ := exists_nat_gt (d / β)
    obtain ⟨F, hF, hFe, hFk⟩ := hex α hα (max N 2)
    rw [ncard_edgeSet_intersectionGraph] at hFe
    obtain ⟨x, hx⟩ := h F hF (le_max_right _ _) hFe
    have h1 : (d : ℝ) < β * (max N 2 : ℕ) := by
      rw [div_lt_iff₀ hβ] at hN
      have h2 : (N : ℝ) ≤ (max N 2 : ℕ) := by exact_mod_cast le_max_left _ _
      nlinarith
    have h3 : ({v | x ∈ F v}.ncard : ℝ) ≤ d := by exact_mod_cast hFk x
    linarith
  · intro hα
    have hd' : 0 < 1 / (d : ℝ) := by positivity
    have h1 : 1 - 1 / (d : ℝ) < min α 1 := lt_min hα (by linarith)
    refine ⟨(min α 1 - (1 - 1 / d)) / 2, by linarith, ?_⟩
    have h2 := hasFractionalHelly_isIntervalProduct (X := fun _ : Fin d => ℝ) (α := min α 1)
      (by simpa using h1) (min_le_right _ _)
    rw [Fintype.card_fin] at h2
    exact h2.mono h𝓒 (min_le_left _ _) le_rfl

/-- **The fractional Helly property of open boxes for pairs**: for `d ≥ 1`, some `β > 0` belongs to
`α` if and only if `α > 1 - 1 / d`. This combines the main theorem and Example 1 of
arXiv:1410.0467. -/
theorem exists_hasFractionalHelly_isOpenBox_iff (hd : 1 ≤ d) {α : ℝ} :
    (∃ β : ℝ, 0 < β ∧ HasFractionalHelly {B : Set (Fin d → ℝ) | IsOpenBox B} 2 α β) ↔
      1 - 1 / d < α :=
  hasFractionalHelly_iff_of_examples hd (fun _ => IsOpenBox.isIntervalProduct) fun _ hα n => by
    obtain ⟨F, hF, -, h⟩ := exists_isOpenBox_forall_ncard_le hd hα n
    exact ⟨F, hF, h⟩

/-- **The fractional Helly property of closed boxes for pairs**: for `d ≥ 1`, some `β > 0` belongs
to `α` if and only if `α > 1 - 1 / d`. This combines the main theorem and Example 1 of
arXiv:1410.0467. -/
theorem exists_hasFractionalHelly_isClosedBox_iff (hd : 1 ≤ d) {α : ℝ} :
    (∃ β : ℝ, 0 < β ∧ HasFractionalHelly {B : Set (Fin d → ℝ) | IsClosedBox B} 2 α β) ↔
      1 - 1 / d < α :=
  hasFractionalHelly_iff_of_examples hd (fun _ => IsClosedBox.isIntervalProduct) fun _ hα n => by
    obtain ⟨F, hF, -, h⟩ := exists_isClosedBox_forall_ncard_le hd hα n
    exact ⟨F, hF, h⟩

end TopComb.Piercing
