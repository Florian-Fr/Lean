module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Extremal sets for enclosing balls with center in the set, for the maximum norm

S. V. Berdyshev, *The relative Jung constant in the space `ℓ_∞ⁿ`*, Tr. Inst. Mat. Mekh.
(Ekaterinburg) 5 (1998), 97–103, second part of the Theorem.

Let `n ≥ 3`, and let `M` be a closed convex set in `ℓ_∞ⁿ` that contains `0` and lies in the unit
ball, such that no ball with center in `M` and radius less than one contains `M`. By
`TopComb.exists_mem_closure_convexHull_forall_dist_le` the diameter of `M` is at least `n/(n-1)`.
It is equal to `n/(n-1)` if and only if there are signs `ε` for which `M` lies between two
simplices:
* the simplex with the `n` vertices `y_k` (`TopComb.JungExtremal.vertex`), where `y_k` has the
  coordinate `ε_k` at the place `k` and `-ε_j/(n-1)` at all other places `j`,
* the simplex with these vertices and the vertex `y = (-ε_j/(n-1))_j`
  (`TopComb.JungExtremal.apex`).

## Main results

* `TopComb.diam_eq_iff_exists_simplices`: this description.
* `TopComb.JungExtremal.mem_convexHull_insert_iff`: the inequalities of the larger simplex.
* `TopComb.JungExtremal.diam_eq`, `TopComb.JungExtremal.exists_one_le_dist`: for `n ≥ 2` every
  convex set between the two simplices has diameter `n/(n-1)`, and the smallest ball with center in
  the set that contains it has radius one.
-/

@[expose] public section

open Finset Metric Bornology Filter Topology

namespace TopComb

namespace JungExtremal

variable {ι : Type*} [Fintype ι]

/-- The point `y` with the coordinates `-ε j/(n - 1)`. -/
noncomputable def apex (ε : ι → ℝ) : ι → ℝ := fun j ↦ -ε j / (Fintype.card ι - 1)

/-- The point `y_k` with the coordinate `ε k` at the place `k` and the coordinates `-ε j/(n - 1)` at
the other places `j`. -/
noncomputable def vertex [DecidableEq ι] (ε : ι → ℝ) (k : ι) : ι → ℝ :=
  fun j ↦ if j = k then ε j else -ε j / (Fintype.card ι - 1)

omit [Fintype ι] in
theorem sign_mul_self {ε : ι → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) (i : ι) : ε i * ε i = 1 := by
  rcases hε i with h | h <;> simp [h]

omit [Fintype ι] in
theorem abs_sign_mul {ε : ι → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) (i : ι) (t : ℝ) :
    |ε i * t| = |t| := by
  rcases hε i with h | h <;> simp [h]

theorem sign_mul_apex {ε : ι → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) (j : ι) :
    ε j * apex ε j = -(1 / (Fintype.card ι - 1)) := by
  rw [apex, mul_div_assoc', mul_neg, sign_mul_self hε, neg_div]

variable [DecidableEq ι]

theorem sign_mul_vertex {ε : ι → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) (k j : ι) :
    ε j * vertex ε k j = if j = k then 1 else -(1 / ((Fintype.card ι : ℝ) - 1)) := by
  unfold vertex
  split_ifs
  · exact sign_mul_self hε j
  · rw [mul_div_assoc', mul_neg, sign_mul_self hε, neg_div]

theorem sum_sign_mul_vertex (hn : 2 ≤ Fintype.card ι) {ε : ι → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (k : ι) : ∑ j, ε j * vertex ε k j = 0 := by
  have hn' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have h (j) : ε j * vertex ε k j = -(1 / ((Fintype.card ι : ℝ) - 1)) +
      if j = k then 1 + 1 / ((Fintype.card ι : ℝ) - 1) else 0 := by
    rw [sign_mul_vertex hε]
    split_ifs <;> ring
  simp only [h, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq', mem_univ,
    ↓reduceIte]
  field_simp [show (Fintype.card ι : ℝ) - 1 ≠ 0 by linarith]
  ring

/-- **The larger simplex as an intersection of half-spaces**: the convex hull of `y` and the `n`
points `y_k` consists of the points `x` with `ε j x j ≥ -1/(n - 1)` for all `j` and
`∑ ε j x j ≤ 0`. -/
theorem mem_convexHull_insert_iff (hn : 2 ≤ Fintype.card ι) {ε : ι → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) {x : ι → ℝ} :
    x ∈ convexHull ℝ (insert (apex ε) (Set.range (vertex ε))) ↔
      (∀ j, -(1 / ((Fintype.card ι : ℝ) - 1)) ≤ ε j * x j) ∧ ∑ j, ε j * x j ≤ 0 := by
  have hn' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < Fintype.card ι - 1 := by linarith
  constructor
  · intro hx
    have hconv : Convex ℝ {x : ι → ℝ | (∀ j, -(1 / ((Fintype.card ι : ℝ) - 1)) ≤ ε j * x j) ∧
        ∑ j, ε j * x j ≤ 0} := by
      intro x hx y hy s t hs ht hst
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      refine ⟨fun j ↦ ?_, ?_⟩
      · have h : (s + t) * (1 / ((Fintype.card ι : ℝ) - 1)) = 1 / ((Fintype.card ι : ℝ) - 1) := by
          rw [hst, one_mul]
        linarith [mul_le_mul_of_nonneg_left (hx.1 j) hs, mul_le_mul_of_nonneg_left (hy.1 j) ht]
      · have : ∑ j, ε j * (s * x j + t * y j) =
            s * ∑ j, ε j * x j + t * ∑ j, ε j * y j := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun j _ ↦ by ring
        rw [this]
        nlinarith [mul_nonneg hs (neg_nonneg.2 hx.2), mul_nonneg ht (neg_nonneg.2 hy.2)]
    refine convexHull_min ?_ hconv hx
    rintro _ (rfl | ⟨k, rfl⟩)
    · simp only [Set.mem_ofPred_eq, sign_mul_apex hε, le_refl, implies_true, true_and]
      exact sum_nonpos fun j _ ↦ neg_nonpos.2 (one_div_nonneg.2 hn1.le)
    · refine ⟨fun j ↦ ?_, (sum_sign_mul_vertex hn hε k).le⟩
      rw [sign_mul_vertex hε]
      split_ifs
      · linarith [one_div_nonneg.2 hn1.le]
      · exact le_rfl
  · rintro ⟨h1, h2⟩
    set n : ℝ := (Fintype.card ι : ℝ)
    -- the barycentric coordinates
    let t : ι → ℝ := fun k ↦ (ε k * x k + 1 / (n - 1)) * ((n - 1) / n)
    have ht (k) : 0 ≤ t k := mul_nonneg (by linarith [h1 k]) (by positivity)
    have hsum : ∑ k, t k = 1 + (∑ j, ε j * x j) * ((n - 1) / n) := by
      simp only [t]
      rw [← sum_mul, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      change (_ + n * _) * _ = _
      field_simp
      ring
    have hsum1 : ∑ k, t k ≤ 1 := by
      rw [hsum]
      nlinarith [mul_nonneg (neg_nonneg.2 h2) (show 0 ≤ (n - 1) / n by positivity)]
    have hx : x = ∑ o : Option ι, (o.elim (1 - ∑ k, t k) t : ℝ) •
        (o.elim (apex ε) (vertex ε) : ι → ℝ) := by
      ext j
      rw [Fintype.sum_option, Pi.add_apply, Finset.sum_apply]
      simp only [Option.elim_none, Option.elim_some, Pi.smul_apply, smul_eq_mul]
      have h3 (k) : t k * vertex ε k j = t k * apex ε j +
          if j = k then t j * (ε j - apex ε j) else 0 := by
        unfold vertex apex
        split_ifs with h
        · subst h
          ring
        · ring
      simp only [h3, sum_add_distrib, ← sum_mul, sum_ite_eq, mem_univ, ↓reduceIte]
      have h4 : t j * (ε j - apex ε j) = x j - apex ε j := by
        change (ε j * x j + 1 / (n - 1)) * ((n - 1) / n) * (ε j - -ε j / (n - 1)) =
          x j - -ε j / (n - 1)
        have h5 : (n - 1) / n * (ε j - -ε j / (n - 1)) = ε j := by
          field_simp
          ring
        rw [mul_assoc, h5]
        linear_combination x j * sign_mul_self hε j
      rw [h4]
      ring
    rw [hx]
    refine (convex_convexHull ℝ _).sum_mem (fun o _ ↦ ?_) ?_ fun o _ ↦ ?_
    · cases o with
      | none => exact sub_nonneg.2 hsum1
      | some k => exact ht k
    · rw [Fintype.sum_option]
      simp
    · refine subset_convexHull ℝ _ ?_
      cases o with
      | none => exact Set.mem_insert _ _
      | some k => exact Set.mem_insert_of_mem _ ⟨k, rfl⟩

section Between

variable {M : Set (ι → ℝ)} {ε : ι → ℝ}

/-- The point `0` belongs to every convex set that contains the points `y_k`. -/
theorem zero_mem (hn : 2 ≤ Fintype.card ι) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (h1 : convexHull ℝ (Set.range (vertex ε)) ⊆ M) : (0 : ι → ℝ) ∈ M := by
  have hn' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  refine h1 ?_
  have h : (0 : ι → ℝ) = ∑ k, (1 / (Fintype.card ι : ℝ)) • vertex ε k := by
    ext j
    have h2 : ε j * ∑ k, vertex ε k j = 0 := by
      rw [mul_sum, ← sum_sign_mul_vertex hn hε j]
      exact sum_congr rfl fun k _ ↦ by simp only [sign_mul_vertex hε, eq_comm]
    have h3 : ∑ k, vertex ε k j = 0 := by
      rcases hε j with h | h <;> simpa [h] using h2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← mul_sum, h3, mul_zero, Pi.zero_apply]
  rw [h]
  refine (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ by positivity) ?_ fun k _ ↦
    subset_convexHull ℝ _ ⟨k, rfl⟩
  rw [sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- The coordinates of the points of the larger simplex, up to signs. -/
theorem sign_mul_mem_Icc (hn : 2 ≤ Fintype.card ι) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (h2 : M ⊆ convexHull ℝ (insert (apex ε) (Set.range (vertex ε)))) {x : ι → ℝ} (hx : x ∈ M)
    (j : ι) : ε j * x j ∈ Set.Icc (-(1 / ((Fintype.card ι : ℝ) - 1))) 1 := by
  have hn' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  obtain ⟨h3, h4⟩ := (mem_convexHull_insert_iff hn hε).1 (h2 hx)
  refine ⟨h3 j, ?_⟩
  have h5 : ∑ i ∈ univ.erase j, -(1 / ((Fintype.card ι : ℝ) - 1)) ≤
      ∑ i ∈ univ.erase j, ε i * x i := sum_le_sum fun i _ ↦ h3 i
  rw [sum_const, card_erase_of_mem (mem_univ j), card_univ, nsmul_eq_mul,
    Nat.cast_sub (by omega), Nat.cast_one, mul_neg, mul_one_div_cancel (by linarith)] at h5
  rw [← add_sum_erase _ _ (mem_univ j)] at h4
  linarith

/-- A set between the two simplices lies in the unit ball. -/
theorem norm_le_one (hn : 2 ≤ Fintype.card ι) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (h2 : M ⊆ convexHull ℝ (insert (apex ε) (Set.range (vertex ε)))) {x : ι → ℝ} (hx : x ∈ M) :
    ‖x‖ ≤ 1 := by
  have hn' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ ?_
  have h := sign_mul_mem_Icc hn hε h2 hx j
  rw [Real.norm_eq_abs, ← abs_sign_mul hε, abs_le]
  have : 1 / ((Fintype.card ι : ℝ) - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  exact ⟨by linarith [h.1], h.2⟩

/-- A ball with center in a set between the two simplices that contains the set has radius at least
one. -/
theorem exists_one_le_dist (hn : 2 ≤ Fintype.card ι) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (h1 : convexHull ℝ (Set.range (vertex ε)) ⊆ M)
    (h2 : M ⊆ convexHull ℝ (insert (apex ε) (Set.range (vertex ε)))) {q : ι → ℝ} (hq : q ∈ M) :
    ∃ x ∈ M, 1 ≤ dist x q := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨j, -, hj⟩ : ∃ j ∈ univ, ε j * q j ≤ 0 := exists_le_of_sum_le univ_nonempty
    (by simpa using ((mem_convexHull_insert_iff hn hε).1 (h2 hq)).2)
  refine ⟨vertex ε j, h1 (subset_convexHull ℝ _ ⟨j, rfl⟩), le_trans ?_ (dist_le_pi_dist _ _ j)⟩
  rw [Real.dist_eq, ← abs_sign_mul hε j, mul_sub, sign_mul_vertex hε]
  simp only [↓reduceIte]
  exact le_trans (by linarith) (le_abs_self _)

/-- A set between the two simplices has diameter `n/(n - 1)`. -/
theorem diam_eq (hn : 2 ≤ Fintype.card ι) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (h1 : convexHull ℝ (Set.range (vertex ε)) ⊆ M)
    (h2 : M ⊆ convexHull ℝ (insert (apex ε) (Set.range (vertex ε)))) :
    diam M = Fintype.card ι / (Fintype.card ι - 1) := by
  have hn' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < Fintype.card ι - 1 := by linarith
  have hD : (Fintype.card ι : ℝ) / (Fintype.card ι - 1) = 1 + 1 / (Fintype.card ι - 1) := by
    field_simp
    ring
  have hle : ∀ x ∈ M, ∀ y ∈ M, dist x y ≤ Fintype.card ι / (Fintype.card ι - 1) := by
    intro x hx y hy
    refine (dist_pi_le_iff (by positivity)).2 fun j ↦ ?_
    have h3 := sign_mul_mem_Icc hn hε h2 hx j
    have h4 := sign_mul_mem_Icc hn hε h2 hy j
    rw [Real.dist_eq, ← abs_sign_mul hε j, mul_sub, abs_le, hD]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  refine le_antisymm (diam_le_of_forall_dist_le (by positivity) hle) ?_
  obtain ⟨j, k, hjk⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
  have hb : IsBounded M := isBounded_iff.2 ⟨_, fun x hx y hy ↦ hle x hx y hy⟩
  refine le_trans ?_ (dist_le_diam_of_mem hb (h1 (subset_convexHull ℝ _ ⟨j, rfl⟩))
    (h1 (subset_convexHull ℝ _ ⟨k, rfl⟩)))
  refine le_trans ?_ (dist_le_pi_dist _ _ j)
  rw [Real.dist_eq, ← abs_sign_mul hε j, mul_sub, sign_mul_vertex hε, sign_mul_vertex hε, hD]
  simp only [↓reduceIte, hjk, sub_neg_eq_add]
  exact le_abs_self _

end Between

omit [DecidableEq ι] in
/-- Moving the center: let the convex set `M` contain `0` and lie in the unit ball, and let `s ∈ M`.
For each place `i` suppose that the `i`-th coordinates of the points of `M` have absolute value at
most a number less than one, or that `ε i s i > 0` and `ε i x i ≥ -c` for the points `x` of `M`,
with some `c < 1`. Then `M` lies in a ball with center in `M` and radius less than one. -/
theorem exists_center {M : Set (ι → ℝ)} (hM : Convex ℝ M) (h0 : 0 ∈ M)
    (h1 : ∀ x ∈ M, ∀ i, |x i| ≤ 1) {ε : ι → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) {s : ι → ℝ}
    (hs : s ∈ M) (h : ∀ i, ∃ c < 1, (∀ x ∈ M, |x i| ≤ c) ∨
      (0 < ε i * s i ∧ ∀ x ∈ M, -c ≤ ε i * x i)) : ∃ q ∈ M, ∀ x ∈ M, dist x q < 1 := by
  have hev : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ M, |x i - δ * s i| < 1 := by
    intro i
    obtain ⟨c, hc, h⟩ := h i
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hc)] with δ hδ x hx
    have h2 : |δ * s i| ≤ δ := by
      rw [abs_mul, abs_of_pos hδ.1]
      exact mul_le_of_le_one_right hδ.1.le (h1 s hs i)
    rcases h with h | ⟨h3, h4⟩
    · calc _ ≤ |x i| + |δ * s i| := abs_sub _ _
        _ < 1 := by linarith [h x hx, hδ.2]
    · rw [← abs_sign_mul hε, mul_sub, abs_lt, show ε i * (δ * s i) = δ * (ε i * s i) by ring]
      have h5 : δ * (ε i * s i) ≤ δ := by
        refine mul_le_of_le_one_right hδ.1.le ((le_abs_self _).trans ?_)
        rw [abs_sign_mul hε]
        exact h1 s hs i
      have h6 : ε i * x i ≤ 1 := (le_abs_self _).trans (by rw [abs_sign_mul hε]; exact h1 x hx i)
      constructor <;> linarith [h4 x hx, hδ.2, mul_pos hδ.1 h3]
  obtain ⟨δ, hδ, hδ1⟩ := ((eventually_all.2 hev).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  refine ⟨δ • s, ?_, fun x hx ↦ (dist_pi_lt_iff zero_lt_one).2 fun i ↦ ?_⟩
  · simpa using hM h0 hs (sub_nonneg.2 hδ1.2.le) hδ1.1.le (by ring)
  · simpa [Real.dist_eq] using hδ i x hx

/-- The second half of the Theorem of S. V. Berdyshev (1998): an extremal set lies between two
simplices. -/
theorem exists_simplices (hn : 3 ≤ Fintype.card ι) {M : Set (ι → ℝ)} (hM : Convex ℝ M)
    (hMc : IsClosed M) (h0 : 0 ∈ M) (h1 : ∀ x ∈ M, ‖x‖ ≤ 1) (hr : ∀ q ∈ M, ∃ x ∈ M, 1 ≤ dist x q)
    (hd : ∀ x ∈ M, ∀ y ∈ M, dist x y ≤ Fintype.card ι / (Fintype.card ι - 1)) :
    ∃ ε : ι → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ convexHull ℝ (Set.range (vertex ε)) ⊆ M ∧
      M ⊆ convexHull ℝ (insert (apex ε) (Set.range (vertex ε))) := by
  have hn' : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  set c : ℝ := 1 / (n - 1) with hc
  have hnc : (n - 1) * c = 1 := mul_one_div_cancel (by linarith)
  have hc0 : 0 < c := one_div_pos.2 (by linarith)
  have hc1 : c < 1 := by
    rw [hc, div_lt_one (by linarith)]
    linarith
  have hD : n / (n - 1) = 1 + c := by
    rw [hc]
    field_simp [show n - 1 ≠ 0 by linarith]
    ring
  have hcoord : ∀ x ∈ M, ∀ i, |x i| ≤ 1 := fun x hx i ↦ (norm_le_pi_norm x i).trans (h1 x hx)
  have hcomp : IsCompact M := isCompact_of_isClosed_isBounded hMc
    (isBounded_iff_forall_norm_le.2 ⟨1, h1⟩)
  have hno {ε : ι → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) {s : ι → ℝ} (hs : s ∈ M)
      (h : ∀ i, ∃ c < 1, (∀ x ∈ M, |x i| ≤ c) ∨ (0 < ε i * s i ∧ ∀ x ∈ M, -c ≤ ε i * x i)) :
      False := by
    obtain ⟨q, hq, hlt⟩ := exists_center hM h0 hcoord hε hs h
    obtain ⟨x, hx, hle⟩ := hr q hq
    exact (hlt x hx).not_ge hle
  -- a point on a face of the cube bounds the coordinates of all points
  have hface {z : ι → ℝ} (hz : z ∈ M) {i : ι} (hzi : z i = 1 ∨ z i = -1) :
      ∀ x ∈ M, -c ≤ z i * x i := by
    intro x hx
    have h2 := (dist_le_pi_dist z x i).trans (hd z hz x hx)
    rw [Real.dist_eq, abs_le, hD] at h2
    rcases hzi with h | h <;> rw [h] at h2 ⊢ <;> linarith [h2.1, h2.2]
  -- the set `M` has points on all faces, up to signs
  have hall : ∀ i, ∃ z ∈ M, z i = 1 ∨ z i = -1 := by
    by_contra! hcon
    obtain ⟨i₀, hi₀⟩ := hcon
    have hz : ∀ i, ∃ z ∈ M, (z i = 1 ∨ z i = -1) ∨
        z = 0 ∧ ∀ x ∈ M, ¬(x i = 1 ∨ x i = -1) := by
      intro i
      by_cases h : ∃ z ∈ M, z i = 1 ∨ z i = -1
      · obtain ⟨z, hz, h⟩ := h
        exact ⟨z, hz, Or.inl h⟩
      · push Not at h
        exact ⟨0, h0, Or.inr ⟨rfl, fun x hx ↦ not_or.2 (h x hx)⟩⟩
    choose z hzM hz using hz
    have hz0 : z i₀ = 0 := by
      rcases hz i₀ with h | h
      · exact absurd h (not_or.2 (hi₀ _ (hzM i₀)))
      · exact h.1
    let ε : ι → ℝ := fun i ↦ if z i i = -1 then -1 else 1
    have hε (i) : ε i = 1 ∨ ε i = -1 := by
      simp only [ε]
      split_ifs <;> simp
    have hsM : ∑ i, (1 / n) • z i ∈ M := by
      refine hM.sum_mem (fun _ _ ↦ by positivity) ?_ fun i _ ↦ hzM i
      rw [sum_const, card_univ, nsmul_eq_mul, ← hndef]
      field_simp
    refine hno hε hsM fun i ↦ ?_
    by_cases h : z i i = 1 ∨ z i i = -1
    · have hεi : ε i = z i i := by
        rcases h with h | h <;> simp only [ε, h]
        · norm_num
        · simp
      have hge := hface (hzM i) h
      refine ⟨c, hc1, Or.inr ⟨?_, hεi ▸ hge⟩⟩
      have hii₀ : i ≠ i₀ := by
        rintro rfl
        exact (not_or.2 (hi₀ _ (hzM i))) h
      have h3 (j) : -c + (if j = i then 1 + c else 0) + (if j = i₀ then c else 0) ≤
          ε i * z j i := by
        rcases eq_or_ne j i with rfl | hj
        · rw [hεi, ite_eq_left rfl, ite_eq_right hii₀]
          rcases h with h | h <;> rw [h] <;> norm_num
        rcases eq_or_ne j i₀ with rfl | hj'
        · rw [hz0]
          simp [hj]
        · rw [ite_eq_right hj, ite_eq_right hj', hεi]
          linarith [hge _ (hzM j)]
      have h4 := sum_le_sum fun j (_ : j ∈ univ) ↦ h3 j
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq', mem_univ,
        ↓reduceIte, ← hndef] at h4
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← mul_sum]
      rw [mul_left_comm, mul_sum]
      refine mul_pos (by positivity) (lt_of_lt_of_le ?_ h4)
      linarith
    · obtain ⟨-, h⟩ := (hz i).resolve_left h
      obtain ⟨x, hx, hmax⟩ := hcomp.exists_isMaxOn ⟨0, h0⟩
        (f := fun x : ι → ℝ ↦ |x i|) (by fun_prop)
      refine ⟨|x i|, lt_of_le_of_ne (hcoord x hx i) fun h' ↦ h x hx ?_, Or.inl hmax⟩
      exact eq_or_eq_neg_of_abs_eq h'
  choose z hzM hz using hall
  let ε : ι → ℝ := fun i ↦ z i i
  have hge : ∀ x ∈ M, ∀ i, -c ≤ ε i * x i := fun x hx i ↦ hface (hzM i) (hz i) x hx
  -- the sum of the coordinates, up to signs, is not positive
  have hsum : ∀ x ∈ M, ∑ i, ε i * x i ≤ 0 := by
    intro x hx
    by_contra! hpos
    set w := ∑ i, ε i * x i with hw
    let μ : ι → ℝ := fun i ↦ (n - 1) / n * (w / n - ε i * x i + 1)
    have hμ (i) : 0 ≤ μ i := by
      have : ε i * x i ≤ 1 :=
        (le_abs_self _).trans (by rw [abs_sign_mul hz]; exact hcoord x hx i)
      have : 0 < w / n := by positivity
      exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
    have hμs : ∑ i, μ i = n - 1 := by
      simp only [μ]
      rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ← hw]
      simp only [sum_const, card_univ, nsmul_eq_mul, ← hndef]
      field_simp
      ring
    have hsM : ∑ o : Option ι, (o.elim (1 / n) fun i ↦ μ i / n : ℝ) •
        (o.elim x z : ι → ℝ) ∈ M := by
      refine hM.sum_mem (fun o _ ↦ ?_) ?_ fun o _ ↦ ?_
      · cases o with
        | none => simp only [Option.elim_none]; positivity
        | some i => exact div_nonneg (hμ i) (by linarith)
      · rw [Fintype.sum_option]
        simp only [Option.elim_none, Option.elim_some]
        simp only [div_eq_mul_inv]
        rw [← sum_mul, hμs]
        field_simp
        ring
      · cases o with
        | none => exact hx
        | some i => exact hzM i
    refine hno hz hsM fun i ↦ ⟨c, hc1, Or.inr ⟨?_, fun y hy ↦ hge y hy i⟩⟩
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    have h3 (j) : -c * μ j + (if j = i then (1 + c) * μ i else 0) ≤ μ j * (ε i * z j i) := by
      split_ifs with h
      · subst h
        rw [show ε j * z j j = 1 from sign_mul_self hz j]
        linarith
      · nlinarith [mul_le_mul_of_nonneg_left (hge _ (hzM j) i) (hμ j)]
    have h4 := sum_le_sum fun j (_ : j ∈ univ) ↦ h3 j
    rw [sum_add_distrib, ← mul_sum, hμs] at h4
    simp only [sum_ite_eq', mem_univ, ↓reduceIte] at h4
    have h5 : (1 + c) * μ i = w / n - ε i * x i + 1 := by
      simp only [μ]
      rw [← hD]
      field_simp [show n - 1 ≠ 0 by linarith]
    have h6 : z i i * (1 / n * x i + ∑ j, μ j / n * z j i) =
        1 / n * (ε i * x i + ∑ j, μ j * (ε i * z j i)) := by
      rw [mul_add, mul_add, mul_sum, mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun j _ ↦ by ring
    rw [h6]
    have : 0 < w / n := by positivity
    exact mul_pos (by positivity) (by nlinarith)
  -- the points on the faces are the vertices
  have hzv (i) : z i = vertex ε i := by
    have h3 : ∀ j, 0 ≤ ε j * z i j - ε j * vertex ε i j := by
      intro j
      rw [sign_mul_vertex hz]
      split_ifs with h
      · subst h
        rw [show ε j * z j j = 1 from sign_mul_self hz j, sub_self]
      · linarith [hge _ (hzM i) j]
    have h4 : ∑ j, (ε j * z i j - ε j * vertex ε i j) = 0 := by
      refine le_antisymm ?_ (sum_nonneg fun j _ ↦ h3 j)
      rw [sum_sub_distrib, sum_sign_mul_vertex (by omega) hz, sub_zero]
      exact hsum _ (hzM i)
    ext j
    have h5 := (sum_eq_zero_iff_of_nonneg fun j _ ↦ h3 j).1 h4 j (mem_univ j)
    have h6 : ε j ≠ 0 := by rcases hz j with h | h <;> simp [ε, h]
    exact mul_left_cancel₀ h6 (sub_eq_zero.1 h5)
  refine ⟨ε, hz, convexHull_min ?_ hM, fun x hx ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hzv i ▸ hzM i
  · exact (mem_convexHull_insert_iff (by omega) hz).2 ⟨hge x hx, hsum x hx⟩

end JungExtremal

open JungExtremal

/-- **The extremal sets for the relative Jung constant of `ℓ_∞ⁿ`** (S. V. Berdyshev, *The relative
Jung constant in the space `ℓ_∞ⁿ`*, 1998, second part of the Theorem). Let `n ≥ 3`, and let `M` be a
closed convex set in `ℓ_∞ⁿ` that contains `0`, lies in the closed unit ball, and lies in no ball
with center in `M` and a radius less than one. The diameter of `M` is `n/(n - 1)` if and only if
there are signs `ε` such that `M` contains the simplex with the vertices `y_k` and is contained in
the simplex with the vertices `y` and `y_k`. -/
theorem diam_eq_iff_exists_simplices {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hn : 3 ≤ Fintype.card ι) {M : Set (ι → ℝ)} (hM : Convex ℝ M) (hMc : IsClosed M) (h0 : 0 ∈ M)
    (h1 : ∀ x ∈ M, ‖x‖ ≤ 1) (hr : ∀ q ∈ M, ∃ x ∈ M, 1 ≤ dist x q) :
    diam M = Fintype.card ι / (Fintype.card ι - 1) ↔
      ∃ ε : ι → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ convexHull ℝ (Set.range (vertex ε)) ⊆ M ∧
        M ⊆ convexHull ℝ (insert (apex ε) (Set.range (vertex ε))) := by
  refine ⟨fun hd ↦ exists_simplices hn hM hMc h0 h1 hr fun x hx y hy ↦ hd ▸ dist_le_diam_of_mem
    (isBounded_iff_forall_norm_le.2 ⟨1, h1⟩) hx hy, ?_⟩
  rintro ⟨ε, hε, h2, h3⟩
  exact diam_eq (by omega) hε h2 h3

end TopComb
