module

public import Mathlib.LinearAlgebra.Lagrange
public import TopComb.GTheorem.SqueezedBall

/-!
# Facets of squeezed balls on the moment curve

Let `t_0 < t_1 < …` be real numbers, and let `F = ballFacet k 0 m` be the set of `2 k` of the
numbers `0, …, 2 k + r - 1` that belongs to a monomial `m` of degree at most `k` in `r` variables.
By the evenness condition of Gale the polynomial `∏_{v ∈ F} (T - t_v)` is nonnegative at all `t_v`,
so that `F` is a facet of the cyclic polytope of dimension `2 k` with the vertices
`0, …, 2 k + r - 1`.

* `TopComb.SimplicialPolytopes.eval_nodal_ballFacet_pos`: the polynomial is positive at `t_v` for
  the vertices `v ∉ F`.
* `TopComb.SimplicialPolytopes.exists_tail_eq`: monomials with given degrees in the last variables.
* `TopComb.SimplicialPolytopes.erase_ballFacet_cases`: the possible positions of the second facet
  that contains `F \ {x}`, for `x ∈ F`.
-/

@[expose] public section

open Finset Polynomial TopComb.GTheorem

namespace TopComb.SimplicialPolytopes

variable {r k : ℕ} {m : Fin r →₀ ℕ} {t : ℕ → ℝ}

/-- The sign of `∏_{v ∈ G} (t_x - t_v)`. -/
theorem neg_one_pow_mul_prod_pos (ht : StrictMono t) {G : Finset ℕ} {x : ℕ} (hx : x ∉ G) :
    0 < (-1) ^ (G.filter (x < ·)).card * ∏ v ∈ G, (t x - t v) := by
  induction G using Finset.induction_on with
  | empty => simp
  | insert a G ha ih =>
    rw [mem_insert, not_or] at hx
    have h1 := ih hx.2
    rw [prod_insert ha, filter_insert]
    rcases lt_or_gt_of_ne hx.1 with h2 | h2
    · rw [ite_eq_left h2, card_insert_of_notMem fun h => ha (mem_filter.mp h).1, pow_succ]
      have := mul_pos (sub_pos.mpr (ht h2)) h1
      linarith
    · rw [ite_eq_right h2.not_gt]
      have := mul_pos (sub_pos.mpr (ht h2)) h1
      linarith

theorem mem_ballFacet_iff {e x : ℕ} :
    x ∈ ballFacet k e m ↔ x < 2 * k + r + e ∧ x ∉ gapSet k m := by
  rw [ballFacet, mem_sdiff, mem_range]

theorem card_filter_ballFacet_add {x : ℕ} (hm : m.degree ≤ k) (hx : x < 2 * k + r) :
    ((ballFacet k 0 m).filter (x < ·)).card + ((gapSet k m).filter (x < ·)).card + x + 1 =
      2 * k + r := by
  have h1 : (ballFacet k 0 m).filter (x < ·) ∪ (gapSet k m).filter (x < ·) =
      Ico (x + 1) (2 * k + r) := by
    ext y
    rw [mem_union, mem_filter, mem_filter, mem_ballFacet_iff, mem_Ico, add_zero]
    constructor
    · rintro (h | h)
      · omega
      · exact ⟨h.2, mem_range.mp (gapSet_subset hm h.1)⟩
    · intro h
      by_cases h2 : y ∈ gapSet k m
      · exact .inr ⟨h2, by omega⟩
      · exact .inl ⟨⟨h.2, h2⟩, by omega⟩
  have h2 : Disjoint ((ballFacet k 0 m).filter (x < ·)) ((gapSet k m).filter (x < ·)) :=
    disjoint_left.mpr fun y hy hy' =>
      (mem_ballFacet_iff.mp (mem_filter.mp hy).1).2 (mem_filter.mp hy').1
  have h3 := card_union_of_disjoint h2
  rw [h1, Nat.card_Ico] at h3
  omega

/-- **Gale's evenness condition.** An even number of elements of the facet is larger than a vertex
that is not in the facet. -/
theorem even_card_filter_ballFacet {x : ℕ} (hm : m.degree ≤ k) (hx : x ∈ gapSet k m) :
    Even ((ballFacet k 0 m).filter (x < ·)).card := by
  have h1 := card_filter_ballFacet_add hm (mem_range.mp (gapSet_subset hm hx))
  have h2 := parity_gapSet hm hx
  have h3 := card_gapSet hm
  have h4 : gapSet k m = (gapSet k m).filter (· < x) ∪ ((gapSet k m).filter (x < ·) ∪ {x}) := by
    ext y
    rw [mem_union, mem_union, mem_filter, mem_filter, mem_singleton]
    constructor
    · intro h
      rcases lt_trichotomy y x with h5 | h5 | h5
      · exact .inl ⟨h, h5⟩
      · exact .inr (.inr h5)
      · exact .inr (.inl ⟨h, h5⟩)
    · rintro (h | h | rfl)
      · exact h.1
      · exact h.1
      · exact hx
  have h5 := congrArg card h4
  rw [card_union_of_disjoint, card_union_of_disjoint, card_singleton] at h5
  · rw [Nat.even_iff]
    omega
  · exact disjoint_left.mpr fun y hy hy' => by
      rw [mem_singleton.mp hy'] at hy
      exact lt_irrefl _ (mem_filter.mp hy).2
  · refine disjoint_left.mpr fun y hy hy' => ?_
    have h6 := (mem_filter.mp hy).2
    rcases mem_union.mp hy' with h | h
    · exact absurd (mem_filter.mp h).2 h6.not_gt
    · rw [mem_singleton.mp h] at h6
      exact lt_irrefl _ h6

/-- The polynomial with the zeros `t_v`, `v ∈ ballFacet k 0 m`, is positive at the other `t_v`. -/
theorem eval_nodal_ballFacet_pos (ht : StrictMono t) (hm : m.degree ≤ k) {x : ℕ}
    (hx : x ∈ gapSet k m) : 0 < (Lagrange.nodal (ballFacet k 0 m) t).eval (t x) := by
  have h := neg_one_pow_mul_prod_pos ht (x := x) (G := ballFacet k 0 m) fun h =>
    (mem_ballFacet_iff.mp h).2 hx
  rwa [(even_card_filter_ballFacet hm hx).neg_one_pow, one_mul, ← Lagrange.eval_nodal] at h

theorem eval_nodal_eq_zero_iff (ht : StrictMono t) {F : Finset ℕ} {x : ℕ} :
    (Lagrange.nodal F t).eval (t x) = 0 ↔ x ∈ F := by
  rw [Lagrange.eval_nodal, prod_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    rwa [ht.injective (sub_eq_zero.mp h)]
  · exact fun h => ⟨x, h, sub_self _⟩

theorem eval_nodal_ballFacet_nonneg (ht : StrictMono t) (hm : m.degree ≤ k) {x : ℕ}
    (hx : x < 2 * k + r) : 0 ≤ (Lagrange.nodal (ballFacet k 0 m) t).eval (t x) := by
  by_cases h : x ∈ gapSet k m
  · exact (eval_nodal_ballFacet_pos ht hm h).le
  · exact ((eval_nodal_eq_zero_iff ht).mpr (mem_ballFacet_iff.mpr ⟨hx, h⟩)).ge

/-- A monomial with given degrees in the variables with index at least `v`, for all `v`. -/
theorem exists_tail_eq {τ : ℕ → ℕ} (hτ : ∀ v < r, τ (v + 1) ≤ τ v) (hr : ∀ v, r ≤ v → τ v = 0) :
    ∃ m : Fin r →₀ ℕ, ∀ v, tail m v = τ v := by
  let m : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => τ v - τ (v + 1)
  have hm : ∀ v : Fin r, m v = τ v - τ (v + 1) := fun v => rfl
  have key : ∀ j v, r ≤ v + j → tail m v = τ v := by
    intro j
    induction j with
    | zero => exact fun v hv => by rw [tail_of_le m (by omega), hr v (by omega)]
    | succ j ih =>
      intro v hv
      by_cases h : v < r
      · have h1 := tail_eq_add m ⟨v, h⟩
        have h2 := ih (v + 1) (by omega)
        have h3 := hm ⟨v, h⟩
        have h4 := hτ v h
        dsimp only at h1 h3
        omega
      · rw [tail_of_le m (by omega), hr v (by omega)]
  exact ⟨m, fun v => key r v (by omega)⟩

/-- **The neighbours of a facet.** Let `x` be an element of the facet `F` of `m`. One of the
following holds: `x` is in the restriction set of `F` in the shelling of squeezed balls; there is a
facet of a monomial that contains `F \ {x}` and not `x`; the vertices that are not in `F` are
smaller than `x`, and `x ≡ r` modulo two; they are larger than `x`, and `x` is odd. -/
theorem erase_ballFacet_cases (hm : m.degree ≤ k) {x : ℕ} (hx : x ∈ ballFacet k 0 m) :
    x ∈ upperSet k m ∨
      (∃ n : Fin r →₀ ℕ, n.degree ≤ k ∧ x ∉ ballFacet k 0 n ∧
        (ballFacet k 0 m).erase x ⊆ ballFacet k 0 n) ∨
      ((∀ y ∈ gapSet k m, y < x) ∧ x % 2 = r % 2) ∨ ((∀ y ∈ gapSet k m, x < y) ∧ x % 2 = 1) := by
  obtain ⟨hxN, hxg⟩ := mem_ballFacet_iff.mp hx
  rw [add_zero] at hxN
  have hgr : gap k m r = 2 * k + r := by
    rw [gap, tail_of_le m le_rfl]
    omega
  -- the first missing vertex that is larger than `x`
  have hex : ∃ j, x < gap k m j := ⟨r, by omega⟩
  classical
  obtain ⟨j, hj, hmin⟩ : ∃ j, x < gap k m j ∧ ∀ v < j, gap k m v ≤ x :=
    ⟨Nat.find hex, Nat.find_spec hex, fun v hv => not_lt.mp (Nat.find_min hex hv)⟩
  have hjr : j ≤ r := by
    by_contra h
    have := hmin r (by omega)
    omega
  have hlt : ∀ v < j, gap k m v < x := fun v hv => lt_of_le_of_ne (hmin v hv) fun h =>
    hxg (mem_gapSet.mpr ⟨v, by omega, h⟩)
  have hgj : gap k m j = j + 2 * (k - tail m j) := rfl
  have htj := tail_le m j
  by_cases hpar : x % 2 = j % 2
  · by_cases hjr' : j < r
    · refine .inr (.inl ?_)
      -- the vertex `gap j` is replaced by `x`
      have hxj : j ≤ x ∧ (j ≠ 0 → k ≤ (x - j) / 2 + tail m (j - 1)) := by
        rcases Nat.eq_zero_or_pos j with h | h
        · exact ⟨by omega, fun h1 => absurd h h1⟩
        · have h1 := hlt (j - 1) (by omega)
          rw [gap] at h1
          have h2 := tail_le m (j - 1)
          omega
      let τ : ℕ → ℕ := fun v => if v = j then k - (x - j) / 2 else tail m v
      have hτj : τ j = k - (x - j) / 2 := ite_eq_left rfl
      have hτ : ∀ v, v ≠ j → τ v = tail m v := fun v hv => ite_eq_right hv
      obtain ⟨n, hn⟩ := exists_tail_eq (r := r) (τ := τ) (fun v hv => by
        have h1 := tail_eq_add m ⟨v, hv⟩
        dsimp only at h1
        by_cases h2 : v = j
        · subst h2
          rw [hτj, hτ _ (by omega)]
          omega
        · by_cases h3 : v + 1 = j
          · rw [h3, hτj, hτ v h2]
            have := hxj.2 (by omega)
            rw [show j - 1 = v by omega] at this
            omega
          · rw [hτ _ h2, hτ _ h3]
            omega) (fun v hv => by rw [hτ v (by omega), tail_of_le m hv])
      have hgapj : gap k n j = x := by
        rw [gap, hn, hτj]
        omega
      have hgapv : ∀ v, v ≠ j → gap k n v = gap k m v := fun v hv => by
        rw [gap, gap, hn, hτ v hv]
      refine ⟨n, ?_, fun h => (mem_ballFacet_iff.mp h).2 (mem_gapSet.mpr ⟨j, hjr', hgapj⟩),
        fun y hy => ?_⟩
      · rw [← tail_zero, hn]
        by_cases h : j = 0
        · rw [← h, hτj]
          omega
        · rw [hτ 0 (Ne.symm h)]
          exact tail_le m 0 |>.trans hm
      · obtain ⟨h1, h2⟩ := mem_erase.mp hy
        obtain ⟨h3, h4⟩ := mem_ballFacet_iff.mp h2
        refine mem_ballFacet_iff.mpr ⟨h3, fun h => ?_⟩
        obtain ⟨v, hv, rfl⟩ := mem_gapSet.mp h
        by_cases hvj : v = j
        · subst hvj
          exact h1 hgapj
        · exact h4 (mem_gapSet.mpr ⟨v, hv, (hgapv v hvj).symm⟩)
    · obtain rfl : j = r := by omega
      refine .inr (.inr (.inl ⟨fun y hy => ?_, hpar⟩))
      obtain ⟨v, hv, rfl⟩ := mem_gapSet.mp hy
      exact hlt v hv
  · rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      refine .inr (.inr (.inr ⟨fun y hy => ?_, by omega⟩))
      obtain ⟨v, hv, rfl⟩ := mem_gapSet.mp hy
      rcases Nat.eq_zero_or_pos v with h1 | h1
      · rwa [h1]
      · exact hj.trans (gap_lt_gap hm h1 hv.le)
    · refine .inl (mem_upperSet.mpr ⟨⟨j - 1, by omega⟩, (x - gap k m (j - 1)) / 2, ?_⟩)
      have h1 := gap_succ hm ⟨j - 1, by omega⟩
      have h2 := hlt (j - 1) (by omega)
      have h3 : gap k m (j - 1) = j - 1 + 2 * (k - tail m (j - 1)) := rfl
      dsimp only at h1 ⊢
      rw [show j - 1 + 1 = j by omega] at h1
      omega

end TopComb.SimplicialPolytopes
