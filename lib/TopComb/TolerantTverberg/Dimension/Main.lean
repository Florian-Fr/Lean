module

public import TopComb.TolerantTverberg.Dimension.Base
public import TopComb.TolerantTverberg.Dimension.Bounds
public import TopComb.TolerantTverberg.Dimension.Cancel
public import TopComb.TolerantTverberg.Dimension.CollarPL
public import TopComb.TolerantTverberg.Dimension.CollarSign
public import TopComb.TolerantTverberg.Dimension.Disjunction
public import TopComb.TolerantTverberg.Dimension.Finger
public import TopComb.TolerantTverberg.Dimension.Frame
public import TopComb.TolerantTverberg.Dimension.Homotopy
public import TopComb.TolerantTverberg.Dimension.SignsSharp

/-!
# Theorem B.1

Let `r ≥ 2` and `k ≥ 2` with `(r, k) ≠ (2, 2)`, that is, `k ≥ 3` or `r ≥ 3`, and let `d = r k` and
`s = (r - 1) k`. For every finite set `V` with sufficiently many elements there is a continuous map
from the simplex `Δ(V)` to `ℝ^d` that has no universal center with `(r - 1) (d + 1)` vertices.

* `Dimension.statements_of_signsStmt`: all steps of the proof, for `s ≥ 3` and `s + 2 ≤ d`.
  The condition `(r, k) ≠ (2, 2)` implies these inequalities (`Dimension.three_le_of_range`).
* `exists_not_isUniversalCenter_of_signsStmt`: Theorem B.1 for `|V| ≥ n₁`, where `n₁` is any number
  of vertices that is sufficient in Proposition B.5 (`Dimension.SignsStmt r s n₁`).
* `exists_not_isUniversalCenter_of_pow_eight_le`: Theorem B.1 for `|V| ≥ (s (s + 1)^{r - 1})^8`, as
  in the paper.
* `exists_forall_not_centerConjectureAt_mul`: Conjecture A.1 fails in dimension `r k` for all large
  numbers of vertices.
* `infinite_setOf_forall_not_centerConjectureAt`, `infinite_setOf_not_centerConjectureAt`: for every
  `r ≥ 2`, in particular for every prime power, Conjecture A.1 fails in infinitely many dimensions.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.TolerantTverberg

namespace Dimension

variable {r s e k n₁ : ℕ}

/-! ### The steps of the proof -/

/-- **The base map** for all `s ≤ e`: for every number of vertices there is a cone map in general
position. -/
theorem baseMapStmt_of_le (hr : 2 ≤ r) (hs : 1 ≤ s) (hse : s ≤ e)
    (hrs : r * s = (r - 1) * (e + 1)) : BaseMapStmt r s e := by
  intro N
  obtain ⟨g, hg⟩ := exists_isGenericVertices (r := r) (by omega) N e
  obtain ⟨α, hα⟩ := hg.exists_isGenericApices (by omega) hs hse hrs
  exact ⟨g, _, isConeData_of_isGeneric hr hs hse hrs hg hα⟩

/-- The estimate (B.4) for all `r ≥ 1`. -/
theorem boundStmt_of_one_le (hr : 1 ≤ r) (hrs : r * s = (r - 1) * (e + 1)) : BoundStmt r s e :=
  fun _ _ _ h _ hA => mod_cast h.abs_interNum_le hr hrs hA

/-- All steps of the proof of Theorem B.1, with `d = e + 1`: for `s ≥ 3`, `s + 2 ≤ d` and a number
`n₁` of vertices that is sufficient in Proposition B.5. -/
theorem statements_of_signsStmt (hr : 2 ≤ r) (hs : 3 ≤ s) (hse : s + 1 ≤ e)
    (hrs : r * s = (r - 1) * (e + 1)) (H : SignsStmt r s n₁) : Statements r s e n₁ where
  baseMap := baseMapStmt_of_le hr (by omega) (by omega) hrs
  finger := fingerStmt hr (by omega) hrs hse
  homotopy := homotopyStmt (by omega) (by omega) hrs
  disjunctionIn _ := disjunctionInStmt_of_le hr hs (by omega) hrs
  signs := H
  bound := boundStmt_of_one_le (by omega) hrs
  pl := plStmt_of_one_le (by omega) hrs
  collar := collarStmt_of_two_le (by omega) (by omega) hrs
  cancel := cancelStmt_of_disjunctionIn hr (by omega) hrs

/-! ### The range `(r, k) ≠ (2, 2)` -/

/-- For `(r, k) ≠ (2, 2)` the number `s = (r - 1) k` is at least `3`. -/
theorem three_le_of_range (hr : 2 ≤ r) (hk : 2 ≤ k) (hrk : 3 ≤ k ∨ 3 ≤ r) : 3 ≤ (r - 1) * k := by
  rcases hrk with h | h
  · exact h.trans (Nat.le_mul_of_pos_left k (by omega))
  · calc 3 ≤ 2 * 2 := by norm_num
      _ ≤ (r - 1) * k := Nat.mul_le_mul (by omega) hk

/-- The steps of the proof of Theorem B.1 for `(r, k) ≠ (2, 2)`. -/
theorem statements_of_range (hr : 2 ≤ r) (hk : 2 ≤ k) (hrk : 3 ≤ k ∨ 3 ≤ r) (he : r * k = e + 1)
    (H : SignsStmt r ((r - 1) * k) n₁) : Statements r ((r - 1) * k) e n₁ := by
  have h : (r - 1) * k + k = r * k := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  exact statements_of_signsStmt hr (three_le_of_range hr hk hrk) (by omega)
    (by rw [← he]; ring) H

/-- The hypothesis of the theorems of `TopComb.TolerantTverberg.Dimension.Frame`. -/
theorem allStatements : AllStatements := fun _ _ _ hr hk he =>
  ⟨_, statements_of_range hr (by omega) (.inl hk) he
    (signsStmt_pow_eight hr (by omega) (.inl hk))⟩

/-! ### Numbers of vertices -/

/-- The bound `ℓ^8` of the paper, `ℓ = s (s + 1)^{r - 1}`, is at least the number `r (s + 1)` of
vertices of a balanced tuple. -/
theorem mul_succ_le_pow_eight (hr : 2 ≤ r) (hs : 1 ≤ s) :
    r * (s + 1) ≤ (s * (s + 1) ^ (r - 1)) ^ 8 := by
  set x := (s + 1) ^ (r - 1) with hx
  have h1 : r ≤ x := by
    have : r - 1 < 2 ^ (r - 1) := Nat.lt_two_pow_self
    have : 2 ^ (r - 1) ≤ x := Nat.pow_le_pow_left (by omega) _
    omega
  have h2 : s + 1 ≤ x := Nat.le_self_pow (by omega) _
  have h3 : x ≤ s * x := Nat.le_mul_of_pos_left x hs
  calc r * (s + 1) ≤ x * x := Nat.mul_le_mul h1 h2
    _ ≤ (s * x) * (s * x) := Nat.mul_le_mul h3 h3
    _ = (s * x) ^ 2 := (sq _).symm
    _ ≤ (s * x) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)

end Dimension

/-! ### Theorem B.1 -/

section Main

open Dimension

variable {r k n₁ : ℕ}

/-- **Theorem B.1 of arXiv:2612.30206** for every number `n₁` of vertices that is sufficient in
Proposition B.5. Let `r ≥ 2` and `k ≥ 2` with `k ≥ 3` or `r ≥ 3`, and let `d = r k` and
`s = (r - 1) k`. If a finite set `V` has at least `n₁` and at least `r (s + 1)` elements, then some
continuous map `f : Δ(V) → ℝ^d` has no universal center with `(r - 1) (d + 1)` vertices. -/
theorem exists_not_isUniversalCenter_of_signsStmt (hr : 2 ≤ r) (hk : 2 ≤ k) (hrk : 3 ≤ k ∨ 3 ≤ r)
    (H : SignsStmt r ((r - 1) * k) n₁) {V : Type*} [Fintype V] (hV : n₁ ≤ Fintype.card V)
    (hV' : r * ((r - 1) * k + 1) ≤ Fintype.card V) :
    ∃ f : (V → ℝ) → Fin (r * k) → ℝ, ContinuousOn f (simplex V) ∧
      ¬ ∃ C : Fin r → Finset V, ∑ i, #(C i) = (r - 1) * (r * k + 1) ∧ IsUniversalCenter f C := by
  obtain ⟨e, he⟩ : ∃ e, r * k = e + 1 :=
    ⟨r * k - 1, (Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))).symm⟩
  have h : ¬ CenterConjectureAt r (r * k) (Fintype.card V) := by
    rw [he]
    exact (statements_of_range hr hk hrk he H).not_centerConjectureAt hr
      (Nat.mul_pos (by omega) (by omega)) (by rw [← he]; ring) hV hV'
  rw [centerConjectureAt_card_iff] at h
  push Not at h
  obtain ⟨f, hf, hC⟩ := h
  exact ⟨f, hf, fun ⟨C, h1, h2⟩ => hC C h1 h2⟩

/-- **Theorem B.1 of arXiv:2612.30206.** Let `r ≥ 2` and `k ≥ 2` with `k ≥ 3` or `r ≥ 3`, and let
`d = r k`, `s = (r - 1) k` and `ℓ = s (s + 1)^{r - 1}`. If a finite set `V` has at least `ℓ^8`
elements, then some continuous map `f : Δ(V) → ℝ^d` has no universal center with `(r - 1) (d + 1)`
vertices. -/
theorem exists_not_isUniversalCenter_of_pow_eight_le (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hrk : 3 ≤ k ∨ 3 ≤ r) {V : Type*} [Fintype V]
    (hV : ((r - 1) * k * ((r - 1) * k + 1) ^ (r - 1)) ^ 8 ≤ Fintype.card V) :
    ∃ f : (V → ℝ) → Fin (r * k) → ℝ, ContinuousOn f (simplex V) ∧
      ¬ ∃ C : Fin r → Finset V, ∑ i, #(C i) = (r - 1) * (r * k + 1) ∧ IsUniversalCenter f C :=
  exists_not_isUniversalCenter_of_signsStmt hr hk hrk (signsStmt_pow_eight hr hk hrk) hV
    ((mul_succ_le_pow_eight hr
      ((by omega : 1 ≤ 3).trans (three_le_of_range hr hk hrk))).trans hV)

/-! ### Conjecture A.1 in infinitely many dimensions -/

/-- For `(r, k) ≠ (2, 2)` Conjecture A.1 fails in dimension `r k` for all sufficiently large numbers
of vertices. The number `r` need not be a prime power. -/
theorem exists_forall_not_centerConjectureAt_mul (hr : 2 ≤ r) (hk : 2 ≤ k) (hrk : 3 ≤ k ∨ 3 ≤ r) :
    ∃ N₁, ∀ n ≥ N₁, ¬ CenterConjectureAt r (r * k) n := by
  refine ⟨((r - 1) * k * ((r - 1) * k + 1) ^ (r - 1)) ^ 8, fun n hn h => ?_⟩
  obtain ⟨f, hf, hC⟩ := exists_not_isUniversalCenter_of_pow_eight_le hr hk hrk (V := Fin n)
    (by simpa using hn)
  exact hC (h f hf)

/-- For every `r ≥ 2` there are infinitely many dimensions `d ≥ 1` in which Conjecture A.1 fails for
all sufficiently large numbers of vertices. -/
theorem infinite_setOf_forall_not_centerConjectureAt (hr : 2 ≤ r) :
    {d | 1 ≤ d ∧ ∃ N₁, ∀ n ≥ N₁, ¬ CenterConjectureAt r d n}.Infinite :=
  Set.infinite_of_forall_exists_gt fun D =>
    ⟨r * (D + 3), ⟨by nlinarith,
      exists_forall_not_centerConjectureAt_mul hr (by omega) (.inl (by omega))⟩, by nlinarith⟩

/-- **Conjecture A.1 of arXiv:2612.30206 fails in infinitely many dimensions for every prime power
`r`**: for infinitely many `d ≥ 1` some continuous map to `ℝ^d` from a simplex with at least
`(r - 1) (d + 1) + 2` vertices has no universal center with `(r - 1) (d + 1)` vertices. -/
theorem infinite_setOf_not_centerConjectureAt (hr : IsPrimePow r) :
    {d | 1 ≤ d ∧ ∃ n, (r - 1) * (d + 1) + 2 ≤ n ∧ ¬ CenterConjectureAt r d n}.Infinite :=
  (infinite_setOf_forall_not_centerConjectureAt hr.two_le).mono (by
    rintro d ⟨hd, N₁, h⟩
    exact ⟨hd, max N₁ ((r - 1) * (d + 1) + 2), le_max_right _ _, h _ (le_max_left _ _)⟩)

end Main

end TopComb.TolerantTverberg
