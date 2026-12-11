module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The ordering lemma: the ambient ball is a largest one

At a level of the fan induction of the PL-B route for `r ≥ 3`, the sheets have dimensions
`n₁, …, n_r` in `ℝ^d`, with the level hypothesis

* `∑ⱼ nⱼ = (r − 1) d + w` (the excess `w ≥ 0`), and
* `nⱼ + w + 3 ≤ d` for every `j` (the Whitney range).

Take the ambient ball `σ_r` of largest dimension `n_max`. For every other sheet `i` and every
surgery dimension `k ≤ w`, the double-point manifold `Mᵢ = σᵢ ∩ σ_r` (dimension `nᵢ + n_max − d`)
has, after removing a `k`-sphere, normal codimension `q′ = nᵢ + n_max − d − k` at least the
codimension `c = d − n_max` of `σ_r`:

`c ≤ q′` (`TopComb.MW.LinearFrame.ambient_max_rank`).

*Proof.* `q′ − c = ∑_{l ≠ i, max} (d − n_l) − (d − n_max) + (w − k)`, and for `r ≥ 3` the sum
has a term `d − n_l ≥ d − n_max`.

The recursion (`TopComb.MW.LinearFrame.next_level_sum`, `TopComb.MW.LinearFrame.next_level_whitney`): the
next level has dimensions `nᵢ + n_max − d` (`i ≠ max`) in ambient dimension `n_max`, with the same
excess `w`, and the Whitney range is inherited.
-/

namespace TopComb.MW.LinearFrame

open Finset

/-- **Ordering lemma**: with the largest sheet as ambient ball,
`c = d − n_max ≤ q′ = nᵢ + n_max − d − k` for every other sheet `i` and every `k ≤ w`. -/
theorem ambient_max_rank {r d w k : ℕ} (n : Fin r → ℕ) (hr : 3 ≤ r)
    (hsum : ∑ j, n j = (r - 1) * d + w) (hH : ∀ j, n j + w + 3 ≤ d) (hk : k ≤ w)
    (imax : Fin r) (hmax : ∀ j, n j ≤ n imax) (i : Fin r) (hi : i ≠ imax) :
    d - n imax ≤ n i + n imax - d - k := by
  classical
  set s := (univ.erase imax).erase i with hs
  have his : i ∈ univ.erase imax := mem_erase.2 ⟨hi, mem_univ _⟩
  have hsplit : ∑ j, n j = n imax + (n i + ∑ j ∈ s, n j) := by
    rw [← add_sum_erase _ _ (mem_univ imax), ← add_sum_erase _ _ his]
  have hcard : s.card = r - 2 := by
    rw [hs, card_erase_of_mem his, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  -- `s` is nonempty (`r ≥ 3`): pick `l ∈ s`
  obtain ⟨l, hl⟩ : s.Nonempty := by
    rw [← card_pos, hcard]
    omega
  have hle : ∑ j ∈ s.erase l, n j ≤ (r - 3) * d := by
    have h1 := sum_le_card_nsmul (s.erase l) n d fun j _ => by
      have := hH j
      omega
    rw [card_erase_of_mem hl, hcard, nsmul_eq_mul, Nat.cast_id] at h1
    have : r - 2 - 1 = r - 3 := by omega
    rwa [this] at h1
  have hS : ∑ j ∈ s, n j ≤ n imax + (r - 3) * d := by
    rw [← add_sum_erase _ _ hl]
    exact add_le_add (hmax l) hle
  have hd := hH imax
  -- `(r - 1) * d = 2 * d + (r - 3) * d`
  have hr1 : (r - 1) * d = 2 * d + (r - 3) * d := by
    rw [← add_mul]
    congr 1
    omega
  omega

/-- The excess at the next level: the dimensions `nᵢ + n_max − d` (`i ≠ max`) in ambient dimension
`n_max` again have excess `w`. -/
theorem next_level_sum {r d w : ℕ} (n : Fin r → ℕ) (hr : 2 ≤ r)
    (hsum : ∑ j, n j = (r - 1) * d + w)
    (imax : Fin r) (hpair : ∀ j, j ≠ imax → d ≤ n j + n imax) :
    ∑ j ∈ univ.erase imax, (n j + n imax - d) = (r - 2) * n imax + w := by
  classical
  have hcard : (univ.erase imax).card = r - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hsplit : ∑ j, n j = n imax + ∑ j ∈ univ.erase imax, n j :=
    (add_sum_erase _ _ (mem_univ imax)).symm
  -- in `ℤ`: `∑ (nⱼ + n_max − d) = ∑ nⱼ − n_max + (r − 1)(n_max − d)`
  have key : ∑ j ∈ univ.erase imax, (n j + n imax - d) + (r - 1) * d
      = ∑ j ∈ univ.erase imax, n j + (r - 1) * n imax := by
    have h1 : ∑ j ∈ univ.erase imax, (n j + n imax - d) + ∑ j ∈ univ.erase imax, d
        = ∑ j ∈ univ.erase imax, (n j + n imax) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have := hpair j (ne_of_mem_erase hj)
      omega
    rw [sum_const, hcard, nsmul_eq_mul, Nat.cast_id, sum_add_distrib, sum_const, hcard, nsmul_eq_mul, Nat.cast_id] at h1
    linarith [h1]
  generalize (r - 1) * d = X at key hsum
  generalize hY : (r - 1) * n imax = Y at key
  have hY' : Y = n imax + (r - 2) * n imax := by
    rw [← hY, ← one_add_mul]
    congr 1
    omega
  omega

/-- The Whitney range is inherited by the next level: `(nᵢ + n_max − d) + w + 3 ≤ n_max`. -/
theorem next_level_whitney {d w : ℕ} {ni nmax : ℕ} (hH : ni + w + 3 ≤ d) (hpair : d ≤ ni + nmax) :
    ni + nmax - d + w + 3 ≤ nmax := by
  omega

end TopComb.MW.LinearFrame
