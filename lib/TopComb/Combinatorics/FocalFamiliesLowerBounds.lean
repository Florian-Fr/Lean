module

public import TopComb.Combinatorics.FocalFamilies
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TopComb.Combinatorics.DeletionMethod

/-!
# Large families without near-sunflowers and without focal families

The number of near-sunflowers of size `r` in a set with `n` elements is at most `(2 r + 2) ^ n`, and
the number of focal families of size `r` of vectors of length `n` over `q` letters is at most
`(q ((q - 1) (r - 1) + 1)) ^ n`. The deletion method turns these counts into lower bounds for the
extremal functions.

* `TopComb.card_isNearSunflower_le`, `TopComb.card_isFocal_le`: the two counts;
* `TopComb.le_maxNearSunflowerFree`: families of `(2 / (r + 1) ^ {1 / (r - 1)}) ^ n / 4` sets
  without near-sunflowers of size `r`;
* `TopComb.le_maxFocalFree`: families of `(q / ((q - 1) (r - 1) + 1) ^ {1 / (r - 1)}) ^ n / 4`
  vectors without focal families of size `r`;
* `TopComb.nearSunflower_focal_upper_bound`, `TopComb.nearSunflower_focal_lower_bound`: the bounds
  for sets and binary vectors;
* `TopComb.focal_bounds`: the bounds for an alphabet with `q` letters.

## References

* N. Alon, R. Holzman, *Near-sunflowers and focal families*, arXiv:2010.05992.
-/

@[expose] public section

open Finset

namespace TopComb

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

open scoped Classical in
/-- There are at most `(2 r + 2) ^ n` near-sunflowers of size `r ≥ 1` in a set with `n` elements:
the rows of a binary matrix with `r` rows and with `0`, `1`, `r - 1` or `r` ones in each column. -/
theorem card_isNearSunflower_le {r : ℕ} (hr : 1 ≤ r) :
    #{𝓗 : Finset (Finset ι) | #𝓗 = r ∧ IsNearSunflower 𝓗} ≤ (2 * r + 2) ^ Fintype.card ι := by
  let C : Finset (Finset (Fin r)) := {s | #s = 0 ∨ #s = 1 ∨ #s = r - 1 ∨ #s = r}
  have hC : #C ≤ 2 * r + 2 := by
    have h1 : C ⊆ (powersetCard 0 univ ∪ powersetCard 1 univ) ∪
        (powersetCard (r - 1) univ ∪ powersetCard r univ) := fun s hs => by
      simp only [mem_union, mem_powersetCard_univ]
      have := (mem_filter.1 hs).2
      tauto
    refine (card_le_card h1).trans ((card_union_le _ _).trans ((Nat.add_le_add
      (card_union_le _ _) (card_union_le _ _)).trans ?_))
    simp only [card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.choose_self]
    have h2 : r.choose (r - 1) = r := by rw [Nat.choose_symm hr, Nat.choose_one_right]
    omega
  let φ : (ι → Finset (Fin r)) → Finset (Finset ι) := fun M => 
    univ.image fun j => univ.filter fun i => j ∈ M i
  have h1 : ({𝓗 : Finset (Finset ι) | #𝓗 = r ∧ IsNearSunflower 𝓗} : Finset _) ⊆
      (Fintype.piFinset fun _ => C).image φ := fun 𝓗 h𝓗 => by
    obtain ⟨hc, hs⟩ := (mem_filter.1 h𝓗).2
    let e := 𝓗.equivFinOfCardEq hc
    refine mem_image.2 ⟨fun i => {j | i ∈ (e.symm j : Finset ι)}, ?_, ?_⟩
    · refine Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, ?_⟩
      have h2 : #{j | i ∈ (e.symm j : Finset ι)} = #{A ∈ 𝓗 | i ∈ A} := by
        refine card_bij (fun j _ => (e.symm j : Finset ι)) (fun j hj => ?_) (fun j _ j' _ h => ?_)
          fun A hA => ?_
        · exact mem_filter.2 ⟨(e.symm j).2, (mem_filter.1 hj).2⟩
        · exact e.symm.injective (Subtype.ext h)
        · obtain ⟨hA, hi⟩ := mem_filter.1 hA
          exact ⟨e ⟨A, hA⟩, by simpa using hi, by simp⟩
      rw [h2, ← hc]
      exact hs i
    · ext A
      simp only [φ, mem_image, mem_univ, true_and, mem_filter, filter_univ_mem]
      exact ⟨fun ⟨j, hj⟩ => hj ▸ (e.symm j).2, fun hA => ⟨e ⟨A, hA⟩, by simp⟩⟩
  refine (card_le_card h1).trans (card_image_le.trans ?_)
  rw [Fintype.card_piFinset, prod_const, card_univ]
  exact Nat.pow_le_pow_left hC _

open scoped Classical in
/-- There are at most `(q ((q - 1) (r - 1) + 1)) ^ n` focal families of size `r ≥ 2` of vectors of
length `n` over an alphabet with `q` letters. -/
theorem card_isFocal_le {r : ℕ} (hr : 2 ≤ r) :
    #{𝓗 : Finset (ι → α) | #𝓗 = r ∧ ∃ x₀, IsFocal x₀ 𝓗} ≤
      (Fintype.card α * ((Fintype.card α - 1) * (r - 1) + 1)) ^ Fintype.card ι := by
  -- the columns, with the entry of the focus in the first component
  let D : α → Finset (Fin (r - 1) → α) := fun a =>
    insert (fun _ => a) ((univ ×ˢ univ.erase a).image fun z => Function.update (fun _ => a) z.1 z.2)
  have hD : ∀ a, #(D a) ≤ (Fintype.card α - 1) * (r - 1) + 1 := fun a => by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) 1)
    rw [card_product, card_univ, Fintype.card_fin, card_erase_of_mem (mem_univ a), card_univ,
      mul_comm]
  have hDm : ∀ a v, (∀ j j', v j ≠ a → v j' ≠ a → j = j') → v ∈ D a := fun a v hv => by
    by_cases h : ∃ j, v j ≠ a
    · obtain ⟨j, hj⟩ := h
      refine mem_insert_of_mem (mem_image.2 ⟨(j, v j), by simp [hj], funext fun j' => ?_⟩)
      rcases eq_or_ne j' j with rfl | hj'
      · simp
      · rw [Function.update_of_ne hj']
        exact (by_contra fun h => hj' (hv j' j (Ne.symm h) hj))
    · push Not at h
      exact mem_insert.2 (Or.inl (funext h))
  let C : Finset (Σ _ : α, Fin (r - 1) → α) := univ.sigma D
  have hC : #C ≤ Fintype.card α * ((Fintype.card α - 1) * (r - 1) + 1) := by
    rw [card_sigma, ← card_univ (α := α), ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun a _ => hD a
  let φ : (ι → Σ _ : α, Fin (r - 1) → α) → Finset (ι → α) := fun M =>
    insert (fun i => (M i).1) (univ.image fun j i => (M i).2 j)
  have h1 : ({𝓗 : Finset (ι → α) | #𝓗 = r ∧ ∃ x₀, IsFocal x₀ 𝓗} : Finset _) ⊆
      (Fintype.piFinset fun _ => C).image φ := fun 𝓗 h𝓗 => by
    obtain ⟨hc, x₀, hx⟩ := (mem_filter.1 h𝓗).2
    obtain ⟨h0, hx⟩ := (isFocal_iff (by omega)).1 hx
    have hc' : #(𝓗.erase x₀) = r - 1 := by rw [card_erase_of_mem h0, hc]
    let e := (𝓗.erase x₀).equivFinOfCardEq hc'
    refine mem_image.2 ⟨fun i => ⟨x₀ i, fun j => (e.symm j : ι → α) i⟩, ?_, ?_⟩
    · refine Fintype.mem_piFinset.2 fun i => mem_sigma.2 ⟨mem_univ _, hDm _ _ fun j j' h h' => ?_⟩
      have hm : ∀ j, (e.symm j : ι → α) ∈ 𝓗 := fun j => mem_of_mem_erase (e.symm j).2
      exact e.symm.injective (Subtype.ext (card_le_one.1 (hx i) _ (mem_filter.2 ⟨hm j, h⟩) _
        (mem_filter.2 ⟨hm j', h'⟩)))
    · have h2 : (univ.image fun j i => (e.symm j : ι → α) i) = 𝓗.erase x₀ := by
        ext y
        simp only [mem_image, mem_univ, true_and]
        exact ⟨fun ⟨j, hj⟩ => hj ▸ (e.symm j).2, fun hy => ⟨e ⟨y, hy⟩, by simp⟩⟩
      change insert x₀ (univ.image fun j i => (e.symm j : ι → α) i) = 𝓗
      rw [h2, insert_erase h0]
  refine (card_le_card h1).trans (card_image_le.trans ?_)
  rw [Fintype.card_piFinset, prod_const, card_univ]
  exact Nat.pow_le_pow_left hC _

/-- For `r ≥ 3` there is a family of at least `(2 / (r + 1) ^ {1 / (r - 1)}) ^ n / 4` subsets of
`{1, …, n}` without near-sunflowers of size `r`. First lower bound of Theorem 1.3(b) of
arXiv:2010.05992, with an explicit constant. -/
theorem le_maxNearSunflowerFree {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    1 / 4 * (2 / ((r : ℝ) + 1) ^ (1 / ((r : ℝ) - 1))) ^ n ≤ maxNearSunflowerFree r n := by
  classical
  obtain ⟨S, -, h1, h2⟩ := exists_independent_card_ge_pow (V := (univ : Finset (Finset (Fin n))))
    (E := {𝓗 | #𝓗 = r ∧ IsNearSunflower 𝓗}) (n := n) (q := 2) (K := (r : ℝ) + 1) hr
    (fun e he => ⟨subset_univ _, (mem_filter.1 he).2.1⟩) (by norm_num) (by simp) (by simp) (by
      have h := card_isNearSunflower_le (ι := Fin n) (r := r) (by omega)
      rw [Fintype.card_fin] at h
      have h' : (2 : ℝ) * (r + 1) = ((2 * r + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [h']
      exact_mod_cast h)
  refine h2.trans (Nat.cast_le.2 (NearSunflowerFree.card_le_max fun 𝓗 hH hc hs => ?_))
  exact h1 𝓗 (mem_filter.2 ⟨mem_univ _, hc, hs⟩) hH

/-- For `r ≥ 3` and `q ≥ 1` there is a family of at least
`(q / ((q - 1) (r - 1) + 1) ^ {1 / (r - 1)}) ^ n / 4` vectors of length `n` over an alphabet with
`q` letters that contains no focal family of size `r`. Lower bound of Theorem 3.1 of
arXiv:2010.05992, with an explicit constant. -/
theorem le_maxFocalFree {q r : ℕ} (hq : 1 ≤ q) (hr : 3 ≤ r) (n : ℕ) :
    1 / 4 * (q / (((q : ℝ) - 1) * (r - 1) + 1) ^ (1 / ((r : ℝ) - 1))) ^ n ≤ maxFocalFree q r n := by
  classical
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨S, -, h1, h2⟩ := exists_independent_card_ge_pow (V := (univ : Finset (Fin n → Fin q)))
    (E := {𝓗 | #𝓗 = r ∧ ∃ x₀, IsFocal x₀ 𝓗}) (n := n) (q := q)
    (K := ((q : ℝ) - 1) * (r - 1) + 1) hr
    (fun e he => ⟨subset_univ _, (mem_filter.1 he).2.1⟩) (by positivity)
    (by nlinarith) (by simp) (by
      have h := card_isFocal_le (ι := Fin n) (α := Fin q) (r := r) (by omega)
      rw [Fintype.card_fin, Fintype.card_fin] at h
      have h' : (q : ℝ) * (((q : ℝ) - 1) * (r - 1) + 1) =
          ((q * ((q - 1) * (r - 1) + 1) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hq, Nat.cast_sub (by omega : 1 ≤ r)]
        ring
      rw [h']
      exact_mod_cast h)
  refine h2.trans (Nat.cast_le.2 (FocalFree.card_le_max fun 𝓗 hH hc x₀ hs => ?_))
  exact h1 𝓗 (mem_filter.2 ⟨mem_univ _, hc, x₀, hs⟩) hH

/-! ### The theorems for all lengths -/

/-- **Upper bounds for families without near-sunflowers and without focal families.** For `r ≥ 3`
the largest families of binary vectors of length `n` without near-sunflowers of size `r` and without
focal families of size `r` satisfy `g_ns(n) ≤ g_ff(n) ≤ (r - 1) 2 ^ ⌈(r - 2) n / (r - 1)⌉`.
Theorem 1.3(a) of arXiv:2010.05992. -/
theorem nearSunflower_focal_upper_bound {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    maxNearSunflowerFree r n ≤ maxFocalFree 2 r n ∧
      maxFocalFree 2 r n ≤ (r - 1) * 2 ^ ⌈((r : ℝ) - 2) * n / (r - 1)⌉₊ :=
  ⟨maxNearSunflowerFree_le_maxFocalFree (by omega) n, maxFocalFree_le (by omega) 2 n⟩

/-- **Lower bounds for families without near-sunflowers and without focal families.** For `r ≥ 3`
there are positive constants `c, c'` with `g_ns(n) ≥ c (2 / (r + 1) ^ {1 / (r - 1)}) ^ n` and
`g_ff(n) ≥ c' (2 / r ^ {1 / (r - 1)}) ^ n` for all `n`. Theorem 1.3(b) of arXiv:2010.05992. -/
theorem nearSunflower_focal_lower_bound {r : ℕ} (hr : 3 ≤ r) :
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      c * (2 / ((r : ℝ) + 1) ^ (1 / ((r : ℝ) - 1))) ^ n ≤ maxNearSunflowerFree r n) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * (2 / (r : ℝ) ^ (1 / ((r : ℝ) - 1))) ^ n ≤ maxFocalFree 2 r n := by
  refine ⟨⟨1 / 4, by norm_num, le_maxNearSunflowerFree hr⟩, 1 / 4, by norm_num, fun n => ?_⟩
  have h := le_maxFocalFree (q := 2) (by norm_num) hr n
  rwa [show (((2 : ℕ) : ℝ) - 1) * ((r : ℝ) - 1) + 1 = r by push_cast; ring, Nat.cast_ofNat] at h

/-- **Bounds for focal families over larger alphabets.** For `q ≥ 2` and `r ≥ 3` the largest
families of vectors of length `n` over `q` letters without focal families of size `r` satisfy
`c (q / ((q - 1) (r - 1) + 1) ^ {1 / (r - 1)}) ^ n ≤ g(n) ≤ (r - 1) q ^ ⌈(r - 2) n / (r - 1)⌉`
with a positive constant `c`. Theorem 3.1 of arXiv:2010.05992. -/
theorem focal_bounds {q r : ℕ} (hq : 2 ≤ q) (hr : 3 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      c * (q / (((q : ℝ) - 1) * (r - 1) + 1) ^ (1 / ((r : ℝ) - 1))) ^ n ≤ maxFocalFree q r n ∧
      maxFocalFree q r n ≤ (r - 1) * q ^ ⌈((r : ℝ) - 2) * n / (r - 1)⌉₊ :=
  ⟨1 / 4, by norm_num, fun n =>
    ⟨le_maxFocalFree (by omega) hr n, maxFocalFree_le (by omega) q n⟩⟩

end TopComb
