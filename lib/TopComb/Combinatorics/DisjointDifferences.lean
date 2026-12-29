module

public import TopComb.Combinatorics.FocalFamilies
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Finset.Preimage
import Mathlib.FieldTheory.Finiteness
import TopComb.Combinatorics.BinaryCodesEntropyBound

/-!
# Three disjoint symmetric differences and focal families in linear codes

If `n` is large, then every family of at least `2 ^ {0.44 n}` subsets of a set with `n` elements has
three pairs of different members with pairwise disjoint symmetric differences. It follows that every
linear subspace of dimension at least `0.44 n` of the binary vectors of length `n` contains a focal
family of size `4`.

* `TopComb.exists_ne_inter_eq`: more than `2 ^ |X|` sets have two different members with the same
  trace on `X`, and `TopComb.exists_subset_card_le_mul_two_pow`: at least the fraction `2 ^ {-|X|}`
  of the members of a family have the same trace on `X`;
* `TopComb.exists_forall_disjoint_symmDiff`: the three pairs;
* `TopComb.exists_forall_isFocal_of_le_finrank`: focal families in linear codes.

By the bound of McEliece, Rodemich, Rumsey and Welch there is a pair with
`|A ∆ B| ≤ 0.213 n`, and among the sets with the same trace on `A ∆ B` a pair with
`|C ∆ D| ≤ 0.287 (n - |A ∆ B|)`. The two differences have together less than `0.44 n` elements, so
that two sets have the same trace on their union.

## References

* N. Alon, R. Holzman, *Near-sunflowers and focal families*, arXiv:2010.05992.
-/

@[expose] public section

open Finset
open scoped symmDiff

namespace TopComb

/-! ### Traces -/

section Traces

variable {α : Type*} [DecidableEq α]

/-- Sets with the same trace on `X` differ only outside of `X`. -/
theorem disjoint_symmDiff_of_inter_eq {A B X : Finset α} (h : A ∩ X = B ∩ X) :
    Disjoint X (A ∆ B) := by
  refine disjoint_left.2 fun x hx hx' => ?_
  have h1 := Finset.ext_iff.1 h x
  simp only [mem_inter, hx, and_true] at h1
  rcases mem_symmDiff.1 hx' with h2 | h2
  · exact h2.2 (h1.1 h2.1)
  · exact h2.2 (h1.2 h2.1)

/-- At least the fraction `2 ^ {-|X|}` of the members of a family have the same trace on `X`. -/
theorem exists_subset_card_le_mul_two_pow (𝓕 : Finset (Finset α)) (X : Finset α) :
    ∃ 𝓖 ⊆ 𝓕, (∀ A ∈ 𝓖, ∀ B ∈ 𝓖, A ∩ X = B ∩ X) ∧ #𝓕 ≤ #𝓖 * 2 ^ #X := by
  obtain ⟨T, -, hT⟩ := exists_max_image X.powerset (fun T => #{A ∈ 𝓕 | A ∩ X = T})
    ⟨∅, empty_mem_powerset X⟩
  refine ⟨{A ∈ 𝓕 | A ∩ X = T}, filter_subset _ _, fun A hA B hB =>
    (mem_filter.1 hA).2.trans (mem_filter.1 hB).2.symm, ?_⟩
  rw [card_eq_sum_card_fiberwise (f := (· ∩ X)) (t := X.powerset) fun A _ =>
    mem_coe.2 (mem_powerset.2 inter_subset_right), mul_comm, ← card_powerset, ← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ hT

/-- A family of more than `2 ^ |X|` sets has two different members with the same trace on `X`. -/
theorem exists_ne_inter_eq {𝓕 : Finset (Finset α)} {X : Finset α} (h : 2 ^ #X < #𝓕) :
    ∃ A ∈ 𝓕, ∃ B ∈ 𝓕, A ≠ B ∧ A ∩ X = B ∩ X :=
  exists_ne_map_eq_of_card_lt_of_maps_to (t := X.powerset) (by rwa [card_powerset])
    fun _ _ => mem_coe.2 (mem_powerset.2 inter_subset_right)

end Traces

/-! ### Values of the entropy function -/

/-- An upper bound for the binary entropy: the tangent at `1 / (m + 1)`. -/
private theorem binEntropy_le_log_sub {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    Real.binEntropy p ≤ Real.log (m + 1) - (1 - p) * Real.log m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hq : 0 < 1 - p := by linarith
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / ((m + 1) * p))
  have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < m / ((m + 1) * (1 - p)))
  rw [one_div, Real.log_inv, Real.log_mul (by positivity) hp.ne'] at h1
  rw [Real.log_div hm0.ne' (by positivity), Real.log_mul (by positivity) hq.ne'] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 hp.le
  have h4 := mul_le_mul_of_nonneg_left h2 hq.le
  have h5 : p * (((m : ℝ) + 1) * p)⁻¹ + (1 - p) * (m / ((m + 1) * (1 - p))) = 1 := by
    field_simp
    ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  linarith

/-- `h(1/2 - √(0.213 · 0.787)) < 0.44`, for the entropy function `h` with logarithms to the
base `2`. -/
private theorem binEntropy_first :
    Real.binEntropy (1 / 2 - √(0.213 * (1 - 0.213))) < 0.44 * Real.log 2 := by
  have h1 : (0.409 : ℝ) < √(0.213 * (1 - 0.213)) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √(0.213 * (1 - 0.213) : ℝ) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h3 := binEntropy_le_log_sub (m := 10) (by norm_num)
    (p := 1 / 2 - √(0.213 * (1 - 0.213))) (by linarith) (by linarith)
  have h4 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have h5 : 1000 * Real.log 11 < 909 * Real.log 10 + 440 * Real.log 2 := by
    have h6 := Real.log_lt_log (by norm_num)
      (by norm_num : ((11 : ℝ) ^ 100) ^ 10 < (10 ^ 101) ^ 9 * (2 ^ 110) ^ 4)
    rw [Real.log_mul (by positivity) (by positivity)] at h6
    simp only [Real.log_pow] at h6
    push_cast at h6
    linarith
  push_cast at h3
  rw [show (10 : ℝ) + 1 = 11 by norm_num] at h3
  nlinarith

/-- `h(1/2 - √(0.287 · 0.713)) < 0.28`, for the entropy function `h` with logarithms to the
base `2`. -/
private theorem binEntropy_second :
    Real.binEntropy (1 / 2 - √(0.287 * (1 - 0.287))) < 0.28 * Real.log 2 := by
  have h1 : (0.452 : ℝ) < √(0.287 * (1 - 0.287)) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √(0.287 * (1 - 0.287) : ℝ) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h3 := binEntropy_le_log_sub (m := 20) (by norm_num)
    (p := 1 / 2 - √(0.287 * (1 - 0.287))) (by linarith) (by linarith)
  have h4 : 0 < Real.log 20 := Real.log_pos (by norm_num)
  have h7 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h5 : 104 * Real.log 21 < 99 * Real.log 20 + 29 * Real.log 2 := by
    have h6 := Real.log_lt_log (by norm_num) (by norm_num : (21 : ℝ) ^ 104 < 20 ^ 99 * 2 ^ 29)
    rw [Real.log_mul (by positivity) (by positivity)] at h6
    simp only [Real.log_pow] at h6
    push_cast at h6
    linarith
  push_cast at h3
  rw [show (20 : ℝ) + 1 = 21 by norm_num] at h3
  nlinarith

/-! ### Three pairs with disjoint differences -/

/-- **Three disjoint symmetric differences.** If `n` is large, then every family of at least
`2 ^ {0.44 n}` subsets of `{1, …, n}` has three pairs `A ≠ B`, `C ≠ D`, `E ≠ F` of members such that
`A ∆ B`, `C ∆ D` and `E ∆ F` are pairwise disjoint. Theorem 4.1 of arXiv:2010.05992. -/
theorem exists_forall_disjoint_symmDiff : ∃ N : ℕ, ∀ n ≥ N, ∀ 𝓕 : Finset (Finset (Fin n)),
    (2 : ℝ) ^ (0.44 * n : ℝ) ≤ #𝓕 →
    ∃ A ∈ 𝓕, ∃ B ∈ 𝓕, ∃ C ∈ 𝓕, ∃ D ∈ 𝓕, ∃ E ∈ 𝓕, ∃ F ∈ 𝓕, A ≠ B ∧ C ≠ D ∧ E ≠ F ∧
      Disjoint (A ∆ B) (C ∆ D) ∧ Disjoint (A ∆ B) (E ∆ F) ∧ Disjoint (C ∆ D) (E ∆ F) := by
  obtain ⟨N₁, h₁⟩ := exists_ne_card_symmDiff_lt (by norm_num) (by norm_num) binEntropy_first
  obtain ⟨N₂, h₂⟩ := exists_ne_card_symmDiff_lt (by norm_num) (by norm_num) binEntropy_second
  refine ⟨N₁ + 2 * N₂ + 1, fun n hn 𝓕 h𝓕 => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : 2 * (N₂ : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * N₂ ≤ n)
  obtain ⟨A, hA, B, hB, hAB, h1⟩ := h₁ (Fin n) univ (by simp; omega) 𝓕
    (fun _ _ _ _ => subset_univ _) (by simpa using h𝓕)
  rw [card_univ, Fintype.card_fin] at h1
  set X := A ∆ B
  obtain ⟨𝓖, hG, hG', hGc⟩ := exists_subset_card_le_mul_two_pow 𝓕 X
  have hX : (#Xᶜ : ℝ) = n - #X := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ X)]
  obtain ⟨C, hC, D, hD, hCD, h2⟩ := h₂ (Fin n) Xᶜ
    (by
      have h3 : (N₂ : ℝ) ≤ #Xᶜ := by rw [hX]; linarith
      exact_mod_cast h3) 𝓖
    (fun C hC D hD => subset_compl_comm.1 fun x hx => mem_compl.2 fun hx' =>
      disjoint_left.1 (disjoint_symmDiff_of_inter_eq (hG' C hC D hD)) hx hx')
    (by
      have h3 : (2 : ℝ) ^ (0.44 * n : ℝ) ≤ #𝓖 * 2 ^ (#X : ℝ) := by
        rw [Real.rpow_natCast]
        exact h𝓕.trans (by exact_mod_cast hGc)
      rw [← div_le_iff₀ (by positivity), ← Real.rpow_sub two_pos] at h3
      refine le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) h3
      rw [hX]
      linarith)
  rw [hX] at h2
  have h3 : 2 ^ #(X ∪ C ∆ D) < #𝓕 := by
    have h4 : (#(X ∪ C ∆ D) : ℝ) ≤ #X + #(C ∆ D) := by exact_mod_cast card_union_le _ _
    have h5 : (2 : ℝ) ^ #(X ∪ C ∆ D) < #𝓕 := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)).trans_le h𝓕
    exact_mod_cast h5
  obtain ⟨E, hE, F, hF, hEF, h4⟩ := exists_ne_inter_eq h3
  have h5 := disjoint_symmDiff_of_inter_eq h4
  rw [disjoint_union_left] at h5
  exact ⟨A, hA, B, hB, C, hG hC, D, hG hD, E, hE, F, hF, hAB, hCD, hEF,
    disjoint_symmDiff_of_inter_eq (hG' C hC D hD), h5⟩

/-- **Focal families in linear codes.** If `n` is large, then every linear subspace of dimension at
least `0.44 n` of the binary vectors of length `n` contains a focal family of size `4`.
Corollary 4.2 of arXiv:2010.05992. -/
theorem exists_forall_isFocal_of_le_finrank : ∃ N : ℕ, ∀ n ≥ N,
    ∀ W : Submodule (ZMod 2) (Fin n → ZMod 2), 0.44 * (n : ℝ) ≤ Module.finrank (ZMod 2) W →
    ∃ 𝓗 : Finset (Fin n → ZMod 2), (∀ x ∈ 𝓗, x ∈ W) ∧ #𝓗 = 4 ∧ ∃ x₀, IsFocal x₀ 𝓗 := by
  classical
  obtain ⟨N, hN⟩ := exists_forall_disjoint_symmDiff
  refine ⟨N, fun n hn W hW => ?_⟩
  let s : (Fin n → ZMod 2) → Finset (Fin n) := fun x => {i | x i = 1}
  have hs : ∀ x y i, (x - y) i ≠ 0 ↔ i ∈ s x ∆ s y := fun x y i => by
    simp only [s, mem_symmDiff, mem_filter, mem_univ, true_and, Pi.sub_apply]
    generalize x i = a
    generalize y i = b
    revert a b
    decide
  have hinj : Function.Injective s := fun x y hxy => funext fun i => by
    by_contra h
    have h1 := (hs x y i).1 (by rwa [Pi.sub_apply, sub_ne_zero])
    rw [hxy, symmDiff_self] at h1
    exact absurd h1 (notMem_empty i)
  let 𝓦 : Finset (Fin n → ZMod 2) := {x | x ∈ W}
  have hc : #𝓦 = 2 ^ Module.finrank (ZMod 2) W := by
    rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card]
  have hd : ∀ {x y}, s x ≠ s y → x - y ≠ 0 := fun h h' => h (by rw [sub_eq_zero.1 h'])
  obtain ⟨A, hA, B, hB, C, hC, D, hD, E, hE, F, hF, h1, h2, h3, h4, h5, h6⟩ :=
    hN n hn (𝓦.image s) (by
    rw [card_image_of_injective _ hinj, hc, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hW)
  have hm : ∀ {A}, A ∈ 𝓦.image s → ∃ x ∈ W, s x = A := fun hA => by
    obtain ⟨x, hx, hxA⟩ := mem_image.1 hA
    exact ⟨x, (mem_filter.1 hx).2, hxA⟩
  obtain ⟨a, ha, rfl⟩ := hm hA
  obtain ⟨b, hb, rfl⟩ := hm hB
  obtain ⟨c, hc, rfl⟩ := hm hC
  obtain ⟨d, hd', rfl⟩ := hm hD
  obtain ⟨e, he, rfl⟩ := hm hE
  obtain ⟨f, hf, rfl⟩ := hm hF
  obtain ⟨𝓗, hH, hH4, hfoc⟩ := exists_isFocal_of_forall_ne (𝓕 := 𝓦) (x₀ := 0)
    (y := ![a - b, c - d, e - f]) (mem_filter.2 ⟨mem_univ _, W.zero_mem⟩)
    (fun j => by
      fin_cases j
      exacts [mem_filter.2 ⟨mem_univ _, W.sub_mem ha hb⟩,
        mem_filter.2 ⟨mem_univ _, W.sub_mem hc hd'⟩,
        mem_filter.2 ⟨mem_univ _, W.sub_mem he hf⟩])
    (fun j => by
      fin_cases j
      exacts [hd h1, hd h2, hd h3])
    (fun i j j' h h' => by
      have k4 := fun h h' => disjoint_left.1 h4 ((hs a b i).1 h) ((hs c d i).1 h')
      have k5 := fun h h' => disjoint_left.1 h5 ((hs a b i).1 h) ((hs e f i).1 h')
      have k6 := fun h h' => disjoint_left.1 h6 ((hs c d i).1 h) ((hs e f i).1 h')
      fin_cases j <;> fin_cases j' <;> first
        | rfl
        | exact absurd h' (k4 h) | exact absurd h (k4 h')
        | exact absurd h' (k5 h) | exact absurd h (k5 h')
        | exact absurd h' (k6 h) | exact absurd h (k6 h'))
    (by simp)
  exact ⟨𝓗, fun x hx => (mem_filter.1 (hH hx)).2, by simpa using hH4, 0, hfoc⟩

end TopComb
