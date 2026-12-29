module

public import TopComb.ColourfulDepth.Incidence
public import Mathlib.Tactic.Ring

/-!
# Counting the selected pieces

The weight of a piece is the number of colours it covers, increased to two for a
non-umbrella covering a single colour. The extra weight comes from disjoint umbrellas of
the same colour (arXiv:1402.3413, proof of Theorem 2).
-/

@[expose] public section
noncomputable section
namespace TopComb.ColourfulDepth
open Finset Function
open scoped Classical

variable {n : ℕ} {f : System n} {i a : Fin n}

theorem split_sum {P S : Finset (Fin n)} (h : P ⊆ S) {g : Fin n → ℤ} {t : ℤ}
    (ht : ∀ b ∈ S \ P, t ≤ g b) :
    (∑ b ∈ P, g b) + (S.card - (P.card : ℤ)) * t ≤ ∑ b ∈ S, g b := by
  have hs := sum_le_sum ht
  rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)] at hs
  have hdis : Disjoint (S \ P) P := disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2
  have he := sum_union hdis (f := g)
  rw [sdiff_union_of_subset h] at he
  rw [he, add_comm]
  exact add_le_add_left hs _

private theorem arithmetic {n k u m p t d l z : ℤ} (hk : k ≤ n) (ht : 1 ≤ t)
    (ht' : t ≤ n - 2) (hu : k - 1 ≤ u) (hp : 2*m - p ≤ u)
    (hd : d + (n - m)*t ≤ z) (he : u*(n-2)+2*m ≤ d+l)
    (hl : l+1 ≤ t+p+(m-p)*t) : k*(n-2)+2 ≤ z := by
  have e := mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr hu)
  have e' := mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ u-k+n-2*m+p)
  linarith

/-- The estimate obtained by summing degrees and incidences with the selected pieces.
The last hypothesis bounds the total number of incidences among umbrella pieces. -/
theorem sum_bound {O P : Finset (Fin n)} (hP : P ⊆ O) (u : Fin n → ℕ)
    (ht : 1 ≤ size (slice f i a)) (ht' : size (slice f i a) ≤ n - (2 : ℤ))
    (ha : ∀ b, size (slice f i a) ≤ size (slice f i b))
    (hu : (covered f).card ≤ (∑ b ∈ O, u b) + 1)
    (hpos : ∀ b ∈ P, 1 ≤ u b) (h2 : ∀ b ∈ O \ P, 2 ≤ u b)
    (hw : ∀ b ∈ O, (u b : ℤ) * (n - (2 : ℤ)) + 2 ≤ size (piece f i a b))
    (hl : (∑ b ∈ P, (links f i a b).card) + 1 ≤ (edges (slice f i a)).card + P.card) :
    ((covered f).card : ℤ) * (n - (2 : ℤ)) + 2 ≤ size f := by
  let t := size (slice f i a)
  let v (b : Fin n) := size (slice f i b)
  let l (b : Fin n) : ℤ := (links f i a b).card
  have hu' : ((covered f).card : ℤ) ≤ (∑ b ∈ O, (u b : ℤ)) + 1 := by
    exact_mod_cast hu
  have hd := split_sum (subset_univ O) (g := v) (t := t) (fun b _ => ha b)
  rw [card_univ, Fintype.card_fin, show (∑ b, v b) = size f from (size_eq f i).symm] at hd
  have hu2 := split_sum hP (g := fun b => (u b : ℤ)) (t := 2)
    (fun b hb => by exact_mod_cast h2 b hb)
  have hu1 : ∑ _b ∈ P, (1 : ℤ) ≤ ∑ b ∈ P, (u b : ℤ) :=
    sum_le_sum fun b hb => by exact_mod_cast hpos b hb
  simp only [sum_const, nsmul_eq_mul, mul_one] at hu1
  have he := sum_le_sum (s := O) fun b hb => (hw b hb).trans (size_piece_le f i a b)
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul] at he
  have hl' : (∑ b ∈ P, l b) + 1 ≤ t + P.card := by
    unfold t size l
    exact_mod_cast hl
  have hl2 := split_sum hP (g := fun b => -l b) (t := -t) fun b _ =>
    neg_le_neg (Int.ofNat_le.mpr (card_le_card (filter_subset _ _)))
  rw [sum_neg_distrib, sum_neg_distrib] at hl2
  refine arithmetic (n := n) (k := (covered f).card) (u := ∑ b ∈ O, (u b : ℤ))
    (m := O.card) (p := P.card) (t := t) (l := ∑ b ∈ O, l b)
    (by exact_mod_cast card_le_univ (covered f) |>.trans (Fintype.card_fin n).le)
    ht ht' (by linarith) (by linarith) hd ?_ (by linarith)
  dsimp [v, l]
  linarith

end TopComb.ColourfulDepth
