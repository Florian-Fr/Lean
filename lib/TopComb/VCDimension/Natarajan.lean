module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Tactic.Ring

/-!
# The Sauer lemma for the Natarajan dimension

A set `H` of words `Fin l → A` *Natarajan shatters* a set of coordinates if there are two words `y`,
`z` on these coordinates that differ at each of them, such that every choice between `y` and `z` at
each coordinate is the restriction of a word in `H`.

* `TopComb.VCDimension.card_le_sum_choose_mul_choose_two_pow`: if `H` shatters no set of `k`
  coordinates in this sense, then `#H ≤ ∑ i < k, C(l, i) C(|A|, 2) ^ i`.

The proof is by induction on `l`. A word on the last `l` coordinates with `m ≥ 1` extensions in `H`
is counted once, and once more for each of the `C(m, 2) ≥ m - 1` pairs of extensions.

Source: D. Haussler, P. M. Long, *A generalization of Sauer's lemma*, J. Combin. Theory Ser. A 71
(1995), 219–240; used in M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with
tolerance*, arXiv:2612.30206, Section 6.
-/

@[expose] public section

open Finset

namespace TopComb.VCDimension

private theorem le_one_add_choose_two (m : ℕ) : m ≤ 1 + m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m
    · simp
    · rw [Nat.choose_succ_succ' (m + 1) 1, Nat.choose_one_right]
      omega

private theorem sum_choose_succ (l k c : ℕ) :
    ∑ i ∈ range (k + 1), (l + 1).choose i * c ^ i =
      ∑ i ∈ range (k + 1), l.choose i * c ^ i + c * ∑ i ∈ range k, l.choose i * c ^ i := by
  rw [sum_range_succ', sum_range_succ' (fun i => l.choose i * c ^ i), mul_sum, add_right_comm,
    ← sum_add_distrib]
  simp only [Nat.choose_zero_right]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.choose_succ_succ']
  ring

variable {A : Type*} [Fintype A]

/-- The words on the last `l` coordinates, and for each pair of letters the words for which both
letters give an extension in `H`. -/
private theorem card_le_card_image_tail_add [DecidableEq A] {l : ℕ}
    (H : Finset (Fin (l + 1) → A)) :
    #H ≤ #(H.image Fin.tail) + ∑ P ∈ powersetCard 2 (univ : Finset A),
      #{h ∈ H.image Fin.tail | ∀ a ∈ P, (Fin.cons a h : Fin (l + 1) → A) ∈ H} := by
  let F : (Fin l → A) → Finset A := fun h => {a | (Fin.cons a h : Fin (l + 1) → A) ∈ H}
  have h1 : #H = ∑ h ∈ H.image Fin.tail, #(F h) := by
    rw [card_eq_sum_card_image Fin.tail H]
    refine sum_congr rfl fun h _ => ?_
    refine card_bij' (fun g _ => g 0) (fun a _ => Fin.cons a h) ?_ ?_ ?_ ?_
    · intro g hg
      obtain ⟨hg, rfl⟩ := mem_filter.1 hg
      simpa [F, Fin.cons_self_tail] using hg
    · intro a ha
      simpa [F] using ha
    · intro g hg
      obtain ⟨-, rfl⟩ := mem_filter.1 hg
      exact Fin.cons_self_tail g
    · intro a _
      simp
  have h2 : ∑ P ∈ powersetCard 2 (univ : Finset A),
      #{h ∈ H.image Fin.tail | ∀ a ∈ P, (Fin.cons a h : Fin (l + 1) → A) ∈ H} =
      ∑ h ∈ H.image Fin.tail, (#(F h)).choose 2 := by
    refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (P : Finset A) h => ∀ a ∈ P, (Fin.cons a h : Fin (l + 1) → A) ∈ H)).trans ?_
    refine sum_congr rfl fun h _ => ?_
    rw [← card_powersetCard]
    congr 1
    ext P
    simp [bipartiteBelow, mem_powersetCard, F, subset_iff, and_comm]
  rw [h1, h2, card_eq_sum_ones, ← sum_add_distrib]
  exact sum_le_sum fun h _ => le_one_add_choose_two _

/-- **The Sauer lemma for the Natarajan dimension** (D. Haussler, P. M. Long): let `H` be a set of
words of length `l` over a finite alphabet `A`. Suppose that for all `k` coordinates and all words
`y`, `z` on them that differ at every coordinate, some choice between `y` and `z` at each coordinate
is not the restriction of a word in `H`. Then `#H ≤ ∑ i < k, C(l, i) C(|A|, 2) ^ i`. For
`k = v + 1` the hypothesis says that the Natarajan dimension of `H` is at most `v`. -/
theorem card_le_sum_choose_mul_choose_two_pow {l k : ℕ} (H : Finset (Fin l → A))
    (hH : ∀ (W : Fin k ↪ Fin l) (y z : Fin k → A), (∀ i, y i ≠ z i) →
      ∃ e : Fin k → Bool, ∀ h ∈ H, ∃ i, h (W i) ≠ if e i then y i else z i) :
    #H ≤ ∑ i ∈ range k, l.choose i * ((Fintype.card A).choose 2) ^ i := by
  classical
  induction l generalizing k with
  | zero =>
    rcases k with _ | k
    · obtain ⟨e, he⟩ := hH (Function.Embedding.refl _) Fin.elim0 Fin.elim0 fun i => i.elim0
      have : H = ∅ := eq_empty_of_forall_notMem fun h hh => (he h hh).choose.elim0
      simp [this]
    · rw [sum_range_succ']
      refine (card_le_univ H).trans ?_
      simp
  | succ l ih =>
    rcases k with _ | k
    · obtain ⟨e, he⟩ := hH ⟨Fin.elim0, fun i => i.elim0⟩ Fin.elim0 Fin.elim0 fun i => i.elim0
      have : H = ∅ := eq_empty_of_forall_notMem fun h hh => (he h hh).choose.elim0
      simp [this]
    rw [sum_choose_succ]
    refine (card_le_card_image_tail_add H).trans (add_le_add (ih _ fun W y z hyz => ?_) ?_)
    · obtain ⟨e, he⟩ := hH (W.trans (Fin.succEmb l)) y z hyz
      refine ⟨e, fun h hh => ?_⟩
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hh
      exact he g hg
    · refine (sum_le_card_nsmul _ _ _ fun P hP => ih (k := k) _ fun W y z hyz => ?_).trans_eq
        (by rw [card_powersetCard, card_univ, smul_eq_mul])
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hP).2
      let W' : Fin (k + 1) ↪ Fin (l + 1) :=
        ⟨Fin.cons 0 fun i => (W i).succ, Fin.cons_injective_iff.2
          ⟨by simp [Fin.succ_ne_zero], (Fin.succ_injective l).comp W.injective⟩⟩
      obtain ⟨e, he⟩ := hH W' (Fin.cons a y) (Fin.cons b z)
        (Fin.cases (by simpa using hab) (by simpa using hyz))
      refine ⟨Fin.tail e, fun h hh => ?_⟩
      have hh' := (mem_filter.1 hh).2
      obtain ⟨i, hi⟩ := he (Fin.cons (if e 0 then a else b) h) (hh' _ (by split <;> simp))
      induction i using Fin.cases with
      | zero => exact (hi (by simp [W'])).elim
      | succ i => exact ⟨i, hi⟩

end TopComb.VCDimension
