module

public import TopComb.FacetTransversals.Families
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-!
# Gap counts for sets containing no facet

Write the elements of a subset of `[1, n]` in increasing order. In either parity
class of the indices, the pairs of successive elements are disjoint and ordered.
For the even family, `k` such pairs with equal gap in `[1, s]` give a facet.
For the odd family the same is true if each pair is followed by another short gap.

This gives the lower bounds in Theorem 3.6 of I. Novik and H. Zheng, *Transversal
numbers of simplicial polytopes, spheres, and pure complexes*, arXiv:2407.19693.
-/

@[expose] public section

open Finset

namespace TopComb.FacetTransversals

variable {n k s ℓ : ℕ} {A S : Finset ℕ} {a : ℕ → ℕ}

/-- The values outside the first `#S` positions do not enter any gap. -/
private structure IncreasingOn (a : ℕ → ℕ) (S : Finset ℕ) : Prop where
  mem : ∀ i, i < #S → a i ∈ S
  lt : ∀ {i j}, i < j → j < #S → a i < a j

private theorem exists_increasingOn (S : Finset ℕ) : ∃ a, IncreasingOn a S := by
  let a (i : ℕ) := if h : i < #S then S.orderEmbOfFin rfl ⟨i, h⟩ else 0
  refine ⟨a, fun i hi => ?_, fun {i j} hij hj => ?_⟩
  · rw [show a i = _ from dite_eq_left hi]
    exact S.orderEmbOfFin_mem _ _
  · dsimp only [a]
    rw [dite_eq_left (hij.trans hj), dite_eq_left hj]
    exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 hij)

private def gap (a : ℕ → ℕ) (i : ℕ) : ℕ := a (i + 1) - a i

private theorem IncreasingOn.gap_pos (ha : IncreasingOn a S) {i : ℕ}
    (hi : i + 1 < #S) : 0 < gap a i :=
  Nat.sub_pos_of_lt (ha.lt (Nat.lt_succ_self _) hi)

private theorem IncreasingOn.add_gap (ha : IncreasingOn a S) {i : ℕ}
    (hi : i + 1 < #S) : a i + gap a i = a (i + 1) :=
  Nat.add_sub_of_le (ha.lt (Nat.lt_succ_self _) hi).le

/-- The sum of any consecutive block of gaps is bounded by the size of the ground interval. -/
private theorem IncreasingOn.sum_gap_le (ha : IncreasingOn a S) (hS : S ⊆ Icc 1 n)
    (m t : ℕ) (hm : m = 0 ∨ m + t < #S) :
    ∑ i ∈ range m, gap a (i + t) ≤ n := by
  rcases hm with rfl | hm
  · simp
  have tel : (∑ i ∈ range m, gap a (i + t)) + a t = a (m + t) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, add_right_comm, ih (by omega), add_right_comm m 1 t,
        ha.add_gap (by omega)]
  have := (mem_Icc.1 (hS (ha.mem _ hm))).2
  omega

/-- Separate the indices according to parity. Each parity class has at most `k - 1`
elements if it is impossible to choose `k` nonconsecutive indices. -/
private theorem card_le_of_no_separated (G : Finset ℕ)
    (h : ∀ A ⊆ G, #A = k → Separated A 1 → False) : #G ≤ 2 * (k - 1) := by
  have bound (A : Finset ℕ) (hAG : A ⊆ G) (hA : Separated A 1) : #A ≤ k - 1 := by
    by_contra! hc
    obtain ⟨B, hB, hb⟩ := exists_subset_card_eq (show k ≤ #A by omega)
    exact h B (hB.trans hAG) hb (fun i hi j hj => hA i (hB hi) j (hB hj))
  let P (i : ℕ) := i % 2 = 0
  have h₀ := bound (G.filter P) (filter_subset _ _) (by
    intro i hi j hj hij
    have h1 : i % 2 = 0 := (mem_filter.1 hi).2
    have h2 : j % 2 = 0 := (mem_filter.1 hj).2
    omega)
  have h₁ := bound (G.filter (fun i => ¬ P i)) (filter_subset _ _) (by
    intro i hi j hj hij
    have h1 : i % 2 ≠ 0 := (mem_filter.1 hi).2
    have h2 : j % 2 ≠ 0 := (mem_filter.1 hj).2
    omega)
  rw [← card_filter_add_card_filter_not (s := G) P]
  omega

/-- Assemble an even facet from nonconsecutive indices realizing the same gap. -/
private theorem IncreasingOn.facet (ha : IncreasingOn a S) (hS : S ⊆ Icc 1 n)
    (hℓ : ℓ ∈ Icc 1 s) (hcard : #A = k) (hsep : Separated A 1)
    (hA : ∀ i ∈ A, i + 1 < #S ∧ gap a i = ℓ) :
    ∃ E ∈ evenFacets n k s, E ⊆ S ∧
      (∀ x ∈ E, ∃ i ∈ A, x = a i ∨ x = a (i + 1)) ∧ (∀ i ∈ A, a (i + 1) ∈ E) := by
  have hi (i : ℕ) (h : i ∈ A) : i < #S := Nat.lt_of_succ_lt (hA i h).1
  have he (i : ℕ) (h : i ∈ A) : a i + ℓ = a (i + 1) := by
    rw [← (hA i h).2, ha.add_gap (hA i h).1]
  have hc : #(A.image a) = k := by
    rw [← hcard, card_image_iff]
    intro i hi' j hj' hij
    rcases lt_trichotomy i j with h | h | h
    · exact ((ha.lt h (hi j hj')).ne hij).elim
    · exact h
    · exact ((ha.lt h (hi i hi')).ne hij.symm).elim
  have hs : Separated (A.image a) ℓ := by
    intro x hx y hy hxy
    obtain ⟨i, hi', rfl⟩ := mem_image.1 hx
    obtain ⟨j, hj', rfl⟩ := mem_image.1 hy
    have hij : i < j := by
      rcases lt_trichotomy i j with h | rfl | h
      · exact h
      · exact (lt_irrefl _ hxy).elim
      · exact (hxy.not_ge (ha.lt h (hi i hi')).le).elim
    rw [he i hi']
    exact ha.lt (hsep i hi' j hj' hij) (hi j hj')
  let E := pairs (A.image a) ℓ
  have hm : ∀ x ∈ E, ∃ i ∈ A, x = a i ∨ x = a (i + 1) := by
    intro x hx
    rcases mem_union.1 hx with h | h
    · obtain ⟨i, hi', rfl⟩ := mem_image.1 h
      exact ⟨i, hi', .inl rfl⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
      obtain ⟨i, hi', rfl⟩ := mem_image.1 hy
      exact ⟨i, hi', .inr (he i hi')⟩
  have hsub : E ⊆ S := by
    intro x hx
    obtain ⟨i, h, rfl | rfl⟩ := hm x hx
    · exact ha.mem i (hi i h)
    · exact ha.mem _ (hA i h).1
  refine ⟨E, mem_evenFacets.2 ⟨hsub.trans hS, ℓ, hℓ, _, hc, hs, rfl⟩, hsub, hm, ?_⟩
  intro i h
  rw [← he i h]
  exact mem_union.2 (.inr (mem_image_of_mem (· + ℓ) (mem_image_of_mem a h)))

/-- A gap of size `ℓ ≤ s` contributes a deficit of `s + 1 - ℓ`. Each positive
deficit occurs at most `2(k - 1)` times, counting both parities. -/
private theorem IncreasingOn.deficit_sum (ha : IncreasingOn a S) (hS : S ⊆ Icc 1 n)
    (h : ∀ E ∈ evenFacets n k s, ¬ E ⊆ S) :
    ∑ i ∈ range (#S - 1), (s + 1 - gap a i) ≤ (k - 1) * s * (s + 1) := by
  let f (i : ℕ) := s + 1 - gap a i
  let G := range (#S - 1)
  have hf : ∀ i ∈ G, f i ∈ range (s + 1) := by
    intro i hi
    have hi' := mem_range.1 hi
    have := ha.gap_pos (show i + 1 < #S by omega)
    exact mem_range.2 (by unfold f; omega)
  calc
    ∑ i ∈ G, f i = ∑ j ∈ range (s + 1), ∑ i ∈ G with f i = j, f i :=
      (sum_fiberwise_of_maps_to hf f).symm
    _ ≤ ∑ j ∈ range (s + 1), 2 * (k - 1) * j := by
      refine sum_le_sum fun j hj => ?_
      rw [sum_const_nat (m := j) (fun i hi => (mem_filter.1 hi).2)]
      by_cases hj0 : j = 0
      · simp [hj0]
      have hjs := mem_range.1 hj
      have hℓ : s + 1 - j ∈ Icc 1 s := mem_Icc.2 (by omega)
      refine Nat.mul_le_mul_right _ (card_le_of_no_separated _ ?_)
      intro A hA hcard hsep
      have hg : ∀ i ∈ A, i + 1 < #S ∧ gap a i = s + 1 - j := by
        intro i hi
        obtain ⟨hi', hfi⟩ := mem_filter.1 (hA hi)
        have := mem_range.1 hi'
        unfold f at hfi
        omega
      obtain ⟨E, hE, hsub, -⟩ := ha.facet hS hℓ hcard hsep hg
      exact h E hE hsub
    _ = (k - 1) * s * (s + 1) := by
      rw [← mul_sum]
      have hsum := sum_range_id_mul_two (s + 1)
      rw [Nat.add_sub_cancel] at hsum
      calc
        _ = (k - 1) * ((∑ j ∈ range (s + 1), j) * 2) := by ring
        _ = _ := by rw [hsum]; ring

/-- A subset avoiding all even facets of Definition 3.5 of arXiv:2407.19693 has
size at most `n / (s + 1) + ks`, with denominators cleared. -/
theorem card_mul_le_of_no_evenFacets (hS : S ⊆ Icc 1 n) (hk : 0 < k)
    (h : ∀ E ∈ evenFacets n k s, ¬ E ⊆ S) :
    #S * (s + 1) ≤ n + k * s * (s + 1) := by
  by_cases hs : s = 0
  · simpa [hs, Nat.card_Icc] using card_le_card hS
  obtain ⟨a, ha⟩ := exists_increasingOn S
  have hg : ∑ i ∈ range (#S - 1), gap a i ≤ n := by
    simpa using ha.sum_gap_le hS (#S - 1) 0 (by omega)
  have hu : (#S - 1) * (s + 1) ≤ n + (k - 1) * s * (s + 1) := by
    have hsum := Nat.add_le_add hg (ha.deficit_sum hS h)
    rw [← sum_add_distrib] at hsum
    refine le_trans ?_ hsum
    calc
      _ = ∑ _i ∈ range (#S - 1), (s + 1) := by simp
      _ ≤ _ := sum_le_sum fun _ _ => by omega
  calc
    #S * (s + 1) ≤ (#S - 1 + 1) * (s + 1) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ n + (k - 1) * s * (s + 1) + s * (s + 1) := by
      rw [Nat.succ_mul]
      exact Nat.add_le_add hu (Nat.le_mul_of_pos_left _ (by omega))
    _ = n + k * s * (s + 1) := by
      rw [Nat.add_assoc, ← Nat.add_mul, ← Nat.succ_mul, show (k - 1).succ = k by omega]

/-- Among the pairs of successive gaps with sum at most `s + 1`, at most `k - 1`
of each parity can have the same first gap. The last such pair supplies the extra
vertex for the odd facet. -/
private theorem IncreasingOn.short_pair_card (ha : IncreasingOn a S) (hS : S ⊆ Icc 1 n)
    (hk : 0 < k) (h : ∀ E ∈ oddFacets n k s, ¬ E ⊆ S) :
    #{i ∈ range (#S - 2) | gap a i + gap a (i + 1) ≤ s + 1} ≤ 2 * (k - 1) * s := by
  let G := {i ∈ range (#S - 2) | gap a i + gap a (i + 1) ≤ s + 1}
  have hg (i : ℕ) (hi : i ∈ G) :
      i + 2 < #S ∧ gap a i ∈ Icc 1 s ∧ gap a (i + 1) ≤ s := by
    obtain ⟨hi', hgap⟩ := mem_filter.1 hi
    have := mem_range.1 hi'
    have := ha.gap_pos (show i + 1 < #S by omega)
    have := ha.gap_pos (show i + 1 + 1 < #S by omega)
    rw [mem_Icc]
    omega
  calc
    #G = ∑ i ∈ G, (1 : ℕ) := by simp
    _ = ∑ ℓ ∈ Icc 1 s, ∑ i ∈ G with gap a i = ℓ, (1 : ℕ) :=
      (sum_fiberwise_of_maps_to (fun i hi => (hg i hi).2.1) _).symm
    _ ≤ ∑ _ℓ ∈ Icc 1 s, 2 * (k - 1) := by
      refine sum_le_sum fun ℓ hℓ => ?_
      rw [sum_const_nat (m := 1) (fun _ _ => rfl), Nat.mul_one]
      apply card_le_of_no_separated
      intro A hA hcard hsep
      have haG (i : ℕ) (hi : i ∈ A) := hg i (mem_filter.1 (hA hi)).1
      have hgap : ∀ i ∈ A, i + 1 < #S ∧ gap a i = ℓ := fun i hi =>
        ⟨Nat.lt_of_succ_lt (haG i hi).1, (mem_filter.1 (hA hi)).2⟩
      obtain ⟨E, hE, hsub, hem, hend⟩ := ha.facet hS hℓ hcard hsep hgap
      have hne : A.Nonempty := card_pos.1 (by omega)
      let t := A.max' hne
      have ht : t ∈ A := max'_mem A hne
      have htS := (haG t ht).1
      have hz : ∀ x ∈ E, x < a (t + 2) := by
        intro x hx
        obtain ⟨i, hi, hxi⟩ := hem x hx
        have : i ≤ t := le_max' _ _ hi
        rcases hxi with rfl | rfl <;> exact ha.lt (by omega) htS
      have hlast : a (t + 2) ≤ a (t + 1) + s := by
        change a (t + 1 + 1) ≤ _
        have := (haG t ht).2.2
        have := ha.add_gap (show t + 1 + 1 < #S from htS)
        omega
      have he' : insert (a (t + 2)) E ⊆ S := insert_subset_iff.2 ⟨ha.mem _ htS, hsub⟩
      exact h _ (mem_oddFacets.2 ⟨he'.trans hS, E, hE, _, hz,
        ⟨_, hend t ht, hlast⟩, rfl⟩) he'
    _ = 2 * (k - 1) * s := by simp [Nat.card_Icc, Nat.mul_comm]

/-- A subset avoiding all odd facets of Definition 3.5 of arXiv:2407.19693 has
size at most `2n / (s + 2) + 2ks`, with denominators cleared. -/
theorem card_mul_le_of_no_oddFacets (hS : S ⊆ Icc 1 n) (hk : 0 < k)
    (h : ∀ E ∈ oddFacets n k s, ¬ E ⊆ S) :
    #S * (s + 2) ≤ 2 * n + 2 * k * s * (s + 2) := by
  by_cases hs : s = 0
  · have hc : #S ≤ n := by simpa [Nat.card_Icc] using card_le_card hS
    simp [hs]
    omega
  obtain ⟨a, ha⟩ := exists_increasingOn S
  let G := range (#S - 2)
  let w (i : ℕ) := gap a i + gap a (i + 1)
  have hw : ∑ i ∈ G, w i ≤ 2 * n := by
    have h₀ := ha.sum_gap_le hS (#S - 2) 0 (by omega)
    have h₁ := ha.sum_gap_le hS (#S - 2) 1 (by omega)
    rw [Nat.two_mul]
    unfold w
    rw [sum_add_distrib]
    exact Nat.add_le_add h₀ h₁
  have he : (∑ i ∈ G, if w i ≤ s + 1 then s + 2 else 0) ≤
      2 * (k - 1) * s * (s + 2) := by
    rw [← sum_filter, sum_const_nat (m := s + 2) (fun _ _ => rfl)]
    exact Nat.mul_le_mul_right _ (ha.short_pair_card hS hk h)
  have hu : (#S - 2) * (s + 2) ≤ 2 * n + 2 * (k - 1) * s * (s + 2) := by
    have hsum := Nat.add_le_add hw he
    rw [← sum_add_distrib] at hsum
    refine le_trans ?_ hsum
    calc
      _ = ∑ _i ∈ G, (s + 2) := by simp [G]
      _ ≤ _ := sum_le_sum fun _ _ => by split <;> omega
  calc
    #S * (s + 2) ≤ (#S - 2 + 2) * (s + 2) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2 * n + 2 * (k - 1) * s * (s + 2) + 2 * s * (s + 2) := by
      rw [Nat.add_mul]
      exact Nat.add_le_add hu (Nat.mul_le_mul_right _ (by omega))
    _ = 2 * n + 2 * k * s * (s + 2) := by
      conv_rhs => rw [show k = k - 1 + 1 by omega]
      ring

end TopComb.FacetTransversals
