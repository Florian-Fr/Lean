module

public import TverbergConstraints.LabeledBMZ
public import TopComb.ColoredTverberg.Corollaries
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Disjoint multicolored simplices

Bárány and Larman, *A colored version of Tverberg's theorem*, p. 315, in part: the line
for all `r` (i), and `r = 2` in every dimension (iii). Their planar theorem (ii) is covered
only when `r + 1` is prime; the planar theorem for arbitrary `r` is not formalized.
For the line, sorting one color in increasing order and the other in
decreasing order suffices. For `r + 1` prime the prime-successor corollary
of optimal colored Tverberg works in every dimension. This includes `r = 2`.
-/

noncomputable section

open Finset TopComb

namespace TverbergConstraints

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

variable {α : Type*} {r d k : ℕ}

/-- Disjoint transversals require at least one label of each color per part. -/
theorem transversal_size_bound (S : Finset α) (col : α → Fin k) (A : Fin r → Finset α)
    (hs : ∀ i, A i ⊆ S) (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hA : ∀ i c, ((A i).filter fun x => col x = c).card = 1) :
    (∀ c, r ≤ (S.filter fun x => col x = c).card) ∧ r * k ≤ S.card := by
  classical
  have hc (c) : r ≤ (S.filter fun x => col x = c).card := by
    have hex : ∀ i, ∃ x ∈ A i, col x = c := by
      intro i
      obtain ⟨x, hx⟩ := one_le_card.mp (hA i c).ge
      exact ⟨x, mem_filter.mp hx⟩
    choose f hf hcol using hex
    have hinj : Set.InjOn f (↑(univ : Finset (Fin r)) : Set (Fin r)) := by
      intro i _ j _ he
      by_contra h
      exact disjoint_left.mp (hd i j h) (hf i) (he.symm ▸ hf j)
    simpa using card_le_card_of_injOn (s := univ) (t := S.filter fun x => col x = c)
      f (fun i _ => mem_filter.mpr ⟨hs i (hf i), hcol i⟩) hinj
  refine ⟨hc, ?_⟩
  rw [card_eq_sum_card_fiberwise (f := col) (t := univ) (fun _ _ => mem_univ _)]
  simpa [mul_comm] using sum_le_sum (s := univ) (fun c _ => hc c)

/-- Complete transversals for `r + 1` prime. For `d = 2` this gives the
prime-successor cases of Bárány–Larman (ii). -/
theorem complete_transversals_of_succ_prime (hr : Nat.Prime (r + 1))
    (S : Finset α) (p : α → E d) (col : α → Fin (d + 1))
    (hcard : ∀ c, r ≤ (S.filter fun x => col x = c).card) :
    ∃ A : Fin r → Finset α, (∀ i, A i ⊆ S) ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i, (A i).card = d + 1) ∧ (∀ i c, ((A i).filter fun x => col x = c).card = 1) ∧
      (⋂ i, convexHull ℝ (p '' (A i : Set α))).Nonempty := by
  classical
  have hr' : 0 < r := by have := hr.two_le; omega
  choose T hT hTc using fun c => exists_subset_card_eq (hcard c)
  let U := univ.biUnion T
  have hU : U ⊆ S := by
    intro x hx
    obtain ⟨c, -, hxc⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp (hT c hxc)).1
  have hcount (c) : (U.filter fun x => col x = c).card = r := by
    have he : (U.filter fun x => col x = c) = T c := by
      ext x
      rw [mem_filter]
      constructor
      · rintro ⟨h, rfl⟩
        obtain ⟨c', -, hxc⟩ := mem_biUnion.mp h
        rwa [(mem_filter.mp (hT c' hxc)).2]
      · intro h
        exact ⟨mem_biUnion.mpr ⟨c, mem_univ _, h⟩, (mem_filter.mp (hT c h)).2⟩
    rw [he, hTc]
  have hsize : U.card = r * (d + 1) := by
    rw [card_eq_sum_card_fiberwise (f := col) (t := univ) (fun _ _ => mem_univ _)]
    simp [hcount, mul_comm]
  have hpos : U.card ≠ 0 := by rw [hsize]; positivity
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  obtain ⟨e, he⟩ := simplex_labeling hN
  have hcol (c) : (univ.filter fun x => (col ∘ e) x = c).card ≤ r + 1 - 1 := by
    have hc := hcount c
    rw [← he, filter_map, card_map] at hc
    exact hc.le
  have htv (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
      ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ ∧
        ∀ i, Set.InjOn (col ∘ e) (σ i : Set (Fin (N + 1))) := by
    obtain ⟨σ, hσ, hd, hm⟩ := colored_tverberg_of_succ_prime hr
      (hN.symm.trans hsize) (col ∘ e) hcol f (hf.mono fun _ hx => ⟨hx.1, hx.2.1⟩)
    exact ⟨σ, ⟨fun i => (hσ i).1, hd, hm⟩, fun i => (hσ i).2⟩
  obtain ⟨σ, hs, -, hd, hi, y, hy⟩ := affine_rainbow_hulls U p col e he htv
  obtain ⟨A, hsub, hu, hdisj, -, hA⟩ := rainbow_partition_extension hr' U col
    (fun c => (hcount c).le) σ hs hd hi
  have hfull (i c) := hA i c (hcount c)
  refine ⟨A, ?_, hdisj, ?_, hfull, y, Set.mem_iInter.mpr fun i => ?_⟩
  · intro i x hx
    apply hU
    change x ∈ (U : Set α)
    rw [← hu]
    exact Set.mem_iUnion.mpr ⟨i, hx⟩
  · intro i
    rw [card_eq_sum_card_fiberwise (f := col) (t := univ) (fun _ _ => mem_univ _)]
    simp [hfull]
  · exact convexHull_mono (Set.image_mono (show (σ i : Set α) ⊆ A i from hsub i))
      (Set.mem_iInter.mp hy i)

/-- Bárány–Larman (iii). Two labels of each color suffice in any dimension. -/
theorem barany_larman_two (S : Finset α) (p : α → E d) (col : α → Fin (d + 1))
    (hcard : ∀ c, 2 ≤ (S.filter fun x => col x = c).card) :
    ∃ A : Fin 2 → Finset α, (∀ i, A i ⊆ S) ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i, (A i).card = d + 1) ∧ (∀ i c, ((A i).filter fun x => col x = c).card = 1) ∧
      (⋂ i, convexHull ℝ (p '' (A i : Set α))).Nonempty :=
  complete_transversals_of_succ_prime Nat.prime_three S p col hcard

/-- Bárány–Larman (i). Oppositely ordered colors give disjoint pairs
whose intervals share the largest of their left endpoints. -/
theorem barany_larman_line (hr : 0 < r) (S : Finset α) (p : α → ℝ) (col : α → Fin 2)
    (hcard : ∀ c, r ≤ (S.filter fun x => col x = c).card) :
    ∃ A : Fin r → Finset α, (∀ i, A i ⊆ S) ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i, (A i).card = 2) ∧ (∀ i c, ((A i).filter fun x => col x = c).card = 1) ∧
      (⋂ i, convexHull ℝ (p '' (A i : Set α))).Nonempty := by
  classical
  have hex (c) : ∃ f : Fin r → α, Function.Injective f ∧
      (∀ i, f i ∈ S) ∧ ∀ i, col (f i) = c := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin r) ≤ Fintype.card ↥(S.filter fun x => col x = c) by
        simpa using hcard c)
    refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, ?_, ?_⟩
    · exact fun i => (mem_filter.mp (e i).property).1
    · exact fun i => (mem_filter.mp (e i).property).2
  obtain ⟨a, ha, hs, hc⟩ := hex 0
  obtain ⟨b, hb, ht, he⟩ := hex 1
  let x := a ∘ Tuple.sort (p ∘ a)
  let y := b ∘ Tuple.sortDesc (p ∘ b)
  have hx : Function.Injective x := ha.comp (Tuple.sort _).injective
  have hy : Function.Injective y := hb.comp (Tuple.sortDesc _).injective
  have hxc (i) : col (x i) = 0 := hc _
  have hyc (i) : col (y i) = 1 := he _
  have hxy (i j) : x i ≠ y j := by
    intro h
    have hh := hxc i
    rw [h, hyc] at hh
    contradiction
  have hmx : Monotone (p ∘ x) := Tuple.monotone_sort (p ∘ a)
  have hmy : Antitone (p ∘ y) := Tuple.antitone_sortDesc (p ∘ b)
  let A (i) : Finset α := {x i, y i}
  refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact insert_subset (hs _) (singleton_subset_iff.mpr (ht _))
  · intro i j hij
    simp [A, hxy, (hxy i j).symm, hx.ne hij.symm, hy.ne hij.symm]
  · intro i
    simp [A, hxy]
  · intro i c
    fin_cases c <;> simp [A, filter_insert, filter_singleton, hxc, hyc]
  · obtain ⟨m, -, hm⟩ := exists_max_image (univ : Finset (Fin r))
      (fun i => min (p (x i)) (p (y i))) ⟨⟨0, hr⟩, mem_univ _⟩
    refine ⟨min (p (x m)) (p (y m)), Set.mem_iInter.mpr fun i => ?_⟩
    simp only [A, coe_insert, coe_singleton, Set.image_insert_eq, Set.image_singleton,
      convexHull_pair, segment_eq_Icc']
    refine ⟨hm i (mem_univ i), ?_⟩
    rcases le_total m i with mi | im
    · exact (min_le_left _ _).trans ((hmx mi).trans (le_max_left _ _))
    · exact (min_le_right _ _).trans ((hmy im).trans (le_max_right _ _))

end TverbergConstraints
