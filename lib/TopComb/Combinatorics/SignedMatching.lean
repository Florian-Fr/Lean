module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Matchings for signed probability matrices

A nonnegative square matrix with probability rows and column sums at most one has a positive
transversal. The signed version permits a positive and negative entry in the same position, but
forbids positive and negative entries in different rows of a column. Equal nonnegative signed
column sums then imply a positive transversal. This is the finite matching argument used for the
colorful antipodal covering theorem of arXiv:2309.14539.
-/

open scoped BigOperators

namespace TopComb

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A row-stochastic square matrix with column sums at most one has a positive transversal.
This consequence of Hall's marriage theorem is used for Theorem 3.3 of arXiv:2309.14539. -/
theorem exists_perm_pos_of_row_sum_eq_one_col_sum_le_one
    (a : ι → ι → ℝ) (ha : ∀ i j, 0 ≤ a i j)
    (hrow : ∀ i, ∑ j, a i j = 1) (hcol : ∀ j, ∑ i, a i j ≤ 1) :
    ∃ π : Equiv.Perm ι, ∀ i, 0 < a i (π i) := by
  classical
  let f (i : ι) : Finset ι := Finset.univ.filter (fun j => 0 < a i j)
  have hHall (s : Finset ι) : s.card ≤ (s.biUnion f).card := by
    let L := s.biUnion f
    have hrowL (i : ι) (hi : i ∈ s) : ∑ j ∈ L, a i j = 1 := by
      rw [← hrow i]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      apply le_antisymm _ (ha i j)
      by_contra hn
      have hp : 0 < a i j := lt_of_not_ge hn
      exact hj (Finset.mem_biUnion.mpr ⟨i, hi, by simp [f, hp]⟩)
    have hmass : (s.card : ℝ) ≤ L.card := by
      calc
        (s.card : ℝ) = ∑ i ∈ s, ∑ j ∈ L, a i j := by
          calc
            _ = ∑ i ∈ s, (1 : ℝ) := by simp
            _ = _ := Finset.sum_congr rfl (fun i hi => (hrowL i hi).symm)
        _ = ∑ j ∈ L, ∑ i ∈ s, a i j := Finset.sum_comm
        _ ≤ ∑ j ∈ L, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => ha i j)).trans (hcol j)
        _ = L.card := by simp
    exact_mod_cast hmass
  obtain ⟨g, hg, hgf⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' f).mp hHall
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), fun i => ?_⟩
  exact (Finset.mem_filter.mp (hgf i)).2

/-- Equal nonnegative signed column sums and the exclusion of opposite signs in distinct rows
force a positive transversal (the matching step for Theorem 3.3 of arXiv:2309.14539). -/
theorem exists_perm_pos_of_signed_row_col_sums [Nonempty ι]
    (p q : ι → ι → ℝ) (hp : ∀ i j, 0 ≤ p i j) (hq : ∀ i j, 0 ≤ q i j)
    (hrow : ∀ i, ∑ j, (p i j + q i j) = 1)
    (hopp : ∀ i k j, i ≠ k → 0 < p i j → q k j = 0)
    (t : ℝ) (ht : 0 ≤ t) (hcol : ∀ j, ∑ i, (p i j - q i j) = t) :
    ∃ π : Equiv.Perm ι, ∀ i, 0 < p i (π i) := by
  classical
  have ht1 : t ≤ 1 := by
    have hsum : (Fintype.card ι : ℝ) * t ≤ Fintype.card ι := by
      calc
        (Fintype.card ι : ℝ) * t = ∑ j, ∑ i, (p i j - q i j) := by
          simp [hcol]
        _ = ∑ i, ∑ j, (p i j - q i j) := Finset.sum_comm
        _ ≤ ∑ i, ∑ j, (p i j + q i j) := by
          apply Finset.sum_le_sum
          intro i _
          exact Finset.sum_le_sum fun j _ => by linarith [hq i j]
        _ = Fintype.card ι := by simp [hrow]
    have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    nlinarith
  have hpos_of_neg (i j : ι) (hqi : 0 < q i j) : 0 < p i j := by
    have hsumq : 0 < ∑ k, q k j :=
      hqi.trans_le (Finset.single_le_sum (fun k _ => hq k j) (Finset.mem_univ i))
    have hsump : 0 < ∑ k, p k j := by
      have he := hcol j
      rw [Finset.sum_sub_distrib] at he
      linarith
    obtain ⟨k, _, hpk⟩ := Finset.sum_pos_iff_of_nonneg (fun k _ => hp k j) |>.mp hsump
    by_cases hk : k = i
    · simpa [hk] using hpk
    · exact False.elim (hqi.ne' (hopp k i j hk hpk))
  have hexclusive (i k j : ι) (hik : i ≠ k) (hqi : 0 < q i j) : p k j = 0 := by
    apply le_antisymm _ (hp k j)
    by_contra hn
    exact hqi.ne' (hopp k i j hik.symm (lt_of_not_ge hn))
  let Bad (i : ι) : Prop := ∃ j, 0 < q i j
  choose c hc using (fun i : {i // Bad i} => i.2)
  have hcpos (i : {i // Bad i}) : 0 < p i.1 (c i) := hpos_of_neg _ _ (hc i)
  have hcinj : Function.Injective c := by
    intro i k hik
    apply Subtype.ext
    by_contra hne
    have hz := hexclusive i.1 k.1 (c i) hne (hc i)
    rw [hik] at hz
    exact (hcpos k).ne' hz
  let a (i j : ι) : ℝ := if hi : Bad i then if j = c ⟨i, hi⟩ then 1 else 0 else p i j
  have ha (i j : ι) : 0 ≤ a i j := by
    unfold a
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact hp i j
  have harow (i : ι) : ∑ j, a i j = 1 := by
    by_cases hi : Bad i
    · have he : ∑ j, a i j = a i (c ⟨i, hi⟩) := by
        apply Finset.sum_eq_single (c ⟨i, hi⟩)
        · intro j _ hj
          simp [a, hi, hj]
        · simp
      rw [he]
      simp [a, hi]
    · have hqi : ∀ j, q i j = 0 := by
        intro j
        exact le_antisymm (le_of_not_gt (fun h => hi ⟨j, h⟩)) (hq i j)
      simpa [a, hi, hqi] using hrow i
  have hacol (j : ι) : ∑ i, a i j ≤ 1 := by
    by_cases hselected : ∃ i : {i // Bad i}, c i = j
    · obtain ⟨k, hk⟩ := hselected
      have hsingle : ∀ i, i ≠ k.1 → a i j = 0 := by
        intro i hik
        by_cases hi : Bad i
        · have hne : j ≠ c ⟨i, hi⟩ := by
            intro he
            have e := hcinj (hk.trans he)
            exact hik (congrArg Subtype.val e).symm
          simp [a, hi, hne]
        · have hz := hexclusive k.1 i j hik.symm (hk ▸ hc k)
          simp [a, hi, hz]
      have he : ∑ i, a i j = a k.1 j :=
        Finset.sum_eq_single k.1 (fun i _ hi => hsingle i hi) (by simp)
      rw [he]
      simp [a, k.2, hk]
    · have hsel : ∀ i (hi : Bad i), j ≠ c ⟨i, hi⟩ := by
        intro i hi h
        exact hselected ⟨⟨i, hi⟩, h.symm⟩
      by_cases hneg : ∃ k, 0 < q k j
      · obtain ⟨k, hk⟩ := hneg
        have hazero (i : ι) : a i j = 0 := by
          by_cases hi : Bad i
          · simp [a, hi, hsel i hi]
          · have hik : i ≠ k := by rintro rfl; exact hi ⟨j, hk⟩
            have hz := hexclusive k i j hik.symm hk
            simp [a, hi, hz]
        simp [hazero]
      · have hqzero (i : ι) : q i j = 0 :=
          le_antisymm (le_of_not_gt (fun h => hneg ⟨i, h⟩)) (hq i j)
        have hle (i : ι) : a i j ≤ p i j := by
          by_cases hi : Bad i
          · simpa [a, hi, hsel i hi] using hp i j
          · simp [a, hi]
        have hsum : ∑ i, p i j = t := by simpa [hqzero] using hcol j
        exact (Finset.sum_le_sum (fun i _ => hle i)).trans (hsum.le.trans ht1)
  obtain ⟨π, hπ⟩ := exists_perm_pos_of_row_sum_eq_one_col_sum_le_one a ha harow hacol
  refine ⟨π, fun i => ?_⟩
  by_cases hi : Bad i
  · have he : π i = c ⟨i, hi⟩ := by
      by_contra hn
      simpa [a, hi, hn] using hπ i
    simpa [he] using hcpos ⟨i, hi⟩
  · simpa [a, hi] using hπ i

end TopComb
