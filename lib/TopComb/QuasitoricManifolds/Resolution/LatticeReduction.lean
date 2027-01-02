module

public import TopComb.QuasitoricManifolds.Resolution.LatticeVectors
public import TopComb.QuasitoricManifolds.Resolution.LabelledLinks

/-!
# Reduction of the determinants of a labelled incidence family

Let the labels of a labelled incidence family be primitive integral vectors, and let the labels of
every cell have a determinant that is not zero. Truncations whose labels are primitive vectors in
the fundamental parallelepipeds of the cells make all determinants equal to `±1`. Pairs of
distinguished numbers whose labels are a part of a basis are never truncated.

## Main definitions

* `TopComb.QuasitoricManifolds.LatticeStep`: truncations of sets with at least two elements that are
  not contained in a pair of distinguished numbers.
* `TopComb.QuasitoricManifolds.latticeWeight`: the sum of `(d + 1) ^ D(I)` over the cells `I`, where
  `D(I)` is the absolute value of the determinant.

## Main results

* `TopComb.QuasitoricManifolds.exists_latticeSteps`: the reduction.

## References

* Dj. Baralić, R. Škrekovski, *Upper bound 2ⁿ − 1 for chromatic number of orbit polytope of a small
  cover is attained for every n ≥ 4*, arXiv:2611.31219, Theorem 11.
* W. Fulton, *Introduction to toric varieties*, Princeton University Press, 1993, Section 2.6.
-/

@[expose] public section

open Finset Module Relation

namespace TopComb.QuasitoricManifolds

open LabelledFamily

variable {d : ℕ} {U : Type*}

/-- **Truncations for the lattice**: the set `S` has at least two elements, lies in a cell, and is
not contained in a pair of elements of `A`. The label is arbitrary. -/
def LatticeStep (A : Finset ℕ) (s t : LabelledFamily U) : Prop :=
  ∃ (S : Finset ℕ) (w : ℕ) (μ : U), 2 ≤ S.card ∧ (∃ I ∈ s.cells, S ⊆ I) ∧
    (∀ a ∈ A, ∀ b ∈ A, ¬ S ⊆ {a, b}) ∧ w ∉ s.ground ∧ t = s.truncate S w μ

/-- The numbers in use stay in use, and the labels do not change. -/
theorem latticeSteps_label_eq {A : Finset ℕ} {s t : LabelledFamily U}
    (h : ReflTransGen (LatticeStep A) s t) :
    s.ground ⊆ t.ground ∧ ∀ i ∈ s.ground, t.label i = s.label i := by
  induction h with
  | refl => exact ⟨subset_rfl, fun _ _ => rfl⟩
  | tail _ h ih =>
    obtain ⟨S, w, μ, -, -, -, hw, rfl⟩ := h
    refine ⟨ih.1.trans (subset_insert _ _), fun i hi => ?_⟩
    rw [label_truncate_of_ne (by rintro rfl; exact hw (ih.1 hi)), ih.2 i hi]

/-- **Pairs of distinguished numbers stay in a cell.** -/
theorem latticeSteps_exists_pair_subset {A : Finset ℕ} {s t : LabelledFamily U}
    (h : ReflTransGen (LatticeStep A) s t) {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hab : ∃ I ∈ s.cells, {a, b} ⊆ I) : ∃ I ∈ t.cells, {a, b} ⊆ I := by
  induction h with
  | refl => exact hab
  | tail _ h ih =>
    obtain ⟨S, w, μ, -, -, hS, -, rfl⟩ := h
    exact exists_subset_cell_truncate (hS a ha b hb) ih

/-- The sum over a union is at most the sum of the sums. -/
theorem sum_biUnion_le_sum_sum {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → Finset β)
    (f : β → ℕ) : ∑ x ∈ s.biUnion g, f x ≤ ∑ a ∈ s, ∑ x ∈ g a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (Nat.le_add_right _ _).trans ((sum_union_inter (f := f)).le.trans
      (Nat.add_le_add_left ih _))

/-- The weight that decreases under the reduction. -/
noncomputable def latticeWeight (s : LabelledFamily (Fin d → ℤ)) : ℕ :=
  ∑ I ∈ s.cells, (d + 1) ^ facetDet s.label I

/-- The determinant of a cell depends only on the labels of its elements. -/
theorem facetDet_congr {l l' : ℕ → Fin d → ℤ} {I : Finset ℕ} (h : ∀ i ∈ I, l i = l' i) :
    facetDet l I = facetDet l' I := by
  classical
  unfold facetDet
  split_ifs with hI
  · congr 2
    ext k j
    exact congrFun (h _ (Subtype.property ((I.equivFinOfCardEq hI).symm k))) j
  · rfl

/-- **The reduction of the determinants.** Let the labels be primitive, and let the determinants of
all cells be different from zero. Let the labels of any two different distinguished numbers in a
common cell be a part of a basis of the lattice. Then there is a sequence of truncations after which
all determinants are `±1`. -/
theorem exists_latticeSteps {s : LabelledFamily (Fin d → ℤ)} (hs : s.IsUniform d)
    (hdet : ∀ I ∈ s.cells, facetDet s.label I ≠ 0)
    (hprim : ∀ i ∈ s.ground, IsPrimitiveVector (s.label i)) {A : Finset ℕ} (hA : A ⊆ s.ground)
    (hsat : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (∃ I ∈ s.cells, {a, b} ⊆ I) →
      ∃ (B : Basis (Fin d) ℤ (Fin d → ℤ)) (i j : Fin d), i ≠ j ∧ B i = s.label a ∧
        B j = s.label b) :
    ∃ t, ReflTransGen (LatticeStep A) s t ∧ t.IsUniform d ∧
      ∀ I ∈ t.cells, facetDet t.label I = 1 := by
  induction hn : latticeWeight s using Nat.strong_induction_on generalizing s with | _ n ih
  subst hn
  by_cases hone : ∀ I ∈ s.cells, facetDet s.label I = 1
  · exact ⟨s, .refl, hs, hone⟩
  push Not at hone
  obtain ⟨I, hI, hI1⟩ := hone
  obtain ⟨hIA, hIc⟩ := hs I hI
  obtain ⟨S, hSI, q, p, μ, hq, hμ, hsum, hp⟩ := exists_primitive_sum hIc
    (by have := hdet I hI; omega : 1 < facetDet s.label I)
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset s.ground
  have hSA : S ⊆ s.ground := hSI.trans hIA
  -- the set has at least two elements
  have h0 : S.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [sum_empty] at hsum
    exact hμ.ne_zero ((smul_eq_zero_iff_right hq.ne').1 hsum)
  have h2 : 2 ≤ S.card := by
    by_contra! hlt
    obtain ⟨a, rfl⟩ := card_eq_one.1 (le_antisymm (by omega) h0.card_pos)
    rw [sum_singleton] at hsum
    have h3 := (hprim a (hSA (mem_singleton_self a))).dvd_of_smul_eq hq.ne' hsum
    obtain ⟨h4, h5⟩ := hp a (mem_singleton_self a)
    exact absurd (Int.le_of_dvd h4 h3) (by omega)
  -- it is not a pair of distinguished numbers
  have hpair : ∀ a ∈ A, ∀ b ∈ A, ¬ S ⊆ {a, b} := by
    intro a ha b hb hS
    have hab : a ≠ b := by
      rintro rfl
      have := card_le_card hS
      simp at this
      omega
    have hS' : S = {a, b} := eq_of_subset_of_card_le hS (by rwa [card_pair hab])
    subst hS'
    obtain ⟨B, i, j, hij, hi, hj⟩ := hsat a ha b hb hab ⟨I, hI, hSI⟩
    rw [sum_pair hab] at hsum
    have h3 := dvd_of_basis hij hi hj hsum
    obtain ⟨h4, h5⟩ := hp a (mem_insert_self _ _)
    exact absurd (Int.le_of_dvd h4 h3) (by omega)
  have hstep : LatticeStep A s (s.truncate S w μ) := ⟨S, w, μ, h2, ⟨I, hI, hSI⟩, hpair, hw, rfl⟩
  have hlab {i : ℕ} (hi : i ∈ s.ground) : (s.truncate S w μ).label i = s.label i :=
    label_truncate_of_ne (by rintro rfl; exact hw hi)
  have hold {J : Finset ℕ} (hJ : J ∈ s.cells) :
      facetDet (s.truncate S w μ).label J = facetDet s.label J :=
    facetDet_congr fun i hi => hlab ((hs J hJ).1 hi)
  -- the determinants of the additional cells
  have hdetnew {J : Finset ℕ} (hJ : J ∈ s.cells) (hSJ : S ⊆ J) {i : ℕ} (hi : i ∈ S) :
      facetDet (s.truncate S w μ).label (insert w (J.erase i)) ≠ 0 ∧
        facetDet (s.truncate S w μ).label (insert w (J.erase i)) < facetDet s.label J := by
    have h3 := mul_facetDet_insert_erase (V := (s.truncate S w μ).label) (hs J hJ).2 hSJ
      (fun h => hw ((hs J hJ).1 h)) (q := q) (p := p) (by
        rw [label_truncate_self, hsum]
        exact sum_congr rfl fun j hj => by rw [hlab (hSA hj)]) hi
    rw [hold hJ] at h3
    obtain ⟨h4, h5⟩ := hp i hi
    have h6 := hdet J hJ
    have h7 : 0 < (p i).natAbs := by omega
    have h8 : (p i).natAbs < q.natAbs := by omega
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [h0, mul_zero] at h3
      exact (Nat.mul_pos h7 (Nat.pos_of_ne_zero h6)).ne h3
    · refine lt_of_mul_lt_mul_left (a := q.natAbs) ?_ (Nat.zero_le _)
      rw [h3]
      exact Nat.mul_lt_mul_of_pos_right h8 (Nat.pos_of_ne_zero h6)
  have hs' := hs.truncate (S := S) (μ := μ) hw
  -- the weight decreases
  have hweight : latticeWeight (s.truncate S w μ) < latticeWeight s := by
    have h3 : ∑ J ∈ s.cells with S ⊆ J, ∑ i ∈ S,
        (d + 1) ^ facetDet (s.truncate S w μ).label (insert w (J.erase i)) <
        ∑ J ∈ s.cells with S ⊆ J, (d + 1) ^ facetDet s.label J := by
      refine sum_lt_sum_of_nonempty ⟨I, mem_filter.2 ⟨hI, hSI⟩⟩ fun J hJ => ?_
      obtain ⟨hJ, hSJ⟩ := mem_filter.1 hJ
      have hpos := Nat.pos_of_ne_zero (hdet J hJ)
      calc _ ≤ ∑ i ∈ S, (d + 1) ^ (facetDet s.label J - 1) := sum_le_sum fun i hi =>
            Nat.pow_le_pow_right (by omega) (by have := (hdetnew hJ hSJ hi).2; omega)
        _ = S.card * (d + 1) ^ (facetDet s.label J - 1) := by rw [sum_const, smul_eq_mul]
        _ < (d + 1) * (d + 1) ^ (facetDet s.label J - 1) := Nat.mul_lt_mul_of_pos_right
            (Nat.lt_succ_of_le ((card_le_card hSJ).trans_eq (hs J hJ).2)) (by positivity)
        _ = _ := by rw [← pow_succ', Nat.sub_add_cancel hpos]
    have h4 : latticeWeight s = ∑ J ∈ s.cells with ¬ S ⊆ J, (d + 1) ^ facetDet s.label J +
        ∑ J ∈ s.cells with S ⊆ J, (d + 1) ^ facetDet s.label J := by
      rw [add_comm]
      exact (sum_filter_add_sum_filter_not _ _ _).symm
    rw [h4]
    refine lt_of_le_of_lt ?_ (Nat.add_lt_add_left h3 _)
    refine (sum_union_inter (f := fun J => (d + 1) ^ facetDet (s.truncate S w μ).label J)
      (s₁ := {J ∈ s.cells | ¬ S ⊆ J}) ▸ Nat.le_add_right _ _ : _ ≤ _).trans ?_
    refine Nat.add_le_add (sum_congr rfl fun J hJ => ?_).le ?_
    · rw [hold (mem_filter.1 hJ).1]
    · refine (sum_biUnion_le_sum_sum _ _ _).trans (sum_le_sum fun J _ => ?_)
      exact sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
  have hdet' : ∀ J ∈ (s.truncate S w μ).cells, facetDet (s.truncate S w μ).label J ≠ 0 := by
    intro J hJ
    rcases mem_cells_truncate.1 hJ with ⟨hJ', -⟩ | ⟨J, hJ', hSJ, i, hi, rfl⟩
    · rw [hold hJ']
      exact hdet J hJ'
    · exact (hdetnew hJ' hSJ hi).1
  have hprim' : ∀ i ∈ (s.truncate S w μ).ground,
      IsPrimitiveVector ((s.truncate S w μ).label i) := by
    intro i hi
    rcases mem_insert.1 hi with rfl | hi
    · rwa [label_truncate_self]
    · rw [hlab hi]
      exact hprim i hi
  obtain ⟨t, ht, htu, ht1⟩ := ih _ hweight hs' hdet' hprim' (hA.trans (subset_insert _ _))
    (by
      intro a ha b hb hab hJ
      rw [hlab (hA ha), hlab (hA hb)]
      refine hsat a ha b hb hab (exists_subset_cell_of_truncate ?_ hJ)
      rw [mem_insert, mem_singleton]
      rintro (rfl | rfl)
      exacts [hw (hA ha), hw (hA hb)]) rfl
  exact ⟨t, .head hstep ht, htu, ht1⟩

end TopComb.QuasitoricManifolds
