module

public import TopComb.Combinatorics.DelannoyNumbers
public import TopComb.Pseudolines.CrossingMatrices
public import TopComb.Pseudolines.ManyArrangements
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Fin

/-!
# Upper bounds for the number of arrangements of pseudolines

There are at most `2 ^ ((n - 1) ^ 2)` affine isomorphism classes of arrangements of `n` pseudolines,
simple or not. By the lower bound `2 ^ (n ^ 2 / 81)` the logarithm of the number of classes, for
simple arrangements and for all arrangements, has the order `n ^ 2`.

For simple arrangements the classes correspond to some of the matrices of S. Felsner. Row `i` has
`n - 1 - i` ones among the first `n - 1` entries, so there are at most `∏_i C(n - 1, i)` classes.

In an arbitrary arrangement several pseudolines may pass through a crossing on `i`. The crossings on
`i` from left to right are described by a word for a lattice path from `(0, 0)` to
`(i, n - 1 - i)`. A crossing with `a` pseudolines of smaller number and `b` of larger number
contributes a path from `(0, 0)` to `(a, b)` that begins with the step `(1, 1)` if `a` and `b` are
positive. The first step of each part tells whether a larger number and whether a smaller number
occurs in the crossing, and the class is determined by this information. So there are at most
`∏_i D(i, n - 1 - i)` classes, where `D` are the Delannoy numbers.

## Main definitions

* `TopComb.Pseudolines.crossingWord X i R`: the word of the crossings of `i` with the pseudolines of
  the set `R`.

## Main results

* `TopComb.Pseudolines.affinelyIsomorphic_iff_crossingWord_eq`: **the words determine the class**.
* `TopComb.Pseudolines.ncard_simpleClasses_le_prod_choose`: the bound for simple arrangements.
* `TopComb.Pseudolines.ncard_isomorphismClasses_le_prod_choose`,
  `TopComb.Pseudolines.ncard_isomorphismClasses_le`: **the bound for all arrangements**.

## References

* S. Felsner, *On the number of arrangements of pseudolines*, Discrete Comput. Geom. 18 (1997),
  257–267.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.2.
-/

@[expose] public section

noncomputable section

open Finset
open List (replicate)

namespace TopComb.Pseudolines

/-! ### The words of the crossings -/

/-- A path from `(0, 0)` to `(a, b)` that begins with the step `(1, 1)` if `a` and `b` are
positive. -/
def blockWord : ℕ → ℕ → List LatticeStep
  | 0, b => replicate b .up
  | a + 1, 0 => replicate (a + 1) .right
  | a + 1, b + 1 => .diagonal :: (replicate a .right ++ replicate b .up)

private theorem replicate_append_mem {p q : ℕ} {w : List LatticeStep} (h : w ∈ delannoyWords p q)
    (a b : ℕ) : replicate a .right ++ (replicate b .up ++ w) ∈ delannoyWords (p + a) (q + b) := by
  induction a with
  | zero =>
    induction b with
    | zero => simpa using h
    | succ b ih => simpa [List.replicate_succ, ← add_assoc] using up_cons_mem_delannoyWords ih
  | succ a ih => simpa [List.replicate_succ, ← add_assoc] using right_cons_mem_delannoyWords ih

private theorem blockWord_append_mem {p q : ℕ} {w : List LatticeStep} (h : w ∈ delannoyWords p q)
    (a b : ℕ) : blockWord a b ++ w ∈ delannoyWords (p + a) (q + b) := by
  match a, b with
  | 0, b => simpa [blockWord] using replicate_append_mem h 0 b
  | a + 1, 0 => simpa [blockWord] using replicate_append_mem h (a + 1) 0
  | a + 1, b + 1 =>
    simpa [blockWord, add_assoc] using diagonal_cons_mem_delannoyWords (replicate_append_mem h a b)

private theorem head_blockWord_up {a b : ℕ} (h : 0 < a + b) (w : List LatticeStep) :
    ((blockWord a b ++ w).head? = some .up ∨ (blockWord a b ++ w).head? = some .diagonal) ↔
      0 < b := by
  match a, b with
  | 0, 0 => simp at h
  | 0, b + 1 => simp [blockWord, List.replicate_succ]
  | a + 1, 0 => simp [blockWord, List.replicate_succ]
  | a + 1, b + 1 => simp [blockWord]

private theorem head_blockWord_right {a b : ℕ} (h : 0 < a + b) (w : List LatticeStep) :
    ((blockWord a b ++ w).head? = some .right ∨ (blockWord a b ++ w).head? = some .diagonal) ↔
      0 < a := by
  match a, b with
  | 0, 0 => simp at h
  | 0, b + 1 => simp [blockWord, List.replicate_succ]
  | a + 1, 0 => simp [blockWord, List.replicate_succ]
  | a + 1, b + 1 => simp [blockWord]

section LinearOrder

variable {ι : Type*} [LinearOrder ι] {X Y : ι → ι → ℝ} {i : ι} {R : Finset ι}

open Classical in
/-- **The word of the crossings** of `i` with the pseudolines of `R`, from left to right: a crossing
with `a` smaller and `b` larger numbers contributes `blockWord a b`. -/
def crossingWord (X : ι → ι → ℝ) (i : ι) (R : Finset ι) : List LatticeStep :=
  if _h : R.Nonempty then
    blockWord #(R.filter fun k => IsFirstCrossing X i R k ∧ k < i)
      #(R.filter fun k => IsFirstCrossing X i R k ∧ i < k) ++
      crossingWord X i (R.filter fun k => ¬IsFirstCrossing X i R k)
  else []
termination_by #R
decreasing_by
  obtain ⟨k, hk⟩ := exists_isFirstCrossing X i ‹_›
  exact card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).2 ⟨k, hk.1, by simp [hk]⟩)

theorem crossingWord_empty : crossingWord X i ∅ = [] := by
  rw [crossingWord, dite_eq_right Finset.not_nonempty_empty]

open Classical in
theorem crossingWord_of_nonempty (h : R.Nonempty) : crossingWord X i R =
    blockWord #(R.filter fun k => IsFirstCrossing X i R k ∧ k < i)
      #(R.filter fun k => IsFirstCrossing X i R k ∧ i < k) ++
      crossingWord X i (R.filter fun k => ¬IsFirstCrossing X i R k) := by
  rw [crossingWord, dite_eq_left h]

/-- The word belongs to a path whose end is given by the numbers of the smaller and of the larger
elements of `R`. -/
theorem crossingWord_mem_delannoyWords (hR : i ∉ R) :
    crossingWord X i R ∈ delannoyWords #(R.filter (· < i)) #(R.filter (i < ·)) := by
  classical
  induction hn : #R using Nat.strong_induction_on generalizing R with
  | _ n ih =>
  subst hn
  rcases R.eq_empty_or_nonempty with rfl | h
  · simp [crossingWord_empty, delannoyWords]
  · obtain ⟨k, hk⟩ := exists_isFirstCrossing X i h
    have h1 := ih _ (card_lt_card ((ssubset_iff_of_subset (filter_subset
      (fun k => ¬IsFirstCrossing X i R k) R)).2 ⟨k, hk.1, by simp [hk]⟩))
      (fun h => hR (mem_filter.1 h).1) rfl
    rw [crossingWord_of_nonempty h]
    have h2 : ∀ q : ι → Prop, ∀ _ : DecidablePred q, #(R.filter q) =
        #((R.filter fun k => ¬IsFirstCrossing X i R k).filter q) +
          #(R.filter fun k => IsFirstCrossing X i R k ∧ q k) := by
      intro q _
      rw [filter_filter, add_comm, ← card_filter_add_card_filter_not (s := R.filter q)
        fun k => IsFirstCrossing X i R k, filter_filter, filter_filter]
      simp only [and_comm]
    rw [h2 (· < i) inferInstance, h2 (i < ·) inferInstance]
    exact blockWord_append_mem h1 _ _

private theorem card_add_card_pos (hR : ∀ k ∈ R, k ≠ i) (h : R.Nonempty)
    [DecidablePred fun k => IsFirstCrossing X i R k ∧ k < i]
    [DecidablePred fun k => IsFirstCrossing X i R k ∧ i < k] :
    0 < #(R.filter fun k => IsFirstCrossing X i R k ∧ k < i) +
      #(R.filter fun k => IsFirstCrossing X i R k ∧ i < k) := by
  obtain ⟨k, hk⟩ := exists_isFirstCrossing X i h
  rcases (hR k hk.1).lt_or_gt with h1 | h1
  · exact Nat.add_pos_left (card_pos.2 ⟨k, mem_filter.2 ⟨hk.1, hk, h1⟩⟩) _
  · exact Nat.add_pos_right _ (card_pos.2 ⟨k, mem_filter.2 ⟨hk.1, hk, h1⟩⟩)

/-- The first letter of the word tells whether a larger number occurs in the first crossing. -/
private theorem exists_isFirstCrossing_gt_iff (hR : ∀ k ∈ R, k ≠ i) :
    (∃ k, IsFirstCrossing X i R k ∧ i < k) ↔
      ((crossingWord X i R).head? = some .up ∨ (crossingWord X i R).head? = some .diagonal) := by
  classical
  rcases R.eq_empty_or_nonempty with rfl | h
  · simp [IsFirstCrossing, crossingWord_empty]
  · rw [crossingWord_of_nonempty h, head_blockWord_up (card_add_card_pos hR h), card_pos]
    exact exists_congr fun k => ⟨fun h => mem_filter.2 ⟨h.1.1, h⟩, fun h => (mem_filter.1 h).2⟩

/-- The first letter of the word tells whether a smaller number occurs in the first crossing. -/
private theorem exists_isFirstCrossing_lt_iff (hR : ∀ k ∈ R, k ≠ i) :
    (∃ k, IsFirstCrossing X i R k ∧ k < i) ↔
      ((crossingWord X i R).head? = some .right ∨ (crossingWord X i R).head? = some .diagonal) := by
  classical
  rcases R.eq_empty_or_nonempty with rfl | h
  · simp [IsFirstCrossing, crossingWord_empty]
  · rw [crossingWord_of_nonempty h, head_blockWord_right (card_add_card_pos hR h), card_pos]
    exact exists_congr fun k => ⟨fun h => mem_filter.2 ⟨h.1.1, h⟩, fun h => (mem_filter.1 h).2⟩

/-- Equal orders give equal words. -/
private theorem crossingWord_congr (h : ∀ k ∈ R, ∀ l ∈ R, (X i k ≤ X i l ↔ Y i k ≤ Y i l)) :
    crossingWord X i R = crossingWord Y i R := by
  classical
  induction hn : #R using Nat.strong_induction_on generalizing R with
  | _ n ih =>
  subst hn
  rcases R.eq_empty_or_nonempty with rfl | hR
  · rw [crossingWord_empty, crossingWord_empty]
  · obtain ⟨k, hk⟩ := exists_isFirstCrossing X i hR
    have h1 : IsFirstCrossing Y i R = IsFirstCrossing X i R := by
      funext k
      exact propext (and_congr_right fun hk => forall₂_congr fun l hl => (h k hk l hl).symm)
    rw [crossingWord_of_nonempty hR, crossingWord_of_nonempty hR, h1]
    congr 1
    exact ih _ (card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).2
      ⟨k, hk.1, by simp [hk]⟩)) (fun k hk l hl => h k (mem_filter.1 hk).1 l (mem_filter.1 hl).1) rfl

/-- **The words of the crossings determine the class** of an arrangement of pseudolines, simple or
not. -/
theorem affinelyIsomorphic_iff_crossingWord_eq [Fintype ι] {f g : ι → ℝ → ℝ}
    (hf : IsPseudolineArrangement f) (hg : IsPseudolineArrangement g) :
    AffinelyIsomorphic f g ↔ ∀ i, crossingWord (crossing f) i (univ.erase i) =
      crossingWord (crossing g) i (univ.erase i) := by
  classical
  rw [affinelyIsomorphic_iff]
  refine ⟨fun h i => crossingWord_congr fun k hk l hl =>
    h i k l (mem_erase.1 hk).1 (mem_erase.1 hl).1, fun h i j k hj hk => ?_⟩
  refine hf.isCrossingPattern.le_iff_le_of_firstCrossings (crossing_comm f) hg.isCrossingPattern
    (crossing_comm g) (fun i R => (∀ k ∈ R, k ≠ i) ∧
      crossingWord (crossing f) i R = crossingWord (crossing g) i R)
    (fun i => ⟨by simp, h i⟩) ?_ ?_ ?_ hj hk
  · rintro i R ⟨h1, h2⟩
    rw [exists_isFirstCrossing_gt_iff h1, exists_isFirstCrossing_gt_iff h1, h2]
  · rintro i R ⟨h1, h2⟩
    rw [exists_isFirstCrossing_lt_iff h1, exists_isFirstCrossing_lt_iff h1, h2]
  · rintro i R R' ⟨h1, h2⟩ hR h3 h4
    have h5 : IsFirstCrossing (crossing g) i R = IsFirstCrossing (crossing f) i R :=
      funext fun k => propext (h3 k).symm
    have h6 : R' = R.filter fun k => ¬IsFirstCrossing (crossing f) i R k := by
      ext k
      rw [h4, mem_filter]
    rw [crossingWord_of_nonempty hR, crossingWord_of_nonempty hR, h5, ← h6] at h2
    exact ⟨fun k hk => h1 k ((h4 k).1 hk).1, List.append_cancel_left h2⟩

end LinearOrder

/-! ### The number of classes -/

variable {n : ℕ}

/-- If the elements of `S` are encoded by the elements of a finite set `T` such that the code
determines the value of `φ`, there are at most `#T` values. -/
private theorem ncard_image_le_card {α β γ : Type*} {S : Set α} {φ : α → β} (ψ : α → γ)
    {T : Finset γ} (hψ : ∀ a ∈ S, ψ a ∈ T) (h : ∀ a ∈ S, ∀ b ∈ S, ψ a = ψ b → φ a = φ b) :
    (φ '' S).ncard ≤ #T := by
  rw [← Set.ncard_coe_finset T]
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, -⟩
  · simp
  have : Nonempty α := ⟨a⟩
  choose! e he using fun (y : β) (hy : y ∈ φ '' S) => hy
  refine Set.ncard_le_ncard_of_injOn (fun y => ψ (e y)) (fun y hy => mem_coe.2 (hψ _ (he y hy).1))
    (fun y hy z hz hyz => ?_) T.finite_toSet
  rw [← (he y hy).2, ← (he z hz).2]
  exact h _ (he y hy).1 _ (he z hz).1 hyz

/-- **The number of classes of simple arrangements** of `n` pseudolines is at most
`∏_{i < n} C(n - 1, i)`. -/
theorem ncard_simpleClasses_le_prod_choose (n : ℕ) :
    (simpleClasses n).ncard ≤ ∏ i ∈ range n, (n - 1).choose i := by
  have h1 : simpleClasses n =
      crossingOrder '' {f : Fin n → ℝ → ℝ | IsPseudolineArrangement f ∧ IsSimple f} := by
    ext R
    exact exists_congr fun f => by rw [Set.mem_ofPred_eq, and_assoc]
  let T : Finset (Fin n → Finset (Fin n)) := Fintype.piFinset fun i =>
    powersetCard (n - 1 - i) (univ.filter fun j : Fin n => (j : ℕ) < n - 1)
  have h2 : #T = ∏ i ∈ range n, (n - 1).choose i := by
    have h3 : #(univ.filter fun j : Fin n => (j : ℕ) < n - 1) = n - 1 := by
      rw [Fin.card_filter_val_lt, min_eq_right (Nat.sub_le _ _)]
    rw [Fintype.card_piFinset, prod_congr rfl fun i _ => by rw [card_powersetCard, h3],
      Fin.prod_univ_eq_prod_range fun i => (n - 1).choose (n - 1 - i)]
    refine prod_congr rfl fun i hi => Nat.choose_symm ?_
    have := mem_range.1 hi
    omega
  rw [h1, ← h2]
  refine ncard_image_le_card (fun f i => univ.filter fun j => encodingMatrix f i j = true) ?_ ?_
  · rintro f ⟨hf, hs⟩
    refine Fintype.mem_piFinset.2 fun i => mem_powersetCard.2 ⟨fun j hj => ?_,
      (card_encodingMatrix_row hf hs i).1⟩
    exact mem_filter.2 ⟨mem_univ j, (card_encodingMatrix_row hf hs i).2 j (mem_filter.1 hj).2⟩
  · rintro f ⟨hf, hfs⟩ g ⟨hg, hgs⟩ h
    refine (affinelyIsomorphic_iff_encodingMatrix_eq hf hfs hg hgs).2 ?_
    funext i j
    have h3 := Finset.ext_iff.1 (congrFun h i) j
    rw [mem_filter, mem_filter, and_iff_right (mem_univ j), and_iff_right (mem_univ j)] at h3
    exact Bool.eq_iff_iff.2 h3

theorem ncard_isomorphismClasses_le_prod_delannoyNumber (n : ℕ) :
    (isomorphismClasses n).ncard ≤ ∏ i ∈ range n, delannoyNumber i (n - 1 - i) := by
  have h1 : isomorphismClasses n =
      crossingOrder '' {f : Fin n → ℝ → ℝ | IsPseudolineArrangement f} := rfl
  have h2 : #(Fintype.piFinset fun i : Fin n => delannoyWords i (n - 1 - i)) ≤
      ∏ i ∈ range n, delannoyNumber i (n - 1 - i) := by
    rw [Fintype.card_piFinset, ← Fin.prod_univ_eq_prod_range fun i => delannoyNumber i (n - 1 - i)]
    exact prod_le_prod fun i _ => card_delannoyWords_le _ _
  rw [h1]
  refine (ncard_image_le_card
    (fun f i => crossingWord (crossing f) i (univ.erase i)) ?_ ?_).trans h2
  · intro f _
    refine Fintype.mem_piFinset.2 fun i => ?_
    have h3 := crossingWord_mem_delannoyWords (X := crossing f) (notMem_erase i univ)
    have h4 : (univ.erase i).filter (· < i) = Iio i := by
      ext j
      simpa using fun h : j < i => h.ne
    have h5 : (univ.erase i).filter (i < ·) = Ioi i := by
      ext j
      simpa using fun h : i < j => h.ne'
    rwa [h4, h5, Fin.card_Iio, Fin.card_Ioi] at h3
  · intro f hf g hg h
    exact (affinelyIsomorphic_iff_crossingWord_eq hf hg).2 fun i => congrFun h i

/-- The number of classes of arrangements of `n` pseudolines, simple or not, is at most
`∏_{j < n - 1} C(2 j + 1, j)`. -/
theorem ncard_isomorphismClasses_le_prod_choose (n : ℕ) :
    (isomorphismClasses n).ncard ≤ ∏ j ∈ range (n - 1), (2 * j + 1).choose j := by
  refine (ncard_isomorphismClasses_le_prod_delannoyNumber n).trans ?_
  cases n with
  | zero => simp
  | succ m => exact prod_delannoyNumber_le_prod_choose m

/-- **The number of arrangements of pseudolines**: there are at most `2 ^ ((n - 1) ^ 2)` affine
isomorphism classes of arrangements of `n` pseudolines, simple or not. -/
theorem ncard_isomorphismClasses_le (n : ℕ) : (isomorphismClasses n).ncard ≤ 2 ^ (n - 1) ^ 2 :=
  (ncard_isomorphismClasses_le_prod_choose n).trans (prod_choose_two_mul_add_one_le _)

end TopComb.Pseudolines
