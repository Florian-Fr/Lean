module

public import TopComb.BigradedAlgorithm.Pairs

/-! # Discarding the identity summands of a graded matrix -/

@[expose] public section

noncomputable section

open Matrix Finset TopComb.PresentationReduction TopComb.BigradedReduction
open scoped Classical

namespace TopComb.BigradedAlgorithm

universe u

variable {K : Type u} [Field K] {I J L : Type}

variable {a : I → Grade} {b : J → Grade} {M : Matrix I J K} [Fintype I]

/-- The matrix in the matched target basis. -/
def stripped (a : I → Grade) (b : J → Grade) (M : Matrix I J K) :=
  inverse (complement a b M) * M

variable (h : Graded a b M) (hs : Separate a b M)

theorem stripped_graded (h : Graded a b M) : Graded a b (stripped a b M) :=
  (targetChange h).inv_graded.mul h

theorem stripped_pair (hs : Separate a b M) {i : I} {j : J} (hp : Match a b M i j) :
    (stripped a b M).col j = Pi.single i 1 := by
  rw [stripped, col_apply, ← complement_pair hs hp, ← mulVec_single_one,
    inverse_left (complement_inj _ _ _)]

theorem stripped_kept (h : Graded a b M) {j : J} (hj : keepCol a b M j) :
    Below a (b j) ((stripped a b M).col j) :=
  below_map (targetChange h).inv_graded (strict_column h hj)

theorem stripped_zero (h : Graded a b M) (hs : Separate a b M)
    {i : I} (hi : keepRow a b M i) (j : J) (he : a i = b j) :
    stripped a b M i j = 0 := by
  by_cases hj : keepCol a b M j
  · exact (below_iff.mp (stripped_kept h hj)).2 i he
  obtain ⟨l, hl⟩ := not_not.mp hj
  change (stripped a b M).col j i = 0
  rw [stripped_pair hs hl]
  exact Pi.single_eq_of_ne (by rintro rfl; exact hi ⟨j, hl⟩) _

variable [Fintype J] {g : Grade}

theorem stripped_sum_zero (h : Graded a b M) (hs : Separate a b M)
    {i : I} (hi : keepRow a b M i) {x : J → K} (hx : x ∈ piece K b (a i)) :
    (stripped a b M *ᵥ x) i = 0 := by
  apply sum_eq_zero
  intro j _
  by_cases hj : b j ≤ a i
  · exact mul_eq_zero_of_left (by_contra fun hn => hn
      (stripped_zero h hs hi j (le_antisymm ((stripped_graded h).le hn) hj))) _
  exact mul_eq_zero_of_right _ (hx j hj)

theorem removed_image (hs : Separate a b M) {x : I → K} (hx : x ∈ piece K a g)
    (hz : ∀ i, keepRow a b M i → x i = 0) :
    ∃ y, (y ∈ piece K b g ∧ ∀ j, keepCol a b M j → y j = 0) ∧ stripped a b M *ᵥ y = x := by
  have he : (∑ i, (x i) • (Pi.single i 1 : I → K)) = x := by
    funext j
    rw [Finset.sum_apply, Fintype.sum_eq_single j]
    · simp
    intro i hi
    simp [Pi.single_eq_of_ne hi.symm]
  let U : Submodule K (J → K) :=
    { carrier := {y | ∀ j, keepCol a b M j → y j = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun h₁ h₂ j hj => by simp [h₁ _ hj, h₂ _ hj]
      smul_mem' := fun c _ h j hj => by simp [h _ hj] }
  change x ∈ (piece K b g ⊓ U).map (stripped a b M).mulVecLin
  rw [← he]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : x i = 0
  · rw [hi, zero_smul]; exact Submodule.zero_mem _
  have hl : a i ≤ g := by_contra fun hn => hi (hx i hn)
  obtain ⟨j, hj⟩ := not_not.mp (show ¬ keepRow a b M i from fun h => hi (hz i h))
  refine Submodule.smul_mem _ _ ⟨Pi.single j 1,
    ⟨piece_mono (hj.2.symm.trans_le hl) (single_mem j), ?_⟩, ?_⟩
  · exact fun l hh => Pi.single_eq_of_ne (by rintro rfl; exact hh ⟨i, hj⟩) _
  rw [Matrix.mulVecLin_apply, mulVec_single_one, stripped_pair hs hj]

theorem stripped_forget (hs : Separate a b M) (x : J → K) {i : I} (hi : keepRow a b M i) :
    (stripped a b M *ᵥ x) i =
      (stripped a b M *ᵥ pad (keepCol a b M) (fun j => x j.val)) i := by
  apply sum_congr rfl
  intro j _
  by_cases hj : keepCol a b M j
  · rw [pad, dite_eq_left hj]
  obtain ⟨l, hl⟩ := not_not.mp hj
  have hz : stripped a b M i j = 0 := by
    change (stripped a b M).col j i = _
    rw [stripped_pair hs hl]
    exact Pi.single_eq_of_ne (by rintro rfl; exact hi ⟨j, hl⟩) _
  simp [hz]

end TopComb.BigradedAlgorithm
