module

public import TauCeti.GroupTheory.Coxeter.LongestElement
public import TauCeti.GroupTheory.Coxeter.Parabolic
public import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Sorting words in Coxeter groups

Let `ω` be a word in the simple reflections of a Coxeter system, for example a word that contains
every simple reflection once, and let `w` be an element of the group. The `ω`-sorting word of `w` is
found by reading the infinite word `ω ω ω …` from left to right and taking a letter whenever it is
the first letter of a reduced word of the part of `w` that is left.

* `TopComb.CoxeterCatalan.sortingPass cs ω w`: the letters that are taken from one copy of `ω`.
* `TopComb.CoxeterCatalan.sortingWord cs ω w`: **the sorting word.**
* `TopComb.CoxeterCatalan.wordProd_sortingWord`, `TopComb.CoxeterCatalan.isReduced_sortingWord`: if
  `ω` contains all simple reflections, the sorting word is a reduced word of `w`.
* `TopComb.CoxeterCatalan.sortingWord_append_append`: a criterion for the first pass.

## References

* N. Reading, *Clusters, Coxeter-sortable elements and noncrossing partitions*, Trans. Amer. Math.
  Soc. 359 (2007), 5931–5958.
-/

@[expose] public section

open CoxeterSystem TauCeti

namespace TopComb.CoxeterCatalan

variable {B G : Type*} [Group G] {M : CoxeterMatrix B} (cs : CoxeterSystem M G)

open Classical in
/-- **One pass.** The letters of `ω` that are taken from left to right for `w`: a letter `i` is
taken if `s i` is a left descent of the part of `w` that is left. -/
noncomputable def sortingPass : List B → G → List B
  | [], _ => []
  | i :: ω, w => if cs.IsLeftDescent w i then i :: sortingPass ω (cs.simple i * w)
      else sortingPass ω w

/-- The part of `w` that is left after one pass. -/
noncomputable def sortingRest (ω : List B) (w : G) : G := (cs.wordProd (sortingPass cs ω w))⁻¹ * w

/-- The letters that are taken in `n` passes. -/
noncomputable def sortingAux (ω : List B) : ℕ → G → List B
  | 0, _ => []
  | n + 1, w => sortingPass cs ω w ++ sortingAux ω n (sortingRest cs ω w)

/-- **The sorting word** of `w` for the word `ω`. -/
noncomputable def sortingWord (ω : List B) (w : G) : List B := sortingAux cs ω (cs.length w) w

variable {cs} {ω ω' : List B} {w : G} {i : B}

theorem sortingPass_nil (w : G) : sortingPass cs [] w = [] := rfl

theorem sortingPass_cons_of_isLeftDescent (h : cs.IsLeftDescent w i) :
    sortingPass cs (i :: ω) w = i :: sortingPass cs ω (cs.simple i * w) := by
  rw [sortingPass, ite_eq_left h]

theorem sortingPass_cons_of_not_isLeftDescent (h : ¬cs.IsLeftDescent w i) :
    sortingPass cs (i :: ω) w = sortingPass cs ω w := by
  rw [sortingPass, ite_eq_right h]

theorem sortingPass_sublist (ω : List B) (w : G) : (sortingPass cs ω w).Sublist ω := by
  induction ω generalizing w with
  | nil => exact List.Sublist.refl _
  | cons i ω ih =>
    by_cases h : cs.IsLeftDescent w i
    · rw [sortingPass_cons_of_isLeftDescent h]
      exact (ih _).cons_cons i
    · rw [sortingPass_cons_of_not_isLeftDescent h]
      exact (ih _).cons i

theorem wordProd_sortingPass_mul (ω : List B) (w : G) :
    cs.wordProd (sortingPass cs ω w) * sortingRest cs ω w = w := mul_inv_cancel_left _ _

theorem sortingRest_cons_of_isLeftDescent (h : cs.IsLeftDescent w i) :
    sortingRest cs (i :: ω) w = sortingRest cs ω (cs.simple i * w) := by
  rw [sortingRest, sortingRest, sortingPass_cons_of_isLeftDescent h, cs.wordProd_cons, mul_inv_rev,
    cs.inv_simple, mul_assoc]

theorem sortingRest_cons_of_not_isLeftDescent (h : ¬cs.IsLeftDescent w i) :
    sortingRest cs (i :: ω) w = sortingRest cs ω w := by
  rw [sortingRest, sortingRest, sortingPass_cons_of_not_isLeftDescent h]

/-- The lengths add up in one pass. -/
theorem length_sortingPass_add (ω : List B) (w : G) :
    (sortingPass cs ω w).length + cs.length (sortingRest cs ω w) = cs.length w := by
  induction ω generalizing w with
  | nil => rw [sortingRest, sortingPass_nil, cs.wordProd_nil, inv_one, one_mul, List.length_nil,
      zero_add]
  | cons i ω ih =>
    by_cases h : cs.IsLeftDescent w i
    · rw [sortingRest_cons_of_isLeftDescent h, sortingPass_cons_of_isLeftDescent h,
        List.length_cons, add_right_comm, ih]
      exact cs.isLeftDescent_iff.1 h
    · rw [sortingRest_cons_of_not_isLeftDescent h, sortingPass_cons_of_not_isLeftDescent h, ih]

/-- If no letter is taken, then `ω` has no left descent of `w`. -/
theorem not_isLeftDescent_of_sortingPass_eq_nil (h : sortingPass cs ω w = []) :
    ∀ i ∈ ω, ¬cs.IsLeftDescent w i := by
  induction ω with
  | nil => simp
  | cons j ω ih =>
    by_cases hj : cs.IsLeftDescent w j
    · rw [sortingPass_cons_of_isLeftDescent hj] at h
      exact absurd h (List.cons_ne_nil _ _)
    · rw [sortingPass_cons_of_not_isLeftDescent hj] at h
      intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · exact hj
      · exact ih h i hi

theorem sortingPass_eq_nil (h : ∀ i ∈ ω, ¬cs.IsLeftDescent w i) : sortingPass cs ω w = [] := by
  induction ω with
  | nil => rfl
  | cons j ω ih =>
    rw [sortingPass_cons_of_not_isLeftDescent (h j List.mem_cons_self)]
    exact ih fun i hi => h i (List.mem_cons_of_mem _ hi)

theorem sortingPass_one (ω : List B) : sortingPass cs ω 1 = [] :=
  sortingPass_eq_nil fun i _ => cs.not_isLeftDescent_one i

theorem sortingRest_one (ω : List B) : sortingRest cs ω 1 = 1 := by
  rw [sortingRest, sortingPass_one, cs.wordProd_nil, inv_one, one_mul]

theorem length_sortingRest_lt (hω : ∀ i, i ∈ ω) (hw : w ≠ 1) :
    cs.length (sortingRest cs ω w) < cs.length w := by
  have h := length_sortingPass_add (cs := cs) ω w
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hw
  have h₁ : sortingPass cs ω w ≠ [] := fun h₂ =>
    not_isLeftDescent_of_sortingPass_eq_nil h₂ i (hω i) hi
  have h₂ := List.length_pos_iff.2 h₁
  omega

theorem sortingAux_one (ω : List B) (n : ℕ) : sortingAux cs ω n 1 = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sortingAux, sortingPass_one, sortingRest_one, ih, List.append_nil]

/-- More passes than the length of `w` do not change the word. -/
theorem sortingAux_eq_sortingWord (hω : ∀ i, i ∈ ω) {n : ℕ} (hn : cs.length w ≤ n) :
    sortingAux cs ω n w = sortingWord cs ω w := by
  suffices H : ∀ (n m : ℕ) (w : G), cs.length w ≤ n → cs.length w ≤ m →
      sortingAux cs ω n w = sortingAux cs ω m w from H _ _ _ hn le_rfl
  intro n
  induction n with
  | zero =>
    intro m w h _
    rw [cs.length_eq_zero_iff.1 (Nat.le_zero.1 h), sortingAux_one, sortingAux_one]
  | succ n ih =>
    intro m w h h'
    by_cases hw : w = 1
    · rw [hw, sortingAux_one, sortingAux_one]
    · have h₁ := length_sortingRest_lt (cs := cs) hω hw
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [sortingAux, sortingAux, ih m _ (by omega) (by omega)]

/-- The first pass, and the sorting word of the part that is left. -/
theorem sortingWord_eq_append (hω : ∀ i, i ∈ ω) (w : G) :
    sortingWord cs ω w = sortingPass cs ω w ++ sortingWord cs ω (sortingRest cs ω w) := by
  rw [← sortingAux_eq_sortingWord hω (Nat.le_succ (cs.length w)), sortingAux,
    sortingAux_eq_sortingWord hω]
  have := length_sortingPass_add (cs := cs) ω w
  omega

theorem sortingWord_one (ω : List B) : sortingWord cs ω 1 = [] := sortingAux_one ω _

/-- The sorting word is a word of `w`. -/
theorem wordProd_sortingWord (hω : ∀ i, i ∈ ω) (w : G) :
    cs.wordProd (sortingWord cs ω w) = w := by
  induction hn : cs.length w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hw : w = 1
    · rw [hw, sortingWord_one, cs.wordProd_nil]
    · rw [sortingWord_eq_append hω, cs.wordProd_append,
        ih _ (hn ▸ length_sortingRest_lt hω hw) _ rfl, wordProd_sortingPass_mul]

/-- The sorting word of `w` has `ℓ w` letters. -/
theorem length_sortingWord (hω : ∀ i, i ∈ ω) (w : G) :
    (sortingWord cs ω w).length = cs.length w := by
  induction hn : cs.length w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hw : w = 1
    · rw [hw, sortingWord_one, ← hn, hw, cs.length_one, List.length_nil]
    · rw [sortingWord_eq_append hω, List.length_append,
        ih _ (hn ▸ length_sortingRest_lt hω hw) _ rfl, length_sortingPass_add, hn]

/-- **The sorting word is reduced.** -/
theorem isReduced_sortingWord (hω : ∀ i, i ∈ ω) (w : G) : cs.IsReduced (sortingWord cs ω w) := by
  rw [CoxeterSystem.IsReduced, wordProd_sortingWord hω, length_sortingWord hω]

/-! ### The passes of a given reduced word -/

/-- If `ω ++ σ` is a reduced word of `w`, then all letters of `ω` are taken. -/
theorem sortingPass_append {σ : List B} (h : cs.IsReduced (ω ++ σ)) (ω' : List B) :
    sortingPass cs (ω ++ ω') (cs.wordProd (ω ++ σ)) =
      ω ++ sortingPass cs ω' (cs.wordProd σ) := by
  induction ω with
  | nil => rfl
  | cons i ω ih =>
    have h₁ : cs.IsReduced (ω ++ σ) := by simpa using h.drop 1
    have h₂ : cs.IsLeftDescent (cs.wordProd (i :: ω ++ σ)) i := by
      rw [cs.isLeftDescent_iff, h.eq, List.cons_append, cs.wordProd_cons,
        cs.simple_mul_simple_cancel_left, h₁.eq, List.length_cons]
    rw [List.cons_append, sortingPass_cons_of_isLeftDescent h₂, List.cons_append,
      cs.wordProd_cons, cs.simple_mul_simple_cancel_left, ih h₁, List.cons_append]

/-- **The first pass.** Let `ω = ω₁ ++ ω₂` contain all simple reflections, and let `ω₁ ++ σ` be a
reduced word of `w` such that `σ` has no letter of `ω₂`. Then the sorting word of `w` is `ω₁`
followed by the sorting word of the product of `σ`. -/
theorem sortingWord_append_append {ω₁ ω₂ σ : List B} (hω : ∀ i, i ∈ ω₁ ++ ω₂)
    (h : cs.IsReduced (ω₁ ++ σ)) (hσ : ∀ i ∈ ω₂, i ∉ σ) :
    sortingWord cs (ω₁ ++ ω₂) (cs.wordProd (ω₁ ++ σ)) =
      ω₁ ++ sortingWord cs (ω₁ ++ ω₂) (cs.wordProd σ) := by
  have h₁ : sortingPass cs (ω₁ ++ ω₂) (cs.wordProd (ω₁ ++ σ)) = ω₁ := by
    rw [sortingPass_append h, sortingPass_eq_nil fun i hi hd => ?_, List.append_nil]
    have h₂ : cs.wordProd σ ∈ cs.parabolic {i | i ∈ σ} := by
      clear h hσ hd
      induction σ with
      | nil => exact cs.wordProd_nil ▸ one_mem _
      | cons j σ ih =>
        rw [cs.wordProd_cons]
        exact mul_mem (cs.simple_mem_parabolic List.mem_cons_self)
          (cs.parabolic_mono (fun _ => List.mem_cons_of_mem _) ih)
    exact hσ i hi (cs.simple_mem_parabolic_iff.1 (cs.simple_mem_parabolic_of_isLeftDescent h₂ hd))
  rw [sortingWord_eq_append hω, sortingRest, h₁, cs.wordProd_append, inv_mul_cancel_left]

end TopComb.CoxeterCatalan
