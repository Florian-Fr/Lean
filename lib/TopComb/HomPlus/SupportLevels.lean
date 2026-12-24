module

public import TopComb.HomPlus.ArcMoves

/-!
# The parts of the coboundary for the filtration by the support

Let `L` be a complex of joins of simplices with factors indexed by a finite set `V`. A function on
the cells of `L` has level `p` if it vanishes on the cells whose support does not have `p` elements.
The coboundary of a function of level `p` has a part of level `p` and a part of level `p + 1`. These
are the differentials of the first two pages of the spectral sequence of the filtration by the
number of factors in the support, for functions on all `η : V → Finset W` instead of cochains with a
degree.

* `JoinComplex.cellCob L`: the coboundary on the functions on the cells of `L`.
* `JoinComplex.level p f`, `JoinComplex.HasLevel L p f`: the part of level `p`, and the functions of
  level `p` on the cells of `L`.
* `JoinComplex.level_cellCob_level_cellCob`: the two parts of the coboundary anticommute.
* `JoinComplex.LevelCohomologous L p f g`: the functions differ by the part of level `p` of the
  coboundary of a function of level `p`. By `JoinComplex.levelCohomologous_iff` this can be tested
  for the supports with `p` elements one by one.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 20.2, pp. 354–356.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.JoinComplex

universe u

/-! ### Levels -/

section Level

variable {V W : Type u} [Fintype V] [LinearOrder V] [LinearOrder W] {M : Type*} [AddCommGroup M]
  {L L' : JoinComplex V W} {S : Finset V} {f g h : (V → Finset W) → M}
  {η : V → Finset W} {p : ℕ}

theorem Cohomologous.congr (hL : ∀ η, supp η = S → (η ∈ L ↔ η ∈ L')) (h : Cohomologous L S f g) :
    Cohomologous L' S f g := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨k, hk.congr hL, by rw [h, suppCob_congr hL]⟩

variable (L) in
open scoped Classical in
/-- The coboundary on the functions on the cells of `L`. -/
def cellCob : ((V → Finset W) → M) →+ ((V → Finset W) → M) where
  toFun f η := if η ∈ L then totalCob V W M f η else 0
  map_zero' := by
    funext η
    rw [map_zero, Pi.zero_apply, ite_self]
  map_add' f g := by
    funext η
    rw [map_add, Pi.add_apply, Pi.add_apply]
    split_ifs
    · rfl
    · rw [add_zero]

theorem cellCob_of_mem (hη : η ∈ L) (f : (V → Finset W) → M) :
    cellCob L f η = totalCob V W M f η := ite_eq_left hη

theorem cellCob_of_notMem (hη : η ∉ L) (f : (V → Finset W) → M) : cellCob L f η = 0 :=
  ite_eq_right hη

theorem cellCob_cellCob (f : (V → Finset W) → M) : cellCob L (cellCob L f) = 0 := by
  funext η
  by_cases hη : η ∈ L
  · rw [cellCob_of_mem hη, Pi.zero_apply, ← Pi.zero_apply (M := fun _ => M) η,
      ← totalCob_totalCob f, totalCob_apply, totalCob_apply]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    rw [cellCob_of_mem (L.lower (eraseAt_le η v w) hη)]
  · exact cellCob_of_notMem hη _

variable (L p) in
/-- A function has level `p` if it vanishes outside of the cells of `L` with `p` factors in the
support. -/
def HasLevel (f : (V → Finset W) → M) : Prop := ∀ η, ¬ (η ∈ L ∧ #(supp η) = p) → f η = 0

variable (p) in
/-- The part of level `p` of a function. -/
def level : ((V → Finset W) → M) →+ ((V → Finset W) → M) where
  toFun f η := if #(supp η) = p then f η else 0
  map_zero' := by
    funext η
    simp
  map_add' f g := by
    funext η
    dsimp only [Pi.add_apply]
    split_ifs
    · rfl
    · rw [add_zero]

omit [LinearOrder V] [LinearOrder W] in
theorem level_of_eq (h : #(supp η) = p) (f : (V → Finset W) → M) : level p f η = f η :=
  ite_eq_left h

omit [LinearOrder V] [LinearOrder W] in
theorem level_of_ne (h : #(supp η) ≠ p) (f : (V → Finset W) → M) : level p f η = 0 := ite_eq_right h

omit [LinearOrder V] [LinearOrder W] in
theorem hasLevel_level (hf : ∀ η, η ∉ L → f η = 0) : HasLevel L p (level p f) := fun η h => by
  by_cases h' : #(supp η) = p
  · rw [level_of_eq h']
    exact hf η fun hη => h ⟨hη, h'⟩
  · exact level_of_ne h' f

theorem hasLevel_level_cellCob (f : (V → Finset W) → M) : HasLevel L p (level p (cellCob L f)) :=
  hasLevel_level fun _ h => cellCob_of_notMem h f

omit [LinearOrder V] [LinearOrder W] in
theorem hasLevel_zero : HasLevel L p (0 : (V → Finset W) → M) := fun _ _ => rfl

omit [LinearOrder V] [LinearOrder W] in
theorem HasLevel.add (hf : HasLevel L p f) (hg : HasLevel L p g) : HasLevel L p (f + g) :=
  fun η h => by rw [Pi.add_apply, hf η h, hg η h, add_zero]

omit [LinearOrder V] [LinearOrder W] in
theorem HasLevel.neg (hf : HasLevel L p f) : HasLevel L p (-f) :=
  fun η h => by rw [Pi.neg_apply, hf η h, neg_zero]

omit [LinearOrder V] [LinearOrder W] in
theorem HasLevel.sub (hf : HasLevel L p f) (hg : HasLevel L p g) : HasLevel L p (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

omit [LinearOrder V] [LinearOrder W] in
theorem HasLevel.level_eq (hf : HasLevel L p f) : level p f = f := by
  funext η
  by_cases h : #(supp η) = p
  · exact level_of_eq h f
  · rw [level_of_ne h, hf η fun h' => h h'.2]

omit [LinearOrder W] in
theorem level_cut (hS : #S = p) (f : (V → Finset W) → M) : cut L S (level p f) = cut L S f := by
  funext η
  by_cases h : η ∈ L ∧ supp η = S
  · rw [cut_of_mem h.1 h.2, cut_of_mem h.1 h.2, level_of_eq (by rw [h.2, hS])]
  · rw [cut_of_not h, cut_of_not h]

theorem cut_cellCob (f : (V → Finset W) → M) : cut L S (cellCob L f) = suppCob L S f := by
  funext η
  by_cases h : η ∈ L ∧ supp η = S
  · rw [cut_of_mem h.1 h.2, cellCob_of_mem h.1]
    exact (cut_of_mem h.1 h.2 _).symm
  · rw [cut_of_not h, suppCob_of_not h]

omit [LinearOrder W] in
/-- A function of level `p` is determined by its parts for the supports `S` with `p` elements. -/
theorem HasLevel.ext (hf : HasLevel L p f) (hg : HasLevel L p g)
    (h : ∀ S : Finset V, #S = p → cut L S f = cut L S g) : f = g := by
  funext η
  by_cases hη : η ∈ L ∧ #(supp η) = p
  · rw [← cut_of_mem hη.1 rfl f, h _ hη.2, cut_of_mem hη.1 rfl]
  · rw [hf η hη, hg η hη]

/-- The coboundary of a function of level `p` has only parts of the levels `p` and `p + 1`. -/
theorem cellCob_eq_level_add_level (hf : HasLevel L p f) :
    cellCob L f = level p (cellCob L f) + level (p + 1) (cellCob L f) := by
  funext η
  rw [Pi.add_apply]
  by_cases h₁ : #(supp η) = p
  · rw [level_of_eq h₁, level_of_ne (by omega), add_zero]
  by_cases h₂ : #(supp η) = p + 1
  · rw [level_of_eq h₂, level_of_ne (by omega), zero_add]
  rw [level_of_ne h₁, level_of_ne h₂, add_zero]
  by_cases hη : η ∈ L
  swap
  · exact cellCob_of_notMem hη f
  rw [cellCob_of_mem hη, totalCob_apply]
  refine sum_eq_zero fun v _ => sum_eq_zero fun w _ => ?_
  rw [hf _ fun h => ?_, smul_zero]
  have hsub : supp η ⊆ insert v (supp (eraseAt η v w)) := fun u hu => by
    by_cases huv : u = v
    · exact huv ▸ mem_insert_self _ _
    · refine mem_insert_of_mem ?_
      rwa [mem_supp, eraseAt_of_ne huv, ← mem_supp]
  have h₃ := (card_le_card hsub).trans (card_insert_le _ _)
  have h₄ := card_le_card (supp_eraseAt_subset η v w)
  rw [h.2] at h₃ h₄
  omega

/-- The two parts of the coboundary anticommute. -/
theorem level_cellCob_level_cellCob (hf : HasLevel L p f) :
    level (p + 1) (cellCob L (level p (cellCob L f))) =
      -level (p + 1) (cellCob L (level (p + 1) (cellCob L f))) := by
  rw [eq_neg_iff_add_eq_zero, ← map_add, ← map_add, ← cellCob_eq_level_add_level hf,
    cellCob_cellCob, map_zero]

variable (L p) in
/-- Two functions differ by the part of level `p` of the coboundary of a function of level `p`. -/
def LevelCohomologous (f g : (V → Finset W) → M) : Prop :=
  ∃ h, HasLevel L p h ∧ f = g + level p (cellCob L h)

theorem LevelCohomologous.symm (h : LevelCohomologous L p f g) : LevelCohomologous L p g f := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨-k, hk.neg, by rw [h, map_neg, map_neg, add_neg_cancel_right]⟩

theorem LevelCohomologous.trans (h₁ : LevelCohomologous L p f g) (h₂ : LevelCohomologous L p g h) :
    LevelCohomologous L p f h := by
  obtain ⟨k, hk, h₁⟩ := h₁
  obtain ⟨l, hl, h₂⟩ := h₂
  exact ⟨l + k, hl.add hk, by rw [h₁, h₂, map_add, map_add, add_assoc]⟩

theorem LevelCohomologous.add {f' g' : (V → Finset W) → M} (h₁ : LevelCohomologous L p f g)
    (h₂ : LevelCohomologous L p f' g') : LevelCohomologous L p (f + f') (g + g') := by
  obtain ⟨k, hk, h₁⟩ := h₁
  obtain ⟨l, hl, h₂⟩ := h₂
  exact ⟨k + l, hk.add hl, by rw [h₁, h₂, map_add, map_add, add_add_add_comm]⟩

/-- Functions of level `p` are cohomologous if and only if their parts for all supports with `p`
elements are cohomologous. -/
theorem levelCohomologous_iff (hf : HasLevel L p f) (hg : HasLevel L p g) :
    LevelCohomologous L p f g ↔
      ∀ S : Finset V, #S = p → Cohomologous L S (cut L S f) (cut L S g) := by
  have key : ∀ (h k : (V → Finset W) → M) (S : Finset V), HasLevel L p h → #S = p →
      cut L S h = cut L S k → suppCob L S h = suppCob L S (cut L S k) := by
    intro h k S hh hS hk
    rw [← hk]
    funext η
    by_cases hη : η ∈ L ∧ supp η = S
    swap
    · rw [suppCob_of_not hη, suppCob_of_not hη]
    rw [suppCob_apply hη.1 hη.2, suppCob_apply hη.1 hη.2]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    have hL := L.lower (eraseAt_le η v w) hη.1
    by_cases h' : supp (eraseAt η v w) = S
    · rw [cut_of_mem hL h']
    · rw [cut_of_not fun h => h' h.2, hh _ fun h => h' (eq_of_subset_of_card_le
        (hη.2 ▸ supp_eraseAt_subset η v w) (by rw [h.2, hS]))]
  constructor
  · rintro ⟨h, hh, rfl⟩ S hS
    refine ⟨cut L S h, supported_cut h, ?_⟩
    rw [map_add, level_cut hS, cut_cellCob, key h h S hh hS rfl]
  · intro H
    choose k hk hk' using H
    let h : (V → Finset W) → M := fun η => if hη : #(supp η) = p then k (supp η) hη η else 0
    have hcut : ∀ S (hS : #S = p), cut L S h = cut L S (k S hS) := by
      intro S hS
      funext η
      by_cases hη : η ∈ L ∧ supp η = S
      · obtain ⟨hη, rfl⟩ := hη
        rw [cut_of_mem hη rfl, cut_of_mem hη rfl]
        exact dite_eq_left hS
      · rw [cut_of_not hη, cut_of_not hη]
    have hh : HasLevel L p h := by
      intro η hη
      by_cases hp : #(supp η) = p
      · exact (dite_eq_left hp).trans (hk _ hp η fun h => hη ⟨h.1, hp⟩)
      · exact dite_eq_right hp
    refine ⟨h, hh, hf.ext (hg.add (hasLevel_level_cellCob h)) fun S hS => ?_⟩
    rw [map_add, level_cut hS, cut_cellCob, key h _ S hh hS (hcut S hS), cut_eq_self (hk S hS),
      hk' S hS]

/-! ### Sizes -/

variable (p) in
/-- The part of a function on the cells `η` of size `p`, that is, with `p` vertices. -/
def sizePart : ((V → Finset W) → M) →+ ((V → Finset W) → M) where
  toFun f η := if size η = p then f η else 0
  map_zero' := by
    funext η
    simp
  map_add' f g := by
    funext η
    dsimp only [Pi.add_apply]
    split_ifs
    · rfl
    · rw [add_zero]

omit [LinearOrder V] [LinearOrder W] in
theorem sizePart_of_eq (h : size η = p) (f : (V → Finset W) → M) : sizePart p f η = f η :=
  ite_eq_left h

omit [LinearOrder V] [LinearOrder W] in
theorem sizePart_of_ne (h : size η ≠ p) (f : (V → Finset W) → M) : sizePart p f η = 0 :=
  ite_eq_right h

omit [LinearOrder V] [LinearOrder W] in
theorem sizePart_eq_self (h : ∀ η, size η ≠ p → f η = 0) : sizePart p f = f := by
  funext η
  by_cases hη : size η = p
  · exact sizePart_of_eq hη f
  · rw [sizePart_of_ne hη, h η hη]

omit [LinearOrder V] [LinearOrder W] in
theorem sizePart_level (q : ℕ) (f : (V → Finset W) → M) :
    sizePart p (level q f) = level q (sizePart p f) := by
  funext η
  by_cases h : size η = p <;> by_cases h' : #(supp η) = q
  · rw [sizePart_of_eq h, level_of_eq h', level_of_eq h', sizePart_of_eq h]
  · rw [sizePart_of_eq h, level_of_ne h', level_of_ne h']
  · rw [sizePart_of_ne h, level_of_eq h', sizePart_of_ne h]
  · rw [sizePart_of_ne h, level_of_ne h']

theorem sizePart_cellCob (f : (V → Finset W) → M) :
    sizePart (p + 1) (cellCob L f) = cellCob L (sizePart p f) := by
  funext η
  by_cases hη : η ∈ L
  · rw [cellCob_of_mem hη, totalCob_apply]
    by_cases h : size η = p + 1
    · rw [sizePart_of_eq h, cellCob_of_mem hη, totalCob_apply]
      refine sum_congr rfl fun v _ => sum_congr rfl fun w hw => ?_
      rw [sizePart_of_eq]
      have := size_eraseAt hw
      omega
    · rw [sizePart_of_ne h]
      symm
      refine sum_eq_zero fun v _ => sum_eq_zero fun w hw => ?_
      rw [sizePart_of_ne, smul_zero]
      have := size_eraseAt hw
      have : 0 < size η := lt_of_lt_of_le (card_pos.2 ⟨w, hw⟩)
        (single_le_sum (f := fun v => #(η v)) (fun _ _ => Nat.zero_le _) (mem_univ v))
      omega
  · rw [cellCob_of_notMem hη]
    by_cases h : size η = p + 1
    · rw [sizePart_of_eq h, cellCob_of_notMem hη]
    · exact sizePart_of_ne h _

omit [LinearOrder V] [LinearOrder W] in
theorem HasLevel.sizePart (q : ℕ) (hf : HasLevel L p f) :
    HasLevel L p (JoinComplex.sizePart q f) := fun η h => by
  by_cases h' : size η = q
  · rw [sizePart_of_eq h', hf η h]
  · exact sizePart_of_ne h' f

end Level

end TopComb.JoinComplex
