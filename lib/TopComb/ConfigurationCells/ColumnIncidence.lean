module

public import TopComb.ConfigurationCells.BinaryWords
public import TopComb.ConfigurationCells.ColumnWords
public import TopComb.ConfigurationCells.Rays
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# Incidence numbers of the cells of configurations in the plane

A cell of the space of unordered configurations of `N + 1` points in the plane has a type
`l : Fin N → Fin 2`. Its points are arranged in columns of points with the same first coordinate;
the word of the numbers of points in the columns is `columnWord l`.

* `exists_eq_update`: if `codim a = codim l + 1` and `rayPerms l a` is not empty, then `a` arises
  from `l` by joining two neighbouring columns;
* `mem_rayPerms_update`: in this case `rayPerms l a` consists of the permutations that preserve the
  columns of `a` and are increasing on the columns of `l`;
* `card_rayPerms_update`: their number is the binomial coefficient `(k + k').choose k`, where `k`
  and `k'` are the numbers of points in the two columns;
* `odd_card_rayPerms_iff`: for `codim a = codim l + 1` the number of elements of `rayPerms l a` is
  odd if and only if `OddMerge (columnWord l) (columnWord a)`.
-/

noncomputable section

namespace TopComb.ConfigurationCells

variable {N : ℕ} {l a : Fin N → Fin 2} {x : Tuple 2 N} {σ : Equiv.Perm (Fin (N + 1))}

theorem fst_lt_of_col_lt (hx : x ∈ chart a) {i j : Fin (N + 1)} (h : col a i < col a j) :
    x i 0 < x j 0 := by
  obtain ⟨k, h₁, h₂, h₃⟩ := exists_gap_of_col_lt a h
  have := hx i j k h₁ h₂ fun k' _ _ ↦ h₃ ▸ Fin.zero_le _
  rwa [h₃] at this

theorem fst_eq_of_mem_cell (hx : x ∈ cell l) {k : Fin N} (hk : l k = 1) :
    x k.castSucc 0 = x k.succ 0 := (hx k).1 0 (hk ▸ Fin.zero_lt_one)

theorem fst_mono_of_mem_cell (hx : x ∈ cell l) : Monotone fun i ↦ x i 0 := by
  refine Fin.monotone_iff_le_succ.mpr fun k ↦ ?_
  rcases eq_zero_or_eq_one (l k) with h | h
  · have := (hx k).2
    rw [h] at this
    exact this.le
  · exact (fst_eq_of_mem_cell hx h).le

/-- A renumbering of a tuple of `chart a` into a cell preserves the columns of `a`. -/
theorem col_perm_eq (hx : x ∈ chart a) (hσ : x ∘ σ ∈ cell l) (i : Fin (N + 1)) :
    col a (σ i) = col a i := by
  have h₁ : Monotone (col a ∘ σ) := fun i j hij ↦ not_lt.mp fun h ↦
    absurd (fst_mono_of_mem_cell hσ hij) (not_le.mpr (fst_lt_of_col_lt hx h))
  have h₂ : Monotone (col a ∘ (1 : Equiv.Perm (Fin (N + 1)))) := fun _ _ h ↦ col_mono a h
  exact congrFun (Tuple.unique_monotone h₁ h₂) i

theorem eq_one_of_mem_cell (hx : x ∈ chart a) (hσ : x ∘ σ ∈ cell l) {k : Fin N} (hk : l k = 1) :
    a k = 1 := by
  rw [← col_castSucc_eq_iff, ← col_perm_eq hx hσ k.castSucc, ← col_perm_eq hx hσ k.succ]
  have h : x (σ k.castSucc) 0 = x (σ k.succ) 0 := fst_eq_of_mem_cell hσ hk
  exact le_antisymm (not_lt.mp fun hlt ↦ (fst_lt_of_col_lt hx hlt).ne' h)
    (not_lt.mp fun hlt ↦ (fst_lt_of_col_lt hx hlt).ne h)

/-- If `codim a = codim l + 1` and `rayPerms l a` is not empty, then `a` arises from `l` by joining
two neighbouring columns. -/
theorem exists_eq_update (h : codim a = codim l + 1) (hσ : σ ∈ rayPerms l a) :
    ∃ q, l q = 0 ∧ a = Function.update l q 1 := by
  obtain ⟨x, hx, hxσ⟩ := mem_rayPerms.mp hσ
  have hle (k) : (l k : ℕ) ≤ a k := by
    rcases eq_zero_or_eq_one (l k) with hk | hk
    · simp [hk]
    · rw [hk, eq_one_of_mem_cell hx hxσ hk]
  obtain ⟨q, -, hq⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun k ↦ (l k : ℕ))
    (g := fun k ↦ (a k : ℕ)) (by change codim l < codim a; omega)
  have hlq : l q = 0 := (eq_zero_or_eq_one (l q)).resolve_right fun hl ↦ by
    have := (a q).2
    rw [hl, Fin.val_one] at hq
    omega
  have haq : a q = 1 := (eq_zero_or_eq_one (a q)).resolve_left fun ha ↦ by
    rw [ha, Fin.val_zero] at hq
    omega
  refine ⟨q, hlq, ?_⟩
  have hsum : codim (Function.update l q 1) = codim l + 1 := by
    have := sum_add_length_columnWord l
    have h' := sum_add_length_columnWord (Function.update l q 1)
    obtain ⟨p, k, k', s, -, h₁, h₂⟩ := exists_columnWord_update hlq
    rw [h₁] at this
    rw [h₂] at h'
    simp only [List.length_append, List.length_cons] at this h'
    unfold codim
    omega
  have hle' (k) (_ : k ∈ Finset.univ) : (Function.update l q 1 k : ℕ) ≤ a k := by
    by_cases hk : k = q
    · subst hk
      simp [haq]
    · simpa [hk] using hle k
  have := (Finset.sum_eq_sum_iff_of_le hle').mp (hsum.trans h.symm)
  exact funext fun k ↦ (Fin.ext (this k (Finset.mem_univ k))).symm

/-! ### The permutations -/

section Update

variable {q : Fin N} (hq : l q = 0)

include hq

/-- The renumberings of the chart of `a` into the cell of `l`, if `a` arises from `l` by joining two
neighbouring columns: they preserve the columns of `a` and are increasing on the columns of `l`. -/
theorem mem_rayPerms_update : σ ∈ rayPerms l (Function.update l q 1) ↔
    (∀ i, col (Function.update l q 1) (σ i) = col (Function.update l q 1) i) ∧
      ∀ k, l k = 1 → σ k.castSucc < σ k.succ := by
  set a := Function.update l q 1 with ha
  constructor
  · intro hσ
    obtain ⟨x, hx, hxσ⟩ := mem_rayPerms.mp hσ
    refine ⟨col_perm_eq hx hxσ, fun k hk ↦ ?_⟩
    have h₁ : x (σ k.castSucc) 1 < x (σ k.succ) 1 := by
      have := (hxσ k).2
      rwa [hk] at this
    have h₀ : x (σ k.castSucc) 0 = x (σ k.succ) 0 := fst_eq_of_mem_cell hxσ hk
    by_contra hlt
    rcases eq_or_lt_of_le (not_lt.mp hlt) with he | hlt
    · rw [he] at h₁
      exact lt_irrefl _ h₁
    · obtain ⟨g, hg₁, hg₂, hg₃⟩ := exists_min_gap a hlt
      have := hx _ _ g hg₁ hg₂ hg₃
      rcases eq_zero_or_eq_one (a g) with hg | hg
      · rw [hg] at this
        exact this.ne h₀.symm
      · rw [hg] at this
        exact lt_asymm this h₁
  · rintro ⟨h₁, h₂⟩
    -- the first coordinate of the point `σ j` is the number of the column of `j` in `l`
    refine mem_rayPerms.mpr ⟨fun i ↦ !₂[(col l (σ.symm i) : ℝ), (i.1 : ℝ)], ?_, fun k ↦ ?_⟩
    · intro i j k hi hj hk
      rcases eq_zero_or_eq_one (a k) with hak | hak
      · rw [hak]
        change (col l (σ.symm i) : ℝ) < col l (σ.symm j)
        have h₃ := col_lt_of_gap a hi hj hak
        rw [← σ.apply_symm_apply i, ← σ.apply_symm_apply j, h₁, h₁] at h₃
        have h₄ := lt_of_col_lt a h₃
        rw [Nat.cast_lt, col_eq_update hq, col_eq_update hq (σ.symm j), ← ha]
        split_ifs <;> omega
      · rw [hak]
        change (i.1 : ℝ) < j.1
        exact Nat.cast_lt.mpr (hi.trans_lt hj)
    · rcases eq_zero_or_eq_one (l k) with hk | hk
      · rw [hk]
        refine ⟨fun m hm ↦ absurd hm (Fin.not_lt_zero m), ?_⟩
        change (col l (σ.symm (σ k.castSucc)) : ℝ) < col l (σ.symm (σ k.succ))
        rw [σ.symm_apply_apply, σ.symm_apply_apply]
        exact Nat.cast_lt.mpr (col_castSucc_lt l hk)
      · rw [hk]
        refine ⟨fun m hm ↦ ?_, ?_⟩
        · obtain rfl : m = 0 := by omega
          change (col l (σ.symm (σ k.castSucc)) : ℝ) = col l (σ.symm (σ k.succ))
          rw [σ.symm_apply_apply, σ.symm_apply_apply, (col_castSucc_eq_iff l).mpr hk]
        · change ((σ k.castSucc).1 : ℝ) < (σ k.succ).1
          exact Nat.cast_lt.mpr (h₂ k hk)

end Update

/-- A permutation that is increasing on the neighbours in the columns of `l` is increasing on
the columns of `l`. -/
theorem le_of_col_eq (h : ∀ k, l k = 1 → σ k.castSucc < σ k.succ) {i j : Fin (N + 1)} (hij : i ≤ j)
    (hc : col l i = col l j) : σ i ≤ σ j := by
  obtain ⟨j, hj⟩ := j
  change i.1 ≤ j at hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    let k : Fin N := ⟨j, by omega⟩
    have h₁ : col l i ≤ col l k.castSucc := col_mono l hij
    have h₂ : col l k.castSucc ≤ col l k.succ := col_mono l (Nat.le_succ j)
    change col l i = col l k.succ at hc
    exact (ih (by omega) (by change col l i = col l k.castSucc; omega)).trans
      (h k ((col_castSucc_eq_iff l).mp (by omega))).le

/-! ### Counting -/

/-- The number of the column in which a point is placed, if the column `c` is divided into the
points of `T` and the other points. -/
def splitCol (a : Fin N → Fin 2) (c : ℕ) (T : Finset (Fin (N + 1))) (i : Fin (N + 1)) : ℕ :=
  if i ∈ T ∨ col a i < c then col a i else col a i + 1

section Count

variable {q : Fin N} (hq : l q = 0)

include hq

theorem col_eq_ite (i : Fin (N + 1)) : col l i =
    if col l i = col l q.castSucc ∨ col (Function.update l q 1) i < col l q.castSucc then
      col (Function.update l q 1) i else col (Function.update l q 1) i + 1 := by
  have h₁ := col_eq_update hq i
  have h₂ : i.1 ≤ q.1 → col l i ≤ col l q.castSucc := fun h ↦ col_mono l h
  have h₃ : q.1 < i.1 → col l q.castSucc < col l i := fun h ↦ col_lt_of_gap l le_rfl h hq
  split_ifs at h₁ ⊢ <;> omega

/-- The points in the column that arises by joining the columns `c` and `c + 1` of `l`. -/
theorem col_update_eq_iff (i : Fin (N + 1)) :
    col (Function.update l q 1) i = col l q.castSucc ↔
      col l i = col l q.castSucc ∨ col l i = col l q.castSucc + 1 := by
  have h₁ := col_eq_update hq i
  have h₂ : i.1 ≤ q.1 → col l i ≤ col l q.castSucc := fun h ↦ col_mono l h
  have h₃ : q.1 < i.1 → col l q.castSucc < col l i := fun h ↦ col_lt_of_gap l le_rfl h hq
  split_ifs at h₁ <;> omega

/-- For the permutation `σ` of `rayPerms` the column of `σ⁻¹ i` in `l` is determined by the set of
the points that `σ` moves to the first of the two columns. -/
theorem col_symm_eq_splitCol (hσ : σ ∈ rayPerms l (Function.update l q 1)) :
    col l ∘ σ.symm = splitCol (Function.update l q 1) (col l q.castSucc)
      (Finset.univ.filter fun i ↦ col l (σ.symm i) = col l q.castSucc) := by
  funext i
  have h := ((mem_rayPerms_update hq).mp hσ).1 (σ.symm i)
  rw [σ.apply_symm_apply] at h
  rw [Function.comp_apply, splitCol, h]
  simpa using col_eq_ite hq (σ.symm i)

theorem eq_sort_of_mem_rayPerms (hσ : σ ∈ rayPerms l (Function.update l q 1)) :
    σ = Tuple.sort (col l ∘ σ.symm) := by
  have h : (col l ∘ σ.symm) ∘ σ = col l := by
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  refine Tuple.eq_sort_iff.mpr ⟨by rw [h]; exact fun _ _ hij ↦ col_mono l hij, fun i j hij hc ↦ ?_⟩
  refine le_of_col_eq ((mem_rayPerms_update hq).mp hσ).2 hij ?_
  simpa using hc

/-- The sorted version of `splitCol` is the column number for `l`, if `T` has as many points as
the first of the two columns. -/
theorem splitCol_comp_sort {T : Finset (Fin (N + 1))}
    (hT : ∀ i ∈ T, col (Function.update l q 1) i = col l q.castSucc)
    (hc : T.card = (Finset.univ.filter fun i ↦ col l i = col l q.castSucc).card) :
    splitCol (Function.update l q 1) (col l q.castSucc) T ∘
      Tuple.sort (splitCol (Function.update l q 1) (col l q.castSucc) T) = col l := by
  classical
  set a := Function.update l q 1 with ha
  set c := col l q.castSucc with hcdef
  set h := splitCol a c T with hh
  have hl := col_eq_ite hq
  have hu := col_update_eq_iff hq
  rw [← ha, ← hcdef] at hl hu
  -- the two functions take every value equally often
  have hfib (v : ℕ) : (Finset.univ.filter fun i ↦ col l i = v).card =
      (Finset.univ.filter fun i ↦ h i = v).card := by
    have hsame (hv : v ≠ c) (hv' : v ≠ c + 1) : (Finset.univ.filter fun i ↦ col l i = v).card =
        (Finset.univ.filter fun i ↦ h i = v).card := by
      congr 1
      ext i
      have h₁ := hl i
      have h₂ := hu i
      have h₃ := hT i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hh, splitCol]
      by_cases hi : i ∈ T
      · have h₃ := h₃ hi
        simp only [hi, true_or, ite_true]
        split_ifs at h₁ <;> omega
      · simp only [hi, false_or]
        split_ifs at h₁ ⊢ <;> omega
    have hfirst : (Finset.univ.filter fun i ↦ h i = c) = T := by
      ext i
      have h₃ := hT i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hh, splitCol]
      by_cases hi : i ∈ T
      · simp [hi, h₃ hi]
      · simp only [hi, false_or, iff_false]
        split_ifs <;> omega
    by_cases hv : v = c
    · rw [hv, ← hc, hfirst]
    by_cases hv' : v = c + 1
    · have e₁ : (Finset.univ.filter fun i ↦ col l i = c + 1) =
          (Finset.univ.filter fun i ↦ col a i = c) \ Finset.univ.filter fun i ↦ col l i = c := by
        ext i
        have h₂ := hu i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        omega
      have e₂ : (Finset.univ.filter fun i ↦ h i = c + 1) =
          (Finset.univ.filter fun i ↦ col a i = c) \ T := by
        ext i
        have h₃ := hT i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, hh, splitCol]
        by_cases hi : i ∈ T
        · simp [hi, h₃ hi]
        · simp only [hi, false_or, not_false_eq_true, and_true]
          split_ifs <;> omega
      rw [hv', e₁, e₂, Finset.card_sdiff_of_subset, Finset.card_sdiff_of_subset, hc]
      · exact fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hT i hi⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact (hu i).mpr (.inl hi)
    · exact hsame hv hv'
  have hcard (v : ℕ) : Fintype.card {i // col l i = v} = Fintype.card {i // h i = v} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, hfib v]
  let ρ : Equiv.Perm (Fin (N + 1)) := Equiv.ofFiberEquiv fun v ↦ Fintype.equivOfCardEq (hcard v)
  have hρ : h ∘ ρ = col l := funext fun i ↦ Equiv.ofFiberEquiv_map _ i
  rw [← hρ]
  exact Tuple.unique_monotone (Tuple.monotone_sort h) (hρ ▸ fun _ _ hij ↦ col_mono l hij)

/-- The number of permutations is a binomial coefficient. -/
theorem card_rayPerms_update : (rayPerms l (Function.update l q 1)).card =
    ((Finset.univ.filter fun i ↦ col (Function.update l q 1) i = col l q.castSucc).card).choose
      (Finset.univ.filter fun i ↦ col l i = col l q.castSucc).card := by
  classical
  rw [← Finset.card_powersetCard]
  refine Finset.card_bij (fun σ _ ↦ Finset.univ.filter fun i ↦ col l (σ.symm i) = col l q.castSucc)
    (fun σ hσ ↦ ?_) (fun σ hσ τ hτ h ↦ ?_) fun T hT ↦ ?_
  · refine Finset.mem_powersetCard.mpr ⟨fun i hi ↦ ?_, Finset.card_equiv σ.symm (by simp)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have := ((mem_rayPerms_update hq).mp hσ).1 (σ.symm i)
    rw [σ.apply_symm_apply] at this
    exact this.trans ((col_update_eq_iff hq _).mpr (.inl hi))
  · rw [eq_sort_of_mem_rayPerms hq hσ, eq_sort_of_mem_rayPerms hq hτ, col_symm_eq_splitCol hq hσ,
      col_symm_eq_splitCol hq hτ, h]
  · obtain ⟨hT, hc⟩ := Finset.mem_powersetCard.mp hT
    have hT (i) (hi : i ∈ T) := (Finset.mem_filter.mp (hT hi)).2
    have hs := splitCol_comp_sort hq hT hc
    set a := Function.update l q 1 with ha
    set c := col l q.castSucc with hcdef
    set h := splitCol a c T with hh
    have hs' (i) : h (Tuple.sort h i) = col l i := congrFun hs i
    -- both column numbers for `a` are obtained in the same way from those for `l`
    have h₁ (i) : col a i = if h i ≤ c then h i else h i - 1 := by
      have := hT i
      simp only [hh, splitCol]
      by_cases hi : i ∈ T
      · simp [hi, this hi]
      · simp only [hi, false_or]
        split_ifs <;> omega
    have h₂ (i) : col a i = if col l i ≤ c then col l i else col l i - 1 := by
      have h₃ := col_eq_ite hq i
      rw [← ha, ← hcdef] at h₃
      have h₄ := col_update_eq_iff hq i
      rw [← ha, ← hcdef] at h₄
      split_ifs at h₃ ⊢ <;> omega
    refine ⟨Tuple.sort h, (mem_rayPerms_update hq).mpr ⟨fun i ↦ ?_, fun k hk ↦ ?_⟩, ?_⟩
    · rw [← ha, h₁, h₂ i, hs']
    · refine lt_of_le_of_ne (Tuple.isStable_sort h (Nat.le_succ k.1) ?_) ?_
      · rw [hs', hs', (col_castSucc_eq_iff l).mpr hk]
      · exact (Tuple.sort h).injective.ne (Fin.castSucc_lt_succ (i := k)).ne
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hs', Equiv.apply_symm_apply]
      have := hT i
      simp only [hh, splitCol]
      by_cases hi : i ∈ T
      · simp [hi, this hi]
      · simp only [hi, false_or, iff_false]
        split_ifs <;> omega

end Count

/-! ### Comparison with words -/

/-- **Incidence numbers in the plane.** If `a` arises from `l` by joining the column with the gap
`q` at its end and the next column, and these columns have `k` and `k'` points, then `rayPerms l a`
has `(k + k').choose k` elements. -/
theorem exists_card_rayPerms {q : Fin N} (hq : l q = 0) :
    ∃ p k k' s, p.length = col l q.castSucc ∧ columnWord l = p ++ k :: k' :: s ∧
      columnWord (Function.update l q 1) = p ++ (k + k') :: s ∧
      (rayPerms l (Function.update l q 1)).card = (k + k').choose k := by
  obtain ⟨p, k, k', s, h₁, h₂, h₃⟩ := exists_columnWord_update hq
  refine ⟨p, k, k', s, h₁, h₂, h₃, ?_⟩
  rw [card_rayPerms_update hq, ← getD_columnWord, ← getD_columnWord, h₂, h₃, ← h₁]
  simp

theorem oddMerge_append (p s : List ℕ) {k k' : ℕ} (h : Odd ((k + k').choose k)) :
    OddMerge (p ++ k :: k' :: s) (p ++ (k + k') :: s) := by
  induction p with
  | nil => exact .here s h
  | cons x p ih => exact .cons x ih

theorem OddMerge.exists_append {w u : List ℕ} (h : OddMerge w u) :
    ∃ p k k' s, w = p ++ k :: k' :: s ∧ u = p ++ (k + k') :: s ∧ Odd ((k + k').choose k) := by
  induction h with
  | @here k k' s h => exact ⟨[], k, k', s, rfl, rfl, h⟩
  | cons x _ ih =>
    obtain ⟨p, k, k', s, rfl, rfl, h⟩ := ih
    exact ⟨x :: p, k, k', s, rfl, rfl, h⟩

/-- The number of elements of `rayPerms l a` is odd if and only if the word of `a` arises from the
word of `l` by adding two neighbouring letters `k` and `k'` with `(k + k').choose k` odd. -/
theorem odd_card_rayPerms_iff (h : codim a = codim l + 1) :
    Odd (rayPerms l a).card ↔ OddMerge (columnWord l) (columnWord a) := by
  constructor
  · intro ho
    obtain ⟨σ, hσ⟩ := Finset.card_pos.mp ho.pos
    obtain ⟨q, hq, rfl⟩ := exists_eq_update h hσ
    obtain ⟨p, k, k', s, -, h₁, h₂, h₃⟩ := exists_card_rayPerms hq
    rw [h₁, h₂]
    exact oddMerge_append p s (h₃ ▸ ho)
  · intro hm
    obtain ⟨p, k, k', s, h₁, h₂, ho⟩ := hm.exists_append
    obtain ⟨q, hq, hqp⟩ := exists_col_eq l (c := p.length) (by rw [h₁]; simp)
    obtain ⟨p', k₁, k₁', s', h₃, h₄, h₅, h₆⟩ := exists_card_rayPerms hq
    obtain ⟨rfl, h₇⟩ := List.append_inj (h₁.symm.trans h₄) (hqp.symm.trans h₃.symm)
    obtain ⟨rfl, h₈⟩ := List.cons_eq_cons.mp h₇
    obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp h₈
    rw [columnWord_injective (h₂.trans h₅.symm), h₆]
    exact ho

end TopComb.ConfigurationCells
