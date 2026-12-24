module

public import TopComb.HomPlus.ArcMatching

/-!
# The critical arc pictures

This file determines the arc pictures of the cycle `C_m` that are not matched by the matching of
`HomPlus/ArcMatching.lean`, for a fixed number `t > 0` of arcs.

* `JoinComplex.ArcPicture.IsFull.card_le`: a full picture with `t` arcs has at least `2 t` and at
  most `m - t` vertices. Hence there is none for `3 t > m`
  (`JoinComplex.ArcPicture.IsFull.three_mul_le`).
* `JoinComplex.topPicture`, `JoinComplex.belowPicture`,
  `JoinComplex.ArcPicture.IsCritical.eq_or_eq`: for `3 t < m` there are two critical pictures. They
  have `m - t` and `m - t - 1` vertices.
* `JoinComplex.residuePicture`, `JoinComplex.ArcPicture.IsFull.exists_eq_residuePicture`: for
  `3 t = m` there are three critical pictures, and these are all full pictures with `t` arcs. The
  complements of their sets of vertices are the residue classes modulo `3`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.6.3, pp. 371–372.
  The choice of the critical pictures differs from the text.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.JoinComplex

variable {m : ℕ} [NeZero m] {S : Finset (Fin m)} {i : ArcPicture m} {x y : Fin m} {t : ℕ}

theorem val_add_one' (hm : 2 ≤ m) (x : Fin m) :
    (x + 1).val = if x.val + 1 = m then 0 else x.val + 1 := by
  have h1 : (1 : Fin m).val = 1 := by
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    rfl
  rw [Fin.val_add, h1]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem val_sub_one' (hm : 2 ≤ m) (x : Fin m) :
    (x - 1).val = if x.val = 0 then m - 1 else x.val - 1 := by
  have h := val_add_one' hm (x - 1)
  rw [sub_add_cancel] at h
  split_ifs at h ⊢ <;> omega

theorem val_zero_sub_one (hm : 2 ≤ m) : (0 - 1 : Fin m).val = m - 1 := by
  rw [val_sub_one' hm, ite_eq_left (by simp)]

/-! ### The number of arcs and the number of gaps -/

/-- A proper subset of the cycle without isolated vertices has as many arcs as gaps. -/
theorem card_leftEnds (h : IsSpread S) : #(leftEnds S) = #(gapStarts S) := by
  have h₁ : #{x | x - 1 ∈ S} = #S := by
    refine card_bij (fun x _ => x - 1) (fun x hx => (mem_filter.1 hx).2)
      (fun x _ y _ h => sub_left_injective h) fun y hy =>
        ⟨y + 1, mem_filter.2 ⟨mem_univ _, by rwa [add_sub_cancel_right]⟩, add_sub_cancel_right y 1⟩
  have h₂ : leftEnds S = {x ∈ S | ¬ x - 1 ∈ S} := by
    ext x
    rw [mem_leftEnds, mem_filter]
    exact and_congr_right fun _ => and_iff_left_of_imp fun h' => h.add_one_mem h'
  have h₃ : gapStarts S = {x ∈ ({x | x - 1 ∈ S} : Finset (Fin m)) | ¬ x ∈ S} := by
    ext x
    rw [mem_gapStarts, mem_filter, mem_filter, and_iff_right (mem_univ x), and_comm]
  have h₄ : ({x ∈ S | x - 1 ∈ S} : Finset (Fin m)) =
      {x ∈ ({x | x - 1 ∈ S} : Finset (Fin m)) | x ∈ S} := by
    ext x
    rw [mem_filter, mem_filter, mem_filter, and_iff_right (mem_univ x), and_comm]
  have h₅ := card_filter_add_card_filter_not (s := S) (fun x => x - 1 ∈ S)
  have h₆ := card_filter_add_card_filter_not (s := ({x | x - 1 ∈ S} : Finset (Fin m))) (· ∈ S)
  rw [← h₂, h₄] at h₅
  rw [← h₃, h₁] at h₆
  omega

theorem ArcPicture.IsFull.card_gapStarts (h : i.IsFull) : #(gapStarts i.verts) = #i.reps := by
  obtain ⟨h₁, h₂⟩ := ArcPicture.isFull_iff.1 h
  rw [h₁, card_leftEnds h₂]

/-- A full picture with `t` arcs has at least `2 t` vertices, and at least `t` vertices do not
belong to it. -/
theorem ArcPicture.IsFull.card_le (h : i.IsFull) :
    2 * #i.reps ≤ #i.verts ∧ #i.verts + #i.reps ≤ m := by
  constructor
  · have h₁ : i.reps ∪ i.reps.image (· + 1) ⊆ i.verts := union_subset
      (i.reps_subset.trans (leftEnds_subset _)) fun x hx => by
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
        exact (mem_leftEnds.1 (i.reps_subset hv)).2.2
    have h₂ : Disjoint i.reps (i.reps.image (· + 1)) := by
      rw [disjoint_right]
      intro x hx hx'
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      have h₃ := (mem_leftEnds.1 (i.reps_subset hx')).2.1
      rw [add_sub_cancel_right] at h₃
      exact h₃ (leftEnds_subset _ (i.reps_subset hv))
    have h₃ := card_le_card h₁
    rw [card_union_of_disjoint h₂, card_image_of_injective _ (add_left_injective 1)] at h₃
    omega
  · have h₁ : Disjoint i.verts (gapStarts i.verts) := disjoint_right.2 fun x hx =>
      (mem_gapStarts.1 hx).1
    have h₂ := card_le_univ (i.verts ∪ gapStarts i.verts)
    rwa [card_union_of_disjoint h₁, h.card_gapStarts, Fintype.card_fin] at h₂

theorem ArcPicture.IsFull.reps_nonempty (h : i.IsFull) : i.reps.Nonempty := by
  have h₁ : (0 : Fin m) ∈ markedHull i.verts i.reps := h ▸ mem_univ 0
  rw [mem_markedHull] at h₁
  rcases h₁ with h₁ | h₁ | h₁ <;> exact ⟨_, (mem_markedSet.1 h₁).2⟩

/-! ### Pictures without movable gaps -/

/-- If no gap is movable, then a gap that does not contain the last vertex has one vertex, and the
next arc has two vertices. -/
theorem of_movable_eq_empty (hS : IsSpread S) (h : movable S = ∅) (hx : x ∈ gapStarts S)
    (hx' : x ≠ 0 - 1) : x + 1 ∈ S ∧ x + 1 + 1 ∈ S ∧ x + 1 + 1 + 1 ∈ gapStarts S := by
  obtain ⟨h₁, h₂⟩ := mem_gapStarts.1 hx
  have h₃ : ¬ (x + 1 + 1 ∈ S ∧ x + 1 + 1 + 1 ∈ S) := fun h' =>
    notMem_empty x (h ▸ mem_movable.2 ⟨⟨h₁, h₂⟩, hx', h'⟩)
  have h₄ : x + 1 + 1 ∈ S := hS.add_one_mem (by rwa [add_sub_cancel_right])
  have h₅ : x + 1 + 1 + 1 ∉ S := fun h => h₃ ⟨h₄, h⟩
  refine ⟨?_, h₄, mem_gapStarts.2 ⟨h₅, by rwa [add_sub_cancel_right]⟩⟩
  have := hS.sub_one_mem h₅
  rwa [add_sub_cancel_right] at this

/-- The set of the vertices `x` with `x + 3 j = m - 1` for some `j < t`. -/
def criticalGaps (m t : ℕ) : Finset (Fin m) := univ.filter fun x => ∃ j < t, x.val + 3 * j + 1 = m

omit [NeZero m] in
theorem mem_criticalGaps : x ∈ criticalGaps m t ↔ ∃ j < t, x.val + 3 * j + 1 = m := by
  simp [criticalGaps]

omit [NeZero m] in
theorem card_criticalGaps (h : 3 * t ≤ m + 2) : #(criticalGaps m t) = t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [card_eq_zero]
    exact eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨j, hj, -⟩ := mem_criticalGaps.1 hx
      omega
  refine Eq.trans (Eq.symm (card_bij (s := range t)
    (fun j hj => (⟨m - 1 - 3 * j, by omega⟩ : Fin m)) ?_ ?_ ?_)) (card_range t)
  · intro j hj
    rw [mem_range] at hj
    refine mem_criticalGaps.2 ⟨j, hj, ?_⟩
    dsimp only
    omega
  · intro j hj j' hj' h
    rw [mem_range] at hj hj'
    have := congrArg Fin.val h
    dsimp only at this
    omega
  · intro x hx
    obtain ⟨j, hj, h'⟩ := mem_criticalGaps.1 hx
    exact ⟨j, mem_range.2 hj, Fin.ext (by dsimp only; omega)⟩

/-- For `3 t < m` a full picture with `t` arcs and without movable gaps has a gap that begins with
the last vertex. -/
theorem last_mem_gapStarts (hS : IsSpread S) (hSu : S ≠ univ) (h : movable S = ∅)
    (ht : 3 * #(gapStarts S) < m) : 0 - 1 ∈ gapStarts S := by
  by_contra h'
  set G := gapStarts S with hG
  have hGne : G.Nonempty := by
    rw [hG, ← card_pos, ← card_leftEnds hS, card_pos]
    exact ⟨_, arcRoot_mem_leftEnds hSu hS.nonempty.choose_spec (hS _)⟩
  have hstep : ∀ x ∈ G, x + 1 + 1 + 1 ∈ G := fun x hx =>
    (of_movable_eq_empty hS h hx fun h'' => h' (h'' ▸ hx)).2.2
  have huniv : G ∪ (G.image (· + 1) ∪ G.image (· + 1 + 1)) = univ :=
    eq_univ_of_add_one_mem (hGne.mono subset_union_left) fun x hx => by
      simp only [mem_union, mem_image] at hx ⊢
      rcases hx with hx | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
      · exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
      · exact Or.inl (hstep y hy)
  have h₁ := card_union_le G (G.image (· + 1) ∪ G.image (· + 1 + 1))
  have h₂ := card_union_le (G.image (· + 1)) (G.image (· + 1 + 1))
  have h₃ := card_image_le (s := G) (f := (· + 1))
  have h₄ := card_image_le (s := G) (f := (· + 1 + 1))
  rw [huniv, card_univ, Fintype.card_fin] at h₁
  omega

/-- For `3 t < m` the gaps of a full picture with `t` arcs and without movable gaps begin with the
vertices `m - 1, m - 4, …, m - 1 - 3 (t - 1)`. -/
theorem gapStarts_eq_criticalGaps (hm : 3 ≤ m) (hS : IsSpread S) (hSu : S ≠ univ)
    (h : movable S = ∅) (ht : 3 * #(gapStarts S) < m) :
    gapStarts S = criticalGaps m #(gapStarts S) := by
  have hm2 : 2 ≤ m := by omega
  have hlast := last_mem_gapStarts hS hSu h ht
  set G := gapStarts S with hG
  have hlval := val_zero_sub_one hm2
  have hstep : ∀ x ∈ G, x.val + 1 ≠ m → x.val + 3 < m ∧ x + 1 + 1 + 1 ∈ G ∧
      (x + 1 + 1 + 1).val = x.val + 3 := by
    intro x hx hxm
    obtain ⟨h₁, h₂, h₃⟩ := of_movable_eq_empty hS h hx fun h' => hxm (by rw [h', hlval]; omega)
    have hne : ∀ y ∈ S, y.val + 1 ≠ m := fun y hy hym => (mem_gapStarts.1 hlast).1 (by
      have : y = 0 - 1 := Fin.ext (by omega)
      rwa [← this])
    have e₁ : (x + 1).val = x.val + 1 := by rw [val_add_one' hm2, ite_eq_right hxm]
    have e₂ : (x + 1 + 1).val = x.val + 2 := by
      rw [val_add_one' hm2, ite_eq_right (hne _ h₁), e₁]
    have e₃ : (x + 1 + 1 + 1).val = x.val + 3 := by
      rw [val_add_one' hm2, ite_eq_right (hne _ h₂), e₂]
    exact ⟨e₃ ▸ (x + 1 + 1 + 1).isLt, h₃, e₃⟩
  -- every gap has an index
  have hidx : ∀ k, ∀ x ∈ G, m - x.val = k → ∃ j, x.val + 3 * j + 1 = m ∧
      ∀ j' ≤ j, ∃ y ∈ G, y.val + 3 * j' + 1 = m := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hx hk
      by_cases hxm : x.val + 1 = m
      · exact ⟨0, by omega, fun j' hj' => ⟨x, hx, by omega⟩⟩
      · obtain ⟨h₁, h₂, h₃⟩ := hstep x hx hxm
        obtain ⟨j, hj, hj'⟩ := ih (m - (x + 1 + 1 + 1).val) (by omega) _ h₂ rfl
        refine ⟨j + 1, by omega, fun j' hjj => ?_⟩
        rcases Nat.lt_or_ge j j' with h' | h'
        · exact ⟨x, hx, by omega⟩
        · exact hj' j' h'
  refine eq_of_subset_of_card_le (fun x hx => ?_) (card_criticalGaps (by omega)).le
  obtain ⟨j, hj, hj'⟩ := hidx _ x hx rfl
  refine mem_criticalGaps.2 ⟨j, ?_, hj⟩
  choose f hf hf' using hj'
  have h₁ : #(range (j + 1)) ≤ #G := by
    refine card_le_card_of_injOn (fun k => if hk : k ≤ j then f k hk else x) (fun k hk => ?_) ?_
    · rw [coe_range, Set.mem_Iio] at hk
      dsimp only
      rw [dite_eq_left (by omega)]
      exact hf _ _
    · intro k hk k' hk' h'
      rw [coe_range, Set.mem_Iio] at hk hk'
      dsimp only at h'
      rw [dite_eq_left (by omega), dite_eq_left (by omega)] at h'
      have h₂ := hf' k (by omega)
      have h₃ := hf' k' (by omega)
      rw [h'] at h₂
      omega
  rw [card_range] at h₁
  omega

/-- The vertices outside of a full picture without movable gaps. -/
theorem notMem_iff_of_movable_eq_empty (hS : IsSpread S) (h : movable S = ∅) :
    y ∉ S ↔ y ∈ gapStarts S ∨ (y = 0 ∧ (0 : Fin m) ∉ S) := by
  constructor
  · intro hy
    by_cases h₁ : y - 1 ∈ S
    · exact Or.inl (mem_gapStarts.2 ⟨hy, h₁⟩)
    · have h₂ : y - 1 ∈ gapStarts S := mem_gapStarts.2 ⟨h₁, hS.sub_one_mem (by
        rwa [sub_add_cancel])⟩
      have h₃ : y - 1 = 0 - 1 := by
        by_contra h'
        have := (of_movable_eq_empty hS h h₂ h').1
        rw [sub_add_cancel] at this
        exact hy this
      have h₄ : y = 0 := sub_left_injective h₃
      exact Or.inr ⟨h₄, h₄ ▸ hy⟩
  · rintro (h' | ⟨rfl, h'⟩)
    · exact (mem_gapStarts.1 h').1
    · exact h'

/-! ### The critical pictures for `3 t < m` -/

variable (m t) in
/-- The complement of the vertices `m - 1, m - 4, …, m - 1 - 3 (t - 1)`. -/
def criticalTop : Finset (Fin m) := (criticalGaps m t)ᶜ

variable (m t) in
/-- The complement of the vertices `m - 1, m - 4, …, m - 1 - 3 (t - 1)` and `0`. -/
def criticalBelow : Finset (Fin m) := (insert 0 (criticalGaps m t))ᶜ

omit [NeZero m] in
theorem mem_criticalTop : x ∈ criticalTop m t ↔ ∀ j < t, x.val + 3 * j + 1 ≠ m := by
  rw [criticalTop, mem_compl, mem_criticalGaps]
  push Not
  rfl

theorem mem_criticalBelow :
    x ∈ criticalBelow m t ↔ x.val ≠ 0 ∧ ∀ j < t, x.val + 3 * j + 1 ≠ m := by
  rw [criticalBelow, mem_compl, mem_insert, not_or, ← mem_compl, ← criticalTop, mem_criticalTop,
    Ne, Fin.ext_iff]
  simp

theorem isSpread_criticalTop (ht : 3 * t < m) (hm : 2 ≤ m) : IsSpread (criticalTop m t) := by
  intro x
  rw [mem_criticalTop, mem_criticalTop, val_add_one' hm, val_sub_one' hm]
  by_contra h
  push Not at h
  obtain ⟨⟨j, hj, h₁⟩, j', hj', h₂⟩ := h
  have := x.isLt
  split_ifs at h₁ h₂ <;> omega

theorem isSpread_criticalBelow (ht : 3 * t < m) (hm : 2 ≤ m) (h0 : 0 < t) :
    IsSpread (criticalBelow m t) := by
  intro x
  rw [mem_criticalBelow, mem_criticalBelow, val_add_one' hm, val_sub_one' hm]
  have := x.isLt
  by_cases hx0 : x.val = 0
  · right
    rw [ite_eq_right (by omega)]
    exact ⟨by omega, fun j hj => by omega⟩
  by_cases hx1 : x.val = 1
  · right
    rw [ite_eq_right (by omega)]
    exact ⟨by omega, fun j hj => by omega⟩
  by_cases hxm : x.val + 1 = m
  · left
    rw [ite_eq_right hx0]
    exact ⟨by omega, fun j hj => by omega⟩
  rw [ite_eq_right hx0, ite_eq_right hxm]
  have h₃ : x.val - 1 ≠ 0 := by omega
  have h₄ : x.val + 1 ≠ 0 := by omega
  by_contra h
  push Not at h
  obtain ⟨j, hj, h₁⟩ := h.1 h₃
  obtain ⟨j', hj', h₂⟩ := h.2 h₄
  omega

theorem gapStarts_criticalTop (ht : 3 * t < m) (hm : 2 ≤ m) :
    gapStarts (criticalTop m t) = criticalGaps m t := by
  ext x
  rw [mem_gapStarts, criticalTop, mem_compl, not_not, and_iff_left_iff_imp, mem_compl,
    mem_criticalGaps, mem_criticalGaps, val_sub_one' hm]
  rintro ⟨j, hj, h₁⟩ ⟨j', hj', h₂⟩
  split_ifs at h₂ <;> omega

theorem gapStarts_criticalBelow (ht : 3 * t < m) (hm : 2 ≤ m) (h0 : 0 < t) :
    gapStarts (criticalBelow m t) = criticalGaps m t := by
  ext x
  rw [mem_gapStarts, criticalBelow, mem_compl, not_not, mem_compl, mem_insert, mem_insert, not_or,
    mem_criticalGaps, mem_criticalGaps, Fin.ext_iff, Fin.ext_iff, val_sub_one' hm]
  have hz : (0 : Fin m).val = 0 := by simp
  rw [hz]
  constructor
  · rintro ⟨h | h, h₁, h₂⟩
    · exact absurd ⟨0, h0, by rw [ite_eq_left h]; omega⟩ h₂
    · exact h
  · rintro ⟨j, hj, h₁⟩
    refine ⟨Or.inr ⟨j, hj, h₁⟩, ?_, ?_⟩
    · split_ifs <;> omega
    · rintro ⟨j', hj', h₂⟩
      split_ifs at h₂ <;> omega

theorem movable_eq_empty_of (hm : 3 ≤ m) (h : gapStarts S = criticalGaps m t)
    (h' : ∀ x ∈ criticalGaps m t, x ∉ S) : movable S = ∅ := by
  have hm2 : 2 ≤ m := by omega
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨h₁, h₂, -, h₃⟩ := mem_movable.1 hx
  obtain ⟨j, hj, hxj⟩ := mem_criticalGaps.1 (h ▸ mem_gapStarts.2 h₁)
  have hx' : x.val + 1 ≠ m := fun hxm => h₂ (Fin.ext (by rw [val_zero_sub_one hm2]; omega))
  refine h' _ (mem_criticalGaps.2 ⟨j - 1, by omega, ?_⟩) h₃
  have e₁ : (x + 1).val = x.val + 1 := by rw [val_add_one' hm2, ite_eq_right hx']
  have e₂ : (x + 1 + 1).val = x.val + 2 := by
    rw [val_add_one' hm2, ite_eq_right (by omega), e₁]
  have e₃ : (x + 1 + 1 + 1).val = x.val + 3 := by
    rw [val_add_one' hm2, ite_eq_right (by omega), e₂]
  omega

/-- The full picture with the vertices `criticalTop m t`. -/
def topPicture (hm : 3 ≤ m) (h0 : 0 < t) (ht : 3 * t < m) : ArcPicture m :=
  ⟨(criticalTop m t, leftEnds (criticalTop m t)),
    (isSpread_criticalTop ht (by omega)).nonempty, fun h => by
      have h₁ : (0 - 1 : Fin m) ∈ criticalTop m t := eq_univ_iff_forall.1 h _
      exact mem_criticalTop.1 h₁ 0 h0 (by rw [val_zero_sub_one (by omega)]; omega), subset_rfl⟩

/-- The full picture with the vertices `criticalBelow m t`. -/
def belowPicture (hm : 3 ≤ m) (h0 : 0 < t) (ht : 3 * t < m) : ArcPicture m :=
  ⟨(criticalBelow m t, leftEnds (criticalBelow m t)),
    (isSpread_criticalBelow ht (by omega) h0).nonempty, fun h => by
      have h₁ : (0 : Fin m) ∈ criticalBelow m t := eq_univ_iff_forall.1 h _
      exact (mem_criticalBelow.1 h₁).1 (by simp), subset_rfl⟩

section

variable (hm : 3 ≤ m) (h0 : 0 < t) (ht : 3 * t < m)

theorem topPicture_isFull : (topPicture hm h0 ht).IsFull :=
  ArcPicture.isFull_iff.2 ⟨rfl, isSpread_criticalTop ht (by omega)⟩

theorem belowPicture_isFull : (belowPicture hm h0 ht).IsFull :=
  ArcPicture.isFull_iff.2 ⟨rfl, isSpread_criticalBelow ht (by omega) h0⟩

theorem card_topPicture :
    #(topPicture hm h0 ht).verts = m - t ∧ #(topPicture hm h0 ht).reps = t := by
  have h₁ := card_criticalGaps (m := m) (t := t) (by omega)
  refine ⟨?_, ?_⟩
  · change #(criticalTop m t) = _
    rw [criticalTop, card_compl, h₁, Fintype.card_fin]
  · rw [← (topPicture_isFull hm h0 ht).card_gapStarts]
    exact (congrArg card (gapStarts_criticalTop ht (by omega))).trans h₁

theorem card_belowPicture :
    #(belowPicture hm h0 ht).verts = m - t - 1 ∧ #(belowPicture hm h0 ht).reps = t := by
  have h₁ := card_criticalGaps (m := m) (t := t) (by omega)
  refine ⟨?_, ?_⟩
  · change #(criticalBelow m t) = _
    rw [criticalBelow, card_compl, card_insert_of_notMem, h₁, Fintype.card_fin]
    · omega
    · rw [mem_criticalGaps]
      rintro ⟨j, hj, h₂⟩
      have : (0 : Fin m).val = 0 := by simp
      omega
  · rw [← (belowPicture_isFull hm h0 ht).card_gapStarts]
    exact (congrArg card (gapStarts_criticalBelow ht (by omega) h0)).trans h₁

theorem topPicture_isCritical : (topPicture hm h0 ht).IsCritical :=
  ArcPicture.isCritical_of_isFull (topPicture_isFull hm h0 ht)
    (movable_eq_empty_of (S := criticalTop m t) hm (gapStarts_criticalTop ht (by omega))
      fun _ hx h => mem_compl.1 h hx)

theorem belowPicture_isCritical : (belowPicture hm h0 ht).IsCritical :=
  ArcPicture.isCritical_of_isFull (belowPicture_isFull hm h0 ht)
    (movable_eq_empty_of (S := criticalBelow m t) hm (gapStarts_criticalBelow ht (by omega) h0)
      fun _ hx h => mem_compl.1 h (mem_insert_of_mem hx))

end

/-- **For `0 < t` and `3 t < m` there are exactly two critical pictures with `t` arcs.** -/
theorem ArcPicture.IsCritical.eq_or_eq (h : i.IsCritical) (hm : 3 ≤ m) (h0 : 0 < t)
    (ht : 3 * t < m) (hi : #i.reps = t) : i = topPicture hm h0 ht ∨ i = belowPicture hm h0 ht := by
  have hif : i.IsFull := by
    by_contra h'
    rw [(h.of_not_isFull h').1, card_empty] at hi
    omega
  obtain ⟨hV, hT⟩ := ArcPicture.isFull_iff.1 hif
  have hmov := h.movable_eq_empty hm hif
  have hG : #(gapStarts i.verts) = t := hif.card_gapStarts.trans hi
  have h₁ := gapStarts_eq_criticalGaps hm hT i.ne_univ hmov (by omega)
  rw [hG] at h₁
  have h₂ : ∀ y, y ∉ i.verts ↔ y ∈ criticalGaps m t ∨ (y = 0 ∧ (0 : Fin m) ∉ i.verts) := fun y => by
    rw [← h₁]
    exact notMem_iff_of_movable_eq_empty hT hmov
  by_cases h3 : (0 : Fin m) ∈ i.verts
  · have h₄ : i.verts = criticalTop m t := by
      ext y
      rw [← not_iff_not, h₂ y, criticalTop, mem_compl, not_not]
      exact or_iff_left fun h => h.2 h3
    exact Or.inl (ArcPicture.ext_iff'.2 ⟨h₄, hV.trans (congrArg _ h₄)⟩)
  · have h₄ : i.verts = criticalBelow m t := by
      ext y
      rw [← not_iff_not, h₂ y, criticalBelow, mem_compl, not_not, mem_insert, or_comm]
      exact or_congr_left (and_iff_left h3)
    exact Or.inr (ArcPicture.ext_iff'.2 ⟨h₄, hV.trans (congrArg _ h₄)⟩)

/-! ### The full pictures for `3 t = m` -/

/-- A full picture with `t` arcs exists only for `3 t ≤ m`. -/
theorem ArcPicture.IsFull.three_mul_le (h : i.IsFull) : 3 * #i.reps ≤ m := by
  have := h.card_le
  omega

variable (m) in
/-- The vertices that are not congruent to `r` modulo `3`. -/
def residueVerts (r : Fin 3) : Finset (Fin m) := univ.filter fun x => x.val % 3 ≠ r.val

omit [NeZero m] in
theorem mem_residueVerts {r : Fin 3} : x ∈ residueVerts m r ↔ x.val % 3 ≠ r.val := by
  simp [residueVerts]

theorem val_add_one_mod (hm : 2 ≤ m) (h3 : 3 ∣ m) (x : Fin m) :
    (x + 1).val % 3 = (x.val + 1) % 3 := by
  rw [val_add_one' hm]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h3
    omega
  · rfl

theorem isSpread_residueVerts (hm : 2 ≤ m) (h3 : 3 ∣ m) (r : Fin 3) :
    IsSpread (residueVerts m r) := by
  intro x
  rw [mem_residueVerts, mem_residueVerts, val_add_one_mod hm h3]
  have h := val_add_one_mod hm h3 (x - 1)
  rw [sub_add_cancel] at h
  omega

theorem gapStarts_residueVerts (hm : 2 ≤ m) (h3 : 3 ∣ m) (r : Fin 3) :
    gapStarts (residueVerts m r) = (residueVerts m r)ᶜ := by
  ext x
  rw [mem_gapStarts, mem_compl, and_iff_left_iff_imp, mem_residueVerts, mem_residueVerts]
  have h := val_add_one_mod hm h3 (x - 1)
  rw [sub_add_cancel] at h
  omega

omit [NeZero m] in
theorem residueVerts_ne_univ (hm : 3 ≤ m) (r : Fin 3) : residueVerts m r ≠ univ := fun h => by
  have h₁ : (⟨r.val, by omega⟩ : Fin m) ∈ residueVerts m r := h ▸ mem_univ _
  exact mem_residueVerts.1 h₁ (Nat.mod_eq_of_lt r.isLt)

/-- The full picture with the vertices that are not congruent to `r` modulo `3`. -/
def residuePicture (hm : 3 ≤ m) (h3 : 3 ∣ m) (r : Fin 3) : ArcPicture m :=
  ⟨(residueVerts m r, leftEnds (residueVerts m r)),
    (isSpread_residueVerts (by omega) h3 r).nonempty, residueVerts_ne_univ hm r, subset_rfl⟩

theorem residuePicture_isFull (hm : 3 ≤ m) (h3 : 3 ∣ m) (r : Fin 3) :
    (residuePicture hm h3 r).IsFull :=
  ArcPicture.isFull_iff.2 ⟨rfl, isSpread_residueVerts (by omega) h3 r⟩

theorem residuePicture_injective (hm : 3 ≤ m) (h3 : 3 ∣ m) :
    Function.Injective (residuePicture hm h3) := by
  intro r r' h
  by_contra hne
  have h₁ : residueVerts m r = residueVerts m r' := (ArcPicture.ext_iff'.1 h).1
  have h₂ : (⟨r.val, by omega⟩ : Fin m) ∈ residueVerts m r' := mem_residueVerts.2 (by
    dsimp only
    rw [Nat.mod_eq_of_lt r.isLt]
    exact fun h => hne (Fin.ext h))
  rw [← h₁] at h₂
  exact mem_residueVerts.1 h₂ (Nat.mod_eq_of_lt r.isLt)

/-- **For `3 t = m` the full pictures with `t` arcs are the three pictures given by the residues
modulo `3`.** -/
theorem ArcPicture.IsFull.exists_eq_residuePicture (h : i.IsFull) (hm : 3 ≤ m)
    (ht : 3 * #i.reps = m) : ∃ r, i = residuePicture hm ⟨_, ht.symm⟩ r := by
  have hm2 : 2 ≤ m := by omega
  obtain ⟨hV, hT⟩ := ArcPicture.isFull_iff.1 h
  have hle := h.card_le
  set S := i.verts with hS
  have hC : Sᶜ = gapStarts S := by
    refine (eq_of_subset_of_card_le (fun x hx => mem_compl.2 (mem_gapStarts.1 hx).1) ?_).symm
    rw [card_compl, Fintype.card_fin, h.card_gapStarts]
    omega
  have hL : ∀ x ∈ S, x ∈ leftEnds S ∨ x - 1 ∈ leftEnds S := by
    have h₁ : leftEnds S ∪ (leftEnds S).image (· + 1) ⊆ S := union_subset (leftEnds_subset _)
      fun x hx => by
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
        exact (mem_leftEnds.1 hv).2.2
    have h₂ : Disjoint (leftEnds S) ((leftEnds S).image (· + 1)) := by
      rw [disjoint_right]
      intro x hx hx'
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      have h₃ := (mem_leftEnds.1 hx').2.1
      rw [add_sub_cancel_right] at h₃
      exact h₃ (leftEnds_subset _ hv)
    have h₃ := eq_of_subset_of_card_le h₁ (by
      rw [card_union_of_disjoint h₂, card_image_of_injective _ (add_left_injective 1), ← hV]
      omega)
    intro x hx
    rw [← h₃, mem_union, mem_image] at hx
    refine hx.imp id ?_
    rintro ⟨v, hv, rfl⟩
    rwa [add_sub_cancel_right]
  have hstep : ∀ x, x ∉ S → x + 1 ∈ S ∧ x + 1 + 1 ∈ S ∧ x + 1 + 1 + 1 ∉ S := by
    intro x hx
    have h₁ : x + 1 ∈ S := by
      by_contra h'
      have := (mem_gapStarts.1 (hC ▸ mem_compl.2 h')).2
      rw [add_sub_cancel_right] at this
      exact hx this
    have h₂ : x + 1 + 1 ∈ S := hT.add_one_mem (by rwa [add_sub_cancel_right])
    refine ⟨h₁, h₂, fun h₃ => ?_⟩
    rcases hL _ h₃ with h₄ | h₄
    · have := (mem_leftEnds.1 h₄).2.1
      rw [add_sub_cancel_right] at this
      exact this h₂
    · rw [add_sub_cancel_right] at h₄
      have := (mem_leftEnds.1 h₄).2.1
      rw [add_sub_cancel_right] at this
      exact this h₁
  have hiff : ∀ x, x + 1 + 1 + 1 ∉ S ↔ x ∉ S := by
    have h₁ : Sᶜ.image (· + 1 + 1 + 1) = Sᶜ := by
      refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        exact mem_compl.2 (hstep x (mem_compl.1 hx)).2.2
      · rw [card_image_of_injective]
        exact fun x y h => add_right_cancel (add_right_cancel (add_right_cancel h))
    intro x
    refine ⟨fun hx => ?_, fun hx => (hstep x hx).2.2⟩
    rw [← mem_compl, ← h₁, mem_image] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    rw [← add_right_cancel (add_right_cancel (add_right_cancel hxy))]
    exact mem_compl.1 hy
  -- the membership depends only on the residue
  have hres : ∀ k, ∀ x : Fin m, x.val = k → (x ∉ S ↔ (⟨x.val % 3, by omega⟩ : Fin m) ∉ S) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hx
      by_cases h3 : x.val < 3
      · have : (⟨x.val % 3, by omega⟩ : Fin m) = x := Fin.ext (Nat.mod_eq_of_lt h3)
        rw [this]
      · let y : Fin m := ⟨x.val - 3, by omega⟩
        have e₁ : (y + 1).val = x.val - 2 := by
          rw [val_add_one' hm2, ite_eq_right (by simp only [y]; omega)]
          simp only [y]
          omega
        have e₂ : (y + 1 + 1).val = x.val - 1 := by
          rw [val_add_one' hm2, e₁, ite_eq_right (by omega)]
          omega
        have e₃ : y + 1 + 1 + 1 = x := Fin.ext (by
          rw [val_add_one' hm2, e₂, ite_eq_right (by omega)]
          omega)
        rw [← e₃, hiff y, ih y.val (by simp only [y]; omega) y rfl]
        have : (⟨y.val % 3, by omega⟩ : Fin m) =
            ⟨(y + 1 + 1 + 1).val % 3, by omega⟩ := Fin.ext (by
          have := congrArg Fin.val e₃
          change y.val % 3 = (y + 1 + 1 + 1).val % 3
          rw [this]
          simp only [y]
          omega)
        rw [this]
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∉ S := by
    by_contra h'
    push Not at h'
    exact i.ne_univ (eq_univ_of_forall h')
  have hr := (hres _ x₀ rfl).1 hx₀
  set r₀ : Fin m := ⟨x₀.val % 3, by omega⟩ with hr₀
  obtain ⟨h₁, h₂, -⟩ := hstep _ hr
  have hr3 : r₀.val < 3 := Nat.mod_lt _ (by omega)
  have huniq : ∀ y : Fin m, y.val < 3 → (y ∉ S ↔ y = r₀) := by
    have key : ∀ y z : Fin m, y.val < z.val → z.val < 3 → y ∉ S → z ∉ S → False := by
      intro y z hyz hz hy hz'
      obtain ⟨h₁, h₂, -⟩ := hstep y hy
      have e₁ : (y + 1).val = y.val + 1 := by rw [val_add_one' hm2, ite_eq_right (by omega)]
      by_cases h₃ : z.val = y.val + 1
      · exact hz' ((Fin.ext (h₃.trans e₁.symm) : z = y + 1) ▸ h₁)
      · have e₂ : (y + 1 + 1).val = y.val + 2 := by
          rw [val_add_one' hm2, e₁, ite_eq_right (by omega)]
        exact hz' ((Fin.ext (by omega) : z = y + 1 + 1) ▸ h₂)
    intro y hy
    refine ⟨fun hyS => ?_, fun h => h ▸ hr⟩
    rcases lt_trichotomy y.val r₀.val with h' | h' | h'
    · exact (key y r₀ h' hr3 hyS hr).elim
    · exact Fin.ext h'
    · exact (key r₀ y h' hy hr hyS).elim
  refine ⟨⟨r₀.val, hr3⟩, ArcPicture.ext_iff'.2 ?_⟩
  have h₄ : S = residueVerts m ⟨r₀.val, hr3⟩ := by
    ext x
    rw [mem_residueVerts, ← not_iff_not, not_not, hres _ x rfl,
      huniq _ (Nat.mod_lt _ (by omega)), Fin.ext_iff]
  exact ⟨h₄, hV.trans (congrArg _ h₄)⟩

theorem residuePicture_isCritical (hm : 3 ≤ m) (h3 : 3 ∣ m) (r : Fin 3) :
    (residuePicture hm h3 r).IsCritical := by
  refine ArcPicture.isCritical_of_isFull (residuePicture_isFull hm h3 r) ?_
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨⟨h₁, -⟩, -, -, h₂⟩ := mem_movable.1 hx
  have hm2 : 2 ≤ m := by omega
  replace h₁ : x ∉ residueVerts m r := h₁
  replace h₂ : x + 1 + 1 + 1 ∈ residueVerts m r := h₂
  rw [mem_residueVerts] at h₁ h₂
  have e₁ := val_add_one_mod hm2 h3 x
  have e₂ := val_add_one_mod hm2 h3 (x + 1)
  have e₃ := val_add_one_mod hm2 h3 (x + 1 + 1)
  omega

theorem card_residuePicture (hm : 3 ≤ m) (ht : 3 * t = m) (r : Fin 3) :
    #(residuePicture hm ⟨t, ht.symm⟩ r).verts = m - t ∧
      #(residuePicture hm ⟨t, ht.symm⟩ r).reps = t := by
  have h := residuePicture_isFull hm ⟨t, ht.symm⟩ r
  have h₁ := h.card_gapStarts
  have h₂ : #(gapStarts (residueVerts m r)) = m - #(residueVerts m r) := by
    rw [gapStarts_residueVerts (by omega) ⟨t, ht.symm⟩, card_compl, Fintype.card_fin]
  have h₃ : #((residueVerts m r)ᶜ) = t := by
    refine Eq.trans (Eq.symm (card_bij (s := range t)
      (fun j hj => (⟨3 * j + r.val, by have := mem_range.1 hj; omega⟩ : Fin m)) ?_ ?_ ?_))
      (card_range t)
    · intro j hj
      rw [mem_compl, mem_residueVerts, not_not]
      dsimp only
      omega
    · intro j hj j' hj' h
      have := congrArg Fin.val h
      dsimp only at this
      omega
    · intro x hx
      rw [mem_compl, mem_residueVerts, not_not] at hx
      exact ⟨x.val / 3, mem_range.2 (by omega), Fin.ext (by dsimp only; omega)⟩
  have h₄ : #(residueVerts m r) + #((residueVerts m r)ᶜ) = m := by
    rw [card_add_card_compl, Fintype.card_fin]
  have h₅ : #(residuePicture hm ⟨t, ht.symm⟩ r).verts = #(residueVerts m r) := rfl
  have h₆ : #(gapStarts (residuePicture hm ⟨t, ht.symm⟩ r).verts) = #(gapStarts (residueVerts m
      r)) :=
    rfl
  omega

end TopComb.JoinComplex
