module

public import TopComb.HomPlus.ArcComplex

/-!
# A matching of the arc pictures

This file constructs an acyclic matching on the arc pictures of the cycle `C_m`.

An arc picture is full if every vertex of the cycle belongs to a marked arc or is a neighbour of
one. If `i` is not full, then it is matched by the addition or the deletion of a vertex that belongs
to no marked arc and is no neighbour of one. If `i` is full, then all its gaps have one or two
vertices, and it is matched by the change of one gap.

* `JoinComplex.ArcPicture.IsFull`, `JoinComplex.ArcPicture.isFull_iff`: the full arc pictures.
* `JoinComplex.ArcPicture.IsLow`, `JoinComplex.ArcPicture.up`: the lower elements of the matching
  and their partners. `JoinComplex.ArcPicture.rank`: a function that shows that the matching is
  acyclic.
* `JoinComplex.ArcPicture.IsCritical`: the arc pictures that are not matched.
* `JoinComplex.exists_sub_arcD`: every function on the arc pictures can be changed by a coboundary
  so that it vanishes on the partners of the lower elements.
* `JoinComplex.eq_zero_of_arcD`: a function that vanishes on the critical pictures and on the
  partners is zero if its coboundary vanishes on the partners.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsections 20.3.3 and 20.6.3,
  pp. 357–358 and 371–372. The matching for the full pictures differs from the collapses in the
  text.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.JoinComplex

variable {m : ℕ} [NeZero m] {S S' V : Finset (Fin m)} {i j a : ArcPicture m} {u v w x y : Fin m}

/-! ### Gaps -/

theorem fin_add_one_ne (hm : 2 ≤ m) (y : Fin m) : y + 1 ≠ y := fun h =>
  fin_one_ne_zero hm (add_eq_left.1 h)

theorem fin_sub_one_ne (hm : 2 ≤ m) (y : Fin m) : y - 1 ≠ y := fun h =>
  fin_add_one_ne hm (y - 1) (by rw [sub_add_cancel, h])

theorem fin_add_one_add_one_ne (hm : 3 ≤ m) (y : Fin m) : y + 1 + 1 ≠ y := fun h =>
  fin_one_add_one_ne_zero hm (add_eq_left.1 (by rwa [add_assoc] at h))

theorem fin_sub_one_ne_add_one (hm : 3 ≤ m) (y : Fin m) : y - 1 ≠ y + 1 := fun h =>
  fin_add_one_add_one_ne hm (y - 1) (by rw [sub_add_cancel, ← h])

/-- The first vertices of the gaps of `S`: the vertices `x ∉ S` with `x - 1 ∈ S`. -/
def gapStarts (S : Finset (Fin m)) : Finset (Fin m) := univ.filter fun x => x ∉ S ∧ x - 1 ∈ S

theorem mem_gapStarts : x ∈ gapStarts S ↔ x ∉ S ∧ x - 1 ∈ S := by simp [gapStarts]

/-- All arcs of `S` have at least two vertices and all gaps have at most two vertices. -/
def IsSpread (S : Finset (Fin m)) : Prop := ∀ x, x - 1 ∈ S ∨ x + 1 ∈ S

theorem IsSpread.add_one_mem (h : IsSpread S) (hx : x - 1 ∉ S) : x + 1 ∈ S := (h x).resolve_left hx

theorem IsSpread.sub_one_mem (h : IsSpread S) (hx : x + 1 ∉ S) : x - 1 ∈ S := (h x).resolve_right hx

theorem IsSpread.nonempty (h : IsSpread S) : S.Nonempty := (h 0).elim (⟨_, ·⟩) (⟨_, ·⟩)

theorem IsSpread.mono (h : IsSpread S) (hS : S ⊆ S') : IsSpread S' := fun x =>
  (h x).imp (@hS _) (@hS _)

/-- The marked arcs and their neighbours cover the cycle if and only if all arcs are marked and
all arcs have at least two and all gaps at most two vertices. -/
theorem markedHull_eq_univ_iff (hS : S ≠ univ) (hV : V ⊆ leftEnds S) :
    markedHull S V = univ ↔ V = leftEnds S ∧ IsSpread S := by
  constructor
  · intro h
    have h₁ : ∀ x ∈ S, x ∈ markedSet S V := fun x hx => by
      rcases mem_markedHull.1 (h ▸ mem_univ x : x ∈ markedHull S V) with h' | h' | h'
      · exact h'
      · exact (sub_one_mem_markedSet hS (markedSet_subset _ _ h') hx).1 h'
      · have h₂ := sub_one_mem_markedSet (V := V) hS (x := x + 1) (by rwa [add_sub_cancel_right])
          (markedSet_subset _ _ h')
        rw [add_sub_cancel_right] at h₂
        exact h₂.2 h'
    have h₂ : V = leftEnds S := by
      refine subset_antisymm hV fun v hv => ?_
      have := (mem_markedSet.1 (h₁ v (leftEnds_subset _ hv))).2
      rwa [arcRoot_of_mem_leftEnds hv] at this
    refine ⟨h₂, fun x => ?_⟩
    by_cases hx : x ∈ S
    · by_cases h' : x - 1 ∈ S
      · exact Or.inl h'
      · have := (mem_markedSet.1 (h₁ x hx)).2
        rw [arcRoot_of_notMem h'] at this
        exact Or.inr (mem_leftEnds.1 (hV this)).2.2
    · rcases mem_markedHull.1 (h ▸ mem_univ x : x ∈ markedHull S V) with h' | h' | h'
      · exact absurd (markedSet_subset _ _ h') hx
      · exact Or.inl (markedSet_subset _ _ h')
      · exact Or.inr (markedSet_subset _ _ h')
  · rintro ⟨rfl, h⟩
    have h₁ : ∀ x ∈ S, x ∈ markedSet S (leftEnds S) := fun x hx =>
      mem_markedSet.2 ⟨hx, arcRoot_mem_leftEnds hS hx (h x)⟩
    exact eq_univ_of_forall fun x => mem_markedHull.2 (Or.inr ((h x).imp (h₁ _) (h₁ _)))

theorem markedHull_mono {S V S' V' : Finset (Fin m)} (h : markedSet S V ⊆ markedSet S' V') :
    markedHull S V ⊆ markedHull S' V' := fun _ hx => mem_markedHull.2 <|
  (mem_markedHull.1 hx).imp (@h _) (Or.imp (@h _) (@h _))

/-! ### Enlargements -/

/-- The arc picture that arises by the addition of a vertex. -/
def ArcPicture.add (i : ArcPicture m) (w : Fin m) (h : insert w i.verts ≠ univ) : ArcPicture m :=
  ⟨(insert w i.verts, i.reps.image (arcRoot (insert w i.verts))), insert_nonempty _ _, h, by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
    obtain ⟨hu₁, -, hu₃⟩ := mem_leftEnds.1 (i.reps_subset hu)
    exact arcRoot_mem_leftEnds h (mem_insert_of_mem hu₁) (Or.inr (mem_insert_of_mem hu₃))⟩

theorem IsEnlargement.markedSet_subset (h : IsEnlargement j i w) :
    markedSet i.verts i.reps ⊆ markedSet j.verts j.reps := by
  rw [← h.2.2.1]
  exact markedSet_subset_of_image j.ne_univ (by rw [← h.2.1]; exact subset_insert _ _)

/-- All arcs of the picture `i` are marked, all arcs have at least two and all gaps at most two
vertices. -/
def ArcPicture.IsFull (i : ArcPicture m) : Prop := markedHull i.verts i.reps = univ

theorem ArcPicture.isFull_iff : i.IsFull ↔ i.reps = leftEnds i.verts ∧ IsSpread i.verts :=
  markedHull_eq_univ_iff i.ne_univ i.reps_subset

theorem IsEnlargement.isFull (h : IsEnlargement j i w) (hi : i.IsFull) : j.IsFull :=
  univ_subset_iff.1 (hi ▸ markedHull_mono h.markedSet_subset)

/-- The number of marked arcs does not change if a vertex `w` is added with `w - 1 ∉ S`. -/
theorem card_image_arcRoot (hS : insert w S ≠ univ) (hw : w ∉ S) (hw' : w - 1 ∉ S)
    (hV : V ⊆ leftEnds S) : #(V.image (arcRoot (insert w S))) = #V := by
  have hfix : ∀ v ∈ V, v ≠ w + 1 → arcRoot (insert w S) v = v := fun v hv hne =>
    arcRoot_of_notMem fun h => (mem_insert.1 h).elim
      (fun h => hne (by rw [← h, sub_add_cancel])) (mem_leftEnds.1 (hV hv)).2.1
  have hroot : arcRoot (insert w S) (w + 1) = w ∨ arcRoot (insert w S) (w + 1) = w + 1 := by
    rw [arcRoot_of_mem hS (by rw [add_sub_cancel_right]; exact mem_insert_self _ _),
      add_sub_cancel_right]
    by_cases h : w - 1 ∈ insert w S
    · have : w - 1 = w := (mem_insert.1 h).resolve_right hw'
      right
      exact absurd (eq_univ_of_sub_one_mem (S := {w}) (singleton_nonempty w) fun _ hv => by
        rw [mem_singleton.1 hv, this, mem_singleton]) fun h' => hS (univ_subset_iff.1
          (h' ▸ singleton_subset_iff.2 (mem_insert_self _ _)))
    · exact Or.inl (arcRoot_of_notMem h)
  refine card_image_of_injOn fun v hv v' hv' h => ?_
  have hvw : ∀ v ∈ V, v ≠ w := fun v hv h => hw (h ▸ leftEnds_subset _ (hV hv))
  by_cases h₁ : v = w + 1 <;> by_cases h₂ : v' = w + 1
  · rw [h₁, h₂]
  · rw [h₁, hfix v' hv' h₂] at h
    rcases hroot with h' | h'
    · exact absurd (h.symm.trans h') (hvw v' hv')
    · exact absurd (h.symm.trans h') h₂
  · rw [h₂, hfix v hv h₁] at h
    rcases hroot with h' | h'
    · exact absurd (h.trans h') (hvw v hv)
    · exact absurd (h.trans h') h₁
  · rwa [hfix v hv h₁, hfix v' hv' h₂] at h

/-- Two marked arcs of a full picture cannot be connected by an enlargement. -/
theorem IsEnlargement.not_both (h : IsEnlargement j i w) (hi : i.IsFull) :
    ¬ (w - 1 ∈ i.verts ∧ w + 1 ∈ i.verts) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨hV, hT⟩ := ArcPicture.isFull_iff.1 hi
  have hS' : insert w i.verts ≠ univ := h.2.1.symm ▸ j.ne_univ
  have hw : w + 1 ∈ leftEnds i.verts := mem_leftEnds.2 ⟨h₂, by
    rw [add_sub_cancel_right]
    exact h.1, hT.add_one_mem (by rw [add_sub_cancel_right]; exact h.1)⟩
  set r := arcRoot (insert w i.verts) (w + 1) with hr
  have hrS' : r ∈ insert w i.verts := arcRoot_mem hS' (mem_insert_of_mem h₂)
  have hr1 : r - 1 ∉ insert w i.verts := arcRoot_sub_one_notMem hS' (mem_insert_of_mem h₂)
  have hrw : r ≠ w := fun h => hr1 (by
    rw [h]
    exact mem_insert_of_mem h₁)
  have hrw' : r ≠ w + 1 := fun h => hr1 (by
    rw [h, add_sub_cancel_right]
    exact mem_insert_self _ _)
  have hr1' : r - 1 ∉ i.verts := fun h => hr1 (mem_insert_of_mem h)
  have hrV : r ∈ leftEnds i.verts := mem_leftEnds.2 ⟨(mem_insert.1 hrS').resolve_left hrw, hr1',
    hT.add_one_mem hr1'⟩
  have hinj : Set.InjOn (arcRoot (insert w i.verts)) (i.reps : Set (Fin m)) := by
    refine card_image_iff.1 ?_
    have := h.2.2.2
    rwa [← h.2.2.1, ← h.2.1] at this
  rw [hV] at hinj
  exact hrw' (hinj hrV hw (arcRoot_of_notMem hr1))

/-- The first vertices of the gaps do not change if the second vertex of a gap is added. -/
theorem gapStarts_insert_left (h₁ : w - 1 ∉ S) (h₂ : w + 1 ∈ S) :
    gapStarts (insert w S) = gapStarts S := by
  ext y
  rw [mem_gapStarts, mem_gapStarts, mem_insert, mem_insert, not_or]
  constructor
  · rintro ⟨⟨hy, hyS⟩, h | h⟩
    · rw [show y = w + 1 by rw [← h, sub_add_cancel]] at hyS
      exact absurd h₂ hyS
    · exact ⟨hyS, h⟩
  · rintro ⟨hyS, h⟩
    exact ⟨⟨fun h' => h₁ (h' ▸ h), hyS⟩, Or.inr h⟩

/-- The first vertices of the gaps after the addition of the first vertex of a gap with two
vertices. -/
theorem gapStarts_insert_right (hm : 2 ≤ m) (h₂ : w + 1 ∉ S) :
    gapStarts (insert w S) = insert (w + 1) ((gapStarts S).erase w) := by
  ext y
  rw [mem_gapStarts, mem_insert, mem_insert, mem_insert, mem_erase, mem_gapStarts, not_or]
  constructor
  · rintro ⟨⟨hy, hyS⟩, h | h⟩
    · exact Or.inl (by rw [← h, sub_add_cancel])
    · exact Or.inr ⟨hy, hyS, h⟩
  · rintro (rfl | ⟨hy, hyS, h⟩)
    · exact ⟨⟨fin_add_one_ne hm w, h₂⟩, Or.inl (add_sub_cancel_right _ _)⟩
    · exact ⟨⟨hy, hyS⟩, Or.inr h⟩

/-! ### Movable gaps -/

/-- The first vertices `x` of the gaps of `S` such that `x + 2` and `x + 3` lie in `S`, without the
last vertex of the cycle. If all arcs have at least two and all gaps at most two vertices, then the
gap `{x}` can be enlarged to `{x, x + 1}`, or the gap is `{x, x + 1}`. -/
def movable (S : Finset (Fin m)) : Finset (Fin m) :=
  {x ∈ gapStarts S | x ≠ 0 - 1 ∧ x + 1 + 1 ∈ S ∧ x + 1 + 1 + 1 ∈ S}

theorem mem_movable : x ∈ movable S ↔
    (x ∉ S ∧ x - 1 ∈ S) ∧ x ≠ 0 - 1 ∧ x + 1 + 1 ∈ S ∧ x + 1 + 1 + 1 ∈ S := by
  rw [movable, mem_filter, mem_gapStarts]

theorem movable_insert_left (hT : IsSpread S) (hw : w ∉ S) (h₁ : w - 1 ∉ S) (h₂ : w + 1 ∈ S) :
    movable (insert w S) = movable S := by
  ext y
  rw [movable, movable, mem_filter, mem_filter, gapStarts_insert_left h₁ h₂]
  refine and_congr_right fun hy => and_congr_right fun _ => ?_
  obtain ⟨hyS, hy1⟩ := mem_gapStarts.1 hy
  constructor
  · rintro ⟨h₃, h₄⟩
    have h₅ : y + 1 + 1 ∈ S := (mem_insert.1 h₃).resolve_left fun h => by
      have h' : w - 1 - 1 = y := by rw [← h, add_sub_cancel_right, add_sub_cancel_right]
      exact hyS (h' ▸ hT.sub_one_mem (by rwa [sub_add_cancel]))
    refine ⟨h₅, (mem_insert.1 h₄).resolve_left fun h => h₁ ?_⟩
    rwa [← h, add_sub_cancel_right]
  · exact fun h => ⟨mem_insert_of_mem h.1, mem_insert_of_mem h.2⟩

/-! ### The matching -/

/-- The smallest vertex that is neither in a marked arc nor adjacent to a marked arc. -/
def freeVertex (S V : Finset (Fin m)) : Fin m :=
  if h : (markedHull S V)ᶜ.Nonempty then (markedHull S V)ᶜ.min' h else 0

theorem freeVertex_notMem (h : markedHull S V ≠ univ) : freeVertex S V ∉ markedHull S V := by
  have h' : (markedHull S V)ᶜ.Nonempty := by
    rwa [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]
  rw [freeVertex, dite_eq_left h']
  exact mem_compl.1 (min'_mem _ h')

/-- The second vertex of the gap that begins with the smallest movable vertex. -/
def gapVertex (S : Finset (Fin m)) : Fin m :=
  if h : (movable S).Nonempty then (movable S).min' h + 1 else 0

theorem exists_gapVertex (h : (movable S).Nonempty) : ∃ u ∈ movable S, gapVertex S = u + 1 :=
  ⟨_, min'_mem _ h, dite_eq_left h⟩

theorem gapVertex_congr (h : movable S = movable S') : gapVertex S = gapVertex S' := by
  unfold gapVertex
  simp only [h]

open scoped Classical in
/-- The vertex that is added to an arc picture or removed from it by the matching. -/
def ArcPicture.pivot (i : ArcPicture m) : Fin m :=
  if i.IsFull then gapVertex i.verts else freeVertex i.verts i.reps

/-- The lower elements of the matching. -/
def ArcPicture.IsLow (i : ArcPicture m) : Prop :=
  i.pivot ∉ i.verts ∧ insert i.pivot i.verts ≠ univ ∧ (i.IsFull → (movable i.verts).Nonempty)

open scoped Classical in
/-- The partner of a lower element of the matching. -/
def ArcPicture.up (i : ArcPicture m) : ArcPicture m :=
  if h : insert i.pivot i.verts ≠ univ then i.add i.pivot h else i

theorem ArcPicture.up_verts (h : i.IsLow) : i.up.verts = insert i.pivot i.verts := by
  rw [ArcPicture.up, dite_eq_left h.2.1]
  rfl

theorem ArcPicture.up_reps (h : i.IsLow) :
    i.up.reps = i.reps.image (arcRoot (insert i.pivot i.verts)) := by
  rw [ArcPicture.up, dite_eq_left h.2.1]
  rfl

theorem ArcPicture.pivot_of_isFull (h : i.IsFull) : i.pivot = gapVertex i.verts := ite_eq_left h

theorem ArcPicture.pivot_of_not (h : ¬ i.IsFull) : i.pivot = freeVertex i.verts i.reps :=
  ite_eq_right h

open scoped Classical in
/-- The rank of a full picture: the sum of the first vertices of the gaps, and an additional summand
if `{m - 1, 0}` is not a gap. -/
def gapRank (S : Finset (Fin m)) : ℕ :=
  (if 0 - 1 ∉ S ∧ (0 : Fin m) ∉ S then 0 else m * m) + ∑ x ∈ gapStarts S, x.val

open scoped Classical in
/-- The rank function for the matching. -/
def ArcPicture.rank (i : ArcPicture m) : ℕ :=
  if i.IsFull then m + 1 + gapRank i.verts else #(markedSet i.verts i.reps)

theorem ArcPicture.rank_of_isFull (h : i.IsFull) : i.rank = m + 1 + gapRank i.verts := ite_eq_left h

theorem ArcPicture.rank_of_not (h : ¬ i.IsFull) : i.rank = #(markedSet i.verts i.reps) :=
  ite_eq_right h

theorem ArcPicture.rank_le_of_not (h : ¬ i.IsFull) : i.rank ≤ m := by
  rw [i.rank_of_not h]
  exact (card_le_univ _).trans (Fintype.card_fin m).le

/-- For a free vertex `x` the addition of `x` does not change the marked arcs. -/
theorem markedSet_insert_of_notMem_markedHull (hx : x ∉ markedHull S V) (hV : V ⊆ leftEnds S)
    (h : insert x S ≠ univ) (hxS : x ∉ S) :
    V.image (arcRoot (insert x S)) = V ∧ markedSet (insert x S) V = markedSet S V := by
  have hS : S ≠ univ := fun h' => h (univ_subset_iff.1 (h' ▸ subset_insert _ _))
  have hfix : ∀ v ∈ V, arcRoot (insert x S) v = v := fun v hv => arcRoot_of_notMem fun h' => by
    rcases mem_insert.1 h' with h' | h'
    · refine hx (mem_markedHull.2 (Or.inr (Or.inr ?_)))
      rw [← h', sub_add_cancel]
      exact subset_markedSet hV hv
    · exact (mem_leftEnds.1 (hV hv)).2.1 h'
  have himage : V.image (arcRoot (insert x S)) = V := (image_congr hfix).trans image_id'
  refine ⟨himage, markedSet_eq_of_notMem h hV ?_⟩
  rw [himage, mem_markedSet, not_and]
  intro hxS' hr
  have key : arcRoot (insert x S) x ∈ V → x ∈ markedSet S V :=
    arc_induction h (P := fun y => arcRoot (insert x S) y ∈ V → y ∈ markedSet S V)
      (fun y _ h₁ h₂ => by
        rw [arcRoot_of_notMem h₁] at h₂
        exact subset_markedSet hV h₂)
      (fun y hy h₁ ih h₂ => by
        rw [arcRoot_of_mem h h₁] at h₂
        have h₃ := ih h₂
        rcases mem_insert.1 hy with rfl | hy
        · exact absurd (mem_markedHull.2 (Or.inr (Or.inl h₃))) hx
        · exact (sub_one_mem_markedSet hS (markedSet_subset _ _ h₃) hy).1 h₃) hxS'
  exact hx (mem_markedHull.2 (Or.inl (key hr)))

theorem ArcPicture.ext_iff' : i = j ↔ i.verts = j.verts ∧ i.reps = j.reps := by
  rw [Subtype.ext_iff, Prod.ext_iff]

/-- A lower picture that is not full, and its partner. -/
theorem ArcPicture.IsLow.of_not_isFull (h : a.IsLow) (ha : ¬ a.IsFull) :
    a.up.reps = a.reps ∧ markedSet a.up.verts a.up.reps = markedSet a.verts a.reps := by
  have hx : a.pivot ∉ markedHull a.verts a.reps := by
    rw [a.pivot_of_not ha]
    exact freeVertex_notMem ha
  obtain ⟨h₁, h₂⟩ := markedSet_insert_of_notMem_markedHull hx a.reps_subset h.2.1 h.1
  rw [a.up_verts h, a.up_reps h, h₁]
  exact ⟨rfl, h₂⟩

theorem ArcPicture.pivot_congr (hi : ¬ i.IsFull) (h : markedSet j.verts j.reps =
    markedSet i.verts i.reps) : ¬ j.IsFull ∧ j.pivot = i.pivot := by
  have h₁ : markedHull j.verts j.reps = markedHull i.verts i.reps := by
    unfold markedHull
    rw [h]
  have hj : ¬ j.IsFull := by rwa [ArcPicture.IsFull, h₁]
  refine ⟨hj, ?_⟩
  rw [j.pivot_of_not hj, i.pivot_of_not hi]
  unfold freeVertex
  simp only [h₁]

/-- The gap of a lower full picture. -/
theorem ArcPicture.IsLow.of_isFull (h : a.IsLow) (ha : a.IsFull) :
    ∃ u ∈ movable a.verts, a.pivot = u + 1 ∧ u ∉ a.verts ∧ u + 1 + 1 ∈ a.verts := by
  obtain ⟨u, hu, hu'⟩ := exists_gapVertex (h.2.2 ha)
  refine ⟨u, hu, by rw [a.pivot_of_isFull ha, hu'], (mem_movable.1 hu).1.1, (mem_movable.1
      hu).2.2.1⟩

theorem ArcPicture.IsLow.isEnlargement (h : a.IsLow) : IsEnlargement a.up a a.pivot := by
  refine ⟨h.1, (a.up_verts h).symm, by rw [a.up_verts h, a.up_reps h], ?_⟩
  by_cases ha : a.IsFull
  · obtain ⟨u, -, hu, hu', -⟩ := h.of_isFull ha
    rw [a.up_reps h]
    exact card_image_arcRoot h.2.1 h.1 (by rwa [hu, add_sub_cancel_right]) a.reps_subset
  · rw [(h.of_not_isFull ha).1]

theorem ArcPicture.IsLow.pivot_up (h : a.IsLow) :
    (a.up.IsFull ↔ a.IsFull) ∧ a.up.pivot = a.pivot ∧ (a.IsFull →
      movable a.up.verts = movable a.verts ∧ gapStarts a.up.verts = gapStarts a.verts) := by
  by_cases ha : a.IsFull
  · obtain ⟨u, -, hu, hu', hu''⟩ := h.of_isFull ha
    have hup := h.isEnlargement.isFull ha
    have h₁ : a.pivot - 1 ∉ a.verts := by rwa [hu, add_sub_cancel_right]
    have h₂ : a.pivot + 1 ∈ a.verts := by rwa [hu]
    have hmov : movable a.up.verts = movable a.verts := by
      rw [a.up_verts h]
      exact movable_insert_left (ArcPicture.isFull_iff.1 ha).2 h.1 h₁ h₂
    refine ⟨iff_of_true hup ha, ?_, fun _ => ⟨hmov, ?_⟩⟩
    · rw [a.up.pivot_of_isFull hup, a.pivot_of_isFull ha]
      exact gapVertex_congr hmov
    · rw [a.up_verts h]
      exact gapStarts_insert_left h₁ h₂
  · obtain ⟨h₁, h₂⟩ := ArcPicture.pivot_congr ha (h.of_not_isFull ha).2
    exact ⟨iff_of_false h₁ ha, h₂, fun h => absurd h ha⟩

theorem gapRank_insert_right (hm : 2 ≤ m) (hw : w ∉ S) (h₁ : w - 1 ∈ S) (h₂ : w + 1 ∉ S) :
    gapRank S < gapRank (insert w S) := by
  have hle : ∀ T : Finset (Fin m), ∑ x ∈ T, x.val < m * m := fun T => by
    have hm0 : 0 < m := by omega
    refine lt_of_le_of_lt (sum_le_card_nsmul T _ (m - 1) fun x _ => by omega) ?_
    rw [smul_eq_mul]
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ((card_le_univ T).trans (Fintype.card_fin m).le))
      (Nat.mul_lt_mul_of_pos_left (by omega) hm0)
  have hwS : w ∈ gapStarts S := mem_gapStarts.2 ⟨hw, h₁⟩
  by_cases h0 : w + 1 = 0
  · have hw' : 0 - 1 = w := by rw [← h0, add_sub_cancel_right]
    rw [gapRank, gapRank, ite_eq_left ⟨hw'.symm ▸ hw, h0 ▸ h₂⟩, zero_add, ite_eq_right fun h => ?_]
    · exact (hle _).trans_le (Nat.le_add_right _ _)
    · exact h.1 (hw'.symm ▸ mem_insert_self _ _)
  · have hval : (w + 1).val = w.val + 1 := by
      have h₃ := Fin.val_sub_one_of_ne_zero h0
      rw [add_sub_cancel_right] at h₃
      have h₄ : (w + 1).val ≠ 0 := fun h => h0 (Fin.ext h)
      rw [h₃]
      exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero h₄)).symm
    have hsum : ∑ x ∈ gapStarts (insert w S), x.val = ∑ x ∈ gapStarts S, x.val + 1 := by
      rw [gapStarts_insert_right hm h₂, sum_insert fun h => ?_, hval,
        ← add_sum_erase _ _ hwS]
      · ring
      · have := (mem_gapStarts.1 (mem_of_mem_erase h)).2
        rw [add_sub_cancel_right] at this
        exact hw this
    rw [gapRank, gapRank, hsum]
    split_ifs with h₃ h₄ h₄
    · omega
    · omega
    · exact absurd ⟨fun h => h₄.1 (mem_insert_of_mem h), fun h => h₄.2 (mem_insert_of_mem h)⟩ h₃
    · omega

/-- **The matching is acyclic**: if the partner of a lower picture `a` arises from another picture
`i` by the addition of a vertex, then `i` is not a lower picture, or `i` has a smaller rank. -/
theorem ArcPicture.IsLow.of_isEnlargement (hm : 3 ≤ m) (h : a.IsLow) (hi : IsEnlargement a.up i w) :
    i = a ∨ ¬ i.IsLow ∨ i.rank < a.rank := by
  obtain ⟨hup, hpiv, hmov⟩ := h.pivot_up
  have hverts : insert w i.verts = insert a.pivot a.verts := hi.2.1.trans (a.up_verts h)
  have hwp : w = a.pivot → i.verts = a.verts := fun hwp => by
    rw [← erase_insert hi.1, hverts, hwp, erase_insert h.1]
  have hpi : w ≠ a.pivot → a.pivot ∈ i.verts := fun hne =>
    (mem_insert.1 (hverts ▸ mem_insert_self _ _ : a.pivot ∈ insert w i.verts)).resolve_left
      (Ne.symm hne)
  by_cases ha : a.IsFull
  · by_cases hif : i.IsFull
    swap
    · refine Or.inr (Or.inr ?_)
      rw [a.rank_of_isFull ha]
      exact lt_of_le_of_lt (i.rank_le_of_not hif) (by omega)
    by_cases hwa : w = a.pivot
    · have h₁ := hwp hwa
      refine Or.inl (ArcPicture.ext_iff'.2 ⟨h₁, ?_⟩)
      rw [(ArcPicture.isFull_iff.1 hif).1, (ArcPicture.isFull_iff.1 ha).1, h₁]
    have hT := (ArcPicture.isFull_iff.1 hif).2
    have hnot := hi.not_both hif
    by_cases hw1 : w - 1 ∈ i.verts
    · -- the first vertex of a gap is added
      refine Or.inr (Or.inr ?_)
      rw [a.rank_of_isFull ha, i.rank_of_isFull hif, Nat.add_lt_add_iff_left]
      have h₁ := gapRank_insert_right (by omega) hi.1 hw1 fun h' => hnot ⟨hw1, h'⟩
      rw [hi.2.1] at h₁
      have h₂ : gapRank a.up.verts = gapRank a.verts := by
        obtain ⟨u, hu, hu', huS, hu''⟩ := h.of_isFull ha
        have hu0 : u ≠ 0 - 1 := (mem_movable.1 hu).2.1
        have h0 : a.pivot ≠ 0 := fun h0 => hu0 (by rw [← h0, hu', add_sub_cancel_right])
        have h0' : a.pivot = 0 - 1 → 0 ∈ a.verts := fun h0 => by
          rw [← hu', h0, sub_add_cancel] at hu''
          exact hu''
        unfold gapRank
        rw [(hmov ha).2, a.up_verts h]
        congr 1
        refine if_congr ?_ rfl rfl
        rw [mem_insert, mem_insert, not_or, not_or]
        exact ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨fun h' => h.2 (h0' h'.symm), h.1⟩,
          h0.symm, h.2⟩⟩
      rwa [h₂] at h₁
    · -- the second vertex of a gap is added
      have hw2 : w + 1 ∈ i.verts := hT.add_one_mem hw1
      have hmov' : movable a.up.verts = movable i.verts := by
        rw [← hi.2.1]
        exact movable_insert_left hT hi.1 hw1 hw2
      refine Or.inr (Or.inl fun hl => ?_)
      refine hl.1 ?_
      rw [i.pivot_of_isFull hif, ← gapVertex_congr hmov', gapVertex_congr (hmov ha).1,
        ← a.pivot_of_isFull ha]
      exact hpi hwa
  · by_cases hw : w ∈ markedSet a.up.verts a.up.reps
    · -- a vertex of a marked arc is added
      have hif : ¬ i.IsFull := fun h' => ha (hup.1 (hi.isFull h'))
      refine Or.inr (Or.inr ?_)
      rw [i.rank_of_not hif, a.rank_of_not ha, ← (h.of_not_isFull ha).2]
      refine card_lt_card ⟨hi.markedSet_subset, fun h' => hi.1 ?_⟩
      exact JoinComplex.markedSet_subset _ _ (h' hw)
    · -- the marked arcs do not change
      have hS : insert w i.verts ≠ univ := hi.2.1.symm ▸ a.up.ne_univ
      have hw' : w ∉ markedSet (insert w i.verts) (i.reps.image (arcRoot (insert w i.verts))) := by
        rwa [hi.2.1, hi.2.2.1]
      have h₁ := image_arcRoot_eq_self hS i.reps_subset hw'
      have h₂ := markedSet_eq_of_notMem hS i.reps_subset hw'
      have h₃ : a.reps = i.reps := by
        rw [← (h.of_not_isFull ha).1, ← hi.2.2.1, ← hi.2.1, h₁]
      have h₄ : markedSet i.verts i.reps = markedSet a.verts a.reps := by
        rw [← h₂, ← (h.of_not_isFull ha).2, hi.2.1, (h.of_not_isFull ha).1, h₃]
      by_cases hwa : w = a.pivot
      · exact Or.inl (ArcPicture.ext_iff'.2 ⟨hwp hwa, h₃.symm⟩)
      · refine Or.inr (Or.inl fun hl => hl.1 ?_)
        rw [(ArcPicture.pivot_congr ha h₄).2]
        exact hpi hwa

/-! ### The critical pictures -/

/-- A picture is critical if it is neither a lower element of the matching nor a partner of a lower
element. -/
def ArcPicture.IsCritical (i : ArcPicture m) : Prop :=
  ¬ i.IsLow ∧ ∀ a : ArcPicture m, a.IsLow → a.up ≠ i

/-- The critical full pictures have no movable gaps. -/
theorem ArcPicture.IsCritical.movable_eq_empty (hm : 3 ≤ m) (h : i.IsCritical) (hi : i.IsFull) :
    movable i.verts = ∅ := by
  by_contra hne
  have hne' := nonempty_iff_ne_empty.2 hne
  obtain ⟨hV, hT⟩ := ArcPicture.isFull_iff.1 hi
  obtain ⟨u, hu, hpiv⟩ := exists_gapVertex hne'
  obtain ⟨⟨huS, hu1⟩, hu0, hu2, hu3⟩ := mem_movable.1 hu
  rw [← i.pivot_of_isFull hi] at hpiv
  by_cases hp : i.pivot ∈ i.verts
  · -- the picture is a partner
    set p := i.pivot with hpdef
    set S := i.verts.erase p with hS
    have hpS : p ∉ S := notMem_erase _ _
    have hins : insert p S = i.verts := insert_erase hp
    have hTS : IsSpread S := by
      intro y
      by_cases h₁ : y - 1 = p
      · refine Or.inr (mem_erase.2 ⟨fun h => ?_, ?_⟩)
        · exact fin_sub_one_ne_add_one hm y (h₁.trans h.symm)
        · have : y = u + 1 + 1 := by rw [← hpiv, ← h₁, sub_add_cancel]
          rwa [this]
      by_cases h₂ : y + 1 = p
      · refine Or.inl (mem_erase.2 ⟨h₁, ?_⟩)
        have : y = u := add_right_cancel (h₂.trans hpiv)
        rwa [this]
      exact (hT y).imp (fun h => mem_erase.2 ⟨h₁, h⟩) (fun h => mem_erase.2 ⟨h₂, h⟩)
    have hSu : S ≠ univ := fun h => hpS (h ▸ mem_univ _)
    let a : ArcPicture m := ⟨(S, leftEnds S), hTS.nonempty, hSu, subset_rfl⟩
    have ha : a.IsFull := ArcPicture.isFull_iff.2 ⟨rfl, hTS⟩
    have hmov : movable i.verts = movable S := by
      rw [← hins]
      refine movable_insert_left hTS hpS (fun h => ?_) (mem_erase.2 ⟨fin_add_one_ne (by omega) _,
          ?_⟩)
      · rw [hpiv, add_sub_cancel_right] at h
        exact huS (mem_of_mem_erase h)
      · rwa [hpiv]
    have hap : a.pivot = p := by
      rw [a.pivot_of_isFull ha, hpdef, i.pivot_of_isFull hi]
      exact (gapVertex_congr hmov).symm
    have hal : a.IsLow := by
      refine ⟨hap.symm ▸ hpS, ?_, fun _ => ?_⟩
      · rw [hap]
        exact hins.symm ▸ i.ne_univ
      · change (movable S).Nonempty
        rwa [← hmov]
    refine h.2 a hal (ArcPicture.ext_iff'.2 ?_)
    have h₁ : a.up.verts = i.verts := by rw [a.up_verts hal, hap]; exact hins
    refine ⟨h₁, ?_⟩
    rw [(ArcPicture.isFull_iff.1 (hal.pivot_up.1.2 ha)).1, h₁, hV]
  · -- the picture is lower
    refine h.1 ⟨hp, fun h' => ?_, fun _ => hne'⟩
    have : u ∈ insert i.pivot i.verts := h' ▸ mem_univ u
    rcases mem_insert.1 this with h'' | h''
    · exact fin_add_one_ne (by omega) u (hpiv.symm.trans h''.symm)
    · exact huS h''

/-- A critical picture that is not full has no marked arc, and it consists of the vertex `0` or of
the other vertices. -/
theorem ArcPicture.IsCritical.of_not_isFull (h : i.IsCritical) (hi : ¬ i.IsFull) :
    i.reps = ∅ ∧ (i.verts = {0} ∨ i.verts = {0}ᶜ) := by
  have hp : i.pivot ∉ markedHull i.verts i.reps := by
    rw [i.pivot_of_not hi]
    exact freeVertex_notMem hi
  have hreps : insert i.pivot i.verts = univ ∨ i.verts.erase i.pivot = ∅ := by
    by_contra h'
    rw [not_or, ← Ne, ← Ne, ← nonempty_iff_ne_empty] at h'
    obtain ⟨h₁, h₂⟩ := h'
    by_cases hpS : i.pivot ∈ i.verts
    · set S := i.verts.erase i.pivot with hS
      have hpS' : i.pivot ∉ S := notMem_erase _ _
      have hins : insert i.pivot S = i.verts := insert_erase hpS
      have hSu : S ≠ univ := fun h => hpS' (h ▸ mem_univ _)
      have hV : i.reps ⊆ leftEnds S := fun v hv => by
        obtain ⟨h₃, h₄, h₅⟩ := mem_leftEnds.1 (i.reps_subset hv)
        have hvm : v ∈ markedSet i.verts i.reps := subset_markedSet i.reps_subset hv
        have hvm' : v + 1 ∈ markedSet i.verts i.reps := by
          rwa [← sub_one_mem_markedSet i.ne_univ (by rwa [add_sub_cancel_right]) h₅,
            add_sub_cancel_right]
        refine mem_leftEnds.2 ⟨mem_erase.2 ⟨fun h => hp ?_, h₃⟩, fun h => h₄ (mem_of_mem_erase h),
          mem_erase.2 ⟨fun h => hp ?_, h₅⟩⟩
        · exact mem_markedHull.2 (Or.inl (h ▸ hvm))
        · exact mem_markedHull.2 (Or.inl (h ▸ hvm'))
      let a : ArcPicture m := ⟨(S, i.reps), h₂, hSu, hV⟩
      have himage : i.reps.image (arcRoot i.verts) = i.reps :=
        (image_congr fun v hv => arcRoot_of_mem_leftEnds (i.reps_subset hv)).trans image_id'
      have hw : i.pivot ∉ markedSet (insert i.pivot S) (i.reps.image (arcRoot (insert i.pivot
          S))) := by
        rw [hins, himage]
        exact fun h => hp (mem_markedHull.2 (Or.inl h))
      have hmark : markedSet a.verts a.reps = markedSet i.verts i.reps := by
        have := markedSet_eq_of_notMem (hins.symm ▸ i.ne_univ) hV hw
        rw [hins] at this
        exact this.symm
      obtain ⟨ha, hap⟩ := ArcPicture.pivot_congr hi hmark
      have hal : a.IsLow := ⟨hap.symm ▸ hpS', by rw [hap]; exact hins.symm ▸ i.ne_univ,
        fun h => absurd h ha⟩
      refine h.2 a hal (ArcPicture.ext_iff'.2 ⟨?_, (hal.of_not_isFull ha).1⟩)
      rw [a.up_verts hal, hap]
      exact hins
    · exact h.1 ⟨hpS, h₁, fun h => absurd h hi⟩
  have hempty : i.reps = ∅ := by
    refine eq_empty_of_forall_notMem fun v hv => hp ?_
    obtain ⟨h₃, h₄, -⟩ := mem_leftEnds.1 (i.reps_subset hv)
    have hvm : v ∈ markedSet i.verts i.reps := subset_markedSet i.reps_subset hv
    rcases hreps with h₁ | h₁
    · have : v - 1 = i.pivot := (mem_insert.1 (h₁ ▸ mem_univ (v - 1))).resolve_right h₄
      refine mem_markedHull.2 (Or.inr (Or.inr ?_))
      rwa [← this, sub_add_cancel]
    · have : v = i.pivot := by
        by_contra hne
        exact notMem_empty v (h₁ ▸ mem_erase.2 ⟨hne, h₃⟩)
      exact mem_markedHull.2 (Or.inl (this ▸ hvm))
  have h0 : i.pivot = 0 := by
    have hhull : (markedHull i.verts i.reps)ᶜ = univ := by
      refine eq_univ_of_forall fun x => mem_compl.2 fun hx => ?_
      rw [mem_markedHull, hempty] at hx
      simp [mem_markedSet] at hx
    rw [i.pivot_of_not hi, freeVertex]
    simp only [hhull, univ_nonempty, dite_true]
    exact le_antisymm (min'_le _ _ (mem_univ 0)) (Fin.zero_le _)
  rw [h0] at hreps
  refine ⟨hempty, ?_⟩
  by_cases h0S : (0 : Fin m) ∈ i.verts
  · left
    rcases hreps with h₁ | h₁
    · rw [insert_eq_of_mem h0S] at h₁
      exact absurd h₁ i.ne_univ
    · rw [← insert_erase h0S, h₁]
      rfl
  · right
    rcases hreps with h₁ | h₁
    · ext x
      rw [mem_compl, mem_singleton]
      refine ⟨fun hx h => h0S (h ▸ hx), fun hx => ?_⟩
      exact (mem_insert.1 (h₁ ▸ mem_univ x)).resolve_left hx
    · rw [erase_eq_of_notMem h0S] at h₁
      exact absurd h₁ i.nonempty.ne_empty

/-- A full picture without movable gaps is critical. -/
theorem ArcPicture.isCritical_of_isFull (hi : i.IsFull) (h : movable i.verts = ∅) :
    i.IsCritical := by
  refine ⟨fun h' => (h'.2.2 hi).ne_empty h, ?_⟩
  rintro a ha rfl
  have ha' := ha.pivot_up.1.1 hi
  rw [(ha.pivot_up.2.2 ha').1] at h
  exact (ha.2.2 ha').ne_empty h

/-- The pictures without marked arcs that consist of the vertex `0` or of the other vertices are
critical. -/
theorem ArcPicture.isCritical_of_reps_eq_empty (h : i.reps = ∅)
    (h' : i.verts = {0} ∨ i.verts = {0}ᶜ) : i.IsCritical := by
  have hhull : ∀ {j : ArcPicture m}, j.reps = ∅ → ¬ j.IsFull ∧ j.pivot = 0 := by
    intro j hj
    have hhull : markedHull j.verts j.reps = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      rw [mem_markedHull, hj] at hx
      simp [mem_markedSet] at hx
    have hjf : ¬ j.IsFull := by
      rw [ArcPicture.IsFull, hhull]
      exact (univ_nonempty (α := Fin m)).ne_empty.symm
    refine ⟨hjf, ?_⟩
    rw [j.pivot_of_not hjf, freeVertex]
    simp only [hhull, compl_empty, univ_nonempty, dite_true]
    exact le_antisymm (min'_le _ _ (mem_univ 0)) (Fin.zero_le _)
  refine ⟨fun hl => ?_, ?_⟩
  · have h₁ := hl.1
    have h₂ := hl.2.1
    rw [(hhull h).2] at h₁ h₂
    rcases h' with h' | h'
    · exact h₁ (h'.symm ▸ mem_singleton_self _)
    · rw [h'] at h₂
      refine h₂ (eq_univ_of_forall fun x => ?_)
      by_cases hx : x = 0
      · exact hx ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (by simpa using hx)
  · rintro a ha rfl
    have hp : a.pivot = 0 := by rw [← ha.pivot_up.2.1, (hhull h).2]
    have h0 : (0 : Fin m) ∈ a.up.verts := by
      rw [a.up_verts ha, hp]
      exact mem_insert_self _ _
    rcases h' with h' | h'
    · have h₁ := ha.1
      rw [a.up_verts ha, hp] at h'
      rw [hp] at h₁
      obtain ⟨x, hx⟩ := a.nonempty
      have : x = 0 := mem_singleton.1 (h' ▸ mem_insert_of_mem hx)
      exact h₁ (this ▸ hx)
    · rw [h'] at h0
      simp at h0

/-! ### Elimination along the matching -/

section Elimination

variable {n : ℕ} {M : Type*} [AddCommGroup M] {p q : ℕ} {c : ArcPicture m → M}

open scoped Classical in
/-- The incidence number of a lower element of the matching and its partner. -/
def matchSign (n : ℕ) (a : ArcPicture m) : ℤ := if a.IsLow then arcIncidence n a.up a else 1

theorem matchSign_mul_self (n : ℕ) (a : ArcPicture m) : matchSign n a * matchSign n a = 1 := by
  rw [matchSign]
  split_ifs with h
  · rw [arcIncidence_eq h.isEnlargement, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  · exact one_mul 1

/-- The coboundary of the complex of arc pictures along the matching. -/
theorem arcD_up (hm : 3 ≤ m) (a : ArcPicture m) (ha : a.IsLow) (c : ArcPicture m → M)
    (hc : ∀ j : ArcPicture m, (¬ j.IsLow ∨ j.rank < a.rank) → c j = 0) :
    arcD m n M c a.up = matchSign n a • c a := by
  rw [arcD_apply, sum_eq_single a, matchSign, ite_eq_left ha]
  · intro i _ hia
    by_cases h : ∃ w, IsEnlargement a.up i w
    · obtain ⟨w, hw⟩ := h
      rw [hc i ((ha.of_isEnlargement hm hw).resolve_left hia), smul_zero]
    · rw [arcIncidence_eq_zero (not_exists.1 h), zero_smul]
  · exact fun h => (h (mem_univ a)).elim

variable (m n M) in
/-- The part of degree `(p, q)`, where `k` is the number of vertices of the pictures. -/
def arcPart (k q : ℕ) (c : ArcPicture m → M) : ArcPicture m → M := fun i =>
  if #i.verts = k ∧ #i.reps * (n - 2) = q then c i else 0

theorem arcD_arcPart (k q : ℕ) (c : ArcPicture m → M) :
    arcD m n M (arcPart m n M k q c) = arcPart m n M (k + 1) q (arcD m n M c) := by
  funext j
  rw [arcPart, arcD_apply, arcD_apply]
  have key : ∀ i, arcIncidence n j i • arcPart m n M k q c i =
      if #j.verts = k + 1 ∧ #j.reps * (n - 2) = q then arcIncidence n j i • c i else 0 := by
    intro i
    by_cases h : ∃ w, IsEnlargement j i w
    · obtain ⟨w, hw⟩ := h
      rw [arcPart, smul_ite, smul_zero]
      refine if_congr ?_ rfl rfl
      rw [hw.card_verts, hw.2.2.2, Nat.add_right_cancel_iff]
    · rw [arcIncidence_eq_zero (not_exists.1 h), zero_smul, zero_smul, ite_self]
  rw [sum_congr rfl fun i _ => key i]
  split_ifs
  · rfl
  · exact sum_const_zero

/-- Every cochain of degree `(p, q)` can be changed by a coboundary such that it vanishes on the
partners of the lower elements. -/
theorem exists_sub_arcD (hm : 3 ≤ m) (hc : HasArcDegree m n M p q c) :
    ∃ b : ArcPicture m → M, (∀ i : ArcPicture m, ¬ (#i.verts = p ∧ #i.reps * (n - 2) = q) → b i = 0)
        ∧
      (∀ i : ArcPicture m, ¬ i.IsLow → b i = 0) ∧
        ∀ a : ArcPicture m, a.IsLow → (c - arcD m n M b) a.up = 0 := by
  obtain ⟨g, hg, h⟩ := exists_sub_eq_zero_of_matching (arcD m n M) ArcPicture.IsLow ArcPicture.up
    ArcPicture.rank (matchSign n) (matchSign_mul_self n) (arcD_up hm) c
  refine ⟨arcPart m n M p q g, fun i hi => ite_eq_right hi, fun i hi => ?_, fun a ha => ?_⟩
  · rw [arcPart, hg i hi, ite_self]
  · rw [arcD_arcPart, Pi.sub_apply, arcPart]
    split_ifs with h'
    · exact h a ha
    · rw [hc _ h', sub_zero]

/-- A cochain that vanishes on the critical pictures and on the partners of the lower pictures, and
whose coboundary vanishes on the partners, is zero. -/
theorem eq_zero_of_arcD (hm : 3 ≤ m) (h₁ : ∀ i : ArcPicture m, i.IsCritical → c i = 0)
    (h₂ : ∀ a : ArcPicture m, a.IsLow → c a.up = 0)
    (h₃ : ∀ a : ArcPicture m, a.IsLow → arcD m n M c a.up = 0) : c = 0 := by
  refine eq_zero_of_matching (arcD m n M) ArcPicture.IsLow ArcPicture.up
    ArcPicture.rank (matchSign n) (matchSign_mul_self n) (arcD_up hm) (fun i hi => ?_) h₃
  by_cases h : i.IsCritical
  · exact h₁ i h
  · have : ∃ a : ArcPicture m, a.IsLow ∧ a.up = i := by
      by_contra h'
      exact h ⟨hi, fun a ha h'' => h' ⟨a, ha, h''⟩⟩
    obtain ⟨a, ha, rfl⟩ := this
    exact h₂ a ha

/-- Partners of lower elements are not lower. -/
theorem ArcPicture.IsLow.not_isLow_up (h : a.IsLow) : ¬ a.up.IsLow := fun h' => h'.1 (by
  rw [h.pivot_up.2.1, a.up_verts h]
  exact mem_insert_self _ _)

end Elimination

end TopComb.JoinComplex
