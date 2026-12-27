module

public import TopComb.KSets.BundledLines

/-!
# The step of the construction of Tóth

Let finitely many lines in general position be divided into tight and wide lines, and let `E` be a
set of vertices of the middle level, each of them the common point of a tight and a wide line, such
that every line contains at most `D` of them. The bundles of `a` lines with `D` pairs of auxiliary
lines, one pair of `l i` for each vertex of `E` on the tight line `l i`, contain for every vertex of
`E` one auxiliary line that meets `2 a` lines of the bundles in the middle level. After a
perturbation there are `a + 2 D` times as many lines in general position, and `2 a` times as many
selected vertices of the middle level. If the auxiliary lines are taken as the tight lines of the
next step, and the lines of the bundles as the wide lines, then every tight line contains at most
`2 a` of the selected vertices and every wide line at most `2 D`.

## Main results

* `TopComb.KSets.exists_bundledLines`: **the step of the construction**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.2.
* G. Tóth, *Point sets with many k-sets*, Discrete Comput. Geom. 26 (2001), 187–194.
-/

public section

open Finset Filter Topology

namespace TopComb.KSets

variable {ι : Type*} [DecidableEq ι]

/-- If every index `i` is the first element of at most `D` pairs of `E`, then the pairs with the
same first element can be numbered by different elements of `Fin D`. -/
private theorem exists_numbering {E : Finset (ι × ι)} {D : ℕ} (h : ∀ i, #{p ∈ E | p.1 = i} ≤ D) :
    ∃ q : E → Fin D, ∀ p p' : E, p.1.1 = p'.1.1 → q p = q p' → p = p' := by
  have h1 : ∀ i, Nonempty ({p ∈ E | p.1 = i} ↪ Fin D) := fun i =>
    Function.Embedding.nonempty_of_card_le (by simpa using h i)
  let e := fun i => (h1 i).some
  refine ⟨fun p => e p.1.1 ⟨p.1, mem_filter.2 ⟨p.2, rfl⟩⟩, ?_⟩
  rintro ⟨⟨i, j⟩, hp⟩ ⟨⟨i', j'⟩, hp'⟩ hi hq
  obtain rfl : i = i' := hi
  exact Subtype.ext (congrArg (fun x : {p ∈ E | p.1 = i} => x.1) ((e i).injective hq))

/-- **The step of the construction.** Let `l i` be lines in general position, divided by `T` into
tight and wide lines, and let `E` be a set of pairs `(i, j)` of a tight and a wide line that meet in
the middle level, such that every line belongs to at most `D` pairs. Then there are `a + 2 D` times
as many lines in general position with a set `E'` of `2 a #E` such pairs; every tight line belongs
to at most `2 a` pairs of `E'`, and every wide line to at most `2 D`. -/
theorem exists_bundledLines [Fintype ι] {l : ι → ℝ × ℝ} (hl : LinesInGeneralPosition l)
    {T : ι → Bool} {E : Finset (ι × ι)}
    (hE : ∀ p ∈ E, T p.1 = true ∧ T p.2 = false ∧ MeetInMiddle l p.1 p.2) {D : ℕ}
    (h1 : ∀ i, #{p ∈ E | p.1 = i} ≤ D) (h2 : ∀ j, #{p ∈ E | p.2 = j} ≤ D) (a : ℕ) :
    ∃ (l' : ι × (Fin a ⊕ Fin D × Bool) → ℝ × ℝ) (T' : ι × (Fin a ⊕ Fin D × Bool) → Bool)
      (E' : Finset ((ι × (Fin a ⊕ Fin D × Bool)) × ι × (Fin a ⊕ Fin D × Bool))),
      LinesInGeneralPosition l' ∧
        (∀ p ∈ E', T' p.1 = true ∧ T' p.2 = false ∧ MeetInMiddle l' p.1 p.2) ∧
        (∀ t, #{p ∈ E' | p.1 = t} ≤ 2 * a) ∧ (∀ t, #{p ∈ E' | p.2 = t} ≤ 2 * D) ∧
          #E' = 2 * a * #E := by
  obtain ⟨q, hq⟩ := exists_numbering h1
  -- the assignment of the pairs of auxiliary lines
  have hg0 : ∀ i r, ∃ o : Option ι, ∀ m, o = some m ↔ ∃ h : (i, m) ∈ E, q ⟨(i, m), h⟩ = r := by
    intro i r
    by_cases h : ∃ m, ∃ h : (i, m) ∈ E, q ⟨(i, m), h⟩ = r
    · obtain ⟨m, hm, hr⟩ := h
      refine ⟨some m, fun m' => ⟨?_, ?_⟩⟩
      · rintro ⟨⟩
        exact ⟨hm, hr⟩
      · rintro ⟨hm', hr'⟩
        have h3 := hq ⟨(i, m), hm⟩ ⟨(i, m'), hm'⟩ rfl (hr.trans hr'.symm)
        exact congrArg (fun p : E => some p.1.2) h3
    · exact ⟨none, fun m => ⟨fun h' => (Option.some_ne_none m h'.symm).elim,
        fun h' => (h ⟨m, h'⟩).elim⟩⟩
  choose g hg using hg0
  have hgq : ∀ p : E, g p.1.1 (q p) = some p.1.2 := fun p => (hg _ _ _).2 ⟨p.2, rfl⟩
  have hgE : ∀ k r m, g k r = some m → T k = true ∧ MeetInMiddle l k m := fun k r m h =>
    ⟨(hE _ ((hg _ _ _).1 h).1).1, (hE _ ((hg _ _ _).1 h).1).2.2⟩
  have hgu : ∀ p : E, ∀ r, g p.1.1 r = some p.1.2 → r = q p := fun p r h => by
    obtain ⟨_, h3⟩ := (hg _ _ _).1 h
    exact h3.symm
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (p : E) (s : Fin a),
      IsMiddleVertex (bundledLines l T g a ε) (p.1.1, .inr (q p, true)) (p.1.2, .inl s) ∧
        IsMiddleVertex (bundledLines l T g a ε) (p.1.1, .inr (q p, true)) (p.1.1, .inl s) :=
    eventually_all.2 fun p => eventually_all.2 fun s => by
      obtain ⟨h3, h4, h5⟩ := hE p.1 p.2
      exact (eventually_isMiddleVertex_wide hl h5 h3 h4 hgE (hgq p) (hgu p) s).and
        (eventually_isMiddleVertex_tight hl h5 h3 h4 hgE (hgq p) (hgu p) s)
  obtain ⟨ε, hε⟩ := key.exists
  obtain ⟨l', hl', h'⟩ := exists_linesInGeneralPosition_of_isMiddleVertex (bundledLines l T g a ε)
  -- the vertices on the first auxiliary lines
  let φ : E × Bool × Fin a → (ι × (Fin a ⊕ Fin D × Bool)) × ι × (Fin a ⊕ Fin D × Bool) := fun x =>
    ((x.1.1.1, .inr (q x.1, true)), (if x.2.1 then x.1.1.2 else x.1.1.1, .inl x.2.2))
  have hφ1 : ∀ x y, (φ x).1 = (φ y).1 → x.1 = y.1 := fun x y h => by
    simp only [φ, Prod.mk.injEq, Sum.inr.injEq, and_true] at h
    exact hq _ _ h.1 h.2
  have hφ : Function.Injective φ := by
    rintro ⟨p, b, s⟩ ⟨p', b', s'⟩ h
    obtain rfl : p = p' := hφ1 _ _ (congrArg Prod.fst h)
    have h3 := congrArg Prod.snd h
    simp only [φ, Prod.mk.injEq, Sum.inl.injEq] at h3
    have h4 := (hE p.1 p.2).2.2.ne
    obtain ⟨h5, rfl⟩ := h3
    have h6 : b = b' := by
      cases b <;> cases b'
      exacts [rfl, (h4 h5).elim, (h4 h5.symm).elim, rfl]
    rw [h6]
  refine ⟨l', fun t => t.2.isRight, univ.image φ, hl', fun p hp => ?_, fun t => ?_, fun t => ?_, ?_⟩
  · obtain ⟨⟨p, b, s⟩, -, rfl⟩ := mem_image.1 hp
    refine ⟨rfl, rfl, ?_⟩
    cases b
    · exact h' _ _ (hε p s).2
    · exact h' _ _ (hε p s).1
  · rcases ({p ∈ univ.image φ | p.1 = t} : Finset _).eq_empty_or_nonempty with h0 | ⟨e, he⟩
    · rw [h0, card_empty]
      exact Nat.zero_le _
    obtain ⟨he1, he2⟩ := mem_filter.1 he
    obtain ⟨x, -, rfl⟩ := mem_image.1 he1
    have h3 : ({p ∈ univ.image φ | p.1 = t} : Finset _) ⊆ univ.image fun y => φ (x.1, y) := by
      intro e' he'
      obtain ⟨he3, he4⟩ := mem_filter.1 he'
      obtain ⟨y, -, rfl⟩ := mem_image.1 he3
      have h4 := hφ1 _ _ (he4.trans he2.symm)
      exact mem_image.2 ⟨y.2, mem_univ _, by rw [← h4]⟩
    refine (card_le_card h3).trans (card_image_le.trans ?_)
    rw [card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  · have h3 : ({p ∈ univ.image φ | p.2 = t} : Finset _) ⊆
        (univ.filter fun p : E => p.1.1 = t.1 ∨ p.1.2 = t.1).image
          fun p => ((p.1.1, .inr (q p, true)), t) := by
      intro e he
      obtain ⟨he1, rfl⟩ := mem_filter.1 he
      obtain ⟨⟨p, b, s⟩, -, rfl⟩ := mem_image.1 he1
      refine mem_image.2 ⟨p, (mem_filter_univ _).2 ?_, rfl⟩
      cases b
      exacts [.inl rfl, .inr rfl]
    refine (card_le_card h3).trans (card_image_le.trans ?_)
    have h4 : #(univ.filter fun p : E => p.1.1 = t.1 ∨ p.1.2 = t.1) ≤
        #({p ∈ E | p.1 = t.1} ∪ {p ∈ E | p.2 = t.1}) := by
      refine card_le_card_of_injOn Subtype.val (fun p hp => ?_) Subtype.val_injective.injOn
      rcases (mem_filter.1 (mem_coe.1 hp)).2 with h5 | h5
      · exact mem_coe.2 (mem_union_left _ (mem_filter.2 ⟨p.2, h5⟩))
      · exact mem_coe.2 (mem_union_right _ (mem_filter.2 ⟨p.2, h5⟩))
    have h5 := h4.trans (card_union_le _ _)
    have h6 := h1 t.1
    have h7 := h2 t.1
    omega
  · rw [card_image_of_injective _ hφ, card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin, Fintype.card_coe, mul_comm]

end TopComb.KSets
