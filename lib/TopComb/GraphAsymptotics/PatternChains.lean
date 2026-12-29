module

public import TopComb.GraphAsymptotics.ExpansionCone
public import TopComb.GraphAsymptotics.PatternBetti

/-!
# The complexes of letter modules of the posets of patterns

Let `Γ` be a finite graph and `A` a set of ends of edges. Words can be added to the words of a
pattern at the ends of the edges. If no letter is added at a vertex that can be occupied, then this
respects the order of the patterns. So the posets of the patterns with content `c` for the set `A`
of allowed ends form a functor of `c`, and their chains form a complex of letter modules, on which
the letters at the ends in a set `S` act as zero. Here `S` contains all ends at the vertices of the
ends in `A`.

If `v` is a vertex without an end in `A`, then the complex for `A` together with all ends at `v` is
related by quasi-isomorphisms to the cone at `v` of the complex for `A`.

## Main definitions

* `TopComb.Multigraph.ContentPattern.addWords`: the addition of a word at every end of an edge.
* `TopComb.Multigraph.patternPoset`: the functor of the posets of patterns.
* `TopComb.Multigraph.patternChains`: the complex of letter modules.
* `TopComb.Multigraph.vertexDatum`: the cone datum of the vertex of a given end `h`: all ends at
  this vertex, and the pairs `(h', h)` for the other ends `h'` at this vertex.

## Main results

* `TopComb.Multigraph.isZigzag_patternChains`: **the cone at a vertex** and the complex of patterns
  in which this vertex can be occupied.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 3.2.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.GraphAsymptotics
open scoped Classical

universe u

namespace TopComb.Multigraph

variable {V E : Type u} {I : Type} {Γ : Multigraph V E}

/-! ### The addition of words -/

namespace ContentPattern

/-- **The addition of words** at the ends of the edges. The first letter of the word at an end is
the outermost one. -/
def addWords (w : E × Bool → List I) (p : Γ.ContentPattern I) : Γ.ContentPattern I :=
  ⟨p.state, fun e => w (e, false) ++ (p.word e ++ (w (e, true)).reverse), p.ends_eq⟩

@[simp] theorem addWords_nil (p : Γ.ContentPattern I) : p.addWords (fun _ => []) = p :=
  ContentPattern.ext rfl (funext fun e => by simp [addWords])

theorem addWords_addWords (w w' : E × Bool → List I) (p : Γ.ContentPattern I) :
    (p.addWords w).addWords w' = p.addWords fun h => w' h ++ w h :=
  ContentPattern.ext rfl (funext fun e => by simp [addWords])

theorem addLetter_eq_addWords [DecidableEq (E × Bool)] (p : Γ.ContentPattern I) (l : I)
    (h : E × Bool) :
    p.addLetter l h = p.addWords fun k => if k = h then [l] else [] :=
  ContentPattern.ext rfl (funext fun e => by
    simp only [addLetter_word, single, addWords, eq_comm (a := h)]
    split_ifs <;> simp)

theorem addWords_addLetter (w : E × Bool → List I) (p : Γ.ContentPattern I) (l : I) {h : E × Bool}
    (hw : w h = []) : (p.addLetter l h).addWords w = (p.addWords w).addLetter l h := by
  rw [addLetter_eq_addWords, addLetter_eq_addWords, addWords_addWords, addWords_addWords]
  congr 1
  funext k
  by_cases hk : k = h
  · subst hk
    simp [hw]
  · simp [hk]

theorem addWords_mono {w : E × Bool → List I} {p q : Γ.ContentPattern I} (hpq : p ≤ q)
    (hw : ∀ h, w h = [] ∨ q.state (Γ.ends h.1 h.2) = none) : p.addWords w ≤ q.addWords w := by
  refine ⟨hpq.1, fun e => ?_⟩
  change _ = pushed p q (e, false) ++ (_ ++ pushed p q (e, true))
  have key : ∀ b, w (e, b) = [] ∨ pushed p q (e, b) = [] := fun b => (hw (e, b)).imp_right
    fun h => pushed_eq_nil (by
      have h1 := hpq.1 (Γ.ends e b)
      rw [h] at h1
      exact h1.eq_of_none.trans h.symm)
  simp only [addWords, hpq.2]
  rcases key false with h1 | h1 <;> rcases key true with h2 | h2 <;> simp [h1, h2]

theorem content_addWords [Fintype V] [Fintype E] (w : E × Bool → List I) (p : Γ.ContentPattern I) :
    (p.addWords w).content = ∑ h, (w h : Multiset I) + p.content := by
  have h1 : ∀ e, ((p.addWords w).word e : Multiset I) =
      ((w (e, false) : Multiset I) + w (e, true)) + p.word e := fun e => by
    simp only [addWords, ← Multiset.coe_add, Multiset.coe_reverse]
    abel
  rw [content, content, Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_add_distrib,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, add_comm (w (_, true) : Multiset I)]
  exact add_left_comm _ _ _

end ContentPattern

/-! ### The functors of posets -/

variable [Fintype V] [Fintype E]

/-- The set `S` contains all ends at the vertices of the ends in `A`. -/
def Dominates (Γ : Multigraph V E) (S A : Set (E × Bool)) : Prop :=
  ∀ k ∈ A, ∀ h, Γ.ends h.1 h.2 = Γ.ends k.1 k.2 → h ∈ S

variable {A S S' : Set (E × Bool)} {c d : LetterContent (E × Bool) I}

omit [Fintype V] [Fintype E] in
theorem addWords_monotone (hS : Γ.Dominates S A) {w : E × Bool → List I} (hw : ∀ h ∈ S, w h = [])
    {p q : Γ.ContentPattern I} (hq : q.IsAllowed A) (hpq : p ≤ q) : p.addWords w ≤ q.addWords w :=
  ContentPattern.addWords_mono hpq fun h => by
    by_cases hh : h ∈ S
    · exact Or.inl (hw h hh)
    · exact Or.inr (hq.state_eq_none fun k hk hv => hh (hS k hk h hv.symm))

/-- **The posets of the patterns** for the set `A` of allowed ends, as a functor of the content. -/
def patternPoset (I : Type) (hS : Γ.Dominates S A) : LiveContent S I ⥤ PartOrd.{u} where
  obj c := .of (Γ.contentPart A c.obj.content)
  map {c d} w := PartOrd.ofHom ⟨fun p => ⟨p.1.addWords w.hom.word, by
    rw [ContentPattern.content_addWords, p.2.1, w.hom.sum_word], p.2.2⟩,
    fun _ q h => addWords_monotone hS w.property q.2.2 h⟩
  map_id c := partOrd_hom_ext fun p => Subtype.ext p.1.addWords_nil
  map_comp w w' := partOrd_hom_ext fun p =>
    Subtype.ext (ContentPattern.addWords_addWords _ _ _).symm

/-- **The posets of the patterns with a distinguished label** as a functor of the content. -/
def pointedPoset (I : Type) (hS : Γ.Dominates S A) : LiveContent S I ⥤ PartOrd.{u} where
  obj c := .of (Γ.PointedPart A c.obj.content)
  map {c d} w := PartOrd.ofHom ⟨fun y => ⟨y.1, y.2.1.addWords w.hom.word, by
    rw [ContentPattern.content_addWords, ← Multiset.add_cons, y.2.2.1, w.hom.sum_word], y.2.2.2⟩, by
      rintro _ _ ⟨l, p, q, h⟩
      exact .fiber _ _ _ (addWords_monotone hS w.property q.2.2 h)⟩
  map_id c := partOrd_hom_ext fun y => congrArg (Sigma.mk y.1) (Subtype.ext y.2.1.addWords_nil)
  map_comp w w' := partOrd_hom_ext fun y =>
    congrArg (Sigma.mk y.1) (Subtype.ext (ContentPattern.addWords_addWords _ _ _).symm)

/-- **The complex of letter modules of the patterns** for the set `A` of allowed ends. The letters
at the ends in `S` act as zero. -/
def patternChains (I : Type) (F : Type u) [Field F] (hS : Γ.Dominates S A) :
    ChainComplex (LetterModule (E × Bool) I F) ℕ :=
  posetComplex F (patternPoset I hS)

/-- **The homology of the complex of patterns** for the content `c` is the homology of the poset of
the patterns with content `c`. -/
def patternChainsHomologyEquiv (F : Type u) [Field F] (hS : Γ.Dominates S A) (i : ℕ)
    (c : LetterContent (E × Bool) I) : ((patternChains I F hS).homology i).obj c ≃ₗ[F]
      orderHomology F i (Γ.contentPart A c.content) :=
  (homologyObjIso ((evaluation _ _).obj c) (patternChains I F hS) i).symm.toLinearEquiv.trans
    (orderChainsHomologyEquiv F (Γ.contentPart A c.content) i)

/-! ### The vertex expansion -/

variable {T : Set (E × Bool)}

omit [Fintype V] [Fintype E] in
theorem Dominates.union (hS : Γ.Dominates S A) : Γ.Dominates (T ∪ S) A :=
  fun k hk h hh => Or.inr (hS k hk h hh)

/-- The pointed patterns are the disjoint union of the patterns for the remaining contents. -/
def pointedPosetIncl (hS : Γ.Dominates S A) :
    PointedPoset (patternPoset I hS) (pointedPoset I (hS.union (T := T))) where
  incl c i := PartOrd.ofHom ⟨fun p => ⟨i.letter, p.1, by rw [p.2.1]; exact i.cons_eq, p.2.2⟩,
    fun _ _ h => .fiber _ _ _ h⟩
  incl_map w hw i := rfl
  le_of_incl_le c i x y h := by
    have h1 := h
    rcases h1 with ⟨_, _, _, h2⟩
    exact h2
  eq_of_incl_le c i j x y h := by
    have h1 : i.letter = j.letter := (Sigma.le_def.1 h).1
    refine LetterIndex.ext h1 (LetterContent.ext ?_)
    have h2 := i.cons_eq.trans j.cons_eq.symm
    rwa [h1, Multiset.cons_inj_right] at h2
  exists_incl_eq c y := ⟨⟨y.1, ⟨y.2.1.content⟩, y.2.2.1⟩, ⟨y.2.1, rfl, y.2.2.2⟩, rfl⟩

/-- The label is added to a word at an end `h` at a vertex that cannot be occupied. -/
def pointedPosetAdd (hS : Γ.Dominates S A) {h : E × Bool} (hT : h ∈ T)
    (hh : Γ.IsFreeAt A (Γ.ends h.1 h.2)) : pointedPoset I (hS.union (T := T)) ⟶
      liveRestrict Set.subset_union_right ⋙ patternPoset I hS where
  app c := PartOrd.ofHom (letterMap hh c.obj.content)
  naturality _ _ w := partOrd_hom_ext fun y => Subtype.ext
    (ContentPattern.addWords_addLetter _ y.2.1 y.1 (w.property h (Or.inl hT))).symm

/-- The inclusion of the patterns in which a vertex is not occupied. -/
def patternPosetIncl (hS : Γ.Dominates S A) {B : Set (E × Bool)} (hB : Γ.Dominates (T ∪ S) B)
    (hAB : A ⊆ B) : liveRestrict Set.subset_union_right ⋙ patternPoset I hS ⟶
      patternPoset I hB where
  app c := PartOrd.ofHom (inclPart hAB c.obj.content)

/-- The distinguished point is put at the vertex `v`. -/
def pointedPosetOccupy (hS : Γ.Dominates S A) {B : Set (E × Bool)} (hB : Γ.Dominates (T ∪ S) B)
    (hAB : A ⊆ B) {v : V} (hv : Γ.IsFreeAt A v) (k : Option (E × Bool))
    (hk : ∀ h, k = some h → h ∈ B ∧ Γ.ends h.1 h.2 = v) (hB' : ∃ h ∈ B, Γ.ends h.1 h.2 = v) :
    pointedPoset I (hS.union (T := T)) ⟶ patternPoset I hB where
  app c := PartOrd.ofHom (occupyMap hv hAB k hk hB' c.obj.content)

variable (Γ) in
/-- **The cone datum of a vertex**, given by an end `h` at this vertex: all ends at the vertex, and
the pairs `(h', h)` for the ends `h' ≠ h` at the vertex. -/
def vertexDatum (h : E × Bool) : ConeDatum (E × Bool) :=
  starDatum (H := Γ.endsAt {Γ.ends h.1 h.2}) Subtype.val Subtype.property ⟨h, rfl⟩

omit [Fintype V] in
/-- The number of pairs is the degree of the vertex minus one. -/
theorem card_vertexDatum_index (h : E × Bool) :
    Fintype.card (Γ.vertexDatum h).index = Γ.degree (Γ.ends h.1 h.2) - 1 := by
  rw [← card_endsAt_singleton, Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.refl {k : Γ.endsAt {Γ.ends h.1 h.2} // k ≠ ⟨h, rfl⟩})).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- **The complex of patterns and the cone at a vertex.** Let `v` be the vertex of the end `h`, and
let `A` be a set of ends without an end at `v`. Then the complex of the patterns for `A` together
with all ends at `v` is related by quasi-isomorphisms to the cone at `v` of the complex of the
patterns for `A`. -/
theorem isZigzag_patternChains (F : Type u) [Field F] (hS : Γ.Dominates S A) (h : E × Bool)
    (hv : Γ.IsFreeAt A (Γ.ends h.1 h.2)) (hvS : Disjoint S (Γ.endsAt {Γ.ends h.1 h.2}))
    (hB : Γ.Dominates (Γ.endsAt {Γ.ends h.1 h.2} ∪ S) (A ∪ Γ.endsAt {Γ.ends h.1 h.2})) :
    IsZigzag ((vertexCone (Γ.vertexDatum h)).obj (patternChains I F hS))
      (patternChains I F hB) := by
  let H := Γ.endsAt {Γ.ends h.1 h.2}
  have hB' : ∃ k ∈ A ∪ H, Γ.ends k.1 k.2 = Γ.ends h.1 h.2 := ⟨h, Or.inr rfl, rfl⟩
  have hH : ∀ k ∈ H, Γ.ends k.1 k.2 = Γ.ends h.1 h.2 := fun k hk => hk
  refine isZigzag_vertexCone (H := H) (pointedPosetIncl hS) Subtype.property
    (fun k hk => Set.disjoint_left.1 hvS hk k.2) ⟨h, rfl⟩
    (e := fun k => pointedPosetAdd hS k.2 (hH k.1 k.2 ▸ hv)) ?_
    (a := patternPosetIncl hS hB Set.subset_union_left)
    (b := pointedPosetOccupy hS hB Set.subset_union_left hv none (fun _ h => nomatch h) hB')
    (c := fun k => pointedPosetOccupy hS hB Set.subset_union_left hv (some k.1)
      (fun _ hk => Option.some_injective _ hk ▸ ⟨Or.inr k.2, hH k.1 k.2⟩) hB')
    fun c => isVertexExpansion_contentPart hv hH ⟨h, rfl⟩ c.obj.content
  exact fun k c i => partOrd_hom_ext fun p => Subtype.ext
    (@ContentPattern.addLetter_eq_addWords _ _ _ _ (fun _ _ => Classical.propDecidable _) p.1
      i.letter k.1)

end TopComb.Multigraph
