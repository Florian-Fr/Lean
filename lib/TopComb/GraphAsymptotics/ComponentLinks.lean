module

public import TopComb.GraphAsymptotics.WordGluing

/-!
# Links between words and multisets

Let `W` and `M` be the index sets of the words and of the multisets of tuples as in `WordsAndSets`.
A system of links joins ends of these components in pairs, so that each end of a word belongs to at
most one link. If the components are the components of a graph that is cut at some vertices of
degree two, then the links are these vertices, and the classes of linked components are the
components of the graph. A class without a multiset is an interval or a circle.

A link between a word and another component can be removed by gluing the word to this component. The
number of classes with a multiset, and the number of classes without, do not change. After finitely
many steps every link leads from a word to itself or from a multiset to a multiset. Then the number
of classes without a multiset is the number of words.

## Main definitions

* `TopComb.GraphAsymptotics.ComponentLinks`: the systems of links.
* `TopComb.GraphAsymptotics.ComponentLinks.numWords`,
  `TopComb.GraphAsymptotics.ComponentLinks.numSets`: the numbers of classes of linked components
  without and with a multiset.
* `TopComb.GraphAsymptotics.ComponentLinks.glue`: the links after the gluing of a word.
* `TopComb.GraphAsymptotics.ComponentLinks.addLink`: the system with one more link.
* `TopComb.GraphAsymptotics.ComponentLinks.IsReduced`: no word is linked to another component.
* `TopComb.GraphAsymptotics.ComponentLinks.IsOpen`: no class of linked components is a circle.

## Main results

* `TopComb.GraphAsymptotics.ComponentLinks.numWords_glue`,
  `TopComb.GraphAsymptotics.ComponentLinks.numSets_glue`,
  `TopComb.GraphAsymptotics.ComponentLinks.IsOpen.glue`: the gluing of a word does not change these
  data.
* `TopComb.GraphAsymptotics.ComponentLinks.IsReduced.numWords_eq`: in the reduced case, `numWords`
  is the number of words.
* `TopComb.GraphAsymptotics.ComponentLinks.glueInduction`: the induction principle.
* `TopComb.GraphAsymptotics.ComponentLinks.numWords_addLink_lt`: a link between a class without a
  multiset and another class decreases `numWords`.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 6.
-/

@[expose] public section

noncomputable section

open Relation

namespace TopComb.GraphAsymptotics

universe u v t

/-- **A system of links** between words, indexed by `W`, and multisets, indexed by `M`. Each link
has two ends, and an end of a word belongs to at most one link and to one of its ends. -/
structure ComponentLinks (W : Type u) (M : Type v) (L : Type t) where
  /-- The ends of the links. -/
  ends : L → Bool → ComponentEnd W M
  eq_of_ends_eq : ∀ {e b e' b' x}, ends e b = .inl x → ends e' b' = .inl x → e = e' ∧ b = b'

namespace ComponentLinks

variable {W : Type u} {M : Type v} {L : Type t} (A : ComponentLinks W M L)

/-- Two components are linked if they are the components of the ends of a link. -/
def Rel (k k' : W ⊕ M) : Prop :=
  ∃ e, (A.ends e false).component = k ∧ (A.ends e true).component = k'

/-- The class of a component. -/
def classOf (k : W ⊕ M) : Quot A.Rel := Quot.mk _ k

/-- A class of linked components with a multiset. -/
def IsEssential (q : Quot A.Rel) : Prop := ∃ m, A.classOf (.inr m) = q

/-- **The number of classes of linked components without a multiset.** -/
def numWords : ℕ := Nat.card {q // ¬A.IsEssential q}

/-- **The number of classes of linked components with a multiset.** -/
def numSets : ℕ := Nat.card {q // A.IsEssential q}

/-- No word is linked to another component. -/
def IsReduced : Prop := ∀ e b x, A.ends e b = .inl x → (A.ends e !b).component = .inl x.1

/-- No class of linked components is a circle: each word is linked to a multiset or to a word with a
free end. -/
def IsOpen : Prop := ∀ w, A.IsEssential (A.classOf (.inl w)) ∨
  ∃ x : W × Bool, A.classOf (.inl x.1) = A.classOf (.inl w) ∧ ∀ e b, A.ends e b ≠ .inl x

variable {A}

theorem classOf_component_eq (e : L) (b b' : Bool) :
    A.classOf (A.ends e b).component = A.classOf (A.ends e b').component := by
  have : A.classOf (A.ends e false).component = A.classOf (A.ends e true).component :=
    Quot.sound ⟨e, rfl, rfl⟩
  cases b <;> cases b' <;> first | rfl | exact this | exact this.symm

/-- If the word at `i` is glued with its end `σ` to `y`, then different ends of words or multisets
lead to different ends of the joined words, except for the two ends that are glued. -/
theorem _root_.TopComb.GraphAsymptotics.ComponentEnd.eq_of_merge_eq {i : W} {σ : Bool}
    {y : ComponentEnd {w // w ≠ i} M} {x x' : ComponentEnd W M} {z : {w // w ≠ i} × Bool}
    (h1 : x ≠ .inl (i, σ)) (h2 : x = y.incl i → ∃ m, x = .inr m) (h1' : x' ≠ .inl (i, σ))
    (h2' : x' = y.incl i → ∃ m, x' = .inr m) (h : ComponentEnd.merge i y x = .inl z)
    (h' : ComponentEnd.merge i y x' = .inl z) : x = x' := by
  have key : ∀ x : ComponentEnd W M, x ≠ .inl (i, σ) → (x = y.incl i → ∃ m, x = .inr m) →
      ComponentEnd.merge i y x = .inl z →
      (x = .inl (i, !σ) ∧ y = .inl z) ∨ (x = ComponentEnd.incl i (.inl z) ∧ y ≠ .inl z) := by
    intro x h1 h2 h
    rcases ComponentEnd.eq_or_exists_incl i x with ⟨c, rfl⟩ | ⟨z', rfl⟩
    · rw [ComponentEnd.merge_self] at h
      refine Or.inl ⟨?_, h⟩
      rw [Bool.eq_not_of_ne fun h3 : c = σ => h1 (by rw [h3])]
    · rw [ComponentEnd.merge_incl] at h
      subst h
      refine Or.inr ⟨rfl, fun h3 => ?_⟩
      obtain ⟨m, hm⟩ := h2 (by rw [h3])
      cases hm
  rcases key x h1 h2 h with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases key x' h1' h2' h' with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · rw [h3, h5]
  · exact absurd h4 h6
  · exact absurd h6 h4
  · rw [h3, h5]

section Glue

variable {e : L} {b : Bool} {i : W} {σ : Bool} {y : ComponentEnd {w // w ≠ i} M}
  (h : A.ends e b = .inl (i, σ)) (h' : A.ends e (!b) = y.incl i)
include h h'

/-- An end of another link is not the end of the word that is glued, and it is the end to which the
word is glued only if this is a multiset. -/
theorem ends_ne (e' : {e' // e' ≠ e}) (b' : Bool) : A.ends e' b' ≠ .inl (i, σ) ∧
    (A.ends e' b' = y.incl i → ∃ m, A.ends e' b' = .inr m) := by
  refine ⟨fun h1 => e'.2 (A.eq_of_ends_eq h1 h).1, fun h1 => ?_⟩
  rcases h2 : A.ends e' b' with x | m
  · exact absurd (A.eq_of_ends_eq h2 (h'.trans (h1.symm.trans h2))).1 e'.2
  · exact ⟨m, rfl⟩

/-- **The links after the gluing of the word at `i`** along the link `e`. -/
def glue : ComponentLinks {w // w ≠ i} M {e' // e' ≠ e} where
  ends e' b' := ComponentEnd.merge i y (A.ends e' b')
  eq_of_ends_eq {e₁ b₁ e₂ b₂ x} h1 h2 := by
    have h3 := ends_ne h h' e₁ b₁
    have h4 := ends_ne h h' e₂ b₂
    have h5 := ComponentEnd.eq_of_merge_eq h3.1 h3.2 h4.1 h4.2 h1 h2
    rcases h6 : A.ends e₁ b₁ with z | m
    · have := A.eq_of_ends_eq h6 (h5 ▸ h6)
      exact ⟨Subtype.ext this.1, this.2⟩
    · rw [h6] at h1
      cases h1

theorem glue_ends (e' : {e' // e' ≠ e}) (b' : Bool) :
    (glue h h').ends e' b' = ComponentEnd.merge i y (A.ends e' b') := rfl

/-- The classes of the linked components before and after the gluing of a word. -/
def glueEquiv : Quot A.Rel ≃ Quot (glue h h').Rel := by
  classical
  let f : W ⊕ M → {w // w ≠ i} ⊕ M :=
    Sum.elim (fun w => if hw : w = i then y.component else .inl ⟨w, hw⟩) .inr
  let g : {w // w ≠ i} ⊕ M → W ⊕ M := Sum.map Subtype.val id
  have hf : ∀ x : ComponentEnd W M, f x.component = (ComponentEnd.merge i y x).component := by
    intro x
    rcases x with ⟨w, c⟩ | m
    · by_cases hw : w = i
      · subst hw
        simp [f]
      · simp [f, hw, ComponentEnd.merge]
    · rfl
  have hg : ∀ z : ComponentEnd {w // w ≠ i} M, g z.component = (z.incl i).component := by
    rintro (z | m) <;> rfl
  have hi : A.classOf (.inl i) = A.classOf (y.incl i).component := by
    rw [← h', ← classOf_component_eq e b, h]
    rfl
  have hfg : ∀ k, f (g k) = k := by
    rintro (w | m)
    · exact dite_eq_right w.2
    · rfl
  have hgf : ∀ k, A.classOf (g (f k)) = A.classOf k := by
    rintro (w | m)
    · by_cases hw : w = i
      · subst hw
        rw [hi, ← hg]
        simp [f]
      · simp [f, g, hw]
    · rfl
  have h1 : ∀ k k', A.Rel k k' → (glue h h').classOf (f k) = (glue h h').classOf (f k') := by
    rintro _ _ ⟨e', rfl, rfl⟩
    by_cases he : e' = e
    · subst he
      have h1 : ∀ c, f (A.ends e' c).component = y.component := fun c => by
        rw [hf]
        by_cases hc : c = b
        · rw [hc, h, ComponentEnd.merge_self]
        · rw [Bool.eq_not_of_ne hc, h', ComponentEnd.merge_incl]
      rw [h1, h1]
    · rw [hf, hf]
      exact classOf_component_eq (A := glue h h') ⟨e', he⟩ false true
  have h2 : ∀ k k', (glue h h').Rel k k' → A.classOf (g k) = A.classOf (g k') := by
    rintro _ _ ⟨e', rfl, rfl⟩
    have h1 : ∀ c, A.classOf (g ((glue h h').ends e' c).component) =
        A.classOf (A.ends e' c).component :=
      fun c => by rw [glue_ends, ← hf, hgf]
    rw [h1, h1, classOf_component_eq]
  exact
    { toFun := Quot.lift (fun k => (glue h h').classOf (f k)) h1
      invFun := Quot.lift (fun k => A.classOf (g k)) h2
      left_inv := by rintro ⟨k⟩; exact hgf k
      right_inv := by rintro ⟨k⟩; exact congrArg _ (hfg k) }

theorem glueEquiv_inr (m : M) :
    glueEquiv h h' (A.classOf (.inr m)) = (glue h h').classOf (.inr m) := rfl

theorem glueEquiv_symm_inl (w : {w // w ≠ i}) :
    (glueEquiv h h').symm ((glue h h').classOf (.inl w)) = A.classOf (.inl w.1) := rfl

theorem glueEquiv_component (x : ComponentEnd W M) :
    glueEquiv h h' (A.classOf x.component) =
      (glue h h').classOf (ComponentEnd.merge i y x).component := by
  rcases x with ⟨w, c⟩ | m
  · by_cases hw : w = i
    · subst hw
      refine congrArg (glue h h').classOf ?_
      simp
    · refine congrArg (glue h h').classOf ?_
      simp [hw, ComponentEnd.merge]
  · rfl

theorem isEssential_glueEquiv (q : Quot A.Rel) :
    A.IsEssential q ↔ (glue h h').IsEssential (glueEquiv h h' q) :=
  exists_congr fun m => by rw [← glueEquiv_inr, (glueEquiv h h').injective.eq_iff]

/-- The gluing of a word does not change the number of classes without a multiset. -/
theorem numWords_glue : (glue h h').numWords = A.numWords :=
  (Nat.card_congr ((glueEquiv h h').subtypeEquiv
    fun q => not_congr (isEssential_glueEquiv h h' q))).symm

/-- The gluing of a word does not change the number of classes with a multiset. -/
theorem numSets_glue : (glue h h').numSets = A.numSets :=
  (Nat.card_congr ((glueEquiv h h').subtypeEquiv (isEssential_glueEquiv h h'))).symm

/-- The gluing of a word does not produce circles. -/
theorem IsOpen.glue (hA : A.IsOpen) : (glue h h').IsOpen := by
  intro w
  have h0 : (ComponentLinks.glue h h').classOf (.inl w) =
      glueEquiv h h' (A.classOf (.inl w.1)) := by
    rw [← glueEquiv_symm_inl h h', Equiv.apply_symm_apply]
  rw [h0, ← isEssential_glueEquiv]
  rcases hA w.1 with h1 | ⟨x, h1, h2⟩
  · exact Or.inl h1
  have h3 : (.inl x : ComponentEnd W M) ≠ .inl (i, σ) := fun h3 => h2 e b (h.trans h3.symm)
  have h4 := (glueEquiv_component h h' (.inl x)).symm
  rw [ComponentEnd.component_inl, h1] at h4
  rcases h5 : ComponentEnd.merge i y (.inl x : ComponentEnd W M) with z | m
  · rw [h5] at h4
    refine Or.inr ⟨z, h4, fun e' b' h6 => h2 e' b' ?_⟩
    exact ComponentEnd.eq_of_merge_eq (ends_ne h h' e' b').1 (ends_ne h h' e' b').2 h3
      (fun h7 => absurd (h'.trans h7.symm) (h2 _ _)) h6 h5
  · rw [h5] at h4
    exact Or.inl ⟨m, (glueEquiv h h').injective ((glueEquiv_inr h h' m).trans h4)⟩

end Glue

/-- No link leads from a word to another component, or a word can be glued. -/
theorem isReduced_or_exists (A : ComponentLinks W M L) : A.IsReduced ∨
    ∃ (e : L) (b : Bool) (i : W) (σ : Bool) (y : ComponentEnd {w // w ≠ i} M),
      A.ends e b = .inl (i, σ) ∧ A.ends e (!b) = y.incl i := by
  by_cases h : A.IsReduced
  · exact Or.inl h
  · simp only [IsReduced, not_forall] at h
    obtain ⟨e, b, ⟨i, σ⟩, h1, h2⟩ := h
    obtain ⟨y, hy⟩ := ComponentEnd.exists_incl_eq i h2
    exact Or.inr ⟨e, b, i, σ, y, h1, hy.symm⟩

/-- **The induction principle for systems of links.** A property of systems of links that holds if
no word is linked to another component, and that holds for a system if it holds after the gluing of
a word, holds for all systems with finitely many words. -/
theorem glueInduction
    {motive : ∀ (W : Type u) (L : Type t) [Finite W], ComponentLinks W M L → Prop}
    (reduced : ∀ (W : Type u) (L : Type t) [Finite W] (A : ComponentLinks W M L),
      A.IsReduced → motive W L A)
    (glue : ∀ (W : Type u) (L : Type t) [Finite W] (A : ComponentLinks W M L) (e : L) (b : Bool)
      (i : W) (σ : Bool) (y : ComponentEnd {w // w ≠ i} M) (h : A.ends e b = .inl (i, σ))
      (h' : A.ends e (!b) = y.incl i), motive _ _ (A.glue h h') → motive W L A)
    [Finite W] (A : ComponentLinks W M L) : motive W L A := by
  obtain ⟨n, hn⟩ : ∃ n, Nat.card W = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing W L with
  | ind n ih =>
    rcases A.isReduced_or_exists with h | ⟨e, b, i, σ, y, h, h'⟩
    · exact reduced W L A h
    · refine glue W L A e b i σ y h h' (ih _ ?_ _ rfl)
      rw [← hn]
      exact Finite.card_subtype_lt (x := i) fun h1 => h1 rfl

/-! ### The reduced case -/

namespace IsReduced

variable (hA : A.IsReduced)
include hA

theorem eq_inl_iff {k k' : W ⊕ M} (h : A.classOf k = A.classOf k') (w : W) :
    k = .inl w ↔ k' = .inl w := by
  have key : ∀ e b b', (A.ends e b).component = .inl w → (A.ends e b').component = .inl w := by
    intro e b b' h1
    by_cases hb : b' = b
    · rwa [hb]
    · rw [Bool.eq_not_of_ne hb]
      rcases h2 : A.ends e b with x | m
      · rw [hA e b x h2, ← h1, h2]
        rfl
      · rw [h2] at h1
        cases h1
  replace h : EqvGen A.Rel k k' := Quot.eqvGen_exact h
  induction h with
  | rel k k' h =>
    obtain ⟨e, rfl, rfl⟩ := h
    exact ⟨key e false true, key e true false⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- In the reduced case, the number of classes without a multiset is the number of words. -/
theorem numWords_eq : A.numWords = Nat.card W := by
  refine (Nat.card_congr (Equiv.ofBijective (fun w : W =>
    (⟨A.classOf (.inl w), fun ⟨m, hm⟩ => by
      cases (hA.eq_inl_iff hm w).2 rfl⟩ : {q // ¬A.IsEssential q})) ⟨fun w w' h => ?_, ?_⟩)).symm
  · exact (Sum.inl_injective ((hA.eq_inl_iff (congrArg Subtype.val h) w).1 rfl)).symm
  · rintro ⟨⟨w | m⟩, hq⟩
    · exact ⟨w, rfl⟩
    · exact absurd ⟨m, rfl⟩ hq

/-- In the reduced case without circles, all links lead from a multiset to a multiset. -/
theorem exists_ends_eq_inr (hA' : A.IsOpen) (e : L) (b : Bool) : ∃ m, A.ends e b = .inr m := by
  rcases h1 : A.ends e b with ⟨i, σ⟩ | m
  · exfalso
    obtain ⟨σ', h2⟩ : ∃ σ', A.ends e (!b) = .inl (i, σ') := by
      have h2 := hA e b _ h1
      rcases h3 : A.ends e (!b) with ⟨j, σ'⟩ | m
      · rw [h3] at h2
        exact ⟨σ', by rw [← show j = i from Sum.inl_injective h2]⟩
      · rw [h3] at h2
        cases h2
    have h3 : σ' = !σ := Bool.eq_not_of_ne fun h3 => by
      have := (A.eq_of_ends_eq h1 (h3 ▸ h2)).2
      cases b <;> cases this
    rcases hA' i with ⟨m, hm⟩ | ⟨⟨j, c⟩, h4, h5⟩
    · cases (hA.eq_inl_iff hm i).2 rfl
    · obtain rfl : j = i := Sum.inl_injective ((hA.eq_inl_iff h4 i).2 rfl)
      by_cases hc : c = σ
      · exact h5 _ _ (hc ▸ h1)
      · exact h5 _ _ (h2.trans (by rw [h3, Bool.eq_not_of_ne hc]))
  · exact ⟨m, rfl⟩

end IsReduced

/-! ### One more link -/

section AddLink

variable (A) (x y : ComponentEnd W M) (hx : ∀ z, x = .inl z → ∀ e b, A.ends e b ≠ .inl z)
  (hy : ∀ z, y = .inl z → ∀ e b, A.ends e b ≠ .inl z) (hxy : ∀ z, x = .inl z → y ≠ .inl z)

/-- **The system with one more link**, between two ends that are free if they are ends of words. -/
def addLink : ComponentLinks W M (Option L) where
  ends e b := e.elim (bif b then y else x) fun e => A.ends e b
  eq_of_ends_eq {e b e' b' z} h h' := by
    have key : ∀ b e' b', (bif b then y else x) = .inl z → A.ends e' b' ≠ .inl z := by
      intro b e' b' h
      cases b
      · exact hx z h e' b'
      · exact hy z h e' b'
    rcases e with _ | e <;> rcases e' with _ | e'
    · refine ⟨rfl, ?_⟩
      cases b <;> cases b'
      · rfl
      · exact absurd h' (hxy z h)
      · exact absurd h (hxy z h')
      · rfl
    · exact absurd h' (key b e' b' h)
    · exact absurd h (key b' e b h')
    · obtain ⟨rfl, rfl⟩ := A.eq_of_ends_eq h h'
      exact ⟨rfl, rfl⟩

/-- The map from the classes of linked components to the classes for one more link. -/
def addLinkMap : Quot A.Rel → Quot (A.addLink x y hx hy hxy).Rel :=
  Quot.map id fun _ _ ⟨e, h⟩ => ⟨some e, h⟩

variable {A x y}

theorem exists_section_addLinkMap : ∃ s : {q // ¬(A.addLink x y hx hy hxy).IsEssential q} →
    {q // ¬A.IsEssential q}, ∀ q, A.addLinkMap x y hx hy hxy (s q).1 = q.1 := by
  have h1 : ∀ q : {q // ¬(A.addLink x y hx hy hxy).IsEssential q},
      ∃ q' : {q // ¬A.IsEssential q}, A.addLinkMap x y hx hy hxy q'.1 = q.1 := by
    rintro ⟨⟨k⟩, hk⟩
    refine ⟨⟨A.classOf k, fun ⟨m, hm⟩ => hk ⟨m, ?_⟩⟩, rfl⟩
    exact congrArg (A.addLinkMap x y hx hy hxy) hm
  exact ⟨fun q => (h1 q).choose, fun q => (h1 q).choose_spec⟩

variable [Finite W]

theorem finite_not_isEssential (A : ComponentLinks W M L) : Finite {q // ¬A.IsEssential q} := by
  refine Finite.of_surjective (fun w : {w // ¬A.IsEssential (A.classOf (.inl w))} =>
    (⟨A.classOf (.inl w.1), w.2⟩ : {q // ¬A.IsEssential q})) ?_
  rintro ⟨⟨w | m⟩, hq⟩
  · exact ⟨⟨w, hq⟩, rfl⟩
  · exact absurd ⟨m, rfl⟩ hq

/-- One more link does not increase the number of classes without a multiset. -/
theorem numWords_addLink_le : (A.addLink x y hx hy hxy).numWords ≤ A.numWords := by
  obtain ⟨s, hs⟩ := exists_section_addLinkMap (A := A) hx hy hxy
  have := A.finite_not_isEssential
  exact Nat.card_le_card_of_injective s fun q q' h => Subtype.ext (by rw [← hs, ← hs, h])

/-- **One more link between different classes** of linked components, one of which has no multiset,
decreases the number of classes without a multiset. -/
theorem numWords_addLink_lt (h1 : ¬A.IsEssential (A.classOf x.component))
    (h2 : A.classOf x.component ≠ A.classOf y.component) :
    (A.addLink x y hx hy hxy).numWords < A.numWords := by
  obtain ⟨s, hs⟩ := exists_section_addLinkMap (A := A) hx hy hxy
  have := A.finite_not_isEssential
  have hi : Function.Injective s := fun q q' h => Subtype.ext (by rw [← hs, ← hs, h])
  have h3 : A.addLinkMap x y hx hy hxy (A.classOf x.component) =
      A.addLinkMap x y hx hy hxy (A.classOf y.component) := Quot.sound ⟨none, rfl, rfl⟩
  refine lt_of_not_ge fun h4 => ?_
  have := Finite.of_injective s hi
  have h5 : Function.Surjective s :=
    ((Nat.bijective_iff_injective_and_card s).2 ⟨hi, (numWords_addLink_le hx hy hxy).antisymm h4⟩).2
  obtain ⟨q, hq⟩ := h5 ⟨_, h1⟩
  have h6 := hs q
  rw [hq] at h6
  by_cases h7 : A.IsEssential (A.classOf y.component)
  · obtain ⟨m, hm⟩ := h7
    refine q.2 ⟨m, ?_⟩
    rw [← h6, h3, ← hm]
    rfl
  · obtain ⟨q', hq'⟩ := h5 ⟨_, h7⟩
    have h8 := hs q'
    rw [hq', ← h3, h6] at h8
    have h9 := congrArg s (Subtype.ext h8)
    rw [hq, hq'] at h9
    exact h2 (congrArg Subtype.val h9)

end AddLink

end ComponentLinks

end TopComb.GraphAsymptotics
