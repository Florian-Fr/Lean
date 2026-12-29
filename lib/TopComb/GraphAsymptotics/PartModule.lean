module

public import Mathlib.Data.Finset.NoncommProd
public import TopComb.GraphAsymptotics.ConeTor
public import TopComb.GraphAsymptotics.WordGluing

/-!
# The letter module of tuples of words and multisets

Let `X` be a set of ends of a graph whose components are intervals, indexed by `W`, and other trees
with a vertex of degree at least three, indexed by `M`. The space `H_0` of the configuration spaces
of labelled points on this graph has a basis of tuples of words and multisets
(`TopComb.GraphAsymptotics.WordsAndSets`), and a letter at an end `h ∈ X` is added to the component
of `h`: at the beginning or at the end of a word, or to a multiset. These spaces form a letter
module.

## Main definitions

* `TopComb.GraphAsymptotics.EndPlacement X W M`: a map from `X` to the ends of the components, such
  that different elements of `X` do not lead to the same end of a word. Elements of `X` without a
  component are allowed; the letters at these ends act as zero.
* `TopComb.GraphAsymptotics.EndPlacement.partModule`: **the letter module with the tuples of words
  and multisets with content `c` as a basis of the space for `c`**.
* `TopComb.GraphAsymptotics.EndPlacement.partHom`: the morphism that is induced by a map of tuples
  which is compatible with the addition of letters.
* `TopComb.GraphAsymptotics.EndPlacement.shiftEquiv`: the basis of the shift of this module.

## Main results

* `TopComb.GraphAsymptotics.EndPlacement.partModule_map_single`: a morphism sends a tuple to a
  tuple.
* `TopComb.GraphAsymptotics.EndPlacement.actionMap_apply`: the action of a letter.
* `TopComb.GraphAsymptotics.EndPlacement.letterDim_partModule`,
  `TopComb.GraphAsymptotics.EndPlacement.hasSmallDim_partModule`: the dimensions.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Sections 3 and 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module
open scoped Classical

universe u

namespace TopComb.GraphAsymptotics

open WordsAndSets

/-- **The placement of ends**: a map from a set `X` of ends to the ends of the components, such that
different elements of `X` do not lead to the same end of a word. An element of `X` can also have no
component. -/
structure EndPlacement (X W M : Type u) where
  /-- The end of a component to which an element of `X` belongs. -/
  place : X → Option (ComponentEnd W M)
  eq_of_eq : ∀ {h h' x}, place h = some (.inl x) → place h' = some (.inl x) → h = h'

namespace EndPlacement

variable {X W M : Type u} (ε : EndPlacement X W M) {I : Type}

/-- The addition of the letters of a word at the end `x`. The last letter is added first. If there
is no component, then nothing changes. -/
def addLetters (x : Option (ComponentEnd W M)) (u : List I) : Function.End (WordsAndSets W M I) :=
  fun p => u.foldr (fun l p => x.elim p fun x => addLetter x l p) p

@[simp] theorem addLetters_nil (x : Option (ComponentEnd W M)) :
    addLetters x ([] : List I) = 1 := rfl

theorem addLetters_cons (x : ComponentEnd W M) (l : I) (u : List I) (p : WordsAndSets W M I) :
    addLetters (some x) (l :: u) p = addLetter x l (addLetters (some x) u p) := rfl

theorem addLetters_append (x : Option (ComponentEnd W M)) (u v : List I) :
    addLetters x (u ++ v) = addLetters x u * addLetters x v :=
  funext fun _ => List.foldr_append

@[simp] theorem addLetters_none (u : List I) :
    addLetters (none : Option (ComponentEnd W M)) u = 1 := by
  induction u with
  | nil => rfl
  | cons l u ih => exact funext fun p => congrFun ih p

/-- A map that is compatible with the addition of a letter at two ends is compatible with the
addition of words. -/
theorem map_addLetters {W' M' : Type u} {x : ComponentEnd W M} {y : ComponentEnd W' M'}
    {q : WordsAndSets W M I → WordsAndSets W' M' I}
    (hq : ∀ l p, q (addLetter x l p) = addLetter y l (q p)) (u : List I) (p : WordsAndSets W M I) :
    q (addLetters (some x) u p) = addLetters (some y) u (q p) := by
  induction u with
  | nil => rfl
  | cons l u ih => rw [addLetters_cons, hq, ih, addLetters_cons]

theorem content_addLetters [Finite W] [Finite M] (x : ComponentEnd W M) (u : List I)
    (p : WordsAndSets W M I) : (addLetters (some x) u p).content = u + p.content := by
  induction u with
  | nil => exact (zero_add _).symm
  | cons l u ih =>
    rw [addLetters_cons, content_addLetter, ih, ← Multiset.cons_coe, Multiset.cons_add]

theorem commute_addLetters {h h' : X} (hh : h ≠ h') (u v : List I) :
    Commute (addLetters (ε.place h) u) (addLetters (ε.place h') v) := by
  rcases h1 : ε.place h with _ | x
  · rw [addLetters_none]; exact Commute.one_left _
  rcases h2 : ε.place h' with _ | y
  · rw [addLetters_none]; exact Commute.one_right _
  have h3 : x = y → ∃ m, x = .inr m := by
    rintro rfl
    rcases x with x | m
    · exact absurd (ε.eq_of_eq h1 h2) hh
    · exact ⟨m, rfl⟩
  exact funext fun p => (map_addLetters (fun l p => (map_addLetters
    (fun l' p => addLetter_comm h3 l l' p) v p).symm) u p).symm

theorem pairwise_commute (s : Finset X) (w : X → List I) :
    (s : Set X).Pairwise (Function.onFun Commute fun h => addLetters (ε.place h) (w h)) :=
  fun _ _ _ _ hh => ε.commute_addLetters hh _ _

variable [Fintype X]

/-- **The addition of words at all ends.** The additions at different ends commute. -/
def act (w : X → List I) : Function.End (WordsAndSets W M I) :=
  Finset.univ.noncommProd (fun h => addLetters (ε.place h) (w h))
    (ε.pairwise_commute _ w)

theorem act_append (w w' : X → List I) :
    ε.act (fun h => w' h ++ w h) = ε.act w' * ε.act w := by
  refine Eq.trans ?_ (Finset.noncommProd_mul_distrib (fun h => addLetters (ε.place h) (w' h))
    (fun h => addLetters (ε.place h) (w h)) (ε.pairwise_commute _ w') (ε.pairwise_commute _ w)
    (fun _ _ _ _ hh => ε.commute_addLetters hh _ _))
  exact Finset.noncommProd_congr rfl (fun h _ => addLetters_append _ _ _) _

theorem act_of_forall {w : X → List I} (hw : ∀ h, w h = []) : ε.act w = 1 :=
  (Finset.noncommProd_eq_pow_card _ _ _ 1 fun h _ => by rw [hw, addLetters_nil]).trans (one_pow _)

/-- The addition of a word at one end. -/
theorem act_eq_addLetters {w : X → List I} (h : X) (hw : ∀ h' ≠ h, w h' = []) :
    ε.act w = addLetters (ε.place h) (w h) := by
  have h1 := Finset.noncommProd_eq_pow_card (Finset.univ.erase h)
    (fun h => addLetters (ε.place h) (w h)) (ε.pairwise_commute _ w) 1 fun h' hh => by
      rw [hw h' (Finset.ne_of_mem_erase hh), addLetters_nil]
  refine (Finset.mul_noncommProd_erase _ (Finset.mem_univ h) _ (ε.pairwise_commute _ w)
    (ε.pairwise_commute _ w)).symm.trans ?_
  rw [h1, one_pow, mul_one]

/-- A map of tuples that is compatible with the addition of words at each end is compatible with the
addition of words at all ends. -/
theorem map_act {W' M' : Type u} {ε' : EndPlacement X W' M'} {w : X → List I}
    {q : WordsAndSets W M I → WordsAndSets W' M' I}
    (hq : ∀ h p, q (addLetters (ε.place h) (w h) p) = addLetters (ε'.place h) (w h) (q p))
    (p : WordsAndSets W M I) : q (ε.act w p) = ε'.act w (q p) := by
  have key : ∀ (s : Finset X) (p : WordsAndSets W M I),
      q (s.noncommProd (fun h => addLetters (ε.place h) (w h))
        (ε.pairwise_commute s w) p) =
      s.noncommProd (fun h => addLetters (ε'.place h) (w h))
        (ε'.pairwise_commute s w) (q p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun p => rfl
    | insert h s hs ih =>
      intro p
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hs,
        Finset.noncommProd_insert_of_notMem _ _ _ _ hs]
      exact (hq h _).trans (congrArg _ (ih p))
  exact key _ p

theorem content_act [Finite W] [Finite M] {w : X → List I}
    (hw : ∀ h, ε.place h = none → w h = []) (p : WordsAndSets W M I) :
    (ε.act w p).content = ∑ h, (w h : Multiset I) + p.content := by
  have key : ∀ s : Finset X, (s.noncommProd (fun h => addLetters (ε.place h) (w h))
      (ε.pairwise_commute s w) p).content =
        ∑ h ∈ s, (w h : Multiset I) + p.content := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact (zero_add _).symm
    | insert h s hs ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hs, Finset.sum_insert hs, add_assoc, ← ih]
      rcases h1 : ε.place h with _ | x
      · rw [hw h h1, Multiset.coe_nil, zero_add]
        rfl
      · exact content_addLetters x _ _
  exact key _

/-! ### The letter module -/

variable [Finite W] [Finite M] {c d : LetterContent X I}

/-- The action of words on the tuples, if the words are empty at the ends without a component. -/
def partAct (w : c ⟶ d) (hw : ∀ h, ε.place h = none → w.word h = [])
    (p : Part W M c.content) : Part W M d.content :=
  ⟨ε.act w.word p.1, by rw [ε.content_act hw, p.2, w.sum_word]⟩

variable (I) (F : Type u) [Field F]

/-- **The letter module of tuples of words and multisets.** The space for `c` has the tuples with
content `c` as a basis, and the letters at an end are added to its component. The letters at an end
without a component act as zero. -/
def partModule : LetterModule X I F where
  obj c := ModuleCat.of F (Part W M c.content →₀ F)
  map w := if hw : ∀ h, ε.place h = none → w.word h = [] then
    ModuleCat.ofHom (Finsupp.lmapDomain F F (ε.partAct w hw)) else 0
  map_id c := by
    rw [dite_eq_left (show ∀ h, ε.place h = none → (𝟙 c : c ⟶ c).word h = [] from fun _ _ => rfl)]
    refine ModuleCat.hom_ext ((congrArg (Finsupp.lmapDomain F F) (funext fun p => ?_)).trans
      (Finsupp.lmapDomain_id _ _))
    exact Subtype.ext (congrFun (ε.act_of_forall fun _ => rfl) p.1)
  map_comp w w' := by
    by_cases h1 : ∀ h, ε.place h = none → w.word h = [] <;>
      by_cases h2 : ∀ h, ε.place h = none → w'.word h = []
    · rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left fun h hh => by
        rw [LetterContent.comp_word, h1 h hh, h2 h hh, List.append_nil]]
      refine ModuleCat.hom_ext ((congrArg (Finsupp.lmapDomain F F) (funext fun p => ?_)).trans
        (Finsupp.lmapDomain_comp _ _ _ _))
      exact Subtype.ext (congrFun (ε.act_append w.word w'.word) p.1)
    all_goals
      rw [dite_eq_right (show ¬ ∀ h, ε.place h = none → (w ≫ w').word h = [] from fun h3 => by
        simp only [LetterContent.comp_word, List.append_eq_nil_iff] at h3
        first | exact h1 fun h hh => (h3 h hh).2 | exact h2 fun h hh => (h3 h hh).1)]
      simp [h1, h2]

variable {I F}

theorem partModule_map (w : c ⟶ d) (hw : ∀ h, ε.place h = none → w.word h = []) :
    (ε.partModule I F).map w = ModuleCat.ofHom (Finsupp.lmapDomain F F (ε.partAct w hw)) :=
  dite_eq_left hw

theorem partModule_map_eq_zero (w : c ⟶ d) (hw : ¬∀ h, ε.place h = none → w.word h = []) :
    (ε.partModule I F).map w = 0 := dite_eq_right hw

/-- A morphism sends a tuple to a tuple. -/
theorem partModule_map_single (w : c ⟶ d) (hw : ∀ h, ε.place h = none → w.word h = [])
    (p : Part W M c.content) (r : F) :
    (ε.partModule I F).map w (Finsupp.single p r : Part W M c.content →₀ F) =
      (Finsupp.single (ε.partAct w hw p) r : Part W M d.content →₀ F) := by
  rw [ε.partModule_map w hw]
  exact Finsupp.mapDomain_single

instance (c : LetterContent X I) : FiniteDimensional F ((ε.partModule I F).obj c) :=
  inferInstanceAs (FiniteDimensional F (Part W M c.content →₀ F))

/-- **The dimension** for a set with `k` labels is the number `mapWordCount m n k`, where `m` is the
number of multisets and `n` is the number of words. -/
theorem letterDim_partModule (c : Finset I) : letterDim (ε.partModule I F) ⟨c.val⟩ =
    mapWordCount (Nat.card M) (Nat.card W) c.card := finrank_part (F := F) c

/-- The dimensions are small if the exponent is at least the number of words. -/
theorem hasSmallDim_partModule {n : ℕ} (h : Nat.card W ≤ n) :
    HasSmallDim (factorialScale I) n (ε.partModule I F) :=
  hasSmallDim_factorialScale_iff.2
    ((IsSmall.mapWordCount (Nat.card M) h).mono fun c => (ε.letterDim_partModule c).le)

/-! ### Morphisms -/

section Hom

variable {ε} {W' M' : Type u} [Finite W'] [Finite M'] {ε' : EndPlacement X W' M'}

/-- **The morphism of a map of tuples** that preserves the content and is compatible with the
addition of letters at all ends outside of a set `S`. In the target the ends in `S` have no
component. -/
def partHom (S : Set X) (q : WordsAndSets W M I → WordsAndSets W' M' I)
    (hq : ∀ p, (q p).content = p.content)
    (h₀ : ∀ h, ε'.place h = none ↔ h ∈ S ∨ ε.place h = none)
    (h₁ : ∀ h ∉ S, ∀ x y, ε.place h = some x → ε'.place h = some y →
      ∀ l p, q (addLetter x l p) = addLetter y l (q p)) :
    (killEnds S).obj (ε.partModule I F) ⟶ ε'.partModule I F where
  app c := ModuleCat.ofHom (Finsupp.lmapDomain F F fun p : Part W M c.content =>
    (⟨q p.1, (hq p.1).trans p.2⟩ : Part W' M' c.content))
  naturality c d w := by
    by_cases hw : ∀ h, ε'.place h = none → w.word h = []
    · have h2 : ∀ h ∈ S, w.word h = [] := fun h hh => hw h ((h₀ h).2 (Or.inl hh))
      have h3 : ∀ h, ε.place h = none → w.word h = [] := fun h hh => hw h ((h₀ h).2 (Or.inr hh))
      rw [killEnds_obj_map w h2, partModule_map _ w h3, partModule_map _ w hw]
      refine ModuleCat.hom_ext ((Finsupp.lmapDomain_comp _ _ _ _).symm.trans
        ((congrArg (Finsupp.lmapDomain F F) (funext fun p => Subtype.ext ?_)).trans
          (Finsupp.lmapDomain_comp _ _ _ _)))
      refine ε.map_act (fun h p => ?_) p.1
      by_cases hS : h ∈ S
      · rw [h2 h hS]; rfl
      rcases h4 : ε.place h with _ | x
      · rw [h3 h h4]; rfl
      rcases h5 : ε'.place h with _ | y
      · rw [hw h h5]; rfl
      exact map_addLetters (h₁ h hS x y h4 h5) _ _
    · have h1 : ((killEnds S).obj (ε.partModule I F)).map w = 0 := by
        by_cases h2 : ∀ h ∈ S, w.word h = []
        · refine (killEnds_obj_map w h2).trans (partModule_map_eq_zero _ w fun h3 => ?_)
          exact hw fun h hh => ((h₀ h).1 hh).elim (h2 h) (h3 h)
        · exact killEnds_obj_map_eq_zero w h2
      exact (congrArg (· ≫ _) h1).trans (Limits.zero_comp.trans (Limits.comp_zero.symm.trans
        (congrArg (_ ≫ ·) (partModule_map_eq_zero ε' w hw)).symm))

end Hom

/-! ### The action of a letter -/

section Shift

variable (c F)

/-- The map of the shift to the free module on the pairs of a letter and a tuple. -/
def shiftToFinsupp : ShiftModule (ε.partModule I F) c →ₗ[F] (ShiftPart W M c.content →₀ F) :=
  DirectSum.toModule F _ _ fun i : LetterIndex c => Finsupp.lmapDomain F F
    fun p : Part W M i.rest.content => (⟨i.letter, p.1, by rw [p.2, i.cons_eq]⟩ :
      ShiftPart W M c.content)

/-- The map from the free module on the pairs of a letter and a tuple to the shift. -/
def shiftOfFinsupp : (ShiftPart W M c.content →₀ F) →ₗ[F] ShiftModule (ε.partModule I F) c :=
  Finsupp.lsum F fun z : ShiftPart W M c.content =>
    LinearMap.comp (M₂ := Part W M z.2.1.content →₀ F)
      (shiftIncl (ε.partModule I F) (⟨z.1, ⟨z.2.1.content⟩, z.2.2⟩ : LetterIndex c))
      (Finsupp.lsingle ⟨z.2.1, rfl⟩)

variable {c F}

theorem shiftToFinsupp_incl_single (i : LetterIndex c) (p : Part W M i.rest.content) (r : F) :
    ε.shiftToFinsupp c F (shiftIncl (ε.partModule I F) i
      (Finsupp.single p r : Part W M i.rest.content →₀ F)) =
        Finsupp.single (⟨i.letter, p.1, by rw [p.2, i.cons_eq]⟩ : ShiftPart W M c.content) r :=
  (DirectSum.toModule_lof _ _ _).trans Finsupp.mapDomain_single

theorem shiftOfFinsupp_single (z : ShiftPart W M c.content) (r : F) :
    ε.shiftOfFinsupp c F (Finsupp.single z r) =
      shiftIncl (ε.partModule I F) (⟨z.1, ⟨z.2.1.content⟩, z.2.2⟩ : LetterIndex c)
        (Finsupp.single ⟨z.2.1, rfl⟩ r : Part W M z.2.1.content →₀ F) :=
  Finsupp.lsum_single _ _ _ _

variable (c F)

/-- **The basis of the shift**: the pairs of a letter and a tuple with total content `c`. -/
def shiftEquiv :
    ShiftModule (ε.partModule I F) c ≃ₗ[F] (ShiftPart W M c.content →₀ F) := by
  refine LinearEquiv.ofLinearMap (ε.shiftToFinsupp c F) (ε.shiftOfFinsupp c F) ?_ ?_
  · refine Finsupp.lhom_ext fun z r => ?_
    exact (congrArg (ε.shiftToFinsupp c F) (ε.shiftOfFinsupp_single z r)).trans
      (ε.shiftToFinsupp_incl_single _ _ r)
  · refine DirectSum.linearMap_ext F fun i => Finsupp.lhom_ext fun p r => ?_
    refine (congrArg (ε.shiftOfFinsupp c F) (ε.shiftToFinsupp_incl_single i p r)).trans
      ((ε.shiftOfFinsupp_single _ r).trans ?_)
    obtain ⟨l, ⟨s⟩, hi⟩ := i
    obtain ⟨p, hp⟩ := p
    obtain rfl : p.content = s := hp
    rfl

variable {c F}

theorem shiftEquiv_incl_single (i : LetterIndex c) (p : Part W M i.rest.content) (r : F) :
    ε.shiftEquiv c F (shiftIncl (ε.partModule I F) i
      (Finsupp.single p r : Part W M i.rest.content →₀ F)) =
        Finsupp.single (⟨i.letter, p.1, by rw [p.2, i.cons_eq]⟩ : ShiftPart W M c.content) r :=
  ε.shiftToFinsupp_incl_single i p r

/-- **The action of a letter** at an end with a component: a pair of a letter and a tuple is sent to
the tuple with the letter added at this end. -/
theorem actionMap_apply {h : X} {x : ComponentEnd W M} (hx : ε.place h = some x)
    (y : ShiftModule (ε.partModule I F) c) : actionMap (ε.partModule I F) h c y =
      Finsupp.lmapDomain F F (letter x) (ε.shiftEquiv c F y) := by
  suffices h1 : (actionMap (ε.partModule I F) h c).hom =
      (Finsupp.lmapDomain F F (letter x)).comp (ε.shiftEquiv c F).toLinearMap from
    LinearMap.congr_fun h1 y
  refine DirectSum.linearMap_ext F fun i => Finsupp.lhom_ext fun p r => ?_
  have h2 : ∀ h', ε.place h' = none → (i.hom h).word h' = [] := fun h' hh => by
    rw [LetterIndex.hom_word, ite_eq_right]
    rintro rfl
    rw [hx] at hh
    cases hh
  refine (actionMap_incl h i _).trans ((ε.partModule_map_single _ h2 p r).trans ?_)
  refine Eq.trans ?_ (congrArg (Finsupp.lmapDomain F F (letter x))
    (ε.shiftEquiv_incl_single i p r)).symm
  refine Eq.trans ?_ Finsupp.mapDomain_single.symm
  refine congrArg (Finsupp.single · r) (Subtype.ext ?_)
  refine (congrFun (ε.act_eq_addLetters h fun h' hh => ?_) p.1).trans ?_
  · rw [LetterIndex.hom_word, ite_eq_right hh]
  · rw [LetterIndex.hom_word, ite_eq_left rfl, hx]
    rfl

/-- The difference of the actions at two ends with components. -/
theorem actionMap_sub_actionMap {h h' : X} {x x' : ComponentEnd W M} (hx : ε.place h = some x)
    (hx' : ε.place h' = some x') (y : ShiftModule (ε.partModule I F) c) :
    actionMap (ε.partModule I F) h c y - actionMap (ε.partModule I F) h' c y =
      letterSub F c.content x x' (ε.shiftEquiv c F y) := by
  rw [ε.actionMap_apply hx, ε.actionMap_apply hx']
  rfl

end Shift

end EndPlacement

end TopComb.GraphAsymptotics
