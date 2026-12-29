module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory

/-!
# Families of vector spaces with letter actions

Let `X` be a finite set, whose elements are called *ends*, let `I` be a set of labels, and let `F`
be a field. A *letter module* is a family of vector spaces `M(c)`, indexed by the multisets `c` of
labels, with a linear map `M(c) → M(l + c)` for every label `l` and every end `h`, such that the
maps for different ends commute. The examples are the spaces with a basis of tuples of words in
which every letter occurs with a given multiplicity: the ends are the two ends of every word, and
the maps add a letter at an end of a word.

The letter modules are the functors from a category `LetterContent X I` to the category of vector
spaces. The objects of this category are the multisets of labels, and a morphism from `c` to `d` is
a family of words `w_h`, for `h ∈ X`, with letters in `d - c`. In this way kernels, cokernels,
homology and exact sequences of letter modules are those of an abelian category, and they are
computed for every content separately.

## Main definitions

* `TopComb.GraphAsymptotics.LetterContent`, `TopComb.GraphAsymptotics.LetterModule`.
* `TopComb.GraphAsymptotics.killEnds S`: the letter module with the same spaces in which the letters
  at the ends in `S` act as zero. In this way all letter modules have the same set of ends.
* `TopComb.GraphAsymptotics.letterShift`: the shift `M(1)(c) = ⨁_{l ∈ c} M(c - l)`.
* `TopComb.GraphAsymptotics.letterPow K`: the power `M ^ K`.
* `TopComb.GraphAsymptotics.letterAction`: the action of the letters at an end `h ∈ S` as a natural
  transformation `M(1) → M`, after the ends in `S` are killed.

* `TopComb.GraphAsymptotics.finrank_letterShift`: the dimensions of the shift.

The functors `killEnds`, `letterShift` and `letterPow` are exact.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 2.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped Classical DirectSum

universe u

namespace TopComb.GraphAsymptotics

variable {X : Type u} {I : Type} [Fintype X]

/-! ### The category of contents -/

/-- The objects of the category of contents: the multisets of labels in `I`. The set `X` of ends is
a parameter of the category. -/
@[ext] structure LetterContent (X : Type u) (I : Type) where
  /-- The multiset of labels. -/
  content : Multiset I

/-- The morphisms of the category of contents: a word for every end, such that `d` is the sum of `c`
and of the letters of the words. -/
@[ext] structure LetterHom (c d : LetterContent X I) where
  /-- The words. -/
  word : X → List I
  sum_word : ∑ h, (word h : Multiset I) + c.content = d.content

instance : Category (LetterContent X I) where
  Hom := LetterHom
  id c := ⟨fun _ => [], by simp⟩
  comp w w' := ⟨fun h => w'.word h ++ w.word h, by
    refine Eq.trans ?_ w'.sum_word
    rw [← w.sum_word, ← add_assoc, ← Finset.sum_add_distrib]
    simp⟩
  id_comp w := LetterHom.ext (funext fun h => List.append_nil _)
  comp_id w := LetterHom.ext (funext fun h => List.nil_append _)
  assoc w w' w'' := LetterHom.ext (funext fun h => (List.append_assoc _ _ _).symm)

variable {c d e : LetterContent X I}

theorem LetterContent.hom_ext {w w' : c ⟶ d} (h : ∀ x, w.word x = w'.word x) : w = w' :=
  LetterHom.ext (funext h)

@[simp] theorem LetterContent.id_word (x : X) : (𝟙 c : c ⟶ c).word x = [] := rfl

@[simp] theorem LetterContent.comp_word (w : c ⟶ d) (w' : d ⟶ e) (x : X) :
    (w ≫ w').word x = w'.word x ++ w.word x := rfl

/-- **Letter modules**: the functors from the category of contents to vector spaces. -/
abbrev LetterModule (X : Type u) [Fintype X] (I : Type) (F : Type u) [Field F] :=
  LetterContent X I ⥤ ModuleCat.{u} F

variable {F : Type u} [Field F]

/-- An additive endofunctor of the category of letter modules is exact if it is exact for every
content. -/
theorem exact_of_forall {G : LetterModule X I F ⥤ LetterModule X I F} [G.Additive]
    (h : ∀ S : ShortComplex (LetterModule X I F), (∀ c, Function.Exact (S.f.app c) (S.g.app c)) →
      ∀ c, Function.Exact ((G.map S.f).app c) ((G.map S.g).app c)) :
    PreservesFiniteLimits G ∧ PreservesFiniteColimits G := by
  refine ((Functor.exact_tfae G).out 2 4).1 fun S hS => ?_
  rw [ShortComplex.exact_iff_evaluation] at hS ⊢
  intro c
  refine (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 (h S (fun c => ?_) c)
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hS c)

/-! ### Killing the action at some ends -/

/-- **The letters at the ends in `S` act as zero**; the vector spaces and the actions at the other
ends are not changed. -/
def killEnds (S : Set X) : LetterModule X I F ⥤ LetterModule X I F where
  obj M :=
    { obj := M.obj
      map := fun w => if ∀ h ∈ S, w.word h = [] then M.map w else 0
      map_id := fun c => by simp
      map_comp := fun w w' => by
        by_cases h1 : ∀ h ∈ S, w.word h = [] <;> by_cases h2 : ∀ h ∈ S, w'.word h = []
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left, M.map_comp]
          exact fun h hh => by simp [h1 h hh, h2 h hh]
        all_goals
          rw [ite_eq_right (show ¬ ∀ h ∈ S, (w ≫ w').word h = [] from fun h3 => by
            simp only [LetterContent.comp_word, List.append_eq_nil_iff] at h3
            first | exact h1 fun h hh => (h3 h hh).2 | exact h2 fun h hh => (h3 h hh).1)]
          simp [h1, h2] }
  map f :=
    { app := f.app
      naturality := fun c d w => by
        dsimp only
        split_ifs
        · exact f.naturality w
        · simp }
  map_id M := by ext; rfl
  map_comp f g := by ext; rfl

section Kill

variable {S : Set X} {M N : LetterModule X I F}

@[simp] theorem killEnds_obj_obj : ((killEnds S).obj M).obj c = M.obj c := rfl

@[simp] theorem killEnds_map_app (f : M ⟶ N) : ((killEnds S).map f).app c = f.app c := rfl

theorem killEnds_obj_map (w : c ⟶ d) (hw : ∀ h ∈ S, w.word h = []) :
    ((killEnds S).obj M).map w = M.map w := ite_eq_left hw

theorem killEnds_obj_map_eq_zero (w : c ⟶ d) (hw : ¬∀ h ∈ S, w.word h = []) :
    ((killEnds S).obj M).map w = 0 := ite_eq_right hw

instance : (killEnds (I := I) (F := F) S).Additive where
  map_add := by intros; ext; rfl

instance [∀ c, FiniteDimensional F (M.obj c)] : FiniteDimensional F (((killEnds S).obj M).obj c) :=
  inferInstanceAs (FiniteDimensional F (M.obj c))

private theorem killEnds_exact :
    PreservesFiniteLimits (killEnds (I := I) (F := F) S) ∧
      PreservesFiniteColimits (killEnds (I := I) (F := F) S) :=
  exact_of_forall fun _ h => h

instance : PreservesFiniteLimits (killEnds (I := I) (F := F) S) := killEnds_exact.1

instance : PreservesFiniteColimits (killEnds (I := I) (F := F) S) := killEnds_exact.2

end Kill

/-! ### Powers -/

/-- **The power** `M ^ K` of a letter module. -/
def letterPow (K : Type u) : LetterModule X I F ⥤ LetterModule X I F where
  obj M :=
    { obj := fun c => ModuleCat.of F (K → M.obj c)
      map := fun w => ModuleCat.ofHom ((M.map w).hom.compLeft K) }
  map f :=
    { app := fun c => ModuleCat.ofHom ((f.app c).hom.compLeft K)
      naturality := fun c d w => by
        ext x k
        exact ConcreteCategory.congr_hom (f.naturality w) (x k) }

section Pow

variable {K : Type u} {M N : LetterModule X I F}

@[simp] theorem letterPow_obj_map_apply (w : c ⟶ d) (x : K → M.obj c) (k : K) :
    (((letterPow K).obj M).map w x : K → M.obj d) k = M.map w (x k) := rfl

@[simp] theorem letterPow_map_app_apply (f : M ⟶ N) (x : K → M.obj c) (k : K) :
    (((letterPow K).map f).app c x : K → N.obj c) k = f.app c (x k) := rfl

instance : (letterPow (X := X) (I := I) (F := F) K).Additive where
  map_add := by intros; ext; rfl

/-- The projection `M ^ K ⟶ M` to a factor. -/
def letterPowProj (k : K) : letterPow (X := X) (I := I) (F := F) K ⟶ 𝟭 _ where
  app M := { app := fun c => ModuleCat.ofHom (LinearMap.proj k) }

theorem letterPowProj_app_app_apply (k : K) (x : K → M.obj c) :
    ((letterPowProj k).app M).app c x = x k := rfl

theorem finrank_letterPow [Fintype K] [∀ c, FiniteDimensional F (M.obj c)] :
    Module.finrank F (((letterPow K).obj M).obj c) = Fintype.card K * Module.finrank F (M.obj c) :=
  (Module.finrank_pi_fintype F).trans (by simp)

instance [Finite K] [∀ c, FiniteDimensional F (M.obj c)] :
    FiniteDimensional F (((letterPow K).obj M).obj c) :=
  inferInstanceAs (FiniteDimensional F (K → M.obj c))

private theorem letterPow_exact :
    PreservesFiniteLimits (letterPow (X := X) (I := I) (F := F) K) ∧
      PreservesFiniteColimits (letterPow (X := X) (I := I) (F := F) K) :=
  exact_of_forall fun S h c x => by
    constructor
    · intro hx
      choose y hy using fun k => (h c (x k)).1 (congrFun hx k)
      exact ⟨y, funext hy⟩
    · rintro ⟨y, rfl⟩
      exact funext fun k => (h c _).2 ⟨y k, rfl⟩

instance : PreservesFiniteLimits (letterPow (X := X) (I := I) (F := F) K) := letterPow_exact.1

instance : PreservesFiniteColimits (letterPow (X := X) (I := I) (F := F) K) := letterPow_exact.2

end Pow

/-! ### The shift -/

/-- The ways to split off one letter from a content. -/
@[ext] structure LetterIndex (c : LetterContent X I) : Type where
  /-- The letter. -/
  letter : I
  /-- The remaining content. -/
  rest : LetterContent X I
  cons_eq : letter ::ₘ rest.content = c.content

namespace LetterIndex

/-- If letters are added to a content, then the splitting off of a letter is kept. -/
def push (w : c ⟶ d) (i : LetterIndex c) : LetterIndex d :=
  ⟨i.letter, ⟨∑ h, (w.word h : Multiset I) + i.rest.content⟩, by
    rw [← w.sum_word, ← i.cons_eq, Multiset.add_cons]⟩

/-- The same words as a morphism between the remaining contents. -/
def pushHom (w : c ⟶ d) (i : LetterIndex c) : i.rest ⟶ (i.push w).rest := ⟨w.word, rfl⟩

@[simp] theorem push_letter (w : c ⟶ d) (i : LetterIndex c) : (i.push w).letter = i.letter := rfl

@[simp] theorem pushHom_word (w : c ⟶ d) (i : LetterIndex c) : (i.pushHom w).word = w.word := rfl

/-- The letter is added back at the end `h`. -/
def hom (h : X) (i : LetterIndex c) : i.rest ⟶ c :=
  ⟨fun x => if x = h then [i.letter] else [], by
    rw [← i.cons_eq, Finset.sum_eq_single h] <;> simp +contextual⟩

theorem hom_word (h : X) (i : LetterIndex c) (x : X) :
    (i.hom h).word x = if x = h then [i.letter] else [] := rfl

/-- The addition of the letter at `h` commutes with words that are empty at `h`. -/
theorem hom_comp (h : X) (i : LetterIndex c) (w : c ⟶ d) (hw : w.word h = []) :
    i.hom h ≫ w = i.pushHom w ≫ (i.push w).hom h := by
  refine LetterContent.hom_ext fun x => ?_
  by_cases hx : x = h
  · subst hx
    simp [hom_word, hw]
  · simp [hom_word, hx]

/-- The ways to split off one letter correspond to the different letters of the content. -/
def equivMem [DecidableEq I] (c : LetterContent X I) : LetterIndex c ≃ c.content.toFinset where
  toFun i := ⟨i.letter, Multiset.mem_toFinset.2 (i.cons_eq ▸ Multiset.mem_cons_self _ _)⟩
  invFun l := ⟨l, ⟨c.content.erase l⟩, Multiset.cons_erase (Multiset.mem_toFinset.1 l.2)⟩
  left_inv i := LetterIndex.ext rfl (LetterContent.ext (by
    simp only [← i.cons_eq, Multiset.erase_cons_head]))
  right_inv l := rfl

instance : Finite (LetterIndex c) := Finite.of_equiv _ (equivMem c).symm

instance : Fintype (LetterIndex c) := Fintype.ofFinite _

end LetterIndex

section Shift

variable (M : LetterModule X I F)

/-- The space `⨁_{l ∈ c} M(c - l)`. -/
abbrev ShiftModule (c : LetterContent X I) : Type u := ⨁ i : LetterIndex c, M.obj i.rest

/-- The inclusion of a summand of the shift. -/
abbrev shiftIncl (i : LetterIndex c) : M.obj i.rest →ₗ[F] ShiftModule M c :=
  DirectSum.lof F (LetterIndex c) (fun i => M.obj i.rest) i

/-- The projection to a summand of the shift. -/
abbrev shiftProj (i : LetterIndex c) : ShiftModule M c →ₗ[F] M.obj i.rest :=
  DirectSum.component F (LetterIndex c) (fun i => M.obj i.rest) i

/-- Two morphisms with the same words lead to the same elements of the shift. -/
theorem shiftIncl_map_eq {i j : LetterIndex d} (f : c ⟶ i.rest) (g : c ⟶ j.rest)
    (hl : i.letter = j.letter) (hw : f.word = g.word) (x : M.obj c) :
    shiftIncl M i (M.map f x) = shiftIncl M j (M.map g x) := by
  obtain ⟨l, i, hi⟩ := i
  obtain ⟨l', j, hj⟩ := j
  obtain rfl : l = l' := hl
  obtain rfl : i = j := LetterContent.ext (f.sum_word.symm.trans (hw ▸ g.sum_word))
  obtain rfl : f = g := LetterHom.ext hw
  rfl

variable {M}

theorem shift_hom_ext {N : ModuleCat F} {f g : ModuleCat.of F (ShiftModule M c) ⟶ N}
    (h : ∀ i x, f (shiftIncl M i x) = g (shiftIncl M i x)) : f = g :=
  ModuleCat.hom_ext (DirectSum.linearMap_ext F fun i => LinearMap.ext fun x => h i x)

variable (M)

/-- The action of a morphism of contents on the shift. -/
def shiftMap (w : c ⟶ d) :
    ModuleCat.of F (ShiftModule M c) ⟶ ModuleCat.of F (ShiftModule M d) :=
  ModuleCat.ofHom (DirectSum.toModule F _ _ fun i =>
    (shiftIncl M (i.push w)).comp (M.map (i.pushHom w)).hom)

@[simp] theorem shiftMap_incl (w : c ⟶ d) (i : LetterIndex c) (x : M.obj i.rest) :
    shiftMap M w (shiftIncl M i x) = shiftIncl M (i.push w) (M.map (i.pushHom w) x) :=
  DirectSum.toModule_lof _ _ _

/-- **The shift** `M(1)(c) = ⨁_{l ∈ c} M(c - l)` of a letter module. -/
def letterShift : LetterModule X I F ⥤ LetterModule X I F where
  obj M :=
    { obj := fun c => ModuleCat.of F (ShiftModule M c)
      map := fun w => shiftMap M w
      map_id := fun c => shift_hom_ext fun i x => by
        rw [shiftMap_incl]
        refine (shiftIncl_map_eq M (i := i.push (𝟙 c)) (j := i) _ (𝟙 _) rfl rfl x).trans ?_
        simp
      map_comp := fun w w' => shift_hom_ext fun i x => by
        rw [shiftMap_incl, ConcreteCategory.comp_apply, shiftMap_incl, shiftMap_incl,
          ← ConcreteCategory.comp_apply, ← M.map_comp]
        exact shiftIncl_map_eq M (i := i.push (w ≫ w')) (j := (i.push w).push w') _ _ rfl rfl x }
  map {M N} f :=
    { app := fun c => ModuleCat.ofHom (DirectSum.lmap fun i : LetterIndex c => (f.app i.rest).hom)
      naturality := fun c d w => shift_hom_ext fun i x => by
        have h1 := ConcreteCategory.congr_hom (f.naturality (i.pushHom w)) x
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, shiftMap_incl]
        refine (DirectSum.lmap_lof _ _ _).trans ?_
        refine Eq.trans ?_ (congrArg (shiftMap N w) (DirectSum.lmap_lof _ _ _).symm)
        exact (congrArg (shiftIncl N (i.push w)) h1).trans (shiftMap_incl N w i _).symm }
  map_id M := by
    ext c : 2
    exact shift_hom_ext fun i x => DirectSum.lmap_lof _ _ _
  map_comp f g := by
    ext c : 2
    exact ModuleCat.hom_ext (LinearMap.ext fun x => DFinsupp.ext fun i => rfl)

variable {M} {N : LetterModule X I F}

theorem letterShift_obj_map_incl (w : c ⟶ d) (i : LetterIndex c) (x : M.obj i.rest) :
    (letterShift.obj M).map w (shiftIncl M i x) = shiftIncl M (i.push w) (M.map (i.pushHom w) x) :=
  shiftMap_incl M w i x

theorem letterShift_map_app_incl (f : M ⟶ N) (i : LetterIndex c) (x : M.obj i.rest) :
    (letterShift.map f).app c (shiftIncl M i x) = shiftIncl N i (f.app i.rest x) :=
  DirectSum.lmap_lof _ _ _

theorem shiftProj_letterShift_map_app (f : M ⟶ N) (i : LetterIndex c) (x : ShiftModule M c) :
    shiftProj N i ((letterShift.map f).app c x) = f.app i.rest (shiftProj M i x) := rfl

instance : (letterShift (X := X) (I := I) (F := F)).Additive where
  map_add {M N f g} := by
    ext c : 2
    exact ModuleCat.hom_ext (LinearMap.ext fun x => DFinsupp.ext fun i => rfl)

/-- **The dimension of the shift**: the sum of the dimensions of the spaces `M(c - l)` over the
different letters `l` of `c`. -/
theorem finrank_letterShift [DecidableEq I] (M : LetterModule X I F)
    [∀ c, FiniteDimensional F (M.obj c)]
    (c : LetterContent X I) : Module.finrank F ((letterShift.obj M).obj c) =
      ∑ l ∈ c.content.toFinset, Module.finrank F (M.obj ⟨c.content.erase l⟩) := by
  refine (Module.finrank_directSum F fun i : LetterIndex c => M.obj i.rest).trans ?_
  refine Eq.trans ?_ (Finset.sum_coe_sort c.content.toFinset
    fun l => Module.finrank F (M.obj ⟨c.content.erase l⟩))
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (Equiv.sum_comp (LetterIndex.equivMem c)
    fun l => Module.finrank F (M.obj ⟨c.content.erase l⟩))
  exact congrArg (fun d : LetterContent X I => Module.finrank F (M.obj d))
    (congrArg LetterIndex.rest ((LetterIndex.equivMem c).symm_apply_apply i)).symm

instance [∀ c, FiniteDimensional F (M.obj c)] : FiniteDimensional F ((letterShift.obj M).obj c) :=
  inferInstanceAs (FiniteDimensional F (ShiftModule M c))

private theorem letterShift_exact :
    PreservesFiniteLimits (letterShift (X := X) (I := I) (F := F)) ∧
      PreservesFiniteColimits (letterShift (X := X) (I := I) (F := F)) :=
  exact_of_forall fun S h c (x : ShiftModule S.X₂ c) => by
    constructor
    · intro hx
      choose y hy using fun i : LetterIndex c => (h i.rest (shiftProj S.X₂ i x)).1
        (congrArg (shiftProj S.X₃ i) hx)
      let z : ShiftModule S.X₁ c := DFinsupp.mk (DFinsupp.support x) fun i => y i
      refine ⟨z, DFinsupp.ext fun i => ?_⟩
      refine (shiftProj_letterShift_map_app S.f i z).trans ?_
      by_cases hi : i ∈ DFinsupp.support x
      · have hz : shiftProj S.X₁ i z = y i :=
          (DirectSum.apply_eq_component F z i).symm.trans (DFinsupp.mk_of_mem hi)
        rw [hz]
        exact hy i
      · have hz : shiftProj S.X₁ i z = 0 :=
          (DirectSum.apply_eq_component F z i).symm.trans (DFinsupp.mk_of_notMem hi)
        rw [hz, map_zero]
        exact (DFinsupp.notMem_support_iff.1 hi).symm
    · rintro ⟨y, rfl⟩
      exact DFinsupp.ext fun i => (h i.rest _).2 ⟨shiftProj S.X₁ i y, rfl⟩

instance : PreservesFiniteLimits (letterShift (X := X) (I := I) (F := F)) := letterShift_exact.1

instance : PreservesFiniteColimits (letterShift (X := X) (I := I) (F := F)) := letterShift_exact.2

/-! ### The action of the letters at an end -/

/-- The map `M(1)(c) → M(c)` that adds the split off letter at the end `h`. -/
def actionMap (M : LetterModule X I F) (h : X) (c : LetterContent X I) :
    ModuleCat.of F (ShiftModule M c) ⟶ M.obj c :=
  ModuleCat.ofHom (DirectSum.toModule F _ _ fun i => (M.map (i.hom h)).hom)

@[simp] theorem actionMap_incl (h : X) (i : LetterIndex c) (x : M.obj i.rest) :
    actionMap M h c (shiftIncl M i x) = M.map (i.hom h) x := DirectSum.toModule_lof _ _ _

/-- The action at `h` commutes with the words that are empty at `h`. -/
theorem shiftMap_comp_actionMap (h : X) (w : c ⟶ d) (hw : w.word h = []) :
    shiftMap M w ≫ actionMap M h d = actionMap M h c ≫ M.map w := shift_hom_ext fun i x => by
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, shiftMap_incl, actionMap_incl,
    actionMap_incl, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← M.map_comp,
    ← M.map_comp, i.hom_comp h w hw]

theorem lmap_comp_actionMap (h : X) (f : M ⟶ N) :
    (letterShift.map f).app c ≫ actionMap N h c = actionMap M h c ≫ f.app c :=
  shift_hom_ext fun i x => by
    have h1 : actionMap N h c ((letterShift.map f).app c (shiftIncl M i x)) =
        f.app c (actionMap M h c (shiftIncl M i x)) := by
      rw [letterShift_map_app_incl, actionMap_incl, actionMap_incl]
      exact (ConcreteCategory.congr_hom (f.naturality (i.hom h)) x).symm
    exact h1

/-- **The action of the letters at the end `h`** as a natural transformation `M(1) → M`. It is a
morphism of letter modules if the letters at `h` act as zero on both sides. -/
def letterAction {S : Set X} {h : X} (hh : h ∈ S) :
    letterShift (I := I) (F := F) ⋙ killEnds S ⟶ killEnds S where
  app M :=
    { app := fun c => actionMap M h c
      naturality := fun c d w => by
        by_cases hw : ∀ h ∈ S, w.word h = []
        · exact (congrArg (· ≫ actionMap M h d) (killEnds_obj_map w hw)).trans
            ((shiftMap_comp_actionMap h w (hw h hh)).trans
              (congrArg (actionMap M h c ≫ ·) (killEnds_obj_map w hw)).symm)
        · exact (congrArg (· ≫ actionMap M h d) (killEnds_obj_map_eq_zero w hw)).trans
            (zero_comp.trans (comp_zero.symm.trans
              (congrArg (actionMap M h c ≫ ·) (killEnds_obj_map_eq_zero w hw)).symm)) }
  naturality M N f := by
    ext c : 2
    exact lmap_comp_actionMap h f

@[simp] theorem letterAction_app_app {S : Set X} {h : X} (hh : h ∈ S) :
    ((letterAction hh).app M).app c = actionMap M h c := rfl

end Shift

end TopComb.GraphAsymptotics
