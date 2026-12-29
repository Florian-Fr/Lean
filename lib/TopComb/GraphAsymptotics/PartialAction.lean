module

public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.Algebra.Homology.Functor
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TopComb.GraphAsymptotics.LetterModule
public import TopComb.GraphAsymptotics.NaturalCone

/-!
# Letter modules from partially defined actions

Let `S` be a set of ends. A family of chain complexes `C(c)`, indexed by the contents `c`, on which
only the letters at the ends outside of `S` act is a functor on the subcategory `LiveContent S` of
the words that are empty at the ends in `S`. If the other words act as zero, then `C` becomes a
chain complex of letter modules. This module has the properties of this extension by zero.

## Main definitions

* `TopComb.GraphAsymptotics.LiveContent S`: the category of contents and words that are empty on
  `S`.
* `TopComb.GraphAsymptotics.extendZero S`: the extension by zero.
* `TopComb.GraphAsymptotics.killExtendIso`: killing the letters at the ends in `T` commutes with the
  extension by zero.

## Main results

* `TopComb.GraphAsymptotics.extendZero_shortExact`: the extension by zero is exact.
* `TopComb.GraphAsymptotics.quasiIso_extendZero_map`: it preserves the morphisms that are
  quasi-isomorphisms for every content.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex
open scoped Classical

universe u

namespace TopComb.GraphAsymptotics

variable {X : Type u} [Fintype X] {I : Type} {F : Type u} [Field F]

/-- The words that are empty at the ends in `S`. -/
def liveWords (S : Set X) : MorphismProperty (LetterContent X I) :=
  fun _ _ w => ∀ h ∈ S, w.word h = []

instance (S : Set X) : (liveWords (I := I) S).IsMultiplicative where
  id_mem _ _ _ := rfl
  comp_mem w w' hw hw' h hh := by
    rw [LetterContent.comp_word, hw h hh, hw' h hh, List.append_nil]

/-- **The contents and the words that are empty at the ends in `S`.** -/
abbrev LiveContent (S : Set X) (I : Type) := WideSubcategory (liveWords (I := I) S)

/-- A word that is empty at the ends in `S`, as a morphism. -/
abbrev liveHom {S : Set X} {c d : LetterContent X I} (w : c ⟶ d) (hw : ∀ h ∈ S, w.word h = []) :
    (⟨c⟩ : LiveContent S I) ⟶ ⟨d⟩ := ⟨w, hw⟩

/-- Fewer words are empty on a larger set of ends. -/
def liveRestrict {S S' : Set X} (h : S ⊆ S') : LiveContent S' I ⥤ LiveContent S I where
  obj c := ⟨c.obj⟩
  map w := ⟨w.hom, fun x hx => w.property x (h hx)⟩

section Defs

variable (S : Set X) (G : LiveContent S I ⥤ ChainComplex (ModuleCat.{u} F) ℕ)

/-- The extension by zero in one degree. -/
def extendZeroX (n : ℕ) : LetterModule X I F where
  obj c := (G.obj ⟨c⟩).X n
  map w := if hw : ∀ h ∈ S, w.word h = [] then (G.map (liveHom w hw)).f n else 0
  map_id c := by
    refine (dite_eq_left (show ∀ h ∈ S, (𝟙 c : c ⟶ c).word h = [] from fun _ _ => rfl)).trans ?_
    exact congrArg (fun φ : G.obj ⟨c⟩ ⟶ G.obj ⟨c⟩ => φ.f n) (G.map_id ⟨c⟩)
  map_comp w w' := by
    by_cases h1 : ∀ h ∈ S, w.word h = [] <;> by_cases h2 : ∀ h ∈ S, w'.word h = []
    · rw [dite_eq_left h1, dite_eq_left h2,
        dite_eq_left (show ∀ h ∈ S, (w ≫ w').word h = [] from (liveWords S).comp_mem w w' h1 h2)]
      exact congrArg (fun φ => φ.f n) (G.map_comp (liveHom w h1) (liveHom w' h2))
    all_goals
      rw [dite_eq_right (show ¬ ∀ h ∈ S, (w ≫ w').word h = [] from fun h3 => by
        simp only [LetterContent.comp_word, List.append_eq_nil_iff] at h3
        first | exact h1 fun h hh => (h3 h hh).2 | exact h2 fun h hh => (h3 h hh).1)]
      simp [h1, h2]

variable {S G} {c d : LetterContent X I} {n : ℕ}

theorem extendZeroX_map (w : c ⟶ d) (hw : ∀ h ∈ S, w.word h = []) :
    (extendZeroX S G n).map w = (G.map (liveHom w hw)).f n := dite_eq_left hw

theorem extendZeroX_map_eq_zero (w : c ⟶ d) (hw : ¬∀ h ∈ S, w.word h = []) :
    (extendZeroX S G n).map w = 0 := dite_eq_right hw

/-- Families of linear maps that commute with the words that are empty at the ends in `S` are
morphisms of the extensions by zero. -/
def extendZeroHom (S : Set X) {M N : LetterModule X I F} (f : ∀ c, M.obj c ⟶ N.obj c)
    (hf : ∀ {c d : LetterContent X I} (w : c ⟶ d), (∀ h ∈ S, w.word h = []) →
      M.map w ≫ f d = f c ≫ N.map w)
    (hM : ∀ {c d : LetterContent X I} (w : c ⟶ d), (¬∀ h ∈ S, w.word h = []) → M.map w = 0)
    (hN : ∀ {c d : LetterContent X I} (w : c ⟶ d), (¬∀ h ∈ S, w.word h = []) → N.map w = 0) :
    M ⟶ N where
  app := f
  naturality c d w := by
    by_cases hw : ∀ h ∈ S, w.word h = []
    · exact hf w hw
    · rw [hM w hw, hN w hw, zero_comp, comp_zero]

end Defs

/-- **The extension by zero**: a chain complex of letter modules, on which the words that are not
empty at the ends in `S` act as zero. -/
def extendZero (S : Set X) :
    (LiveContent S I ⥤ ChainComplex (ModuleCat.{u} F) ℕ) ⥤ ChainComplex (LetterModule X I F) ℕ where
  obj G :=
    { X := extendZeroX S G
      d := fun i j => extendZeroHom S (fun c => (G.obj ⟨c⟩).d i j) (fun w hw => by
        rw [extendZeroX_map w hw, extendZeroX_map w hw]
        exact (G.map (liveHom w hw)).comm i j) extendZeroX_map_eq_zero extendZeroX_map_eq_zero
      shape := fun i j h => by ext c : 2; exact (G.obj ⟨c⟩).shape i j h
      d_comp_d' := fun i j k _ _ => by ext c : 2; exact (G.obj ⟨c⟩).d_comp_d i j k }
  map {G G'} f :=
    { f := fun n => extendZeroHom S (fun c => (f.app ⟨c⟩).f n) (fun w hw => by
        rw [extendZeroX_map w hw, extendZeroX_map w hw]
        exact congrArg (fun φ => φ.f n) (f.naturality (liveHom w hw)))
          extendZeroX_map_eq_zero extendZeroX_map_eq_zero
      comm' := fun i j _ => by ext c : 2; exact (f.app ⟨c⟩).comm i j }
  map_id G := rfl
  map_comp f g := rfl

section Properties

variable {S : Set X} {G G' : LiveContent S I ⥤ ChainComplex (ModuleCat.{u} F) ℕ}

@[simp] theorem extendZero_map_f_app (f : G ⟶ G') (n : ℕ) (c : LetterContent X I) :
    (((extendZero S).map f).f n).app c = (f.app ⟨c⟩).f n := rfl

instance : (extendZero (I := I) (F := F) S).Additive where
  map_add := rfl

/-- **The extension by zero is exact.** -/
theorem extendZero_shortExact
    {T : ShortComplex (LiveContent S I ⥤ ChainComplex (ModuleCat.{u} F) ℕ)}
    (hT : T.ShortExact) : (T.map (extendZero S)).ShortExact := by
  refine shortExact_of_degreewise_shortExact _ fun n =>
    ShortComplex.shortExact_of_forall_evaluation _ fun c => ?_
  have h1 : (T.map ((evaluation _ _).obj ⟨c⟩)).ShortExact := hT.map_of_exact _
  exact (shortExact_iff_degreewise_shortExact _).1 h1 n

/-- The extension by zero of a morphism that is a quasi-isomorphism for every content. -/
theorem quasiIso_extendZero_map (f : G ⟶ G') (hf : ∀ c, QuasiIso (f.app c)) :
    QuasiIso ((extendZero S).map f) :=
  (quasiIso_iff_evaluation _).2 fun c => hf ⟨c⟩

/-- **Killing the ends in `T`** after the extension by zero for `S` is the extension by zero for
`T ∪ S`. -/
def killExtendIso (T : Set X) (G : LiveContent S I ⥤ ChainComplex (ModuleCat.{u} F) ℕ) :
    ((killEnds T).mapHomologicalComplex _).obj ((extendZero S).obj G) ≅
      (extendZero (T ∪ S)).obj (liveRestrict Set.subset_union_right ⋙ G) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => NatIso.ofComponents (fun c => Iso.refl _)
    fun {c d} w => by
      have h0 := extendZeroX_map (S := T ∪ S) (G := liveRestrict Set.subset_union_right ⋙ G)
        (n := n) w
      have h0' := extendZeroX_map_eq_zero (S := T ∪ S)
        (G := liveRestrict Set.subset_union_right ⋙ G) (n := n) w
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      by_cases h1 : ∀ h ∈ T, w.word h = []
      · refine (killEnds_obj_map w h1).trans ?_
        by_cases h2 : ∀ h ∈ S, w.word h = []
        · exact (extendZeroX_map w h2).trans
            (h0 fun h hh => hh.elim (h1 h) (h2 h)).symm
        · exact (extendZeroX_map_eq_zero w h2).trans
            (h0' fun h => h2 fun k hk => h k (Or.inr hk)).symm
      · exact (killEnds_obj_map_eq_zero w h1).trans
          (h0' fun h => h1 fun k hk => h k (Or.inl hk)).symm)
    fun i j _ => by ext c : 2; exact (Category.id_comp _).trans (Category.comp_id _).symm

@[simp] theorem killExtendIso_hom_f_app (T : Set X)
    (G : LiveContent S I ⥤ ChainComplex (ModuleCat.{u} F) ℕ) (n : ℕ) (c : LetterContent X I) :
    ((killExtendIso T G).hom.f n).app c = 𝟙 _ := rfl

end Properties

end TopComb.GraphAsymptotics
