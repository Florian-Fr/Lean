module

public import TopComb.GraphAsymptotics.LetterModule

/-!
# Tensor products of letter modules with sets of words

A *letter set* `Q` over a set `X` of ends is a set whose elements have a content, a multiset of
labels, and on which the letters at some of the ends act. The examples are tuples of words, tuples
of multisets, and single letters. The vector spaces with basis the elements of `Q` of a given
content form a family `F[Q]`. For a letter module `D` the tensor product
`(D ⊗ F[Q])(c) = ⨁_{q ∈ Q} D(c - q)`
is a letter module: the letters at the ends of `Q` act on `Q`, and the letters at the other ends act
on `D`. In this way tensor products with families that have a basis stay in the category of letter
modules, and no tensor product of vector spaces is needed.

## Main definitions

* `TopComb.GraphAsymptotics.LetterSet`: sets with contents and with an action of the letters.
* `TopComb.GraphAsymptotics.LetterSet.tensor Q`: the functor `D ↦ D ⊗ F[Q]`. It is exact.
* `TopComb.GraphAsymptotics.LetterSet.tensorMap`: the natural transformation for a map of letter
  sets.
* `TopComb.GraphAsymptotics.LetterSet.tensorTensorIso`: `(D ⊗ F[Q']) ⊗ F[Q] ≅ D ⊗ F[Q × Q']`.
* `TopComb.GraphAsymptotics.LetterSet.tensorSwap`: two tensor products commute.

## Main results

* `TopComb.GraphAsymptotics.LetterSet.finrank_tensor`: the dimension formula.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Sections 2 and 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped Classical DirectSum

universe u

namespace TopComb.GraphAsymptotics

variable {X : Type u} {I : Type} [Fintype X]

/-- The family of words in which the words at the ends in `Z` are replaced by the empty word. -/
def offWord (Z : Set X) (w : X → List I) (x : X) : List I := if x ∈ Z then [] else w x

section OffWord

variable {Z : Set X} {w : X → List I} {x : X}

omit [Fintype X]

theorem offWord_of_mem (h : x ∈ Z) : offWord Z w x = [] := ite_eq_left h

theorem offWord_of_notMem (h : x ∉ Z) : offWord Z w x = w x := ite_eq_right h

@[simp] theorem offWord_nil : offWord Z (fun _ => ([] : List I)) = fun _ => [] :=
  funext fun _ => ite_self _

theorem offWord_append (w w' : X → List I) :
    offWord Z (fun x => w' x ++ w x) = fun x => offWord Z w' x ++ offWord Z w x :=
  funext fun x => by by_cases h : x ∈ Z <;> simp [offWord, h]

theorem sum_offWord [Fintype X] (Z : Set X) (w : X → List I) :
    ∑ x, (offWord Zᶜ w x : Multiset I) + ∑ x, (offWord Z w x : Multiset I) =
      ∑ x, (w x : Multiset I) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ Z <;> simp [offWord, h]

end OffWord

/-- **Letter sets**: a set whose elements have a content, with an action of the letters at the ends
in the set `ends`. The words at the other ends do not act. -/
structure LetterSet (X : Type u) (I : Type) [Fintype X] where
  /-- The elements. -/
  carrier : Type u
  /-- The ends at which letters are added. -/
  ends : Set X
  /-- The content of an element. -/
  content : carrier → Multiset I
  /-- The action of a family of words. -/
  act : (X → List I) → carrier → carrier
  content_act : ∀ w q, content (act w q) = ∑ x, (offWord endsᶜ w x : Multiset I) + content q
  act_congr : ∀ {w w'} q, (∀ x ∈ ends, w x = w' x) → act w q = act w' q
  act_nil : ∀ q, act (fun _ => []) q = q
  act_append : ∀ w w' q, act (fun x => w' x ++ w x) q = act w' (act w q)

namespace LetterSet

variable {c d : LetterContent X I} (Q : LetterSet X I) {Q' Q'' : LetterSet X I}

variable {Q} in
theorem act_of_forall {w : X → List I} (h : ∀ x ∈ Q.ends, w x = []) (q : Q.carrier) :
    Q.act w q = q := (Q.act_congr q h).trans (Q.act_nil q)

variable {Q} in
theorem act_offWord {Z : Set X} (h : Disjoint Z Q.ends) (w : X → List I) (q : Q.carrier) :
    Q.act (offWord Z w) q = Q.act w q :=
  Q.act_congr q fun _ hx => offWord_of_notMem fun h' => Set.disjoint_left.1 h h' hx

/-- The elements of `Q` whose content is contained in `c`, with the remaining content. -/
@[ext] structure Index (c : LetterContent X I) : Type u where
  /-- The element. -/
  elt : Q.carrier
  /-- The remaining content. -/
  rest : LetterContent X I
  add_eq : Q.content elt + rest.content = c.content

namespace Index

variable {Q}

/-- The action of a morphism of contents. -/
def push (w : c ⟶ d) (i : Q.Index c) : Q.Index d :=
  ⟨Q.act w.word i.elt, ⟨∑ x, (offWord Q.ends w.word x : Multiset I) + i.rest.content⟩, by
    rw [← w.sum_word, ← i.add_eq, Q.content_act, ← sum_offWord Q.ends w.word]
    dsimp only
    abel⟩

/-- The words at the ends that do not belong to `Q`, as a morphism between the remaining contents.
-/
def pushHom (w : c ⟶ d) (i : Q.Index c) : i.rest ⟶ (i.push w).rest := ⟨offWord Q.ends w.word, rfl⟩

@[simp] theorem pushHom_word (w : c ⟶ d) (i : Q.Index c) :
    (i.pushHom w).word = offWord Q.ends w.word := rfl

end Index

variable {F : Type u} [Field F] (D : LetterModule X I F)

/-- The space `⨁_{q ∈ Q} D(c - q)`. -/
abbrev TensorModule (c : LetterContent X I) : Type u := ⨁ i : Q.Index c, D.obj i.rest

/-- The inclusion of a summand of the tensor product. -/
abbrev incl (i : Q.Index c) : D.obj i.rest →ₗ[F] Q.TensorModule D c :=
  DirectSum.lof F (Q.Index c) (fun i => D.obj i.rest) i

/-- The projection to a summand of the tensor product. -/
abbrev proj (i : Q.Index c) : Q.TensorModule D c →ₗ[F] D.obj i.rest :=
  DirectSum.component F (Q.Index c) (fun i => D.obj i.rest) i

variable {Q D}

/-- Morphisms with the same words lead to the same elements of the tensor product. -/
theorem incl_map_eq {i j : Q.Index d} (f : c ⟶ i.rest) (g : c ⟶ j.rest) (hq : i.elt = j.elt)
    (hw : f.word = g.word) (x : D.obj c) : Q.incl D i (D.map f x) = Q.incl D j (D.map g x) := by
  obtain ⟨q, i, hi⟩ := i
  obtain ⟨q', j, hj⟩ := j
  obtain rfl : q = q' := hq
  obtain rfl : i = j := LetterContent.ext (f.sum_word.symm.trans (hw ▸ g.sum_word))
  obtain rfl : f = g := LetterHom.ext hw
  rfl

/-- A variant of `TopComb.GraphAsymptotics.LetterSet.incl_map_eq` for one morphism without letters.
-/
theorem incl_eq_map {i j : Q.Index d} (g : i.rest ⟶ j.rest) (hq : i.elt = j.elt)
    (hw : ∀ x, g.word x = []) (x : D.obj i.rest) : Q.incl D i x = Q.incl D j (D.map g x) := by
  refine Eq.trans ?_ (incl_map_eq (𝟙 i.rest) g hq (funext fun x => (hw x).symm) x)
  simp

theorem tensor_hom_ext {N : ModuleCat F} {f g : ModuleCat.of F (Q.TensorModule D c) ⟶ N}
    (h : ∀ i x, f (Q.incl D i x) = g (Q.incl D i x)) : f = g :=
  ModuleCat.hom_ext (DirectSum.linearMap_ext F fun i => LinearMap.ext fun x => h i x)

variable (Q D) in
/-- The linear map on `⨁_{q ∈ Q} D(c - q)` that is given by linear maps on the summands. -/
def descLinear {N : ModuleCat F} (a : ∀ i : Q.Index c, D.obj i.rest ⟶ N) :
    ModuleCat.of F (Q.TensorModule D c) ⟶ N :=
  ModuleCat.ofHom (DirectSum.toModule F _ _ fun i => (a i).hom)

@[simp] theorem descLinear_incl {N : ModuleCat F} (a : ∀ i : Q.Index c, D.obj i.rest ⟶ N)
    (i : Q.Index c) (x : D.obj i.rest) : Q.descLinear D a (Q.incl D i x) = a i x :=
  DirectSum.toModule_lof _ _ _

/-- The inclusion of a summand as a morphism. -/
abbrev inclHom (i : Q.Index c) : D.obj i.rest ⟶ ModuleCat.of F (Q.TensorModule D c) :=
  ModuleCat.ofHom (Q.incl D i)

variable (Q D) in
/-- The action of a morphism of contents on the tensor product. -/
def actLinear (w : c ⟶ d) :
    ModuleCat.of F (Q.TensorModule D c) ⟶ ModuleCat.of F (Q.TensorModule D d) :=
  Q.descLinear D fun i => D.map (i.pushHom w) ≫ inclHom (i.push w)

theorem actLinear_incl (w : c ⟶ d) (i : Q.Index c) (x : D.obj i.rest) :
    Q.actLinear D w (Q.incl D i x) = Q.incl D (i.push w) (D.map (i.pushHom w) x) :=
  descLinear_incl _ i x

variable (Q)

/-- **The tensor product** `D ⊗ F[Q]`, with the spaces `⨁_{q ∈ Q} D(c - q)`. The words at the ends
of `Q` act on `Q`, and the words at the other ends act on `D`. -/
def tensor : LetterModule X I F ⥤ LetterModule X I F where
  obj D :=
    { obj := fun c => ModuleCat.of F (Q.TensorModule D c)
      map := fun w => Q.actLinear D w
      map_id := fun c => tensor_hom_ext fun i x => by
        rw [actLinear_incl]
        refine (incl_map_eq (i := i.push (𝟙 c)) (j := i) (i.pushHom (𝟙 c)) (𝟙 _) (Q.act_nil _)
          offWord_nil x).trans ?_
        simp
      map_comp := fun w w' => tensor_hom_ext fun i x => by
        rw [actLinear_incl, ConcreteCategory.comp_apply, actLinear_incl, actLinear_incl,
          ← ConcreteCategory.comp_apply, ← D.map_comp]
        exact incl_map_eq (i := i.push (w ≫ w')) (j := (i.push w).push w') _ _ (Q.act_append _ _ _)
          (offWord_append _ _) x }
  map {D D'} f :=
    { app := fun c => ModuleCat.ofHom (DirectSum.lmap fun i : Q.Index c => (f.app i.rest).hom)
      naturality := fun c d w => tensor_hom_ext fun i x => by
        have h1 := ConcreteCategory.congr_hom (f.naturality (i.pushHom w)) x
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, actLinear_incl]
        refine (DirectSum.lmap_lof _ _ _).trans ?_
        refine Eq.trans ?_ (congrArg (Q.actLinear D' w) (DirectSum.lmap_lof _ _ _).symm)
        exact (congrArg (Q.incl D' (i.push w)) h1).trans (actLinear_incl w i _).symm }
  map_id D := by
    ext c : 2
    exact tensor_hom_ext fun i x => DirectSum.lmap_lof _ _ _
  map_comp f g := by
    ext c : 2
    exact ModuleCat.hom_ext (LinearMap.ext fun x => DFinsupp.ext fun i => rfl)

variable {Q} {D' : LetterModule X I F}

theorem tensor_obj_map_incl (w : c ⟶ d) (i : Q.Index c) (x : D.obj i.rest) :
    (Q.tensor.obj D).map w (Q.incl D i x) = Q.incl D (i.push w) (D.map (i.pushHom w) x) :=
  descLinear_incl _ i x

theorem tensor_map_app_incl (f : D ⟶ D') (i : Q.Index c) (x : D.obj i.rest) :
    (Q.tensor.map f).app c (Q.incl D i x) = Q.incl D' i (f.app i.rest x) :=
  DirectSum.lmap_lof _ _ _

theorem proj_tensor_map_app (f : D ⟶ D') (i : Q.Index c) (x : Q.TensorModule D c) :
    Q.proj D' i ((Q.tensor.map f).app c x) = f.app i.rest (Q.proj D i x) := rfl

variable (Q)

instance : (Q.tensor (F := F)).Additive where
  map_add {M N f g} := by
    ext c : 2
    exact ModuleCat.hom_ext (LinearMap.ext fun x => DFinsupp.ext fun i => rfl)

private theorem tensor_exact :
    PreservesFiniteLimits (Q.tensor (F := F)) ∧ PreservesFiniteColimits (Q.tensor (F := F)) :=
  exact_of_forall fun S h c (x : Q.TensorModule S.X₂ c) => by
    constructor
    · intro hx
      choose y hy using fun i : Q.Index c => (h i.rest (Q.proj S.X₂ i x)).1
        (congrArg (Q.proj S.X₃ i) hx)
      let z : Q.TensorModule S.X₁ c := DFinsupp.mk (DFinsupp.support x) fun i => y i
      refine ⟨z, DFinsupp.ext fun i => ?_⟩
      refine (proj_tensor_map_app S.f i z).trans ?_
      by_cases hi : i ∈ DFinsupp.support x
      · have hz : Q.proj S.X₁ i z = y i :=
          (DirectSum.apply_eq_component F z i).symm.trans (DFinsupp.mk_of_mem hi)
        rw [hz]
        exact hy i
      · have hz : Q.proj S.X₁ i z = 0 :=
          (DirectSum.apply_eq_component F z i).symm.trans (DFinsupp.mk_of_notMem hi)
        rw [hz, map_zero]
        exact (DFinsupp.notMem_support_iff.1 hi).symm
    · rintro ⟨y, rfl⟩
      exact DFinsupp.ext fun i => (h i.rest _).2 ⟨Q.proj S.X₁ i y, rfl⟩

instance : PreservesFiniteLimits (Q.tensor (F := F)) := Q.tensor_exact.1

instance : PreservesFiniteColimits (Q.tensor (F := F)) := Q.tensor_exact.2

/-- **The dimension of the tensor product.** -/
theorem finrank_tensor [∀ c, Fintype (Q.Index c)] [∀ c, FiniteDimensional F (D.obj c)] :
    Module.finrank F ((Q.tensor.obj D).obj c) =
      ∑ i : Q.Index c, Module.finrank F (D.obj i.rest) := Module.finrank_directSum F _

/-! ### Maps of letter sets -/

variable {Q}

/-- A natural transformation on `D ⊗ F[Q]` that is given on the summands. -/
def descTensor {N : LetterModule X I F} (a : ∀ (c) (i : Q.Index c), D.obj i.rest ⟶ N.obj c)
    (ha : ∀ {c d} (w : c ⟶ d) (i : Q.Index c) (x : D.obj i.rest),
      a d (i.push w) (D.map (i.pushHom w) x) = N.map w (a c i x)) : Q.tensor.obj D ⟶ N where
  app c := Q.descLinear D (a c)
  naturality c d w := tensor_hom_ext fun i x => by
    have h1 : Q.descLinear D (a d) ((Q.tensor.obj D).map w (Q.incl D i x)) =
        N.map w (Q.descLinear D (a c) (Q.incl D i x)) := by
      rw [tensor_obj_map_incl, descLinear_incl, descLinear_incl, ha]
    exact h1

@[simp] theorem descTensor_app_incl {N : LetterModule X I F}
    (a : ∀ (c) (i : Q.Index c), D.obj i.rest ⟶ N.obj c) (ha) (i : Q.Index c) (x : D.obj i.rest) :
    (descTensor (D := D) a ha).app c (Q.incl D i x) = a c i x := descLinear_incl _ i x

/-- Two morphisms from `D ⊗ F[Q]` are equal if they agree on the summands. -/
theorem tensor_obj_hom_ext {N : LetterModule X I F} {f g : Q.tensor.obj D ⟶ N}
    (h : ∀ c i x, f.app c (Q.incl D i x) = g.app c (Q.incl D i x)) : f = g := by
  ext c : 2
  exact tensor_hom_ext (h c)

/-- A natural transformation on the functor `D ↦ D ⊗ F[Q]`. It suffices to check the naturality on
the summands. -/
def tensorNatTrans {G : LetterModule X I F ⥤ LetterModule X I F}
    (t : ∀ D, Q.tensor.obj D ⟶ G.obj D)
    (h : ∀ {D D' : LetterModule X I F} (f : D ⟶ D') (c) (i : Q.Index c) (x : D.obj i.rest),
      (t D').app c (Q.incl D' i (f.app i.rest x)) = (G.map f).app c ((t D).app c (Q.incl D i x))) :
    Q.tensor ⟶ G where
  app := t
  naturality D D' f := tensor_obj_hom_ext fun c i x => by
    have h1 : (t D').app c ((Q.tensor.map f).app c (Q.incl D i x)) =
        (G.map f).app c ((t D).app c (Q.incl D i x)) := by rw [tensor_map_app_incl, h]
    exact h1

variable (Q Q') in
/-- The maps of letter sets with the same ends. -/
structure Hom where
  /-- The map. -/
  toFun : Q.carrier → Q'.carrier
  ends_eq : Q.ends = Q'.ends
  content_eq : ∀ q, Q'.content (toFun q) = Q.content q
  map_act : ∀ w q, toFun (Q.act w q) = Q'.act w (toFun q)

/-- The map of the indices for a map of letter sets. -/
def Hom.index (g : Q.Hom Q') (i : Q.Index c) : Q'.Index c :=
  ⟨g.toFun i.elt, i.rest, by rw [g.content_eq, i.add_eq]⟩

variable (D) in
/-- The map `D ⊗ F[Q] → D ⊗ F[Q']` for a map of letter sets. -/
def tensorMapApp (g : Q.Hom Q') : Q.tensor.obj D ⟶ Q'.tensor.obj D :=
  descTensor (fun _ i => inclHom (Q := Q') (g.index i)) fun w i x => by
    refine Eq.trans ?_ (tensor_obj_map_incl (D := D) w (g.index i) x).symm
    exact incl_map_eq (i := g.index (i.push w)) (j := (g.index i).push w) (i.pushHom w)
      ((g.index i).pushHom w) (g.map_act _ _) (congrArg (offWord · w.word) g.ends_eq) x

theorem tensorMapApp_app_incl (g : Q.Hom Q') (i : Q.Index c) (x : D.obj i.rest) :
    (tensorMapApp D g).app c (Q.incl D i x) = Q'.incl D (g.index i) x :=
  descTensor_app_incl _ _ i x

/-- **The natural transformation** `D ⊗ F[Q] → D ⊗ F[Q']` for a map of letter sets. -/
def tensorMap (g : Q.Hom Q') : Q.tensor (F := F) ⟶ Q'.tensor :=
  tensorNatTrans (fun D => tensorMapApp D g) fun {D D'} f c i x => by
    rw [tensorMapApp_app_incl, tensorMapApp_app_incl]
    exact (tensor_map_app_incl f (g.index i) x).symm

@[simp] theorem tensorMap_app_app_incl (g : Q.Hom Q') (i : Q.Index c) (x : D.obj i.rest) :
    ((tensorMap g).app D).app c (Q.incl D i x) = Q'.incl D (g.index i) x :=
  tensorMapApp_app_incl g i x

/-! ### Two tensor products -/

variable (Q Q' Q'') in
/-- A bijection of `Q × Q'` with `Q''` such that the ends of `Q''` are the disjoint union of the
ends of `Q` and `Q'`, and such that contents and actions are those of the product. -/
structure ProdEquiv where
  /-- The bijection. -/
  toEquiv : Q.carrier × Q'.carrier ≃ Q''.carrier
  disjoint : Disjoint Q.ends Q'.ends
  ends_eq : Q''.ends = Q.ends ∪ Q'.ends
  content_eq : ∀ q, Q''.content (toEquiv q) = Q.content q.1 + Q'.content q.2
  map_act : ∀ w q, toEquiv (Q.act w q.1, Q'.act w q.2) = Q''.act w (toEquiv q)

namespace ProdEquiv

variable (g : ProdEquiv Q Q' Q'')

include g in
theorem offWord_offWord (w : X → List I) :
    offWord Q'.ends (offWord Q.ends w) = offWord Q''.ends w := funext fun x => by
  by_cases h : x ∈ Q.ends <;> by_cases h' : x ∈ Q'.ends <;> simp [offWord, g.ends_eq, h, h']

/-- The index of the summand of `D ⊗ F[Q'']` that belongs to a summand of `(D ⊗ F[Q']) ⊗ F[Q]`. -/
def index (i : Q.Index c) (j : Q'.Index i.rest) : Q''.Index c :=
  ⟨g.toEquiv (i.elt, j.elt), j.rest, by rw [g.content_eq, add_assoc, j.add_eq, i.add_eq]⟩

/-- The index of the outer summand that belongs to a summand of `D ⊗ F[Q'']`. -/
def fst (k : Q''.Index c) : Q.Index c :=
  ⟨(g.toEquiv.symm k.elt).1, ⟨Q'.content (g.toEquiv.symm k.elt).2 + k.rest.content⟩, by
    have h := g.content_eq (g.toEquiv.symm k.elt)
    rw [Equiv.apply_symm_apply] at h
    rw [← add_assoc, ← h, k.add_eq]⟩

/-- The index of the inner summand that belongs to a summand of `D ⊗ F[Q'']`. -/
def snd (k : Q''.Index c) : Q'.Index (g.fst k).rest := ⟨(g.toEquiv.symm k.elt).2, k.rest, rfl⟩

variable (D)

/-- The map `(D ⊗ F[Q']) ⊗ F[Q] → D ⊗ F[Q'']` on a summand. -/
def homAux (i : Q.Index c) : (Q'.tensor.obj D).obj i.rest ⟶ (Q''.tensor.obj D).obj c :=
  Q'.descLinear D fun j => (inclHom (g.index i j) : D.obj j.rest ⟶ _)

theorem homAux_incl (i : Q.Index c) (j : Q'.Index i.rest) (x : D.obj j.rest) :
    g.homAux D i (Q'.incl D j x) = Q''.incl D (g.index i j) x := descLinear_incl _ j x

theorem homAux_naturality (w : c ⟶ d) (i : Q.Index c) :
    (Q'.tensor.obj D).map (i.pushHom w) ≫ g.homAux D (i.push w) =
      g.homAux D i ≫ (Q''.tensor.obj D).map w := tensor_hom_ext fun j y => by
  refine (congrArg (g.homAux D (i.push w)) (tensor_obj_map_incl (i.pushHom w) j y)).trans ?_
  refine (g.homAux_incl D _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg ((Q''.tensor.obj D).map w) (g.homAux_incl D i j y)).symm
  refine Eq.trans ?_ (tensor_obj_map_incl w (g.index i j) y).symm
  refine incl_map_eq (i := g.index (i.push w) (j.push (i.pushHom w)))
    (j := (g.index i j).push w) (j.pushHom (i.pushHom w)) ((g.index i j).pushHom w) ?_
    (g.offWord_offWord w.word) y
  exact (congrArg (fun q => g.toEquiv (Q.act w.word i.elt, q))
    (act_offWord g.disjoint w.word j.elt)).trans (g.map_act w.word (i.elt, j.elt))

/-- The map `(D ⊗ F[Q']) ⊗ F[Q] → D ⊗ F[Q'']`. -/
def homApp : Q.tensor.obj (Q'.tensor.obj D) ⟶ Q''.tensor.obj D :=
  descTensor (fun _ i => g.homAux D i) fun w i x =>
    ConcreteCategory.congr_hom (g.homAux_naturality D w i) x

theorem homApp_app_incl (i : Q.Index c) (j : Q'.Index i.rest) (x : D.obj j.rest) :
    (g.homApp D).app c (Q.incl (Q'.tensor.obj D) i (Q'.incl D j x)) =
      Q''.incl D (g.index i j) x :=
  (descTensor_app_incl _ _ i _).trans (g.homAux_incl D i j x)

theorem incl_fst_snd (i : Q.Index c) (j : Q'.Index i.rest) (x : D.obj j.rest) :
    Q.incl (Q'.tensor.obj D) (g.fst (g.index i j)) (Q'.incl D (g.snd (g.index i j)) x) =
      Q.incl (Q'.tensor.obj D) i (Q'.incl D j x) := by
  obtain ⟨q, ⟨r⟩, hi⟩ := i
  obtain ⟨q', s, hj⟩ := j
  dsimp only at hj
  subst hj
  have key : ∀ z, z = (q, q') → ∀ h1 : Q.content z.1 + (Q'.content z.2 + s.content) = c.content,
      Q.incl (Q'.tensor.obj D) ⟨z.1, ⟨Q'.content z.2 + s.content⟩, h1⟩
        (Q'.incl D ⟨z.2, s, rfl⟩ x) =
      Q.incl (Q'.tensor.obj D) ⟨q, ⟨Q'.content q' + s.content⟩, hi⟩
        (Q'.incl D ⟨q', s, rfl⟩ x) := by
    rintro z rfl h1
    rfl
  exact key _ (Equiv.symm_apply_apply _ _) _

/-- Two linear maps on `(D ⊗ F[Q']) ⊗ F[Q]` are equal if they agree on the summands. -/
theorem _root_.TopComb.GraphAsymptotics.LetterSet.tensor_tensor_hom_ext {N : ModuleCat F}
    {f f' : (Q.tensor.obj (Q'.tensor.obj D)).obj c ⟶ N}
    (h : ∀ (i : Q.Index c) (j : Q'.Index i.rest) (x : D.obj j.rest),
      f (Q.incl (Q'.tensor.obj D) i (Q'.incl D j x)) =
        f' (Q.incl (Q'.tensor.obj D) i (Q'.incl D j x))) : f = f' :=
  tensor_hom_ext fun i x => ConcreteCategory.congr_hom (C := ModuleCat F)
    (f := inclHom (D := Q'.tensor.obj D) i ≫ f) (g := inclHom (D := Q'.tensor.obj D) i ≫ f')
    (tensor_hom_ext fun j y => h i j y) x

/-- The inverse map `D ⊗ F[Q''] → (D ⊗ F[Q']) ⊗ F[Q]` for one content. -/
def invLinear (c : LetterContent X I) :
    (Q''.tensor.obj D).obj c ⟶ (Q.tensor.obj (Q'.tensor.obj D)).obj c :=
  Q''.descLinear D fun k => (inclHom (g.snd k) : D.obj k.rest ⟶ _) ≫
    (inclHom (g.fst k) : (Q'.tensor.obj D).obj (g.fst k).rest ⟶ _)

theorem invLinear_incl (k : Q''.Index c) (x : D.obj k.rest) : g.invLinear D c (Q''.incl D k x) =
    Q.incl (Q'.tensor.obj D) (g.fst k) (Q'.incl D (g.snd k) x) := descLinear_incl _ k x

theorem invLinear_homApp (i : Q.Index c) (j : Q'.Index i.rest) (x : D.obj j.rest) :
    g.invLinear D c ((g.homApp D).app c (Q.incl (Q'.tensor.obj D) i (Q'.incl D j x))) =
      Q.incl (Q'.tensor.obj D) i (Q'.incl D j x) := by
  rw [homApp_app_incl]
  exact (g.invLinear_incl D (g.index i j) x).trans (g.incl_fst_snd D i j x)

theorem homApp_invLinear (k : Q''.Index c) (x : D.obj k.rest) :
    (g.homApp D).app c (g.invLinear D c (Q''.incl D k x)) = Q''.incl D k x := by
  refine (congrArg ((g.homApp D).app c) (g.invLinear_incl D k x)).trans ?_
  refine (g.homApp_app_incl D _ _ _).trans ?_
  refine (incl_eq_map (i := g.index (g.fst k) (g.snd k)) (j := k) (𝟙 k.rest)
    (Equiv.apply_symm_apply _ _) (fun _ => rfl) x).trans ?_
  have h1 : D.map (𝟙 k.rest) x = x := by
    rw [D.map_id]
    rfl
  exact congrArg (Q''.incl D k) h1

instance isIso_homApp_app (c : LetterContent X I) : IsIso ((g.homApp D).app c) :=
  ⟨g.invLinear D c, tensor_tensor_hom_ext D (g.invLinear_homApp D),
    tensor_hom_ext (g.homApp_invLinear D)⟩

/-- **The associativity of the tensor product**: `(D ⊗ F[Q']) ⊗ F[Q] ≅ D ⊗ F[Q'']`, where `Q''` is
the product of `Q` and `Q'`. -/
def tensorTensorIso : Q'.tensor ⋙ Q.tensor ≅ Q''.tensor (F := F) :=
  have (D : LetterModule X I F) : IsIso (g.homApp D) := NatIso.isIso_of_isIso_app _
  NatIso.ofComponents (fun D => asIso (g.homApp D)) fun {D D'} f => by
    ext c : 2
    refine tensor_tensor_hom_ext D fun i j x => ?_
    have h1 : (g.homApp D').app c ((Q.tensor.map (Q'.tensor.map f)).app c
        (Q.incl (Q'.tensor.obj D) i (Q'.incl D j x))) =
        (Q''.tensor.map f).app c ((g.homApp D).app c
          (Q.incl (Q'.tensor.obj D) i (Q'.incl D j x))) := by
      rw [homApp_app_incl]
      refine (congrArg ((g.homApp D').app c) ((tensor_map_app_incl (Q'.tensor.map f) i _).trans
        (congrArg (Q.incl (Q'.tensor.obj D') i) (tensor_map_app_incl f j x)))).trans ?_
      exact (g.homApp_app_incl D' i j _).trans (tensor_map_app_incl f (g.index i j) x).symm
    exact h1

theorem tensorTensorIso_hom_app_app_incl (i : Q.Index c) (j : Q'.Index i.rest) (x : D.obj j.rest) :
    (g.tensorTensorIso.hom.app D).app c (Q.incl (Q'.tensor.obj D) i (Q'.incl D j x)) =
      Q''.incl D (g.index i j) x := g.homApp_app_incl D i j x

end ProdEquiv

/-- The product of two letter sets with disjoint sets of ends. -/
def prod (Q Q' : LetterSet X I) (h : Disjoint Q.ends Q'.ends) : LetterSet X I where
  carrier := Q.carrier × Q'.carrier
  ends := Q.ends ∪ Q'.ends
  content q := Q.content q.1 + Q'.content q.2
  act w q := (Q.act w q.1, Q'.act w q.2)
  content_act w q := by
    have h1 : ∑ x, (offWord (Q.ends ∪ Q'.ends)ᶜ w x : Multiset I) =
        ∑ x, (offWord Q.endsᶜ w x : Multiset I) + ∑ x, (offWord Q'.endsᶜ w x : Multiset I) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ Q.ends
      · simp [offWord, hx, Set.disjoint_left.1 h hx]
      · by_cases hx' : x ∈ Q'.ends <;> simp [offWord, hx, hx']
    rw [Q.content_act, Q'.content_act, h1]
    abel
  act_congr q hw := Prod.ext (Q.act_congr _ fun x hx => hw x (.inl hx))
    (Q'.act_congr _ fun x hx => hw x (.inr hx))
  act_nil q := Prod.ext (Q.act_nil _) (Q'.act_nil _)
  act_append w w' q := Prod.ext (Q.act_append _ _ _) (Q'.act_append _ _ _)

/-- The product as a pair of a bijection and compatibilities. -/
def prodEquiv (h : Disjoint Q.ends Q'.ends) : ProdEquiv Q Q' (Q.prod Q' h) where
  toEquiv := Equiv.refl _
  disjoint := h
  ends_eq := rfl
  content_eq _ := rfl
  map_act _ _ := rfl

/-- The product with the factors in the other order. -/
def prodEquivSwap (h : Disjoint Q.ends Q'.ends) : ProdEquiv Q' Q (Q.prod Q' h) where
  toEquiv := Equiv.prodComm _ _
  disjoint := h.symm
  ends_eq := Set.union_comm _ _
  content_eq _ := add_comm _ _
  map_act _ _ := rfl

/-- **Two tensor products commute** if the sets of ends are disjoint. -/
def tensorSwap (h : Disjoint Q.ends Q'.ends) :
    Q'.tensor ⋙ Q.tensor (F := F) ≅ Q.tensor ⋙ Q'.tensor :=
  (prodEquiv h).tensorTensorIso ≪≫ (prodEquivSwap h).tensorTensorIso.symm

/-- The value of `TopComb.GraphAsymptotics.LetterSet.tensorSwap` on a summand. -/
theorem tensorSwap_hom_app_app_incl (h : Disjoint Q.ends Q'.ends) (i : Q.Index c)
    (j : Q'.Index i.rest) (x : D.obj j.rest) (i' : Q'.Index c) (j' : Q.Index i'.rest)
    (g : j.rest ⟶ j'.rest) (hg : ∀ x, g.word x = []) (hi : i'.elt = j.elt) (hj : j'.elt = i.elt) :
    ((tensorSwap h).hom.app D).app c (Q.incl (Q'.tensor.obj D) i (Q'.incl D j x)) =
      Q'.incl (Q.tensor.obj D) i' (Q.incl D j' (D.map g x)) := by
  have h0 : (tensorSwap (F := F) h).hom ≫ (prodEquivSwap h).tensorTensorIso.hom =
      (prodEquiv h).tensorTensorIso.hom := by simp [tensorSwap]
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h0 D) c)
    (Q.incl (Q'.tensor.obj D) i (Q'.incl D j x))
  refine ((ConcreteCategory.isIso_iff_bijective
    (((prodEquivSwap h).tensorTensorIso.hom.app D).app c)).1 inferInstance).1 (h1.trans ?_)
  rw [ProdEquiv.tensorTensorIso_hom_app_app_incl, ProdEquiv.tensorTensorIso_hom_app_app_incl]
  exact incl_eq_map (i := (prodEquiv h).index i j) (j := (prodEquivSwap h).index i' j') g
    (Prod.ext hj.symm hi.symm) hg x

end LetterSet

end TopComb.GraphAsymptotics
