module

public import TopComb.AcyclicCat.ProductLink

/-!
# The product of two categories without its initial and its terminal object

Let `C` and `D` be acyclic categories, each with an initial object and a terminal object that are
different. Write `C₀` and `D₀` for the categories without these two objects. The nerve of the
category `C × D` without its initial and its terminal object is a subdivision of the suspension of
the join of the nerves of `C₀` and `D₀` (`TopComb.AcyclicCat.productSuspensionHomeomorph`). The
suspension of the join is the nerve of the stack `(C₀ ⋆ D₀) ⋆ S⁰`, where `S⁰` is the discrete
category with two objects, the poles.

Let `s, t` and `s', t'` be the initial and the terminal objects. An object `(c, d)` is sent to the
midpoint of `c` and `d`, where `c` is omitted if `c = t`, `d` is omitted if `d = t'`, the object `s`
of `C` stands for the first pole, and the object `s'` of `D` stands for the second pole. The map is
linear on every closed simplex. No finiteness is needed.

The initial and the terminal object of each category must be different: if both categories have only
one object, then the product without this object is empty, and the suspension of the empty join
consists of the two poles.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Theorem 10.23 (2).
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Convexity Topology SSet Limits

open scoped Simplicial CategoryTheory.Join

open TopComb.Nerve

universe v u v' u'

namespace TopComb.AcyclicCat

/-! ### Chains with an initial and a terminal object -/

section DoubleCone

variable {C : Type u} [Category.{v} C] {s t : C} (hs : IsInitial s) (ht : IsTerminal t)
  {N L R : Type*} [PartialOrder N] [PartialOrder L] [PartialOrder R]

/-- The chain given by a chain of the category without `s` and `t` and by the initial object `s`,
which is repeated for every element of `R`. -/
def initialConeChain (t : C) (R : Type*) [PartialOrder R] (A : L ⥤ Deletion C {s, t}) :
    R ⊕ₗ L ⥤ C :=
  lexFunctor ((Functor.const R).obj s) (A ⋙ ObjectProperty.ι _) (fun _ _ => hs.to _)
    fun _ _ => hs.hom_ext _ _

theorem lexInr_initialConeChain (A : L ⥤ Deletion C {s, t}) :
    (lexInr R L).monotone.functor ⋙ initialConeChain hs t R A = A ⋙ ObjectProperty.ι _ :=
  lexInr_lexFunctor _ _ _ fun _ _ => hs.hom_ext _ _

/-- The chain given by a chain of the category without `s` and `t`, by the terminal object `t`, and
by the initial object `s`, which is repeated for every element of `R`. -/
def doubleConeChain (R : Type*) [PartialOrder R] (A : L ⥤ Deletion C {s, t}) :
    (R ⊕ₗ L) ⊕ₗ PUnit.{1} ⥤ C :=
  lexFunctor (initialConeChain hs t R A) ((Functor.const _).obj t) (fun _ _ => ht.from _)
    fun _ _ => ht.hom_ext _ _

theorem lexInl_doubleConeChain (A : L ⥤ Deletion C {s, t}) :
    (lexInl (R ⊕ₗ L) PUnit.{1}).monotone.functor ⋙ doubleConeChain hs ht R A =
      initialConeChain hs t R A :=
  lexInl_lexFunctor _ _ _ fun _ _ => ht.hom_ext _ _

/-- The inclusion of the chain without the two objects. -/
def middleMap (R L : Type*) [PartialOrder R] [PartialOrder L] : L →o (R ⊕ₗ L) ⊕ₗ PUnit.{1} :=
  (lexInl (R ⊕ₗ L) PUnit.{1}).comp (lexInr R L)

theorem middleMap_doubleConeChain (A : L ⥤ Deletion C {s, t}) :
    (middleMap R L).monotone.functor ⋙ doubleConeChain hs ht R A = A ⋙ ObjectProperty.ι _ :=
  (congrArg ((lexInr R L).monotone.functor ⋙ ·) (lexInl_doubleConeChain hs ht A)).trans
    (lexInr_initialConeChain hs A)

theorem doubleConeChain_obj_middle_ne (A : L ⥤ Deletion C {s, t}) (l : L) :
    (doubleConeChain hs ht R A).obj (middleMap R L l) ∉ ({s, t} : Set C) := (A.obj l).2

theorem middleMap_injective : Function.Injective (middleMap R L) := fun _ _ h =>
  Sum.inr_injective (Sum.inl_injective h)

theorem exists_eq_of_doubleConeChain_obj_eq (hst : s ≠ t) (A : L ⥤ Deletion C {s, t})
    {x : (R ⊕ₗ L) ⊕ₗ PUnit.{1}} (h : (doubleConeChain hs ht R A).obj x = s) :
    ∃ r : R, x = Sum.inlₗ (Sum.inlₗ r) :=
  match x, h with
  | .inl (.inl r), _ => ⟨r, rfl⟩
  | .inl (.inr l), h => (doubleConeChain_obj_middle_ne (R := R) hs ht A l (.inl h)).elim
  | .inr _, h => (hst h.symm).elim

theorem exists_offChain_doubleConeChain (A : L ⥤ Deletion C {s, t})
    (θ : N →o (R ⊕ₗ L) ⊕ₗ PUnit.{1}) :
    ∃ q : OffIndex {s, t} (θ.monotone.functor ⋙ doubleConeChain hs ht R A) →o L,
      offChain {s, t} (θ.monotone.functor ⋙ doubleConeChain hs ht R A) = q.monotone.functor ⋙ A ∧
      ∀ i, θ i.1 = middleMap R L (q i) := by
  have h (i : OffIndex {s, t} (θ.monotone.functor ⋙ doubleConeChain hs ht R A)) :
      ∃ l, θ i.1 = middleMap R L l := by
    obtain ⟨i, hi⟩ := i
    match hθ : θ i with
    | .inl (.inr l) => exact ⟨l, rfl⟩
    | .inl (.inl x) => exact (hi (.inl (congrArg (doubleConeChain hs ht R A).obj hθ))).elim
    | .inr x => exact (hi (.inr (congrArg (doubleConeChain hs ht R A).obj hθ))).elim
  choose q hq using h
  have hm : Monotone q := fun i j hij => Sum.Lex.inr_le_inr_iff.1 (Sum.Lex.inl_le_inl_iff.1
    ((hq i).ge.trans ((θ.monotone hij).trans (hq j).le)))
  refine ⟨⟨q, hm⟩, ?_, hq⟩
  refine comp_injective_of_faithful (F := ObjectProperty.ι _)
    (fun _ _ h => ObjectProperty.FullSubcategory.ext h) ?_
  have h1 : (OrderHom.Subtype.val _).monotone.functor ⋙ θ.monotone.functor =
      hm.functor ⋙ (middleMap R L).monotone.functor := functor_ext_thin hq
  exact (congrArg (· ⋙ doubleConeChain hs ht R A) h1).trans
    (congrArg (hm.functor ⋙ ·) (middleMap_doubleConeChain hs ht A))

open Classical in
theorem exists_eq_doubleConeChain [IsAcyclicCat C] (hst : s ≠ t) (A : L ⥤ Deletion C {s, t})
    (F : N ⥤ C) (q : OffIndex {s, t} F →o L) (h : offChain {s, t} F = q.monotone.functor ⋙ A)
    (r : (∃ i, F.obj i = s) → R) :
    ∃ θ : N →o (R ⊕ₗ L) ⊕ₗ PUnit.{1}, F = θ.monotone.functor ⋙ doubleConeChain hs ht R A := by
  have htop {i j : N} (hij : i ≤ j) (hi : F.obj i = t) : F.obj j = t :=
    IsAcyclicCat.obj_eq (ht.from _) (eqToHom hi.symm ≫ F.map (homOfLE hij))
  have hbot {i j : N} (hij : i ≤ j) (hj : F.obj j = s) : F.obj i = s :=
    IsAcyclicCat.obj_eq (F.map (homOfLE hij) ≫ eqToHom hj) (hs.to _)
  let f : N → (R ⊕ₗ L) ⊕ₗ PUnit.{1} := fun i =>
    if hi : F.obj i = t then Sum.inrₗ PUnit.unit else if hi' : F.obj i = s then
      Sum.inlₗ (Sum.inlₗ (r ⟨i, hi'⟩)) else middleMap R L (q ⟨i, not_or.mpr ⟨hi', hi⟩⟩)
  have hf1 {i : N} (hi : F.obj i = t) : f i = Sum.inrₗ PUnit.unit := dite_eq_left hi
  have hf2 {i : N} (hi : F.obj i = s) : f i = Sum.inlₗ (Sum.inlₗ (r ⟨i, hi⟩)) :=
    (dite_eq_right (hi.trans_ne hst)).trans (dite_eq_left hi)
  have hf3 {i : N} (hi : F.obj i ∉ ({s, t} : Set C)) : f i = middleMap R L (q ⟨i, hi⟩) :=
    (dite_eq_right fun h => hi (.inr h)).trans (dite_eq_right fun h => hi (.inl h))
  have hf : Monotone f := fun i j hij => by
    by_cases hj : F.obj j = t
    · rw [hf1 hj]
      match f i with
      | .inl _ => exact Sum.Lex.inl_le_inr _ _
      | .inr _ => exact le_rfl
    · have hi : F.obj i ≠ t := fun hi => hj (htop hij hi)
      by_cases hi' : F.obj i = s
      · rw [hf2 hi']
        by_cases hj' : F.obj j = s
        · rw [hf2 hj']
        · rw [hf3 (not_or.mpr ⟨hj', hj⟩)]
          exact Sum.Lex.inl_le_inl_iff.2 (Sum.Lex.inl_le_inr _ _)
      · rw [hf3 (not_or.mpr ⟨hi', hi⟩), hf3 (not_or.mpr ⟨fun hj' => hi' (hbot hij hj'), hj⟩)]
        exact (middleMap R L).monotone (q.monotone hij)
  have h1 : (OrderHom.Subtype.val _).monotone.functor ⋙ hf.functor =
      q.monotone.functor ⋙ (middleMap R L).monotone.functor :=
    functor_ext_thin fun i => hf3 i.2
  have h2 : (OrderHom.Subtype.val fun i => F.obj i ∉ ({s, t} : Set C)).monotone.functor ⋙ F =
      (OrderHom.Subtype.val _).monotone.functor ⋙ hf.functor ⋙ doubleConeChain hs ht R A :=
    (congrArg (· ⋙ ObjectProperty.ι _) h).trans
      ((congrArg (q.monotone.functor ⋙ ·) (middleMap_doubleConeChain hs ht A)).symm.trans
        (congrArg (· ⋙ doubleConeChain hs ht R A) h1).symm)
  have hobj (i : N) : F.obj i = (hf.functor ⋙ doubleConeChain hs ht R A).obj i := by
    by_cases hi : F.obj i = t
    · exact hi.trans (congrArg (doubleConeChain hs ht R A).obj (hf1 hi)).symm
    · by_cases hi' : F.obj i = s
      · exact hi'.trans (congrArg (doubleConeChain hs ht R A).obj (hf2 hi')).symm
      · exact Functor.congr_obj h2 ⟨i, not_or.mpr ⟨hi', hi⟩⟩
  refine ⟨⟨f, hf⟩, CategoryTheory.Functor.hext hobj fun i j g => ?_⟩
  have key {a b a' b' : C} (ha : a = a') (hb : b = b') (hab : a = s ∨ b = t) (p : a ⟶ b)
      (p' : a' ⟶ b') : p ≍ p' := by
    subst ha hb
    rcases hab with rfl | rfl
    · exact heq_of_eq (hs.hom_ext _ _)
    · exact heq_of_eq (ht.hom_ext _ _)
  by_cases hij : F.obj i = s ∨ F.obj j = t
  · exact key (hobj i) (hobj j) hij _ _
  · have hi : F.obj i ∉ ({s, t} : Set C) := not_or.mpr
      ⟨fun h => hij (.inl h), fun h => hij (.inr (htop (leOfHom g) h))⟩
    have hj : F.obj j ∉ ({s, t} : Set C) := not_or.mpr
      ⟨fun h => hij (.inl (hbot (leOfHom g) h)), fun h => hij (.inr h)⟩
    exact Functor.hcongr_hom h2 (X := ⟨i, hi⟩) (Y := ⟨j, hj⟩) (homOfLE (leOfHom g))

/-! ### The vertices -/

open Classical in
/-- The vertex given by a member of a chain: it is omitted for the terminal object `t`, it is the
pole `r` for the initial object `s`, and it is the member itself for all other objects. -/
def partVertex (s t : C) (F : N ⥤ C) {T : Type*} (f : OffIndex {s, t} F → T)
    (r : (∃ i, F.obj i = s) → T) (i : N) : Option T :=
  if h : F.obj i = t then none else if h' : F.obj i = s then some (r ⟨i, h'⟩) else
    some (f ⟨i, not_or.mpr ⟨h', h⟩⟩)

section PartVertex

variable {F : N ⥤ C} {T : Type*} (f : OffIndex {s, t} F → T) (r : (∃ i, F.obj i = s) → T) {i : N}

theorem partVertex_terminal (h : F.obj i = t) : partVertex s t F f r i = none := dite_eq_left h

theorem partVertex_initial (hst : s ≠ t) (h : F.obj i = s) :
    partVertex s t F f r i = some (r ⟨i, h⟩) :=
  (dite_eq_right (h.trans_ne hst)).trans (dite_eq_left h)

theorem partVertex_middle (h : F.obj i ∉ ({s, t} : Set C)) :
    partVertex s t F f r i = some (f ⟨i, h⟩) :=
  (dite_eq_right fun h' => h (.inr h')).trans (dite_eq_right fun h' => h (.inl h'))

theorem partVertex_ne_none_iff : partVertex s t F f r i ≠ none ↔ F.obj i ≠ t := by
  rw [partVertex]
  split_ifs with h h' <;> simp [h]

theorem map_partVertex {T' : Type*} (g : T → T') (i : N) :
    (partVertex s t F f r i).map g = partVertex s t F (g ∘ f) (g ∘ r) i := by
  rw [partVertex, partVertex]
  split_ifs <;> rfl

end PartVertex

theorem partVertex_doubleConeChain (hst : s ≠ t) (A : L ⥤ Deletion C {s, t})
    (θ : N →o (R ⊕ₗ L) ⊕ₗ PUnit.{1}) {T : Type*} (w : R ⊕ₗ L → T)
    {f : OffIndex {s, t} (θ.monotone.functor ⋙ doubleConeChain hs ht R A) → T}
    {r : (∃ i, (θ.monotone.functor ⋙ doubleConeChain hs ht R A).obj i = s) → T}
    (hf : ∀ i l, θ i.1 = middleMap R L l → f i = w (Sum.inrₗ l)) (hr : ∀ h x, r h = w (Sum.inlₗ x))
    (i : N) : partVertex s t (θ.monotone.functor ⋙ doubleConeChain hs ht R A) f r i =
      coneVertex w (θ i) := by
  match hθ : θ i with
  | .inr x => exact partVertex_terminal f r (congrArg (doubleConeChain hs ht R A).obj hθ)
  | .inl (.inl x) =>
    exact (partVertex_initial f r hst (congrArg (doubleConeChain hs ht R A).obj hθ)).trans
      (congrArg some (hr _ x))
  | .inl (.inr l) =>
    have h : (θ.monotone.functor ⋙ doubleConeChain hs ht R A).obj i ∉ ({s, t} : Set C) := fun h =>
      doubleConeChain_obj_middle_ne hs ht A l
        ((congrArg (doubleConeChain hs ht R A).obj hθ : _ = _) ▸ h)
    exact (partVertex_middle f r h).trans (congrArg some (hf ⟨i, h⟩ l hθ))

end DoubleCone

/-- Every chain in the stack of three categories consists of three chains. -/
theorem exists_joinChain_joinChain_eq {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {X : Type*} [Category* X] {J : Type} [LinearOrder J] (y : J ⥤ (C ⋆ D) ⋆ X) :
    ∃ (L L' R : Type) (_ : LinearOrder L) (_ : LinearOrder L') (_ : LinearOrder R)
      (e : J ≃o (L ⊕ₗ L') ⊕ₗ R) (A : L ⥤ C) (B : L' ⥤ D) (S : R ⥤ X),
      y = e.monotone.functor ⋙ joinChain (joinChain A B) S := by
  obtain ⟨J₀, R, _, _, e, x, S, rfl⟩ := exists_joinChain_eq y
  obtain ⟨L, L', _, _, e₀, A, B, rfl⟩ := exists_joinChain_eq x
  refine ⟨L, L', R, _, _, _, e.trans (OrderIso.sumLexCongr e₀ (OrderIso.refl R)), A, B, S, ?_⟩
  have h := joinChain_comp (⟨e₀, e₀.monotone⟩ : J₀ →o L ⊕ₗ L') (OrderHom.id : R →o R)
    (joinChain A B) S
  have h' : e.monotone.functor ⋙ (lexMap (⟨e₀, e₀.monotone⟩ : J₀ →o L ⊕ₗ L')
      (OrderHom.id : R →o R)).monotone.functor =
      (e.trans (OrderIso.sumLexCongr e₀ (OrderIso.refl R))).monotone.functor :=
    functor_ext_thin fun j => by
      change lexMap _ _ (e j) = OrderIso.sumLexCongr e₀ (OrderIso.refl R) (e j)
      match e j with
      | .inl _ => rfl
      | .inr _ => rfl
  exact (congrArg (e.monotone.functor ⋙ ·) h.symm).trans
    (congrArg (· ⋙ joinChain (joinChain A B) S) h')

/-! ### The poles -/

section Poles

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {s t : C} {s' t' : D}
  {N N' : Type*} [LinearOrder N] [LinearOrder N']

/-- The poles that occur in a chain of pairs: the first one if the initial object `s` of `C` occurs
among the first components, and the second one if the initial object `s'` of `D` occurs among the
second components. -/
abbrev PoleIndex (s : C) (s' : D) (F : N ⥤ C) (G : N ⥤ D) : Type :=
  {j : Fin 2 // (j = 0 ∧ ∃ i, F.obj i = s) ∨ (j = 1 ∧ ∃ i, G.obj i = s')}

/-- At most one pole occurs in a chain that does not contain the pair of the two initial objects. -/
theorem subsingleton_poleIndex [IsAcyclicCat C] [IsAcyclicCat D] (hs : IsInitial s)
    (hs' : IsInitial s') {F : N ⥤ C} {G : N ⥤ D} (h : ∀ i, ¬(F.obj i = s ∧ G.obj i = s')) :
    Subsingleton (PoleIndex s s' F G) := by
  have key {i j : N} (hi : F.obj i = s) (hj : G.obj j = s') : False := by
    refine h (min i j) ⟨?_, ?_⟩
    · exact IsAcyclicCat.obj_eq (F.map (homOfLE (min_le_left i j)) ≫ eqToHom hi) (hs.to _)
    · exact IsAcyclicCat.obj_eq (G.map (homOfLE (min_le_right i j)) ≫ eqToHom hj) (hs'.to _)
  refine ⟨fun a b => Subtype.ext ?_⟩
  obtain ⟨a, ⟨rfl, i, hi⟩ | ⟨rfl, i, hi⟩⟩ := a <;>
    obtain ⟨b, ⟨rfl, j, hj⟩ | ⟨rfl, j, hj⟩⟩ := b
  · rfl
  · exact (key hi hj).elim
  · exact (key hj hi).elim
  · rfl

/-- The poles of a chain, as a functor to the discrete category with two objects. -/
def poleFunctor (F : N ⥤ C) (G : N ⥤ D) (h : Subsingleton (PoleIndex s s' F G)) :
    PoleIndex s s' F G ⥤ Discrete (Fin 2) where
  obj j := ⟨j.1⟩
  map {i j} _ := eqToHom
    (congrArg (fun j : PoleIndex s s' F G => (⟨j.1⟩ : Discrete (Fin 2))) (h.elim i j))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The map of the poles that is given by a map of the chains. -/
def poleMap (s : C) (s' : D) (θ : N' →o N) (F : N ⥤ C) (G : N ⥤ D) :
    PoleIndex s s' (θ.monotone.functor ⋙ F) (θ.monotone.functor ⋙ G) →o PoleIndex s s' F G :=
  ⟨fun j => ⟨j.1, j.2.imp (fun h => ⟨h.1, h.2.imp' θ fun _ => id⟩)
    fun h => ⟨h.1, h.2.imp' θ fun _ => id⟩⟩, fun _ _ h => h⟩

end Poles

/-! ### The subdivision of the suspension -/

section Main

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {s t : C} {s' t' : D}

/-- The product of two categories without the pair `(s, s')` and the pair `(t, t')`. -/
abbrev ProductDeletion (s t : C) (s' t' : D) : Type _ := Deletion (C × D) {(s, s'), (t, t')}

/-- The index set of the image of a chain of pairs. -/
abbrev SuspIndex {N : Type*} [LinearOrder N] (F : N ⥤ ProductDeletion s t s' t') : Type _ :=
  (OffIndex {s, t} (fstChain F) ⊕ₗ OffIndex {s', t'} (sndChain F)) ⊕ₗ
    PoleIndex s s' (fstChain F) (sndChain F)

theorem fstChain_ne_or {N : Type*} [PartialOrder N] (F : N ⥤ ProductDeletion s t s' t') (i : N) :
    (fstChain F).obj i ≠ t ∨ (sndChain F).obj i ≠ t' := by
  by_contra! h
  exact (F.obj i).2 (.inr (Prod.ext h.1 h.2))

theorem not_fstChain_eq_and {N : Type*} [PartialOrder N] (F : N ⥤ ProductDeletion s t s' t')
    (i : N) : ¬((fstChain F).obj i = s ∧ (sndChain F).obj i = s') := fun h =>
  (F.obj i).2 (.inl (Prod.ext h.1 h.2))

/-- The first vertex of the image of a member of a chain of pairs. -/
def fstVertex {N : Type*} [LinearOrder N] (F : N ⥤ ProductDeletion s t s' t') (i : N) :
    Option (SuspIndex F) :=
  partVertex s t (fstChain F) (fun j => Sum.inlₗ (Sum.inlₗ j))
    (fun h => Sum.inrₗ ⟨0, .inl ⟨rfl, h⟩⟩) i

/-- The second vertex of the image of a member of a chain of pairs. -/
def sndVertex {N : Type*} [LinearOrder N] (F : N ⥤ ProductDeletion s t s' t') (i : N) :
    Option (SuspIndex F) :=
  partVertex s' t' (sndChain F) (fun j => Sum.inlₗ (Sum.inrₗ j))
    (fun h => Sum.inrₗ ⟨1, .inr ⟨rfl, h⟩⟩) i

theorem fstVertex_ne_none_or {N : Type*} [LinearOrder N] (F : N ⥤ ProductDeletion s t s' t')
    (i : N) : fstVertex F i ≠ none ∨ sndVertex F i ≠ none :=
  (fstChain_ne_or F i).imp (partVertex_ne_none_iff _ _).2 (partVertex_ne_none_iff _ _).2

/-- The map of the index sets that is given by a map of the chains. -/
def suspMap {N N' : Type*} [LinearOrder N] [LinearOrder N'] (θ : N' →o N)
    (F : N ⥤ ProductDeletion s t s' t') :
    SuspIndex (θ.monotone.functor ⋙ F) →o SuspIndex F :=
  lexMap (lexMap (offMap {s, t} θ (fstChain F)) (offMap {s', t'} θ (sndChain F)))
    (poleMap s s' θ (fstChain F) (sndChain F))

variable [IsAcyclicCat C] [IsAcyclicCat D]

/-- The image of a chain of pairs in the stack `(C₀ ⋆ D₀) ⋆ S⁰`. -/
def suspChain (hs : IsInitial s) (hs' : IsInitial s') {N : Type*} [LinearOrder N]
    (F : N ⥤ ProductDeletion s t s' t') :
    SuspIndex F ⥤ (Deletion C {s, t} ⋆ Deletion D {s', t'}) ⋆ Discrete (Fin 2) :=
  joinChain (joinChain (offChain {s, t} (fstChain F)) (offChain {s', t'} (sndChain F)))
    (poleFunctor _ _ (subsingleton_poleIndex hs hs' (not_fstChain_eq_and F)))

/-- The data of the map from the nerve of the product without its initial and terminal object to the
nerve of the stack `(C₀ ⋆ D₀) ⋆ S⁰`. -/
def productSuspensionCarrier (hs : IsInitial s) (hs' : IsInitial s') (hst : s ≠ t)
    (hst' : s' ≠ t') : LinearCarrier (ProductDeletion s t s' t')
      ((Deletion C {s, t} ⋆ Deletion D {s', t'}) ⋆ Discrete (Fin 2)) where
  K F := SuspIndex F
  linearOrder _ := inferInstance
  finite F := inferInstanceAs (Finite ((OffIndex {s, t} (fstChain F) ⊕
    OffIndex {s', t'} (sndChain F)) ⊕ PoleIndex s s' (fstChain F) (sndChain F)))
  chain F := suspChain hs hs' F
  vertex F i := partialMidpoint (fstVertex F i) (sndVertex F i) (fstVertex_ne_none_or F i)
  exists_map θ F := ⟨suspMap θ F, by
      have h1 := joinChain_comp (offMap {s, t} θ (fstChain F)) (offMap {s', t'} θ (sndChain F))
        (offChain {s, t} (fstChain F)) (offChain {s', t'} (sndChain F))
      have h2 := joinChain_comp
        (lexMap (offMap {s, t} θ (fstChain F)) (offMap {s', t'} θ (sndChain F)))
        (poleMap s s' θ (fstChain F) (sndChain F))
        (joinChain (offChain {s, t} (fstChain F)) (offChain {s', t'} (sndChain F)))
        (poleFunctor _ _ (subsingleton_poleIndex hs hs' (not_fstChain_eq_and F)))
      have h3 : poleFunctor _ _ (subsingleton_poleIndex hs hs'
          (not_fstChain_eq_and (θ.monotone.functor ⋙ F))) =
          (poleMap s s' θ (fstChain F) (sndChain F)).monotone.functor ⋙ poleFunctor _ _
            (subsingleton_poleIndex hs hs' (not_fstChain_eq_and F)) :=
        functor_ext_thin fun _ => rfl
      refine (congrArg₂ joinChain h1.symm h3).trans ?_
      exact h2.symm, fun i => by
      have h1 : (fstVertex (θ.monotone.functor ⋙ F) i).map (suspMap θ F) = fstVertex F (θ i) :=
        map_partVertex _ _ _ _
      have h2 : (sndVertex (θ.monotone.functor ⋙ F) i).map (suspMap θ F) = sndVertex F (θ i) :=
        map_partVertex _ _ _ _
      refine (map_partialMidpoint _ _ _ _ ?_).trans (partialMidpoint_congr h1 h2 _ _)
      rw [ne_eq, Option.map_eq_none_iff, ne_eq, Option.map_eq_none_iff]
      exact fstVertex_ne_none_or (θ.monotone.functor ⋙ F) i⟩
  exists_ne_zero F j := match j with
    | .inl (.inl i) => ⟨i.1, partialMidpoint_ne_zero _ (.inl (partVertex_middle _ _ i.2))⟩
    | .inl (.inr i) => ⟨i.1, partialMidpoint_ne_zero _ (.inr (partVertex_middle _ _ i.2))⟩
    | .inr ⟨_, .inl ⟨rfl, i, hi⟩⟩ =>
      ⟨i, partialMidpoint_ne_zero _ (.inl (partVertex_initial _ _ hst hi))⟩
    | .inr ⟨_, .inr ⟨rfl, i, hi⟩⟩ =>
      ⟨i, partialMidpoint_ne_zero _ (.inr (partVertex_initial _ _ hst' hi))⟩

/-! ### The poset over a simplex of the suspension -/

section Test

variable {L L' R : Type*} [LinearOrder L] [LinearOrder L'] [LinearOrder R]
  (S : R ⥤ Discrete (Fin 2))

/-- The members of a chain of poles that are equal to the pole `j`. -/
abbrev PoleFiber (S : R ⥤ Discrete (Fin 2)) (j : Fin 2) : Type _ := {r : R // (S.obj r).as = j}

/-- The vertices of a simplex of the suspension that belong to the first factor. -/
def fstPart (L L' : Type*) : PoleFiber S 0 ⊕ₗ L → (L ⊕ₗ L') ⊕ₗ R := fun x => match x with
  | .inl r => Sum.inrₗ r.1
  | .inr l => Sum.inlₗ (Sum.inlₗ l)

/-- The vertices of a simplex of the suspension that belong to the second factor. -/
def sndPart (L L' : Type*) : PoleFiber S 1 ⊕ₗ L' → (L ⊕ₗ L') ⊕ₗ R := fun x => match x with
  | .inl r => Sum.inrₗ r.1
  | .inr l => Sum.inlₗ (Sum.inrₗ l)

theorem isJoinDecomposition_parts (L L' : Type*) [LinearOrder L] [LinearOrder L'] :
    IsJoinDecomposition (coneVertex (fstPart S L L')) (coneVertex (sndPart S L L')) := by
  refine isJoinDecomposition_coneVertex (fun x y h => ?_) (fun x y h => ?_) (fun x y h => ?_)
    fun x => ?_
  · match x, y, h with
    | .inl _, .inl _, h => exact congrArg _ (Subtype.ext (Sum.inr_injective h))
    | .inr _, .inr _, h => exact congrArg _ (Sum.inl_injective (Sum.inl_injective h))
  · match x, y, h with
    | .inl _, .inl _, h => exact congrArg _ (Subtype.ext (Sum.inr_injective h))
    | .inr _, .inr _, h => exact congrArg _ (Sum.inr_injective (Sum.inl_injective h))
  · match x, y, h with
    | .inl r, .inl r', h =>
      have h : r.1 = r'.1 := Sum.inr_injective h
      exact absurd (r.2.symm.trans ((congrArg (fun r => (S.obj r).as) h).trans r'.2)) (by decide)
    | .inr _, .inr _, h => exact Sum.inl_ne_inr (Sum.inl_injective h)
  · match x with
    | .inl (.inl l) => exact .inl ⟨Sum.inrₗ l, rfl⟩
    | .inl (.inr l) => exact .inr ⟨Sum.inrₗ l, rfl⟩
    | .inr r =>
      rcases (by omega : (S.obj r).as = 0 ∨ (S.obj r).as = 1) with h | h
      · exact .inl ⟨Sum.inlₗ ⟨r, h⟩, rfl⟩
      · exact .inr ⟨Sum.inlₗ ⟨r, h⟩, rfl⟩

/-- The chain of pairs of members of two chains with initial and terminal objects. -/
def suspPairFunctor (hs : IsInitial s) (ht : IsTerminal t) (hs' : IsInitial s')
    (ht' : IsTerminal t') [Subsingleton R] (A : L ⥤ Deletion C {s, t})
    (B : L' ⥤ Deletion D {s', t'}) (hst : s ≠ t) (hst' : s' ≠ t') :
    PartialPairs (coneVertex (fstPart S L L')) (coneVertex (sndPart S L L')) ⥤
      ProductDeletion s t s' t' :=
  ObjectProperty.lift _
    (Functor.prod' ((OrderHom.fst.comp (OrderHom.Subtype.val _)).monotone.functor ⋙
        doubleConeChain hs ht (PoleFiber S 0) A)
      ((OrderHom.snd.comp (OrderHom.Subtype.val _)).monotone.functor ⋙
        doubleConeChain hs' ht' (PoleFiber S 1) B))
    fun p h => match p, h with
      | ⟨(.inl (.inr l), _), _⟩, h => doubleConeChain_obj_middle_ne (R := PoleFiber S 0) hs ht A l
        (h.imp (congrArg Prod.fst) (congrArg Prod.fst))
      | ⟨(_, .inl (.inr l)), _⟩, h => doubleConeChain_obj_middle_ne (R := PoleFiber S 1) hs' ht' B l
        (h.imp (congrArg Prod.snd) (congrArg Prod.snd))
      | ⟨(.inl (.inl r), .inl (.inl r')), _⟩, _ => absurd (r.2.symm.trans
        ((congrArg (fun r => (S.obj r).as) (Subsingleton.elim r.1 r'.1)).trans r'.2)) (by decide)
      | ⟨(.inl (.inl _), .inr _), _⟩, h => h.elim (fun h => hst' (congrArg Prod.snd h).symm)
        fun h => hst (congrArg Prod.fst h)
      | ⟨(.inr _, .inl (.inl _)), _⟩, h => h.elim (fun h => hst (congrArg Prod.fst h).symm)
        fun h => hst' (congrArg Prod.snd h)
      | ⟨(.inr _, .inr _), hp⟩, _ => hp.elim (· rfl) (· rfl)

end Test

/-- **The nerve of a product without its initial and its terminal object is a subdivision of the
suspension of a join.** -/
theorem isHomeomorph_productSuspensionCarrier (hs : IsInitial s) (ht : IsTerminal t)
    (hs' : IsInitial s') (ht' : IsTerminal t') (hst : s ≠ t) (hst' : s' ≠ t') :
    IsHomeomorph (productSuspensionCarrier (t := t) (t' := t') hs hs' hst hst').map := by
  refine LinearCarrier.isHomeomorph_of_orderIso _ fun n y hyinj => ?_
  obtain ⟨L, L', R, _, _, _, e, A, B, S, hy⟩ := exists_joinChain_joinChain_eq y
  have : Finite ((L ⊕ₗ L') ⊕ₗ R) := Finite.of_equiv _ e.toEquiv
  have : Finite (L ⊕ₗ L') := Finite.of_injective (Sum.inlₗ : _ → (L ⊕ₗ L') ⊕ₗ R) Sum.inl_injective
  have : Finite R := Finite.of_injective (Sum.inrₗ : _ → (L ⊕ₗ L') ⊕ₗ R) Sum.inr_injective
  have : Finite L := Finite.of_injective (Sum.inlₗ : L → L ⊕ₗ L') Sum.inl_injective
  have : Finite L' := Finite.of_injective (Sum.inrₗ : L' → L ⊕ₗ L') Sum.inr_injective
  have : Finite ((PoleFiber S 0 ⊕ₗ L) ⊕ₗ PUnit.{1}) :=
    inferInstanceAs (Finite ((PoleFiber S 0 ⊕ L) ⊕ PUnit.{1}))
  have : Finite ((PoleFiber S 1 ⊕ₗ L') ⊕ₗ PUnit.{1}) :=
    inferInstanceAs (Finite ((PoleFiber S 1 ⊕ L') ⊕ PUnit.{1}))
  -- a nondegenerate simplex has at most one pole as a vertex
  have hR : Subsingleton R := by
    have key {r r' : R} (h : r ≤ r') : r = r' := by
      have h1 : S.obj r = S.obj r' := Discrete.ext (Discrete.eq_of_hom (S.map (homOfLE h)))
      have h2 : y.obj (e.symm (Sum.inrₗ r)) = y.obj (e.symm (Sum.inrₗ r')) := by
        rw [hy]
        change (joinChain (joinChain A B) S).obj (e (e.symm _)) =
          (joinChain (joinChain A B) S).obj (e (e.symm _))
        rw [e.apply_symm_apply, e.apply_symm_apply]
        exact congrArg Join.right h1
      exact Sum.inr_injective (e.symm.injective (hyinj h2))
    exact ⟨fun r r' => (le_total r r').elim key fun h => (key h).symm⟩
  refine ⟨(L ⊕ₗ L') ⊕ₗ R, inferInstance, e, joinChain (joinChain A B) S,
    PartialPairs (coneVertex (fstPart S L L')) (coneVertex (sndPart S L L')), inferInstance,
    inferInstance, suspPairFunctor S hs ht hs' ht' A B hst hst', pairMidpoint,
    hy, bijective_affineMapMk_pairMidpoint (isJoinDecomposition_parts S L L'),
    fun k θ => ?_, fun k F q hq => ?_⟩
  · let F := θ.monotone.functor ⋙ suspPairFunctor S hs ht hs' ht' A B hst hst'
    let θ₁ := (OrderHom.fst.comp (OrderHom.Subtype.val _)).comp θ
    let θ₂ := (OrderHom.snd.comp (OrderHom.Subtype.val _)).comp θ
    obtain ⟨q₁, h1, h1'⟩ := exists_offChain_doubleConeChain hs ht A θ₁
    obtain ⟨q₂, h2, h2'⟩ := exists_offChain_doubleConeChain hs' ht' B θ₂
    have h3 (j : PoleIndex s s' (fstChain F) (sndChain F)) : ∃ r : R, (S.obj r).as = j.1 := by
      obtain ⟨j, ⟨rfl, i, hi⟩ | ⟨rfl, i, hi⟩⟩ := j
      · obtain ⟨r, -⟩ := exists_eq_of_doubleConeChain_obj_eq hs ht hst A (x := θ₁ i) hi
        exact ⟨r.1, r.2⟩
      · obtain ⟨r, -⟩ := exists_eq_of_doubleConeChain_obj_eq hs' ht' hst' B (x := θ₂ i) hi
        exact ⟨r.1, r.2⟩
    choose q₃ hq₃ using h3
    let q₃' : PoleIndex s s' (fstChain F) (sndChain F) →o R :=
      ⟨q₃, fun _ _ _ => (Subsingleton.elim _ _).le⟩
    let q₁' : OffIndex {s, t} (fstChain F) →o L := q₁
    let q₂' : OffIndex {s', t'} (sndChain F) →o L' := q₂
    let q : SuspIndex F →o (L ⊕ₗ L') ⊕ₗ R := lexMap (lexMap q₁' q₂') q₃'
    refine ⟨q, ?_, fun i => ?_⟩
    · have h4 : poleFunctor _ _ (subsingleton_poleIndex hs hs' (not_fstChain_eq_and F)) =
          q₃'.monotone.functor ⋙ S := functor_ext_thin fun j => Discrete.ext (hq₃ j).symm
      have h5 := (congrArg₂ joinChain h1 h2).trans (joinChain_comp q₁' q₂' A B).symm
      exact (congrArg₂ joinChain h5 h4).trans
        (joinChain_comp (lexMap q₁' q₂') q₃' (joinChain A B) S).symm
    · have e1 : (fstVertex F i).map q = coneVertex (fstPart S L L') (θ₁ i) :=
        (map_partVertex _ _ _ _).trans (partVertex_doubleConeChain hs ht hst A θ₁ (fstPart S L L')
          (fun j l hl => congrArg (fun l => Sum.inlₗ (Sum.inlₗ l))
            (middleMap_injective ((h1' j).symm.trans hl)))
          (fun _ x => congrArg (fun r : R => Sum.inrₗ r) (Subsingleton.elim _ x.1)) i)
      have e2 : (sndVertex F i).map q = coneVertex (sndPart S L L') (θ₂ i) :=
        (map_partVertex _ _ _ _).trans (partVertex_doubleConeChain hs' ht' hst' B θ₂
          (sndPart S L L') (fun j l hl => congrArg (fun l => Sum.inlₗ (Sum.inrₗ l))
            (middleMap_injective ((h2' j).symm.trans hl)))
          (fun _ x => congrArg (fun r : R => Sum.inrₗ r) (Subsingleton.elim _ x.1)) i)
      refine (map_partialMidpoint _ _ _ _ ?_).trans (partialMidpoint_congr e1 e2 _ (θ i).2)
      exact e1.symm ▸ e2.symm ▸ (θ i).2
  · obtain ⟨q₀, q₃, rfl, h0, h3⟩ := exists_lexMap_of_joinChain_eq hq
    obtain ⟨q₁, q₂, rfl, h1, h2⟩ := exists_lexMap_of_joinChain_eq h0
    obtain ⟨θ₁, h4⟩ := exists_eq_doubleConeChain hs ht hst A (fstChain F) q₁ h1
      fun h => (⟨q₃ ⟨0, .inl ⟨rfl, h⟩⟩, (congrArg Discrete.as (Functor.congr_obj h3 _)).symm⟩ :
        PoleFiber S 0)
    obtain ⟨θ₂, h5⟩ := exists_eq_doubleConeChain hs' ht' hst' B (sndChain F) q₂ h2
      fun h => (⟨q₃ ⟨1, .inr ⟨rfl, h⟩⟩, (congrArg Discrete.as (Functor.congr_obj h3 _)).symm⟩ :
        PoleFiber S 1)
    have hθ (i : Fin (k + 1)) : coneVertex (fstPart S L L') (θ₁ i) ≠ none ∨
        coneVertex (sndPart S L L') (θ₂ i) ≠ none := by
      rw [ne_eq, coneVertex_eq_none_iff, ne_eq, coneVertex_eq_none_iff, ← not_and_or]
      intro h
      refine (fstChain_ne_or F i).elim (· ?_) (· ?_)
      · exact (Functor.congr_obj h4 i).trans (congrArg (doubleConeChain hs ht _ A).obj h.1)
      · exact (Functor.congr_obj h5 i).trans (congrArg (doubleConeChain hs' ht' _ B).obj h.2)
    exact ⟨⟨fun i => ⟨(θ₁ i, θ₂ i), hθ i⟩, fun i j h => ⟨θ₁.monotone h, θ₂.monotone h⟩⟩,
      deletion_prod_functor_ext h4 h5⟩

/-- The homeomorphism from the nerve of the product without its initial and its terminal object to
the nerve of the stack `(C₀ ⋆ D₀) ⋆ S⁰`, which is the suspension of the join of the nerves of `C₀`
and `D₀`. -/
def productSuspensionHomeomorph (hs : IsInitial s) (ht : IsTerminal t) (hs' : IsInitial s')
    (ht' : IsTerminal t') (hst : s ≠ t) (hst' : s' ≠ t') :
    |nerve (Deletion (C × D) {(s, s'), (t, t')})| ≃ₜ
      |nerve ((Deletion C {s, t} ⋆ Deletion D {s', t'}) ⋆ Discrete (Fin 2))| :=
  (isHomeomorph_productSuspensionCarrier hs ht hs' ht' hst hst').homeomorph

/-- The homeomorphism is a subdivision: it is linear on every closed simplex. -/
theorem isSubdivision_productSuspensionHomeomorph (hs : IsInitial s) (ht : IsTerminal t)
    (hs' : IsInitial s') (ht' : IsTerminal t') (hst : s ≠ t) (hst' : s' ≠ t') :
    IsSubdivision (productSuspensionHomeomorph hs ht hs' ht' hst hst') :=
  (productSuspensionCarrier hs hs' hst hst').isLinearOnSimplices_map

/-- The values of the homeomorphism on the closed simplex given by a chain `F`: the vertex `i` is
sent to the midpoint of the vertices `fstVertex F i` and `sndVertex F i`, or to one of them if the
other one is absent. -/
theorem productSuspensionHomeomorph_mk (hs : IsInitial s) (ht : IsTerminal t) (hs' : IsInitial s')
    (ht' : IsTerminal t') (hst : s ≠ t) (hst' : s' ≠ t') {k : ℕ}
    (F : Fin (k + 1) ⥤ ProductDeletion s t s' t') (x : StdSimplex ℝ (Fin (k + 1))) :
    productSuspensionHomeomorph hs ht hs' ht' hst hst'
        (SSet.toTopObjMk (X := nerve (ProductDeletion s t s' t')) (n := k) F x) =
      nervePoint (suspChain hs hs' F) (StdSimplex.affineMapMk
        (fun i => partialMidpoint (fstVertex F i) (sndVertex F i) (fstVertex_ne_none_or F i)) x) :=
  (productSuspensionCarrier hs hs' hst hst').map_mk F x

end Main

end TopComb.AcyclicCat
