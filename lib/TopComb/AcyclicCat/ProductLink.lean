module

public import TopComb.AcyclicCat.JoinChain
public import TopComb.Nerve.JoinWeights

/-!
# The product of two categories with terminal objects without its terminal object

Let `C` and `D` be acyclic categories with terminal objects `t` and `t'`. The nerve of the category
`C × D` without the object `(t, t')` is a subdivision of the join of the nerves of `C ∖ t` and
`D ∖ t'` (`TopComb.AcyclicCat.productLinkHomeomorph`). An object `(c, d)` is sent to the midpoint of
`c` and `d` if `c ≠ t` and `d ≠ t'`, an object `(c, t')` is sent to `c`, an object `(t, d)` is sent
to `d`, and the map is linear on every closed simplex. The join is the nerve of the stack
`(C ∖ t) ⋆ (D ∖ t')`, see `TopComb.AcyclicCat.nerveJoinIso`. No finiteness is needed.

Over a nondegenerate simplex of the join the map is the bijection of
`TopComb.Nerve.bijective_affineMapMk_pairMidpoint`.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Theorem 10.23 (1).
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Convexity Topology SSet Limits

open scoped Simplicial CategoryTheory.Join

open TopComb.Nerve

universe v u v' u'

namespace TopComb.AcyclicCat

/-! ### Chains outside a set of objects -/

section OffChain

variable {C : Type u} [Category.{v} C] {N N' : Type*} [PartialOrder N] [PartialOrder N']

/-- The members of a chain that lie outside a set `S` of objects. -/
abbrev OffIndex (S : Set C) (F : N ⥤ C) : Type _ := {i : N // F.obj i ∉ S}

/-- The part of a chain outside a set `S` of objects. -/
def offChain (S : Set C) (F : N ⥤ C) : OffIndex S F ⥤ Deletion C S :=
  ObjectProperty.lift _ ((OrderHom.Subtype.val _).monotone.functor ⋙ F) fun i => i.2

theorem offChain_ι (S : Set C) (F : N ⥤ C) : offChain S F ⋙ ObjectProperty.ι _ =
    (OrderHom.Subtype.val _).monotone.functor ⋙ F := rfl

/-- The map of the index sets that is given by a map of the chains. -/
def offMap (S : Set C) (θ : N' →o N) (F : N ⥤ C) :
    OffIndex S (θ.monotone.functor ⋙ F) →o OffIndex S F :=
  ⟨fun i => ⟨θ i.1, i.2⟩, fun _ _ h => θ.monotone h⟩

theorem offChain_comp (S : Set C) (θ : N' →o N) (F : N ⥤ C) :
    offChain S (θ.monotone.functor ⋙ F) = (offMap S θ F).monotone.functor ⋙ offChain S F := rfl

open Classical in
/-- The vertex given by a member of a chain, if it lies outside `S`. -/
def offVertex (S : Set C) (F : N ⥤ C) {T : Type*} (f : OffIndex S F → T) (i : N) : Option T :=
  if h : F.obj i ∉ S then some (f ⟨i, h⟩) else none

theorem offVertex_of_notMem {S : Set C} {F : N ⥤ C} {T : Type*} (f : OffIndex S F → T) {i : N}
    (h : F.obj i ∉ S) : offVertex S F f i = some (f ⟨i, h⟩) := dite_eq_left h

theorem offVertex_of_mem {S : Set C} {F : N ⥤ C} {T : Type*} (f : OffIndex S F → T) {i : N}
    (h : F.obj i ∈ S) : offVertex S F f i = none := dite_eq_right (not_not.mpr h)

theorem offVertex_ne_none_iff {S : Set C} {F : N ⥤ C} {T : Type*} (f : OffIndex S F → T) {i : N} :
    offVertex S F f i ≠ none ↔ F.obj i ∉ S := by
  by_cases h : F.obj i ∈ S
  · simp [offVertex_of_mem f h, h]
  · simp [offVertex_of_notMem f h, h]

theorem map_offVertex {S : Set C} {F : N ⥤ C} {T T' : Type*} (f : OffIndex S F → T) (g : T → T')
    (i : N) : (offVertex S F f i).map g = offVertex S F (g ∘ f) i := by
  by_cases h : F.obj i ∈ S
  · rw [offVertex_of_mem f h, offVertex_of_mem _ h]
    rfl
  · rw [offVertex_of_notMem f h, offVertex_of_notMem _ h]
    rfl

theorem offVertex_comp {S : Set C} (θ : N' →o N) {F : N ⥤ C} {T : Type*} (f : OffIndex S F → T)
    (i : N') : offVertex S (θ.monotone.functor ⋙ F) (f ∘ offMap S θ F) i =
      offVertex S F f (θ i) := rfl

end OffChain

/-! ### Chains with a terminal object -/

section Cone

variable {C : Type u} [Category.{v} C] {t : C} (ht : IsTerminal t) {N L : Type*} [PartialOrder N]
  [PartialOrder L]

/-- The chain given by a chain of `C ∖ t` and by the terminal object `t`. -/
def coneChain (A : L ⥤ Deletion C {t}) : L ⊕ₗ PUnit.{1} ⥤ C :=
  lexFunctor (A ⋙ ObjectProperty.ι _) ((Functor.const _).obj t) (fun _ _ => ht.from _)
    fun _ _ => ht.hom_ext _ _

theorem lexInl_coneChain (A : L ⥤ Deletion C {t}) :
    (lexInl L PUnit.{1}).monotone.functor ⋙ coneChain ht A = A ⋙ ObjectProperty.ι _ :=
  lexInl_lexFunctor _ _ _ fun _ _ => ht.hom_ext _ _

theorem coneChain_obj_inr (A : L ⥤ Deletion C {t}) (x : PUnit) :
    (coneChain ht A).obj (Sum.inrₗ x) = t := rfl

theorem coneChain_obj_inl_ne (A : L ⥤ Deletion C {t}) (l : L) :
    (coneChain ht A).obj (Sum.inlₗ l) ∉ ({t} : Set C) := (A.obj l).2

/-- The part outside `t` of a chain that consists of members of a chain with the terminal object
`t`. -/
theorem exists_offChain_coneChain (A : L ⥤ Deletion C {t}) (θ : N →o L ⊕ₗ PUnit.{1}) :
    ∃ q : OffIndex {t} (θ.monotone.functor ⋙ coneChain ht A) →o L,
      offChain {t} (θ.monotone.functor ⋙ coneChain ht A) = q.monotone.functor ⋙ A ∧
      ∀ i, θ i.1 = Sum.inlₗ (q i) := by
  have h (i : OffIndex {t} (θ.monotone.functor ⋙ coneChain ht A)) : ∃ l, θ i.1 = Sum.inlₗ l := by
    obtain ⟨i, hi⟩ := i
    match hθ : θ i with
    | .inl l => exact ⟨l, rfl⟩
    | .inr x => exact (hi (congrArg (coneChain ht A).obj hθ)).elim
  choose q hq using h
  have hm : Monotone q := fun i j hij => Sum.Lex.inl_le_inl_iff.1
    ((hq i).ge.trans ((θ.monotone hij).trans (hq j).le))
  refine ⟨⟨q, hm⟩, ?_, hq⟩
  refine comp_injective_of_faithful (F := ObjectProperty.ι _)
    (fun _ _ h => ObjectProperty.FullSubcategory.ext h) ?_
  have h1 : (OrderHom.Subtype.val _).monotone.functor ⋙ θ.monotone.functor =
      hm.functor ⋙ (lexInl L PUnit.{1}).monotone.functor := functor_ext_thin hq
  exact (congrArg (· ⋙ coneChain ht A) h1).trans (congrArg (hm.functor ⋙ ·) (lexInl_coneChain ht A))

open Classical in
/-- A chain whose part outside `t` consists of members of the chain `A` consists of members of the
chain given by `A` and `t`. -/
theorem exists_eq_coneChain [IsAcyclicCat C] (A : L ⥤ Deletion C {t}) (F : N ⥤ C)
    (q : OffIndex {t} F →o L) (h : offChain {t} F = q.monotone.functor ⋙ A) :
    ∃ θ : N →o L ⊕ₗ PUnit.{1}, F = θ.monotone.functor ⋙ coneChain ht A := by
  have htop {i j : N} (hij : i ≤ j) (hi : F.obj i = t) : F.obj j = t :=
    IsAcyclicCat.obj_eq (ht.from _) (eqToHom hi.symm ≫ F.map (homOfLE hij))
  let f : N → L ⊕ₗ PUnit.{1} := fun i =>
    if hi : F.obj i ∉ ({t} : Set C) then Sum.inlₗ (q ⟨i, hi⟩) else Sum.inrₗ PUnit.unit
  have hf1 {i : N} (hi : F.obj i ∉ ({t} : Set C)) : f i = Sum.inlₗ (q ⟨i, hi⟩) := dite_eq_left hi
  have hf2 {i : N} (hi : F.obj i = t) : f i = Sum.inrₗ PUnit.unit := dite_eq_right (not_not.mpr hi)
  have hf : Monotone f := fun i j hij => by
    by_cases hj : F.obj j = t
    · rw [hf2 hj]
      match f i with
      | .inl _ => exact Sum.Lex.inl_le_inr _ _
      | .inr _ => exact le_rfl
    · rw [hf1 hj, hf1 fun hi => hj (htop hij hi)]
      exact Sum.Lex.inl_le_inl_iff.2 (q.monotone hij)
  have h1 : (OrderHom.Subtype.val _).monotone.functor ⋙ hf.functor =
      q.monotone.functor ⋙ (lexInl L PUnit.{1}).monotone.functor :=
    functor_ext_thin fun i => hf1 i.2
  have h2 : (OrderHom.Subtype.val fun i => F.obj i ∉ ({t} : Set C)).monotone.functor ⋙ F =
      (OrderHom.Subtype.val _).monotone.functor ⋙ hf.functor ⋙ coneChain ht A :=
    (congrArg (· ⋙ ObjectProperty.ι _) h).trans
      ((congrArg (q.monotone.functor ⋙ ·) (lexInl_coneChain ht A)).symm.trans
        (congrArg (· ⋙ coneChain ht A) h1).symm)
  have hobj (i : N) : F.obj i = (hf.functor ⋙ coneChain ht A).obj i := by
    by_cases hi : F.obj i = t
    · exact hi.trans (congrArg (coneChain ht A).obj (hf2 hi)).symm
    · exact Functor.congr_obj h2 ⟨i, hi⟩
  refine ⟨⟨f, hf⟩, CategoryTheory.Functor.hext hobj fun i j g => ?_⟩
  by_cases hj : F.obj j = t
  · have key {a b a' b' : C} (ha : a = a') (hb : b = b') (hb' : b = t) (p : a ⟶ b) (p' : a' ⟶ b') :
        p ≍ p' := by
      subst ha hb hb'
      exact heq_of_eq (ht.hom_ext _ _)
    exact key (hobj i) (hobj j) hj _ _
  · exact Functor.hcongr_hom h2 (X := ⟨i, fun hi => hj (htop (leOfHom g) hi)⟩) (Y := ⟨j, hj⟩)
      (homOfLE (leOfHom g))

/-- The vertex given by a member of a chain with a terminal object, if it is not this object. -/
def coneVertex {T : Type*} (f : L → T) (x : L ⊕ₗ PUnit.{1}) : Option T :=
  match x with
  | .inl l => some (f l)
  | .inr _ => none

theorem offVertex_coneChain (A : L ⥤ Deletion C {t}) (θ : N →o L ⊕ₗ PUnit.{1}) {T : Type*}
    (f : L → T) {q : OffIndex {t} (θ.monotone.functor ⋙ coneChain ht A) →o L}
    (hq : ∀ i, θ i.1 = Sum.inlₗ (q i)) (i : N) :
    offVertex {t} (θ.monotone.functor ⋙ coneChain ht A) (f ∘ q) i = coneVertex f (θ i) := by
  by_cases h : (θ.monotone.functor ⋙ coneChain ht A).obj i ∈ ({t} : Set C)
  · rw [offVertex_of_mem _ h]
    match hθ : θ i with
    | .inl l => exact (coneChain_obj_inl_ne ht A l (congrArg (coneChain ht A).obj hθ ▸ h)).elim
    | .inr x => rfl
  · rw [offVertex_of_notMem _ h, hq ⟨i, h⟩]
    rfl

omit [PartialOrder L] in
theorem coneVertex_eq_none_iff {T : Type*} (f : L → T) (x : L ⊕ₗ PUnit.{1}) :
    coneVertex f x = none ↔ x = Sum.inrₗ PUnit.unit :=
  match x with
  | .inl _ => iff_of_false (fun h => nomatch h) fun h => nomatch h
  | .inr _ => ⟨fun _ => rfl, fun _ => rfl⟩

theorem isTop_lexInr_punit : IsTop (Sum.inrₗ PUnit.unit : L ⊕ₗ PUnit.{1}) := fun x =>
  match x with
  | .inl _ => Sum.Lex.inl_le_inr _ _
  | .inr _ => le_rfl

theorem isJoinDecomposition_coneVertex {L' T : Type*} [PartialOrder L'] {f : L → T} {g : L' → T}
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ l l', f l ≠ g l')
    (hs : ∀ x, (∃ l, f l = x) ∨ ∃ l, g l = x) :
    IsJoinDecomposition (coneVertex f) (coneVertex g) where
  exists_left := ⟨_, isTop_lexInr_punit, coneVertex_eq_none_iff f⟩
  exists_right := ⟨_, isTop_lexInr_punit, coneVertex_eq_none_iff g⟩
  injective_left {m m' _} h h' := match m, m', h, h' with
    | .inl _, .inl _, h, h' => congrArg _ (hf (Option.some.inj (h.trans h'.symm)))
  injective_right {m m' _} h h' := match m, m', h, h' with
    | .inl _, .inl _, h, h' => congrArg _ (hg (Option.some.inj (h.trans h'.symm)))
  disjoint {m n _} h h' := match m, n, h, h' with
    | .inl l, .inl l', h, h' => hfg l l' (Option.some.inj (h.trans h'.symm))
  exists_eq x := (hs x).imp (fun ⟨l, hl⟩ => ⟨Sum.inlₗ l, congrArg some hl⟩)
    fun ⟨l, hl⟩ => ⟨Sum.inlₗ l, congrArg some hl⟩

end Cone

/-! ### The subdivision of the join -/

section Main

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- The first components of a chain in a full subcategory of `C × D`. -/
abbrev fstChain {N : Type*} [PartialOrder N] {S : Set (C × D)} (F : N ⥤ Deletion (C × D) S) :
    N ⥤ C := F ⋙ ObjectProperty.ι _ ⋙ CategoryTheory.Prod.fst C D

/-- The second components of a chain in a full subcategory of `C × D`. -/
abbrev sndChain {N : Type*} [PartialOrder N] {S : Set (C × D)} (F : N ⥤ Deletion (C × D) S) :
    N ⥤ D := F ⋙ ObjectProperty.ι _ ⋙ CategoryTheory.Prod.snd C D

/-- A chain in a full subcategory of `C × D` is determined by its two components. -/
theorem deletion_prod_functor_ext {N : Type*} [PartialOrder N] {S : Set (C × D)}
    {F F' : N ⥤ Deletion (C × D) S} (h1 : fstChain F = fstChain F')
    (h2 : sndChain F = sndChain F') : F = F' :=
  comp_injective_of_faithful (F := ObjectProperty.ι _)
    (fun _ _ h => ObjectProperty.FullSubcategory.ext h)
    (congrArg₂ (fun G H => Functor.prod' G H) h1 h2)

variable {t : C} {t' : D}

theorem fstChain_notMem_or {N : Type*} [PartialOrder N] (F : N ⥤ Deletion (C × D) {(t, t')})
    (i : N) : (fstChain F).obj i ∉ ({t} : Set C) ∨ (sndChain F).obj i ∉ ({t'} : Set D) := by
  by_contra! h
  exact (F.obj i).2 (Prod.ext h.1 h.2)

variable (t t') in
/-- The data of the map from the nerve of `(C × D) ∖ (t, t')` to the nerve of the stack of `C ∖ t`
and `D ∖ t'`: a pair `(c, d)` is sent to the midpoint of `c` and `d`, where `c` is omitted if it is
`t`, and `d` is omitted if it is `t'`. -/
def productLinkCarrier :
    LinearCarrier (Deletion (C × D) {(t, t')}) (Deletion C {t} ⋆ Deletion D {t'}) where
  K F := OffIndex {t} (fstChain F) ⊕ₗ OffIndex {t'} (sndChain F)
  linearOrder _ := inferInstance
  finite F := inferInstanceAs (Finite (OffIndex {t} (fstChain F) ⊕ OffIndex {t'} (sndChain F)))
  chain F := joinChain (offChain {t} (fstChain F)) (offChain {t'} (sndChain F))
  vertex F i := partialMidpoint (offVertex {t} (fstChain F) Sum.inlₗ i)
    (offVertex {t'} (sndChain F) Sum.inrₗ i)
    ((fstChain_notMem_or F i).imp (offVertex_ne_none_iff _).2 (offVertex_ne_none_iff _).2)
  exists_map θ F := ⟨lexMap (offMap {t} θ (fstChain F)) (offMap {t'} θ (sndChain F)),
    (joinChain_comp (offMap {t} θ (fstChain F)) (offMap {t'} θ (sndChain F))
      (offChain {t} (fstChain F)) (offChain {t'} (sndChain F))).symm, fun i => by
      have h1 := map_offVertex (S := {t}) (F := θ.monotone.functor ⋙ fstChain F) Sum.inlₗ
        (lexMap (offMap {t} θ (fstChain F)) (offMap {t'} θ (sndChain F))) i
      have h2 := map_offVertex (S := {t'}) (F := θ.monotone.functor ⋙ sndChain F) Sum.inrₗ
        (lexMap (offMap {t} θ (fstChain F)) (offMap {t'} θ (sndChain F))) i
      refine (map_partialMidpoint _ _ _ _ ?_).trans (partialMidpoint_congr h1 h2 _ _)
      rw [ne_eq, Option.map_eq_none_iff, ne_eq, Option.map_eq_none_iff]
      exact (fstChain_notMem_or (θ.monotone.functor ⋙ F) i).imp (offVertex_ne_none_iff _).2
        (offVertex_ne_none_iff _).2⟩
  exists_ne_zero F j := match j with
    | .inl i => ⟨i.1, partialMidpoint_ne_zero _ (.inl (offVertex_of_notMem _ i.2))⟩
    | .inr i => ⟨i.1, partialMidpoint_ne_zero _ (.inr (offVertex_of_notMem _ i.2))⟩

/-- The chain of pairs of members of two chains with terminal objects. -/
def pairFunctor (ht : IsTerminal t) (ht' : IsTerminal t') {L L' T : Type*} [PartialOrder L]
    [PartialOrder L'] (A : L ⥤ Deletion C {t}) (B : L' ⥤ Deletion D {t'}) (f : L → T)
    (g : L' → T) : PartialPairs (coneVertex f) (coneVertex g) ⥤ Deletion (C × D) {(t, t')} :=
  ObjectProperty.lift _
    (Functor.prod' ((OrderHom.fst.comp (OrderHom.Subtype.val _)).monotone.functor ⋙ coneChain ht A)
      ((OrderHom.snd.comp (OrderHom.Subtype.val _)).monotone.functor ⋙ coneChain ht' B))
    fun p h => match p, h with
      | ⟨(.inl l, _), _⟩, h => coneChain_obj_inl_ne ht A l (congrArg Prod.fst h)
      | ⟨(_, .inl l), _⟩, h => coneChain_obj_inl_ne ht' B l (congrArg Prod.snd h)
      | ⟨(.inr _, .inr _), hp⟩, _ => hp.elim (· rfl) (· rfl)

/-- **The nerve of a product without its terminal object is a subdivision of a join.** For acyclic
categories `C` and `D` with terminal objects `t` and `t'` the map from the nerve of
`(C × D) ∖ (t, t')` to the nerve of the stack of `C ∖ t` and `D ∖ t'` is a homeomorphism. -/
theorem isHomeomorph_productLinkCarrier [IsAcyclicCat C] [IsAcyclicCat D] (ht : IsTerminal t)
    (ht' : IsTerminal t') : IsHomeomorph (productLinkCarrier t t').map := by
  refine (productLinkCarrier t t').isHomeomorph_of_orderIso fun n y _ => ?_
  obtain ⟨L, L', _, _, e, A, B, hy⟩ := exists_joinChain_eq y
  have : Finite (L ⊕ₗ L') := Finite.of_equiv _ e.toEquiv
  have : Finite L := Finite.of_injective (Sum.inlₗ : L → L ⊕ₗ L') Sum.inl_injective
  have : Finite L' := Finite.of_injective (Sum.inrₗ : L' → L ⊕ₗ L') Sum.inr_injective
  have : Finite (L ⊕ₗ PUnit.{1}) := inferInstanceAs (Finite (L ⊕ PUnit.{1}))
  have : Finite (L' ⊕ₗ PUnit.{1}) := inferInstanceAs (Finite (L' ⊕ PUnit.{1}))
  have H : IsJoinDecomposition (coneVertex (Sum.inlₗ : L → L ⊕ₗ L'))
      (coneVertex (Sum.inrₗ : L' → L ⊕ₗ L')) := isJoinDecomposition_coneVertex Sum.inl_injective
    Sum.inr_injective (fun _ _ => Sum.inl_ne_inr) fun x => match x with
      | .inl l => .inl ⟨l, rfl⟩
      | .inr l => .inr ⟨l, rfl⟩
  refine ⟨L ⊕ₗ L', inferInstance, e, joinChain A B, PartialPairs (coneVertex Sum.inlₗ)
    (coneVertex Sum.inrₗ), inferInstance, inferInstance, pairFunctor ht ht' A B _ _, pairMidpoint,
    hy, bijective_affineMapMk_pairMidpoint H, fun k θ => ?_, fun k F q hq => ?_⟩
  · let θ₁ := (OrderHom.fst.comp (OrderHom.Subtype.val _)).comp θ
    let θ₂ := (OrderHom.snd.comp (OrderHom.Subtype.val _)).comp θ
    obtain ⟨q₁, h1, h1'⟩ := exists_offChain_coneChain ht A θ₁
    obtain ⟨q₂, h2, h2'⟩ := exists_offChain_coneChain ht' B θ₂
    refine ⟨lexMap q₁ q₂, ?_, fun i => ?_⟩
    · exact (congrArg₂ joinChain h1 h2).trans (joinChain_comp _ _ _ _).symm
    · have e1 := (map_offVertex (S := {t}) (F := θ₁.monotone.functor ⋙ coneChain ht A) Sum.inlₗ
        (lexMap q₁ q₂) i).trans (offVertex_coneChain ht A θ₁ Sum.inlₗ h1' i)
      have e2 := (map_offVertex (S := {t'}) (F := θ₂.monotone.functor ⋙ coneChain ht' B) Sum.inrₗ
        (lexMap q₁ q₂) i).trans (offVertex_coneChain ht' B θ₂ Sum.inrₗ h2' i)
      refine (map_partialMidpoint _ _ _ _ ?_).trans (partialMidpoint_congr e1 e2 _ (θ i).2)
      exact e1.symm ▸ e2.symm ▸ (θ i).2
  · obtain ⟨q₁, q₂, rfl, h1, h2⟩ := exists_lexMap_of_joinChain_eq hq
    obtain ⟨θ₁, h3⟩ := exists_eq_coneChain ht A (fstChain F) q₁ h1
    obtain ⟨θ₂, h4⟩ := exists_eq_coneChain ht' B (sndChain F) q₂ h2
    have hθ (i : Fin (k + 1)) : coneVertex (Sum.inlₗ : L → L ⊕ₗ L') (θ₁ i) ≠ none ∨
        coneVertex (Sum.inrₗ : L' → L ⊕ₗ L') (θ₂ i) ≠ none := by
      rw [ne_eq, coneVertex_eq_none_iff, ne_eq, coneVertex_eq_none_iff, ← not_and_or]
      intro h
      refine (fstChain_notMem_or F i).elim (· ?_) (· ?_)
      · exact (Functor.congr_obj h3 i).trans (congrArg (coneChain ht A).obj h.1)
      · exact (Functor.congr_obj h4 i).trans (congrArg (coneChain ht' B).obj h.2)
    exact ⟨⟨fun i => ⟨(θ₁ i, θ₂ i), hθ i⟩, fun i j h => ⟨θ₁.monotone h, θ₂.monotone h⟩⟩,
      deletion_prod_functor_ext h3 h4⟩

/-- The homeomorphism from the nerve of `(C × D) ∖ (t, t')` to the nerve of the stack of `C ∖ t` and
`D ∖ t'`, for acyclic categories `C` and `D` with terminal objects `t` and `t'`. -/
def productLinkHomeomorph [IsAcyclicCat C] [IsAcyclicCat D] (ht : IsTerminal t)
    (ht' : IsTerminal t') : |nerve (Deletion (C × D) {(t, t')})| ≃ₜ
      |nerve (Deletion C {t} ⋆ Deletion D {t'})| :=
  (isHomeomorph_productLinkCarrier ht ht').homeomorph

/-- The homeomorphism is a subdivision: it is linear on every closed simplex. -/
theorem isSubdivision_productLinkHomeomorph [IsAcyclicCat C] [IsAcyclicCat D] (ht : IsTerminal t)
    (ht' : IsTerminal t') : IsSubdivision (productLinkHomeomorph ht ht') :=
  (productLinkCarrier t t').isLinearOnSimplices_map

/-- The values of the homeomorphism on the closed simplex given by a chain `F`: the vertex `i` with
`F i = (c, d)` is sent to the midpoint of `c` and `d`, where `c` is omitted if it is `t`, and `d` is
omitted if it is `t'`. -/
theorem productLinkHomeomorph_mk [IsAcyclicCat C] [IsAcyclicCat D] (ht : IsTerminal t)
    (ht' : IsTerminal t') {k : ℕ} (F : Fin (k + 1) ⥤ Deletion (C × D) {(t, t')})
    (x : StdSimplex ℝ (Fin (k + 1))) :
    productLinkHomeomorph ht ht'
        (SSet.toTopObjMk (X := nerve (Deletion (C × D) {(t, t')})) (n := k) F x) =
      nervePoint (joinChain (offChain {t} (fstChain F)) (offChain {t'} (sndChain F)))
        (StdSimplex.affineMapMk (fun i => partialMidpoint (offVertex {t} (fstChain F) Sum.inlₗ i)
          (offVertex {t'} (sndChain F) Sum.inrₗ i)
          ((fstChain_notMem_or F i).imp (offVertex_ne_none_iff _).2
            (offVertex_ne_none_iff _).2)) x) :=
  (productLinkCarrier t t').map_mk F x

end Main

end TopComb.AcyclicCat
