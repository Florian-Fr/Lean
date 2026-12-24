module

public import TopComb.Hocolim.HomotopyColimit
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Arrow pictures and their nerves

An *arrow picture* consists of objects, arrows between them, and a partial rule of composition:
some pairs of arrows `a → b`, `b → c` have a composition `a → c`. A sequence of arrows
`a₀ → a₁ → ⋯ → aₙ` is composable if every subsequence can be composed and the result does not depend
on the order of the compositions. The *nerve* of an arrow picture is the trisp whose `n`-simplices
are the composable sequences of `n` arrows.

## Main definitions and statements

* `TopComb.ArrowPicture`, `TopComb.ArrowPicture.nerve`: arrow pictures and their nerves. An
  `n`-simplex (`TopComb.ArrowPicture.Chain`) is given by objects `a₀, …, aₙ` and an arrow
  `aᵢ → aⱼ` for all `i < j`, compatible with composition;
* `TopComb.ArrowPicture.chainEquiv`: these are the composable sequences of arrows;
* `TopComb.ArrowPicture.ofCategory`, `TopComb.ArrowPicture.nerveOfCategoryIso`: the arrow picture of
  a category; its nerve consists of all simplices of the nerve of the category;
* `TopComb.ArrowPicture.ofPoset`, `TopComb.ArrowPicture.nerveOfPosetIso`: the arrow picture of a
  partially ordered set; its nerve is the trisp of the nerve of the opposite poset;
* `TopComb.ArrowPicture.Diagram`, `TopComb.ArrowPicture.Diagram.toTrisp`: diagrams over an arrow
  picture, and the diagram over the nerve;
* `TopComb.ArrowPicture.functorEquiv`: the diagrams over a category that preserve identities are the
  functors.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 15.1.2.
-/

@[expose] public noncomputable section

universe w v u

open CategoryTheory Opposite Topology

open scoped Simplicial

namespace TopComb

/-- An **arrow picture**: objects, arrows between them, and a partial rule of composition. There may
be several arrows between two objects. -/
structure ArrowPicture where
  /-- The objects. -/
  Obj : Type u
  /-- The arrows between two objects. -/
  Hom : Obj → Obj → Type u
  /-- The composition of the arrows `a → b` and `b → c`, if it is defined. -/
  comp : ∀ {a b c : Obj}, Hom a b → Hom b c → Option (Hom a c)

namespace ArrowPicture

variable (A : ArrowPicture.{u})

/-! ### Composable sequences -/

/-- A sequence of `n` arrows `a₀ → a₁ → ⋯ → aₙ`. -/
structure ArrowSeq (n : ℕ) where
  /-- The objects. -/
  obj : Fin (n + 1) → A.Obj
  /-- The arrows. -/
  arrow : ∀ i : Fin n, A.Hom (obj i.castSucc) (obj i.succ)

variable {A} in
/-- The arrow `γ : aᵢ → aⱼ` is obtained by composing the arrows between `aᵢ` and `aⱼ` in some
order. -/
inductive ArrowSeq.IsComposite {n : ℕ} (s : A.ArrowSeq n) :
    ∀ i j : Fin (n + 1), A.Hom (s.obj i) (s.obj j) → Prop where
  /-- An arrow of the sequence. -/
  | arrow (i : Fin n) : s.IsComposite i.castSucc i.succ (s.arrow i)
  /-- The composition of two arrows that have been obtained. -/
  | comp {i j k : Fin (n + 1)} {α : A.Hom (s.obj i) (s.obj j)} {β : A.Hom (s.obj j) (s.obj k)}
      {γ : A.Hom (s.obj i) (s.obj k)} (hα : s.IsComposite i j α) (hβ : s.IsComposite j k β)
      (h : A.comp α β = some γ) : s.IsComposite i k γ

variable {A} in
/-- A sequence of arrows is **composable** if any subsequence can be composed, whatever the order of
the compositions, and the result does not depend on the order. -/
structure ArrowSeq.IsComposable {n : ℕ} (s : A.ArrowSeq n) : Prop where
  /-- Whenever two adjacent subsequences have been composed, the results can be composed. -/
  exists_comp : ∀ {i j k : Fin (n + 1)} {α : A.Hom (s.obj i) (s.obj j)}
    {β : A.Hom (s.obj j) (s.obj k)}, s.IsComposite i j α → s.IsComposite j k β →
      ∃ γ, A.comp α β = some γ
  /-- The result does not depend on the order of the compositions. -/
  unique : ∀ {i j : Fin (n + 1)} {α β : A.Hom (s.obj i) (s.obj j)}, s.IsComposite i j α →
    s.IsComposite i j β → α = β

/-- A composable sequence with all its compositions: objects `a₀, …, aₙ` and an arrow `aᵢ → aⱼ` for
all `i < j`, compatible with the composition. -/
@[ext]
structure Chain (n : ℕ) where
  /-- The objects. -/
  obj : Fin (n + 1) → A.Obj
  /-- The arrows. -/
  hom : ∀ i j, i < j → A.Hom (obj i) (obj j)
  /-- The arrows are compatible with the composition. -/
  comp : ∀ i j k (hij : i < j) (hjk : j < k),
    A.comp (hom i j hij) (hom j k hjk) = some (hom i k (hij.trans hjk))

variable {A}

theorem ArrowSeq.IsComposite.lt {n : ℕ} {s : A.ArrowSeq n} {i j : Fin (n + 1)}
    {γ : A.Hom (s.obj i) (s.obj j)} (h : s.IsComposite i j γ) : i < j := by
  induction h with
  | arrow i => exact i.castSucc_lt_succ
  | comp _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The sequence of arrows between neighbours. -/
def Chain.toSeq {n : ℕ} (c : A.Chain n) : A.ArrowSeq n :=
  ⟨c.obj, fun i => c.hom _ _ i.castSucc_lt_succ⟩

theorem Chain.eq_hom_of_isComposite {n : ℕ} (c : A.Chain n) {i j : Fin (n + 1)}
    {γ : A.Hom (c.toSeq.obj i) (c.toSeq.obj j)} (h : c.toSeq.IsComposite i j γ) (hij : i < j) :
    γ = c.hom i j hij := by
  induction h with
  | arrow i => rfl
  | comp hα hβ h ih₁ ih₂ =>
    rw [ih₁ hα.lt, ih₂ hβ.lt] at h
    exact Option.some.inj (h.symm.trans (c.comp _ _ _ hα.lt hβ.lt))

theorem ArrowSeq.exists_isComposite {n : ℕ} {s : A.ArrowSeq n} (hs : s.IsComposable)
    {i j : Fin (n + 1)} (h : i < j) : ∃ γ, s.IsComposite i j γ := by
  induction j using Fin.induction with
  | zero => exact absurd h (Fin.not_lt_zero i)
  | succ j ih =>
    obtain h | rfl := (Fin.le_castSucc_iff.mpr h).lt_or_eq
    · obtain ⟨α, hα⟩ := ih h
      obtain ⟨γ, hγ⟩ := hs.exists_comp hα (.arrow j)
      exact ⟨γ, .comp hα (.arrow j) hγ⟩
    · exact ⟨_, .arrow j⟩

theorem Chain.isComposable_toSeq {n : ℕ} (c : A.Chain n) : c.toSeq.IsComposable where
  exists_comp hα hβ := by
    rw [c.eq_hom_of_isComposite hα hα.lt, c.eq_hom_of_isComposite hβ hβ.lt]
    exact ⟨_, c.comp _ _ _ hα.lt hβ.lt⟩
  unique hα hβ :=
    (c.eq_hom_of_isComposite hα hα.lt).trans (c.eq_hom_of_isComposite hβ hα.lt).symm

theorem Chain.toSeq_injective {n : ℕ} : Function.Injective (Chain.toSeq (A := A) (n := n)) := by
  rintro ⟨o, f, hf⟩ ⟨o', g, hg⟩ h
  obtain rfl : o = o' := congrArg ArrowSeq.obj h
  have h' := eq_of_heq (ArrowSeq.mk.inj h).2
  have key : ∀ {a b : ∀ i : Fin n, A.Hom (o i.castSucc) (o i.succ)} (_ : a = b)
      {i j : Fin (n + 1)} {γ : A.Hom (o i) (o j)}, (ArrowSeq.mk o a).IsComposite i j γ →
        (ArrowSeq.mk o b).IsComposite i j γ := by
    rintro a _ rfl i j γ h
    exact h
  obtain rfl : f = g := by
    funext i j hij
    obtain ⟨γ, hγ⟩ := ArrowSeq.exists_isComposite (Chain.isComposable_toSeq ⟨o, f, hf⟩) hij
    refine (Chain.eq_hom_of_isComposite ⟨o, f, hf⟩ hγ hij).symm.trans ?_
    exact Chain.eq_hom_of_isComposite ⟨o, g, hg⟩ (key h' hγ) hij
  rfl

/-- **The simplices of the nerve are the composable sequences of arrows.** -/
def chainEquiv (n : ℕ) : A.Chain n ≃ {s : A.ArrowSeq n // s.IsComposable} :=
  Equiv.ofBijective (fun c => ⟨c.toSeq, c.isComposable_toSeq⟩)
    ⟨fun _ _ h => Chain.toSeq_injective (congrArg Subtype.val h), fun ⟨s, hs⟩ => by
      let f (i j : Fin (n + 1)) (h : i < j) := (ArrowSeq.exists_isComposite hs h).choose
      have hf (i j) (h : i < j) : s.IsComposite i j (f i j h) :=
        (ArrowSeq.exists_isComposite hs h).choose_spec
      refine ⟨⟨s.obj, f, fun i j k hij hjk => ?_⟩, Subtype.ext ?_⟩
      · obtain ⟨γ, hγ⟩ := hs.exists_comp (hf i j hij) (hf j k hjk)
        rw [hγ, hs.unique (.comp (hf i j hij) (hf j k hjk) hγ) (hf i k (hij.trans hjk))]
      · exact congrArg (ArrowSeq.mk s.obj) (funext fun i =>
          hs.unique (hf _ _ i.castSucc_lt_succ) (.arrow i))⟩

@[simp]
theorem chainEquiv_apply_coe {n : ℕ} (c : A.Chain n) : (chainEquiv n c).1 = c.toSeq := rfl

/-! ### The nerve -/

/-- The subsequence of a composable sequence, with the composed arrows. -/
def Chain.face {m n : ℕ} (f : Fin (m + 1) ↪o Fin (n + 1)) (c : A.Chain n) : A.Chain m where
  obj i := c.obj (f i)
  hom i j h := c.hom (f i) (f j) (f.strictMono h)
  comp _ _ _ _ _ := c.comp _ _ _ _ _

variable (A) in
/-- **The nerve of an arrow picture**: the trisp whose `n`-simplices are the composable sequences of
`n` arrows; the faces are given by skipping objects and composing. -/
def nerve : GluingData.{u} :=
  GluingData.ofFaces A.Chain Chain.face (fun _ _ _ => rfl) fun _ => rfl

theorem nerve_map {m n : ℕ} (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (c : A.Chain n) :
    (A.nerve.map f.op c : A.Chain m) = c.face (SemiSimplexCategory.homEquiv f) := rfl

theorem nerve_vertex_obj {n : ℕ} (c : A.Chain n) (i : Fin (n + 1)) (j : Fin 1) :
    (GluingData.vertex (S := A.nerve) c i : A.Chain 0).obj j = c.obj i := by
  obtain rfl := Subsingleton.elim j 0
  exact congrArg c.obj (congrArg (fun f : Fin 1 ↪o Fin (n + 1) => f 0)
    (Equiv.apply_symm_apply SemiSimplexCategory.homEquiv _))

theorem Chain.ext_zero {c c' : A.Chain 0} (h : c.obj 0 = c'.obj 0) : c = c' := by
  obtain ⟨o, f, hf⟩ := c
  obtain ⟨o', g, hg⟩ := c'
  obtain rfl : o = o' := funext fun i => by
    obtain rfl := Fin.eq_zero i
    exact h
  obtain rfl : f = g := funext fun i => funext fun j => funext fun hij =>
    absurd hij (Subsingleton.elim (α := Fin 1) i j ▸ lt_irrefl _)
  rfl

/-- The vertex of the nerve given by an object. -/
def vertexOf (a : A.Obj) : A.nerve.Simplex 0 :=
  (⟨fun _ => a, fun i j hij => absurd hij (Subsingleton.elim (α := Fin 1) i j ▸ lt_irrefl _),
    fun i j _ hij => absurd hij (Subsingleton.elim (α := Fin 1) i j ▸ lt_irrefl _)⟩ : A.Chain 0)

/-- **The vertices of the nerve are the objects.** -/
def vertexEquiv : A.Obj ≃ A.nerve.Simplex 0 where
  toFun := vertexOf
  invFun (c : A.Chain 0) := c.obj 0
  left_inv _ := rfl
  right_inv _ := Chain.ext_zero rfl

theorem vertex_eq_vertexOf {n : ℕ} (c : A.Chain n) (i : Fin (n + 1)) :
    GluingData.vertex (S := A.nerve) c i = vertexOf (c.obj i) :=
  Chain.ext_zero (nerve_vertex_obj c i 0)

/-- The edge of the nerve given by an arrow, as a chain. -/
def arrowChain {a b : A.Obj} (α : A.Hom a b) : A.Chain 1 where
  obj := ![a, b]
  hom i j h := match i, j, h with
    | 0, 1, _ => α
    | 0, 0, h => absurd h (lt_irrefl _)
    | 1, 0, h => absurd h (by decide)
    | 1, 1, h => absurd h (lt_irrefl _)
  comp i j k hij hjk := by omega

/-- **The edge of the nerve given by an arrow.** -/
def arrowEdge {a b : A.Obj} (α : A.Hom a b) : A.nerve.Edge (vertexOf a) (vertexOf b) :=
  ⟨arrowChain α, vertex_eq_vertexOf (arrowChain α) 0, vertex_eq_vertexOf (arrowChain α) 1⟩

theorem arrowChain_hom (c : A.Chain 1) : arrowChain (c.hom 0 1 Fin.zero_lt_one) = c := by
  apply Chain.toSeq_injective
  obtain ⟨o, f, hf⟩ := c
  have : ∃ a b, o = ![a, b] := ⟨o 0, o 1, by ext i; fin_cases i <;> rfl⟩
  obtain ⟨a, b, rfl⟩ := this
  refine congrArg (ArrowSeq.mk _) (funext fun i => ?_)
  obtain rfl := Subsingleton.elim i 0
  rfl

variable (A) in
/-- **The edges of the nerve are the arrows.** -/
def edgeEquiv : (Σ a b : A.Obj, A.Hom a b) ≃ A.nerve.Simplex 1 where
  toFun e := arrowChain e.2.2
  invFun (c : A.Chain 1) := ⟨c.obj 0, c.obj 1, c.hom 0 1 Fin.zero_lt_one⟩
  left_inv _ := rfl
  right_inv c := arrowChain_hom c

/-! ### The arrow picture of a category -/

section Category

variable (C : Type u) [SmallCategory C]

/-- **The arrow picture of a small category**: all morphisms are arrows, and all compositions are
defined. -/
@[simps]
def ofCategory : ArrowPicture.{u} where
  Obj := C
  Hom a b := a ⟶ b
  comp f g := some (f ≫ g)

variable {C}

/-- The functor from the totally ordered set `0 < ⋯ < n` with given values on the strict
inequalities. -/
def functorOfStrict {n : ℕ} (o : Fin (n + 1) → C) (m : ∀ i j, i < j → (o i ⟶ o j))
    (hm : ∀ i j k (hij : i < j) (hjk : j < k), m i j hij ≫ m j k hjk = m i k (hij.trans hjk)) :
    Fin (n + 1) ⥤ C where
  obj := o
  map {i j} f := if h : i = j then eqToHom (congrArg o h) else
    m i j (lt_of_le_of_ne (leOfHom f) h)
  map_id i := by rw [dite_eq_left rfl, eqToHom_refl]
  map_comp {i j k} f g := by
    obtain rfl | hij := (leOfHom f).eq_or_lt
    · rw [dite_eq_left (rfl : i = i), eqToHom_refl, Category.id_comp]
    obtain rfl | hjk := (leOfHom g).eq_or_lt
    · rw [dite_eq_left (rfl : j = j), eqToHom_refl, Category.comp_id]
    rw [dite_eq_right hij.ne, dite_eq_right hjk.ne, dite_eq_right (hij.trans hjk).ne, hm]

theorem functorOfStrict_map {n : ℕ} (o : Fin (n + 1) → C) (m : ∀ i j, i < j → (o i ⟶ o j))
    (hm : ∀ i j k (hij : i < j) (hjk : j < k), m i j hij ≫ m j k hjk = m i k (hij.trans hjk))
    {i j : Fin (n + 1)} (h : i < j) : (functorOfStrict o m hm).map (homOfLE h.le) = m i j h :=
  dite_eq_right h.ne

/-- The composable sequences in a category are the functors from `0 < ⋯ < n`. -/
def chainFunctorEquiv (n : ℕ) : (ofCategory C).Chain n ≃ (Fin (n + 1) ⥤ C) where
  toFun c := functorOfStrict (C := C) c.obj c.hom fun i j k hij hjk =>
    Option.some.inj (c.comp i j k hij hjk)
  invFun F := ⟨F.obj, fun _ _ h => F.map (homOfLE h.le), fun _ _ _ _ _ =>
    congrArg some (F.map_comp _ _).symm⟩
  left_inv c := by
    refine Chain.toSeq_injective (congrArg (ArrowSeq.mk c.obj) (funext fun i => ?_))
    exact functorOfStrict_map (C := C) c.obj c.hom
      (fun i j k hij hjk => Option.some.inj (c.comp i j k hij hjk)) i.castSucc_lt_succ
  right_inv F := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    obtain rfl | h := (leOfHom f).eq_or_lt
    · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      exact (CategoryTheory.Functor.map_id _ _).trans (F.map_id _).symm
    · exact functorOfStrict_map (C := C) F.obj _ _ h

theorem chain_face_eq {m n : ℕ} (F : Fin (n + 1) ⥤ C) (f : Fin (m + 1) ↪o Fin (n + 1)) :
    (chainFunctorEquiv m).symm (f.monotone.functor ⋙ F) =
      Chain.face f ((chainFunctorEquiv n).symm F) := rfl

variable (C) in
/-- **The nerve of the arrow picture of a category** consists of all simplices, degenerate or not,
of the nerve of the category. -/
def nerveOfCategoryIso : (ofCategory C).nerve ≅ GluingData.restrict (CategoryTheory.nerve C) :=
  (NatIso.ofComponents (F := GluingData.restrict (CategoryTheory.nerve C))
    (G := (ofCategory C).nerve) (fun n => (chainFunctorEquiv n.unop.len).symm.toIso)
    fun {n m} f => by
      ext F
      exact chain_face_eq F _).symm

end Category

/-! ### The arrow picture of a partially ordered set -/

section Poset

variable (P : Type u) [PartialOrder P]

/-- **The arrow picture of a partially ordered set**: there is one arrow `x → y` for `x > y`, and
all compositions are defined. -/
@[simps]
def ofPoset : ArrowPicture.{u} where
  Obj := P
  Hom x y := ULift (PLift (y < x))
  comp f g := some ⟨⟨g.down.down.trans f.down.down⟩⟩

variable {P}

/-- The composable sequences are the strictly decreasing sequences. -/
def posetChainEquiv (n : ℕ) :
    (ofPoset P).Chain n ≃ {v : Fin (n + 1) → Pᵒᵈ // StrictMono v} where
  toFun c := ⟨fun i => OrderDual.toDual (c.obj i), fun i j h => (c.hom i j h).down.down⟩
  invFun v := ⟨fun i => OrderDual.ofDual (v.1 i), fun _ _ h => ⟨⟨v.2 h⟩⟩, fun _ _ _ _ _ => rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The nondegenerate simplices of the nerve of a poset are the strictly increasing sequences. -/
def nondegenerateEquiv (Q : Type u) [PartialOrder Q] (n : ℕ) :
    (gluingData (CategoryTheory.nerve Q)).Simplex n ≃ {v : Fin (n + 1) → Q // StrictMono v} where
  toFun x := ⟨(GluingData.val x).obj,
    (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mp (GluingData.val_mem_nonDegenerate x)⟩
  invFun v := GluingData.ofNonDegenerate (n := n) v.2.monotone.functor
    ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mpr v.2)
  left_inv _ := GluingData.val_injective
    (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _)
  right_inv _ := rfl

variable (P) in
/-- **The nerve of the arrow picture of a poset** is the trisp of the nerve of the opposite poset,
whose simplices are the chains. -/
def nerveOfPosetIso : (ofPoset P).nerve ≅ gluingData (CategoryTheory.nerve Pᵒᵈ) :=
  (NatIso.ofComponents (F := gluingData (CategoryTheory.nerve Pᵒᵈ)) (G := (ofPoset P).nerve)
    (fun n => ((nondegenerateEquiv Pᵒᵈ n.unop.len).trans
      (posetChainEquiv n.unop.len).symm).toIso)
    fun {n m} f => by
      ext x
      refine (posetChainEquiv m.unop.len).injective (Subtype.ext (funext fun i => ?_))
      exact congrArg (fun y : (CategoryTheory.nerve Pᵒᵈ) _⦋m.unop.len⦌ => y.obj i)
        (GluingData.val_face (X := CategoryTheory.nerve Pᵒᵈ) (m := m.unop.len) (n := n.unop.len)
          (GluingData.operator f.unop) x)).symm

end Poset

/-! ### Diagrams over arrow pictures -/

/-- A **diagram over an arrow picture** with values in a category: an object for every object and a
morphism for every arrow, compatible with the compositions that are defined. -/
structure Diagram (A : ArrowPicture.{u}) (C : Type v) [Category.{w} C] where
  /-- The object at an object of the picture. -/
  obj : A.Obj → C
  /-- The morphism of an arrow. -/
  map : ∀ {a b : A.Obj}, A.Hom a b → (obj a ⟶ obj b)
  /-- The morphisms are compatible with the compositions that are defined. -/
  map_comp : ∀ {a b c : A.Obj} {α : A.Hom a b} {β : A.Hom b c} {γ : A.Hom a c},
    A.comp α β = some γ → map α ≫ map β = map γ

namespace Diagram

variable {C : Type v} [Category.{w} C]

theorem map_congr (D : A.Diagram C) {n : ℕ} (c : A.Chain n) {i i' j j' : Fin (n + 1)}
    (hi : i = i') (hj : j = j') (h : i < j) (h' : i' < j') :
    D.map (c.hom i j h) = eqToHom (congrArg (fun i => D.obj (c.obj i)) hi) ≫
      D.map (c.hom i' j' h') ≫ eqToHom (congrArg (fun i => D.obj (c.obj i)) hj.symm) := by
  subst hi hj
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

theorem conj_conj {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (p : X₁ = X₂) (q : X₂ = X₃) (f : X₃ ⟶ Y₃) (r : Y₃ = Y₂)
    (s : Y₂ = Y₁) : eqToHom p ≫ (eqToHom q ≫ f ≫ eqToHom r) ≫ eqToHom s =
      eqToHom (p.trans q) ≫ f ≫ eqToHom (r.trans s) := by
  subst p q r s
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

theorem conj_comp {X X' Y Y' Z Z' : C} (p : X' = X) (f : X ⟶ Y) (q : Y = Y') (q' : Y' = Y)
    (g : Y ⟶ Z) (r : Z = Z') : (eqToHom p ≫ f ≫ eqToHom q) ≫ eqToHom q' ≫ g ≫ eqToHom r =
      eqToHom p ≫ (f ≫ g) ≫ eqToHom r := by
  subst p q r
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The morphism of an edge of the nerve. -/
def edgeMap (D : A.Diagram C) {v w : A.nerve.Simplex 0} (e : A.nerve.Edge v w) :
    D.obj (Chain.obj v 0) ⟶ D.obj (Chain.obj w 0) :=
  eqToHom (congrArg (fun c : A.Chain 0 => D.obj (c.obj 0))
      (e.2.1.symm.trans (vertex_eq_vertexOf e.1 0))) ≫
    D.map (Chain.hom e.1 0 1 Fin.zero_lt_one) ≫
      eqToHom (congrArg (fun c : A.Chain 0 => D.obj (c.obj 0))
        ((vertex_eq_vertexOf e.1 1).symm.trans e.2.2))

theorem edgeMap_edge (D : A.Diagram C) {n : ℕ} (s : A.Chain n) {i j : Fin (n + 1)} (h : i < j)
    {v w : A.nerve.Simplex 0} (hv : GluingData.vertex (S := A.nerve) s i = v)
    (hw : GluingData.vertex (S := A.nerve) s j = w) :
    D.edgeMap (GluingData.edge (S := A.nerve) s h hv hw) =
      eqToHom (congrArg (fun c : A.Chain 0 => D.obj (c.obj 0))
        (hv.symm.trans (vertex_eq_vertexOf s i))) ≫ D.map (s.hom i j h) ≫
          eqToHom (congrArg (fun c : A.Chain 0 => D.obj (c.obj 0))
            ((vertex_eq_vertexOf s j).symm.trans hw)) := by
  refine (congrArg (fun f => _ ≫ f ≫ _) (D.map_congr s (GluingData.homEquiv_edgeHom_zero h)
    (GluingData.homEquiv_edgeHom_one h) _ h)).trans ?_
  exact conj_conj _ _ _ _ _

/-- **A diagram over an arrow picture is a diagram over its nerve.** -/
def toTrisp (D : A.Diagram C) : TrispDiagram A.nerve C where
  obj (c : A.Chain 0) := D.obj (c.obj 0)
  map := D.edgeMap
  map_comp (t : A.Chain 2) := by
    refine (congrArg₂ (· ≫ ·) (D.edgeMap_edge t _ _ _) (D.edgeMap_edge t _ _ _)).trans ?_
    refine Eq.trans ?_ (D.edgeMap_edge t _ _ _).symm
    refine (conj_comp _ _ _ _ _ _).trans ?_
    exact congrArg (fun f => _ ≫ f ≫ _) (D.map_comp (t.comp 0 1 2 (by decide) (by decide)))

theorem toTrisp_obj_vertexOf (D : A.Diagram C) (a : A.Obj) : D.toTrisp.obj (vertexOf a) = D.obj a :=
  rfl

@[simp]
theorem toTrisp_map_arrowEdge (D : A.Diagram C) {a b : A.Obj} (α : A.Hom a b) :
    D.toTrisp.map (arrowEdge α) = D.map α :=
  (Category.id_comp _).trans (Category.comp_id _)

/-- The diagram over the arrow picture of a category given by a functor. -/
def ofFunctor {J : Type u} [SmallCategory J] (F : J ⥤ C) : (ofCategory J).Diagram C where
  obj j := F.obj j
  map f := F.map f
  map_comp h := by
    obtain rfl := Option.some.inj h
    exact (F.map_comp _ _).symm

/-- The functor on a small category given by a diagram that preserves identities. -/
def toFunctor {J : Type u} [SmallCategory J] (D : (ofCategory J).Diagram C)
    (hD : ∀ j : J, D.map (a := j) (b := j) (𝟙 j) = 𝟙 _) : J ⥤ C where
  obj j := D.obj j
  map {i j} f := D.map (a := i) (b := j) f
  map_id := hD
  map_comp _ _ := (D.map_comp rfl).symm

end Diagram

/-- **A diagram over a small category that preserves the identities is a functor.** -/
def functorEquiv (J : Type u) [SmallCategory J] (C : Type v) [Category.{w} C] :
    {D : (ofCategory J).Diagram C // ∀ j : J, D.map (a := j) (b := j) (𝟙 j) = 𝟙 _} ≃ (J ⥤ C) where
  toFun D := D.1.toFunctor D.2
  invFun F := ⟨.ofFunctor F, F.map_id⟩
  left_inv _ := rfl
  right_inv _ := rfl

end ArrowPicture

end TopComb
