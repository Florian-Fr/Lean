module

public import TopComb.AcyclicCat.NervePoint
public import TopComb.AcyclicCat.Stack

/-!
# Functors on ordinal sums

A functor on the ordinal sum `K ⊕ₗ L` of two posets is given by functors on `K` and on `L` and by a
compatible family of arrows from the values on `K` to the values on `L`
(`TopComb.AcyclicCat.lexFunctor`). The file also contains the midpoint of two vertices of a simplex.
-/

@[expose] public section

open CategoryTheory Convexity
open scoped CategoryTheory.Join

universe v u v' u'

namespace TopComb.AcyclicCat

variable {C : Type u} [Category.{v} C] {K L : Type*} [PartialOrder K] [PartialOrder L]

/-- The functor from the ordinal sum of two posets to their stack. -/
noncomputable def lexToJoin (K L : Type*) [PartialOrder K] [PartialOrder L] : K ⊕ₗ L ⥤ K ⋆ L where
  obj x := match x with
    | .inl k => .left k
    | .inr l => .right l
  map {x y} f := Nonempty.some (match x, y, f with
    | .inl _, .inl _, f =>
      ⟨(Join.inclLeft K L).map (homOfLE (Sum.Lex.inl_le_inl_iff.1 (leOfHom f)))⟩
    | .inl k, .inr l, _ => ⟨Join.edge k l⟩
    | .inr _, .inl _, f => (Sum.Lex.not_inr_le_inl (leOfHom f)).elim
    | .inr _, .inr _, f =>
      ⟨(Join.inclRight K L).map (homOfLE (Sum.Lex.inr_le_inr_iff.1 (leOfHom f)))⟩)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The arrows from the values of `A` to the values of `B`, as a natural transformation. -/
@[simps]
def lexTransformation (A : K ⥤ C) (B : L ⥤ C) (γ : ∀ k l, A.obj k ⟶ B.obj l)
    (hγ : ∀ {k k' : K} {l l' : L} (f : k ⟶ k') (g : l ⟶ l'), A.map f ≫ γ k' l' = γ k l ≫ B.map g) :
    CategoryTheory.Prod.fst K L ⋙ A ⟶ CategoryTheory.Prod.snd K L ⋙ B where
  app x := γ x.1 x.2
  naturality _ _ f := hγ f.1 f.2

/-- The functor on the ordinal sum `K ⊕ₗ L` given by functors `A` on `K` and `B` on `L` and by a
natural family of arrows `A k ⟶ B l`. -/
noncomputable def lexFunctor (A : K ⥤ C) (B : L ⥤ C) (γ : ∀ k l, A.obj k ⟶ B.obj l)
    (hγ : ∀ {k k' : K} {l l' : L} (f : k ⟶ k') (g : l ⟶ l'), A.map f ≫ γ k' l' = γ k l ≫ B.map g) :
    K ⊕ₗ L ⥤ C :=
  lexToJoin K L ⋙ Join.mkFunctor A B (lexTransformation A B γ hγ)

section

variable (A : K ⥤ C) (B : L ⥤ C) (γ : ∀ k l, A.obj k ⟶ B.obj l)
    (hγ : ∀ {k k' : K} {l l' : L} (f : k ⟶ k') (g : l ⟶ l'), A.map f ≫ γ k' l' = γ k l ≫ B.map g)

@[simp]
theorem lexFunctor_obj_inl (k : K) : (lexFunctor A B γ hγ).obj (Sum.inlₗ k) = A.obj k := rfl

@[simp]
theorem lexFunctor_obj_inr (l : L) : (lexFunctor A B γ hγ).obj (Sum.inrₗ l) = B.obj l := rfl

theorem lexFunctor_map_inl {k k' : K} (f : k ⟶ k') (g : Sum.inlₗ k ⟶ (Sum.inlₗ k' : K ⊕ₗ L)) :
    (lexFunctor A B γ hγ).map g = A.map f :=
  congrArg (Join.mkFunctor A B (lexTransformation A B γ hγ)).map
    (Subsingleton.elim ((lexToJoin K L).map g) ((Join.inclLeft K L).map f))

theorem lexFunctor_map_inr {l l' : L} (f : l ⟶ l') (g : Sum.inrₗ l ⟶ (Sum.inrₗ l' : K ⊕ₗ L)) :
    (lexFunctor A B γ hγ).map g = B.map f :=
  congrArg (Join.mkFunctor A B (lexTransformation A B γ hγ)).map
    (Subsingleton.elim ((lexToJoin K L).map g) ((Join.inclRight K L).map f))

theorem lexFunctor_map_edge {k : K} {l : L} (g : Sum.inlₗ k ⟶ (Sum.inrₗ l : K ⊕ₗ L)) :
    (lexFunctor A B γ hγ).map g = γ k l :=
  congrArg (Join.mkFunctor A B (lexTransformation A B γ hγ)).map
    (Subsingleton.elim ((lexToJoin K L).map g) (Join.edge k l))

end

/-- Functors on an ordinal sum are equal if they agree on the two parts and on the arrows from the
first part to the second one. -/
theorem lex_functor_ext {G H : K ⊕ₗ L ⥤ C} (hl : ∀ k, G.obj (Sum.inlₗ k) = H.obj (Sum.inlₗ k))
    (hr : ∀ l, G.obj (Sum.inrₗ l) = H.obj (Sum.inrₗ l))
    (hll : ∀ (k k' : K) (f : Sum.inlₗ k ⟶ (Sum.inlₗ k' : K ⊕ₗ L)), G.map f ≍ H.map f)
    (hrr : ∀ (l l' : L) (f : Sum.inrₗ l ⟶ (Sum.inrₗ l' : K ⊕ₗ L)), G.map f ≍ H.map f)
    (hlr : ∀ (k : K) (l : L) (f : Sum.inlₗ k ⟶ (Sum.inrₗ l : K ⊕ₗ L)), G.map f ≍ H.map f) :
    G = H := by
  refine CategoryTheory.Functor.hext (fun x => ?_) fun x y f => ?_
  · match x with
    | .inl k => exact hl k
    | .inr l => exact hr l
  · match x, y, f with
    | .inl k, .inl k', f => exact hll k k' f
    | .inl k, .inr l, f => exact hlr k l f
    | .inr l, .inr l', f => exact hrr l l' f
    | .inr _, .inl _, f => exact (Sum.Lex.not_inr_le_inl (leOfHom f)).elim

/-- The ordinal sum of two monotone maps. -/
def lexMap {K' L' : Type*} [PartialOrder K'] [PartialOrder L'] (f : K →o K') (g : L →o L') :
    K ⊕ₗ L →o K' ⊕ₗ L' where
  toFun x := match x with
    | .inl k => Sum.inlₗ (f k)
    | .inr l => Sum.inrₗ (g l)
  monotone' x y h := match x, y, h with
    | .inl _, .inl _, h => Sum.Lex.inl_le_inl_iff.2 (f.monotone (Sum.Lex.inl_le_inl_iff.1 h))
    | .inl _, .inr _, _ => Sum.Lex.inl_le_inr _ _
    | .inr _, .inl _, h => (Sum.Lex.not_inr_le_inl h).elim
    | .inr _, .inr _, h => Sum.Lex.inr_le_inr_iff.2 (g.monotone (Sum.Lex.inr_le_inr_iff.1 h))

@[simp]
theorem lexMap_inl {K' L' : Type*} [PartialOrder K'] [PartialOrder L'] (f : K →o K') (g : L →o L')
    (k : K) : lexMap f g (Sum.inlₗ k) = Sum.inlₗ (f k) := rfl

@[simp]
theorem lexMap_inr {K' L' : Type*} [PartialOrder K'] [PartialOrder L'] (f : K →o K') (g : L →o L')
    (l : L) : lexMap f g (Sum.inrₗ l) = Sum.inrₗ (g l) := rfl

/-- The monotone map on an ordinal sum given by monotone maps on the two parts. -/
def lexDesc {M : Type*} [Preorder M] (f : K →o M) (g : L →o M) (h : ∀ k l, f k ≤ g l) :
    K ⊕ₗ L →o M where
  toFun x := match x with
    | .inl k => f k
    | .inr l => g l
  monotone' x y e := match x, y, e with
    | .inl _, .inl _, e => f.monotone (Sum.Lex.inl_le_inl_iff.1 e)
    | .inl k, .inr l, _ => h k l
    | .inr _, .inl _, e => (Sum.Lex.not_inr_le_inl e).elim
    | .inr _, .inr _, e => g.monotone (Sum.Lex.inr_le_inr_iff.1 e)

@[simp]
theorem lexDesc_inl {M : Type*} [Preorder M] (f : K →o M) (g : L →o M) (h : ∀ k l, f k ≤ g l)
    (k : K) : lexDesc f g h (Sum.inlₗ k) = f k := rfl

@[simp]
theorem lexDesc_inr {M : Type*} [Preorder M] (f : K →o M) (g : L →o M) (h : ∀ k l, f k ≤ g l)
    (l : L) : lexDesc f g h (Sum.inrₗ l) = g l := rfl

/-- The midpoint of two vertices of a simplex. -/
noncomputable def edgeMidpoint {M : Type*} (i j : M) : StdSimplex ℝ M :=
  StdSimplex.duple i j (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

theorem weights_edgeMidpoint {M : Type*} (i j : M) : (edgeMidpoint i j).weights =
    Finsupp.single i (1 / 2 : ℝ) + Finsupp.single j (1 / 2 : ℝ) := rfl

@[simp]
theorem map_edgeMidpoint {M N : Type*} (f : M → N) (i j : M) :
    (edgeMidpoint i j).map f = edgeMidpoint (f i) (f j) := StdSimplex.map_duple _ _ _ _ _ _

theorem edgeMidpoint_ne_zero_left {M : Type*} (i j : M) : (edgeMidpoint i j).weights i ≠ 0 := by
  classical
  rw [weights_edgeMidpoint, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply]
  split_ifs <;> norm_num

theorem edgeMidpoint_ne_zero_right {M : Type*} (i j : M) : (edgeMidpoint i j).weights j ≠ 0 := by
  classical
  rw [weights_edgeMidpoint, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply]
  split_ifs <;> norm_num

end TopComb.AcyclicCat
