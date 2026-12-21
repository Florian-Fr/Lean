module

public import Mathlib.CategoryTheory.Galois.Examples
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import Mathlib.Algebra.Category.Grp.Basic

/-!
# Mackey functors on finite `G`-sets

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II §9, p. 162 (after Dress, 1973). The
category of finite `G`-sets is Mathlib's `Action FintypeCat G`.

* `MackeyFunctor G`: an abelian group `M(S)` for each finite `G`-set `S`, with a covariant
  functor `f ↦ f_*` (`MackeyFunctor.push`) and a contravariant functor `f ↦ f^*`
  (`MackeyFunctor.pull`) agreeing on objects, such that
  - (9.2) for every pullback square of finite `G`-sets, with `F : U → S`, `H : U → T` over
    `h : S → V`, `f : T → V`, `F_* H^* = h^* f_*` (`MackeyFunctor.mackey`);
  - (9.3) the two inclusions `S → S + T ← T` of a coproduct induce an isomorphism
    `M(S + T) ≅ M(S) ⊕ M(T)` (`MackeyFunctor.additive`).
* `MackeyFunctor.covariant`, `MackeyFunctor.contravariant`: the two functors into abelian groups.
* `MackeyFunctor.pull_push_of_mono`: `f^* f_* = id` for injective `f` (from (9.2), p. 166), and
  `MackeyFunctor.push_pull_of_isIso`: `f_* f^* = id` for an isomorphism `f`, so that `f^*` is the
  inverse of `f_*`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace TopComb

universe u v w

/-- **Mackey functors** (tom Dieck, *Transformation Groups*, II (9.2), (9.3), p. 162). A
bifunctor `M = (M_*, M^*)` on the category of finite `G`-sets `Action FintypeCat G`: abelian
groups `M(S)`, homomorphisms `f_* = push f : M(S) → M(T)` (covariant) and
`f^* = pull f : M(T) → M(S)` (contravariant) for `f : S → T`, such that

* (9.2) for each pullback square `F : U → S`, `H : U → T`, `h : S → V`, `f : T → V`
  (`IsPullback F H h f`), `F_* H^* = h^* f_*`;
* (9.3) for each coproduct `S → S + T ← T` (a colimit binary cofan), the two restrictions
  `M(S + T) → M(S) × M(T)` are a bijection. -/
structure MackeyFunctor (G : Type u) [Group G] where
  /-- The value `M(S)` on a finite `G`-set. -/
  obj : Action FintypeCat.{w} G → Type v
  /-- The values are abelian groups. -/
  [addCommGroup : ∀ S, AddCommGroup (obj S)]
  /-- The covariant part `f_*`. -/
  push : ∀ {S T : Action FintypeCat.{w} G}, (S ⟶ T) → obj S →+ obj T
  /-- The contravariant part `f^*`. -/
  pull : ∀ {S T : Action FintypeCat.{w} G}, (S ⟶ T) → obj T →+ obj S
  push_id : ∀ S, push (𝟙 S) = AddMonoidHom.id _
  push_comp : ∀ {S T U} (f : S ⟶ T) (g : T ⟶ U), push (f ≫ g) = (push g).comp (push f)
  pull_id : ∀ S, pull (𝟙 S) = AddMonoidHom.id _
  pull_comp : ∀ {S T U} (f : S ⟶ T) (g : T ⟶ U), pull (f ≫ g) = (pull f).comp (pull g)
  /-- **(9.2)**, the Mackey axiom: `F_* H^* = h^* f_*` for each pullback square. -/
  mackey : ∀ {U S T V : Action FintypeCat.{w} G} {F : U ⟶ S} {H : U ⟶ T} {h : S ⟶ V}
    {f : T ⟶ V}, IsPullback F H h f → (push F).comp (pull H) = (pull h).comp (push f)
  /-- **(9.3)**, additivity: `M(S + T) ≅ M(S) ⊕ M(T)` by the restrictions to the summands. -/
  additive : ∀ {S T : Action FintypeCat.{w} G} (c : BinaryCofan S T), IsColimit c →
    Function.Bijective fun x : obj c.pt => (pull c.inl x, pull c.inr x)

namespace MackeyFunctor

variable {G : Type u} [Group G] (M : MackeyFunctor.{u, v, w} G)

attribute [instance] addCommGroup

theorem push_comp_apply {S T U : Action FintypeCat.{w} G} (f : S ⟶ T) (g : T ⟶ U) (x : M.obj S) :
    M.push (f ≫ g) x = M.push g (M.push f x) := by
  rw [M.push_comp]
  rfl

theorem pull_comp_apply {S T U : Action FintypeCat.{w} G} (f : S ⟶ T) (g : T ⟶ U) (x : M.obj U) :
    M.pull (f ≫ g) x = M.pull f (M.pull g x) := by
  rw [M.pull_comp]
  rfl

@[simp]
theorem push_id_apply (S : Action FintypeCat.{w} G) (x : M.obj S) : M.push (𝟙 S) x = x := by
  rw [M.push_id]
  rfl

@[simp]
theorem pull_id_apply (S : Action FintypeCat.{w} G) (x : M.obj S) : M.pull (𝟙 S) x = x := by
  rw [M.pull_id]
  rfl

/-- The covariant functor `M_*` into abelian groups. -/
def covariant : Action FintypeCat.{w} G ⥤ AddCommGrpCat.{v} where
  obj S := AddCommGrpCat.of (M.obj S)
  map f := AddCommGrpCat.ofHom (M.push f)
  map_id S := by
    ext x
    exact M.push_id_apply S x
  map_comp f g := by
    ext x
    exact M.push_comp_apply f g x

/-- The contravariant functor `M^*` into abelian groups. -/
def contravariant : (Action FintypeCat.{w} G)ᵒᵖ ⥤ AddCommGrpCat.{v} where
  obj S := AddCommGrpCat.of (M.obj S.unop)
  map f := AddCommGrpCat.ofHom (M.pull f.unop)
  map_id S := by
    ext x
    exact M.pull_id_apply S.unop x
  map_comp f g := by
    ext x
    exact M.pull_comp_apply g.unop f.unop x

/-- **`f^* f_* = id` for injective `f`** (tom Dieck, p. 166): the square with `𝟙, 𝟙` over
`f, f` is a pullback for a monomorphism `f`, and (9.2) applies. -/
theorem pull_push_of_mono {S T : Action FintypeCat.{w} G} (f : S ⟶ T) [Mono f] (x : M.obj S) :
    M.pull f (M.push f x) = x := by
  have := DFunLike.congr_fun (M.mackey (IsKernelPair.id_of_mono f)) x
  simpa using this.symm

/-- **`f_* f^* = id` for an isomorphism `f`** (tom Dieck, p. 166), so that `f^*` is the inverse
of `f_*`. -/
theorem push_pull_of_isIso {S T : Action FintypeCat.{w} G} (f : S ⟶ T) [IsIso f] (y : M.obj T) :
    M.push f (M.pull f y) = y := by
  have h : M.push f (M.push (inv f) y) = y := by
    rw [← M.push_comp_apply, IsIso.inv_hom_id, push_id_apply]
  calc M.push f (M.pull f y) = M.push f (M.pull f (M.push f (M.push (inv f) y))) := by rw [h]
    _ = M.push f (M.push (inv f) y) := by rw [M.pull_push_of_mono]
    _ = y := h

end MackeyFunctor

end TopComb
