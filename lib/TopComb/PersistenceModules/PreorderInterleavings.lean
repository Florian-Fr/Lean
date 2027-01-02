module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Order.Category.Preord
public import Mathlib.Order.Hom.Basic

/-!
# Interleavings of functors on a preorder

Let `s : P → P` be a monotone map of a preorder with `p ≤ s p` for all `p` (`Inflation`), for
instance the multiplication by a number `c ≥ 1` on the nonnegative real numbers.

* `InterleavingIndex s`: the preorder of two copies of `P` in which `p` is below `q` in the other
  copy if `s p ≤ q`.
* `IsInterleaved s M N`: the functors `M` and `N` from `P` to a category are `s`-interleaved, that
  is, they are the restrictions of one functor on `InterleavingIndex s` to the two copies of `P`, up
  to isomorphism.
* `IsInterleaved.refl`, `IsInterleaved.symm`, `IsInterleaved.of_iso`, `IsInterleaved.comp`,
  `IsInterleaved.precomp`: basic properties.
* `IsInterleaved.exists_factorization`, `IsInterleaved.finrank_range_le`: the structure map
  `N p → N (s (s p))` factors through `M (s p)`, so for vector spaces its rank is at most the
  dimension of `M (s p)`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace TopComb.PersistenceModules

/-- A monotone map `s` of a preorder to itself with `p ≤ s p` for all `p`. -/
structure Inflation (P : Type*) [Preorder P] extends P →o P where
  le_map (p : P) : p ≤ toFun p

variable {P Q : Type*} [Preorder P] [Preorder Q]

instance : CoeFun (Inflation P) fun _ => P → P := ⟨fun s => s.toOrderHom⟩

theorem Inflation.mono (s : Inflation P) {p q : P} (h : p ≤ q) : s p ≤ s q := s.monotone h

theorem Inflation.le (s : Inflation P) (p : P) : p ≤ s p := s.le_map p

/-- The elements of two copies of a preorder `P`, the index category of `s`-interleavings. -/
@[ext] structure InterleavingIndex (s : Inflation P) where
  /-- The element of `P`. -/
  index : P
  /-- The copy of `P`. -/
  side : Bool

/-- The preorder on two copies of `P`: the copies have the order of `P`, and `p` in one copy is
below `q` in the other copy if `s p ≤ q`. -/
instance (s : Inflation P) : Preorder (InterleavingIndex s) where
  le a b := s a.index ≤ b.index ∨ (a.side = b.side ∧ a.index ≤ b.index)
  le_refl a := Or.inr ⟨rfl, le_rfl⟩
  le_trans a b c := by
    rintro (h | ⟨h, h'⟩) (g | ⟨g, g'⟩)
    · exact Or.inl ((h.trans (s.le _)).trans g)
    · exact Or.inl (h.trans g')
    · exact Or.inl ((s.mono h').trans g)
    · exact Or.inr ⟨h.trans g, h'.trans g'⟩

theorem InterleavingIndex.le_iff {s : Inflation P} {a b : InterleavingIndex s} :
    a ≤ b ↔ s a.index ≤ b.index ∨ (a.side = b.side ∧ a.index ≤ b.index) := Iff.rfl

/-- The inclusion of one of the two copies of `P`. -/
def InterleavingIndex.incl (s : Inflation P) (e : Bool) : P ⥤ InterleavingIndex s :=
  Monotone.functor (f := fun p => ⟨p, e⟩) fun _ _ h => Or.inr ⟨rfl, h⟩

variable {C D : Type*} [Category* C] [Category* D]

/-- Two functors `M` and `N` on `P` are `s`-interleaved if there is a functor on the two copies of
`P` whose restrictions to the copies are isomorphic to `M` and to `N`. -/
def IsInterleaved (s : Inflation P) (M N : P ⥤ C) : Prop :=
  ∃ Z : InterleavingIndex s ⥤ C, Nonempty (InterleavingIndex.incl s false ⋙ Z ≅ M) ∧
    Nonempty (InterleavingIndex.incl s true ⋙ Z ≅ N)

variable {s : Inflation P} {M N M' N' : P ⥤ C}

/-- The projection of the two copies of `P` to `P`. -/
def InterleavingIndex.proj (s : Inflation P) : InterleavingIndex s ⥤ P :=
  Monotone.functor (f := InterleavingIndex.index) fun _ _ h =>
    h.elim (fun h => (s.le _).trans h) And.right

/-- A functor is interleaved with itself. -/
theorem IsInterleaved.refl (s : Inflation P) (M : P ⥤ C) : IsInterleaved s M M :=
  ⟨InterleavingIndex.proj s ⋙ M, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩

/-- The exchange of the two copies of `P`. -/
def InterleavingIndex.swap (s : Inflation P) : InterleavingIndex s ⥤ InterleavingIndex s :=
  Monotone.functor (f := fun a => (⟨a.index, !a.side⟩ : InterleavingIndex s)) fun _ _ h =>
    h.imp id fun h => ⟨congrArg not h.1, h.2⟩

theorem IsInterleaved.symm (h : IsInterleaved s M N) : IsInterleaved s N M := by
  obtain ⟨Z, e, e'⟩ := h
  exact ⟨InterleavingIndex.swap s ⋙ Z, e', e⟩

theorem IsInterleaved.of_iso (h : IsInterleaved s M N) (e : M ≅ M') (e' : N ≅ N') :
    IsInterleaved s M' N' := by
  obtain ⟨Z, ⟨f⟩, ⟨f'⟩⟩ := h
  exact ⟨Z, ⟨f ≪≫ e⟩, ⟨f' ≪≫ e'⟩⟩

/-- A functor `C → D` sends interleaved functors to interleaved functors. -/
theorem IsInterleaved.comp (h : IsInterleaved s M N) (F : C ⥤ D) :
    IsInterleaved s (M ⋙ F) (N ⋙ F) := by
  obtain ⟨Z, ⟨e⟩, ⟨e'⟩⟩ := h
  exact ⟨Z ⋙ F, ⟨Functor.isoWhiskerRight e F⟩, ⟨Functor.isoWhiskerRight e' F⟩⟩

/-- The restrictions of interleaved functors along a monotone map that commutes with the
inflations are interleaved. -/
theorem IsInterleaved.precomp (h : IsInterleaved s M N) {t : Inflation Q} (f : Q →o P)
    (hf : ∀ q, s (f q) ≤ f (t q)) :
    IsInterleaved t (f.monotone.functor ⋙ M) (f.monotone.functor ⋙ N) := by
  obtain ⟨Z, ⟨e⟩, ⟨e'⟩⟩ := h
  have hm : Monotone fun a : InterleavingIndex t => (⟨f a.index, a.side⟩ : InterleavingIndex s) :=
    fun a b h => h.imp (fun h => (hf _).trans (f.monotone h)) fun h => ⟨h.1, f.monotone h.2⟩
  exact ⟨hm.functor ⋙ Z, ⟨Functor.isoWhiskerLeft f.monotone.functor e⟩,
    ⟨Functor.isoWhiskerLeft f.monotone.functor e'⟩⟩

/-- The structure map `N p → N (s (s p))` factors through `M (s p)`. -/
theorem IsInterleaved.exists_factorization (h : IsInterleaved s M N) (p : P) :
    ∃ (f : N.obj p ⟶ M.obj (s p)) (g : M.obj (s p) ⟶ N.obj (s (s p))),
      f ≫ g = N.map (homOfLE ((s.le p).trans (s.le (s p)))) := by
  obtain ⟨Z, ⟨e⟩, ⟨e'⟩⟩ := h
  let a : (InterleavingIndex.incl s true).obj p ⟶ (InterleavingIndex.incl s false).obj (s p) :=
    homOfLE (Or.inl le_rfl)
  let b : (InterleavingIndex.incl s false).obj (s p) ⟶
      (InterleavingIndex.incl s true).obj (s (s p)) := homOfLE (Or.inl le_rfl)
  let m : p ⟶ s (s p) := homOfLE ((s.le p).trans (s.le (s p)))
  refine ⟨e'.inv.app p ≫ Z.map a ≫ e.hom.app (s p), e.inv.app (s p) ≫ Z.map b ≫
    e'.hom.app (s (s p)), ?_⟩
  have h₁ : Z.map a ≫ Z.map b = (InterleavingIndex.incl s true ⋙ Z).map m :=
    (Z.map_comp a b).symm
  have h₂ := e'.hom.naturality m
  calc _ = e'.inv.app p ≫ Z.map a ≫ (e.hom.app (s p) ≫ e.inv.app (s p)) ≫ Z.map b ≫
        e'.hom.app (s (s p)) := by simp only [Category.assoc]
    _ = e'.inv.app p ≫ Z.map a ≫ Z.map b ≫ e'.hom.app (s (s p)) := by
      rw [Iso.hom_inv_id_app]
      exact congrArg (fun x => e'.inv.app p ≫ Z.map a ≫ x) (Category.id_comp _)
    _ = e'.inv.app p ≫ (Z.map a ≫ Z.map b) ≫ e'.hom.app (s (s p)) := by
      rw [Category.assoc]
    _ = e'.inv.app p ≫ e'.hom.app p ≫ N.map m := by rw [h₁, h₂]
    _ = N.map m := by rw [Iso.inv_hom_id_app_assoc]

/-- **The rank of a structure map of a persistence module is at most the dimension of an
interleaved module**: `rank (N p → N (s (s p))) ≤ dim M (s p)`. -/
theorem IsInterleaved.finrank_range_le {k : Type u} [Field k] {M N : P ⥤ ModuleCat.{u} k}
    (h : IsInterleaved s M N) (p : P) [Module.Finite k (M.obj (s p))] :
    Module.finrank k
        (LinearMap.range (N.map (homOfLE ((s.le p).trans (s.le (s p))))).hom) ≤
      Module.finrank k (M.obj (s p)) := by
  obtain ⟨f, g, hfg⟩ := h.exists_factorization p
  rw [← hfg, ModuleCat.hom_comp, LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans (Submodule.finrank_le _)

end TopComb.PersistenceModules
