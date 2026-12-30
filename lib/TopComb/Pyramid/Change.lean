module

public import TopComb.Pyramid.Chain
public import TopComb.BandPairs.Comparison

/-!
# Changing coefficients of the labelled bases along isomorphisms

The first half of extended persistence is absolute homology. The
second half uses relative homology. Transport across the two stage
isomorphisms preserves all three kinds of arrows.
-/

@[expose] public section

noncomputable section

open Module
open scoped Classical

universe u

namespace TopComb.Pyramid

open CategoryTheory TopComb.PersistenceModules

variable {k : Type u} [Field k] {I : Type} {A B C D : I → Prop}
    {V W X Y : ModuleCat.{u} k}

/-- Transport the basis and identify its active labels. -/
def change (F : Frame k V A) (e : V ≅ W) (h : ∀ i, A i ↔ B i) : Frame k W B := by
  obtain rfl : A = B := funext fun i => propext (h i)
  exact ⟨F.basis.map e.toLinearEquiv⟩

theorem change_vec (F : Frame k V A) (e : V ≅ W) (h : ∀ i, A i ↔ B i) (i : I) :
    (change F e h).vec i = e.hom.hom (F.vec i) := by
  obtain rfl : A = B := funext fun i => propext (h i)
  by_cases hi : A i
  · rw [Frame.on _ hi,F.on hi]
    exact Basis.map_apply _ _ _
  rw [Frame.off _ hi,F.off hi,map_zero]

theorem square {E : Frame k V A} {F : Frame k X C} {f : V →ₗ[k] X}
    {e : V ≅ W} {d : X ≅ Y} {g : W →ₗ[k] Y}
    (hf : Carries E F f) (he : d.hom.hom.comp f = g.comp e.hom.hom)
    {ha : ∀ i, A i ↔ B i} {hb : ∀ i, C i ↔ D i} :
    Carries (change E e ha) (change F d hb) g := by
  intro i hi
  rw [change_vec,change_vec,← LinearMap.comp_apply,← he,
    LinearMap.comp_apply,hf i ((ha i).mpr hi)]

/-- Basis decomposition on a whole persistence module, discarding labels
outside the requested homological degree. -/
def decompose {P : Type} [Preorder P] (V : P ⥤ ModuleCat.{u} k)
    (A : I → Prop) (J : I → Set P)
    (F : ∀ x, Frame k (V.obj x) (fun i => A i ∧ x ∈ J i))
    (hf : ∀ ⦃x y⦄ (h : x ≤ y), Carries (F x) (F y) (structureMap V h)) :
    IntervalDecomposition V (fun i : {i // A i} => J i.val) := by
  let e (x : P) : {i // A i ∧ x ∈ J i} ≃ {i : {i // A i} // x ∈ J i.val} :=
    ⟨fun i => ⟨⟨i.val,i.property.1⟩,i.property.2⟩,fun i =>
      ⟨i.val.val,i.val.property,i.property⟩,fun _ => rfl,fun _ => rfl⟩
  refine ⟨fun x => (F x).basis.reindex (e x),?_,?_⟩
  · intro x y h i hx hy
    rw [Basis.reindex_apply,Basis.reindex_apply]
    have t := hf h i.val ⟨i.property,hx⟩
    rw [Frame.on _ ⟨i.property,hx⟩,Frame.on _ ⟨i.property,hy⟩] at t
    exact t
  intro x y h i hx hy
  rw [Basis.reindex_apply]
  have t := hf h i.val ⟨i.property,hx⟩
  rw [Frame.on _ ⟨i.property,hx⟩,Frame.off _ (fun h => hy h.2)] at t
  exact t

end TopComb.Pyramid
