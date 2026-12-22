module

public import TopComb.BurnsideRing.CartanContinuousInverse

/-!
# Comparison of close equivariant idempotents

For idempotents p and q use pq + (1-p)(1-q). This intertwiner is the
identity when p = q. Wherever its determinant is nonzero it restricts to
an isomorphism of the corresponding bundles.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti
open scoped MonoidalCategory Classical

namespace TopComb.BurnsideRing

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]

namespace ContinuousBundle

section Comparison

variable {C : Type*} [Category* C] [Preadditive C] {A B U : C}

def comparison (p q : U ⟶ U) : U ⟶ U := p ≫ q + (𝟙 U - p) ≫ (𝟙 U - q)

theorem comparison_self (p : U ⟶ U) (hp : p ≫ p = p) : comparison p p = 𝟙 U := by
  simp only [comparison, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
    Category.comp_id, hp, sub_self, sub_zero, add_sub_cancel]

theorem comparison_intertwines (p q : U ⟶ U) (hp : p ≫ p = p) (hq : q ≫ q = q) :
    (p ≫ comparison p q) = (comparison p q ≫ q) := by
  have hl : p ≫ (𝟙 U - p) = 0 := by rw [Preadditive.comp_sub, Category.comp_id, hp, sub_self]
  have hr : (𝟙 U - q) ≫ q = 0 := by rw [Preadditive.sub_comp, Category.id_comp, hq, sub_self]
  rw [comparison, Preadditive.comp_add, ← Category.assoc p p, hp,
    ← Category.assoc p (𝟙 U - p), hl, zero_comp, add_zero, Preadditive.add_comp,
    Category.assoc, hq, Category.assoc, hr, comp_zero, add_zero]

omit [Preadditive C] in
theorem restrict_iso {i : A ⟶ U} {p : U ⟶ A} {j : B ⟶ U} {q : U ⟶ B}
    (hi : i ≫ p = 𝟙 A) (hj : j ≫ q = 𝟙 B) (e : U ≅ U)
    (he : (p ≫ i) ≫ e.hom = e.hom ≫ q ≫ j) :
    ∃ b : A ≅ B, b.hom ≫ j = i ≫ e.hom := by
  have h : (i ≫ e.hom ≫ q) ≫ j = i ≫ e.hom := by
    rw [Category.assoc, Category.assoc, ← he, ← Category.assoc, ← Category.assoc i, hi,
      Category.id_comp]
  have he' : (q ≫ j) ≫ e.inv = e.inv ≫ p ≫ i := by
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← he, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have h' : (j ≫ e.inv ≫ p) ≫ i = j ≫ e.inv := by
    rw [Category.assoc, Category.assoc, ← he', ← Category.assoc, ← Category.assoc j, hj,
      Category.id_comp]
  refine ⟨⟨i ≫ e.hom ≫ q, j ≫ e.inv ≫ p, ?_, ?_⟩, h⟩
  · rw [← Category.assoc _ j, h, Category.assoc, Iso.hom_inv_id_assoc, hi]
  · rw [← Category.assoc _ i, h', Category.assoc, Iso.inv_hom_id_assoc, hj]

end Comparison

variable {V : FDRep ℂ G} {p q : (fromPointBundle ℂ G X).obj V ⟶
    (fromPointBundle ℂ G X).obj V}

theorem regular_comparison (hp : Regular p) (hq : Regular q) :
    Regular (comparison p q) := by
  have hid : Regular (𝟙 ((fromPointBundle ℂ G X).obj V)) := MatrixContinuous.const (𝟙 V.V)
  unfold comparison
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact (hp.comp hq).add ((hid.add hp.neg).comp (hid.add hq.neg))

variable {Y : Type*} [TopologicalSpace Y] [MulAction G Y] (E : ContinuousBundle G Y)

/-- The idempotent of a presentation pulled back along a map of G-sets. -/
def pulledProjection (f : X →[G] Y) :
    (fromPointBundle ℂ G X).obj E.ambient ⟶ (fromPointBundle ℂ G X).obj E.ambient :=
  (pullBundle ℂ f).map (E.proj ≫ E.incl)

omit [TopologicalSpace X] in
theorem pulledProjection_idempotent (f : X →[G] Y) :
    pulledProjection E f ≫ pulledProjection E f = pulledProjection E f := by
  unfold pulledProjection
  erw [← Functor.map_comp, idempotent]

theorem regular_pulledProjection (f : X →[G] Y) (hf : Continuous f) :
    Regular (pulledProjection E f) := MatrixContinuous.pull E.regular hf

theorem exists_iso_of_det (f g : X →[G] Y) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, Regular.det (comparison (pulledProjection E f) (pulledProjection E g)) x ≠ 0) :
    Nonempty ((pull f hf).obj E ≅ (pull g hg).obj E) := by
  let t := comparison (pulledProjection E f) (pulledProjection E g)
  have ht : Regular t :=
    regular_comparison (regular_pulledProjection E f hf) (regular_pulledProjection E g hg)
  have : IsIso t := Regular.isIso t h
  let e := asIso t
  have he : Regular e.inv := Regular.inverse t ht h
  obtain ⟨b, hb⟩ := restrict_iso ((pull f hf).obj E).retract ((pull g hg).obj E).retract
    e (comparison_intertwines _ _ (pulledProjection_idempotent E f)
      (pulledProjection_idempotent E g))
  exact ⟨liftIso b e ht he hb⟩

end ContinuousBundle

end TopComb.BurnsideRing
