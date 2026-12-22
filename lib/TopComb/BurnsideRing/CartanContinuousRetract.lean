module

public import TopComb.BurnsideRing.CartanContinuousK
public import Mathlib.CategoryTheory.Idempotents.FunctorCategories
public import Mathlib.Algebra.Category.FGModuleCat.Abelian

/-!
# Continuous idempotents and complements

Every continuous equivariant idempotent splits in the bundle category.
In particular, every bundle has a complement in its presenting product
bundle. Each K-class can be written as a single bundle minus a product bundle.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti
open scoped MonoidalCategory Classical

namespace TopComb.BurnsideRing

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]

namespace ContinuousBundle

instance : HasZeroObject (ContinuousBundle G X) :=
  ⟨⟨_, (trivial G X).map_isZero (isZero_zero (FDRep ℂ G))⟩⟩

instance : IsIdempotentComplete (ContinuousBundle G X) where
  idempotents_split E f hf := by
    have he : f.val ≫ f.val = f.val := congrArg Subtype.val hf
    obtain ⟨Z, i, p, hi, hp⟩ := IsIdempotentComplete.idempotents_split E.family f.val he
    have hr : Regular (E.proj ≫ f.val ≫ E.incl) := f.property
    let F : ContinuousBundle G X := {
      family := Z
      ambient := E.ambient
      incl := i ≫ E.incl
      proj := E.proj ≫ p
      retract := by rw [Category.assoc, ← Category.assoc E.incl, retract, Category.id_comp, hi]
      regular := by rw [Category.assoc, ← Category.assoc p, hp]; exact hr }
    have hi' : i ∈ homGroup F E := by
      change Regular ((E.proj ≫ p) ≫ i ≫ E.incl)
      rw [Category.assoc, ← Category.assoc p, hp]
      exact hr
    have hp' : p ∈ homGroup E F := by
      change Regular (E.proj ≫ p ≫ i ≫ E.incl)
      rw [← Category.assoc p, hp]
      exact hr
    exact ⟨F, ⟨i, hi'⟩, ⟨p, hp'⟩, Subtype.ext hi, Subtype.ext hp⟩

variable (E : ContinuousBundle G X)

/-- Inclusion into the ambient product bundle. -/
def inclusion : E ⟶ (trivial G X).obj E.ambient :=
  ⟨E.incl, by
    change Regular (E.proj ≫ E.incl ≫ 𝟙 _)
    rw [Category.comp_id]
    exact E.regular⟩

/-- Projection from the ambient product bundle. -/
def projection : (trivial G X).obj E.ambient ⟶ E :=
  ⟨E.proj, by
    change Regular (𝟙 _ ≫ E.proj ≫ E.incl)
    rw [Category.id_comp]
    exact E.regular⟩

theorem inclusion_projection : inclusion E ≫ projection E = 𝟙 E := Subtype.ext E.retract

/-- A split inclusion has a complement in an idempotent-complete additive category. -/
theorem exists_complement_of_retract {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] [IsIdempotentComplete C] {B D : C}
    (i : B ⟶ D) (p : D ⟶ B) (h : i ≫ p = 𝟙 B) :
    ∃ F : C, Nonempty (B ⊞ F ≅ D) := by
  have he : (p ≫ i) ≫ p ≫ i = p ≫ i := by
    rw [Category.assoc, ← Category.assoc i, h, Category.id_comp]
  obtain ⟨F, j, q, hj, hq⟩ := IsIdempotentComplete.idempotents_split D _
    (Idempotents.idem_of_id_sub_idem (p ≫ i) he)
  have hiq : i ≫ q = 0 := by
    calc
      _ = i ≫ (q ≫ j) ≫ q := by rw [Category.assoc q, hj, Category.comp_id]
      _ = 0 := by rw [hq, ← Category.assoc i, Preadditive.comp_sub, ← Category.assoc i, h,
        Category.comp_id, Category.id_comp, sub_self, zero_comp]
  have hjp : j ≫ p = 0 := by
    calc
      _ = j ≫ (q ≫ j) ≫ p := by rw [← Category.assoc j, ← Category.assoc j, hj, Category.id_comp]
      _ = 0 := by rw [hq, Preadditive.sub_comp, Category.assoc p, h, Category.comp_id,
        Category.id_comp, sub_self, comp_zero]
  refine ⟨F, ⟨⟨biprod.desc i j, biprod.lift p q, ?_, ?_⟩⟩⟩
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [h, hj, hiq, hjp]
  · rw [biprod.lift_desc, hq, add_sub_cancel]

theorem exists_complement :
    ∃ F : ContinuousBundle G X, Nonempty (E ⊞ F ≅ (trivial G X).obj E.ambient) :=
  exists_complement_of_retract (inclusion E) (projection E) E.inclusion_projection

end ContinuousBundle

/-- Normal form in the continuous equivariant K-ring. -/
theorem continuousK_exists_bundle_sub_product (x : ContinuousK G X) :
    ∃ (E : ContinuousBundle G X) (V : FDRep ℂ G),
      x = SplitK0.of E - productBundleK G X (SplitK0.of V) := by
  obtain ⟨B, D, rfl⟩ := SplitK0.exists_eq_sub x
  obtain ⟨F, ⟨e⟩⟩ := D.exists_complement
  refine ⟨B ⊞ F, D.ambient, ?_⟩
  rw [productBundleK_of, ← SplitK0.of_congr e, SplitK0.of_biprod, SplitK0.of_biprod,
    add_sub_add_right_eq_sub]

end TopComb.BurnsideRing
