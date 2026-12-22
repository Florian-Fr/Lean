module

public import TopComb.BurnsideRing.CartanContinuousBundle

/-!
# Direct sums of continuous equivariant bundles

Take direct sums on both the underlying family and the ambient representation.
Continuity of the block matrices gives biproducts in the category of bundles.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti
open scoped MonoidalCategory Classical

namespace TopComb.BurnsideRing

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]

namespace ContinuousBundle

variable (E F : ContinuousBundle G X)

/-- The block sum presentation. -/
def directSum : ContinuousBundle G X where
  family := E.family ⊞ F.family
  ambient := E.ambient ⊞ F.ambient
  incl := biprod.desc (E.incl ≫ (fromPointBundle ℂ G X).map biprod.inl)
    (F.incl ≫ (fromPointBundle ℂ G X).map biprod.inr)
  proj := biprod.lift ((fromPointBundle ℂ G X).map biprod.fst ≫ E.proj)
    ((fromPointBundle ℂ G X).map biprod.snd ≫ F.proj)
  retract := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [Category.assoc, Category.id_comp, biprod.inl_desc_assoc,
        biprod.inr_desc_assoc, biprod.lift_fst, biprod.lift_snd] <;>
      rw [← Category.assoc ((fromPointBundle ℂ G X).map _) ((fromPointBundle ℂ G X).map _), ← Functor.map_comp] <;>
      simp only [biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
        Functor.map_zero, zero_comp, comp_zero] <;> simp
  regular := by
    rw [biprod.lift_desc]
    simp only [Category.assoc]
    apply Regular.add
    · have he := E.regular.comp (Regular.constant (X := X)
        (biprod.inl : E.ambient ⟶ E.ambient ⊞ F.ambient))
      rw [Category.assoc] at he
      exact (Regular.constant biprod.fst).comp he
    · have hf := F.regular.comp (Regular.constant (X := X)
        (biprod.inr : F.ambient ⟶ E.ambient ⊞ F.ambient))
      rw [Category.assoc] at hf
      exact (Regular.constant biprod.snd).comp hf

def directSumBicone : BinaryBicone E F where
  pt := directSum E F
  inl := ⟨biprod.inl, by
    change Regular (E.proj ≫ biprod.inl ≫ (directSum E F).incl)
    dsimp only [directSum]
    rw [biprod.inl_desc, ← Category.assoc]
    exact E.regular.comp (Regular.constant biprod.inl)⟩
  inr := ⟨biprod.inr, by
    change Regular (F.proj ≫ biprod.inr ≫ (directSum E F).incl)
    dsimp only [directSum]
    rw [biprod.inr_desc, ← Category.assoc]
    exact F.regular.comp (Regular.constant biprod.inr)⟩
  fst := ⟨biprod.fst, by
    change Regular ((directSum E F).proj ≫ biprod.fst ≫ E.incl)
    dsimp only [directSum]
    rw [biprod.lift_fst_assoc, Category.assoc]
    exact (Regular.constant biprod.fst).comp E.regular⟩
  snd := ⟨biprod.snd, by
    change Regular ((directSum E F).proj ≫ biprod.snd ≫ F.incl)
    dsimp only [directSum]
    rw [biprod.lift_snd_assoc, Category.assoc]
    exact (Regular.constant biprod.snd).comp F.regular⟩
  inl_fst := Subtype.ext biprod.inl_fst
  inl_snd := Subtype.ext biprod.inl_snd
  inr_fst := Subtype.ext biprod.inr_fst
  inr_snd := Subtype.ext biprod.inr_snd

instance : HasBinaryBiproducts (ContinuousBundle G X) where
  has_binary_biproduct E F :=
    hasBinaryBiproduct_of_total (directSumBicone E F) (Subtype.ext (biprod.total (X := E.family) (Y := F.family)))

end ContinuousBundle

end TopComb.BurnsideRing
