module

public import TopComb.BurnsideRing.CartanContinuousSum
public import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Tensor products of continuous equivariant bundles

Use tensor products of idempotent presentations. Associators, unitors and
the symmetry have constant matrices on the ambient representation spaces.
The faithful functor forgetting continuity checks the coherence identities.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti
open scoped MonoidalCategory Classical

namespace TopComb.BurnsideRing

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]

open MonoidalCategory

theorem Regular.tensor {A B C D : FDRep ℂ G}
    {f : (fromPointBundle ℂ G X).obj A ⟶ (fromPointBundle ℂ G X).obj B}
    {g : (fromPointBundle ℂ G X).obj C ⟶ (fromPointBundle ℂ G X).obj D}
    (hf : Regular f) (hg : Regular g) :
    Regular (V := A ⊗ C) (W := B ⊗ D) (X := X) (f ⊗ₘ g) := by
  unfold Regular at *
  exact MatrixContinuous.tensor hf hg

namespace ContinuousBundle

variable (E F H J : ContinuousBundle G X)

/-- Tensor product with the induced idempotent presentation. -/
def tensor : ContinuousBundle G X where
  family := E.family ⊗ F.family
  ambient := E.ambient ⊗ F.ambient
  incl := E.incl ⊗ₘ F.incl
  proj := E.proj ⊗ₘ F.proj
  retract := by erw [tensorHom_comp_tensorHom, retract, retract, id_tensorHom_id]
  regular := by erw [tensorHom_comp_tensorHom]; exact E.regular.tensor F.regular

variable {E F H J}

/-- The tensor product of two continuous maps of bundles. -/
def tensorMap (f : E ⟶ F) (g : H ⟶ J) : tensor E H ⟶ tensor F J :=
  ⟨f.val ⊗ₘ g.val, by
    change Regular (V := E.ambient ⊗ H.ambient) (W := F.ambient ⊗ J.ambient) (X := X)
      ((E.proj ⊗ₘ H.proj) ≫ (f.val ⊗ₘ g.val) ≫ (F.incl ⊗ₘ J.incl))
    erw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    have hf : Regular (E.proj ≫ f.val ≫ F.incl) := f.property
    have hg : Regular (H.proj ≫ g.val ≫ J.incl) := g.property
    exact hf.tensor hg⟩

/-- Restrict a constant ambient linear isomorphism to an isomorphism of bundles. -/
def liftIso (e : E.family ≅ F.family)
    (b : (fromPointBundle ℂ G X).obj E.ambient ≅ (fromPointBundle ℂ G X).obj F.ambient)
    (hb : Regular b.hom) (hi : Regular b.inv)
    (he : e.hom ≫ F.incl = E.incl ≫ b.hom) : E ≅ F where
  hom := ⟨e.hom, by
    change Regular (E.proj ≫ e.hom ≫ F.incl)
    rw [he, ← Category.assoc]
    exact E.regular.comp hb⟩
  inv := ⟨e.inv, by
    change Regular (F.proj ≫ e.inv ≫ E.incl)
    have h : e.inv ≫ E.incl = F.incl ≫ b.inv := by
      apply (cancel_epi e.hom).mp
      rw [Iso.hom_inv_id_assoc, ← Category.assoc, he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [h, ← Category.assoc]
    exact F.regular.comp hi⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

variable (E F H)

def tensorAssoc : tensor (tensor E F) H ≅ tensor E (tensor F H) := by
  refine liftIso (α_ E.family F.family H.family)
    (α_ ((fromPointBundle ℂ G X).obj E.ambient)
      ((fromPointBundle ℂ G X).obj F.ambient)
      ((fromPointBundle ℂ G X).obj H.ambient)) ?_ ?_ ?_
  · exact MatrixContinuous.const (α_ E.ambient.V F.ambient.V H.ambient.V).hom
  · exact MatrixContinuous.const (α_ E.ambient.V F.ambient.V H.ambient.V).inv
  · exact (associator_naturality E.incl F.incl H.incl).symm

def tensorLeft : tensor ((trivial G X).obj (𝟙_ _)) E ≅ E := by
  refine liftIso (λ_ E.family) (λ_ ((fromPointBundle ℂ G X).obj E.ambient)) ?_ ?_ ?_
  · exact MatrixContinuous.const (λ_ E.ambient.V).hom
  · exact MatrixContinuous.const (λ_ E.ambient.V).inv
  · have he := leftUnitor_naturality E.incl
    rw [← id_tensorHom] at he
    exact he.symm

def tensorRight : tensor E ((trivial G X).obj (𝟙_ _)) ≅ E := by
  refine liftIso (ρ_ E.family) (ρ_ ((fromPointBundle ℂ G X).obj E.ambient)) ?_ ?_ ?_
  · exact MatrixContinuous.const (ρ_ E.ambient.V).hom
  · exact MatrixContinuous.const (ρ_ E.ambient.V).inv
  · have he := rightUnitor_naturality E.incl
    rw [← tensorHom_id] at he
    exact he.symm

def tensorComm : tensor E F ≅ tensor F E := by
  refine liftIso (β_ E.family F.family) (β_ ((fromPointBundle ℂ G X).obj E.ambient)
    ((fromPointBundle ℂ G X).obj F.ambient)) ?_ ?_ ?_
  · exact MatrixContinuous.const (β_ E.ambient.V F.ambient.V).hom
  · exact MatrixContinuous.const (β_ E.ambient.V F.ambient.V).inv
  · exact (BraidedCategory.braiding_naturality E.incl F.incl).symm

end ContinuousBundle

end TopComb.BurnsideRing
