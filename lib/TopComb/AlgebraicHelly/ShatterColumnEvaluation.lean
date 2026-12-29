module

public import TopComb.AlgebraicHelly.ShatterBicomplexNaturality
public import TauCeti.Algebra.Homology.Embedding.Restriction.Surjective

/-! # Evaluating a column at its unique diagonal entry

A single-column diagonal is linearly equivalent to the corresponding
coefficient space. The vertical differential and stage morphisms are
transported by this evaluation, and reindexing shifts from total to
vertical cohomological degree.
-/

@[expose] public section
noncomputable section
open CategoryTheory Module HomologicalComplex
universe u v
namespace TopComb.AlgebraicHelly.ShatterDoubleComplex
variable {F : Type u} [Field F] (B : ShatterDoubleComplex.{u,v} F)

/-- Exact evaluation at the single possibly nonzero coordinate. -/
def columnEvalEquivAt (p q n : ℤ) (hn : p+q=n) :
    B.ColumnDiag p n ≃ₗ[F] B.V p q where
  toFun x := x.1 p q
  invFun y := ⟨fun a b => if ha : a=p then if hb : b=q then (by subst a; subst b; exact y) else 0 else 0,by
    constructor
    · intro a b hab
      by_cases ha : a=p
      · subst a
        have hb : b ≠ q := fun h => hab (h ▸ hn)
        simp [hb]
      · simp [ha]
    · intro a b ha
      simp [ha]⟩
  left_inv x := by
    apply Subtype.ext
    funext a b
    by_cases ha : a=p
    · subst a
      by_cases hb : b=q
      · subst b; simp
      · have hx := x.2.1 p b (by omega)
        simp [hb,hx]
    · have hx := x.2.2 a b ha
      simp [ha,hx]
  right_inv y := by simp
  map_add' x y := rfl
  map_smul' a x := rfl

@[simp] theorem columnEvalEquivAt_apply (p q n : ℤ) (hn : p+q=n) (x : B.ColumnDiag p n) :
    B.columnEvalEquivAt p q n hn x = x.1 p q := rfl

/-- Vertical differentiation is ordinary coefficient differentiation
under the diagonal evaluation isomorphisms. -/
theorem columnEvalEquivAt_d (p q n m : ℤ) (hn : p+(q-1)=n) (hm : p+q=m)
    (x : B.ColumnDiag p n) :
    B.columnEvalEquivAt p q m hm ((B.column p).d n m x) =
      B.vertical p q (B.columnEvalEquivAt p (q-1) n hn x) := by
  change ((B.column p).d n m x).1 p q = B.vertical p q (x.1 p (q-1))
  have hh := B.column_d_apply p (n := n) (m := m) (by omega) x
  exact congrFun (congrFun hh p) q

/-- Horizontal differentiation between consecutive columns is ordinary
coefficient horizontal differentiation under evaluation. -/
theorem columnEvalEquivAt_h (p q n m : ℤ) (hn : p+q=n) (hm : p+1+q=m)
    (x : B.ColumnDiag p n) :
    B.columnEvalEquivAt (p+1) q m hm ⟨B.h x.1,B.h_column (by omega) x.2⟩ =
      B.h x.1 (p+1) q := rfl

/-- Evaluation is natural for bicomplex morphisms. -/
theorem columnEvalEquivAt_natural {B' : ShatterDoubleComplex.{u,v} F} (f : Hom B B')
    (p q n : ℤ) (hn : p+q=n) (x : B.ColumnDiag p n) :
    B'.columnEvalEquivAt p q n hn ((f.columnMap p).f n x) =
      f.app p q (B.columnEvalEquivAt p q n hn x) := rfl

/-- Integer cochain degree shift. -/
def shiftEmbeddingInt (p : ℤ) : (ComplexShape.up ℤ).Embedding (ComplexShape.up ℤ) :=
  ComplexShape.Embedding.mk' _ _ (· + p) (fun i j h => by change i+p=j+p at h; omega) (fun i j => by
    change i+1=j ↔ i+p+1=j+p
    omega)

instance (p : ℤ) : (shiftEmbeddingInt p).IsRelIff where
  rel' i j h := by
    change i+p+1=j+p at h
    change i+1=j
    omega

/-- The column cochain complex with its vertical degree indexing. -/
def verticalColumn (p : ℤ) : CochainComplex (ModuleCat.{v} F) ℤ :=
  (B.column p).restriction (shiftEmbeddingInt p)

/-- Exact cohomology degree reindexing for a column. -/
def verticalColumnHomologyIso (p q n : ℤ) (hn : p+q=n) :
    (B.verticalColumn p).homology q ≅ (B.column p).homology n :=
  (B.column p).restrictionHomologyIsoOfSurjective (shiftEmbeddingInt p)
    (by intro a; exact ⟨a-p,by change a-p+p=a; omega⟩) q n (by change q+p=n; omega)

variable [CharP F 2]

/-- The E₁-entry is the cohomology of the corresponding vertical
column in the original vertical degree. -/
def firstPageVerticalEquiv (p q : ℤ) :
    (B.filtration.spectralSequence.page 1).X (p,q) ≃ₗ[F] (B.verticalColumn p).homology q :=
  (B.firstPageColumnEquiv p q).trans (B.verticalColumnHomologyIso p q (p+q) rfl).symm.toLinearEquiv

/-- The reindexing isomorphism sends the vertical comparison
back to the total-degree comparison. -/
theorem firstPageVerticalEquiv_hom (p q : ℤ)
    (x : (B.filtration.spectralSequence.page 1).X (p,q)) :
    (B.verticalColumnHomologyIso p q (p+q) rfl).hom (B.firstPageVerticalEquiv p q x) =
      B.firstPageColumnEquiv p q x :=
  ConcreteCategory.congr_hom (B.verticalColumnHomologyIso p q (p+q) rfl).inv_hom_id
    (B.firstPageColumnEquiv p q x)

namespace Hom

variable {B} {B' : ShatterDoubleComplex.{u,v} F} (f : Hom B B')

/-- The morphism of vertical column complexes. -/
def verticalColumnMap (p : ℤ) : B.verticalColumn p ⟶ B'.verticalColumn p :=
  restrictionMap (f.columnMap p) (shiftEmbeddingInt p)

/-- Naturality of the E₁ comparison with vertical cohomology. -/
theorem firstPageVerticalEquiv_natural (p q : ℤ)
    (x : (B.filtration.spectralSequence.page 1).X (p,q)) :
    B'.firstPageVerticalEquiv p q ((f.spectralMap.hom 1 zero_le_one).f (p,q) x) =
      homologyMap (f.verticalColumnMap p) q (B.firstPageVerticalEquiv p q x) := by
  let i' := B'.verticalColumnHomologyIso p q (p+q) rfl
  have hinj : Function.Injective i'.hom := (ConcreteCategory.isIso_iff_bijective _).mp inferInstance |>.1
  apply hinj
  rw [B'.firstPageVerticalEquiv_hom]
  have hnat := ConcreteCategory.congr_hom
    (homologyMap_restrictionMap_restrictionHomologyIsoOfSurjective_hom
      (shiftEmbeddingInt p) (by intro a; exact ⟨a-p,by change a-p+p=a; omega⟩)
      (f.columnMap p) q (p+q) (by change q+p=p+q; omega))
    (B.firstPageVerticalEquiv p q x)
  change i'.hom (homologyMap (f.verticalColumnMap p) q (B.firstPageVerticalEquiv p q x)) =
    homologyMap (f.columnMap p) (p+q)
      ((B.verticalColumnHomologyIso p q (p+q) rfl).hom (B.firstPageVerticalEquiv p q x)) at hnat
  rw [hnat,B.firstPageVerticalEquiv_hom]
  obtain ⟨z,hz⟩ := (B.column p).moduleCat_homologyπ_surjective (p+q) (B.firstPageColumnEquiv p q x)
  have h := f.firstPage_natural p q (p+q) rfl z
  change B'.firstPageColumnEquiv p q ((f.spectralMap.hom 1 zero_le_one).f (p,q)
    ((B.firstPageColumnEquiv p q).symm ((B.column p).homologyπ (p+q) z))) =
      homologyMap (f.columnMap p) (p+q) ((B.column p).homologyπ (p+q) z) at h
  rw [hz,LinearEquiv.symm_apply_apply] at h
  exact h

end Hom

end TopComb.AlgebraicHelly.ShatterDoubleComplex
