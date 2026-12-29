module

public import TopComb.AlgebraicHelly.ShatterKoszulSpectral

/-! # Natural maps of the cochain bicomplex and its spectral sequence -/

@[expose] public section
noncomputable section
open CategoryTheory Module HomologicalComplex

universe u v

namespace TopComb.AlgebraicHelly.ShatterDoubleComplex

variable {F : Type u} [Field F]

/-- A morphism of bicomplexes, commuting with both differentials. -/
structure Hom (B B' : ShatterDoubleComplex.{u,v} F) where
  /-- The component in bidegree `(p, q)`. -/
  app : ∀ p q, B.V p q →ₗ[F] B'.V p q
  comm_v : ∀ p q, (app p q).comp (B.vertical p q) =
    (B'.vertical p q).comp (app p (q-1))
  comm_h : ∀ p q, (app p q).comp (B.horizontal p q) =
    (B'.horizontal p q).comp (app (p-1) q)

namespace Hom

variable {B B' : ShatterDoubleComplex.{u,v} F} (f : Hom B B')

/-- The map on arrays with one entry in each bidegree. -/
def arrayMap : B.Array →ₗ[F] B'.Array where
  toFun x p q := f.app p q (x p q)
  map_add' x y := by funext p q; exact map_add (f.app p q) (x p q) (y p q)
  map_smul' a x := by funext p q; exact map_smul (f.app p q) a (x p q)

@[simp] theorem arrayMap_apply (x : B.Array) (p q : ℤ) :
    f.arrayMap x p q = f.app p q (x p q) := rfl

theorem arrayMap_v (x : B.Array) : f.arrayMap (B.v x) = B'.v (f.arrayMap x) := by
  funext p q
  exact LinearMap.congr_fun (f.comm_v p q) (x p (q-1))

theorem arrayMap_h (x : B.Array) : f.arrayMap (B.h x) = B'.h (f.arrayMap x) := by
  funext p q
  exact LinearMap.congr_fun (f.comm_h p q) (x (p-1) q)

theorem arrayMap_D (x : B.Array) : f.arrayMap (B.D x) = B'.D (f.arrayMap x) := by
  change f.arrayMap (B.v x+B.h x) = B'.v (f.arrayMap x)+B'.h (f.arrayMap x)
  rw [map_add,f.arrayMap_v,f.arrayMap_h]

theorem arrayMap_diag {n : ℤ} {x : B.Array} (hx : x ∈ B.Diag n) :
    f.arrayMap x ∈ B'.Diag n := by
  intro p q hpq
  rw [arrayMap_apply,hx p q hpq,map_zero]

theorem arrayMap_column {p n : ℤ} {x : B.Array} (hx : x ∈ B.ColumnDiag p n) :
    f.arrayMap x ∈ B'.ColumnDiag p n := by
  refine ⟨f.arrayMap_diag hx.1,fun a q ha => ?_⟩
  rw [arrayMap_apply,hx.2 a q ha,map_zero]

/-- The chain map on the single-column complexes. -/
def columnMap (p : ℤ) : B.column p ⟶ B'.column p where
  f n := ModuleCat.ofHom (f.arrayMap.restrict (fun _ hx => f.arrayMap_column hx))
  comm' n m h := by
    have hn : n+1=m := h
    apply ModuleCat.hom_ext
    ext x : 1
    apply Subtype.ext
    change ((B'.column p).d n m ⟨f.arrayMap x.1,f.arrayMap_column x.2⟩).1 =
      f.arrayMap (((B.column p).d n m x).1)
    have h₁ := B'.column_d_apply p hn ⟨f.arrayMap x.1,f.arrayMap_column x.2⟩
    have h₂ := B.column_d_apply p hn x
    rw [h₁,h₂,f.arrayMap_v]

variable [CharP F 2]

/-- The cochain map on the total complexes. -/
def totalMap : B.total ⟶ B'.total where
  f n := ModuleCat.ofHom (f.arrayMap.restrict (fun _ hx => f.arrayMap_diag hx))
  comm' n m h := by
    have hn : n+1=m := h
    apply ModuleCat.hom_ext
    ext x : 1
    apply Subtype.ext
    change (B'.total.d n m ⟨f.arrayMap x.1,f.arrayMap_diag x.2⟩).1 =
      f.arrayMap ((B.total.d n m x).1)
    have h₁ := B'.total_d_apply hn ⟨f.arrayMap x.1,f.arrayMap_diag x.2⟩
    have h₂ := B.total_d_apply hn x
    rw [h₁,h₂,f.arrayMap_D]

/-- The map of totals preserves their column filtrations. -/
theorem totalMap_isMap : CochainFiltration.IsMap B.filtration B'.filtration f.totalMap := by
  intro p n x hx a q ha
  change f.arrayMap x.1 a q = 0
  rw [arrayMap_apply,hx a q ha,map_zero]

/-- The spectral-sequence morphism furnished by filtered-complex naturality. -/
def spectralMap : B.filtration.spectralSequence ⟶ B'.filtration.spectralSequence :=
  CochainFiltration.spectralSequenceMap f.totalMap_isMap

/-- The pure-column page representative is natural under the
total-map-induced page representative map. -/
theorem representative_natural (p n : ℤ) (z : (B.column p).cycles n) :
    CochainFiltration.zMap f.totalMap_isMap 1 p n (B.firstPageRepresentative p n z) =
      B'.firstPageRepresentative p n (cyclesMap (f.columnMap p) n z) := by
  apply Subtype.ext
  apply Subtype.ext
  change f.arrayMap (((B.column p).iCycles n z).1) =
    ((B'.column p).iCycles n (cyclesMap (f.columnMap p) n z)).1
  exact congrArg (fun x : B'.ColumnDiag p n => x.1)
    (ConcreteCategory.congr_hom (cyclesMap_i (f.columnMap p) n) z).symm

/-- The exact first-page comparison intertwines the morphism of
spectral sequences with the homology map of the column map. -/
theorem firstPage_natural (p q n : ℤ) (hn : p+q=n) (z : (B.column p).cycles n) :
    B'.firstPageColumnEquivAt p q n hn
      ((f.spectralMap.hom 1 zero_le_one).f (p,q)
        ((B.firstPageColumnEquivAt p q n hn).symm ((B.column p).homologyπ n z))) =
      homologyMap (f.columnMap p) n ((B.column p).homologyπ n z) := by
  rw [← B.firstPageColumnEquivAt_representative p q n hn z,LinearEquiv.symm_apply_apply]
  change B'.firstPageColumnEquivAt p q n hn
    (((CochainFiltration.spectralSequenceMap f.totalMap_isMap).hom 1 zero_le_one).f (p,q) _) = _
  rw [CochainFiltration.spectralSequenceMap_pageClass,
    f.representative_natural,B'.firstPageColumnEquivAt_representative]
  rw [B.firstPageColumnEquivAt_representative]
  exact (ConcreteCategory.congr_hom (homologyπ_naturality (f.columnMap p) n) z).symm

end Hom

end TopComb.AlgebraicHelly.ShatterDoubleComplex
