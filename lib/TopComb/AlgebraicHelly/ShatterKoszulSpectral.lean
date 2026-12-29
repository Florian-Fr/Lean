module

public import TopComb.AlgebraicHelly.ShatterColumnFiltration
public import TopComb.SpectralSequence.Naturality

/-! # Column filtration and first spectral page -/

@[expose] public section
noncomputable section
open CategoryTheory Module HomologicalComplex
universe u v
namespace TopComb.AlgebraicHelly.ShatterDoubleComplex
variable {F : Type u} [Field F] [CharP F 2] (B : ShatterDoubleComplex.{u,v} F)

/-- Exact first-page identification for the column filtration. -/
def firstPageColumnEquiv (p q : ℤ) :
    (B.filtration.spectralSequence.page 1).X (p,q) ≃ₗ[F] (B.column p).homology (p+q) :=
  CochainFiltration.firstPageEquivOfSurjective (B.columnProjection p)
    (B.columnProjection_surjective p) (B.columnProjection_ker p) rfl

/-- The first-page comparison with an explicitly specified total degree. -/
def firstPageColumnEquivAt (p q n : ℤ) (hn : p+q=n) :
    (B.filtration.spectralSequence.page 1).X (p,q) ≃ₗ[F] (B.column p).homology n :=
  CochainFiltration.firstPageEquivOfSurjective (B.columnProjection p)
    (B.columnProjection_surjective p) (B.columnProjection_ker p) hn

omit [CharP F 2] in
/-- The vertical differential of the pure array representing a column cycle is zero. -/
theorem columnCycle_v_zero (p n : ℤ) (z : (B.column p).cycles n) :
    B.v (((B.column p).iCycles n) z).1 = 0 := by
  have hz := (B.column p).moduleCat_d_iCycles_apply n (n+1) z
  have hh := B.column_d_apply p rfl (((B.column p).iCycles n) z)
  exact hh.symm.trans (congrArg (fun x : B.ColumnDiag p (n+1) => x.1) hz)

/-- A column cycle, placed in the filtered total complex, is a
representative of a first-page class. -/
def firstPageRepresentative (p n : ℤ) (z : (B.column p).cycles n) :
    B.filtration.Z 1 p n := by
  let x : B.ColumnDiag p n := (B.column p).iCycles n z
  refine ⟨⟨x.1,x.2.1⟩,⟨?_,?_⟩⟩
  · intro a q ha
    exact x.2.2 a q (by omega)
  · intro a q ha
    have hh := B.total_d_apply (n := n) (m := n+1) rfl ⟨x.1,x.2.1⟩
    change (B.total.d n (n+1) ⟨x.1,x.2.1⟩).1 a q = 0
    rw [hh,B.D_apply,B.v_apply,B.h_apply]
    have hv := congrFun (congrFun (B.columnCycle_v_zero p n z) a) q
    change B.vertical a q (x.1 a (q-1)) = 0 at hv
    rw [hv,x.2.2 (a-1) q (by omega),map_zero,zero_add]

/-- Projection of the representative returns the original column cycle. -/
theorem firstPageRepresentative_project (p n : ℤ) (z : (B.column p).cycles n) :
    (B.columnProjection p).f n
      (Submodule.inclusion (B.filtration.Z_le_sub 1 p n) (B.firstPageRepresentative p n z)) =
      (B.column p).iCycles n z := by
  apply Subtype.ext
  exact B.project_column_eq p n _

/-- First-page classes of pure column cycles correspond to their ordinary
column homology classes. -/
theorem firstPageColumnEquivAt_representative (p q n : ℤ) (hn : p+q=n)
    (z : (B.column p).cycles n) :
    B.firstPageColumnEquivAt p q n hn
      (B.filtration.pageClass 1 zero_le_one p q n hn (B.firstPageRepresentative p n z)) =
      (B.column p).homologyπ n z := by
  rw [firstPageColumnEquivAt,CochainFiltration.firstPageEquivOfSurjective_pageClass,
    moduleCatHomologyClass_apply]
  congr 1
  apply (B.column p).moduleCat_iCycles_injective n
  rw [iCycles_moduleCatCyclesMk]
  exact B.firstPageRepresentative_project p n z

/-- The horizontal image of a column cycle lies in the cycles of the next
column, one total degree higher. -/
def horizontalColumnCycle (p n : ℤ) (z : (B.column p).cycles n) :
    (B.column (p+1)).cycles (n+1) := by
  let x : B.ColumnDiag p n := (B.column p).iCycles n z
  let y : B.ColumnDiag (p+1) (n+1) := ⟨B.h x.1,B.h_column rfl x.2⟩
  refine (B.column (p+1)).moduleCatCyclesMk y (n+1+1) (by simp) ?_
  apply Subtype.ext
  have hh := B.column_d_apply (p+1) (n := n+1) (m := n+1+1) rfl y
  rw [hh]
  change B.v (B.h x.1) = 0
  rw [B.vh_commute,B.columnCycle_v_zero p n z,map_zero]

omit [CharP F 2] in
theorem horizontalColumnCycle_apply (p n : ℤ) (z : (B.column p).cycles n) :
    (((B.column (p+1)).iCycles (n+1)) (B.horizontalColumnCycle p n z)).1 =
      B.h (((B.column p).iCycles n) z).1 := by
  let x : B.ColumnDiag p n := (B.column p).iCycles n z
  let y : B.ColumnDiag (p+1) (n+1) := ⟨B.h x.1,B.h_column rfl x.2⟩
  have hy : (B.column (p+1)).d (n+1) (n+1+1) y = 0 := by
    apply Subtype.ext
    have hh := B.column_d_apply (p+1) (n := n+1) (m := n+1+1) rfl y
    rw [hh]
    change B.v (B.h x.1) = 0
    rw [B.vh_commute,B.columnCycle_v_zero p n z,map_zero]
  have he := (B.column (p+1)).iCycles_moduleCatCyclesMk (n+1) y (n+1+1) (by simp) hy
  exact congrArg (fun a : B.ColumnDiag (p+1) (n+1) => a.1) he

/-- The spectral-sequence differential of a pure column representative is
the representative of its horizontal image. -/
theorem firstPageRepresentative_zD (p n : ℤ) (z : (B.column p).cycles n) :
    B.filtration.zD 1 p n (B.firstPageRepresentative p n z) =
      B.firstPageRepresentative (p+1) (n+1) (B.horizontalColumnCycle p n z) := by
  apply Subtype.ext
  apply Subtype.ext
  change (B.total.d n (n+1) ⟨((B.column p).iCycles n z).1,((B.column p).iCycles n z).2.1⟩).1 =
    ((B.column (p+1)).iCycles (n+1) (B.horizontalColumnCycle p n z)).1
  have hh := B.total_d_apply (n := n) (m := n+1) rfl
    ⟨((B.column p).iCycles n z).1,((B.column p).iCycles n z).2.1⟩
  rw [hh,horizontalColumnCycle_apply]
  change B.v (((B.column p).iCycles n) z).1 + B.h (((B.column p).iCycles n) z).1 = _
  rw [B.columnCycle_v_zero,zero_add]

/-- The E₁ differential, under the exact column homology
identifications, is induced by the horizontal bicomplex differential.
The formula is given on arbitrary column cycles, whose homology classes
surject onto the whole first page. -/
theorem firstPage_d_horizontal (p q n : ℤ) (hn : p+q=n)
    (z : (B.column p).cycles n) :
    B.firstPageColumnEquivAt (p+1) q (n+1) (by omega)
      ((B.filtration.spectralSequence.page 1).d (p,q) (p+1,q)
        ((B.firstPageColumnEquivAt p q n hn).symm ((B.column p).homologyπ n z))) =
      (B.column (p+1)).homologyπ (n+1) (B.horizontalColumnCycle p n z) := by
  rw [← B.firstPageColumnEquivAt_representative p q n hn z,LinearEquiv.symm_apply_apply,
    B.filtration.page_d_pageClass 1 p q n zero_le_one hn _ q (by omega),
    B.firstPageRepresentative_zD,B.firstPageColumnEquivAt_representative]

end TopComb.AlgebraicHelly.ShatterDoubleComplex
