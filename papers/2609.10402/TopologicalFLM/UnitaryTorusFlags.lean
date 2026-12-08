module

public import TopologicalFLM.FlagManifoldBound
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.FlagManifold
import all TauCeti.Topology.Algebra.Projectivization
import all Mathlib.Analysis.InnerProductSpace.PiL2

/-! Column lines identify the compact homogeneous space of the unitary
group modulo its diagonal torus with the space of ordered orthogonal lines.
This transfers the full-dimensional bound to both homogeneous flag models. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry
open Matrix TauCeti Projectivization LineConfigurations ContinuousMap Postnikov
open scoped InnerProductSpace ComplexConjugate

namespace UnitaryFlags
abbrev U (n : ℕ) := unitaryGroup (Fin n) ℂ
abbrev QuotientTorus (n : ℕ) := U n ⧸ unitaryTorus (Fin n)

variable {n : ℕ}
private def col (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ComplexEuclidean n :=
  WithLp.toLp 2 (fun k => A k i)

private theorem inner_cols (A B : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    inner ℂ (col A i) (col B j) = (A.conjTranspose * B) i j := by
  simp only [col, PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

private theorem orthonormal_cols (A : U n) : Orthonormal ℂ (col A.val) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [inner_cols]
  have h := mem_unitaryGroup_iff'.mp A.property
  rw [star_eq_conjTranspose] at h
  rw [h, Matrix.one_apply]

private theorem col_ne (A : U n) (i : Fin n) : col A.val i ≠ 0 := (orthonormal_cols A).ne_zero i

/-- Take each column of a unitary matrix to the line that it spans. -/
def columnLines (A : U n) : OrthogonalLines n n :=
  ⟨fun i => mk ℂ (col A.val i) (col_ne A i), fun i j h => by
    rw [submodule_mk, submodule_mk, Submodule.span_singleton_le_iff_mem,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact (orthonormal_cols A).inner_eq_zero (ne_of_lt h)⟩

theorem continuous_columnLines : Continuous (columnLines (n := n)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply Projectivization.continuous_mk
  exact (EuclideanSpace.equiv (Fin n) ℂ).symm.continuous.comp
    (continuous_pi fun k => (continuous_apply_apply k i).comp continuous_subtype_val)

theorem columnLines_surjective : Function.Surjective (columnLines (n := n)) := by
  intro p
  choose v hv hn he using fun i => exists_norm_eq_one_mk_eq (p.val i)
  have hmem (i : Fin n) : v i ∈ (p.val i).submodule := by
    rw [←he, submodule_mk]
    exact Submodule.mem_span_singleton_self _
  have ho : Orthonormal ℂ v := by
    refine ⟨hn,fun {i j} h => ?_⟩
    rcases lt_or_gt_of_ne h with hij | hji
    · exact Submodule.inner_right_of_mem_orthogonal (hmem i) (p.property i j hij (hmem j))
    · exact Submodule.inner_left_of_mem_orthogonal (hmem j) (p.property j i hji (hmem i))
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => v j i
  have hcol (i : Fin n) : col A i = v i := rfl
  have hu : A ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff',star_eq_conjTranspose]
    exact Matrix.ext fun i j => by rw [←inner_cols,hcol,hcol,orthonormal_iff_ite.mp ho,Matrix.one_apply]
  exact ⟨⟨A,hu⟩,Subtype.ext (funext fun i => he i)⟩

private theorem columns_eq_iff (A B : U n) :
    columnLines A = columnLines B ↔ A⁻¹*B ∈ unitaryTorus (Fin n) := by
  constructor
  · intro h
    apply mem_unitaryTorus_iff.mpr
    intro i j hij
    have eq := congrArg (fun p : OrthogonalLines n n => p.val j) h.symm
    obtain ⟨z,hz⟩ := (mk_eq_mk_iff' ℂ _ _ (col_ne B j) (col_ne A j)).mp eq
    change (A.val.conjTranspose*B.val) i j = 0
    rw [←inner_cols, ←hz, inner_smul_right, (orthonormal_cols A).inner_eq_zero hij, mul_zero]
  · intro h
    obtain ⟨z,hz⟩ := mem_unitaryTorus_iff_exists_unitaryTorusHom.mp h
    have hB : A * unitaryTorusHom (Fin n) z = B := by rw [hz,mul_inv_cancel_left]
    rw [←hB]
    apply Subtype.ext
    funext j
    symm
    apply (mk_eq_mk_iff' ℂ _ _ _ _).2
    refine ⟨(z j : ℂ), ?_⟩
    ext i
    change (z j : ℂ) * A.val i j = (A.val * (unitaryTorusHom (Fin n) z).val) i j
    rw [coe_unitaryTorusHom,Matrix.mul_diagonal,mul_comm]

/-- The full ordered set of column lines gives the compact-picture flag
homeomorphism, with fibre exactly the diagonal maximal torus. -/
def quotientOrthogonalLines (n : ℕ) : QuotientTorus n ≃ₜ OrthogonalLines n n := by
  let f : QuotientTorus n → OrthogonalLines n n :=
    Quotient.lift columnLines (fun A B h => (columns_eq_iff A B).mpr ((QuotientGroup.leftRel_apply).mp h))
  have hinj : Function.Injective f := by
    intro a b
    induction a using QuotientGroup.induction_on with | H A => ?_
    induction b using QuotientGroup.induction_on with | H B => ?_
    exact fun h => QuotientGroup.eq.mpr ((columns_eq_iff A B).mp h)
  have hsurj : Function.Surjective f := fun p => by
    obtain ⟨A,hA⟩ := columnLines_surjective p
    exact ⟨QuotientGroup.mk A,hA⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj,hsurj⟩)
    ((QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr continuous_columnLines)

/-- The full-dimensional degree-two estimate for the unitary flag quotient. -/
theorem unitary_torus_quotient_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (n : ℕ) (e : HomotopyEquiv K.Realization (QuotientTorus n)) :
    Estimates 2 (n*(n-1)) (Fintype.card V) := by
  cases n with
  | zero => exact estimate_zero K 2 e
  | succ d =>
    have h := orthogonal_partial_flag_vertices K d (d+1) le_rfl (e.trans (quotientOrthogonalLines _).toHomotopyEquiv)
    rwa [show 2*(d+1)-(d+1)-1 = (d+1)-1 by omega] at h

/-- The same estimate in the complex homogeneous model by the upper triangular subgroup. -/
theorem general_linear_flag_quotient_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (n : ℕ) (e : HomotopyEquiv K.Realization
      (GL (Fin n) ℂ ⧸ upperTriangularGroup (Fin n) ℂ)) :
    Estimates 2 (n*(n-1)) (Fintype.card V) :=
  unitary_torus_quotient_vertices K n (e.trans (unitaryTorusQuotientHomeomorph (Fin n)).symm.toHomotopyEquiv)

end UnitaryFlags
end TopologicalFLM.Geometry
