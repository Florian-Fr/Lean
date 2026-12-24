module

public import TauCeti.Geometry.Lie.Subgroup.SpecialUnitary
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.LinearAlgebra.Complex.Conjugation
public import TopComb.Dimension.ManifoldDimension

@[expose] public section

/-!
# The special unitary group as a manifold

* `TopComb.exists_lieGroup_specialUnitaryGroup`: `SU(n)`, with its usual topology and
  multiplication, is a Lie group;
* `TopComb.finrank_add_one_le_of_homeomorph_specialUnitaryGroup`: the dimension of a manifold which
  is homeomorphic to `SU(n)`, `n ≥ 1`, is at most `n² - 1`.
-/

noncomputable section

open Topology Function Module Matrix
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace TopComb

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- The special unitary group as a closed subgroup of the general linear group. -/
def specialUnitaryGLEquiv (n : ℕ) :
    specialUnitaryGroup (Fin n) ℂ ≃ₜ* TauCeti.GLSpecialUnitary (Fin n) ℂ where
  toFun A := ⟨⟨A, star A.1, A.2.1.2, A.2.1.1⟩,
    TauCeti.GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup.2 A.2⟩
  invFun g := ⟨g.1.1, TauCeti.GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup.1 g.2⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' _ _ := Subtype.ext (Units.ext rfl)
  continuous_toFun := (Units.continuous_iff.2 ⟨continuous_subtype_val,
    continuous_star.comp continuous_subtype_val⟩).subtype_mk _
  continuous_invFun := (Units.continuous_val.comp continuous_subtype_val).subtype_mk _

/-- The Lie algebra of `SU(n)`: the skew-Hermitian complex matrices of trace zero. -/
def specialUnitaryLie (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | Aᴴ = -A ∧ A.trace = 0}
  zero_mem' := by simp
  add_mem' h h' := ⟨by rw [conjTranspose_add, h.1, h'.1, neg_add], by
    rw [trace_add, h.2, h'.2, add_zero]⟩
  smul_mem' r A h := ⟨by rw [conjTranspose_smul, h.1, star_trivial, smul_neg], by
    rw [trace_smul, h.2, smul_zero]⟩

/-- The Lie algebra of `SU(n)`, `n ≥ 1`, has dimension at most `n² - 1`. -/
theorem finrank_specialUnitaryLie_add_one_le {n : ℕ} (hn : n ≠ 0) :
    finrank ℝ (specialUnitaryLie n) + 1 ≤ n ^ 2 := by
  let S := selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)
  have hS : finrank ℝ S = n ^ 2 := by
    rw [TauCeti.finrank_selfAdjoint_submodule, finrank_matrix, Fintype.card_fin, finrank_self,
      mul_one, sq]
  let T : (specialUnitaryLie n × ℝ) →ₗ[ℝ] S :=
    { toFun := fun p => ⟨Complex.I • p.1.1 + (p.2 : ℂ) • 1, by
        change star _ = _
        rw [star_eq_conjTranspose, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
          conjTranspose_one, p.1.2.1]
        simp⟩
      map_add' := fun p q => Subtype.ext <| by
        change Complex.I • (p.1.1 + q.1.1) + ((p.2 + q.2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) =
          Complex.I • p.1.1 + (p.2 : ℂ) • 1 + (Complex.I • q.1.1 + (q.2 : ℂ) • 1)
        rw [smul_add, Complex.ofReal_add, add_smul]
        abel
      map_smul' := fun r p => Subtype.ext <| by
        change Complex.I • (r • p.1.1) + ((r * p.2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) =
          r • (Complex.I • p.1.1 + (p.2 : ℂ) • 1)
        rw [smul_add, smul_comm, Complex.ofReal_mul, mul_smul, Complex.coe_smul] }
  have hT : Injective T := (injective_iff_map_eq_zero T).2 fun p hp => by
    have h1 : Complex.I • p.1.1 + (p.2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = 0 :=
      congrArg Subtype.val hp
    have h2 := congrArg trace h1
    rw [trace_add, trace_smul, trace_smul, p.1.2.2, trace_one, trace_zero, smul_zero, zero_add,
      Fintype.card_fin, smul_eq_mul, mul_eq_zero, Complex.ofReal_eq_zero, Nat.cast_eq_zero] at h2
    have h3 : p.2 = 0 := h2.resolve_right hn
    rw [h3, Complex.ofReal_zero, zero_smul, add_zero, smul_eq_zero] at h1
    exact Prod.ext (Subtype.ext (h1.resolve_left Complex.I_ne_zero)) h3
  have h := LinearMap.finrank_le_finrank_of_injective hT
  rwa [finrank_prod, finrank_self, hS] at h

/-- **The special unitary group is a Lie group**: there are charts of `SU(n)`, with values in a
vector space of dimension at most `n² - 1`, for which `SU(n)` with its usual topology and
multiplication is a Lie group. -/
theorem exists_lieGroup_specialUnitaryGroup (n : ℕ) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (_ : ChartedSpace E (specialUnitaryGroup (Fin n) ℂ)),
      LieGroup 𝓘(ℝ, E) ∞ (specialUnitaryGroup (Fin n) ℂ) ∧
        (n ≠ 0 → finrank ℝ E + 1 ≤ n ^ 2) := by
  let K : Subgroup (Matrix (Fin n) (Fin n) ℂ)ˣ := TauCeti.GLSpecialUnitary (Fin n) ℂ
  have hK : IsClosed (K : Set (Matrix (Fin n) (Fin n) ℂ)ˣ) :=
    TauCeti.isClosed_GLSpecialUnitary (Fin n) ℂ
  let d := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) hK
  let L := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) K).toSubmodule
  let e : specialUnitaryGroup (Fin n) ℂ ≃ₜ* K := specialUnitaryGLEquiv n
  let u := (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin n) (Fin n) ℂ))
  let T : L →ₗ[ℝ] specialUnitaryLie n :=
    { toFun := fun X => ⟨u X.1, by
        have hX := X.2
        rw [← u.symm_apply_apply X.1] at hX
        exact (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_GLSpecialUnitary_lieSubalgebra_iff
          _).1 hX⟩
      map_add' := fun X Y => Subtype.ext (map_add u X.1 Y.1)
      map_smul' := fun r X => Subtype.ext (map_smul u r X.1) }
  have hT : Injective T := fun X Y h => Subtype.ext (u.injective (congrArg Subtype.val h))
  have hL : FiniteDimensional ℝ L := .of_injective T hT
  let _ := d.chartedSpace
  have := d.lieGroup
  refine ⟨L, inferInstance, inferInstance, hL,
    e.toHomeomorph.pullbackChartedSpace,
    ContinuousMulEquiv.lieGroup_pullbackChartedSpace e,
    fun hn => ?_⟩
  exact (Nat.add_le_add_right (LinearMap.finrank_le_finrank_of_injective hT) 1).trans
    (finrank_specialUnitaryLie_add_one_le hn)

/-- **The dimension of the special unitary group**: a manifold which is homeomorphic to `SU(n)`,
`n ≥ 1`, has dimension at most `n² - 1`. -/
theorem finrank_add_one_le_of_homeomorph_specialUnitaryGroup {n : ℕ} (hn : n ≠ 0) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] (e : M ≃ₜ specialUnitaryGroup (Fin n) ℂ) :
    finrank ℝ E + 1 ≤ n ^ 2 := by
  obtain ⟨E', _, _, _, _, _, h⟩ := exists_lieGroup_specialUnitaryGroup n
  have h1 := (isLocallyEuclideanAt_of_chartedSpace (E := E) (e.symm 1)).map e.isOpenEmbedding
  rw [(h1.eq (isLocallyEuclideanAt_of_chartedSpace (E := E') _) : finrank ℝ E = finrank ℝ E')]
  exact h hn

end TopComb
