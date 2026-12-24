module

public import TopComb.TransformationGroups.HomogeneousExamples.Grassmann
public import TopComb.Cohomology.Grassmann.Defs
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.FlagManifold

/-!
# The manifold of complete flags as a homogeneous space

T. tom Dieck, *Transformation Groups*, I(2.13). A complete flag in `ℂⁿ` is a sequence of subspaces
`0 = V₀ ⊂ V₁ ⊂ ⋯ ⊂ V_{n - 1} ⊂ ℂⁿ` with `dim V_i = i`; the space of flags `F(ℂⁿ)` is
`TopComb.Geometry.Flags n`, with the topology of a subspace of the product of the Grassmannians.
The group `GL(n, ℂ)` acts by `(A V)_i = A V_i`, and so does its subgroup `U(n)`.

* `TopComb.exists_unitary_flag_eq`: for every flag `(V_i)` there is a unitary matrix whose first
  `i` columns lie in `V_i`, for every `i`: the columns are an orthonormal basis adapted to the flag.
  So `U(n)` acts transitively on `F(ℂⁿ)`.
* `TopComb.stabilizer_standardFlag`, `TopComb.stabilizer_unitary_standardFlag`: the isotropy group
  of the standard flag `[e₁] ⊂ [e₁, e₂] ⊂ ⋯` is the group `B` of upper triangular matrices in
  `GL(n, ℂ)`, and the torus `T(n)` of diagonal matrices in `U(n)`.
* `TopComb.flagsUnitaryEquivariantHomeomorph` and `TopComb.flagsGLEquivariantHomeomorph`:
  `F(ℂⁿ) ≅ U(n)/T(n)` and `F(ℂⁿ) ≅ GL(n, ℂ)/B`, as `U(n)`- and `GL(n, ℂ)`-spaces.

The groups `B` and `T(n)`, the maximality of `T(n)`, and the compactness of `GL(n, ℂ)/B` are taken
from TauCeti.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix TauCeti Topology TopComb.Geometry

open scoped TopComb.HomogeneousExamples InnerProductSpace

namespace TopComb

variable {n : ℕ}

/-- `GL(n, ℂ)` acts on the complete flags of `ℂⁿ` by `(A V)_i = A V_i`. -/
abbrev flagsGLMulAction : MulAction (GL (Fin n) ℂ) (Flags n) where
  smul A F := ⟨fun i => A • F.1 i, fun i j hij => by
    rw [coe_grassmannian_gl_smul, coe_grassmannian_gl_smul]
    exact Submodule.map_mono (F.2 i j hij)⟩
  one_smul F := Subtype.ext (funext fun i => one_smul _ (F.1 i))
  mul_smul A B F := Subtype.ext (funext fun i => mul_smul A B (F.1 i))

namespace HomogeneousExamples

attribute [scoped instance] flagsGLMulAction

end HomogeneousExamples

/-- `U(n)` acts on the complete flags of `ℂⁿ` as a subgroup of `GL(n, ℂ)`. -/
abbrev flagsUnitaryMulAction : MulAction (unitaryGroup (Fin n) ℂ) (Flags n) :=
  MulAction.compHom _ Unitary.toUnits

namespace HomogeneousExamples

attribute [scoped instance] flagsUnitaryMulAction

end HomogeneousExamples

/-- A matrix `A ∈ GL(n, ℂ)` acts on a flag by applying `A` to each of its subspaces. -/
theorem flags_gl_smul_apply (A : GL (Fin n) ℂ) (F : Flags n) (i : Fin n) :
    (A • F).1 i = A • F.1 i :=
  rfl

/-- A matrix `A ∈ U(n)` acts on a flag by applying `A` to each of its subspaces. -/
theorem flags_unitary_smul_apply (A : unitaryGroup (Fin n) ℂ) (F : Flags n) (i : Fin n) :
    (A • F).1 i = A • F.1 i :=
  rfl

/-- The action `GL(n, ℂ) × F(ℂⁿ) → F(ℂⁿ)` is continuous. -/
instance : ContinuousSMul (GL (Fin n) ℂ) (Flags n) :=
  ⟨(continuous_pi fun i => continuous_grassmannian_gl_smul.comp (continuous_fst.prodMk
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _⟩

instance : ContinuousSMul (unitaryGroup (Fin n) ℂ) (Flags n) :=
  ⟨(continuous_smul (M := GL (Fin n) ℂ) (X := Flags n)).comp
    ((continuous_unitary_toUnits.comp continuous_fst).prodMk continuous_snd)⟩

variable (n) in
/-- The standard flag `[e₁] ⊂ [e₁, e₂] ⊂ ⋯ ⊂ [e₁, …, e_{n - 1}]` of `ℂⁿ`. -/
def standardFlag : Flags n :=
  ⟨fun i => standardPlane ℂ i.2.le, fun i j hij v hv => by
    rw [mem_standardPlane_iff] at hv ⊢
    exact fun k hk => hv k (le_trans hij hk)⟩

/-- `A` maps the standard flag to the flag `(V_i)` exactly when the first `i` columns of `A` lie
in `V_i`, for every `i`. -/
theorem smul_standardFlag_eq_iff (A : GL (Fin n) ℂ) (F : Flags n) :
    A • standardFlag n = F ↔ ∀ i j : Fin n, i < j → A.1.col i ∈ (F.1 j).1 := by
  rw [Subtype.ext_iff, funext_iff]
  refine ⟨fun h i j hij => (smul_standardPlane_eq_iff j.2.le A _).1 (h j) i hij, fun h j => ?_⟩
  exact (smul_standardPlane_eq_iff j.2.le A _).2 fun i hij => h i j hij

/-- The isotropy group of the standard flag in `GL(n, ℂ)` is the group `B` of upper triangular
matrices. -/
theorem stabilizer_standardFlag :
    stabilizer (GL (Fin n) ℂ) (standardFlag n) = upperTriangularGroup (Fin n) ℂ := by
  ext A
  rw [mem_stabilizer_iff, smul_standardFlag_eq_iff, UpperTriangularGroup.mem_iff]
  constructor
  · intro h i j hij
    exact (mem_standardPlane_iff i.2.le _).1 (h j i hij) i le_rfl
  · intro h i j hij
    exact (mem_standardPlane_iff j.2.le _).2 fun k hk => h (lt_of_lt_of_le hij hk)

/-- The isotropy group of the standard flag in `U(n)` is the torus `T(n)` of diagonal matrices. -/
theorem stabilizer_unitary_standardFlag :
    stabilizer (unitaryGroup (Fin n) ℂ) (standardFlag n) = unitaryTorus (Fin n) := by
  rw [← comap_toUnits_upperTriangularGroup_eq_unitaryTorus, ← stabilizer_standardFlag]
  rfl

section Transitive

/-- The members of a flag of `ℂⁿ`, continued by `V_k = ℂⁿ` for `k ≥ n`, as subspaces of the
Hermitian space `ℂⁿ`. -/
def flagSubspace (F : Flags n) (k : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
  if h : k < n then (F.1 ⟨k, h⟩).1.comap (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap else ⊤

/-- For `j < n`, the vectors of the `j`-th subspace are those of the `j`-th member of the flag. -/
theorem mem_flagSubspace_iff (F : Flags n) (j : Fin n) (v : EuclideanSpace ℂ (Fin n)) :
    v ∈ flagSubspace F j ↔ v.ofLp ∈ (F.1 j).1 := by
  rw [flagSubspace, dite_eq_left j.2]
  rfl

/-- The subspaces of a flag form an increasing sequence. -/
theorem flagSubspace_mono (F : Flags n) : Monotone (flagSubspace F) := by
  intro k l hkl
  unfold flagSubspace
  by_cases hl : l < n
  · rw [dite_eq_left hl, dite_eq_left (hkl.trans_lt hl)]
    exact Submodule.comap_mono (F.2 _ _ hkl)
  · rw [dite_eq_right hl]
    exact le_top

/-- The `k`-th subspace of a flag has dimension `k`. -/
theorem finrank_flagSubspace (F : Flags n) {k : ℕ} (hk : k ≤ n) :
    Module.finrank ℂ (flagSubspace F k) = k := by
  by_cases h : k < n
  · rw [flagSubspace, dite_eq_left h]
    refine Eq.trans ?_ (F.1 ⟨k, h⟩).2
    exact ((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).ofSubmodule' (F.1 ⟨k, h⟩).1).finrank_eq
  · rw [flagSubspace, dite_eq_right h, finrank_top, finrank_euclideanSpace, Fintype.card_fin]
    omega

/-- In each step `V_k ⊂ V_{k + 1}` of a flag there is a unit vector of `V_{k + 1}` orthogonal to
`V_k`. -/
theorem exists_unit_mem_flagSubspace (F : Flags n) (k : Fin n) :
    ∃ v : EuclideanSpace ℂ (Fin n), ‖v‖ = 1 ∧ v ∈ flagSubspace F (k + 1) ∧
      ∀ w ∈ flagSubspace F k, ⟪w, v⟫_ℂ = 0 := by
  have hle : flagSubspace F k ≤ flagSubspace F (k + 1) := flagSubspace_mono F (Nat.le_succ _)
  have hne : (flagSubspace F k)ᗮ ⊓ flagSubspace F (k + 1) ≠ ⊥ := by
    intro h
    have h' := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle
    rw [h, sup_bot_eq] at h'
    have h₁ := finrank_flagSubspace F (k := k) k.2.le
    rw [h', finrank_flagSubspace F (k := k + 1) k.2] at h₁
    omega
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨((‖u‖⁻¹ : ℝ) : ℂ) • u, ?_, Submodule.smul_mem _ _ hu.2, fun w hw => ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
  · rw [inner_smul_right, (Submodule.mem_orthogonal _ _).1 hu.1 w hw, mul_zero]

/-- **An orthonormal basis adapted to a flag.** For every complete flag `(V_i)` of `ℂⁿ` some unitary
matrix maps the standard flag to it: its columns `v₁, …, v_n` satisfy
`V_i = [v₁, …, v_i]`. -/
theorem exists_unitary_flag_eq (F : Flags n) :
    ∃ A : unitaryGroup (Fin n) ℂ, A • standardFlag n = F := by
  choose v hv1 hvmem hvorth using exists_unit_mem_flagSubspace F
  have hlt : ∀ i j : Fin n, i < j → v i ∈ flagSubspace F j := fun i j hij =>
    flagSubspace_mono F (Nat.succ_le_of_lt hij) (hvmem i)
  have hon : Orthonormal ℂ v := by
    refine ⟨hv1, fun i j hij => ?_⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact hvorth j _ (hlt i j h)
    · exact inner_eq_zero_symm.1 (hvorth i _ (hlt j i h))
  obtain ⟨A, hA⟩ := finiteOrthonormalFrame.unitaryMap_standard_surjective (𝕜 := ℂ) (le_refl n)
    ⟨fun i => (v i).ofLp, hon⟩
  refine ⟨A, (smul_standardFlag_eq_iff (Unitary.toUnits A) F).2 fun i j hij => ?_⟩
  have hcol : A.1.col i = (v i).ofLp := by
    have := congrFun (congrArg Subtype.val hA) i
    simp only [finiteOrthonormalFrame.coe_unitaryMap, finiteOrthonormalFrame.coe_standard,
      Fin.castLE_rfl, id_eq, mulVec_single_one] at this
    exact this
  change A.1.col i ∈ _
  rw [hcol]
  exact (mem_flagSubspace_iff F j _).1 (hlt i j hij)

end Transitive

/-- The unitary group acts transitively on the complete flags of `ℂⁿ`. -/
instance : IsPretransitive (unitaryGroup (Fin n) ℂ) (Flags n) :=
  .of_orbit (x₀ := standardFlag n) exists_unitary_flag_eq

/-- The general linear group acts transitively on the complete flags of `ℂⁿ`. -/
instance : IsPretransitive (GL (Fin n) ℂ) (Flags n) :=
  .of_orbit (x₀ := standardFlag n) fun F =>
    let ⟨A, hA⟩ := exists_unitary_flag_eq F
    ⟨Unitary.toUnits A, hA⟩

variable (n) in
/-- **The flag manifold as a homogeneous space of the unitary group.** The map
`A T(n) ↦ A ([e₁] ⊂ [e₁, e₂] ⊂ ⋯)` is an isomorphism of `U(n)`-spaces `U(n)/T(n) ≅ F(ℂⁿ)`, with
`T(n)` the torus of diagonal unitary matrices. -/
def flagsUnitaryEquivariantHomeomorph :
    EquivariantHomeomorph (unitaryGroup (Fin n) ℂ)
      (unitaryGroup (Fin n) ℂ ⧸ unitaryTorus (Fin n)) (Flags n) :=
  homogeneousSpaceEquivariantHomeomorph (standardFlag n) _ stabilizer_unitary_standardFlag
    (continuous_id.smul continuous_const)

/-- The isomorphism `U(n)/T(n) ≅ F(ℂⁿ)` sends the coset of `A` to `A` applied to the standard flag.
-/
theorem flagsUnitaryEquivariantHomeomorph_mk (A : unitaryGroup (Fin n) ℂ) :
    flagsUnitaryEquivariantHomeomorph n (A : unitaryGroup (Fin n) ℂ ⧸ unitaryTorus (Fin n)) =
      A • standardFlag n :=
  homogeneousSpaceEquivariantHomeomorph_mk _ _ _ _ A

variable (n) in
/-- **The flag manifold as a homogeneous space of the general linear group.** The map
`A B ↦ A ([e₁] ⊂ [e₁, e₂] ⊂ ⋯)` is an isomorphism of `GL(n, ℂ)`-spaces `GL(n, ℂ)/B ≅ F(ℂⁿ)`, with
`B` the group of upper triangular matrices. -/
def flagsGLEquivariantHomeomorph :
    EquivariantHomeomorph (GL (Fin n) ℂ)
      (GL (Fin n) ℂ ⧸ upperTriangularGroup (Fin n) ℂ) (Flags n) :=
  homogeneousSpaceEquivariantHomeomorph (standardFlag n) _ stabilizer_standardFlag
    (continuous_id.smul continuous_const)

/-- The isomorphism `GL(n, ℂ)/B ≅ F(ℂⁿ)` sends the coset of `A` to `A` applied to the standard flag.
-/
theorem flagsGLEquivariantHomeomorph_mk (A : GL (Fin n) ℂ) :
    flagsGLEquivariantHomeomorph n (A : GL (Fin n) ℂ ⧸ upperTriangularGroup (Fin n) ℂ) =
      A • standardFlag n :=
  homogeneousSpaceEquivariantHomeomorph_mk _ _ _ _ A

end TopComb
