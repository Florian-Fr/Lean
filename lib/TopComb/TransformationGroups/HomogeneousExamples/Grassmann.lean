module

public import TopComb.TransformationGroups.HomogeneousExamples.Basic
public import TauCeti.Topology.Grassmannian.Map
public import TauCeti.Topology.Grassmannian.Plucker

/-!
# Grassmann manifolds as homogeneous spaces

T. tom Dieck, *Transformation Groups*, I(2.13). Let `𝕜` be `ℝ` or `ℂ`, and let `U(n)` be the unitary
group over `𝕜`, so `O(n)` for `𝕜 = ℝ`. The Grassmannian of `k`-dimensional subspaces of `𝕜ⁿ` is
TauCeti's `TauCeti.finiteGrassmannian`.

* `GL(n, 𝕜)` acts on the Grassmannian by `A V = {A v | v ∈ V}`
  (`TopComb.grassmannianGLMulAction`), continuously in both variables
  (`TopComb.continuous_grassmannian_gl_smul`), and so does the subgroup `U(n)`
  (`TopComb.grassmannianUnitaryMulAction`). The two actions are instances in the scope
  `TopComb.HomogeneousExamples`.
* `TopComb.stabilizer_standardPlane`: the isotropy group of `[e₁, …, e_k]` in `U(k + m)` consists
  of the matrices `A ⊕ B` with `A ∈ U(k)` and `B ∈ U(m)`.
* `TopComb.grassmannianEquivariantHomeomorph`: `G_k(𝕜^(k + m)) ≅ U(k + m)/(U(k) × U(m))` as
  `U(k + m)`-spaces.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix TauCeti Topology

namespace TopComb

variable {𝕜 : Type*} [RCLike 𝕜] {r N : ℕ}

/-- The image `A V = {A v | v ∈ V}` of an `r`-dimensional subspace `V` of `𝕜^N` under an invertible
matrix `A`. -/
def grassmannianImage (A : GL (Fin N) 𝕜) (V : finiteGrassmannian 𝕜 r N) :
    finiteGrassmannian 𝕜 r N :=
  finiteGrassmannian.map A.1.mulVecLin (mulVec_injective_iff_isUnit.2 A.isUnit) V

/-- The image of a subspace `V` under `A` is `A V`. -/
theorem coe_grassmannianImage (A : GL (Fin N) 𝕜) (V : finiteGrassmannian 𝕜 r N) :
    (grassmannianImage A V).1 = V.1.map A.1.mulVecLin :=
  finiteGrassmannian.coe_map _ _ _

/-- `GL(N, 𝕜)` acts on the `r`-dimensional subspaces of `𝕜^N` by `A V = {A v | v ∈ V}`. -/
abbrev grassmannianGLMulAction : MulAction (GL (Fin N) 𝕜) (finiteGrassmannian 𝕜 r N) where
  smul := grassmannianImage
  one_smul V := Subtype.ext (by
    change (grassmannianImage 1 V).1 = V.1
    rw [coe_grassmannianImage, Units.val_one, mulVecLin_one, Submodule.map_id])
  mul_smul A B V := Subtype.ext (by
    change (grassmannianImage (A * B) V).1 = (grassmannianImage A (grassmannianImage B V)).1
    rw [coe_grassmannianImage, coe_grassmannianImage, coe_grassmannianImage, Units.val_mul,
      mulVecLin_mul, Submodule.map_comp])

namespace HomogeneousExamples

attribute [scoped instance] grassmannianGLMulAction

end HomogeneousExamples

open scoped HomogeneousExamples

/-- `U(N)` acts on the `r`-dimensional subspaces of `𝕜^N` as a subgroup of `GL(N, 𝕜)`. -/
abbrev grassmannianUnitaryMulAction :
    MulAction (unitaryGroup (Fin N) 𝕜) (finiteGrassmannian 𝕜 r N) :=
  MulAction.compHom _ Unitary.toUnits

namespace HomogeneousExamples

attribute [scoped instance] grassmannianUnitaryMulAction

end HomogeneousExamples

/-- A matrix `A ∈ GL(N, 𝕜)` acts on subspaces by `V ↦ A V`. -/
theorem coe_grassmannian_gl_smul (A : GL (Fin N) 𝕜) (V : finiteGrassmannian 𝕜 r N) :
    (A • V).1 = V.1.map A.1.mulVecLin :=
  coe_grassmannianImage A V

/-- A matrix `A ∈ U(N)` acts on subspaces by `V ↦ A V`. -/
theorem coe_grassmannian_unitary_smul (A : unitaryGroup (Fin N) 𝕜)
    (V : finiteGrassmannian 𝕜 r N) : (A • V).1 = V.1.map A.1.mulVecLin :=
  coe_grassmannianImage (Unitary.toUnits A) V

/-- The action `GL(N, 𝕜) × G_r(𝕜^N) → G_r(𝕜^N)` is continuous. -/
theorem continuous_grassmannian_gl_smul :
    Continuous fun p : GL (Fin N) 𝕜 × finiteGrassmannian 𝕜 r N => p.1 • p.2 := by
  have hq : IsQuotientMap (Prod.map id finiteGrassmannian.frameSpan :
      GL (Fin N) 𝕜 × finiteFullRankFrame 𝕜 r N → GL (Fin N) 𝕜 × finiteGrassmannian 𝕜 r N) :=
    (IsOpenQuotientMap.id.prodMap finiteGrassmannian.isOpenQuotientMap_frameSpan).isQuotientMap
  refine hq.continuous_iff.2 ?_
  have hc : Continuous fun p : GL (Fin N) 𝕜 × finiteFullRankFrame 𝕜 r N =>
      finiteFullRankFrame.map p.1.1.mulVecLin (mulVec_injective_iff_isUnit.2 p.1.isUnit) p.2 := by
    refine continuous_induced_rng.2 (continuous_pi fun i => ?_)
    refine ((Units.continuous_val.comp continuous_fst).matrix_mulVec
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))).congr fun p => ?_
    exact (congrFun (finiteFullRankFrame.coe_map p.1.1.mulVecLin
      (mulVec_injective_iff_isUnit.2 p.1.isUnit) p.2) i).symm
  refine (finiteGrassmannian.continuous_frameSpan.comp hc).congr fun p => ?_
  exact finiteGrassmannian.frameSpan_map _ _ _

instance : ContinuousSMul (GL (Fin N) 𝕜) (finiteGrassmannian 𝕜 r N) :=
  ⟨continuous_grassmannian_gl_smul⟩

/-- The inclusion of the unitary group in the general linear group is continuous. -/
theorem continuous_unitary_toUnits :
    Continuous (Unitary.toUnits : unitaryGroup (Fin N) 𝕜 → GL (Fin N) 𝕜) :=
  Units.continuous_iff.2 ⟨continuous_subtype_val, continuous_subtype_val.comp continuous_inv⟩

instance : ContinuousSMul (unitaryGroup (Fin N) 𝕜) (finiteGrassmannian 𝕜 r N) :=
  ⟨continuous_grassmannian_gl_smul.comp
    ((continuous_unitary_toUnits.comp continuous_fst).prodMk continuous_snd)⟩

variable (𝕜) in
/-- The subspace `[e₁, …, e_r]` of `𝕜^N` generated by the first `r` standard unit vectors. -/
def standardPlane (h : r ≤ N) : finiteGrassmannian 𝕜 r N :=
  finiteGrassmannian.frameSpan (finiteOrthonormalFrame.standard 𝕜 h).toFullRankFrame

/-- `[e₁, …, e_r]` consists of the vectors whose coordinates from the `r`-th on vanish. -/
theorem mem_standardPlane_iff (h : r ≤ N) (v : Fin N → 𝕜) :
    v ∈ (standardPlane 𝕜 h).1 ↔ ∀ i : Fin N, r ≤ i → v i = 0 := by
  rw [standardPlane, finiteGrassmannian.coe_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame,
    finiteOrthonormalFrame.coe_standard]
  constructor
  · intro hv i hi
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      refine Pi.single_eq_of_ne (fun hij => ?_) _
      have := congrArg Fin.val hij
      simp only [Fin.val_castLE] at this
      omega
    | zero => rfl
    | add x y _ _ hx hy => rw [Pi.add_apply, hx, hy, add_zero]
    | smul c x _ hx => rw [Pi.smul_apply, hx, smul_zero]
  · intro hv
    have : v = ∑ i, v i • (Pi.single i 1 : Fin N → 𝕜) := by
      simpa using (pi_eq_sum_univ' v)
    rw [this]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : (i : ℕ) < r
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · rw [hv i (not_lt.1 hi), zero_smul]
      exact Submodule.zero_mem _

/-- A subspace that contains the image of a subspace of the same dimension equals it. -/
theorem grassmannian_smul_eq_iff (A : GL (Fin N) 𝕜) (V W : finiteGrassmannian 𝕜 r N) :
    A • V = W ↔ ∀ v ∈ V.1, A.1 *ᵥ v ∈ W.1 := by
  constructor
  · rintro rfl v hv
    rw [coe_grassmannian_gl_smul]
    exact ⟨v, hv, rfl⟩
  · intro h
    refine Subtype.ext (Submodule.eq_of_le_of_finrank_eq ?_ ((A • V).2.trans W.2.symm))
    rw [coe_grassmannian_gl_smul]
    rintro _ ⟨v, hv, rfl⟩
    exact h v hv

/-- `A [e₁, …, e_r] = W` exactly when `W` contains the first `r` columns of `A`. -/
theorem smul_standardPlane_eq_iff (h : r ≤ N) (A : GL (Fin N) 𝕜) (W : finiteGrassmannian 𝕜 r N) :
    A • standardPlane 𝕜 h = W ↔ ∀ i : Fin N, (i : ℕ) < r → A.1.col i ∈ W.1 := by
  rw [grassmannian_smul_eq_iff]
  constructor
  · intro hA i hi
    rw [← mulVec_single_one]
    refine hA _ ((mem_standardPlane_iff h _).2 fun j hj => Pi.single_eq_of_ne ?_ _)
    rintro rfl
    omega
  · intro hA v hv
    rw [mem_standardPlane_iff] at hv
    rw [mulVec_eq_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : (i : ℕ) < r
    · rw [op_smul_eq_smul]
      exact Submodule.smul_mem _ _ (hA i hi)
    · rw [hv i (not_lt.1 hi)]
      simp

variable (𝕜) in
/-- The homomorphism `U(k) × U(m) → U(k + m)`, `(A, B) ↦ A ⊕ B`, onto the block diagonal unitary
matrices. -/
def unitaryBlockSum (k m : ℕ) :
    unitaryGroup (Fin k) 𝕜 × unitaryGroup (Fin m) 𝕜 →* unitaryGroup (Fin (k + m)) 𝕜 where
  toFun p := ⟨reindex finSumFinEquiv finSumFinEquiv (fromBlocks p.1.1 0 0 p.2.1),
    (reindex_fromBlocks_zero_zero_mem_unitaryGroup_iff _).2 ⟨p.1.2, p.2.2⟩⟩
  map_one' := Subtype.ext <| by simp [fromBlocks_one]
  map_mul' p q := Subtype.ext <| by
    simp only [reindex_apply, Submonoid.coe_mul, Prod.fst_mul, Prod.snd_mul, submatrix_mul_equiv,
      fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-- The matrix of `A ⊕ B` is the block diagonal matrix with blocks `A` and `B`. -/
theorem coe_unitaryBlockSum {k m : ℕ} (p : unitaryGroup (Fin k) 𝕜 × unitaryGroup (Fin m) 𝕜) :
    (unitaryBlockSum 𝕜 k m p).1 =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks p.1.1 0 0 p.2.1) :=
  rfl

/-- The homomorphism `(A, B) ↦ A ⊕ B` is injective. -/
theorem unitaryBlockSum_injective (k m : ℕ) : Function.Injective (unitaryBlockSum 𝕜 k m) :=
  fun p q h => by
    have h' := congrArg Subtype.val h
    rw [coe_unitaryBlockSum, coe_unitaryBlockSum] at h'
    obtain ⟨h₁, -, -, h₂⟩ := fromBlocks_inj.1 ((reindex _ _).injective h')
    exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)

/-- The homomorphism `(A, B) ↦ A ⊕ B` is continuous. -/
theorem continuous_unitaryBlockSum (k m : ℕ) : Continuous (unitaryBlockSum 𝕜 k m) :=
  continuous_induced_rng.2 (((continuous_subtype_val.comp continuous_fst).matrix_fromBlocks
    continuous_const continuous_const
    (continuous_subtype_val.comp continuous_snd)).matrix_submatrix _ _)

variable (𝕜) in
/-- The group `U(k) × U(m)` is isomorphic, as a topological group, to the group of the block
diagonal matrices in `U(k + m)`. -/
def unitaryBlockSumEquivRange (k m : ℕ) :
    unitaryGroup (Fin k) 𝕜 × unitaryGroup (Fin m) 𝕜 ≃ₜ* (unitaryBlockSum 𝕜 k m).range :=
  ContinuousMonoidHom.equivRangeOfIsEmbedding
    ⟨unitaryBlockSum 𝕜 k m, continuous_unitaryBlockSum k m⟩
    ((continuous_unitaryBlockSum k m).isClosedEmbedding
      (unitaryBlockSum_injective k m)).isEmbedding

/-- A unitary matrix is block diagonal as soon as its lower left block vanishes. -/
theorem mem_range_unitaryBlockSum_iff {k m : ℕ} {A : unitaryGroup (Fin (k + m)) 𝕜} :
    A ∈ (unitaryBlockSum 𝕜 k m).range ↔
      ∀ (i : Fin m) (j : Fin k), A.1 (Fin.natAdd k i) (Fin.castAdd m j) = 0 := by
  constructor
  · rintro ⟨p, rfl⟩ i j
    simp [coe_unitaryBlockSum]
  · intro h
    let M : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) 𝕜 :=
      (reindex finSumFinEquiv finSumFinEquiv).symm A.1
    have hM : M ∈ unitaryGroup (Fin k ⊕ Fin m) 𝕜 := by
      change A.1.submatrix finSumFinEquiv finSumFinEquiv ∈ _
      exact submatrix_equiv_mem_unitary.2 A.2
    have h21 : M.toBlocks₂₁ = 0 := by
      ext i j
      simpa [M, toBlocks₂₁] using h i j
    have hMb : M = fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ 0 M.toBlocks₂₂ := by
      rw [← h21, fromBlocks_toBlocks]
    have hs := mem_unitaryGroup_iff'.1 hM
    rw [hMb, star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply,
      ← fromBlocks_one, fromBlocks_inj] at hs
    simp only [conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero] at hs
    have h12 : M.toBlocks₁₂ = 0 := by
      have h11 := mul_eq_one_comm.1 hs.1
      calc M.toBlocks₁₂ = (M.toBlocks₁₁ * M.toBlocks₁₁ᴴ) * M.toBlocks₁₂ := by
            rw [h11, Matrix.one_mul]
        _ = 0 := by rw [Matrix.mul_assoc, hs.2.1, Matrix.mul_zero]
    simp only [h12, Matrix.mul_zero, zero_add] at hs
    refine ⟨(⟨M.toBlocks₁₁, mem_unitaryGroup_iff'.2 hs.1⟩,
      ⟨M.toBlocks₂₂, mem_unitaryGroup_iff'.2 hs.2.2.2⟩), Subtype.ext ?_⟩
    rw [coe_unitaryBlockSum]
    change reindex _ _ (fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂) = A.1
    rw [← h12, ← h21, fromBlocks_toBlocks]
    exact Equiv.apply_symm_apply _ _

/-- The isotropy group of `[e₁, …, e_k]` in `U(k + m)` consists of the block diagonal matrices
`A ⊕ B` with `A ∈ U(k)` and `B ∈ U(m)`. -/
theorem stabilizer_standardPlane (k m : ℕ) :
    stabilizer (unitaryGroup (Fin (k + m)) 𝕜) (standardPlane 𝕜 (Nat.le_add_right k m)) =
      (unitaryBlockSum 𝕜 k m).range := by
  ext A
  rw [mem_stabilizer_iff, mem_range_unitaryBlockSum_iff]
  change Unitary.toUnits A • standardPlane 𝕜 (Nat.le_add_right k m) = _ ↔ _
  rw [smul_standardPlane_eq_iff]
  simp only [mem_standardPlane_iff]
  constructor
  · intro h i j
    exact h (Fin.castAdd m j) j.2 (Fin.natAdd k i) (by simp)
  · intro h j hj i hi
    have h' := h ⟨i - k, by omega⟩ ⟨j, hj⟩
    have hi' : Fin.natAdd k (⟨i - k, by omega⟩ : Fin m) = i :=
      Fin.ext (by simp only [Fin.val_natAdd]; omega)
    rw [hi'] at h'
    exact h'

/-- `U(N)` acts transitively on the `r`-dimensional subspaces of `𝕜^N`. -/
theorem exists_unitary_smul_standardPlane (h : r ≤ N) (V : finiteGrassmannian 𝕜 r N) :
    ∃ A : unitaryGroup (Fin N) 𝕜, A • standardPlane 𝕜 h = V := by
  obtain ⟨f, rfl⟩ := finiteGrassmannian.frameSpan_toFullRankFrame_surjective V
  obtain ⟨A, rfl⟩ := finiteOrthonormalFrame.unitaryMap_standard_surjective (𝕜 := 𝕜) h f
  refine ⟨A, (smul_standardPlane_eq_iff h (Unitary.toUnits A) _).2 fun i hi => ?_⟩
  rw [finiteGrassmannian.coe_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  refine Submodule.subset_span ⟨⟨i, hi⟩, ?_⟩
  rw [finiteOrthonormalFrame.coe_unitaryMap, finiteOrthonormalFrame.coe_standard]
  exact mulVec_single_one _ _

instance : IsPretransitive (unitaryGroup (Fin N) 𝕜) (finiteGrassmannian 𝕜 r N) := by
  by_cases h : r ≤ N
  · exact .of_orbit (x₀ := standardPlane 𝕜 h) (exists_unitary_smul_standardPlane h)
  · have := finiteGrassmannian.isEmpty_of_lt (𝕜 := 𝕜) (not_le.1 h)
    exact ⟨fun V => isEmptyElim V⟩

variable (𝕜) in
/-- **Grassmann manifolds as homogeneous spaces.** The map
`A (U(k) × U(m)) ↦ A [e₁, …, e_k]` is an isomorphism of `U(k + m)`-spaces from
`U(k + m)/(U(k) × U(m))`, with `U(k) × U(m)` the subgroup of the block diagonal matrices, to the
Grassmannian of `k`-dimensional subspaces of `𝕜^(k + m)`. For `𝕜 = ℝ` the groups are `O(k + m)`
and `O(k) × O(m)`. -/
def grassmannianEquivariantHomeomorph (k m : ℕ) :
    EquivariantHomeomorph (unitaryGroup (Fin (k + m)) 𝕜)
      (unitaryGroup (Fin (k + m)) 𝕜 ⧸ (unitaryBlockSum 𝕜 k m).range)
      (finiteGrassmannian 𝕜 k (k + m)) :=
  homogeneousSpaceEquivariantHomeomorph (standardPlane 𝕜 (Nat.le_add_right k m)) _
    (stabilizer_standardPlane k m) (continuous_id.smul continuous_const)

/-- The isomorphism onto the Grassmann manifold sends the coset of `A` to `A [e₁, …, e_k]`. -/
theorem grassmannianEquivariantHomeomorph_mk (k m : ℕ) (A : unitaryGroup (Fin (k + m)) 𝕜) :
    grassmannianEquivariantHomeomorph 𝕜 k m
        (A : unitaryGroup (Fin (k + m)) 𝕜 ⧸ (unitaryBlockSum 𝕜 k m).range) =
      A • standardPlane 𝕜 (Nat.le_add_right k m) :=
  homogeneousSpaceEquivariantHomeomorph_mk _ _ _ _ A

end TopComb
