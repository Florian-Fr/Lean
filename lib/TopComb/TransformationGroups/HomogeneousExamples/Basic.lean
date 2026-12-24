module

public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import TauCeti.Topology.Algebra.GroupAction.Transitive
public import TauCeti.Topology.Grassmannian.FrameQuotient

/-!
# Homogeneous spaces: the isomorphism `G/H ≅ X`, spheres and Stiefel manifolds

T. tom Dieck, *Transformation Groups*, I(2.13). If a topological group `G` acts transitively on a
Hausdorff space `X`, `H` is the isotropy group of a point `x`, and `G/H` is compact, then
`g H ↦ g x` is an isomorphism of `G`-spaces `G/H ≅ X`
(`TopComb.homogeneousSpaceEquivariantHomeomorph`).

The examples in this file are, for `𝕜 = ℝ` and `𝕜 = ℂ` at once, with `U(n)` the unitary group over
`𝕜` (so `O(n)` for `𝕜 = ℝ`):

* the Stiefel manifolds `V_k(𝕜^(k + m)) ≅ U(k + m)/U(m)` of orthonormal `k`-frames, from the
  corresponding homeomorphisms of TauCeti (`TopComb.stiefelEquivariantHomeomorph`);
* the unit spheres `S(𝕜^(1 + m)) ≅ U(1 + m)/U(m)` (`TopComb.unitarySphereEquivariantHomeomorph`).

In both cases `U(m)` is the subgroup of the matrices `1 ⊕ B`.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix TauCeti

namespace TopComb

section General

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [IsPretransitive G X] [T2Space X]

/-- Let `G` act transitively on the Hausdorff space `X` with continuous orbit map `g ↦ g x`, and
let `H` be the isotropy group of `x`. If `G/H` is compact, then `g H ↦ g x` is an isomorphism of
`G`-spaces `G/H ≅ X`. -/
def homogeneousSpaceEquivariantHomeomorph (x : X) (H : Subgroup G) (hH : stabilizer G x = H)
    (hx : Continuous fun g : G => g • x) [hc : CompactSpace (G ⧸ H)] :
    EquivariantHomeomorph G (G ⧸ H) X := by
  subst hH
  exact ⟨quotientStabilizerHomeomorph G x hx, quotientStabilizerHomeomorph_smul G x hx⟩

/-- The isomorphism `G/H ≅ X` sends `g H` to `g x`. -/
@[simp]
theorem homogeneousSpaceEquivariantHomeomorph_mk (x : X) (H : Subgroup G)
    (hH : stabilizer G x = H) (hx : Continuous fun g : G => g • x) [hc : CompactSpace (G ⧸ H)]
    (g : G) : homogeneousSpaceEquivariantHomeomorph x H hH hx (g : G ⧸ H) = g • x := by
  subst hH
  exact quotientStabilizerHomeomorph_mk G x hx g

end General

variable (𝕜 : Type*) [RCLike 𝕜]

section Stiefel

/-- The group `U(m)` is isomorphic, as a topological group, to the group of the matrices `1 ⊕ B`
with `B ∈ U(m)`. -/
def fromBlocksOneEquivRange (k m : ℕ) :
    unitaryGroup (Fin m) 𝕜 ≃ₜ* (UnitaryGroup.fromBlocksOne 𝕜 k m).range :=
  ContinuousMonoidHom.equivRangeOfIsEmbedding
    ⟨UnitaryGroup.fromBlocksOne 𝕜 k m, UnitaryGroup.continuous_fromBlocksOne m⟩
    ((UnitaryGroup.continuous_fromBlocksOne m).isClosedEmbedding
      (UnitaryGroup.fromBlocksOne_injective 𝕜 k)).isEmbedding

/-- The isotropy group of the standard frame `(e₁, …, e_k)` in `U(k + m)` consists of the matrices
`1 ⊕ B` with `B ∈ U(m)`. -/
theorem stabilizer_standardFrame (k m : ℕ) :
    letI := finiteOrthonormalFrame.unitaryMulAction 𝕜 k (k + m)
    stabilizer (unitaryGroup (Fin (k + m)) 𝕜)
        (finiteOrthonormalFrame.standard 𝕜 (Nat.le_add_right k m)) =
      (UnitaryGroup.fromBlocksOne 𝕜 k m).range := by
  let _ := finiteOrthonormalFrame.unitaryMulAction 𝕜 k (k + m)
  rw [finiteOrthonormalFrame.range_fromBlocksOne_eq_unitaryStabilizer]
  ext A
  rw [mem_stabilizer_iff, finiteOrthonormalFrame.mem_unitaryStabilizer_iff]
  rfl

/-- **Stiefel manifolds as homogeneous spaces.** The group `U(k + m)` acts on the orthonormal
`k`-frames of `𝕜^(k + m)` by `A (x₁, …, x_k) = (A x₁, …, A x_k)`, and `A U(m) ↦ (A e₁, …, A e_k)` is
an isomorphism of `U(k + m)`-spaces from `U(k + m)/U(m)`, with `U(m)` the subgroup of the matrices
`1 ⊕ B`, to the Stiefel manifold. For `𝕜 = ℝ` the groups are `O(k + m)` and `O(m)`. -/
def stiefelEquivariantHomeomorph (k m : ℕ) :
    letI := finiteOrthonormalFrame.unitaryMulAction 𝕜 k (k + m)
    EquivariantHomeomorph (unitaryGroup (Fin (k + m)) 𝕜)
      (unitaryGroup (Fin (k + m)) 𝕜 ⧸ (UnitaryGroup.fromBlocksOne 𝕜 k m).range)
      (finiteOrthonormalFrame 𝕜 k (k + m)) :=
  letI := finiteOrthonormalFrame.unitaryMulAction 𝕜 k (k + m)
  haveI : IsPretransitive (unitaryGroup (Fin (k + m)) 𝕜) (finiteOrthonormalFrame 𝕜 k (k + m)) :=
    .of_orbit (finiteOrthonormalFrame.unitaryMap_standard_surjective (Nat.le_add_right k m))
  homogeneousSpaceEquivariantHomeomorph
    (finiteOrthonormalFrame.standard 𝕜 (Nat.le_add_right k m)) _
    (stabilizer_standardFrame 𝕜 k m)
    (finiteOrthonormalFrame.continuous_unitaryMap.comp (continuous_id.prodMk continuous_const))

/-- The isomorphism onto the Stiefel manifold sends the coset of `A` to the frame `(A e₁, …, A
e_k)`. -/
theorem stiefelEquivariantHomeomorph_mk (k m : ℕ) (A : unitaryGroup (Fin (k + m)) 𝕜) :
    letI := finiteOrthonormalFrame.unitaryMulAction 𝕜 k (k + m)
    stiefelEquivariantHomeomorph 𝕜 k m
        (A : unitaryGroup (Fin (k + m)) 𝕜 ⧸ (UnitaryGroup.fromBlocksOne 𝕜 k m).range) =
      finiteOrthonormalFrame.unitaryMap A
        (finiteOrthonormalFrame.standard 𝕜 (Nat.le_add_right k m)) :=
  letI := finiteOrthonormalFrame.unitaryMulAction 𝕜 k (k + m)
  haveI : IsPretransitive (unitaryGroup (Fin (k + m)) 𝕜) (finiteOrthonormalFrame 𝕜 k (k + m)) :=
    .of_orbit (finiteOrthonormalFrame.unitaryMap_standard_surjective (Nat.le_add_right k m))
  homogeneousSpaceEquivariantHomeomorph_mk _ _ _ _ A

end Stiefel

section Sphere

variable {n : ℕ}

/-- `U(n)` acts on `𝕜ⁿ` by multiplication of matrices and columns. -/
theorem ofLp_unitaryGroup_smul (A : unitaryGroup (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) :
    (A • v).ofLp = A.1 *ᵥ v.ofLp :=
  rfl

/-- A unitary matrix preserves the norm of `𝕜ⁿ`. -/
theorem norm_unitaryGroup_smul (A : unitaryGroup (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) :
    ‖A • v‖ = ‖v‖ := by
  have h := mem_unitaryGroup_iff_inner_toEuclideanCLM.1 A.2 v v
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖toEuclideanCLM (𝕜 := 𝕜) A.1 v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

/-- The action of `U(n)` on `𝕜ⁿ` is continuous. -/
theorem continuousSMul_unitaryGroup_euclideanSpace (n : ℕ) :
    ContinuousSMul (unitaryGroup (Fin n) 𝕜) (EuclideanSpace 𝕜 (Fin n)) :=
  ⟨(PiLp.continuous_toLp 2 _).comp ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
    ((PiLp.continuous_ofLp 2 _).comp continuous_snd))⟩

/-- The action of `U(n)` on the unit sphere of `𝕜ⁿ` by matrix multiplication. -/
abbrev unitarySphereMulAction (n : ℕ) :
    MulAction (unitaryGroup (Fin n) 𝕜) (sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1) where
  smul A v := ⟨A • v.1, by
    rw [mem_sphere_zero_iff_norm, norm_unitaryGroup_smul]
    exact mem_sphere_zero_iff_norm.1 v.2⟩
  one_smul v := Subtype.ext (one_smul _ v.1)
  mul_smul A B v := Subtype.ext (mul_smul A B v.1)

/-- The action of the unitary group on the unit sphere is the restriction of the action on `𝕜ⁿ`. -/
theorem coe_unitarySphere_smul (A : unitaryGroup (Fin n) 𝕜)
    (v : sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1) :
    letI := unitarySphereMulAction 𝕜 n
    (A • v).1 = A • v.1 :=
  rfl

/-- The action of `U(n)` on the unit sphere of `𝕜ⁿ` is continuous. -/
theorem continuousSMul_unitarySphere (n : ℕ) :
    letI := unitarySphereMulAction 𝕜 n
    ContinuousSMul (unitaryGroup (Fin n) 𝕜) (sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1) :=
  letI := unitarySphereMulAction 𝕜 n
  haveI := continuousSMul_unitaryGroup_euclideanSpace 𝕜 n
  ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

/-- The first unit vector of `𝕜^(1 + m)`, as a point of the unit sphere. -/
def unitarySphereBasePoint (m : ℕ) : sphere (0 : EuclideanSpace 𝕜 (Fin (1 + m))) 1 :=
  ⟨EuclideanSpace.single (Fin.castAdd m 0) 1, by simp⟩

/-- The orthonormal `1`-frame of a unit vector. -/
def unitVectorFrame (v : sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1) :
    finiteOrthonormalFrame 𝕜 1 n :=
  ⟨fun _ => v.1.ofLp, ⟨fun _ => mem_sphere_zero_iff_norm.1 v.2,
    fun i j hij => absurd (Subsingleton.elim i j) hij⟩⟩

/-- A unit vector is determined by the `1`-frame which it forms. -/
theorem unitVectorFrame_injective :
    Function.Injective (unitVectorFrame 𝕜 : sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1 → _) :=
  fun _ _ h => Subtype.ext (WithLp.ofLp_injective 2 (congrFun (congrArg Subtype.val h) 0))

/-- The passage from unit vectors to `1`-frames is equivariant for the unitary group. -/
theorem unitVectorFrame_smul (A : unitaryGroup (Fin n) 𝕜)
    (v : sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1) :
    letI := unitarySphereMulAction 𝕜 n
    unitVectorFrame 𝕜 (A • v) = finiteOrthonormalFrame.unitaryMap A (unitVectorFrame 𝕜 v) :=
  Subtype.ext (by rw [finiteOrthonormalFrame.coe_unitaryMap]; rfl)

/-- The first unit vector forms the standard `1`-frame. -/
theorem unitVectorFrame_basePoint (m : ℕ) :
    unitVectorFrame 𝕜 (unitarySphereBasePoint 𝕜 m) =
      finiteOrthonormalFrame.standard 𝕜 (Nat.le_add_right 1 m) := by
  refine Subtype.ext (funext fun i => ?_)
  obtain rfl := Subsingleton.elim i 0
  rw [finiteOrthonormalFrame.coe_standard]
  rfl

/-- `U(1 + m)` acts transitively on the unit sphere of `𝕜^(1 + m)`. -/
theorem isPretransitive_unitarySphere (m : ℕ) :
    letI := unitarySphereMulAction 𝕜 (1 + m)
    IsPretransitive (unitaryGroup (Fin (1 + m)) 𝕜)
      (sphere (0 : EuclideanSpace 𝕜 (Fin (1 + m))) 1) := by
  let _ := unitarySphereMulAction 𝕜 (1 + m)
  refine .of_orbit (x₀ := unitarySphereBasePoint 𝕜 m) fun v => ?_
  obtain ⟨A, hA⟩ := finiteOrthonormalFrame.unitaryMap_standard_surjective (𝕜 := 𝕜)
    (Nat.le_add_right 1 m) (unitVectorFrame 𝕜 v)
  exact ⟨A, unitVectorFrame_injective 𝕜 (by
    rw [unitVectorFrame_smul, unitVectorFrame_basePoint]; exact hA)⟩

/-- The isotropy group of the first unit vector in `U(1 + m)` consists of the matrices `1 ⊕ B`
with `B ∈ U(m)`. -/
theorem stabilizer_unitarySphereBasePoint (m : ℕ) :
    letI := unitarySphereMulAction 𝕜 (1 + m)
    stabilizer (unitaryGroup (Fin (1 + m)) 𝕜) (unitarySphereBasePoint 𝕜 m) =
      (UnitaryGroup.fromBlocksOne 𝕜 1 m).range := by
  let _ := unitarySphereMulAction 𝕜 (1 + m)
  rw [finiteOrthonormalFrame.range_fromBlocksOne_eq_unitaryStabilizer]
  ext A
  rw [mem_stabilizer_iff, finiteOrthonormalFrame.mem_unitaryStabilizer_iff,
    ← unitVectorFrame_basePoint, ← unitVectorFrame_smul]
  exact (unitVectorFrame_injective 𝕜).eq_iff.symm

/-- **Spheres as homogeneous spaces of the unitary groups.** The map `A U(m) ↦ A e₁` is an
isomorphism of `U(1 + m)`-spaces from `U(1 + m)/U(m)`, with `U(m)` the subgroup of the matrices
`1 ⊕ B`, to the unit sphere of `𝕜^(1 + m)`; for `𝕜 = ℂ` this is the sphere of dimension `2 m + 1`.
-/
def unitarySphereEquivariantHomeomorph (m : ℕ) :
    letI := unitarySphereMulAction 𝕜 (1 + m)
    EquivariantHomeomorph (unitaryGroup (Fin (1 + m)) 𝕜)
      (unitaryGroup (Fin (1 + m)) 𝕜 ⧸ (UnitaryGroup.fromBlocksOne 𝕜 1 m).range)
      (sphere (0 : EuclideanSpace 𝕜 (Fin (1 + m))) 1) :=
  letI := unitarySphereMulAction 𝕜 (1 + m)
  haveI := isPretransitive_unitarySphere 𝕜 m
  haveI := continuousSMul_unitarySphere 𝕜 (1 + m)
  homogeneousSpaceEquivariantHomeomorph (unitarySphereBasePoint 𝕜 m) _
    (stabilizer_unitarySphereBasePoint 𝕜 m) (continuous_id.smul continuous_const)

/-- The isomorphism onto the unit sphere sends the coset of `A` to `A e₁`. -/
theorem unitarySphereEquivariantHomeomorph_mk (m : ℕ) (A : unitaryGroup (Fin (1 + m)) 𝕜) :
    letI := unitarySphereMulAction 𝕜 (1 + m)
    unitarySphereEquivariantHomeomorph 𝕜 m
        (A : unitaryGroup (Fin (1 + m)) 𝕜 ⧸ (UnitaryGroup.fromBlocksOne 𝕜 1 m).range) =
      A • unitarySphereBasePoint 𝕜 m :=
  letI := unitarySphereMulAction 𝕜 (1 + m)
  haveI := isPretransitive_unitarySphere 𝕜 m
  haveI := continuousSMul_unitarySphere 𝕜 (1 + m)
  homogeneousSpaceEquivariantHomeomorph_mk _ _ _ _ A

end Sphere

end TopComb
