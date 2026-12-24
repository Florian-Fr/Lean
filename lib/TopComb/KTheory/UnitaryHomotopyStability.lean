module

public import TopComb.KTheory.UnitaryHomotopyReal
public import TopComb.GCW.Lifting
public import TopComb.Homotopy.Sphere
public import TopComb.Homotopy.UnitaryStability
public import TauCeti.Topology.Grassmannian.StiefelFibration.Stability
import all TopComb.Homotopy.UnitaryStability

@[expose] public section

/-!
# From stable families to unitary and orthogonal groups

* `TopComb.orthonormalization`: the Gram-Schmidt retraction of the general linear group onto the
  unitary group, over `ℝ` and `ℂ`;
* `TopComb.nullhomotopic_of_comp_isNConnected`: a map `g : S^k → X` is null-homotopic if `f ∘ g` is
  null-homotopic for a `(k + 1)`-connected map `f`;
* `TopComb.nullhomotopic_unitaryGroup_of_family`, `TopComb.nullhomotopic_orthogonalGroup_of_family`:
  a map `g` of a sphere into `U(N)` or `SO(N)` is null-homotopic for large `N` if the family
  `g ⊕ 1` is homotopic to a constant family of linear automorphisms.
-/

noncomputable section

open Set Topology CategoryTheory Function Matrix InnerProductSpace
open Metric (sphere closedBall)
open scoped unitInterval

namespace TopComb

/-! ### The Gram-Schmidt retraction -/

section GramSchmidt

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

/-- The columns of a matrix, as vectors of the Euclidean space. -/
def euclideanColumn (A : Matrix (Fin n) (Fin n) 𝕜) (j : Fin n) : EuclideanSpace 𝕜 (Fin n) :=
  WithLp.toLp 2 fun i => A i j

/-- The matrix whose columns arise from the columns of `A` by the Gram-Schmidt process. -/
def orthonormalization (A : Matrix (Fin n) (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  .of fun i j => (gramSchmidtNormed 𝕜 (euclideanColumn A) j : EuclideanSpace 𝕜 (Fin n)) i

theorem mem_unitaryGroup_iff_orthonormal {v : Fin n → EuclideanSpace 𝕜 (Fin n)} :
    (Matrix.of fun i j => v j i) ∈ unitaryGroup (Fin n) 𝕜 ↔ Orthonormal 𝕜 v := by
  rw [mem_unitaryGroup_iff', orthonormal_iff_ite, ← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply]
  refine Eq.congr_left (Finset.sum_congr rfl fun k _ => ?_)
  rw [Matrix.star_apply, Matrix.of_apply, Matrix.of_apply, RCLike.inner_apply, mul_comm]
  rfl

theorem orthonormalization_mem {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : LinearIndependent 𝕜 (euclideanColumn A)) :
    orthonormalization A ∈ unitaryGroup (Fin n) 𝕜 :=
  mem_unitaryGroup_iff_orthonormal.2 (gramSchmidtNormed_orthonormal hA)

theorem orthonormalization_eq_self {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A ∈ unitaryGroup (Fin n) 𝕜) : orthonormalization A = A := by
  have h : Orthonormal 𝕜 (euclideanColumn A) := mem_unitaryGroup_iff_orthonormal.1 hA
  ext i j
  change (gramSchmidtNormed 𝕜 (euclideanColumn A) j : EuclideanSpace 𝕜 (Fin n)) i = _
  rw [gramSchmidtNormed, gramSchmidt_of_orthogonal 𝕜 h.2, h.1 j]
  simp [euclideanColumn]

theorem continuous_orthonormalization {Y : Type*} [TopologicalSpace Y]
    {A : Y → Matrix (Fin n) (Fin n) 𝕜} (hA : Continuous A)
    (h : ∀ y, LinearIndependent 𝕜 (euclideanColumn (A y))) :
    Continuous fun y => orthonormalization (A y) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h1 := Continuous.gramSchmidtNormed (𝕜 := 𝕜) (v := fun k y => euclideanColumn (A y) k) j
    (fun k _ => (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => (continuous_apply_apply i k).comp hA))
    (fun y => (h y).linearIndepOn _)
  exact (PiLp.continuous_apply 2 _ i).comp h1

end GramSchmidt

/-! ### Families of block matrices -/

section Blocks

variable {𝕜 : Type} [RCLike 𝕜]

variable (𝕜) in
/-- The coordinates of `𝕜ᴺ × 𝕜ᵐ` in the order of the block matrices `diag(1, B)`. -/
def blockCoordinates (N m : ℕ) : ((Fin N → 𝕜) × (Fin m → 𝕜)) ≃ₗ[𝕜] (Fin (m + N) → 𝕜) :=
  (LinearEquiv.prodComm 𝕜 _ _).trans ((LinearEquiv.sumArrowLequivProdArrow _ _ 𝕜 𝕜).symm.trans
    (LinearEquiv.funCongrLeft 𝕜 𝕜 finSumFinEquiv.symm))

theorem blockCoordinates_apply (N m : ℕ) (w : (Fin N → 𝕜) × (Fin m → 𝕜)) :
    blockCoordinates 𝕜 N m w = Sum.elim w.2 w.1 ∘ finSumFinEquiv.symm := rfl

/-- The matrix of an automorphism of `𝕜ᴺ × 𝕜ᵐ`. -/
def blockMatrix {N m : ℕ} (F : ((Fin N → 𝕜) × (Fin m → 𝕜)) ≃ₗ[𝕜] (Fin N → 𝕜) × (Fin m → 𝕜)) :
    Matrix (Fin (m + N)) (Fin (m + N)) 𝕜 :=
  LinearMap.toMatrix' (((blockCoordinates 𝕜 N m).symm.trans F).trans
    (blockCoordinates 𝕜 N m)).toLinearMap

theorem linearIndependent_blockMatrix {N m : ℕ}
    (F : ((Fin N → 𝕜) × (Fin m → 𝕜)) ≃ₗ[𝕜] (Fin N → 𝕜) × (Fin m → 𝕜)) :
    LinearIndependent 𝕜 (euclideanColumn (blockMatrix F)) := by
  let e := (((blockCoordinates 𝕜 N m).symm.trans F).trans (blockCoordinates 𝕜 N m)).trans
    (WithLp.linearEquiv 2 𝕜 (Fin (m + N) → 𝕜)).symm
  have h : euclideanColumn (blockMatrix F) = e ∘ Pi.basisFun 𝕜 (Fin (m + N)) := by
    funext j
    refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
    rw [Pi.basisFun_apply]
    exact LinearMap.toMatrix'_apply _ i j
  rw [h]
  exact (Pi.basisFun 𝕜 (Fin (m + N))).linearIndependent.map' e.toLinearMap (LinearEquiv.ker e)

theorem IsContinuousFamily.continuous_blockMatrix {Y : Type} [TopologicalSpace Y] {N m : ℕ}
    {H : Y → ((Fin N → 𝕜) × (Fin m → 𝕜)) ≃ₗ[𝕜] (Fin N → 𝕜) × (Fin m → 𝕜)}
    (hH : IsContinuousFamily H) : Continuous fun y => blockMatrix (H y) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h : Continuous fun y => blockCoordinates 𝕜 N m
      (H y ((blockCoordinates 𝕜 N m).symm (Pi.single j 1))) :=
    (blockCoordinates 𝕜 N m).toLinearMap.continuous_of_finiteDimensional.comp
      (hH.continuous.comp (continuous_id.prodMk continuous_const))
  exact ((continuous_apply i).comp h).congr fun y => (LinearMap.toMatrix'_apply
    (((blockCoordinates 𝕜 N m).symm.trans (H y)).trans (blockCoordinates 𝕜 N m)).toLinearMap
      i j).symm

theorem blockMatrix_prodCongr {N m : ℕ} (B : unitaryGroup (Fin N) 𝕜) :
    blockMatrix ((UnitaryGroup.toLinearEquiv B).prodCongr (.refl 𝕜 (Fin m → 𝕜))) =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 0 0 (B : Matrix _ _ 𝕜)) := by
  refine (LinearEquiv.eq_symm_apply (LinearMap.toMatrix' (R := 𝕜))).1 (LinearMap.ext fun v => ?_)
  obtain ⟨w, rfl⟩ := (blockCoordinates 𝕜 N m).surjective v
  change blockCoordinates 𝕜 N m (((UnitaryGroup.toLinearEquiv B).prodCongr (.refl 𝕜 (Fin m → 𝕜)))
    ((blockCoordinates 𝕜 N m).symm (blockCoordinates 𝕜 N m w))) =
      (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 0 0 (B : Matrix _ _ 𝕜))) *ᵥ
        blockCoordinates 𝕜 N m w
  rw [LinearEquiv.symm_apply_apply, blockCoordinates_apply, blockCoordinates_apply,
    Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Matrix.one_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  rfl

/-- **A homotopy of block matrices**: a homotopy from a constant family of automorphisms of
`𝕜ᴺ × 𝕜ᵐ` to the family `g ⊕ 1`, for a map `g` into the unitary group, gives a homotopy of unitary
matrices. -/
theorem exists_unitary_homotopy_of_family {X : Type} [TopologicalSpace X] {N m : ℕ}
    (g : X → unitaryGroup (Fin N) 𝕜)
    {H : X × I → ((Fin N → 𝕜) × (Fin m → 𝕜)) ≃ₗ[𝕜] (Fin N → 𝕜) × (Fin m → 𝕜)}
    (hH : IsContinuousFamily H) {L : ((Fin N → 𝕜) × (Fin m → 𝕜)) ≃ₗ[𝕜] (Fin N → 𝕜) × (Fin m → 𝕜)}
    (h0 : ∀ x, H (x, 0) = L)
    (h1 : ∀ x, H (x, 1) = (UnitaryGroup.toLinearEquiv (g x)).prodCongr (.refl 𝕜 (Fin m → 𝕜))) :
    ∃ (F : C(X × I, unitaryGroup (Fin (m + N)) 𝕜)) (c : unitaryGroup (Fin (m + N)) 𝕜),
      (∀ x, F (x, 0) = c) ∧ ∀ x, F (x, 1) = Matrix.UnitaryGroup.fromBlocksOne 𝕜 m N (g x) := by
  refine ⟨⟨fun p => ⟨orthonormalization (blockMatrix (H p)),
    orthonormalization_mem (linearIndependent_blockMatrix _)⟩,
      (continuous_orthonormalization hH.continuous_blockMatrix fun p =>
        linearIndependent_blockMatrix _).subtype_mk _⟩,
    ⟨orthonormalization (blockMatrix L), orthonormalization_mem (linearIndependent_blockMatrix _)⟩,
    fun x => Subtype.ext (congrArg (fun F => orthonormalization (blockMatrix F)) (h0 x)),
    fun x => Subtype.ext ?_⟩
  change orthonormalization (blockMatrix (H (x, 1))) = _
  rw [h1, blockMatrix_prodCongr, ← Matrix.UnitaryGroup.coe_fromBlocksOne]
  exact orthonormalization_eq_self (Matrix.UnitaryGroup.fromBlocksOne 𝕜 m N (g x)).2

end Blocks

/-! ### Maps of spheres and connected maps -/

section Connected

/-- **Maps of spheres and connected maps**: let `f : X → Y` be `(k + 1)`-connected and let
`g : S^k → X` be a map such that `f ∘ g` is null-homotopic. Then `g` is null-homotopic. -/
theorem nullhomotopic_of_comp_isNConnected {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {n : ℕ} (hf : f.IsNConnected n) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E ≤ n)
    {g : C(sphere (0 : E) 1, X)} (h : (f.comp g).Nullhomotopic) : g.Nullhomotopic := by
  let q := Module.finrank ℝ E
  let L : (Fin q → ℝ) ≃L[ℝ] E := .ofFinrankEq (by simp [q])
  let e := unitSphereHomeomorph L
  let g' : C(sphere (0 : Fin q → ℝ) 1, X) := g.comp ⟨e, e.continuous⟩
  have h2 : (f.comp g').Nullhomotopic := h.comp_left ⟨e, e.continuous⟩
  obtain ⟨b, hb⟩ := (f.comp g').nullhomotopic_iff_exists_extension_closedBall.1 h2
  have hs : ∀ x : CubeDisk.boundary q, ((x : CubeDisk q) : Fin q → ℝ) ∈
      sphere (0 : Fin q → ℝ) 1 := fun x => mem_sphere_zero_iff_norm.2 x.2
  obtain ⟨a, ha, -⟩ := hf.hasDiskLifting hE
    (g'.comp ⟨fun x => ⟨x, hs x⟩, by fun_prop⟩) b fun x => hb ⟨x, hs x⟩
  have h3 : g'.Nullhomotopic := g'.nullhomotopic_iff_exists_extension_closedBall.2 ⟨a, fun y =>
    ha ⟨⟨y, Metric.sphere_subset_closedBall y.2⟩, mem_sphere_zero_iff_norm.1 y.2⟩⟩
  have h4 := h3.comp_left ⟨e.symm, e.symm.continuous⟩
  rwa [show g'.comp ⟨e.symm, e.symm.continuous⟩ = g from
    ContinuousMap.ext fun x => congrArg g (e.apply_symm_apply x)] at h4

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The inclusion `B ↦ diag(1_r, B)` of `U(m)` in `U(r + m)` is `2m`-connected. -/
theorem isNConnected_unitary_fromBlocksOne (r m : ℕ) :
    (⟨Matrix.UnitaryGroup.fromBlocksOne ℂ r m, Matrix.UnitaryGroup.continuous_fromBlocksOne m⟩ :
      C(unitaryGroup (Fin m) ℂ, unitaryGroup (Fin (r + m)) ℂ)).IsNConnected (2 * m) := by
  exact Geometry.unitary_blocks_connected r m

/-- **Stability for the unitary groups**: a map `g : S^k → U(N)`, `k + 1 ≤ 2N`, is null-homotopic if
the family `g ⊕ 1` is homotopic to a constant family of linear automorphisms of `ℂᴺ × ℂᵐ`. -/
theorem nullhomotopic_unitaryGroup_of_family {N m : ℕ} (hE : Module.finrank ℝ E ≤ 2 * N)
    (g : C(sphere (0 : E) 1, unitaryGroup (Fin N) ℂ))
    (h : ∃ (H : sphere (0 : E) 1 × I →
        ((Fin N → ℂ) × (Fin m → ℂ)) ≃ₗ[ℂ] (Fin N → ℂ) × (Fin m → ℂ))
      (L : ((Fin N → ℂ) × (Fin m → ℂ)) ≃ₗ[ℂ] (Fin N → ℂ) × (Fin m → ℂ)),
      IsContinuousFamily H ∧ (∀ x, H (x, 0) = L) ∧
        ∀ x, H (x, 1) = (UnitaryGroup.toLinearEquiv (g x)).prodCongr (.refl ℂ (Fin m → ℂ))) :
    g.Nullhomotopic := by
  obtain ⟨H, L, hH, h0, h1⟩ := h
  obtain ⟨F, c, hF0, hF1⟩ := exists_unitary_homotopy_of_family g hH h0 h1
  exact nullhomotopic_of_comp_isNConnected (isNConnected_unitary_fromBlocksOne m N) hE
    ⟨c, ContinuousMap.Homotopic.symm ⟨⟨F.comp .prodSwap, hF0, hF1⟩⟩⟩

/-- **Stability for the orthogonal groups**: a map `g : S^k → SO(N)`, `k + 2 ≤ N`, is null-homotopic
if the family `g ⊕ 1` is homotopic to a constant family of linear automorphisms of `ℝᴺ × ℝᵐ`. -/
theorem nullhomotopic_orthogonalGroup_of_family {N m : ℕ} (hE : Module.finrank ℝ E + 1 ≤ N)
    (g : C(sphere (0 : E) 1, specialOrthogonalGroup (Fin N) ℝ))
    (h : ∃ (H : sphere (0 : E) 1 × I →
        ((Fin N → ℝ) × (Fin m → ℝ)) ≃ₗ[ℝ] (Fin N → ℝ) × (Fin m → ℝ))
      (L : ((Fin N → ℝ) × (Fin m → ℝ)) ≃ₗ[ℝ] (Fin N → ℝ) × (Fin m → ℝ)),
      IsContinuousFamily H ∧ (∀ x, H (x, 0) = L) ∧
        ∀ x, H (x, 1) = (UnitaryGroup.toLinearEquiv
          (⟨g x, (g x).2.1⟩ : unitaryGroup (Fin N) ℝ)).prodCongr (.refl ℝ (Fin m → ℝ))) :
    g.Nullhomotopic := by
  obtain hX | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty (sphere (0 : E) 1)
  · exact ⟨1, ⟨⟨⟨fun p => 1, continuous_const⟩, fun x => hX.elim x, fun x => hX.elim x⟩⟩⟩
  obtain ⟨H, L, hH, h0, h1⟩ := h
  obtain ⟨F, c, hF0, hF1⟩ := exists_unitary_homotopy_of_family
    (fun x => (⟨g x, (g x).2.1⟩ : unitaryGroup (Fin N) ℝ)) hH h0 h1
  -- the determinant is constant along the homotopy
  have hdet : ∀ p, (F p).1.det = 1 := by
    rintro ⟨x, t⟩
    have h2 : Continuous fun s : I => (F (x, s)).1.det := by fun_prop
    have h3 : ∀ s : I, (F (x, s)).1.det ≠ 0 := fun s hs => by
      have h4 := congrArg Matrix.det (mem_unitaryGroup_iff.1 (F (x, s)).2)
      rw [Matrix.det_mul, hs, zero_mul, Matrix.det_one] at h4
      exact zero_ne_one h4
    have h1' : (F (x, 1)).1.det = 1 := by
      rw [hF1, Matrix.UnitaryGroup.coe_fromBlocksOne]
      refine Eq.trans ?_ (Matrix.SpecialOrthogonalGroup.fromBlocksOne ℝ m N (g x)).2.2
      exact (congrArg Matrix.det (Matrix.SpecialOrthogonalGroup.coe_fromBlocksOne ℝ m (g x))).symm
    have h5 : 0 < (F (x, t)).1.det := by
      by_contra hn
      obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge h2 ⟨t, not_lt.1 hn⟩
        ⟨1, h1'.symm ▸ zero_le_one⟩
      exact h3 s hs
    have h6 := congrArg Matrix.det (mem_unitaryGroup_iff.1 (F (x, t)).2)
    rw [Matrix.det_mul, Matrix.det_one, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
      star_trivial] at h6
    nlinarith
  let F' : C(I × sphere (0 : E) 1, specialOrthogonalGroup (Fin (m + N)) ℝ) :=
    ⟨fun p => ⟨F p.swap, (F p.swap).2, hdet _⟩,
      (continuous_subtype_val.comp (F.continuous.comp continuous_swap)).subtype_mk _⟩
  refine nullhomotopic_of_comp_isNConnected
    (TauCeti.Matrix.SpecialOrthogonalGroup.isNConnected_fromBlocksOne m N) (by omega)
    (g := g) ⟨⟨c, c.2, hF0 x₀ ▸ hdet (x₀, 0)⟩,
      ContinuousMap.Homotopic.symm ⟨⟨F', fun x => ?_, fun x => ?_⟩⟩⟩
  · exact Subtype.ext (congrArg (fun A : unitaryGroup (Fin (m + N)) ℝ => A.1) (hF0 x))
  · refine Subtype.ext ((congrArg (fun A : unitaryGroup (Fin (m + N)) ℝ => A.1)
      (hF1 x)).trans ?_)
    exact (Matrix.UnitaryGroup.coe_fromBlocksOne ℝ m _).trans
      (Matrix.SpecialOrthogonalGroup.coe_fromBlocksOne ℝ m (g x)).symm

end Connected

end TopComb
