module

public import TopComb.TransformationGroups.LocallySmoothRestrict
public import TopComb.TransformationGroups.SmoothActions.SmoothTube

/-!
# Locally smooth actions through representations of the isotropy groups

T. tom Dieck, *Transformation Groups*, Exercise I.(5.18) 9 (pp. 45–46), calls an action of a compact
Lie group `G` on `X` locally smooth if for every `x ∈ X` there are a representation space `V` of
`H = G_x` and a `G`-homeomorphism `φ` from `G ×_H V` onto an open `G`-neighbourhood of `x` with
`φ[g, 0] = g x`. This file compares this definition with `TopComb.IsLocallySmooth`, the definition
of G. E. Bredon by linear slices.

* `IsLinearTubeAt G x V φ`: the condition on `φ`;
* `isLinearSlice_of_isLinearTubeAt`: a map as above gives a linear slice at `x`;
* `isLocallySmooth_iff_forall_isLinearTubeAt`: the two definitions agree, and the representations
  may be taken to be orthogonal.
-/

@[expose] public section

open Set Topology MulAction

namespace TopComb

open TwistedProduct

variable (G : Type*) {X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

/-- The map `φ : G ×_H V → X`, for a representation space `V` of `H = G_x`, is an equivariant
homeomorphism onto an open subset of `X`, with `φ[g, 0] = g x`. -/
structure IsLinearTubeAt (x : X) (V : Type*) [AddCommGroup V] [TopologicalSpace V]
    [DistribMulAction (stabilizer G x) V] (φ : TwistedProduct (stabilizer G x) V → X) : Prop where
  /-- The map is equivariant. -/
  equivariant : ∀ (g : G) (z : TwistedProduct (stabilizer G x) V), φ (g • z) = g • φ z
  /-- The map is a homeomorphism onto an open subset. -/
  isOpenEmbedding : IsOpenEmbedding φ
  /-- The map sends `[g, 0]` to `g x`. -/
  apply_mk_zero : ∀ g : G, φ (TwistedProduct.mk g 0) = g • x

variable {G}

/-- The map `φ` is a tube about the orbit of `x`. -/
theorem IsLinearTubeAt.isTube {x : X} {V : Type*} [AddCommGroup V] [TopologicalSpace V]
    [DistribMulAction (stabilizer G x) V] {φ : TwistedProduct (stabilizer G x) V → X}
    (hφ : IsLinearTubeAt G x V φ) : IsTube φ (orbit G x) := by
  refine ⟨isOrbitOfType_orbit_stabilizer x, hφ.equivariant, hφ.isOpenEmbedding, ?_⟩
  rintro _ ⟨g, rfl⟩
  exact ⟨_, hφ.apply_mk_zero g⟩

variable [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X] [T1Space X]

/-- An equivariant homeomorphism `φ` of `G ×_H V`, `H = G_x`, onto an open subset of `X` with
`φ[g, 0] = g x` gives the linear slice `φ[e, V]` at `x`. -/
theorem isLinearSlice_of_isLinearTubeAt {x : X} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction (stabilizer G x) V]
    [SMulCommClass (stabilizer G x) ℝ V] [ContinuousSMul (stabilizer G x) V]
    {φ : TwistedProduct (stabilizer G x) V → X} (hφ : IsLinearTubeAt G x V φ) :
    IsLinearSlice G x (range fun v ↦ φ (TwistedProduct.mk 1 v)) := by
  let L : stabilizer G x →* (V →L[ℝ] V) :=
    { toFun h := ⟨DistribSMul.toLinearMap ℝ V h, continuous_const_smul h⟩
      map_one' := by ext v; exact one_smul (stabilizer G x) v
      map_mul' h k := by ext v; exact mul_smul h k v }
  let π : ContRepresentation ℝ (stabilizer G x) V := .ofMonoidHom L
  have hπ : Continuous π := by
    refine continuous_clm_apply.2 fun v ↦ ?_
    exact (continuous_id.smul continuous_const : Continuous fun h : stabilizer G x ↦ h • v)
  exact isLinearSlice_of_isTube rfl π hπ (fun _ _ ↦ rfl) hφ.isTube 0
    ((hφ.apply_mk_zero 1).trans (one_smul G x))

/-- **Locally smooth actions** (T. tom Dieck, *Transformation Groups*, Exercise I.(5.18) 9,
p. 45). An action of a compact group is locally smooth in the sense of linear slices if and only if
for every `x ∈ X` there are a representation of `H = G_x` on some `ℝᵐ`, which may be taken to be
orthogonal, and a `G`-homeomorphism `φ` from `G ×_H ℝᵐ` onto an open subset of `X` with
`φ[g, 0] = g x`. -/
theorem isLocallySmooth_iff_forall_isLinearTubeAt :
    IsLocallySmooth G X ↔ ∀ x : X, ∃ (m : ℕ)
      (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ), Continuous ρ ∧
      letI := orthogonalDistribMulAction ρ
      ∃ φ, IsLinearTubeAt G x (EuclideanSpace ℝ (Fin m)) φ := by
  constructor
  · intro h x
    obtain ⟨S, hS⟩ := h x
    obtain ⟨m, ρ, hρ, φ, hφ, h0⟩ := hS.exists_linearTube
    let _ := orthogonalDistribMulAction ρ
    refine ⟨m, ρ, hρ, φ, hφ.equivariant, hφ.isOpenEmbedding, fun g ↦ ?_⟩
    rw [mk_eq_smul_mk_one]
    exact (hφ.equivariant g _).trans (congrArg (g • ·) h0)
  · intro h x
    obtain ⟨m, ρ, hρ, φ, hφ⟩ := h x
    let _ := orthogonalDistribMulAction ρ
    have : SMulCommClass (stabilizer G x) ℝ (EuclideanSpace ℝ (Fin m)) :=
      smulCommClass_orthogonalDistribMulAction ρ
    have : ContinuousSMul (stabilizer G x) (EuclideanSpace ℝ (Fin m)) :=
      continuousSMul_orthogonalMulAction ρ hρ
    exact ⟨_, isLinearSlice_of_isLinearTubeAt hφ⟩

end TopComb
