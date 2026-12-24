module

public import KushkuleyBalanov.Chapter3.NormalModel
import KushkuleyBalanov.Chapter1.Sphere
import TopComb.Dimension.ManifoldDimension

/-!
# Chapter 3. The normal direction map for a semifree action

For a semifree orthogonal representation the moving summand has a free
unit sphere. Thus Corollary 1.4 constructs the normal direction map into
the moving sphere of any target of at least the required normal rank.
-/

@[expose] public section

noncomputable section

open Metric Set Submodule Module TopologicalSpace MulAction TopComb
open scoped unitInterval RealInnerProductSpace

namespace KushkuleyBalanov

variable {G E V : Type*} [Group G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (ρ : G →* E ≃ₗᵢ[ℝ] E) (μ : G →* V ≃ₗᵢ[ℝ] V)

local notation "P" => sphereFixedSpace ρ
local notation "Q" => sphereFixedSpace μ
local notation "S" => sphere (0 : E) 1
local notation "D" => sphere (0 : ↥Pᗮ) 1
local notation "T" => sphere (0 : ↥Qᗮ) 1

/-- Each group element preserves the orthogonal complement of the fixed space. -/
theorem map_normalFixedSpace (g : G) : Pᗮ.map (ρ g).toLinearEquiv.toLinearMap = Pᗮ := by
  have hm (a : G) (x : E) (hx : x ∈ Pᗮ) : ρ a x ∈ Pᗮ := by
    apply starProjection_eq_self_iff.mp
    rw [sphereFixedSpace_normal, starProjection_eq_self_iff.mpr hx]
  exact le_antisymm
    (by rintro _ ⟨x, hx, rfl⟩; exact hm g x hx)
    (fun x hx => ⟨ρ g⁻¹ x, hm _ _ hx, by rw [map_inv]; exact (ρ g).apply_symm_apply x⟩)

/-- The action on an invariant subspace, with its induced inner product. -/
def subspaceOrthogonalAction (W : Submodule ℝ E)
    (hW : ∀ g, W.map (ρ g).toLinearEquiv.toLinearMap = W) :
    G →* (↥W ≃ₗᵢ[ℝ] ↥W) where
  toFun g := ((ρ g).submoduleMap W).trans (LinearIsometryEquiv.ofEq _ _ (hW g))
  map_one' := by
    refine LinearIsometryEquiv.ext fun x => Subtype.ext ?_
    change ρ 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' g h := by
    refine LinearIsometryEquiv.ext fun x => Subtype.ext ?_
    change ρ (g * h) x.val = ρ g (ρ h x.val)
    rw [map_mul]
    rfl

/-- The normal representation on the moving summand. -/
def normalRepresentation : G →* (↥Pᗮ ≃ₗᵢ[ℝ] ↥Pᗮ) :=
  subspaceOrthogonalAction ρ Pᗮ (map_normalFixedSpace ρ)

theorem normalRepresentation_apply (g : G) (x : ↥Pᗮ) :
    (normalRepresentation ρ g x).val = ρ g x.val := rfl

/-- A nonzero moving vector cannot have full stabilizer. -/
theorem normalSphere_free
    (hs : letI := orthogonalSphereMulAction ρ
          IsSemifreeAction G S) :
    letI := orthogonalSphereMulAction (normalRepresentation ρ)
    ∀ (x : D) (g : G), g • x = x → g = 1 := by
  let _ := orthogonalSphereMulAction ρ
  let _ := orthogonalSphereMulAction (normalRepresentation ρ)
  intro x g h
  let u : S := ⟨x.val.val, x.property⟩
  rcases hs u with ht | hb
  · have hm : u.val ∈ P := fun a => congrArg (Subtype.val : S → E) (mem_stabilizer_iff.mp
      (show a ∈ stabilizer G u by rw [ht]; exact Subgroup.mem_top _))
    exact (ne_zero_of_mem_sphere one_ne_zero u
      (Submodule.disjoint_def.mp (orthogonal_disjoint P) _ hm x.val.property)).elim
  · have hg : g ∈ stabilizer G u := mem_stabilizer_iff.mpr
      (Subtype.ext (congrArg (fun y : D => y.val.val) h))
    rwa [hb, Subgroup.mem_bot] at hg

/-- Apply Corollary 1.4 to the sphere of an invariant subspace on
which the action is free away from zero. -/
theorem exists_subspaceDirection [Finite G] (W : Submodule ℝ E) (Z : Submodule ℝ V)
    (hW : ∀ g, W.map (ρ g).toLinearEquiv.toLinearMap = W)
    (hZ : ∀ g, Z.map (μ g).toLinearEquiv.toLinearMap = Z)
    (hf : ∀ (x : sphere (0 : W) 1) (g : G), ρ g x.val.val = x.val.val → g = 1)
    (hd : finrank ℝ W ≤ finrank ℝ Z) :
    ∃ ψ : C(sphere (0 : W) 1, sphere (0 : Z) 1), ∀ (g : G) (x y : sphere (0 : W) 1),
      ρ g x.val.val = y.val.val → μ g (ψ x).val.val = (ψ y).val.val := by
  let U := sphere (0 : W) 1
  rcases isEmpty_or_nonempty U with h | h
  · exact ⟨⟨isEmptyElim, continuous_of_discreteTopology⟩, fun _ x => isEmptyElim x⟩
  let _ := orthogonalSphereMulAction (subspaceOrthogonalAction ρ W hW)
  have : ContinuousConstSMul G U := ⟨fun g =>
    ((subspaceOrthogonalAction ρ W hW g).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let n := finrank ℝ ↥W - 1
  have hr : 0 < finrank ℝ ↥W :=
    finrank_pos_iff.mpr ⟨⟨h.some.val, 0, ne_zero_of_mem_sphere one_ne_zero h.some⟩⟩
  have : Fact (finrank ℝ ↥W = n + 1) := ⟨by unfold n; omega⟩
  have hc : HasCoveringDimLE U n := by
    apply coveringDim_le_iff.mp
    rw [coveringDim_eq_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)),
      finrank_euclideanSpace_fin]
  let τ : G →* (↥Z ≃L[ℝ] ↥Z) :=
    { toFun g := (subspaceOrthogonalAction μ Z hZ g).toContinuousLinearEquiv
      map_one' := by rw [map_one]; rfl
      map_mul' := by intro g a; rw [map_mul]; rfl }
  obtain ⟨ψ, hψ⟩ := corollary_1_4_free hc (show n < finrank ℝ ↥Z by unfold n; omega)
    τ (fun g => (subspaceOrthogonalAction μ Z hZ g).norm_map)
    (fun x g h => hf x g (congrArg (fun y : U => y.val.val) h))
  refine ⟨ψ, fun g x y he => ?_⟩
  have hy : g • x = y := Subtype.ext (Subtype.ext he)
  rw [← hy]
  exact congrArg (Subtype.val : ↥Z → V) (hψ g x).symm

/-- In the normal rank range, Corollary 1.4 provides the direction map
used in the normal model of Lemma 3.8. The target action can be arbitrary. -/
theorem exists_normalDirection [Finite G]
    (hs : letI := orthogonalSphereMulAction ρ
          IsSemifreeAction G S)
    (hd : finrank ℝ ↥Pᗮ ≤ finrank ℝ ↥Qᗮ) :
    ∃ ψ : C(D, T), ∀ (g : G) (x y : D), ρ g x.val.val = y.val.val →
      μ g (ψ x).val.val = (ψ y).val.val := by
  exact exists_subspaceDirection ρ μ Pᗮ Qᗮ (map_normalFixedSpace ρ) (map_normalFixedSpace μ)
    (fun x g hx => normalSphere_free ρ hs x g (Subtype.ext (Subtype.ext hx))) hd

end KushkuleyBalanov
