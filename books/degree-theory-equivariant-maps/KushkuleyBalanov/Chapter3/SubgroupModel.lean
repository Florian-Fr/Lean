module

public import KushkuleyBalanov.Chapter3.QuotientSphere

/-!
# Chapter 3. The normal model along a subgroup fixed set

For a normal subgroup H the H-fixed summand and its orthogonal complement
are both invariant under G. A model built from G-equivariant data on the
two summands intertwines the entire G-action. If the complement of the
H-fixed sphere is free, the dimension bound on the normal representations
gives a common equivariant direction map for all zeros on the H-fixed cylinder.
-/

@[expose] public section

noncomputable section

open Metric Set Submodule Module TauCeti
open scoped unitInterval RealInnerProductSpace

namespace KushkuleyBalanov

variable {G E V : Type*} [Group G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : G →* E ≃ₗᵢ[ℝ] E) (μ : G →* V ≃ₗᵢ[ℝ] V)
  (H : Subgroup G) [H.Normal]

local notation "P" => sphereFixedSpace (ρ.comp H.subtype)
local notation "Q" => sphereFixedSpace (μ.comp H.subtype)
local notation "S" => sphere (0 : E) 1
local notation "B" => sphere (0 : P) 1
local notation "D" => sphere (0 : ↥Pᗮ) 1
local notation "T" => sphere (0 : ↥Qᗮ) 1

/-- The normal space along the H-fixed subspace is G-invariant. -/
theorem map_subgroupNormal (g : G) : Pᗮ.map (ρ g).toLinearEquiv.toLinearMap = Pᗮ :=
  ((P).map_orthogonal_equiv (ρ g)).trans (congrArg orthogonal (map_subgroupFixed ρ H g))

variable [FiniteDimensional ℝ E]

/-- Equivariance passes to homogeneous extensions on invariant summands.
The output map L permits evaluation at a time parameter for cones of paths. -/
private theorem cone_project_equivariant {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (W : Submodule ℝ E) (hW : ∀ g, W.map (ρ g).toLinearEquiv.toLinearMap = W)
    (φ : sphere (0 : W) 1 → A) (L : A →ₗ[ℝ] V)
    (hf : ∀ (g : G) (x y : sphere (0 : W) 1), ρ g x.val.val = y.val.val →
      μ g (L (φ x)) = L (φ y)) (g : G) (x : E) :
    L (sphereCone φ (W.orthogonalProjectionOnto (ρ g x))) =
      μ g (L (sphereCone φ (W.orthogonalProjectionOnto x))) := by
  let τ := subspaceOrthogonalAction ρ W hW
  have hp : W.orthogonalProjectionOnto (ρ g x) = τ g (W.orthogonalProjectionOnto x) := by
    apply Subtype.ext
    change W.starProjection (ρ g x) = ρ g (W.starProjection x)
    refine (congrArg (fun K : Submodule ℝ E => K.starProjection (ρ g x)) (hW g).symm).trans ?_
    exact (starProjection_map_apply (ρ g) W (ρ g x)).trans
      (congrArg (fun z => ρ g (W.starProjection z)) ((ρ g).symm_apply_apply x))
  rw [hp]
  rcases eq_zero_or_exists_eq_smul_coe_sphere (W.orthogonalProjectionOnto x) with
    h | ⟨r, hr, u, h⟩
  · simp only [h, map_zero, sphereCone_zero]
  let v := orthogonalSphereMap τ g u
  rw [h, map_smul, show τ g u.val = v.val from rfl, sphereCone_smul_coe hr.le,
    sphereCone_smul_coe hr.le, map_smul, map_smul, map_smul, hf g u v rfl]

/-- The fixed component intertwines the ambient G-action when the map
on the H-fixed cylinder does. -/
theorem subgroupFixedModel_equivariant (f : C(B × I, Q)) (hb : ∀ p, ‖f p‖ ≤ 1)
    (hf : ∀ (g : G) (x y : B), ρ g x.val.val = y.val.val →
      ∀ t : I, μ g (f (x, t)).val = (f (y, t)).val)
    (g : G) (x : S) (t : I) :
    fixedModel (ρ.comp H.subtype) (μ.comp H.subtype) f hb (orthogonalSphereMap ρ g x, t) =
      μ g (fixedModel (ρ.comp H.subtype) (μ.comp H.subtype) f hb (x, t)) :=
  cone_project_equivariant ρ μ P (map_subgroupFixed ρ H) f.curry
    ((Q).subtype.comp (ContinuousMap.evalCLM ℝ t).toLinearMap)
    (fun a u v h => hf a u v h t) g x.val

/-- The normal model of Lemma 3.8 along the H-fixed cylinder is
G-equivariant whenever both pieces of data are G-equivariant. -/
theorem subgroupNormalModel_equivariant (f : C(B × I, Q)) (hb : ∀ p, ‖f p‖ ≤ 1)
    (u : C(D, T)) (hf : ∀ (g : G) (x y : B), ρ g x.val.val = y.val.val →
      ∀ t : I, μ g (f (x, t)).val = (f (y, t)).val)
    (hu : ∀ (g : G) (x y : D), ρ g x.val.val = y.val.val →
      μ g (u x).val.val = (u y).val.val)
    (g : G) (x : S) (t : I) :
    normalModel (ρ.comp H.subtype) (μ.comp H.subtype) f hb u (orthogonalSphereMap ρ g x, t) =
      μ g (normalModel (ρ.comp H.subtype) (μ.comp H.subtype) f hb u (x, t)) := by
  simp only [normalModel, ContinuousMap.coe_mk, map_add]
  exact congrArg₂ (· + ·) (subgroupFixedModel_equivariant ρ μ H f hb hf g x t)
    (cone_project_equivariant ρ μ Pᗮ (map_subgroupNormal ρ H)
      (fun z => (u z).val) Qᗮ.subtype hu g x.val)

/-- In the normal rank range the direction map of Lemma 3.8 can be
chosen G-equivariantly, even for the H-fixed stratum. -/
theorem exists_subgroupDirection [Finite G] [FiniteDimensional ℝ V]
    (hf : ∀ x : S, x.val ∉ P → ∀ g : G, ρ g x.val = x.val → g = 1)
    (hd : finrank ℝ ↥Pᗮ ≤ finrank ℝ ↥Qᗮ) :
    ∃ u : C(D, T), ∀ (g : G) (x y : D), ρ g x.val.val = y.val.val →
      μ g (u x).val.val = (u y).val.val := by
  apply exists_subspaceDirection ρ μ Pᗮ Qᗮ (map_subgroupNormal ρ H) (map_subgroupNormal μ H) _ hd
  intro x
  let y : S := ⟨x.val.val, x.property⟩
  exact hf y fun hy => ne_zero_of_mem_sphere one_ne_zero y
    (Submodule.disjoint_def.mp (orthogonal_disjoint P) _ hy x.val.property)

end KushkuleyBalanov
