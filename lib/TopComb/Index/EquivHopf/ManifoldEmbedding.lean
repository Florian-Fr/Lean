module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TopComb.Manifold.StrongWhitney.Projection
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Equivariant smooth embeddings for finite groups

A compact smooth manifold acted on smoothly by a finite group admits a smooth embedding
into a finite-dimensional orthogonal representation. Take a Whitney embedding and
record its values on all the translates. Projection to the identity coordinate recovers
the original embedding, hence also detects injectivity of the differential.

This is an ambient representation for the smooth setting of the comparison principle
of Kushkuley and Balanov, Chapter 2.
-/

@[expose] public section

noncomputable section

open Topology Manifold
open scoped ContDiff

namespace TopComb.EquivHopf

variable {G M V : Type*} [Group G] [Fintype G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The orthogonal direct sum of copies of a real inner product space indexed by the group. -/
abbrev OrbitSum (G V : Type*) := PiLp 2 (fun _ : G => V)

variable (G V) in
/-- Left translation of the summands acts by linear isometries. -/
def shiftRepresentation : G →* (OrbitSum G V ≃L[ℝ] OrbitSum G V) where
  toFun g := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ V (Equiv.mulLeft g)).toContinuousLinearEquiv
  map_one' := by
    refine ContinuousLinearEquiv.ext <| funext fun v => PiLp.ext fun g => ?_
    change v ((1 : G)⁻¹ * g) = v g
    rw [inv_one, one_mul]
  map_mul' g h := by
    refine ContinuousLinearEquiv.ext <| funext fun v => PiLp.ext fun k => ?_
    change v ((g * h)⁻¹ * k) = v (h⁻¹ * (g⁻¹ * k))
    rw [mul_inv_rev, mul_assoc]

@[simp] theorem norm_shiftRepresentation (g : G) (v : OrbitSum G V) :
    ‖shiftRepresentation G V g v‖ = ‖v‖ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ V (Equiv.mulLeft g)).norm_map v

variable (τ : G →* Equiv.Perm M)

/-- All translates of a map, ordered so that the group acts by left translation. -/
def orbitLift (e : M → V) (x : M) : OrbitSum G V :=
  WithLp.toLp 2 fun g => e (τ g⁻¹ x)

theorem orbitLift_equivariant (e : M → V) (g : G) (x : M) :
    orbitLift τ e (τ g x) = shiftRepresentation G V g (orbitLift τ e x) := by
  refine PiLp.ext fun k => ?_
  change e (τ k⁻¹ (τ g x)) = e (τ (g⁻¹ * k)⁻¹ x)
  rw [mul_inv_rev, inv_inv, map_mul]
  rfl

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Recording all translates preserves smooth embeddings, even on noncompact manifolds. -/
theorem isSmoothEmbedding_orbitLift [FiniteDimensional ℝ V] (hτ : ∀ g, ContMDiff I I ∞ (τ g))
    {e : M → V} (he : IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e) :
    IsSmoothEmbedding I 𝓘(ℝ, OrbitSum G V) ∞ (orbitLift τ e) := by
  have h : ContMDiff I 𝓘(ℝ, G → V) ∞ (fun x g => e (τ g⁻¹ x)) :=
    contMDiff_pi_module_iff.mpr fun g => he.contMDiff.comp (hτ g⁻¹)
  have hf : ContMDiff I 𝓘(ℝ, OrbitSum G V) ∞ (orbitLift τ e) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : G => V)).symm.contDiff.contMDiff.comp h
  let π : OrbitSum G V →L[ℝ] V := PiLp.proj 2 (fun _ : G => V) 1
  have hp : π ∘ orbitLift τ e = e := by
    funext x
    change e (τ 1⁻¹ x) = e x
    rw [inv_one, map_one]
    rfl
  refine ⟨hf.isImmersion_of_isImmersion_comp (by simp)
    (fun _ => π.differentiableAt.mdifferentiableAt) ?_,
    IsEmbedding.of_comp hf.continuous π.continuous ?_⟩
  · rw [hp]
    exact he.isImmersion
  · rw [hp]
    exact he.isEmbedding

local notation "U" n:max => EuclideanSpace ℝ (Fin n)

/-- Equivariant embedding of a compact smooth manifold into an orthogonal representation. -/
theorem exists_equivariant_smooth_embedding [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
    (hτ : ∀ g, ContMDiff I I ∞ (τ g)) :
    ∃ (n : ℕ) (f : M → OrbitSum G (U n)),
      IsSmoothEmbedding I 𝓘(ℝ, OrbitSum G (U n)) ∞ f ∧
      ∀ g x, f (τ g x) = shiftRepresentation G (U n) g (f x) := by
  obtain ⟨n, e, he, hemb, hinj⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  exact ⟨n, orbitLift τ e, isSmoothEmbedding_orbitLift τ hτ
    ⟨he.isImmersion_of_injective_mfderiv (by simp) hinj, hemb.isEmbedding⟩,
    orbitLift_equivariant τ e⟩

/-- For a compact smooth `p`-manifold, the representation can be chosen of dimension
`|G| · (2p + 1)` by the weak Whitney embedding theorem. -/
theorem exists_equivariant_smooth_embedding_two_mul_add_one
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] {p : ℕ}
    [ChartedSpace (U p) X] [IsManifold 𝓘(ℝ, U p) ∞ X]
    (σ : G →* Equiv.Perm X) (hσ : ∀ g, ContMDiff 𝓘(ℝ, U p) 𝓘(ℝ, U p) ∞ (σ g)) :
    ∃ f : X → OrbitSum G (U (2 * p + 1)),
      IsSmoothEmbedding 𝓘(ℝ, U p) 𝓘(ℝ, OrbitSum G (U (2 * p + 1))) ∞ f ∧
      ∀ g x, f (σ g x) = shiftRepresentation G (U (2 * p + 1)) g (f x) := by
  obtain ⟨e, he, hemb, hinj⟩ :=
    StrongWhitney.exists_embedding_two_mul_add_one (p := p) (M := X)
  exact ⟨orbitLift σ e, isSmoothEmbedding_orbitLift σ hσ
    ⟨he.isImmersion_of_injective_mfderiv (by simp) hinj, hemb.isEmbedding⟩,
    orbitLift_equivariant σ e⟩

end TopComb.EquivHopf
