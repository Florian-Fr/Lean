module

public import TopComb.Index.EquivHopf.ManifoldOpen
import TopComb.Index.EquivHopf.ManifoldTransverse

/-!
# Equivariant perturbations on the free locus of a smooth manifold

Near a free point, a bump function supported away from the other points of the orbit
gives, by symmetrization, a family of equivariant translations. Sard's theorem
provides arbitrarily small regular values for the map being perturbed. The
regularity test persists on compact sets as the parameters vary, so the construction
iterates over a compact subset of the free locus.

This is the smooth free-action case of the perturbation step for the comparison
principle of Kushkuley and Balanov, Chapter 2.
-/

@[expose] public section

noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace TopComb.EquivHopf

variable {X E V : Type*} [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G : Type*} [Group G] [Fintype G]
  (τ : G →* Equiv.Perm X) (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))
  (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)

local notation "D" => 𝓘(ℝ, E)
local notation "T" => 𝓘(ℝ, V)

include hτ hρ in
/-- Local interpolation on a free orbit, with uniform control over the manifold. -/
theorem exists_equivariant_manifold_shift {x : X} (hx : ∀ g, τ g x = x → g = 1) :
    ∃ (U : Set X) (L : V → X → V), IsOpen U ∧ x ∈ U ∧
      ContMDiff (ModelWithCorners.prod T D) T ∞ (Function.uncurry L) ∧
      (∀ v g y, L v (τ g y) = ρ g (L v y)) ∧
      (∀ v y, ‖L v y‖ ≤ Fintype.card G * ‖v‖) ∧
      (∀ v, ∀ y ∈ U, L v y = v) := by
  obtain ⟨U, L, ho, hxU, hL, he, hb, ht, -⟩ :=
    exists_equivariant_manifold_shift_supported τ hτ ρ hρ hx isOpen_univ
      (fun _ _ _ => trivial) (mem_univ x)
  exact ⟨U, L, ho, hxU, hL, he, hb, ht⟩

variable [FiniteDimensional ℝ V] [SecondCountableTopology X]

include hτ in
/-- **Equivariant regular approximation on a compact free set.** Given a smooth
equivariant map to an orthogonal representation of a finite group, there is a uniformly
close smooth equivariant map whose zeros on the given compact set of free points are
regular. The construction uses local coordinate charts on the source. -/
theorem exists_manifold_regular_approx (_hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
    {F : X → V} (hF : ContMDiff D T ∞ F) (hFe : ∀ g x, F (τ g x) = ρ g (F x))
    {C : Set X} (hC : IsCompact C) (hfree : ∀ x ∈ C, ∀ g, τ g x = x → g = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X → V, ContMDiff D T ∞ H ∧ (∀ g x, H (τ g x) = ρ g (H x)) ∧
      (∀ x, ‖H x - F x‖ < ε) ∧ ∀ x ∈ C, H x = 0 → IsRegularPoint D T H x := by
  -- The identity projection works for every linear action.
  obtain ⟨H, hH, hHe, hd, -, hr⟩ :=
    exists_equivariant_transverse_approx (W := fun _ : Unit => V)
      (fun _ => ContinuousLinearMap.id ℝ V) (fun _ => Function.surjective_id)
      τ ρ hτ hF hFe hC hfree isOpen_univ (fun _ _ _ => trivial) (subset_univ _) hε
  exact ⟨H, hH, hHe, hd, hr ()⟩

end TopComb.EquivHopf
