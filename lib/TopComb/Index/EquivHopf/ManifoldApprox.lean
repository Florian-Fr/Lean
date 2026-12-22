module

public import Mathlib.Geometry.Manifold.SmoothApprox
public import TauCeti.Geometry.Manifold.RegularValue
import Mathlib.Analysis.Convex.Combination
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Topology.DiscreteSubset
import TauCeti.Geometry.Manifold.MFDeriv.LocalInjectivity

/-!
# Equivariant smoothing and isolated regular zeros

For a finite group acting smoothly on a manifold and isometrically on a vector space,
averaging a smooth approximation preserves its accuracy. This applies on the open cylinder
in the smooth free-part case of Kushkuley and Balanov, Corollary 2.4. For the subsequent
count of zeros, regularity is only needed on the compact set under consideration.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module TauCeti Metric
open scoped ContDiff Manifold

namespace TopComb.EquivHopf

variable {G X E V : Type*} [Group G] [Fintype G] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Average a vector-valued map over a finite group, undoing each translation in the target. -/
def equivariantAverage (τ : G →* Equiv.Perm X) (ρ : G →* (V ≃L[ℝ] V)) (S : X → V)
    (x : X) : V :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, ρ g⁻¹ (S (τ g x))

theorem equivariantAverage_apply (τ : G →* Equiv.Perm X) (ρ : G →* (V ≃L[ℝ] V))
    (S : X → V) (h : G) (x : X) :
    equivariantAverage τ ρ S (τ h x) = ρ h (equivariantAverage τ ρ S x) := by
  unfold equivariantAverage
  rw [map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
  have hr (a b : G) (v : V) : ρ a (ρ b v) = ρ (a * b) v := by rw [map_mul]; rfl
  rw [Equiv.coe_mulRight, hr, mul_inv_rev, mul_inv_cancel_left, map_mul]
  rfl

/-- Averaging preserves the approximation bound since every summand lies in the same ball. -/
theorem norm_equivariantAverage_sub_lt (τ : G →* Equiv.Perm X) (ρ : G →* (V ≃L[ℝ] V))
    (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) {F S : X → V} (hFe : ∀ g x, F (τ g x) = ρ g (F x))
    {ε : ℝ} (hS : ∀ x, dist (S x) (F x) < ε) (x : X) :
    ‖equivariantAverage τ ρ S x - F x‖ < ε := by
  rw [← dist_eq_norm, ← mem_ball, equivariantAverage, Finset.smul_sum]
  have hc : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  refine (convex_ball (F x) ε).sum_mem (w := fun _ : G => (Fintype.card G : ℝ)⁻¹)
    (fun _ _ => inv_nonneg.mpr hc.le) ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  · intro g _
    have h : ρ g⁻¹ (F (τ g x)) = F x := by
      rw [hFe]
      change (ρ g⁻¹ * ρ g) (F x) = _
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [mem_ball, dist_eq_norm, ← h, ← map_sub, hρ, ← dist_eq_norm]
    exact hS _

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X]

/-- Uniform smooth approximation preserving equivariance for an isometric representation. -/
theorem exists_contMDiff_equivariant_approx [IsManifold 𝓘(ℝ, E) ∞ X]
    [SecondCountableTopology X] [T2Space X] (τ : G →* Equiv.Perm X)
    (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))
    (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
    {F : X → V} (hF : Continuous F) (hFe : ∀ g x, F (τ g x) = ρ g (F x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X → V, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ H ∧
      (∀ g x, H (τ g x) = ρ g (H x)) ∧ ∀ x, ‖H x - F x‖ < ε := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨S, hS, -⟩ := hF.exists_contMDiff_approx 𝓘(ℝ, E) (⊤ : ℕ∞)
    (ε := fun _ => ε) continuous_const (fun _ => hε)
  refine ⟨equivariantAverage τ ρ S, ?_, equivariantAverage_apply τ ρ S,
    norm_equivariantAverage_sub_lt τ ρ hρ hFe hS⟩
  unfold equivariantAverage
  exact (contMDiff_const (I' := 𝓘(ℝ))).smul (ContMDiff.sum fun g _ =>
    (ρ g⁻¹).toContinuousLinearMap.contDiff.contMDiff.comp (S.contMDiff.comp (hτ g)))

/-- A compact part of the zero fibre consisting of regular points is finite in equal dimension. -/
theorem finite_regular_zeros_on [FiniteDimensional ℝ V] {H : X → V} {C : Set X}
    (hdim : finrank ℝ E = finrank ℝ V) (hH : Continuous H) (hC : IsCompact C)
    (hreg : ∀ x ∈ C, H x = 0 → IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, V) H x) :
    {x ∈ C | H x = 0}.Finite := by
  have hc : IsCompact {x ∈ C | H x = 0} :=
    hC.inter_right (isClosed_singleton.preimage hH)
  refine hc.finite (isDiscrete_iff_nhdsNE.mpr fun x hx => ?_)
  have he := eventually_ne_of_mfderiv_injective
    ((isRegularPoint_iff_injective_mfderiv hdim).mp (hreg x hx.1 hx.2))
  rw [hx.2] at he
  rw [Filter.inf_principal_eq_bot]
  exact he.mono fun y hy h => hy h.2

end TopComb.EquivHopf
