module

public import TopComb.Index.EquivHopf.ManifoldApprox
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Complex.Tietze

/-!
# Equivariant homotopies over the cylinder

In Kushkuley and Balanov, Chapter 2, maps to a sphere are equivariantly homotopic
on a closed invariant set. First extend the homotopy to the ambient vector space
and average it over the finite group. An affine correction restores both endpoints
on the whole space without changing the homotopy on the prescribed set.
-/

@[expose] public section

noncomputable section

open Set Topology Metric unitInterval

namespace TopComb.EquivHopf

variable {G M V : Type*} [Group G] [Fintype G]
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Extend an equivariant homotopy on a closed invariant subset to a vector-valued
equivariant homotopy on the whole space, preserving the given sphere-valued endpoints.
Consequently all zeros are off the prescribed set and the ends of the cylinder. -/
theorem exists_equivariant_cylinder_extension
    (τ : G →* Equiv.Perm M) (hτ : ∀ g, Continuous (τ g)) (ρ : G →* (V ≃L[ℝ] V))
    (φ ψ : C(M, sphere (0 : V) 1))
    (hφ : ∀ g x, (φ (τ g x) : V) = ρ g (φ x))
    (hψ : ∀ g x, (ψ (τ g x) : V) = ρ g (ψ x))
    {N : Set M} (hclosed : IsClosed N) (hN : ∀ g x, x ∈ N → τ g x ∈ N)
    (H : C(N × I, sphere (0 : V) 1))
    (hH : ∀ g (x : N) t, (H (⟨τ g x, hN g x x.2⟩, t) : V) = ρ g (H (x, t) : V))
    (h₀ : ∀ x : N, H (x, 0) = φ x) (h₁ : ∀ x : N, H (x, 1) = ψ x) :
    ∃ F : C(M × I, V), (∀ x, F (x, 0) = (φ x : V)) ∧ (∀ x, F (x, 1) = (ψ x : V)) ∧
      (∀ g x t, F (τ g x, t) = ρ g (F (x, t))) ∧ ∀ (x : N) t, F (x, t) = (H (x, t) : V) := by
  have he : IsClosedEmbedding (Prod.map (Subtype.val : N → M) (id : I → I)) :=
    hclosed.isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id
  obtain ⟨S, hS⟩ := ContinuousMap.exists_extension he
    (⟨fun p => (H p : V), continuous_subtype_val.comp H.continuous⟩ : C(N × I, V))
  have hSN (x : N) (t : I) : S (x, t) = (H (x, t) : V) :=
    congrArg (fun f => f (x, t)) hS
  let A : M × I → V := fun p => equivariantAverage τ ρ (fun y => S (y, p.2)) p.1
  have hA : Continuous A := by
    unfold A equivariantAverage
    exact continuous_const.smul (continuous_finsetSum _ fun g _ =>
      (ρ g⁻¹).continuous.comp (S.continuous.comp
        (((hτ g).comp continuous_fst).prodMk continuous_snd)))
  have hAe (g : G) (x : M) (t : I) : A (τ g x, t) = ρ g (A (x, t)) :=
    equivariantAverage_apply τ ρ (fun y => S (y, t)) g x
  have hAN (x : N) (t : I) : A (x, t) = (H (x, t) : V) := by
    have hv (g : G) : ρ g⁻¹ (S (τ g x, t)) = (H (x, t) : V) := by
      rw [hSN ⟨τ g x, hN g x x.2⟩ t, hH]
      change (ρ g⁻¹ * ρ g) (H (x, t) : V) = _
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    have hc : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
    simp only [A, equivariantAverage, hv, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  let F : M × I → V := fun p =>
    A p + (1 - (p.2 : ℝ)) • ((φ p.1 : V) - A (p.1, 0)) +
      (p.2 : ℝ) • ((ψ p.1 : V) - A (p.1, 1))
  have hF : Continuous F := by unfold F; fun_prop
  refine ⟨⟨F, hF⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [F]
  · intro x
    simp [F]
  · intro g x t
    simp only [ContinuousMap.coe_mk, F, hAe, hφ, hψ, map_add, map_sub, map_smul]
  · intro x t
    simp [F, hAN, h₀, h₁]

end TopComb.EquivHopf
