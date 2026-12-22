module

public import TopComb.Index.EquivHopf.ManifoldCutoff

/-!
# Chapter 2, §2.1. The cylinder extension

The smooth free-part case of Lemma 2.2 gives an extension whose zero set is finite.
It retains the prescribed homotopy on the entire closed invariant subset.
-/

@[expose] public section

open Set Metric Module TopComb.EquivHopf unitInterval
open scoped ContDiff Manifold

namespace KushkuleyBalanov

variable {M E V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)] {G : Type*} [Group G] [Finite G]

/-- **Lemma 2.2** (pp. 33–35), for smooth actions on a closed smooth manifold with
free complement of the prescribed closed set and orthogonal target action. The map
takes values in the closed unit ball. Its zeros are finitely many free points. -/
theorem lemma_2_2 (hE : finrank ℝ E = m + 1)
    (τ : G →* Equiv.Perm M) (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))
    (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (φ ψ : C(M, sphere (0 : V) 1))
    (hφ : ∀ g x, (φ (τ g x) : V) = ρ g (φ x))
    (hψ : ∀ g x, (ψ (τ g x) : V) = ρ g (ψ x))
    {N : Set M} (hc : IsClosed N) (hN : ∀ g x, x ∈ N → τ g x ∈ N)
    (hf : ∀ x ∉ N, ∀ g, τ g x = x → g = 1)
    (H : C(N × I, sphere (0 : V) 1))
    (hH : ∀ g (x : N) t, (H (⟨τ g x, hN g x x.2⟩, t) : V) = ρ g (H (x, t) : V))
    (h₀ : ∀ x : N, H (x, 0) = φ x) (h₁ : ∀ x : N, H (x, 1) = ψ x) :
    ∃ F : C(M × I, V), (∀ x, F (x, 0) = (φ x : V)) ∧ (∀ x, F (x, 1) = (ψ x : V)) ∧
      (∀ g x t, F (τ g x, t) = ρ g (F (x, t))) ∧ (∀ (x : N) t, F (x, t) = (H (x, t) : V)) ∧
      (∀ p, ‖F p‖ ≤ 1) ∧ (F ⁻¹' {0}).Finite ∧ ∀ x t, F (x, t) = 0 → x ∉ N := by
  let := Fintype.ofFinite G
  obtain ⟨F, h0, h1, he, h⟩ := exists_equivariant_cylinder_extension
    τ (fun g => (hτ g).continuous) ρ φ ψ hφ hψ hc hN H hH h₀ h₁
  have hn (x : N) (t : I) : ‖F (x, t)‖ = 1 := by
    rw [h]
    exact mem_sphere_zero_iff_norm.mp (H (x, t)).property
  have hf' (x : M) (t : I) (hz : F (x, t) = 0) : ∀ g, τ g x = x → g = 1 := by
    refine hf x fun hx => ?_
    have : ‖F (x, t)‖ = 1 := hn ⟨x, hx⟩ t
    simp [hz] at this
  have h0' (x : M) : ‖F (x, 0)‖ = 1 := by
    rw [h0]
    exact mem_sphere_zero_iff_norm.mp (φ x).property
  have h1' (x : M) : ‖F (x, 1)‖ = 1 := by
    rw [h1]
    exact mem_sphere_zero_iff_norm.mp (ψ x).property
  have hdim : finrank ℝ E + 1 = finrank ℝ V := by rw [hE, Fact.out (p := finrank ℝ V = m + 1 + 1)]
  obtain ⟨L, hL, hLe, hb, hfin, -⟩ := exists_equivariant_finite_cylinder_zeros
    hdim τ hτ ρ hρ F h0' h1' he hf'
  refine ⟨L, fun x => (hL _ (h0' x)).trans (h0 x), fun x => (hL _ (h1' x)).trans (h1 x),
    hLe, fun x t => (hL _ (hn x t)).trans (h x t), hb, hfin, ?_⟩
  intro x t hz hx
  have hnorm : ‖F (x, t)‖ = 1 := hn ⟨x, hx⟩ t
  rw [hL _ hnorm] at hz
  simp [hz] at hnorm

end KushkuleyBalanov
