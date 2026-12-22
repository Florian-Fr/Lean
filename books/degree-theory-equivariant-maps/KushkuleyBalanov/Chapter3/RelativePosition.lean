module

public import KushkuleyBalanov.Chapter3.GeneralPosition
public import TopComb.Index.EquivHopf.ManifoldAvoid
import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# Chapter 3. Relative general position

When the given map on a closed invariant set misses the arrangement, one can extend
it over the free complement with the dimension estimates of Lemma B. The final radial
normalization preserves every subspace trace.
-/

@[expose] public section

open Module Set TopologicalSpace TopComb.EquivHopf
open scoped Manifold ContDiff

namespace KushkuleyBalanov

variable {E M V : Type} {G ι : Type*} [Group G] [Finite G] [Finite ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [MetrizableSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (τ : G →* Equiv.Perm M) (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))
  (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
  (L : ι → Submodule ℝ V)

include hτ hρ in
/-- **Relative Lemma B.** The action need only be free off K. The prescribed
equivariant map may take values on the boundary of the ball. -/
theorem lemma_B_relative {k : ℕ} (hdim : finrank ℝ E + k + 1 = finrank ℝ V)
    {K : Set M} (hc : IsClosed K) (hK : ∀ g x, x ∈ K → τ g x ∈ K)
    (hf : ∀ x ∉ K, ∀ g, τ g x = x → g = 1)
    (f : C(K, V)) (he : ∀ g (x : K), f ⟨τ g x, hK g x x.2⟩ = ρ g (f x))
    (hb : ∀ x, ‖f x‖ ≤ 1) (hn : ∀ i x, f x ∉ L i) :
    ∃ F : C(M, V), (∀ g x, F (τ g x) = ρ g (F x)) ∧ (∀ x : K, F x = f x) ∧
      (∀ x, ‖F x‖ ≤ 1) ∧ ∀ i, GeneralPositionBound k (L i) (subspaceTrace ρ (L i) univ F) := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_lindelof E M
  let Z := {v : V | ∃ i g, ρ g⁻¹ v ∈ L i}
  have hZ : IsClosed Z := by
    have hz : Z = ⋃ i, ⋃ g, (ρ g⁻¹) ⁻¹' (L i : Set V) := by ext; simp [Z]
    rw [hz]
    exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun g =>
      (L i).isClosed_of_finiteDimensional.preimage (ρ g⁻¹).continuous
  have hZg : ∀ g v, v ∈ Z → ρ g v ∈ Z := by
    rintro g v ⟨i, a, h⟩
    refine ⟨i, g * a, ?_⟩
    change (ρ (g * a)⁻¹ * ρ g) v ∈ L i
    rwa [← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have hZs : ∀ a : ℝ, 0 < a → ∀ v ∈ Z, a • v ∈ Z := by
    rintro a _ v ⟨i, g, hg⟩
    exact ⟨i, g, by rw [map_smul]; exact (L i).smul_mem _ hg⟩
  have havoid (x : K) : f x ∉ Z := by
    rintro ⟨i, g, hg⟩
    exact hn i ⟨_, hK g⁻¹ x x.2⟩ (by rwa [he])
  obtain ⟨C, S, δ, hC, hfree, hS, hSe, hδ, hglue⟩ :=
    exists_equivariant_ball_extension_avoid τ hτ ρ hρ hc hK hf f he hb Z hZ hZg hZs havoid
  obtain ⟨H, hH, hHe, hdist, -, hgen⟩ :=
    lemma_B_approx τ hτ ρ L hdim hS hSe hC hfree isOpen_univ
      (fun _ _ _ => trivial) (subset_univ _) hδ
  obtain ⟨F, hFe, heq, hball, htrace⟩ := hglue H hH.continuous hHe hdist
  refine ⟨F, hFe, heq, hball, fun i => ?_⟩
  suffices h : subspaceTrace ρ (L i) univ F = subspaceTrace ρ (L i) C H by
    rw [h]
    exact hgen i
  ext x
  constructor
  · rintro ⟨-, g, hg⟩
    have hx := (htrace x).1 ⟨i, g, hg⟩
    obtain ⟨a, ha, he⟩ := (htrace x).2 hx
    rw [he, map_smul] at hg
    exact ⟨hx, g, (L i).smul_mem_iff ha.ne' |>.mp hg⟩
  · rintro ⟨hx, g, hg⟩
    obtain ⟨a, -, he⟩ := (htrace x).2 hx
    exact ⟨trivial, g, by rw [he, map_smul]; exact (L i).smul_mem _ hg⟩

end KushkuleyBalanov
