module

public import TopComb.Coupled.Constructions
public import TopComb.Manifold.StrongWhitney.Injection

@[expose] public section

/-! # Theorem 1.7(b): coupled embeddings into `ℝ^{2p+2q-2}` -/

noncomputable section

open TopComb.Coupled
open scoped Manifold ContDiff

namespace CoupledEmbeddability

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

variable {p q : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (E p) M] [IsManifold 𝓘(ℝ, E p) ∞ M]
  [TopologicalSpace N] [ChartedSpace (E q) N] [IsManifold 𝓘(ℝ, E q) ∞ N]

/-- A continuous injection `M → ℝ^{(2p-1)+1}` of a compact smooth manifold of dimension
`p ≥ 1`. -/
theorem exists_injection_odd [T2Space M] [CompactSpace M] (hp : 1 ≤ p) :
    ∃ f : C(M, E (2 * p - 1 + 1)), Function.Injective f := by
  obtain ⟨g, hg, hgi⟩ := TopComb.StrongWhitney.exists_continuous_injective_two_mul (M := M) hp
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finCongr (show 2 * p = 2 * p - 1 + 1 by omega))
  exact ⟨⟨e ∘ g, e.continuous.comp hg⟩, e.injective.comp hgi⟩

/-- **Theorem 1.7(b)** of arXiv:2107.09816. Compact smooth manifolds `M` and `N` of positive
dimensions `p` and `q` are coupled embeddable into `ℝ^{2p+2q-2}`. -/
theorem theorem_1_7_b [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
    (hp : 1 ≤ p) (hq : 1 ≤ q) : CoupledEmbeddable M N (2 * p + 2 * q - 2) := by
  obtain ⟨f, hf⟩ := exists_injection_odd (M := M) hp
  obtain ⟨g, hg⟩ := exists_injection_odd (M := N) hq
  have h := coupledEmbeddable_complexPolynomial (X := M) (Y := N) ⟨p - 1, by omega⟩
    ⟨q - 1, by omega⟩ f hf g hg
  rwa [show 2 * p - 1 + (2 * q - 1) = 2 * p + 2 * q - 2 by omega] at h

end CoupledEmbeddability
