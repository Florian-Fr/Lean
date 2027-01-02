import SphericalRips.RipsModelDeg5Five
import SphericalRips.RipsS2HomModels

/-!
# The triangle degree of a pentagonal marked-apex model

The proposition `SphericalRips.S2Hom.TriangleDegree D` (the triangle map `A → M₅` has degree
`≡ 2 (mod 4)` on `H₃`) holds for a marked-apex model whose space `M₅ = SO(3) ×_K T` is obtained
from the image of `SO(3) ×_K T'` by attaching the disk bundle `SO(3) ×_H (P, ∂P)` of odd order
(`SphericalRips.ModelDeg5.triangleDegree_of_attach`), as in the proof of Proposition
`prop:Wpmodels` (`H = C₅`, `P = P°₅`, `T' = C^{(5)}_N(u₅)`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Module TauCeti Topology

namespace SphericalRips.ModelDeg5

open SphericalRips.AttHom
open SphericalRips.ModelHom hiding Rz

/-- **The triangle degree of a pentagonal model from its attachment** (proof of Proposition
`prop:Wpmodels`): under the hypotheses of `SphericalRips.ModelDeg5.hdeg_five` for the fibre
`D.T` and the point `D.t₀`, the proposition `SphericalRips.S2Hom.TriangleDegree D` holds. -/
theorem triangleDegree_of_attach (D : S2Hom.WModelData 3) {T' : Type} [TopologicalSpace T']
    [MulAction K T'] [ContinuousSMul K T'] {ι : C(T', D.T)} (hι : ∀ (k : K) t, ι (k • t) = k • ι t)
    (hemb : IsEmbedding ι) {t₀' : T'} (h₀' : ∀ c ∈ C3, c • t₀' = t₀')
    (horb : ∀ q ≤ 3, IsIso (hs (TopCat.ofHom (orbitC3 t₀' h₀')) q)) (ht : ι t₀' = D.t₀)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : finrank ℝ F = 2) {μ : F → ℝ} (hμ : IsDiskGauge μ) (H : Subgroup SO3) [Finite H]
    (hodd : Odd (Nat.card H)) (ρ : H →* (F ≃L[ℝ] F)) (hρ : ∀ h v, μ (ρ h v) = μ v)
    {Φ : _root_.TopCat.of (AttDisk H ρ hρ) ⟶ TopCat.of (Bun D.T)}
    (hA : IsAttachment (attSphere H ρ hρ) (Set.range (Bun.map ι hι)) Φ) :
    S2Hom.TriangleDegree D := by
  obtain ⟨gM, hgM, n, -, hn, hdeg⟩ :=
    hdeg_five D.sphere hemb h₀' horb D.fix ht hF hμ H hodd ρ hρ hA
  exact ⟨gM, n, hgM, hn, hdeg⟩

end SphericalRips.ModelDeg5
