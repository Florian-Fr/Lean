module

public import TopComb.TransformationGroups.HaarIntegral
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The Tietze–Gleason theorem

Let a compact group `G` act on a normal space `X`, let `ρ : G → GL(n, ℝ)` be a continuous
homomorphism, and let `A ⊆ X` be closed and invariant. Every map `φ : A → ℝⁿ` with
`φ (g a) = ρ(g) φ(a)` extends to a map `ψ : X → ℝⁿ` with `ψ (g x) = ρ(g) ψ(x)`
(`exists_equivariant_extension_of_compactSpace`; Theorem I.2.3 of G. E. Bredon, *Introduction to
Compact Transformation Groups*, Academic Press, 1972). The proof averages a Tietze extension
`φ'` of `φ`: `ψ(x) = ∫ ρ(g)⁻¹ φ'(g x) dg` for the normalized Haar measure
(`exists_equivariant_extension_of_continuousMap`, for a continuous homomorphism into the
multiplicative monoid of matrices).
-/

@[expose] public section

open MeasureTheory Set Matrix

namespace TopComb

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **Averaging an extension.** For a compact group `G`, a continuous homomorphism
`M : G → M_n(ℝ)` into the multiplicative monoid of matrices and a set `A ⊆ X`, a map
`φ' : X → ℝⁿ` with `φ' (g a) = M(g) φ'(a)` for `a ∈ A` can be replaced by a map
`ψ(x) = ∫ M(g)⁻¹ φ'(g x) dg` with `ψ (g x) = M(g) ψ(x)` for all `x` that agrees with `φ'` on `A`. -/
theorem exists_equivariant_extension_of_continuousMap {n : ℕ}
    (M : G →* Matrix (Fin n) (Fin n) ℝ) (hM : Continuous M) {A : Set X} (φ' : C(X, Fin n → ℝ))
    (hφ' : ∀ g : G, ∀ a ∈ A, φ' (g • a) = M g *ᵥ φ' a) :
    ∃ ψ : C(X, Fin n → ℝ), (∀ (g : G) (x : X), ψ (g • x) = M g *ᵥ ψ x) ∧
      ∀ a ∈ A, ψ a = φ' a := by
  borelize G
  have hMinv : ∀ g, M g⁻¹ * M g = 1 := fun g => by
    rw [← map_mul, inv_mul_cancel, map_one]
  have hMmul : ∀ g h, M (g * h) = M g * M h := fun g h => map_mul M g h
  let F : X × G → Fin n → ℝ := fun p => M p.2⁻¹ *ᵥ φ' (p.2 • p.1)
  have hF : Continuous fun p : G × X => F (p.2, p.1) :=
    (hM.comp (continuous_inv.comp continuous_fst)).matrix_mulVec
      (φ'.continuous.comp (continuous_fst.smul continuous_snd))
  let μ := TauCeti.haarProb G
  have hint : ∀ f : G → Fin n → ℝ, Continuous f → Integrable f μ := fun f hf => by
    simpa only [integrableOn_univ] using
      hf.continuousOn.integrableOn_compact' (μ := μ) isCompact_univ MeasurableSet.univ
  let ψ : C(X, Fin n → ℝ) := ⟨fun x => ∫ g, F (x, g) ∂μ,
    continuous_integral_of_compactSpace (fun p : G × X => F (p.2, p.1)) hF⟩
  refine ⟨ψ, fun h x => ?_, fun a ha => ?_⟩
  · -- Substitute `g ↦ g h⁻¹` by right invariance and pull `M(h)` out of the integral.
    let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap (M h).mulVecLin
    have hcont : Continuous fun g : G => F (x, g) :=
      hF.comp (continuous_id.prodMk continuous_const : Continuous fun g : G => (g, x))
    change ∫ g, F (h • x, g) ∂μ = M h *ᵥ ∫ g, F (x, g) ∂μ
    rw [← integral_mul_right_eq_self (μ := μ) (fun g => F (h • x, g)) h⁻¹]
    have : ∀ g : G, F (h • x, g * h⁻¹) = L (F (x, g)) := fun g => by
      simp only [F, L, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, mulVec_mulVec,
        smul_smul, inv_mul_cancel_right, _root_.mul_inv_rev, inv_inv, hMmul]
    simp_rw [this]
    exact L.integral_comp_comm (hint _ hcont)
  · -- On `A` the integrand is constant, equal to `φ'(a)`.
    have : ∀ g : G, F (a, g) = φ' a := fun g => by
      simp only [F]
      rw [hφ' g a ha, mulVec_mulVec, hMinv, one_mulVec]
    change ∫ g, F (a, g) ∂μ = φ' a
    simp_rw [this]
    simp

/-- **The Tietze–Gleason theorem** (Theorem I.2.3 of Bredon, *Introduction to Compact
Transformation Groups*). For a compact group `G` acting on a normal space `X`, a continuous
homomorphism `ρ : G → GL(n, ℝ)` and a closed invariant set `A ⊆ X`, every map `φ : A → ℝⁿ`
with `φ (g a) = ρ(g) φ(a)` extends to a map `ψ : X → ℝⁿ` with `ψ (g x) = ρ(g) ψ(x)`. -/
theorem exists_equivariant_extension_of_compactSpace [NormalSpace X] {n : ℕ}
    (ρ : G →* GeneralLinearGroup (Fin n) ℝ) (hρ : Continuous ρ) {A : Set X} (hA : IsClosed A)
    (hAG : ∀ g : G, ∀ a ∈ A, g • a ∈ A) (φ : C(A, Fin n → ℝ))
    (hφ : ∀ (g : G) (a : A),
      φ ⟨g • (a : X), hAG g a a.2⟩ = (ρ g : Matrix (Fin n) (Fin n) ℝ) *ᵥ φ a) :
    ∃ ψ : C(X, Fin n → ℝ),
      (∀ (g : G) (x : X), ψ (g • x) = (ρ g : Matrix (Fin n) (Fin n) ℝ) *ᵥ ψ x) ∧
      ∀ a : A, ψ a = φ a := by
  obtain ⟨φ', hφ'⟩ := ContinuousMap.exists_restrict_eq hA φ
  have hφ'A : ∀ a : A, φ' a = φ a := fun a => DFunLike.congr_fun hφ' a
  obtain ⟨ψ, hψ, hψA⟩ := exists_equivariant_extension_of_continuousMap
    ((Units.coeHom _).comp ρ) (Units.continuous_val.comp hρ) φ' fun g a ha => by
      rw [hφ'A ⟨a, ha⟩, show g • a = ((⟨g • a, hAG g a ha⟩ : A) : X) from rfl, hφ'A]
      exact hφ g ⟨a, ha⟩
  exact ⟨ψ, hψ, fun a => (hψA a a.2).trans (hφ'A a)⟩

end TopComb
