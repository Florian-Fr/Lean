module

public import TopComb.TransformationGroups.BrieskornManifolds.Orientations
public import TopComb.TransformationGroups.BrieskornManifolds.PositiveCharts

/-!
# Charts of a Brieskorn manifold at the fixed points of a sign change

Let `a_k = 2`, let `T` be the change of the sign of `z_k` on the Brieskorn manifold `W_a` of
dimension `m + 2`, and let some exponent `a_u`, `u ≠ k`, be prime to all exponents `a_j`,
`j ≠ u, k`. Then the fixed set `{z_k = 0}` is connected, and at each fixed point there are
arbitrarily small invariant charts `φ` that preserve given orientations of `W_a` and of the fixed
set, in which `z_k` is a positive multiple of `s(v_m + i v_{m+1})`, where `s` is the identity or the
complex conjugation and does not depend on the fixed point
(`TopComb.Brieskorn.exists_positive_chart_coord`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module Function

open scoped Manifold ContDiff

namespace TopComb

namespace Brieskorn

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} [ha : ∀ i, NeZero (a i)] {m : ℕ}
  [hm : Fact (2 * Fintype.card ι = m + 2 + 3)]

/-- **Charts at the fixed points of a sign change**: for given orientations of `W_a` and of the
fixed set of `T` there is one `s`, the identity or the complex conjugation, such that each
neighbourhood of each fixed point `x` contains the image of a positive invariant chart `φ` with
`φ(0) = x` and `φ(v)_k = ρ (1 + |v|²)^{-1/2} s(v_m + i v_{m+1})`, `ρ > 0`. The hypothesis on `a_u`
makes the fixed set connected. -/
theorem exists_positive_chart_coord {k u : ι} (hk : a k = 2) (huk : u ≠ k)
    (hu : ∀ j, j ≠ u → j ≠ k → (a u).Coprime (a j))
    (o : FixedOrientation (𝓡 (m + 2)) (id : Brieskorn a → Brieskorn a) (m + 2))
    (oF : FixedOrientation (𝓡 (m + 2)) (signChange hk) m) :
    ∃ s : ℂ ≃ₗᵢ[ℝ] ℂ, (s = LinearIsometryEquiv.refl ℝ ℂ ∨ s = Complex.conjLIE) ∧
      ∀ x, signChange hk x = x → ∀ U ∈ 𝓝 x, ∃ φ : Euc (m + 2) → Brieskorn a,
        IsPositiveInvariantChart o oF φ ∧ φ 0 = x ∧ (∀ v, φ v ∈ U) ∧ ∃ ρ : ℝ, 0 < ρ ∧
          ∀ v, coord k (φ v) = (planeRadius ρ v : ℂ) * s (lastPlane m v) := by
  have h := hm.out
  exact exists_positive_chart_lastPlane (signChange_signChange hk) (contMDiff_signChange hk)
    (contMDiff_coord k) (coord_signChange hk)
    (fun x hx => surjective_mfderiv_coord hk ((signChange_eq_iff hk).1 hx))
    (isConnected_fixed (fun i => (ha i).pos) hk huk hu (by omega)).isPreconnected o oF

end Brieskorn

end TopComb
