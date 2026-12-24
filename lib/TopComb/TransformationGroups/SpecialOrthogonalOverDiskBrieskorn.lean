module

public import TopComb.TransformationGroups.SpecialOrthogonalOverDiskSigma
public import TopComb.TransformationGroups.SpecialOrthogonalOverDiskProduct
public import TopComb.TransformationGroups.LensClassificationTheorem

/-!
# `W_k^5 ≈ S⁵` for odd `k`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Corollary V.9.3 (p. 275) for `n = 3`: the Brieskorn variety `W_k^5`,
`z₀^k + z₁² + z₂² + z₃² = 0`, `|z| = 1`, is homeomorphic to `S⁵` for odd `k`. By
Theorem V.9.2, `W_k^5 ≈ Σ_k^5`, and by Exercise V.2
(`TopComb.nonempty_equivariantHomeomorph_sigmaSpace_roundSphere`), `Σ_k^5 ≈ Σ_1^5 = S⁵` as
`SO(3)`-spaces.
-/

@[expose] public section

noncomputable section

open Metric

namespace TopComb

/-- **`Σ_k^5 ≈ S⁵` for odd `k`.** -/
theorem nonempty_homeomorph_sigmaSpace_sphere {k : ℤ} (hk : Odd k) :
    Nonempty (SigmaSpace 3 k ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 6)) 1) := by
  obtain ⟨e⟩ := nonempty_equivariantHomeomorph_sigmaSpace_roundSphere hk
  exact ⟨e.toHomeomorph.trans (roundSphereHomeomorph 3)⟩

/-- **`W_k^5 ≈ S⁵` for odd `k`** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary V.9.3 (p. 275), for `n = 3`): the Brieskorn variety `z₀^k + z₁² + z₂² + z₃² = 0`,
`|z| = 1`, in `ℂ⁴` is homeomorphic to `S⁵`. -/
theorem nonempty_homeomorph_brieskorn_sphere {k : ℕ} (hk : Odd k) :
    Nonempty (Brieskorn (Fin.cons k (fun _ => 2) : Fin 4 → ℕ) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 6)) 1) := by
  obtain ⟨e⟩ := nonempty_equivariantHomeomorph_sigmaSpace_orthBrieskorn (n := 3) (by norm_num)
    hk.pos
  obtain ⟨f⟩ := nonempty_homeomorph_sigmaSpace_sphere (k := (k : ℤ)) (by exact_mod_cast hk)
  exact ⟨((orthBrieskornHomeomorph 3 k).symm.trans e.toHomeomorph.symm).trans f⟩

end TopComb
