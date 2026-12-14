module

public import UnitSphereFib.Example31
public import UnitSphereFib.Lemma21

@[expose] public section

/-!
# The spheres of Example 3.1 are linked

For `n ≥ 1`, two distinct spheres `S_y`, `S_z` (`|y|, |z| < 1`) of the example of Section 3 of
arXiv:2210.13981 are linked: they are disjoint and interlaced (`disjoint_S`,
`example_3_1_interlaced`), and interlaced disjoint unit `n`-spheres in `ℝ^{2n+1}` are linked by
Lemma 2.1 (`lemma_2_1`).
-/

namespace UnitSphereFib

open Ex31 TauCeti

variable {n : ℕ} {J : Fin n → Euc (n + 1) →ₗ[ℝ] Euc (n + 1)}

/-- The spheres `S_y`, `S_z` of Example 3.1 of arXiv:2210.13981 are linked for `n ≥ 1`,
`|y|, |z| < 1` and `y ≠ z`. -/
theorem example_3_1_linked (hn : 1 ≤ n) (hJ : IsHurwitzRadonFamily n J) {y z : Euc (n + 1)}
    (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) (hyz : y ≠ z) : Linked (S J y) (S J z) :=
  (lemma_2_1 (by omega) le_rfl (disjoint_S hJ hy hz hyz)).2
    (example_3_1_interlaced hJ hy hz hyz)

end UnitSphereFib
