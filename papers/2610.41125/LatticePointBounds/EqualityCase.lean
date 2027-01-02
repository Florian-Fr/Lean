module

public import LatticePointBounds.Defs
public import TopComb.GeometryOfNumbers.EqualityInCounting
public import TopComb.GeometryOfNumbers.LatticeSimplexImages

/-!
# The lemmas for the case of equality

Section 6.2 of arXiv:2610.41125. The simplex `m Δ_n = m conv {0, e_1, …, e_n}` is a subset of
`Fin n → ℝ`, and `TopComb.GeometryOfNumbers.affineLatticeMap U z` is the affine lattice
transformation `x ↦ U x + z` for `U ∈ GL_n(ℤ)` and `z ∈ ℤ^n`.

* `standardSimplex n`: the simplex `Δ_n`;
* `lemma_6_1`: the anti-blocking bodies with `G(B) = vol B * ∏ i, (1 + i / b_i)` are the simplices
  `m Δ_n`;
* `lemma_6_2`: the reversal of a shaking.
-/

@[expose] public section

open MeasureTheory Finset TopComb.GeometryOfNumbers
open scoped Pointwise

namespace LatticePointBounds

variable {n : ℕ}

/-- The simplex `Δ_n = conv {0, e_1, …, e_n}`. -/
def standardSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  convexHull ℝ (insert 0 (Set.range fun i => Pi.single i 1))

theorem smul_standardSimplex {m : ℝ} (hm : 0 < m) :
    m • standardSimplex n = cornerSimplex (Fin n) m := by
  rw [standardSimplex, ← convexHull_smul, ← convexHull_eq_cornerSimplex hm, Set.smul_set_insert,
    smul_zero, ← Set.range_smul]
  congr 3
  ext i j
  simp [Pi.single_apply]

/-- **Lemma 6.1 of arXiv:2610.41125**: for an anti-blocking body `B` with the axial intercepts
`b_1 ≥ ⋯ ≥ b_n`, the equality `G(B) = vol B * ∏ i, (1 + i / b_i)` holds if and only if `B = m Δ_n`
for a positive integer `m`. -/
theorem lemma_6_1 {B : Set (Fin n → ℝ)} (hB : IsAntiBlocking B) (hb : Antitone (intercept B)) :
    ((integerPoints B).ncard : ℝ) =
        volume.real B * ∏ i : Fin n, (1 + ((i : ℝ) + 1) / intercept B i) ↔
      ∃ m : ℕ, 0 < m ∧ B = (m : ℝ) • standardSimplex n := by
  constructor
  · intro h
    obtain ⟨m, hm, hBm, -⟩ := hB.exists_eq_cornerSimplex hb hB.intercept_pos (fun _ => le_rfl) h.ge
    exact ⟨m, hm, by rw [smul_standardSimplex (by exact_mod_cast hm), hBm]⟩
  · rintro ⟨m, hm, rfl⟩
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [smul_standardSimplex hm', ncard_integerPoints_cornerSimplex_eq n hm]
    simp only [intercept_cornerSimplex hm']

/-- **Lemma 6.2 of arXiv:2610.41125**: let `K` be a convex body in `ℝ^n` and let `P = sh_i K` be an
affine lattice image of `m Δ_n` with `m ≥ 1`. If `G(K) = G(P)`, then `K` is an affine lattice image
of `m Δ_n`. -/
theorem lemma_6_2 {K : Set (Fin n → ℝ)} (hK : IsConvexBody K) {i : Fin n} {m : ℕ} (hm : 0 < m)
    (hP : ∃ U z, shake i K = affineLatticeMap U z '' ((m : ℝ) • standardSimplex n))
    (hG : (integerPoints K).ncard = (integerPoints (shake i K)).ncard) :
    ∃ U z, K = affineLatticeMap U z '' ((m : ℝ) • standardSimplex n) := by
  rw [smul_standardSimplex (by exact_mod_cast hm)] at hP ⊢
  obtain ⟨D, hD⟩ := (exists_latticeSimplex_iff_exists_image hm).2 hP
  exact (exists_latticeSimplex_iff_exists_image hm).1 (D.exists_of_shake hm hK.1 hK.2.1 hD hG)

end LatticePointBounds
