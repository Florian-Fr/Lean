module

public import UnitSphereFib.Example31

@[expose] public section

/-!
# Example 3.1 for `n = 1, 3, 7`; Remark 1.4

The complex, quaternion and octonion Hurwitz–Radon families of PaperLib (sizes `1, 3, 7` on
`ℝ², ℝ⁴, ℝ⁸`) give unit `n`-sphere fibrations of nonempty open subsets of `ℝ³`, `ℝ⁷`, `ℝ¹⁵`
(`example_3_1_n137`). The arithmetic statement of Remark 1.4, `n + 1 = ρ(n + 1)` iff
`n ∈ {0, 1, 3, 7}` for the Hurwitz–Radon function `ρ`, is `remark_1_4`.
-/

noncomputable section

open Set Metric TauCeti

namespace UnitSphereFib

namespace Ex31

variable {n : ℕ} {J : Fin n → Euc (n + 1) →ₗ[ℝ] Euc (n + 1)}

/-- The union `E` of the spheres `S_y` is nonempty (it contains `S_0`). -/
theorem E_nonempty (hJ : IsHurwitzRadonFamily n J) : (E J).Nonempty := by
  have ha : (EuclideanSpace.single 0 1 : Euc (n + 1)) ≠ 0 := by
    intro h
    have := congrArg norm h
    simp at this
  exact ⟨_, mem_E_iff.2 ⟨0, by simp, Φ_mem hJ 0 ha⟩⟩

/-- The conclusion of Example 3.1 for a Hurwitz–Radon family: `E` is nonempty and open, and the
spheres `S_y` form a unit `n`-sphere fibration of it. -/
theorem nonempty_isOpen_isFibration (hJ : IsHurwitzRadonFamily n J) :
    (E J).Nonempty ∧ IsOpen (E J) ∧ ∃ F, IsFibration (E J) n F :=
  ⟨E_nonempty hJ, isOpen_E hJ, _, isFibration_E hJ⟩

end Ex31

open Ex31

/-- Example 3.1 of arXiv:2210.13981 for `n = 1, 3, 7`: with the complex, quaternion and octonion
Hurwitz–Radon families, the union `E ⊆ ℝ^{2n+1}` of the spheres `S_y`, `‖y‖ < 1`, is nonempty and
open, and it is fibered by unit `n`-spheres. -/
theorem example_3_1_n137 :
    ((E complexHurwitzRadonFamily).Nonempty ∧ IsOpen (E complexHurwitzRadonFamily) ∧
        ∃ F, IsFibration (E complexHurwitzRadonFamily) 1 F) ∧
      ((E quaternionHurwitzRadonFamily).Nonempty ∧ IsOpen (E quaternionHurwitzRadonFamily) ∧
        ∃ F, IsFibration (E quaternionHurwitzRadonFamily) 3 F) ∧
      ((E octonionHurwitzRadonFamily).Nonempty ∧ IsOpen (E octonionHurwitzRadonFamily) ∧
        ∃ F, IsFibration (E octonionHurwitzRadonFamily) 7 F) :=
  ⟨nonempty_isOpen_isFibration isHurwitzRadonFamily_complex,
    nonempty_isOpen_isFibration isHurwitzRadonFamily_quaternion,
    nonempty_isOpen_isFibration isHurwitzRadonFamily_octonion⟩

/-- Remark 1.4 of arXiv:2210.13981 (its arithmetic part): `n + 1 = ρ(n + 1)` for the
Hurwitz–Radon function `ρ` if and only if `n ∈ {0, 1, 3, 7}`. -/
theorem remark_1_4 (n : ℕ) : n + 1 = radonHurwitz (n + 1) ↔ n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7 := by
  rw [eq_comm, radonHurwitz_eq_self_iff (Nat.succ_ne_zero n)]
  omega

end UnitSphereFib
