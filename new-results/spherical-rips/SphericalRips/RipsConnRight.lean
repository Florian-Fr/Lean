import SphericalRips.RipsConnYd
import SphericalRips.RipsRightStar

/-!
# `thm:main-conn` and `cor:ABV` from `thm:second`

Theorem `thm:second` (`SphericalRips.Law.thm_second`) gives `VR(Sⁿ; r) ≃ Sⁿ ∗ Y_d` for
`r*_n < r < r*_n + ε`, when `Y_d` has the homotopy type of a CW complex
(`TauCeti.CWType (Yd hk)`, used for Whitehead's theorem). This is the hypothesis `RightOfRStar`
of the module `RipsConnMain` (`rightOfRStar_Yd`). Consequently:

* `main_conn_of_cwType`: **Theorem `thm:main-conn`** for `n = k + 1 ≥ 2`, given `CWType (Yd hk)`
  and the frame data `PentagonFrameData k hk` (used for `n = 2, 4, 5`);
* `main_conn_of_cwType'`: the same for `n = 3` and `n ≥ 6`, given `CWType (Yd hk)` alone;
* `cor_ABV_of_cwType`, `not_abvConjecture_of_cwType`: **Corollary `cor:ABV`** for `n = 3` and
  `n ≥ 6`, given `CWType (Yd hk)`;
* `not_abvConjecture_of_cwType_three`: **the conjecture of Adams, Bush and Virk is false**, given
  that `Y₄` (the space for the three-sphere) has the homotopy type of a CW complex.

The hypothesis `CWType (Yd hk)` is discharged by the instance `Attach.cwType_Yd` (module
`RipsYdCW`); the hypothesis-free forms are `Conn.main_conn_uncond`, `Conn.cor_ABV_uncond` and
`Conn.not_abvConjecture_uncond` (module `RipsMainUncond`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopComb SphericalRips.Attach

namespace SphericalRips.Conn

variable {k : ℕ} (hk : 1 ≤ k)

/-- **`thm:second` gives the homotopy type just to the right of `r*_n`**, when `Y_d` has the
homotopy type of a CW complex. -/
theorem rightOfRStar_Yd [TauCeti.CWType (Yd hk)] : RightOfRStar (k + 1) (Yd hk) := by
  obtain ⟨ε, hε, -, h, -⟩ := Law.thm_second hk
  exact ⟨ε, hε, h⟩

/-- **Theorem `thm:main-conn`** (`n = k + 1 ≥ 2`), given that `Y_d` has the homotopy type of a
CW complex and the frame data of `Y_d`. -/
theorem main_conn_of_cwType [TauCeti.CWType (Yd hk)] (D : PentagonFrameData k hk) :
    ∃ ε > 0,
      (∀ (r : ℝ) (h0 : 0 < r), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        conn (VRSphere (k + 1) r h0) = (((plateauConn (k + 1) : ℕ) : ℤ) : WithTop ℤ)) ∧
      (∀ (r : ℝ) (h0 : 0 < r), rStar (k + 1) < r → r < rStar (k + 1) + ε →
        conn (VRSphere (k + 1) r h0) = (((k + 1 + 2 : ℕ) : ℤ) : WithTop ℤ) ∧
        (∀ i, 1 ≤ i → i ≤ k + 1 + 2 → IsZero (Hz (VRSphere (k + 1) r h0) i)) ∧
        (k + 1 = 2 → Nonempty (Hz (VRSphere (k + 1) r h0) (k + 1 + 3) ≃+ ℤ)) ∧
        (3 ≤ k + 1 → Nonempty (Hz (VRSphere (k + 1) r h0) (k + 1 + 3) ≃+ ZMod 2))) ∧
      (∀ (r r' : ℝ) (h0 : 0 < r) (h0' : 0 < r'), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        rStar (k + 1) < r' → r' < rStar (k + 1) + ε →
        IsEmpty (ContinuousMap.HomotopyEquiv (VRSphere (k + 1) r h0) (VRSphere (k + 1) r' h0'))) :=
  main_conn_Yd hk (rightOfRStar_Yd hk) D

/-- **Theorem `thm:main-conn`** for `n = k + 1` with `n = 3` or `n ≥ 6`, given that `Y_d` has the
homotopy type of a CW complex. -/
theorem main_conn_of_cwType' (hn : k + 1 = 3 ∨ 6 ≤ k + 1) [TauCeti.CWType (Yd hk)] :
    ∃ ε > 0,
      (∀ (r : ℝ) (h0 : 0 < r), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        conn (VRSphere (k + 1) r h0) = (((plateauConn (k + 1) : ℕ) : ℤ) : WithTop ℤ)) ∧
      (∀ (r : ℝ) (h0 : 0 < r), rStar (k + 1) < r → r < rStar (k + 1) + ε →
        conn (VRSphere (k + 1) r h0) = (((k + 1 + 2 : ℕ) : ℤ) : WithTop ℤ) ∧
        (∀ i, 1 ≤ i → i ≤ k + 1 + 2 → IsZero (Hz (VRSphere (k + 1) r h0) i)) ∧
        (k + 1 = 2 → Nonempty (Hz (VRSphere (k + 1) r h0) (k + 1 + 3) ≃+ ℤ)) ∧
        (3 ≤ k + 1 → Nonempty (Hz (VRSphere (k + 1) r h0) (k + 1 + 3) ≃+ ZMod 2))) ∧
      (∀ (r r' : ℝ) (h0 : 0 < r) (h0' : 0 < r'), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        rStar (k + 1) < r' → r' < rStar (k + 1) + ε →
        IsEmpty (ContinuousMap.HomotopyEquiv (VRSphere (k + 1) r h0) (VRSphere (k + 1) r' h0'))) :=
  main_conn_Yd_of hk hn (rightOfRStar_Yd hk)

/-- **Corollary `cor:ABV`** for `n = k + 1` with `n = 3` or `n ≥ 6`, given that `Y_d` has the
homotopy type of a CW complex: the connectivity of `VR(Sⁿ; r)` is `n + 3` on `ζ_n < r ≤ r*_n` and
`n + 2` on `r*_n < r < r*_n + ε`. -/
theorem cor_ABV_of_cwType (hn : k + 1 = 3 ∨ 6 ≤ k + 1) [TauCeti.CWType (Yd hk)] :
    ∃ ε > 0,
      (∀ (r : ℝ) (h0 : 0 < r), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        conn (VRSphere (k + 1) r h0) = (((k + 1 + 3 : ℕ) : ℤ) : WithTop ℤ)) ∧
      (∀ (r : ℝ) (h0 : 0 < r), rStar (k + 1) < r → r < rStar (k + 1) + ε →
        conn (VRSphere (k + 1) r h0) = (((k + 1 + 2 : ℕ) : ℤ) : WithTop ℤ)) :=
  cor_ABV_Yd hk hn (rightOfRStar_Yd hk)

/-- **Corollary `cor:ABV`: the conjecture of Adams, Bush and Virk is false**, given that `Y_d`
has the homotopy type of a CW complex for one `d = k + 2` with `n = k + 1 = 3` or `n ≥ 6`. The
hypothesis is discharged by the instance `Attach.cwType_Yd`; see `not_abvConjecture_uncond`. -/
theorem not_abvConjecture_of_cwType (hn : k + 1 = 3 ∨ 6 ≤ k + 1) [TauCeti.CWType (Yd hk)] :
    ¬ ABVConjecture :=
  not_abvConjecture_Yd hk hn (rightOfRStar_Yd hk)

/-- **The conjecture of Adams, Bush and Virk fails for the round three-sphere**, given that the
space `Y₄` has the homotopy type of a CW complex. The hypothesis is discharged by the instance
`Attach.cwType_Yd`; see `not_abvConjecture_uncond`. -/
theorem not_abvConjecture_of_cwType_three (hCW : TauCeti.CWType (Yd (k := 2) (by norm_num))) :
    ¬ ABVConjecture :=
  have := hCW
  not_abvConjecture_three (rightOfRStar_Yd (k := 2) _)

end SphericalRips.Conn
