module

public import TopComb.ColoredTverberg.NonCoboundary
public import TopComb.ColoredTverberg.Statement
public import TopComb.Obstruction.Homotopy
public import TopComb.Prescribable.Complex

@[expose] public section

/-!
# Optimal colored Tverberg for the standard coloring

The proved obstruction theorem turns an equivariant map from the full rainbow deleted product
to the representation sphere into an equivariant coboundary. The explicit BMZ evaluation
rules this out. A map without a rainbow Tverberg partition would supply such an equivariant
map through its normalized deleted-product test map.
-/

noncomputable section

open Finset

namespace TopComb

/-- No symmetric-group equivariant map exists from the full BMZ deleted product to the
representation sphere when the multiplicity is prime and the target dimension is positive. -/
theorem not_exists_srMap_bmz {r d : ℕ} (hr : r.Prime) (hd : 1 ≤ d) :
    ¬ ∃ g : (Fin r → Fin ((r - 1) * (d + 1) + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct
        (PiK (bmzCx r d) (fun _ => (r - 1) * (d + 1))) (SW r d) g := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by have := hr.two_le; omega⟩
  rintro ⟨g, hg⟩
  have hmd : 1 ≤ m * d := Nat.mul_pos (by have := hr.two_le; omega) hd
  exact not_isEqCoboundary_bmz hr hd
    (Obstruction.isEqCoboundary_phi_of_srMap hmd (isGP_bmzMap hr.two_le hd) hg)

/-- **BMZ, Theorem 2.2**, for maps continuous on the standard rainbow complex. -/
theorem bmz_core {r d : ℕ} (hr : r.Prime) (hd : 1 ≤ d)
    (f : (Fin ((r - 1) * (d + 1) + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (bmzCx r d).space) :
    ∃ σ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1)),
      (∀ i, σ i ∈ (bmzCx r d).faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ := by
  by_contra hcon
  have hno : NoCoincidence (bmzCx r d) (fun _ : Fin r => (r - 1) * (d + 1)) f := by
    intro σ hσ hfaces hmeet
    exact hcon ⟨σ, hfaces, hσ.2, hmeet⟩
  exact not_exists_srMap_bmz hr hd
    (exists_srMap_SW_iff.mpr ⟨testPi f, isSrMap_testPi_PiK hf hno⟩)

end TopComb
