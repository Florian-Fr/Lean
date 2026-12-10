module

public import AdmissiblePrescribable.Obstruction.Homotopy
public import AdmissiblePrescribable.PL.Inputs

@[expose] public section

/-!
# `ObstructionInput` (tom Dieck II.3.10)

If `Π_r^{d₁,…,d_r}(K)` has an `𝔖_r`-map to `S(W_r^{⊕d})`, the obstruction cocycle `φ_f` of a map
`f` in general position is an equivariant coboundary: `isEqCoboundary_phi_of_srMap` for
`r = m + 1`, via the good homotopy of `Obstruction/Homotopy.lean`.

The proof uses no homotopy groups and no CW complexes; the only topology is the Brouwer degree.
For the given `𝔖_r`-map `g`, the straight-line homotopy from `tgt f` to `tgtL ∘ g` is replaced by
an equivariant PL interpolation `H` with generic values on the Kuhn triangulation of
`[0,1] × Δ_N^r` (`Lattice.lean`, `GenericValues.lean`, `Homotopy.lean`), whose zeros are regular
(`Regular.lean`). On a top cell `σ`, `φ_f(σ)` is a Brouwer degree (`ChartDeg.lean`), hence the
signed zero count of `H 0` on `σ` (`Degree.lean`). A radial collar around the cell
(`Collar.lean`) shows that this count is minus the coboundary of the signed zero counts of `H` on
the time cylinders `(0,1) × relint τ` of the facets `τ`, and these counts form an equivariant
cochain (`Equivariant.lean`).
-/

namespace AdmissiblePrescribable

/-- **`ObstructionInput`** [paper, (5.2) and tom Dieck, *Transformation Groups*, II.3]. -/
theorem obstructionInput (r d : ℕ) : ObstructionInput r d := by
  intro dd hr hd _ _ N K ⟨g, hg⟩ f hf
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact Obstruction.isEqCoboundary_phi_of_srMap
    (Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by omega) (by omega))) hf hg

end AdmissiblePrescribable
