module

public import HyperplaneEOT.StrataCW

@[expose] public section

/-! # Dimension of the non-free subcomplex of the two-fold join -/

noncomputable section

open Set Topology TopComb.CW HyperplaneEOT.Strata
open TopComb.Hyperoctahedral (joinSphere)

namespace TransversalEquipartitions

/-- The non-free subcomplex in Section 6.2 has no cells of dimension greater than `d`.
One of the two indices is `d + 2`, so the index sum is at least `d + 3`. -/
theorem joinSubcomplex_cell_dim_le (d : ℕ) :
    letI := joinCW d 2
    ∀ (m : ℕ) (i : RelCWComplex.cell (univ : Set (joinSphere d 2)) m),
      i ∈ (joinSubcomplex d 2).I m → m ≤ d := by
  let := joinCW d 2
  rintro m i ⟨σ, I, S, hI, ⟨t, ht⟩, hi⟩
  have hdim := i.2.2.2
  rw [← coneFamily_coneDim i.2.1, hi, coneDim_cone σ S hI, Fin.sum_univ_two] at hdim
  have h₀ := (mem_Icc.1 (hI 0)).1
  have h₁ := (mem_Icc.1 (hI 1)).1
  have hcases : t = 0 ∨ t = 1 := by omega
  rcases hcases with rfl | rfl <;> omega

/-- The non-free subcomplex has a cell of dimension `d`, given by the indices
`(d + 2, 1)` with positive signs and the identity ordering. -/
theorem joinSubcomplex_has_top_cell (d : ℕ) :
    letI := joinCW d 2
    ∃ i : RelCWComplex.cell (univ : Set (joinSphere d 2)) d,
      i ∈ (joinSubcomplex d 2).I d := by
  let := joinCW d 2
  let I : Fin 2 → ℕ := ![d + 2, 1]
  have hI : IsSymbol d I := by
    intro t
    fin_cases t <;> simp [I]
  let c := cone (d := d) (1 : Equiv.Perm (Fin 2)) I 0
  have hc : c ∈ coneFamily d 2 := cone_mem_coneFamily 1 0 hI
  have hne : c ≠ {0} := cone_ne_zero 0 hI ⟨1, by simp [I]⟩
  have hdim : coneDim c = d + 1 := by
    dsimp [c]
    rw [coneDim_cone 1 0 hI, Fin.sum_univ_two]
    simp [I]
    omega
  let i : ConeComplex.Cell (coneFamily d 2) d :=
    ⟨c, hc, hne, (coneFamily_coneDim hc).symm.trans hdim⟩
  exact ⟨i, 1, I, 0, hI, ⟨0, by simp [I]⟩, rfl⟩

end TransversalEquipartitions
