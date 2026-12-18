module

public import TransversalEquipartitions.JoinCWAction
public import TransversalEquipartitions.JoinCWCells
public import TransversalEquipartitions.JoinCWNonfreeDim

@[expose] public section

/-!
# The dihedral CW structure of Theorem 6.4

The two-factor case of the cone stratification of arXiv:1509.02959 gives a finite regular
CW structure on the join of two spheres. Its non-free subcomplex is the union of the two
axes and the two equal-radius diagonals. The eight top cells form the orbit of the sector
with first coordinates `0 < z 0 0 < z 1 0`.
-/

noncomputable section

open Set Topology TopComb.MassPartition
open TopComb.Hyperoctahedral (joinSphere)
open HyperplaneEOT.Strata (joinCW joinSubcomplex)

namespace TransversalEquipartitions

local notation "JoinCarrier" n => (univ : Set (joinSphere n 2))

/-- **Theorem 6.4** of arXiv:2210.15423. The join of two `n`-spheres has a finite regular
`D₄`-CW structure of dimension `2n + 1`. Its non-free part is an invariant subcomplex, cells
outside it have trivial stabilizers, and its top-dimensional open cells are a single free orbit.
Here `Wk 2` is `D₄`, acting by the two antipodes and the swap. -/
theorem theorem_6_4 (n : ℕ) :
    letI := joinCW n 2
    RelCWComplex.Finite (JoinCarrier n) ∧
    (∀ d (i : RelCWComplex.cell (JoinCarrier n) d),
      IsEmbedding (TopComb.CW.characteristic i)) ∧
    Nonempty (RelCWComplex.cell (JoinCarrier n) (2 * n + 1)) ∧
    (∀ d, 2 * n + 1 < d → IsEmpty (RelCWComplex.cell (JoinCarrier n) d)) ∧
    (∀ g : Wk 2, Continuous (wkAct (α := EuclideanSpace ℝ (Fin (n + 1))) g) ∧
      wkAct g '' joinSphere n 2 = joinSphere n 2) ∧
    (∀ (g : Wk 2) d (i : RelCWComplex.cell (JoinCarrier n) d),
      ∃ i' : RelCWComplex.cell (JoinCarrier n) d,
        wkAct g '' (Subtype.val '' RelCWComplex.openCell (C := JoinCarrier n) d i) =
          Subtype.val '' RelCWComplex.openCell (C := JoinCarrier n) d i') ∧
    (∀ (g : Wk 2) d (i : RelCWComplex.cell (JoinCarrier n) d),
      wkAct g '' (Subtype.val '' RelCWComplex.openCell (C := JoinCarrier n) d i) =
        Subtype.val '' RelCWComplex.openCell (C := JoinCarrier n) d i →
      ∀ z ∈ Subtype.val '' RelCWComplex.closedCell (C := JoinCarrier n) d i, wkAct g z = z) ∧
    Subtype.val '' (joinSubcomplex n 2 : Set (joinSphere n 2)) =
      TopComb.Dihedral.joinNonFreePart n ∧
    (∀ g : Wk 2, wkAct g '' TopComb.Dihedral.joinNonFreePart n =
      TopComb.Dihedral.joinNonFreePart n) ∧
    (∀ (g : Wk 2) d (i : RelCWComplex.cell (JoinCarrier n) d),
      i ∉ (joinSubcomplex n 2).I d →
      wkAct g '' (Subtype.val '' RelCWComplex.openCell (C := JoinCarrier n) d i) =
        Subtype.val '' RelCWComplex.openCell (C := JoinCarrier n) d i → g = 1) ∧
    ∃ cells : Wk 2 ≃ RelCWComplex.cell (JoinCarrier n) (2 * n + 1), ∀ g,
      Subtype.val '' RelCWComplex.openCell (C := JoinCarrier n) (2 * n + 1) (cells g) =
        wkAct g '' TopComb.Dihedral.cell₀ n := by
  obtain ⟨hfinite, hregular, _, _, hdim, haction, hperm, hfix⟩ :=
    HyperplaneEOT.theorem_3_11_cw n 2
  obtain ⟨htop, hbound⟩ := hdim (by decide)
  have hdim_eq : (n + 1) * 2 - 1 = 2 * n + 1 := by omega
  rw [hdim_eq] at htop hbound
  exact ⟨hfinite, hregular, htop, hbound, haction, hperm, hfix,
    (HyperplaneEOT.Strata.val_image_joinSubcomplex).trans (joinNonFree_eq n),
    wkAct_image_joinNonFreePart n, HyperplaneEOT.Strata.eq_one_of_image_openCell_eq,
    topJoinCellEquiv n, openCell_topJoinCellEquiv n⟩

end TransversalEquipartitions
