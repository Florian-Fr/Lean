module

public import TopComb.MassPartition.Masses
public import TopComb.Index.Dihedral.Unshielded

/-!
# Two hyperplanes for four times a power of two plus one masses

R. T. Živaljević, *Computational topology of equipartitions by hyperplanes* (arXiv:1111.1608),
Theorems 2.1 and 2.3. In the reduced permutation representation each summand is a real
function on the four sign vectors whose values sum to zero. The unit sphere is expressed
using the sum of squares over **all** summands. The two sign flips add the corresponding
basis vector to the sign vector and the transposition interchanges its entries.

The masses are finite Borel measures vanishing on hyperplanes (`IsMass`). For absolutely
continuous probability measures `massEquipartPropK_iff_equipartPropK` relates this to the
formulation of the paper. The proof is the dihedral degree argument; the `ℤ/4`-valued
obstruction computed in the paper for Theorem 2.3 is not formalized.
-/

@[expose] public section
noncomputable section

namespace TopComb.MassPartition

/-- The exact dimension for equipartition by two hyperplanes, equation (2.2). -/
theorem massDelta_four_pow_add_one (k : ℕ) :
    massDelta (4 * 2 ^ k + 1) 2 = 6 * 2 ^ k + 2 := by
  rw [massDelta_two_eq_delta2 (by omega), show 4 * 2 ^ k = 2 ^ (k + 2) by ring,
    delta2_two_pow_add_one (by omega), show k + 2 - 1 = k + 1 by omega, pow_succ]
  ring

/-- Živaljević, Theorem 2.1. The two hyperplanes quarter each mass simultaneously. -/
theorem massEquipart_four_pow_add_one (k : ℕ) :
    MassEquipartPropK (4 * 2 ^ k + 1) 2 (6 * 2 ^ k + 2) :=
  (massEquipartPropK_iff_massDelta_le (by omega)).2 (massDelta_four_pow_add_one k).le

end TopComb.MassPartition

namespace TopComb.Dihedral

/-- Theorem 2.3, nonexistence of an equivariant map to the reduced orthant sphere.
The hypotheses on the generators impose equivariance under the full signed permutation group.
No condition on the diagonal is needed. -/
theorem not_exists_orthant_sphere_map (k : ℕ) :
    ¬ ∃ F : Pt (6 * 2 ^ k + 2) → Fin (4 * 2 ^ k + 1) → (Fin 2 → ZMod 2) → ℝ,
      Continuous F ∧ (∀ x l, ∑ β, F x l β = 0) ∧
      (∀ x i l β, F (negAt i x) l β = F x l (β + Pi.single i 1)) ∧
      (∀ x l β, F (swapPt x) l β = F x l (β ∘ Equiv.swap 0 1)) ∧
      (∀ x, ∑ l, ∑ β, (F x l β) ^ 2 = 1) := by
  rw [show 4 * 2 ^ k = 2 ^ (k + 2) by ring]
  rintro ⟨F, hF, hsum, hneg, hswap, hunit⟩
  have hmap : IsD4Map F (fun _ _ (_ : Fin 0) => 0) :=
    ⟨hF, continuous_const, hsum, hneg, fun _ _ _ i => Fin.elim0 i,
      hswap, fun _ _ i => Fin.elim0 i⟩
  obtain ⟨x, hx⟩ := exists_zero_two_pow_add_one_unshielded (s := k + 2) (by omega)
    (by rw [show k + 2 - 1 = k + 1 by omega, pow_succ]; ring) hmap
  have h := hunit x
  simp [hx.1] at h

end TopComb.Dihedral
