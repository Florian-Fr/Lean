module

public import TopComb.GroupTheory.RotationGroup.FixedDimensions

/-!
# Chapter IV, Section 5, Exercises on `SO(3)`

T. tom Dieck, *Transformation Groups*, IV (5.11), pp. 259–260.

* Exercise 1: the normalizers of `SO(2)`, `O(2)`, of the dihedral groups `D_n` with `n ≥ 3` and of
  the cyclic groups in `SO(3)`, and the possible types of finite subgroups.
* Exercise 3: the table of the dimensions of the fixed spaces of the finite subgroups in the
  irreducible representation of dimension `2n + 1`. This representation enters through its character
  `∑ exp (ikθ)`, `-n ≤ k ≤ n`. The tetrahedral, octahedral and icosahedral groups enter as finite
  groups with three orbits of poles and stabilizers of orders `(2, 3, 3)`, `(2, 3, 4)` and
  `(2, 3, 5)`.
-/

@[expose] public section

noncomputable section

open MulAction TopComb.RotationGroup

namespace TomDieck

/-- **IV(5.11), Exercise 1**, the normalizers in `SO(3)` of the maximal torus `S¹ = SO(2)`, of
`O(2)`, and of the dihedral groups `D_n` of order `2n` for `n ≥ 3`: `N SO(2) = O(2)`,
`N O(2) = O(2)`, `N D_n = D_{2n}`. -/
theorem exercise_IV_5_11_1 :
    Subgroup.normalizer (axisRotations : Set SO3) = axisSymmetries ∧
      Subgroup.normalizer (axisSymmetries : Set SO3) = axisSymmetries ∧
      ∀ n, 3 ≤ n → Nat.card (dihedralRotations n) = 2 * n ∧
        Subgroup.normalizer (dihedralRotations n : Set SO3) = dihedralRotations (2 * n) :=
  ⟨normalizer_axisRotations, normalizer_axisSymmetries, fun _ hn =>
    ⟨card_dihedralRotations (by lia), normalizer_dihedralRotations hn⟩⟩

/-- **IV(5.11), Exercise 1**, the cyclic groups: they have infinite index in their normalizers, and
for `n ≥ 2` the normalizer of the cyclic group of order `n` is `O(2)`. -/
theorem exercise_IV_5_11_1_cyclic {n : ℕ} (hn : 0 < n) :
    Nat.card (cyclicRotations n) = n ∧
      Infinite (Subgroup.normalizer (cyclicRotations n : Set SO3) ⧸
        (cyclicRotations n).subgroupOf (Subgroup.normalizer (cyclicRotations n : Set SO3))) ∧
      (2 ≤ n → Subgroup.normalizer (cyclicRotations n : Set SO3) = axisSymmetries) :=
  ⟨card_cyclicRotations hn, infinite_normalizer_quotient_cyclicRotations hn,
    normalizer_cyclicRotations⟩

/-- **IV(5.11), Exercise 1**, the types of the finite subgroups `H ≠ 1` of `SO(3)`: either a unit
vector is fixed by `H`, or `H` has three orbits of poles, with stabilizers of orders `(2, 2, k)` for
`|H| = 2k`, or `(2, 3, 3)`, `(2, 3, 4)`, `(2, 3, 5)` for `|H| = 12, 24, 60`. -/
theorem exercise_IV_5_11_1_types {H : Subgroup SO3} [Finite H] (hH : H ≠ ⊥) :
    (∃ v : Pole H, stabilizer H v = ⊤) ∨
      (∃ k, 2 ≤ k ∧ Nat.card H = 2 * k ∧ HasPoleType H 2 2 k) ∨
      (Nat.card H = 12 ∧ HasPoleType H 2 3 3) ∨ (Nat.card H = 24 ∧ HasPoleType H 2 3 4) ∨
      (Nat.card H = 60 ∧ HasPoleType H 2 3 5) :=
  poleType_cases hH

private lemma icosahedral_dimension {d n : ℕ} (h : d + n = 1 + n / 2 + n / 3 + n / 5) :
    d = if n % 30 ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 17, 19, 23, 29} : Finset ℕ)
      then n / 30 else n / 30 + 1 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 30 ∧ n = 30 * q + r :=
    ⟨n / 30, n % 30, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 30).symm⟩
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  interval_cases r <;> simp <;> lia

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ρ : Representation ℂ SO3 W} {n : ℕ} (hρ : HasIrreducibleCharacter ρ n)

include hρ

/-- **IV(5.11), Exercise 3**, the row of `ℤ/m`: the dimension is `1 + 2k` for
`km ≤ n ≤ (k + 1)m - 1`. -/
theorem exercise_IV_5_11_3_cyclic {m k : ℕ} (hm : 0 < m) (h1 : k * m ≤ n)
    (h2 : n ≤ (k + 1) * m - 1) : fixedDim ρ (cyclicRotations m) = 1 + 2 * k := by
  rw [fixedDim_cyclicRotations hρ hm, Nat.div_eq_of_lt_le h1]
  have : 0 < (k + 1) * m := Nat.mul_pos k.succ_pos hm
  lia

/-- **IV(5.11), Exercise 3**, the row of `D_m`: the dimension is `k + 1/2 + (-1)ⁿ/2` for
`km ≤ n ≤ (k + 1)m - 1`. -/
theorem exercise_IV_5_11_3_dihedral {m k : ℕ} (hm : 0 < m) (h1 : k * m ≤ n)
    (h2 : n ≤ (k + 1) * m - 1) :
    (fixedDim ρ (dihedralRotations m) : ℚ) = k + 1 / 2 + (-1) ^ n / 2 := by
  have : 0 < (k + 1) * m := Nat.mul_pos k.succ_pos hm
  rw [fixedDim_dihedralRotations hρ hm, Nat.div_eq_of_lt_le h1 (by lia)]

/-- **IV(5.11), Exercise 3**, the row of the tetrahedral group, `n = 6k + r` with `0 ≤ r < 6`: the
dimension is `k` for `r = 1, 2, 5` and `k + 1` for `r = 0, 3, 4`. -/
theorem exercise_IV_5_11_3_tetrahedral {H : Subgroup SO3} [Finite H] (hH : HasPoleType H 2 3 3) :
    fixedDim ρ H = if n % 6 ∈ ({1, 2, 5} : Finset ℕ) then n / 6 else n / 6 + 1 := by
  have h := hH.fixedDim_add hρ
  simp only [Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> lia

/-- **IV(5.11), Exercise 3**, the row of the octahedral group, `n = 12k + r` with `0 ≤ r < 12`: the
dimension is `k` for `r = 1, 2, 3, 5, 7, 11` and `k + 1` otherwise. -/
theorem exercise_IV_5_11_3_octahedral {H : Subgroup SO3} [Finite H] (hH : HasPoleType H 2 3 4) :
    fixedDim ρ H = if n % 12 ∈ ({1, 2, 3, 5, 7, 11} : Finset ℕ) then n / 12 else n / 12 + 1 := by
  have h := hH.fixedDim_add hρ
  simp only [Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> lia

/-- **IV(5.11), Exercise 3**, the row of the icosahedral group, `n = 30k + r` with `0 ≤ r < 30`: the
dimension is `k` for `r = 1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 17, 19, 23, 29` and `k + 1`
otherwise. -/
theorem exercise_IV_5_11_3_icosahedral {H : Subgroup SO3} [Finite H] (hH : HasPoleType H 2 3 5) :
    fixedDim ρ H = if n % 30 ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 17, 19, 23, 29} : Finset ℕ)
      then n / 30 else n / 30 + 1 :=
  icosahedral_dimension (hH.fixedDim_add hρ)

end TomDieck
