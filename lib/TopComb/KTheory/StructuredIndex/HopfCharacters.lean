module

public import TopComb.KTheory.EquivariantThom.HomogeneousCharacters
public import TopComb.KTheory.StructuredIndex.HopfSpace

/-!
# Characters of the homogeneous polynomials on `ℂ⁴`

For the space `W = ℂ⁴` with the involution `g = diag(1, 1, -1, -1)` the trace of `g` on the
homogeneous polynomials of degree `m` is `m / 2 + 1` if `m` is even, and zero if `m` is odd
(`TopComb.HopfSpace.character_polynomials`). The generating function is `1 / (1 - x²)²`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace TopComb.HopfSpace

open EquivariantThom UnitSphere

/-- The function `m / 2 + 1` for even `m`, and zero for odd `m`. -/
def polyCharacter (m : ℕ) : ℤ := if Even m then m / 2 + 1 else 0

theorem polyCharacter_two_mul (k : ℕ) : polyCharacter (2 * k) = k + 1 := by
  rw [polyCharacter, ite_eq_left (even_two_mul k)]
  push_cast
  omega

theorem polyCharacter_two_mul_add_one (k : ℕ) : polyCharacter (2 * k + 1) = 0 := by
  rw [polyCharacter, ite_eq_right (by simp)]

theorem polyCharacter_add_two (m : ℕ) :
    polyCharacter (m + 2) = polyCharacter m + if Even m then 1 else 0 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [show 2 * k + 2 = 2 * (k + 1) by ring, polyCharacter_two_mul, polyCharacter_two_mul,
      ite_eq_left (even_two_mul k)]
    push_cast
    ring
  · rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, polyCharacter_two_mul_add_one,
      polyCharacter_two_mul_add_one, ite_eq_right (by simp), add_zero]

/-- The second difference of the characters: the value is `n + 2` for odd `n`. -/
theorem polyCharacter_second_difference {n : ℕ} (hn : Odd n) :
    polyCharacter (n + 1) + polyCharacter (n - 1) - 2 * polyCharacter n = n + 2 := by
  obtain ⟨k, rfl⟩ := hn
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Nat.add_sub_cancel, polyCharacter_two_mul,
    polyCharacter_two_mul, polyCharacter_two_mul_add_one]
  push_cast
  ring

theorem coeff_two_mul_powerSeries (f : ℕ → ℂ) (h : ℕ → ℂ) (h0 : f 0 = h 0) (h1 : f 1 = h 1)
    (h2 : ∀ m, f (m + 2) - f m = h (m + 2)) :
    (1 - PowerSeries.X ^ 2) * PowerSeries.mk f = PowerSeries.mk h := by
  ext m
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  match m with
  | 0 => simpa using h0
  | 1 => rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by norm_num), sub_zero, h1]
  | m + 2 => rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk, h2]

theorem prod_powerSeries_weight : ∏ i, powerSeries (weight TwoGroup.gen i) =
    PowerSeries.mk fun m ↦ (polyCharacter m : ℂ) := by
  let E : PowerSeries ℂ := PowerSeries.mk fun m ↦ if Even m then 1 else 0
  have h1 : (1 - PowerSeries.X) * powerSeries 1 = 1 := by
    simpa using one_sub_mul_powerSeries 1
  have h2 : (1 + PowerSeries.X) * powerSeries (-1) = 1 := by
    simpa using one_sub_mul_powerSeries (-1)
  have h3 : (1 - PowerSeries.X ^ 2) * E = 1 := by
    refine (coeff_two_mul_powerSeries _ (fun m ↦ if m = 0 then 1 else 0) (by simp) (by simp)
      fun m ↦ ?_).trans (by ext m; simp [PowerSeries.coeff_one])
    simp [Nat.even_add]
  have h4 : (1 - PowerSeries.X ^ 2) * PowerSeries.mk (fun m ↦ (polyCharacter m : ℂ)) = E := by
    refine coeff_two_mul_powerSeries _ _ ?_ ?_ fun m ↦ ?_
    · simp [polyCharacter]
    · simp [polyCharacter]
    · rw [polyCharacter_add_two]
      simp [Nat.even_add]
  have h5 : ∏ i, powerSeries (weight TwoGroup.gen i) =
      powerSeries 1 * powerSeries 1 * (powerSeries (-1) * powerSeries (-1)) := by
    rw [Fin.prod_univ_four]
    have h (i : Fin 4) : weight TwoGroup.gen i = if (i : ℕ) < 2 then 1 else -1 := by
      simp [weight, TwoGroup.sign_gen]
    simp only [h]
    norm_num
    ring
  have h6 : (1 - PowerSeries.X ^ 2 : PowerSeries ℂ) =
      (1 - PowerSeries.X) * (1 + PowerSeries.X) := by ring
  -- both sides are inverse to `(1 - X²)²`
  have h7 : (1 - PowerSeries.X ^ 2) ^ 2 * ∏ i, powerSeries (weight TwoGroup.gen i) = 1 := by
    rw [h5, h6]
    linear_combination (((1 - PowerSeries.X) * powerSeries 1 + 1) *
      ((1 + PowerSeries.X) * powerSeries (-1)) ^ 2) * h1 +
        ((1 + PowerSeries.X) * powerSeries (-1) + 1) * h2
  have h8 : (1 - PowerSeries.X ^ 2) ^ 2 * PowerSeries.mk (fun m ↦ (polyCharacter m : ℂ)) = 1 := by
    rw [sq, mul_assoc, h4, h3]
  calc _ = _ * ((1 - PowerSeries.X ^ 2) ^ 2 * PowerSeries.mk fun m ↦ (polyCharacter m : ℂ)) := by
        rw [h8, mul_one]
    _ = _ := by rw [← mul_assoc, mul_comm _ ((1 - PowerSeries.X ^ 2) ^ 2), h7, one_mul]

/-- The standard orthonormal basis of `W`. -/
def basis : OrthonormalBasis (Fin 4) ℂ HopfSpace := EuclideanSpace.basisFun (Fin 4) ℂ

theorem coord_basis (i j : Fin 4) : (basis i).coord j = if i = j then 1 else 0 := by
  have h : basis i = EuclideanSpace.single i (1 : ℂ) := EuclideanSpace.basisFun_apply _ _ i
  rw [h]
  change (Pi.single i (1 : ℂ) : Fin 4 → ℂ) j = _
  rw [Pi.single_apply]
  simp only [eq_comm]

theorem smul_basis (g : TwoGroup) (i : Fin 4) : g • basis i = weight g i • basis i := by
  ext j
  rw [coord_units_smul, coord_smul, coord_basis]
  split_ifs with h
  · rw [h]
  · rw [mul_zero, mul_zero]

/-- **The character of the homogeneous polynomials** of degree `m` on `ℂ⁴` at the involution
`diag(1, 1, -1, -1)` is `m / 2 + 1` for even `m` and zero for odd `m`. -/
theorem character_polynomials (m : ℕ) :
    (scalarRep TwoGroup (UnitSphere HopfSpace) m).character TwoGroup.gen = polyCharacter m := by
  rw [character_scalarRep m TwoGroup.gen basis _ (smul_basis _), ← coeff_prod_powerSeries,
    prod_powerSeries_weight, PowerSeries.coeff_mk]

end TopComb.HopfSpace
