module

public import TopComb.BorelCech.CircleExamples.TangentRotationRanks
public import TopComb.BorelCech.CircleExamples.RationalSphereProducts

/-!
# A circle action on `S³ × S⁵ × S⁹` that is not totally nonhomologous to zero

Bredon, *Introduction to Compact Transformation Groups*, Section VII.10, p. 425.

For every map `f : S³ × S⁵ → S⁸` that induces an isomorphism of `Ȟ⁸( ; ℤ)` the circle acts on
`X = (S³ × S⁵) × S⁹` (`Cech.RotatedProduct f`), and

* `RotatedProduct.isOddSphereProduct`: `X ∼_ℚ S³ × S⁵ × S⁹`;
* `RotatedProduct.rank_fixedPoints`: the fixed set `F` has rational cohomology of rank `1` in the
  degrees `0`, `3`, `5`, `10`, `12`, `15` and of rank `0` in the other degrees;
* `RotatedProduct.ringCup_fixedPoints_eq_zero`: products of classes of positive degrees of `F` in
  degrees different from `15` are zero;
* `RotatedProduct.not_isOddSphereProduct_fixedPoints`: `F` is not a rational cohomology product of
  odd-dimensional spheres;
* `RotatedProduct.not_totallyNonhomologous`: `X` is not totally nonhomologous to zero in `X_G` over
  `ℚ`.

Such maps `f` exist (`RotatedProduct.exists_bijective`).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Metric Module MulAction TopComb.KTheory

namespace TopComb.Cech

local notation "𝕊" n => sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

open SphereThreeFive

namespace RotatedProduct

/-- **A map** `S³ × S⁵ → S⁸` **of degree one**. -/
theorem exists_bijective : ∃ f : C((𝕊 3) × 𝕊 5, 𝕊 8),
    Function.Bijective (groupMap (R := ℤ) f.continuous 8) :=
  IsRoundSphere.exists_bijective_prod (m := 3) (n := 5) (by norm_num) (by norm_num)
    (isRoundSphere_self 3) (isRoundSphere_self 5)

/-- The dimensions `3, 5, 9`. -/
theorem odd_dimensions : ∀ i, Odd ((![3, 5, 9] : Fin 3 → ℕ) i) := by decide

variable (f : C((𝕊 3) × 𝕊 5, 𝕊 8))

/-- The space `X` is homeomorphic to `S³ × S⁵ × S⁹`. -/
def productHomeomorph : RotatedProduct f ≃ₜ (𝕊 3) × (𝕊 5) × 𝕊 9 :=
  (homeomorph f).trans (Homeomorph.prodAssoc _ _ _)

/-- **The space** `X` **has the rational cohomology ring of** `S³ × S⁵ × S⁹`. -/
theorem isOddSphereProduct : IsOddSphereProduct ℚ (RotatedProduct f) ![3, 5, 9] := by
  have h₀ := (isOddSphereProduct_punit (K := ℚ) (![] : Fin 0 → ℕ)).sphere_prod_rat (m := 9)
    (by decide) (fun i => i.elim0)
  have h₁ := h₀.sphere_prod_rat (m := 5) (by decide) (by decide)
  have h₂ := h₁.sphere_prod_rat (m := 3) (by decide) (by decide)
  exact h₂.of_homeomorph ((productHomeomorph f).trans ((Homeomorph.refl _).prodCongr
    ((Homeomorph.refl _).prodCongr (Homeomorph.prodPUnit _).symm)))

variable {f} (hf : Function.Bijective (groupMap (R := ℤ) f.continuous 8))

include hf

/-- **The rational cohomology of the fixed set**: `Ȟⁱ(F; ℚ)` has rank `1` for
`i = 0, 3, 5, 10, 12, 15` and rank `0` otherwise. -/
theorem rank_fixedPoints (i : ℕ) :
    Module.rank ℚ (CohomologyGroup ℚ (fixedPoints Circle (RotatedProduct f)) i) =
      if i ∈ ({0, 3, 5, 10, 12, 15} : Finset ℕ) then 1 else 0 :=
  (LinearEquiv.ofBijective _ (bijective_groupMap_homeomorph (R := ℚ) (fixedHomeomorph f)
    i)).symm.rank_eq.trans (rank_bundle f hf i)

theorem subsingleton_fixedPoints {i : ℕ} (hi : i ∉ ({0, 3, 5, 10, 12, 15} : Finset ℕ)) :
    Subsingleton (CohomologyGroup ℚ (fixedPoints Circle (RotatedProduct f)) i) :=
  (rank_zero_iff (R := ℚ)).1 ((rank_fixedPoints hf i).trans (ite_eq_right hi))

/-- **Products in the cohomology of the fixed set**: the product of two rational classes of positive
degrees `i`, `j` is zero if `i + j ≠ 15`. -/
theorem ringCup_fixedPoints_eq_zero {i j n : ℕ} (h : i + j = n) (hi : i ≠ 0) (hj : j ≠ 0)
    (hn : n ≠ 15) (a : CohomologyGroup ℚ (fixedPoints Circle (RotatedProduct f)) i)
    (b : CohomologyGroup ℚ (fixedPoints Circle (RotatedProduct f)) j) : ringCup h a b = 0 := by
  by_cases h₁ : i ∈ ({0, 3, 5, 10, 12, 15} : Finset ℕ)
  swap
  · have := subsingleton_fixedPoints hf h₁
    rw [Subsingleton.elim a 0, map_zero, LinearMap.zero_apply]
  by_cases h₂ : j ∈ ({0, 3, 5, 10, 12, 15} : Finset ℕ)
  swap
  · have := subsingleton_fixedPoints hf h₂
    rw [Subsingleton.elim b 0, map_zero]
  by_cases h₃ : n ∈ ({0, 3, 5, 10, 12, 15} : Finset ℕ)
  swap
  · have := subsingleton_fixedPoints hf h₃
    exact Subsingleton.elim _ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂ h₃
  obtain ⟨rfl, rfl⟩ : i = 5 ∧ j = 5 := by omega
  subst h
  have hr : finrank ℚ (CohomologyGroup ℚ (fixedPoints Circle (RotatedProduct f)) 5) = 1 :=
    rank_eq_one_iff_finrank_eq_one.1 (rank_fixedPoints hf 5)
  obtain ⟨u, -, hu⟩ := finrank_eq_one_iff'.1 hr
  obtain ⟨r, rfl⟩ := hu a
  obtain ⟨s, rfl⟩ := hu b
  have h₄ := two_nsmul_of_mul_self (by decide : Odd 5) u
  rw [← Nat.cast_smul_eq_nsmul ℚ] at h₄
  have h₅ := (smul_eq_zero_iff_right (by norm_num)).1 h₄
  rw [of_mul_of_eq rfl] at h₅
  have h₆ : ringCup (rfl : 5 + 5 = 5 + 5) u u = 0 :=
    DirectSum.of_injective (β := CohomologyGroup ℚ (fixedPoints Circle (RotatedProduct f))) _
      (h₅.trans (map_zero _).symm)
  rw [map_smul, map_smul, LinearMap.smul_apply, h₆, smul_zero, smul_zero]

/-- **The fixed set is not a rational cohomology product of odd-dimensional spheres.** -/
theorem not_isOddSphereProduct_fixedPoints {k : ℕ} (r : Fin k → ℕ) :
    ¬IsOddSphereProduct ℚ (fixedPoints Circle (RotatedProduct f)) r := fun h =>
  not_isOddSphereProduct_bundle f hf r (h.of_homeomorph (fixedHomeomorph f).symm)

/-- **The space** `X` **is not totally nonhomologous to zero** in `X_G` over the rational numbers:
otherwise the fixed set would be a rational cohomology product of odd-dimensional spheres. -/
theorem not_totallyNonhomologous : ¬BorelCech.TotallyNonhomologous Circle
    (∅ : Set (RotatedProduct f)) (Smith.fieldCoeff.{0, 0} ℚ) := fun h => by
  have hB : Finitistic (orbitRel.Quotient Circle (RotatedProduct f)) := finitistic_of_compactSpace
  obtain ⟨r, -, hr⟩ := BorelCech.exists_isOddSphereProduct_fixed_rational hB odd_dimensions
    (isOddSphereProduct f) h
  exact not_isOddSphereProduct_fixedPoints hf r hr

end RotatedProduct

end TopComb.Cech
