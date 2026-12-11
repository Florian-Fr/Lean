module

public import TopComb.Cohomology.Projective.Generators
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
public import TauCeti.Geometry.Manifold.Morse.Generic.Basic
public import TauCeti.Geometry.Manifold.Morse.TopHomology
public import TopComb.Cohomology.EulerPeriodicity
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Powers

public section

/-!
# Cup rings of complex and quaternionic projective spaces

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/ProjectiveCupRings.lean`.
-/

noncomputable section
namespace TopComb.Geometry

open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti Postnikov Module
open scoped Manifold Quaternion
attribute [local instance 1500] ModuleCat.instLinear

private theorem int_pairing : multiplication ℤ = (λ_ integers).hom := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  change a * b = a • b
  simp

private theorem cup_cast_right {X : Type} [TopologicalSpace X] {p q t m : ℕ} (he : q=t)
    (h : p+t=m) (a : Class X ℤ p) (b : Class X ℤ q) :
    cup (multiplication ℤ) h a (cast (congrArg (fun d => ↥(Class X ℤ d)) he) b) =
      cup (multiplication ℤ) (by omega) a b := by subst t; rfl

/-- The product of two positive powers of an integral class is the power with their summed exponents. -/
theorem cup_posPowers {X : Type} [TopologicalSpace X] {r : ℕ} (x : Class X ℤ r) (i j : ℕ) :
    cup (multiplication ℤ) (show r*(i+1) + r*(j+1) = r*(i+j+1+1) by ring)
      (posPower x i) (posPower x j) = posPower x (i+j+1) := by
  induction j with
  | zero =>
    change cup _ _ _ (cast (congrArg (fun d => ↥(Class X ℤ d)) (mul_one r).symm) x) = _
    rw [cup_cast_right (mul_one r).symm]
    rfl
  | succ j ih =>
    change cup _ _ _ (cup _ _ (posPower x j) x) = cup _ _ (posPower x (i+j+1)) x
    rw [← ih]
    simp only [cup, int_pairing]
    exact ((TopCat.of X).singularCup_assoc_unit ℤ _ _ _ _ (posPower x i) (posPower x j) x).symm

/-- Homogeneous multiplication in integral coordinates. -/
theorem cup_scalar_powers {X : Type} [TopologicalSpace X] {r : ℕ} (x : Class X ℤ r)
    (i j : ℕ) (a b : ℤ) :
    cup (multiplication ℤ) (show r*(i+1) + r*(j+1) = r*(i+j+1+1) by ring)
      (a • posPower x i) (b • posPower x j) = (a*b) • posPower x (i+j+1) := by
  let h : r*(i+1) + r*(j+1) = r*(i+j+1+1) := by ring
  let left (z : Class X ℤ (r*(j+1))) : Class X ℤ (r*(i+1)) →+ Class X ℤ (r*(i+j+1+1)) := {
    toFun := fun w => cup (multiplication ℤ) h w z
    map_zero' := by simp [cup]
    map_add' := fun _ _ => by simp [cup] }
  let right := ((TopCat.of X).singularCup ℤ (λ_ integers).inv (multiplication ℤ)
    _ _ _ h (posPower x i)).toAddMonoidHom
  calc
    _ = a • right (b • posPower x j) := map_zsmul (left _) a _
    _ = a • (b • right (posPower x j)) := congrArg (a • ·) (map_zsmul right b _)
    _ = _ := by rw [smul_smul, show right (posPower x j) = _ from cup_posPowers x i j]

/-- Degreewise presentation of `ℤ[x]/(x^(n+1))` for `deg x = r`. The constant class
is the integral basis in degree zero. One class supplies all the positive basis elements
and has exact nilpotence order `n+1`. All other homogeneous groups are zero. -/
@[expose] def IntegralTruncatedPresentation (X : Type) [TopologicalSpace X] (r n : ℕ) : Prop :=
  Function.Bijective (fun c : ℤ => c • (TopCat.of X).singularCohomologyZeroOne (k := ℤ)) ∧
  (∃ x : Class X ℤ r, (∀ l, l < n → Function.Bijective (fun c : ℤ => c • posPower x l)) ∧
    ∀ l, posPower x l ≠ 0 ↔ l < n) ∧
  ∀ m, (r*n < m ∨ ¬r ∣ m) → IsZero (Class X ℤ m)

private theorem truncated_presentation {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    {r n : ℕ} (hr : 0 < r) (h : IntegralPowerGenerators X r n)
    (hz : ∀ m, (r*n < m ∨ ¬r ∣ m) → IsZero (Class X ℤ m)) : IntegralTruncatedPresentation X r n := by
  obtain ⟨x,hx⟩ := h
  refine ⟨integral_unit_bijective X,⟨x,hx,fun l => ?_⟩,hz⟩
  constructor
  · intro hh
    by_contra! he
    have hZ := hz (r*(l+1)) (Or.inl (Nat.mul_lt_mul_of_pos_left (by omega) hr))
    have := ModuleCat.isZero_iff_subsingleton.mp hZ
    exact hh (Subsingleton.elim _ _)
  · intro hl he
    apply one_ne_zero ((hx l hl).1 (a₁ := 1) (a₂ := 0) ?_)
    simp [he]

/-- The integral cohomology of complex projective space in homogeneous coordinates. -/
theorem complex_cup_presentation (n : ℕ) : IntegralTruncatedPresentation (ComplexProjectiveSpace n) 2 n := by
  apply truncated_presentation (by decide) (complex_power_generators n)
  intro m h
  rcases h with h | h
  · exact ComplexProjectiveSpace.isZero_singularCohomology_of_lt integers integers h
  · exact ComplexProjectiveSpace.isZero_singularCohomology_of_odd integers integers
      (Nat.not_even_iff_odd.mp (fun he => h (even_iff_two_dvd.mp he)))

/-- The cohomology of quaternionic projective space vanishes above its real dimension. -/
theorem quaternion_vanishes_above (n m : ℕ) (h : 4*n < m) :
    IsZero (Class (QuaternionicProjectiveSpace n) ℤ m) := by
  let I := modelWithCornersSelf ℝ (Fin n → ℍ)
  obtain ⟨f,hf⟩ := exists_isMorse (I := I) (M := QuaternionicProjectiveSpace n)
  have hd : finrank ℝ (Fin n → ℍ) = 4*n := by
    simp [Module.finrank_pi_fintype, Quaternion.finrank_eq_four, Nat.mul_comm]
  exact hf.isZero_singularCohomology_of_manifoldMorseIndex_le hf.contMDiff.continuous.isProperMap
    (isCompact_range hf.contMDiff.continuous).bddBelow (fun _ _ => manifoldMorseIndex_le_finrank.trans_eq hd)
    integers integers h

/-- The integral cohomology of quaternionic projective space in homogeneous coordinates. -/
theorem quaternion_cup_presentation (n : ℕ) :
    IntegralTruncatedPresentation (QuaternionicProjectiveSpace n) 4 n := by
  apply truncated_presentation (by decide) (quaternion_power_generators n)
  intro m h
  by_cases hm : 4*n < m
  · exact quaternion_vanishes_above n m hm
  · exact (quaternion_cohomology_through_top n).2 m (by omega) (h.resolve_left hm)

end TopComb.Geometry
