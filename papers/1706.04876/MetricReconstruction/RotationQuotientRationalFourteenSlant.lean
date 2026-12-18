module

public import MetricReconstruction.RationalLowDegreeProducts

import TauCeti.AlgebraicTopology.Cohomology.Slant
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field

@[expose] public section

/-! # Slant products and surjectivity of pullback -/

noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex TauCeti
open scoped MonoidalCategory

namespace MetricReconstruction

private abbrev Rat := 𝟙_ (ModuleCat.{0} ℚ)

private abbrev slant {X : TopCat.{0}} {p q n : ℕ} (h : p + q = n) (x : fieldHomology ℚ X p) :
    ratCoh (X ⊗ X) n →ₗ[ℚ] ratCoh X q :=
  TopCat.singularSlant ℚ Rat X X (λ_ Rat).hom p q n h x

private theorem slant_crossCup {X : TopCat.{0}} {p q n : ℕ} (h : p + q = n)
    (x : fieldHomology ℚ X p) (a : ratCoh X p) (b : ratCoh X q) :
    slant h x (cup (X ⊗ X) h (leftPull X p a) (rightPull X q b)) =
      (X.singularKronecker ℚ p a x : ℚ) • b := by
  rw [TopCat.singularSlant_singularCup_singularCohomologyMap_fst_snd Rat X X h a b h x,
    TopCat.singularSlant_singularCross_leftUnitor]

private theorem slant_crossCup_of_ne {X : TopCat.{0}} {p q i j n : ℕ}
    (h : p + q = n) (h' : i + j = n) (hpi : p ≠ i)
    (x : fieldHomology ℚ X p) (a : ratCoh X i) (b : ratCoh X j) :
    slant h x (cup (X ⊗ X) h' (leftPull X i a) (rightPull X j b)) = 0 := by
  rw [TopCat.singularSlant_singularCup_singularCohomologyMap_fst_snd Rat X X h' a b h x,
    TopCat.singularSlant_singularCross_of_ne X X Rat (λ_ Rat).hom h' h hpi]

private theorem slant_pull_mul_cup {X : TopCat.{0}} (m : X ⊗ X ⟶ X) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (x : fieldHomology ℚ X p)
    (a : ratCoh X p) (b : ratCoh X q)
    (ha : pull m p a = leftPull X p a + rightPull X p a)
    (hb : pull m q b = leftPull X q b + rightPull X q b) :
    slant (rfl : p + q = p + q) x (pull m (p + q) (cup X rfl a b)) =
      (X.singularKronecker ℚ p a x : ℚ) • b := by
  let P := X ⊗ X
  let h : p + q = p + q := rfl
  let h' : q + p = p + q := Nat.add_comm q p
  have hLL : slant h x (cup P h (leftPull X p a) (leftPull X q b)) = 0 := by
    unfold leftPull
    rw [← cup_natural]
    exact TopCat.singularSlant_singularCohomologyMap_fst_eq_zero Rat X X (λ_ Rat).hom p q (p + q) h
      hq.ne' x (cup X h a b)
  have hRR : slant h x (cup P h (rightPull X p a) (rightPull X q b)) = 0 := by
    unfold rightPull
    rw [← cup_natural]
    exact TopCat.singularSlant_singularCohomologyMap_snd_eq_zero Rat X X (λ_ Rat).hom p q (p + q) h
      hp.ne' x (cup X h a b)
  have hSwap : cup P h (rightPull X p a) (leftPull X q b) =
      ((-1 : ℤ) ^ (q * p)) • cup P h' (leftPull X q b) (rightPull X p a) :=
    P.singularCup_gradedComm_tensorUnit ℚ (μ := (λ_ Rat).hom)
      (by simp [MonoidalCategory.unitors_inv_equal]) h' (leftPull X q b) (rightPull X p a)
  have hRL : slant h x (cup P h (rightPull X p a) (leftPull X q b)) = 0 := by
    rw [hSwap, map_zsmul, slant_crossCup_of_ne h h' hpq, zsmul_zero]
  dsimp only [P, h] at hLL hRR hRL
  rw [cup_natural, ha, hb]
  simp only [map_add, LinearMap.add_apply, hLL, hRR, hRL, slant_crossCup, zero_add, add_zero]

private theorem pull_composite {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (j : ℕ)
    (a : ratCoh Z j) : pull f j (pull g j a) = pull (f ≫ g) j a :=
  (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp
    (R := Rat) (M := Rat) (k := ℚ) f g j) a).symm

/-- If pullback along a multiplicative map is onto in degree `p + q`, then it
is onto in degree `q` whenever the source has a nonzero primitive class in
degree `p` and every degree-`q` class of the source is primitive. -/
theorem surjective_pull_of_surjective_pull_add_of_primitive {X Y : TopCat.{0}}
    (mX : X ⊗ X ⟶ X) (mY : Y ⊗ Y ⟶ Y) (f : X ⟶ Y) (hf : (f ⊗ₘ f) ≫ mY = mX ≫ f)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (a : ratCoh X p) (ha : a ≠ 0)
    (hpa : pull mX p a = leftPull X p a + rightPull X p a)
    (hpb : ∀ b : ratCoh X q, pull mX q b = leftPull X q b + rightPull X q b)
    (hs : Function.Surjective (pull f (p + q))) : Function.Surjective (pull f q) := by
  obtain ⟨x, hx⟩ : ∃ x : fieldHomology ℚ X p, X.singularKronecker ℚ p a x ≠ 0 := by
    by_contra! h
    have he : X.singularCohomologyDualEquiv p a = 0 := by
      ext x
      simpa only [TopCat.singularCohomologyDualEquiv_apply, LinearMap.zero_apply] using h x
    exact ha ((X.singularCohomologyDualEquiv p).injective (he.trans (map_zero _).symm))
  intro b
  obtain ⟨c, hc⟩ := hs (cup X (rfl : p + q = p + q) a b)
  let x' : fieldHomology ℚ Y p := ((singularHomologyFunctor (ModuleCat.{0} ℚ) p).obj Rat).map f x
  let d := slant (rfl : p + q = p + q) x' (pull mY (p + q) c)
  have hNat : slant (rfl : p + q = p + q) x (pull (f ⊗ₘ f) (p + q) (pull mY (p + q) c)) = pull f q d :=
    TopCat.singularSlant_naturality Rat f f (λ_ Rat).hom p q (p + q) rfl x (pull mY (p + q) c)
  rw [pull_composite, hf, ← pull_composite, hc, slant_pull_mul_cup mX hp hq hpq x a b hpa (hpb b)] at hNat
  let r : ℚ := X.singularKronecker ℚ p a x
  have hr : r ≠ 0 := hx
  change r • b = pull f q d at hNat
  refine ⟨r⁻¹ • d, ?_⟩
  rw [map_smul, ← hNat, smul_smul, inv_mul_cancel₀ hr, one_smul]

end MetricReconstruction
