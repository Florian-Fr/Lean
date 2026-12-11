module

public import TopComb.Cohomology.Grassmann.RealPower
public import TopComb.Cohomology.Grassmann.Height
public import TopComb.Cohomology.Integral.CastCoefficients
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Grassmann.Defs
public import TopComb.Cohomology.Grassmann.RealFlagTest
public import TopComb.Cohomology.Integral.CoefficientChange
public import TopComb.Cohomology.Integral.Operators
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Projective.PowerDetection
public import TopComb.Cohomology.Projective.ProductClasses

public section

/-!
# The degree-four power on real Grassmannians

The real Grassmannian vertex inequalities in unrestricted rank and
corank. A complex flag test supplies the quadratic range of the degree-four
power. The orientation cover handles the small ranks.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/RealGrassmannVertices.lean` (general part).
-/

noncomputable section
namespace TopComb.Geometry
open CategoryTheory ContinuousMap TauCeti Postnikov IntegralCup Isotropic

/-- A degree-four integral class on the ordinary real Grassmannian has
a power of infinite order at exponent `⌊k/2⌋ * ⌊(n-k)/4⌋` whenever this
exponent is positive, with detection after injective coefficient changes. -/
theorem real_grassmannian_degree_four_power (k n : ℕ) (hk : k≤n) (hr : 2≤k) (hs : 4≤n-k) :
    ∃ p : IH (RGr k n) 4, ∀ {M : Coeff} (g : integers ⟶ M), Function.Injective g →
      ∀ l : ℤ, l≠0 → changeCoeff g _ (l • powerClass p ((k/2)*((n-k)/4))) ≠ 0 := by
  let r := k/2
  let s := (n-k)/4
  let u := k%2
  let m := 2*s+r
  let t := u+(n-k)%4
  have rk : count u r=k := by dsimp [count,r,u]; omega
  have dim : ambient t m=n := by dsimp [ambient,t,m,u,s,r]; omega
  have h := real_grassmannian_flag_power (m := m) (r := r) (s := s)
    (show u≤t by dsimp [t]; omega) rfl (by dsimp [s]; omega) (by dsimp [r]; omega)
  rw [rk,dim,Nat.mul_comm s r] at h
  exact h

/-- The same degree-four power survives in singular cohomology with any
characteristic-zero coefficient ring. -/
theorem real_grassmannian_degree_four_powers (R : Type) [CommRing R] [CharZero R]
    (k n : ℕ) (hk : k≤n) :
    HasPower (RGr k n) R 4 ((k/2)*((n-k)/4)) := by
  intro j hj
  have hr : 2≤k := by
    by_contra! he
    have h : k/2=0 := by omega
    simp [h] at hj
  have hs : 4≤n-k := by
    by_contra! he
    have h : (n-k)/4=0 := by omega
    simp [h] at hj
  obtain ⟨p,hp⟩ := real_grassmannian_degree_four_power k n hk hr hs
  have h := hp (integralCastCoeff R) (integralCastCoeff_injective R) 1 one_ne_zero
  rw [hj,one_zsmul,powerClass_succ,integralCastCoeff_power] at h
  exact ⟨_,h⟩

/-- An elementary bound used for the degree-four estimates. -/
theorem area_le (a b : ℕ) (ha : 64≤a) (hb : 64≤b) : a*b ≤ 9*((a/2)*(b/4)) := by
  have h := Nat.mul_le_mul (show a≤2*(a/2)+1 by omega) (show b≤4*(b/4)+3 by omega)
  apply h.trans
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 16≤a/2 by omega)
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show 16≤b/4 by omega)
  rw [hr,hs]
  nlinarith [Nat.zero_le (r*s)]

end TopComb.Geometry
