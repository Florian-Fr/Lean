module

public import TopologicalFLM.RealGrassmannPower
public import TopologicalFLM.GrassmannHeight
public import TopologicalFLM.FlagCoefficientPowers

/-! The real Grassmannian vertex inequalities in unrestricted rank and
corank. A complex flag test supplies the quadratic range of the degree-four
power. The orientation cover handles the small ranks. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry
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

private theorem area_le (a b : ℕ) (ha : 64≤a) (hb : 64≤b) : a*b ≤ 9*((a/2)*(b/4)) := by
  have h := Nat.mul_le_mul (show a≤2*(a/2)+1 by omega) (show b≤4*(b/4)+3 by omega)
  apply h.trans
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 16≤a/2 by omega)
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show 16≤b/4 by omega)
  rw [hr,hs]
  nlinarith [Nat.zero_le (r*s)]

/-- Both inequalities of the paper for finite simplicial homotopy models
of every ordinary real Grassmannian, with the original constant. -/
theorem real_grassmannian_vertices_verified {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (k n : ℕ) (hk : k≤n) (e : HomotopyEquiv K.Realization (RGr k n)) :
    Scaled (9/4*constant 4) (k*(n-k)) (Fintype.card V) := by
  by_cases small : min k (n-k)<64
  · exact real_grassmannian_bounded_rank K k n hk (by omega) e
  have : Nonempty (RGr k n) := finiteGrassmannian.nonempty_iff_le.mpr hk
  have h := power_bound K e (by decide : 0<4) (real_grassmannian_degree_four_powers ℚ k n hk)
  have hc := constant_pos 4
  apply rescale h (by positivity)
  have bound := area_le k (n-k) (by omega) (by omega)
  have H := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr bound) hc.le
  push_cast at H ⊢
  linarith

end TopologicalFLM.Geometry
