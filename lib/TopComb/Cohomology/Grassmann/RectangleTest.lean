module

public import TopComb.Cohomology.Grassmann.Alternants
public import TopComb.Cohomology.Grassmann.PowerSum

public section

/-!
# The rectangular coefficient, integrally

Extract the rectangular coefficient integrally. Evaluating at nilpotent
commuting elements and multiplying by a complementary staircase leaves
exactly one monomial.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/GrassmannRectangleTest.lean`.
-/

noncomputable section
namespace TopComb.Geometry.Borel
open Finset MvPolynomial TauCeti

private abbrev weight (a b : ℕ) : Fin b →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin b => b-1-i.val+a

private def polynomial (e a b : ℕ) (R : Type*) [CommRing R] : MvPolynomial (Fin b) R :=
  (∑ i, X i ^ e) ^ (a*b) * alternant (Fin b) R (fun i => b-1-i)

private theorem coeff_ne (e a b : ℕ) (he : 0<e) : (polynomial e a b ℤ).coeff (weight (e*a) b) ≠ 0 := by
  let h := Int.castRingHom ℚ
  have emap : map h (polynomial e a b ℤ) = polynomial e a b ℚ := by
    simp only [polynomial, map_mul, map_pow, map_sum, map_X, alternant_def, RingHom.map_det]
    congr 2
    ext i j
    simp
  have q := (power_sum_rectangle_coeff_pos e a b he).ne'
  rw [psum] at q
  intro hz
  apply q
  change (polynomial e a b ℚ).coeff (weight (e*a) b) = 0
  rw [←emap,coeff_map,hz,map_zero]

private theorem homogeneous (e a b : ℕ) :
    (polynomial e a b ℤ).IsHomogeneous (∑ i : Fin b, (weight (e*a) b) i) := by
  have h := (IsHomogeneous.sum (univ : Finset (Fin b)) _ (1*e) (fun i _ => (isHomogeneous_X ℤ i).pow e)).pow (a*b)
  have hh := h.mul (isHomogeneous_alternant (R := ℤ) (fun i : Fin b => b-1-i.val))
  simpa [polynomial,weight,sum_add_distrib,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,add_comm] using hh

/-- For nilpotent elements of order at most `a+b`, the rectangular
Grassmannian power times the two staircases is a nonzero integer
multiple of the product of the top individual powers. -/
theorem power_sum_rectangle_evaluation {A : Type*} [CommRing A] (e a b : ℕ) (he : 0<e) (v : Fin b → A)
    (hn : ∀ i, v i ^ (e*a+b) = 0) :
    ∃ c : ℤ, c ≠ 0 ∧
      (∏ i : Fin b, ∏ j ∈ Ioi i, (v j - v i)) * (∏ i, v i ^ i.val) *
        (∑ i, v i ^ e) ^ (a*b) = c • ∏ i, v i ^ (e*a+b-1) := by
  classical
  let f := polynomial e a b ℤ
  let β := weight (e*a) b
  let u := (Equiv.Perm.sign (Fin.revPerm (n := b)) : ℤ)
  have hu : u*u = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := b))) with h | h <;> simp [u,h]
  have hvand : (aeval v : MvPolynomial (Fin b) ℤ →ₐ[ℤ] A)
      (alternant (Fin b) ℤ (fun i => b-1-i.val)) =
        u • ∏ i : Fin b, ∏ j ∈ Ioi i, (v j-v i) := by
    have he : (fun i : Fin b => b-1-i.val) = Fin.val ∘ Fin.revPerm := by
      funext i
      change b-1-i.val=b-(i.val+1)
      omega
    rw [he]
    rw [alternant_comp_perm, Units.smul_def, map_zsmul, alternant_fin_val_eq_vandermonde]
    simp [u]
  have htotal (s : Fin b →₀ ℕ) (hs : s ∈ f.support) : ∑ i, s i = ∑ i, β i := by
    rw [(homogeneous e a b).degree_eq_sum_deg_support hs]
    exact Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun i hi =>
      Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hi).2) (fun _ _ => rfl) |>.symm
  have hβ (i : Fin b) : β i + i.val = e*a+b-1 := by
    change b-1-i.val+e*a+i.val=e*a+b-1
    have := i.isLt
    omega
  have ev : aeval v f * (∏ i, v i ^ i.val) = f.coeff β • ∏ i, v i ^ (e*a+b-1) := by
    change f.eval₂ (Int.castRingHom A) v * _ = _
    rw [eval₂_eq', Finset.sum_mul, Finset.sum_eq_single β]
    · rw [mul_assoc, ←prod_mul_distrib, zsmul_eq_mul]
      simp only [←pow_add,hβ,Int.coe_castRingHom]
    · intro s hs he
      obtain ⟨i,hi⟩ : ∃ i, β i < s i := by
        by_contra! h
        have eq (i : Fin b) : s i = β i := by
          by_contra hn'
          exact (Finset.sum_lt_sum (fun j _ => h j) ⟨i,mem_univ _,lt_of_le_of_ne (h i) hn'⟩).ne (htotal s hs)
        exact he (Finsupp.ext eq)
      rw [mul_assoc, ←prod_mul_distrib, Finset.prod_eq_zero (mem_univ i), mul_zero]
      rw [←pow_add]
      exact pow_eq_zero_of_le (by have := hβ i; have := i.isLt; omega) (hn i)
    · exact fun h => False.elim (h (mem_support_iff.mpr (coeff_ne e a b he)))
  have evf : aeval v f = (∑ i, v i ^ e)^(a*b) * (u • ∏ i, ∏ j ∈ Ioi i, (v j-v i)) := by
    simp only [f,polynomial,map_mul,map_pow,map_sum,aeval_X,hvand]
  refine ⟨u*f.coeff β,mul_ne_zero (fun h => by simp [h] at hu) (coeff_ne e a b he),?_⟩
  have eu := congrArg (fun z : A => u • z) ev
  rw [evf] at eu
  simp only [zsmul_eq_mul, Int.cast_mul] at eu ⊢
  have hu' : (u : A)*(u : A) = 1 := by simpa only [map_mul,map_one,Int.coe_castRingHom] using congrArg (Int.castRingHom A) hu
  calc
    _ = (u : A)*((∑ i, v i ^ e)^(a*b)*((u:A)*(∏ i, ∏ j ∈ Ioi i, (v j-v i)))*(∏ i, v i ^ i.val)) := by
      linear_combination -((∑ i, v i ^ e)^(a*b)*(∏ i, ∏ j ∈ Ioi i, (v j-v i))*(∏ i, v i ^ i.val)) * hu'
    _ = _ := by rw [eu]; ring

/-- The degree-one power sum gives the usual rectangular top power. -/
theorem rectangle_evaluation {A : Type*} [CommRing A] (a b : ℕ) (v : Fin b → A)
    (hn : ∀ i, v i ^ (a+b) = 0) :
    ∃ c : ℤ, c ≠ 0 ∧
      (∏ i : Fin b, ∏ j ∈ Ioi i, (v j-v i)) * (∏ i, v i ^ i.val) *
        (∑ i, v i) ^ (a*b) = c • ∏ i, v i ^ (a+b-1) := by
  simpa only [one_mul,pow_one] using
    power_sum_rectangle_evaluation 1 a b (by decide) v (by simpa only [one_mul] using hn)

end TopComb.Geometry.Borel
