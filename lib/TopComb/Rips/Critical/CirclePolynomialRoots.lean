module

public import TopComb.Rips.Critical.CircleMoments
public import TopComb.Rips.Critical.CirclePacking
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots

/-! # Roots of a homogeneous binary form on a semicircle

On the nonvertical lines the homogeneous binary form is determined by the
ordinary polynomial obtained by setting the first coordinate to one. A root
on the vertical line forces the top coefficient of that polynomial to vanish.
-/

@[expose] public section

noncomputable section
namespace TopComb.Rips

open TopComb Real Polynomial
open TopComb.Rips (circlePoint)
local notation "V" n:arg => EuclideanSpace ℝ (Fin n)

private def slopePolynomial {d : ℕ} (L : V (d+1) →ₗ[ℝ] ℝ) : ℝ[X] :=
  ofFn (d+1) (fun i => L (EuclideanSpace.basisFun (Fin (d+1)) ℝ i))

private theorem slopePolynomial_ne_zero {d : ℕ} {L : V (d+1) →ₗ[ℝ] ℝ} (hL : L ≠ 0) :
    slopePolynomial L ≠ 0 := by
  intro h
  apply hL
  refine LinearMap.ext fun z => ?_
  have coeff (i : Fin (d+1)) : L (EuclideanSpace.basisFun (Fin (d+1)) ℝ i) = 0 := by
    have hh := congrArg (fun p : ℝ[X] => p.coeff i.val) h
    simpa [slopePolynomial,ofFn_coeff_eq_val_of_lt _ i.isLt] using hh
  calc
    L z = L (∑ i, (z i) • EuclideanSpace.basisFun (Fin (d+1)) ℝ i) :=
      congrArg L ((EuclideanSpace.basisFun (Fin (d+1)) ℝ).sum_repr z).symm
    _ = _ := by simp only [map_sum,map_smul,coeff,smul_zero,Finset.sum_const_zero,LinearMap.zero_apply]

private theorem eval_one_slope {d : ℕ} (L : V (d+1) →ₗ[ℝ] ℝ) (t : ℝ) :
    L (circleMoment d !₂[1,t]) = (slopePolynomial L).eval t := by
  rw [slopePolynomial,ofFn_eq_sum_monomial,Polynomial.eval_finsetSum]
  nth_rw 1 [← (EuclideanSpace.basisFun (Fin (d+1)) ℝ).sum_repr (circleMoment d !₂[1,t])]
  simp [circleMoment,mul_comm]

private theorem eval_slope {d : ℕ} (L : V (d+1) →ₗ[ℝ] ℝ) (x : V 2) (hx : x 0 ≠ 0) :
    L (circleMoment d x) = x 0 ^ d * (slopePolynomial L).eval (x 1 / x 0) := by
  have eqn : x = x 0 • !₂[1,x 1/x 0] := by
    ext i
    fin_cases i <;> simp [hx, div_eq_inv_mul]
  conv_lhs => rw [eqn,circleMoment_smul,map_smul,eval_one_slope]
  rfl

private theorem verticalMoment (d : ℕ) :
    circleMoment d !₂[0,1] = EuclideanSpace.basisFun (Fin (d+1)) ℝ (Fin.last d) := by
  ext i
  by_cases he : i = Fin.last d
  · subst i
    simp [circleMoment,EuclideanSpace.basisFun_apply]
  · have hn : d-i.val ≠ 0 := fun h => he (Fin.ext (by change i.val = d; omega))
    simp [circleMoment,EuclideanSpace.basisFun_apply,he,hn]

/-- A nonzero linear functional on all homogeneous moment coordinates is
nonzero on a unit vector. This includes the constant forms of degree zero. -/
theorem exists_nonzero_circleMoment {d : ℕ} (L : V (d+1) →ₗ[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ x : Rips.S 1, L (circleMoment d x.val) ≠ 0 := by
  have hP := slopePolynomial_ne_zero hL
  obtain ⟨t,ht⟩ : ∃ t : ℝ, (slopePolynomial L).eval t ≠ 0 := by
    by_contra! h
    exact hP (Polynomial.funext (by simpa using h))
  let z : V 2 := !₂[1,t]
  have hz : z ≠ 0 := fun e => by simpa [z] using congrArg (fun q : V 2 => q 0) e
  refine ⟨⟨NormedSpace.normalize z,mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hz)⟩,?_⟩
  change L (circleMoment d (‖z‖⁻¹ • z)) ≠ 0
  rw [circleMoment_smul,map_smul,smul_eq_mul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr hz))) ((eval_one_slope L t).symm ▸ ht)

/-- A binary form of degree `d`, nonzero somewhere on the circle, has at most
`d` distinct zeros in an open semicircle. -/
theorem card_circle_poly_roots {d : ℕ} {L : V (d+1) →ₗ[ℝ] ℝ} {a : ℝ}
    (C : Finset ℝ) (inside : ∀ t ∈ C, t ∈ Set.Ioo a (a+π))
    (zeros : ∀ t ∈ C, L (circleMoment d (circlePoint t).val) = 0)
    (nonzero : ∃ x : Rips.S 1, L (circleMoment d x.val) ≠ 0) : C.card ≤ d := by
  classical
  let P := slopePolynomial L
  obtain ⟨x,hx⟩ := nonzero
  have hP : P ≠ 0 := slopePolynomial_ne_zero (fun e => hx (by simp [e]))
  have deg : P.natDegree ≤ d := Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega : 1 ≤ d+1) _)
  have single {s t : ℝ} (hs : s ∈ C) (ht : t ∈ C) (h : sin s * cos t = cos s * sin t) : s = t := by
    obtain ⟨hs₀,hs₁⟩ := inside s hs
    obtain ⟨ht₀,ht₁⟩ := inside t ht
    apply sub_eq_zero.mp
    exact (sin_eq_zero_iff_of_lt_of_lt (by linarith : -π < s-t) (by linarith : s-t < π)).mp (by rw [sin_sub,h,sub_self])
  have affine (T : Finset ℝ) (hT : T ⊆ C) (nv : ∀ t ∈ T, cos t ≠ 0) : T.card ≤ P.natDegree := by
    let slope (t : ℝ) := sin t / cos t
    have hi : Set.InjOn slope T := by
      intro s hs t ht he
      apply single (hT hs) (hT ht)
      exact ((div_eq_div_iff (nv s hs) (nv t ht)).mp he).trans (mul_comm _ _)
    rw [← Finset.card_image_iff.mpr hi]
    apply Polynomial.card_le_degree_of_subset_roots
    intro z hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    apply (Polynomial.mem_roots hP).mpr
    have hh := zeros t (hT ht)
    rw [eval_slope L (circlePoint t).val (nv t ht)] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero d (nv t ht))
  by_cases hvertical : ∃ t ∈ C, cos t = 0
  · obtain ⟨t,ht,htv⟩ := hvertical
    have hs : sin t ≠ 0 := fun h => by simpa [h,htv] using cos_sq_add_sin_sq t
    have v : (circlePoint t).val = sin t • !₂[0,1] := by
      ext i
      fin_cases i <;> simp [circlePoint,htv]
    have htop := zeros t ht
    rw [v,circleMoment_smul,verticalMoment,map_smul,smul_eq_mul] at htop
    have hcoeff : P.coeff d = 0 := (ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_self d)).trans
      ((mul_eq_zero.mp htop).resolve_left (pow_ne_zero _ hs))
    have hlt : P.natDegree < d := lt_of_le_of_ne deg fun e =>
      hP (Polynomial.leadingCoeff_eq_zero.mp (by rwa [← Polynomial.coeff_natDegree,e]))
    have card := affine (C.erase t) (Finset.erase_subset _ _) (by
      intro s hss he
      exact (Finset.ne_of_mem_erase hss) (single (Finset.mem_of_mem_erase hss) ht (by rw [he,htv]; ring)))
    rw [Finset.card_erase_of_mem ht] at card
    omega
  · push Not at hvertical
    exact (affine C Finset.Subset.rfl hvertical).trans deg

end TopComb.Rips
