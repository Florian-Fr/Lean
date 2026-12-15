module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Character sums of quadratic functions over `ZMod 2`

The sign character `t ↦ (-1)^t` of `ZMod 2` sums to zero along a nonzero linear functional on a
finite `ZMod 2`-vector space. If `P` is a function whose polarization `P (x + z) - P x - P z` is
a bilinear form `β` with trivial radical, the square of `∑ₓ (-1)^{P x}` is the number of points.
This is the character-sum evaluation in the Cameron–Seidel construction of real mutually
unbiased bases, used in Section 3 of Bukh–Cox, arXiv:1803.02949. Every alternating bilinear form
over `ZMod 2` is the polarization of such a function, built from a basis.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace TopComb.OddMaps.BukhCox

/-- The sign character `t ↦ (-1)^t` of `ZMod 2`. -/
def sgn2 (t : ZMod 2) : ℝ := if t = 0 then 1 else -1

theorem sgn2_zero : sgn2 0 = 1 := by simp [sgn2]

theorem sgn2_one : sgn2 1 = -1 := by simp [sgn2]

theorem zmod_two_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by
  fin_cases t
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem sgn2_add (s t : ZMod 2) : sgn2 (s + t) = sgn2 s * sgn2 t := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod_two_cases s with rfl | rfl <;> rcases zmod_two_cases t with rfl | rfl <;>
    simp [sgn2, h11, h10]

theorem sgn2_mul_self (t : ZMod 2) : sgn2 t * sgn2 t = 1 := by
  rw [← sgn2_add, ZModModule.add_self, sgn2_zero]

theorem abs_sgn2 (t : ZMod 2) : |sgn2 t| = 1 := by
  unfold sgn2; split_ifs <;> simp

theorem zmod_two_eq_one_of_ne_zero {t : ZMod 2} (ht : t ≠ 0) : t = 1 :=
  (zmod_two_cases t).resolve_left ht

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

/-- The sign character sums to zero along a nonzero linear functional. -/
theorem sum_sgn2_linear (f : V →ₗ[ZMod 2] ZMod 2) (hf : f ≠ 0) : ∑ x, sgn2 (f x) = 0 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, f x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (LinearMap.ext h)
  have hS : ∑ x, sgn2 (f x) = ∑ x, sgn2 (f (x + x₀)) :=
    (Fintype.sum_equiv (Equiv.addRight x₀) (fun x => sgn2 (f (x + x₀))) (fun x => sgn2 (f x))
      fun _ => rfl).symm
  simp only [map_add, zmod_two_eq_one_of_ne_zero hx₀, sgn2_add, sgn2_one, mul_neg_one,
    Finset.sum_neg_distrib] at hS
  linarith

/-- **Quadratic character sums** (Section 3 / Theorem 21 of arXiv:1803.02949). If the polarization
of `P` is a bilinear form `β` with trivial radical, then `(∑ₓ (-1)^{P x})² = |V|`. -/
theorem sum_sgn2_sq (P : V → ZMod 2) (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2)
    (hP : ∀ x z, P (x + z) = P x + P z + β x z) (hβ : ∀ z, z ≠ 0 → ∃ x, β x z ≠ 0) :
    (∑ x, sgn2 (P x)) ^ 2 = Fintype.card V := by
  classical
  have hP0 : P 0 = 0 := by
    have h := hP 0 0
    simp only [add_zero, map_zero] at h
    rw [ZModModule.add_self] at h
    exact h
  have hinner : ∀ z : V, ∑ x, sgn2 (β x z) = if z = 0 then (Fintype.card V : ℝ) else 0 := by
    intro z
    split_ifs with hz
    · simp [hz, sgn2_zero]
    · obtain ⟨x, hx⟩ := hβ z hz
      have hne : β.flip z ≠ 0 := fun h => hx (by simpa using LinearMap.congr_fun h x)
      simpa using sum_sgn2_linear (β.flip z) hne
  calc (∑ x, sgn2 (P x)) ^ 2 = ∑ x, ∑ y, sgn2 (P x) * sgn2 (P y) := by
        rw [sq, Finset.sum_mul_sum]
    _ = ∑ x, ∑ z, sgn2 (P z) * sgn2 (β x z) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Fintype.sum_equiv (Equiv.addLeft x) (fun z => sgn2 (P x) * sgn2 (P (x + z)))
          (fun y => sgn2 (P x) * sgn2 (P y)) fun _ => rfl]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [hP x z, ← sgn2_add]
        congr 1
        rw [← add_assoc, ← add_assoc, ZModModule.add_self, zero_add]
    _ = ∑ z, sgn2 (P z) * ∑ x, sgn2 (β x z) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    _ = Fintype.card V := by
        simp only [hinner, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          hP0, sgn2_zero, one_mul]

/-- The absolute value of a quadratic character sum is `√|V|`. -/
theorem abs_sum_sgn2 (P : V → ZMod 2) (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2)
    (hP : ∀ x z, P (x + z) = P x + P z + β x z) (hβ : ∀ z, z ≠ 0 → ∃ x, β x z ≠ 0) :
    |∑ x, sgn2 (P x)| = Real.sqrt (Fintype.card V) := by
  rw [← sum_sgn2_sq P β hP hβ, Real.sqrt_sq_eq_abs]

omit [Fintype V] in
/-- An alternating bilinear form over `ZMod 2` is symmetric. -/
theorem bilin_symm_of_alt (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hB : ∀ x, B x x = 0)
    (x y : V) : B x y = B y x := by
  have h := hB (x + y)
  simp only [map_add, LinearMap.add_apply, hB x, hB y, zero_add, add_zero] at h
  rw [← sub_eq_zero, sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm, h]

/-- **Quadratic refinements.** Every alternating bilinear form over `ZMod 2` on a finite space is
the polarization of a function `Q`: `Q (x + y) = Q x + Q y + B x y`. -/
theorem exists_quadratic_refinement (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2)
    (hB : ∀ x, B x x = 0) : ∃ Q : V → ZMod 2, ∀ x y, Q (x + y) = Q x + Q y + B x y := by
  let b := Module.finBasis (ZMod 2) V
  let c : V → _ := fun v i => b.repr v i
  have hexp : ∀ x y, B x y = ∑ i, ∑ j, c x i * c y j * B (b i) (b j) := by
    intro x y
    rw [← LinearMap.sum_repr_mul_repr_mul b b x y, Finsupp.sum_fintype _ _ (by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype _ _ (by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_eq_mul, c]
    ring
  refine ⟨fun v => ∑ i, ∑ j, if i < j then c v i * c v j * B (b i) (b j) else 0, ?_⟩
  intro x y
  have hc : ∀ i, c (x + y) i = c x i + c y i := fun i => by simp [c]
  have hsplit : ∀ i j, c x i * c y j * B (b i) (b j) =
      (if i < j then c x i * c y j * B (b i) (b j) else 0) +
        (if j < i then c x i * c y j * B (b i) (b j) else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · simp [hB]
    · simp [h, h.not_gt]
  have hswap : ∑ i, ∑ j, (if j < i then c x i * c y j * B (b i) (b j) else 0) =
      ∑ i, ∑ j, (if i < j then c y i * c x j * B (b i) (b j) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [bilin_symm_of_alt B hB (b j) (b i)]; ring
    · rfl
  rw [hexp x y, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j]
  simp only [Finset.sum_add_distrib]
  rw [hswap]
  simp only [hc]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

end TopComb.OddMaps.BukhCox
