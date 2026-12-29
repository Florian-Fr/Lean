module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Linear functionals below a sum of absolute values

Let `a j`, `j ∈ κ`, be finitely many linear functionals on a finite-dimensional real vector space.
`TopComb.exists_abs_lt_one_eq_sum`: **a linear functional `φ` with `φ x < ∑ j, |a j x|` for all
`x ≠ 0` is a combination `∑ j, g j • a j` with coefficients `|g j| < 1`.** The converse is
`TopComb.sum_smul_apply_lt_sum_abs`, for functionals `a j` without a common zero `x ≠ 0`.

The combinations with coefficients in the open cube form an open convex set in the dual space. If
`φ` is not in this set, then the separating hyperplane is given by a vector `x ≠ 0` with
`∑ j, |a j x| ≤ φ x`.
-/

@[expose] public section

open Module Set

namespace TopComb

variable {κ X : Type*} [Fintype κ] [NormedAddCommGroup X] [NormedSpace ℝ X] {a : κ → Dual ℝ X}

/-- A combination of functionals with coefficients of absolute value less than one is less than the
sum of the absolute values, at the points where some functional is not zero. -/
theorem sum_smul_apply_lt_sum_abs {g : κ → ℝ} (hg : ∀ j, |g j| < 1) {x : X}
    (hx : ∃ j, a j x ≠ 0) : (∑ j, g j • a j) x < ∑ j, |a j x| := by
  rw [LinearMap.sum_apply]
  have h : ∀ j, (g j • a j) x ≤ |g j| * |a j x| := fun j => by
    rw [LinearMap.smul_apply, smul_eq_mul, ← abs_mul]
    exact le_abs_self _
  obtain ⟨i, hi⟩ := hx
  exact Finset.sum_lt_sum (fun j _ => (h j).trans
    (mul_le_of_le_one_left (abs_nonneg _) (hg j).le)) ⟨i, Finset.mem_univ i, (h i).trans_lt
      (mul_lt_of_lt_one_left (abs_pos.2 hi) (hg i))⟩

variable [FiniteDimensional ℝ X]

/-- **Linear functionals below a sum of absolute values.** If `φ x < ∑ j, |a j x|` for all `x ≠ 0`,
then `φ = ∑ j, g j • a j` for some coefficients with `|g j| < 1`. -/
theorem exists_abs_lt_one_eq_sum {φ : Dual ℝ X} (h : ∀ x, x ≠ 0 → φ x < ∑ j, |a j x|) :
    ∃ g : κ → ℝ, (∀ j, |g j| < 1) ∧ φ = ∑ j, g j • a j := by
  classical
  let e : Dual ℝ X ≃ₗ[ℝ] StrongDual ℝ X := LinearMap.toContinuousLinearMap
  let A : (κ → ℝ) →ₗ[ℝ] StrongDual ℝ X := e.toLinearMap ∘ₗ Fintype.linearCombination ℝ a
  have hA : ∀ g, A g = e (∑ j, g j • a j) := fun g => by
    simp [A, Fintype.linearCombination_apply]
  -- a functional on the dual space is the evaluation at a vector
  have heval : ∀ F : Dual ℝ (StrongDual ℝ X), ∃ x : X, ∀ ψ : Dual ℝ X, F (e ψ) = ψ x := fun F =>
    ⟨(evalEquiv ℝ X).symm (F ∘ₗ e.toLinearMap), fun ψ => by
      rw [apply_evalEquiv_symm_apply]; rfl⟩
  have hsurj : Function.Surjective A := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨F, hF0, hF⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    obtain ⟨x, hx⟩ := heval F
    have hx0 : x ≠ 0 := by
      rintro rfl
      refine hF0 (LinearMap.ext fun ψ => ?_)
      rw [← e.apply_symm_apply ψ, hx, map_zero, LinearMap.zero_apply]
    have hax : ∀ j, a j x = 0 := fun j => by
      have h1 : A (Pi.single j 1) = e (a j) := by
        rw [hA, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
        simp
      rw [← hx, ← h1]
      exact hF (LinearMap.mem_range_self A _)
    have h1 := h x hx0
    have h2 := h (-x) (neg_ne_zero.2 hx0)
    simp only [map_neg, hax, neg_zero, abs_zero, Finset.sum_const_zero] at h1 h2
    linarith
  let Q : Set (κ → ℝ) := univ.pi fun _ => Ioo (-1) 1
  have hQ : ∀ {g}, g ∈ Q ↔ ∀ j, |g j| < 1 := by simp [Q, abs_lt]
  have hopen : IsOpen (A '' Q) := A.isOpenMap_of_finiteDimensional hsurj _
    (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo)
  have hconv : Convex ℝ (A '' Q) := (convex_pi fun _ _ => convex_Ioo _ _).linear_image A
  suffices hφ : e φ ∈ A '' Q by
    obtain ⟨g, hg, hgφ⟩ := hφ
    exact ⟨g, hQ.1 hg, e.injective (by rw [← hgφ, hA])⟩
  by_contra hφ
  obtain ⟨F, hF⟩ := geometric_hahn_banach_open_point hconv hopen hφ
  obtain ⟨x, hx⟩ := heval F.toLinearMap
  have hx' : ∀ ψ : Dual ℝ X, F (e ψ) = ψ x := hx
  have hφx : 0 < φ x := by
    have := hF (A 0) ⟨0, hQ.2 (by simp), rfl⟩
    rwa [map_zero, map_zero, hx'] at this
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hφx
  have hle : ∀ t ∈ Ioo (0 : ℝ) 1, t * ∑ j, |a j x| ≤ φ x := by
    intro t ht
    have h1 := hF (A fun j => t * (SignType.sign (a j x) : ℝ)) ⟨_, hQ.2 fun j => ?_, rfl⟩
    · rw [hA, hx', hx', LinearMap.sum_apply] at h1
      refine le_of_eq_of_le ?_ h1.le
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.smul_apply, smul_eq_mul, mul_assoc, sign_mul_self]
    · rw [abs_mul, abs_of_pos ht.1]
      refine (mul_le_of_le_one_right ht.1.le ?_).trans_lt ht.2
      rcases lt_trichotomy (a j x) 0 with h | h | h <;> simp [h]
  have hlim : 1 * ∑ j, |a j x| ≤ φ x := by
    refine le_of_tendsto ((continuous_id.mul continuous_const).continuousWithinAt
      (s := Iio (1 : ℝ)) (x := 1)) ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht using hle t ht
  rw [one_mul] at hlim
  exact absurd (h x hx0) (not_lt.2 hlim)

end TopComb
