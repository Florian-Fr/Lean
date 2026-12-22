module

public import GHSpheres.KatzTetra

@[expose] public section

/-!
# An upper bound on the inner products in a tetrahedron about the origin

For Remark 5.7 of arXiv:2301.00246, a bound on the diameter of a tetrahedron containing
zero also separates its vertices. Test a positive dependence against the sum of two
vertices and against the sum of the other two. At the threshold `q = 1 / √5` the identity
`(1 + q) (1 - q) = 4 q²` yields the separation bound.
-/

noncomputable section
namespace GHSpheres.Katz

open Finset
open scoped RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 3)

private theorem pair_bound {x y z t : E} {a b c d q : ℝ}
    (ux : ‖x‖ = 1) (uy : ‖y‖ = 1) (hxz : -q < ⟪x, z⟫) (hyz : -q < ⟪y, z⟫)
    (hxt : -q < ⟪x, t⟫) (hyt : -q < ⟪y, t⟫) (hc : 0 < c) (hd : 0 < d)
    (h : a • x + (b • y + (c • z + d • t)) = 0) :
    (1 + ⟪x, y⟫) * (a + b) < 2 * q * (c + d) := by
  have hs := congrArg (fun u : E => ⟪x + y, u⟫) h
  simp only [inner_add_right, real_inner_smul_right, inner_add_left, inner_zero_right,
    real_inner_self_eq_norm_sq, ux, uy, one_pow, real_inner_comm x y] at hs
  linarith only [hs, mul_lt_mul_of_pos_left (add_lt_add hxz hyz) hc,
    mul_lt_mul_of_pos_left (add_lt_add hxt hyt) hd]

private theorem compare_pairs {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (hs : q ^ 2 = 1 / 5) (h : (1 + q) * a < 2 * q * b)
    (g : (1 - q) * b < 2 * q * a) : False := by
  have hq' : 0 < 1 - q := by nlinarith
  linarith only [mul_lt_mul_of_pos_left h hq',
    mul_lt_mul_of_pos_left g (mul_pos two_pos hq), congrArg (fun w => w * a) hs]

/-- Every pair of distinct vertices of a tetrahedron containing zero makes an angle
strictly between `arccos (1 / √5)` and `arccos (-1 / √5)` if the diameter is below the
latter angle. -/
theorem tetra_abs {A : Finset E} (hu : ∀ x ∈ A, ‖x‖ = 1)
    (hp : ∀ x ∈ A, ∀ y ∈ A, -(1 / Real.sqrt 5) < ⟪x, y⟫)
    (hz : (0 : E) ∈ convexHull ℝ (A : Set E)) (hc : A.card = 4)
    (x : E) (hx : x ∈ A) (y : E) (hy : y ∈ A) (hne : x ≠ y) :
    |⟪x, y⟫| < 1 / Real.sqrt 5 := by
  classical
  let q : ℝ := 1 / Real.sqrt 5
  have hq : 0 < q := by unfold q; positivity
  have hs : q ^ 2 = 1 / 5 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hlt : -1 / 2 < -q := by nlinarith
  obtain ⟨w, hw, -, he⟩ := tetra_weights hu
    (fun a ha b hb => hlt.trans (hp a ha b hb)) hz hc
  have hy' : y ∈ A.erase x := mem_erase.mpr ⟨hne.symm, hy⟩
  have hcard : ((A.erase x).erase y).card = 2 := by
    rw [card_erase_of_mem hy', card_erase_of_mem hx, hc]
  obtain ⟨z, t, hzt, hpair⟩ := card_eq_two.mp hcard
  have hsub : ({z, t} : Finset E) ⊆ A :=
    hpair ▸ (erase_subset y (A.erase x)).trans (erase_subset x A)
  have hzm := hsub (mem_insert_self z {t})
  have htm := hsub (mem_insert_of_mem (mem_singleton_self t))
  rw [← add_sum_erase _ _ hx, ← add_sum_erase _ _ hy', hpair, sum_pair hzt] at he
  have h₁ := pair_bound (hu x hx) (hu y hy) (hp x hx z hzm) (hp y hy z hzm)
    (hp x hx t htm) (hp y hy t htm) (hw z hzm) (hw t htm) he
  have h₂ := pair_bound (hu z hzm) (hu t htm) (hp z hzm x hx) (hp t htm x hx)
    (hp z hzm y hy) (hp t htm y hy) (hw x hx) (hw y hy)
    (a := w z) (b := w t) (by rw [← he]; abel)
  refine abs_lt.mpr ⟨hp x hx y hy, ?_⟩
  by_contra! h
  have ha := add_pos (hw x hx) (hw y hy)
  have hb := add_pos (hw z hzm) (hw t htm)
  exact compare_pairs ha hb hq hs
    ((mul_le_mul_of_nonneg_right (add_le_add_right h 1) ha.le).trans_lt h₁)
    ((mul_le_mul_of_nonneg_right (add_le_add_right (hp z hzm t htm).le 1) hb.le).trans_lt h₂)

end GHSpheres.Katz
