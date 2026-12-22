module

public import GHSpheres.KatzBase
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A separation lemma at a balanced vertex

For Remark 5.7 of arXiv:2301.00246, consider a vertex of a spherical configuration
where the outermost neighbors balance in the tangent plane. If another vertex
were too close to it, its projection would cut off an arc of the circle of
contact directions. The diameter bound keeps the two ends of the complementary
arc from being occupied simultaneously. The remaining directions lie in an
open semicircle and cannot balance.
-/

noncomputable section
namespace GHSpheres.Katz

open Finset
open scoped RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 3)

private theorem ends_incompatible {x y u v M B : ℝ} (hm : 0 < M) (hb : 0 < B)
    (hx : -M < x) (hy : -M < y) (hu : u ≤ -B) (hv : B ≤ v)
    (hx' : x ≤ M) (hy' : y ≤ M) (hd : M ^ 2 - B ^ 2 < x * y + u * v) : False := by
  have h₁ : x * y ≤ M * M := calc
    _ ≤ |x * y| := le_abs_self _
    _ = |x| * |y| := abs_mul _ _
    _ ≤ _ := mul_le_mul (abs_le.mpr ⟨hx.le, hx'⟩) (abs_le.mpr ⟨hy.le, hy'⟩)
      (abs_nonneg _) hm.le
  have h₂ : B * B ≤ -u * v :=
    mul_le_mul (by linarith : B ≤ -u) hv hb.le (by linarith)
  linarith

private theorem above_or_below {x y M B : ℝ} (hx : -M < x) (hx' : x ≤ M)
    (he : x ^ 2 + y ^ 2 = M ^ 2 + B ^ 2) : B ≤ y ∨ y ≤ -B := by
  by_contra! hc
  have hy : y ^ 2 < B ^ 2 := sq_lt_sq' hc.2 hc.1
  nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ M + x by linarith)]

private theorem open_side {x y M B : ℝ} (hm : 0 < M) (hb : 0 < B)
    (hx : -M < x) (he : x ^ 2 + y ^ 2 = M ^ 2 + B ^ 2)
    (hy : x ≤ M → B ≤ y) : 0 < B * x + M * y := by
  rcases le_or_gt x M with h | h
  · linarith only [mul_lt_mul_of_pos_left hx hb, mul_le_mul_of_nonneg_left (hy h) hm.le]
  have h' : -B < y := by
    by_contra! h'
    nlinarith [sq_lt_sq₀ hm.le (hm.trans h).le |>.mpr h]
  linarith only [mul_lt_mul_of_pos_left h' hm, mul_lt_mul_of_pos_left h hb]

/-- The coordinates lie on a circle of squared radius `M² + B²`.
Only one side of the portion with first coordinate at most `M` can be occupied. -/
private theorem open_semicircle {A : Finset E} {a b : E → ℝ} {M B : ℝ}
    (hm : 0 < M) (hb : 0 < B) (ha : ∀ x ∈ A, -M < a x)
    (he : ∀ x ∈ A, a x ^ 2 + b x ^ 2 = M ^ 2 + B ^ 2)
    (hd : ∀ x ∈ A, ∀ y ∈ A, M ^ 2 - B ^ 2 < a x * a y + b x * b y) :
    ∃ s : ℝ, ∀ x ∈ A, 0 < B * a x + s * b x := by
  by_cases h : ∀ x ∈ A, a x ≤ M → B ≤ b x
  · exact ⟨M, fun x hx => open_side hm hb (ha x hx) (he x hx) (h x hx)⟩
  push Not at h
  obtain ⟨x, hx, hax, hbx⟩ := h
  have hn := (above_or_below (ha x hx) hax (he x hx)).resolve_left hbx.not_ge
  refine ⟨-M, ?_⟩
  intro y hy
  rw [neg_mul, ← mul_neg]
  apply open_side hm hb (ha y hy) (by rw [neg_sq, he y hy])
  intro hay
  have hby := (above_or_below (ha y hy) hay (he y hy)).resolve_left fun hh =>
    ends_incompatible hm hb (ha x hx) (ha y hy) hn hh hax hay (hd x hx y hy)
  linarith

private def cross (x y : E) : E := WithLp.toLp 2 (crossProduct x.ofLp y.ofLp)

private theorem inner_eq_dot (x y : E) : ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private theorem inner_cross (x y z w : E) :
    ⟪cross x y, cross z w⟫ = ⟪x, z⟫ * ⟪y, w⟫ - ⟪x, w⟫ * ⟪y, z⟫ := by
  simp only [inner_eq_dot, cross, cross_dot_cross]

private theorem triple_cross (x y z : E) :
    cross (cross x y) z = ⟪x, z⟫ • y - ⟪y, z⟫ • x := by
  rw [inner_eq_dot, inner_eq_dot]
  apply WithLp.ofLp_injective 2
  exact cross_cross_eq_smul_sub_smul _ _ _

private theorem tangent_product {t m : E} (ht : ⟪t, t⟫ = 1) (hm : ⟪m, t⟫ = 0)
    (x y : E) :
    ⟪m, x⟫ * ⟪m, y⟫ + ⟪cross t m, x⟫ * ⟪cross t m, y⟫ =
      ⟪m, m⟫ * (⟪x, y⟫ - ⟪t, x⟫ * ⟪t, y⟫) := by
  have h := inner_cross (cross t m) x (cross t m) y
  rw [triple_cross, triple_cross, inner_cross, real_inner_comm (cross t m) x] at h
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    ht, hm, show ⟪t, m⟫ = 0 from (real_inner_comm _ _).trans hm,
    mul_zero] at h
  linarith only [h]

private theorem separation_constants {q c : ℝ} (hq : 0 < q) (hb : q < cutoff)
    (hqc : q ≤ c) (hc : c < 1) :
    ∃ M B : ℝ, 0 < M ∧ 0 < B ∧ q * (1 - c) < M ∧
      M ^ 2 + B ^ 2 = (1 - c ^ 2) * (1 - q ^ 2) ∧
      M ^ 2 - B ^ 2 < (1 - c ^ 2) * (-q - q ^ 2) := by
  have hs : cutoff ^ 2 = 1 / 5 := by
    rw [cutoff, div_pow, Real.sq_sqrt (by norm_num), one_pow]
  have hq' : 1 - q > 0 := by linarith [cutoff_lt_half]
  have h₁ : 0 < (1 + c) * (1 - q) - 4 * q ^ 2 := by
    have hp := (sq_lt_sq₀ hq.le (hq.trans hb).le).mpr hb
    linarith only [hs, hp, mul_le_mul_of_nonneg_right hqc hq'.le]
  let d := (1 - c ^ 2) * (1 - q ^ 2)
  let l := (1 - c ^ 2) * (-q - q ^ 2)
  have h₂ : (q * (1 - c)) ^ 2 < (d + l) / 2 := by
    unfold d l
    linarith only [mul_pos (sub_pos.mpr hc) h₁]
  obtain ⟨z, hz, hz'⟩ := exists_between h₂
  have hn : 0 < z := (sq_nonneg _).trans_lt hz
  have h₃ : 0 < d - z := by
    have : 0 < 1 - c ^ 2 := by nlinarith
    have : l < 0 := mul_neg_of_pos_of_neg this (by nlinarith)
    linarith
  refine ⟨Real.sqrt z, Real.sqrt (d - z), Real.sqrt_pos.mpr hn, Real.sqrt_pos.mpr h₃,
    Real.lt_sqrt_of_sq_lt hz, ?_, ?_⟩
  · rw [Real.sq_sqrt hn.le, Real.sq_sqrt h₃.le]
    exact add_sub_cancel _ _
  · rw [Real.sq_sqrt hn.le, Real.sq_sqrt h₃.le]
    change z - (d - z) < l
    linarith

private theorem balance_obstruction {A : Finset E} {t : E} {q : ℝ}
    (hz : (-q) • t ∈ convexHull ℝ (A : Set E))
    (n : E) (hn : ⟪n, t⟫ = 0) (ha : ∀ x ∈ A, 0 < ⟪n, x⟫) : False := by
  obtain ⟨w, hw, hs, he⟩ := Finset.mem_convexHull'.mp hz
  obtain ⟨x, hx, hne⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne hs one_ne_zero)
  have hp : 0 < ∑ y ∈ A, w y * ⟪n, y⟫ := by
    exact sum_pos' (fun y hy => mul_nonneg (hw y hy) (ha y hy).le)
      ⟨x, hx, mul_pos (lt_of_le_of_ne (hw x hx) (Ne.symm hne)) (ha x hx)⟩
  have h := congrArg (fun z : E => ⟪n, z⟫) he
  simp only [inner_sum, real_inner_smul_right, hn, mul_zero] at h
  exact hp.ne' h

/-- For Remark 5.7, at a vertex `t` the points of `A` are at the maximal angle
`arccos (−q)`. If their tangent projections balance then any other vertex `u`
of the configuration is separated from `t` by an angle greater than `arccos q`. -/
theorem contact_separation {q : ℝ} (hq : 0 < q) (hb : q < cutoff) {t u : E}
    (ht : ‖t‖ = 1) (hu : ‖u‖ = 1) (hne : u ≠ t)
    {A : Finset E} (ha : ∀ x ∈ A, ‖x‖ = 1)
    (hp : ∀ x ∈ A, ∀ y ∈ A, -q ≤ ⟪x, y⟫)
    (hc : ∀ x ∈ A, ⟪t, x⟫ = -q)
    (hs : ∀ x ∈ A, -q ≤ ⟪u, x⟫)
    (hz : (-q) • t ∈ convexHull ℝ (A : Set E)) : ⟪u, t⟫ < q := by
  let c := ⟪u, t⟫
  have hct : c < 1 := by
    have h := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    rw [norm_sub_sq_real, hu, ht] at h
    unfold c
    linarith
  by_contra! h
  obtain ⟨M, B, hm, hb', hmq, hcircle, hsep⟩ := separation_constants hq hb h hct
  let m := u - c • t
  have htt : ⟪t, t⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ht, one_pow]
  have hmt : ⟪m, t⟫ = 0 := by
    unfold m
    rw [inner_sub_left, real_inner_smul_left, htt, mul_one]
    exact sub_self _
  have hmm : ⟪m, m⟫ = 1 - c ^ 2 := by
    calc
      _ = ⟪m, u⟫ - c * ⟪m, t⟫ :=
        (inner_sub_right _ _ _).trans (by rw [real_inner_smul_right])
      _ = 1 - c ^ 2 := by
        rw [hmt, mul_zero, sub_zero]
        unfold m
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow,
          real_inner_comm, sq]
  let a := fun x : E => ⟪m, x⟫
  let b := fun x : E => ⟪cross t m, x⟫
  have hl (x) (hx : x ∈ A) : -M < a x := by
    unfold a m
    rw [inner_sub_left, real_inner_smul_left, hc x hx]
    linarith only [hmq, hs x hx]
  have hd (x) (hx : x ∈ A) (y) (hy : y ∈ A) :
      a x * a y + b x * b y = (1 - c ^ 2) * (⟪x, y⟫ - q ^ 2) := by
    unfold a b
    rw [tangent_product htt hmt, hmm, hc x hx, hc y hy, neg_mul_neg, sq q]
  have he (x) (hx : x ∈ A) : a x ^ 2 + b x ^ 2 = M ^ 2 + B ^ 2 := by
    rw [sq, sq, hd x hx x hx, real_inner_self_eq_norm_sq, ha x hx, one_pow, hcircle]
  have hxy (x) (hx : x ∈ A) (y) (hy : y ∈ A) :
      M ^ 2 - B ^ 2 < a x * a y + b x * b y := by
    rw [hd x hx y hy]
    exact hsep.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right (hp x hx y hy) _)
      (by change 0 ≤ 1 - c ^ 2; nlinarith))
  obtain ⟨s, hside⟩ := open_semicircle hm hb' hl he hxy
  apply balance_obstruction hz (B • m + s • cross t m)
  · have hperp : ⟪cross t m, t⟫ = 0 := by
      rw [real_inner_comm, inner_eq_dot]
      exact dot_self_cross _ _
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hmt, hperp]
    ring
  · intro x hx
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact hside x hx

end GHSpheres.Katz
