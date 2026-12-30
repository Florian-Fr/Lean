module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A local criterion for a hyperbolic quadratic form

Let `M` be symmetric with nonnegative off-diagonal entries and connected
support. Given a positive vector `h` with `M h` positive, use the diagonal
weights `w i = (M h) i / h i`. A positive maximum of the Rayleigh quotient
on the orthogonal complement of `h` would be strictly smaller than one by
the sum of squared differences along the edges. Testing the maximum in the
direction `(M x) i / w i` contradicts the local bound.
-/

@[expose] public section
noncomputable section

open Finset

namespace TopComb.Network

variable {E : Type*}

/-- The product with a matrix indexed by a finite set. -/
def mv (s : Finset E) (M : E → E → ℝ) (x : E → ℝ) (i : E) : ℝ :=
  ∑ j ∈ s, M i j * x j

/-- The bilinear form of a matrix on a finite set. -/
def q (s : Finset E) (M : E → E → ℝ) (x y : E → ℝ) : ℝ :=
  ∑ i ∈ s, x i * mv s M y i

variable {s : Finset E} {M : E → E → ℝ} {h : E → ℝ}

theorem mv_add (s : Finset E) (M : E → E → ℝ) (x y : E → ℝ) (i : E) :
    mv s M (x + y) i = mv s M x i + mv s M y i := by
  simp only [mv, Pi.add_apply, mul_add, sum_add_distrib]

theorem mv_smul (s : Finset E) (M : E → E → ℝ) (a : ℝ) (x : E → ℝ) (i : E) :
    mv s M (a • x) i = a * mv s M x i := by
  simp only [mv, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem q_add_left (s : Finset E) (M : E → E → ℝ) (x y z : E → ℝ) :
    q s M (x + y) z = q s M x z + q s M y z := by
  simp only [q, Pi.add_apply, add_mul, sum_add_distrib]

theorem q_add_right (s : Finset E) (M : E → E → ℝ) (x y z : E → ℝ) :
    q s M x (y + z) = q s M x y + q s M x z := by
  simp only [q, mv_add, mul_add, sum_add_distrib]

theorem q_smul_left (s : Finset E) (M : E → E → ℝ) (a : ℝ) (x y : E → ℝ) :
    q s M (a • x) y = a * q s M x y := by
  simp only [q, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

theorem q_smul_right (s : Finset E) (M : E → E → ℝ) (a : ℝ) (x y : E → ℝ) :
    q s M x (a • y) = a * q s M x y := by
  simp only [q, mv_smul, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem q_comm (hsymm : ∀ i ∈ s, ∀ j ∈ s, M i j = M j i) (x y : E → ℝ) :
    q s M x y = q s M y x := by
  simp only [q, mv, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [hsymm j hj i hi]
  ring

namespace LocalHyperbolicity

private def d (s : Finset E) (w x y : E → ℝ) := ∑ i ∈ s, w i * x i * y i

variable {w : E → ℝ} (hw : ∀ i ∈ s, 0 < w i)

include hw in
private theorem d_pos (x : E → ℝ) (hx : 0 < q s M x x) : 0 < d s w x x := by
  have hn : ∃ i ∈ s, x i ≠ 0 := by
    by_contra! h
    have he : q s M x x = 0 := sum_eq_zero fun i hi => by rw [h i hi, zero_mul]
    exact hx.ne' he
  obtain ⟨i, hi, hxi⟩ := hn
  refine sum_pos' (fun j hj => ?_) ⟨i, hi, ?_⟩
  · rw [mul_assoc, ← sq]
    exact mul_nonneg (hw j hj).le (sq_nonneg _)
  · rw [mul_assoc, ← sq]
    exact mul_pos (hw i hi) (sq_pos_of_ne_zero hxi)


private def sphere (s : Finset E) (M : E → E → ℝ) (h w : E → ℝ) : Set (E → ℝ) :=
  Set.Icc (fun i => -Real.sqrt (1 / w i)) (fun i => Real.sqrt (1 / w i)) ∩
    ({x | q s M x h = 0} ∩ {x | d s w x x = 1})

private theorem compact_sphere (s : Finset E) (M : E → E → ℝ) (h w : E → ℝ) :
    IsCompact (sphere s M h w) := by
  have hq : Continuous fun x => q s M x h := by unfold q; fun_prop
  have hd : Continuous fun x => d s w x x := by unfold d; fun_prop
  exact isCompact_Icc.inter_right ((isClosed_eq hq continuous_const).inter
    (isClosed_eq hd continuous_const))

include hw in
private theorem normalize (x : E → ℝ) (hx : q s M x h = 0) (hx' : 0 < q s M x x) :
    ∃ y ∈ sphere s M h w, q s M y y * d s w x x = q s M x x := by
  classical
  have hd := d_pos hw x hx'
  let c := (Real.sqrt (d s w x x))⁻¹
  let y (i : E) := if i ∈ s then c * x i else 0
  have hy (i : E) (hi : i ∈ s) : y i = c * x i := ite_eq_left hi
  have hmv (i : E) : mv s M y i = c * mv s M x i := by
    rw [← mv_smul]
    refine sum_congr rfl fun j hj => ?_
    rw [hy j hj, Pi.smul_apply, smul_eq_mul]
  have hc : c ^ 2 * d s w x x = 1 := by
    unfold c
    rw [inv_pow, Real.sq_sqrt hd.le, inv_mul_cancel₀ hd.ne']
  have hyn : d s w y y = 1 := by
    rw [← hc, d, d, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [hy i hi]
    ring
  have hbox (i : E) : -Real.sqrt (1 / w i) ≤ y i ∧ y i ≤ Real.sqrt (1 / w i) := by
    by_cases hi : i ∈ s
    · have hwi := hw i hi
      rw [← Real.sq_le (by positivity : 0 ≤ 1 / w i), le_div_iff₀ hwi, ← hyn]
      have ht : ∀ j ∈ s, 0 ≤ w j * y j * y j := by
        intro j hj
        rw [mul_assoc, ← sq]
        exact mul_nonneg (hw j hj).le (sq_nonneg _)
      rw [sq, mul_comm, ← mul_assoc]
      exact single_le_sum ht hi
    · rw [show y i = 0 from ite_eq_right hi]
      exact ⟨neg_nonpos.mpr (Real.sqrt_nonneg _), Real.sqrt_nonneg _⟩
  refine ⟨y, ⟨⟨fun i => (hbox i).1, fun i => (hbox i).2⟩, ?_, hyn⟩, ?_⟩
  · change q s M y h = 0
    refine Eq.trans (b := c * q s M x h) ?_ (by rw [hx, mul_zero])
    rw [q, q, mul_sum]
    exact sum_congr rfl fun i hi => by rw [hy i hi, mul_assoc]
  · have he : q s M y y = c^2 * q s M x x := by
      rw [q, q, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [hy i hi, hmv]
      ring
    rw [he, mul_right_comm, hc, one_mul]

include hw in
private theorem maximum (x : E → ℝ) (hx : q s M x h = 0) (hx' : 0 < q s M x x) :
    ∃ u, q s M u h = 0 ∧ d s w u u = 1 ∧ 0 < q s M u u ∧
      ∀ v, q s M v h = 0 → q s M v v ≤ q s M u u * d s w v v := by
  obtain ⟨y, hy, he⟩ := normalize hw x hx hx'
  have hq : Continuous fun v => q s M v v := by unfold q mv; fun_prop
  obtain ⟨u, hu, hmax⟩ := (compact_sphere s M h w).exists_isMaxOn ⟨y, hy⟩ hq.continuousOn
  have hp : 0 < q s M u u := by
    have hy' : 0 < q s M y y := pos_of_mul_pos_left (he.symm ▸ hx') (d_pos hw x hx').le
    exact hy'.trans_le (hmax hy)
  refine ⟨u, hu.2.1, hu.2.2, hp, fun v hv => ?_⟩
  rcases le_or_gt (q s M v v) 0 with hn|hv'
  · refine hn.trans (mul_nonneg hp.le (sum_nonneg ?_))
    intro j hj
    rw [mul_assoc, ← sq]
    exact mul_nonneg (hw j hj).le (sq_nonneg _)
  · obtain ⟨v', hv'', he'⟩ := normalize hw v hv hv'
    exact he'.symm.le.trans (mul_le_mul_of_nonneg_right (hmax hv'') (d_pos hw v hv').le)

private theorem affine_term {a b : ℝ} (h : ∀ t : ℝ, 2 * t * a ≤ b) : a = 0 := by
  by_contra ha
  have ht := h ((b + 1) / (2 * a))
  rw [show 2 * ((b + 1) / (2 * a)) * a = b + 1 by field_simp] at ht
  linarith

private theorem polarization (s : Finset E) (w u v : E → ℝ) (t : ℝ) :
    d s w (v + t • u) (v + t • u) =
      d s w v v + 2*t*d s w v u + t^2*d s w u u := by
  simp only [d, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

private theorem orthogonal_test (hsymm : ∀ i ∈ s, ∀ j ∈ s, M i j = M j i)
    {u : E → ℝ} (hu : q s M u h = 0) (hu' : d s w u u = 1)
    (hmax : ∀ v, q s M v h = 0 → q s M v v ≤ q s M u u * d s w v v)
    (v : E → ℝ) (hv : q s M v h = 0) :
    q s M v u = q s M u u * d s w v u := by
  apply sub_eq_zero.mp
  apply affine_term (b := q s M u u * d s w v v - q s M v v)
  intro t
  have hz : q s M (v + t • u) h = 0 := by
    rw [q_add_left, q_smul_left, hv, hu, mul_zero, add_zero]
  have ht := hmax _ hz
  rw [q_add_left, q_add_right, q_add_right, q_smul_left, q_smul_left,
      q_smul_right, q_smul_right, q_comm hsymm u v, polarization, hu'] at ht
  linarith only [ht]

private def weight (s : Finset E) (M : E → E → ℝ) (h : E → ℝ) (i : E) : ℝ :=
  mv s M h i / h i

private theorem one_le (hsymm : ∀ i ∈ s, ∀ j ∈ s, M i j = M j i)
    (hpos : ∀ i ∈ s, 0 < h i) (hm : ∀ i ∈ s, 0 < mv s M h i)
    (hloc : ∀ x, q s M x x ≤ ∑ i ∈ s, h i * (mv s M x i)^2 / mv s M h i)
    {u : E → ℝ} (hu : q s M u h = 0) (hu' : d s (weight s M h) u u = 1)
    (hp : 0 < q s M u u)
    (hmax : ∀ v, q s M v h = 0 → q s M v v ≤ q s M u u * d s (weight s M h) v v) :
    1 ≤ q s M u u := by
  let v (i : E) := h i * mv s M u i / mv s M h i
  have hv : q s M v h = 0 := by
    rw [← hu, q_comm hsymm u h]
    refine sum_congr rfl fun i hi => ?_
    exact div_mul_cancel₀ _ (hm i hi).ne'
  have hd : d s (weight s M h) v u = q s M u u := by
    refine sum_congr rfl fun i hi => ?_
    unfold weight v
    have := (hpos i hi).ne'
    have := (hm i hi).ne'
    field_simp
  have hl : q s M u u ≤ q s M v u := by
    refine (hloc u).trans_eq (sum_congr rfl fun i _ => ?_)
    unfold v
    ring
  rw [orthogonal_test hsymm hu hu' hmax v hv, hd] at hl
  exact le_of_mul_le_mul_left (by rwa [mul_one]) hp

private theorem difference (hsymm : ∀ i ∈ s, ∀ j ∈ s, M i j = M j i)
    (hpos : ∀ i ∈ s, 0 < h i) (u : E → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, M i j * h i * h j * (u i / h i - u j / h j)^2) =
      2 * (d s (weight s M h) u u - q s M u u) := by
  let D (i j : E) := u i * (u i / h i * (M i j * h j) - M i j * u j)
  have hsum : (∑ i ∈ s, ∑ j ∈ s, D i j) = d s (weight s M h) u u - q s M u u := by
    rw [d, q, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [D, ← mul_sum, sum_sub_distrib, weight, mv]
    ring
  rw [← hsum, two_mul]
  conv_rhs => lhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  unfold D
  rw [hsymm j hj i hi]
  have hi' := (hpos i hi).ne'
  have hj' := (hpos j hj).ne'
  field_simp
  ring

private theorem lt_one (hsymm : ∀ i ∈ s, ∀ j ∈ s, M i j = M j i)
    (hpos : ∀ i ∈ s, 0 < h i)
    (hoff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ M i j)
    (hconn : ∀ v : E → ℝ, (∀ i ∈ s, ∀ j ∈ s, 0 < M i j → v i = v j) →
      ∀ i ∈ s, ∀ j ∈ s, v i = v j)
    {u : E → ℝ} (hu : q s M u h = 0) (hu' : d s (weight s M h) u u = 1)
    (hp : 0 < q s M u u) : q s M u u < 1 := by
  by_contra! hle
  let D (i j : E) := M i j * h i * h j * (u i / h i - u j / h j)^2
  have hn (i : E) (hi : i ∈ s) (j : E) (hj : j ∈ s) : 0 ≤ D i j := by
    by_cases he : i = j
    · simp [D, he]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hoff i hi j hj he)
      (hpos i hi).le) (hpos j hj).le) (sq_nonneg _)
  have hz : (∑ i ∈ s, ∑ j ∈ s, D i j) = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun i hi => sum_nonneg (hn i hi))
    unfold D
    rw [difference hsymm hpos, hu']
    linarith
  have hc : ∀ i ∈ s, ∀ j ∈ s, u i / h i = u j / h j := by
    apply hconn
    intro i hi j hj hij
    have h₁ := (sum_eq_zero_iff_of_nonneg
      (fun i hi => sum_nonneg (hn i hi))).mp hz i hi
    have h₂ := (sum_eq_zero_iff_of_nonneg (hn i hi)).mp h₁ j hj
    have h₃ := mul_pos (mul_pos hij (hpos i hi)) (hpos j hj)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h₂).resolve_left h₃.ne'))
  have hs : s.Nonempty := by
    by_contra hs
    rw [not_nonempty_iff_eq_empty] at hs
    simp [q, hs] at hp
  obtain ⟨i, hi⟩ := hs
  have he : q s M u u = q s M u ((u i / h i) • h) := by
    refine sum_congr rfl fun j _ => ?_
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [Pi.smul_apply, smul_eq_mul, hc i hi k hk, div_mul_cancel₀ _ (hpos k hk).ne']
  rw [he, q_smul_right, hu, mul_zero] at hp
  exact lt_irrefl _ hp

end LocalHyperbolicity

open LocalHyperbolicity in
/-- A local quadratic estimate for a symmetric matrix with connected
nonnegative off-diagonal support implies hyperbolicity at `h`. All sign and
connectivity hypotheses are restricted to the finite index set. -/
theorem local_hyperbolicity (s : Finset E) (M : E → E → ℝ) (h : E → ℝ)
    (hsymm : ∀ i ∈ s, ∀ j ∈ s, M i j = M j i)
    (hpos : ∀ i ∈ s, 0 < h i)
    (hoff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ M i j)
    (hconn : ∀ u : E → ℝ, (∀ i ∈ s, ∀ j ∈ s, 0 < M i j → u i = u j) →
      ∀ i ∈ s, ∀ j ∈ s, u i = u j)
    (hm : ∀ i ∈ s, 0 < mv s M h i)
    (hloc : ∀ x, q s M x x ≤ ∑ i ∈ s, h i * (mv s M x i)^2 / mv s M h i)
    (x : E → ℝ) (hx : q s M x h = 0) : q s M x x ≤ 0 := by
  by_contra! hp
  have hw : ∀ i ∈ s, 0 < weight s M h i := fun i hi => div_pos (hm i hi) (hpos i hi)
  obtain ⟨u, hu, hu', hq, hmax⟩ := maximum hw x hx hp
  exact (not_lt_of_ge (one_le hsymm hpos hm hloc hu hu' hq hmax))
    (lt_one hsymm hpos hoff hconn hu hu' hq)

end TopComb.Network
