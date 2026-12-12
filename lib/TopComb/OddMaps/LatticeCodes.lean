module

public import TopComb.OddMaps.Caratheodory
public import TopComb.Rips.CircleSample
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Projective codes from integer vectors of equal length

If `m` integer vectors of `ℤ^{e+1}` all have squared length `r ≥ 1` and no two of them are equal
or opposite, then the `m` lines they span have pairwise angle at least `arccos (1 − 1/r)`: the
integer `‖x ∓ y‖² = 2r ∓ 2⟪x, y⟫` is positive, so `|⟪x, y⟫| ≤ r − 1`
(`TopComb.OddMaps.arccos_le_projCode_of_intVectors`).

Two instances, from Remark 4.2 of arXiv:2106.14677:

* the vertices of the cube `{±1}^{e+1}` span `2^e` lines, so
  `p_{2^e}(ℝP^e) ≥ arccos (1 − 1/(e+1))` (`TopComb.OddMaps.arccos_le_projCode_cube`);
* among the integer points of `[−n, n]^{e+1}`, some sphere `‖x‖² = r` with `1 ≤ r ≤ (e+1)n²`
  carries more than `n^{e−1}` lines (pigeonhole), so
  `p_{n^{e−1}+1}(ℝP^e) ≥ arccos (1 − 1/((e+1)n²))` (`TopComb.OddMaps.arccos_le_projCode_lattice`).

For the circle, `m` equally spaced lines give `p_m(ℝP¹) ≥ π/m`
(`TopComb.OddMaps.projCode_circle`).

From the formalization of arXiv:2106.14677 (`papers/2106.14677`): Remark 4.2.
-/

noncomputable section
open scoped BigOperators InnerProductSpace RealInnerProductSpace
open Finset

namespace TopComb.OddMaps

open Rips

/-- Points of the sphere whose inner product has absolute value at most `c` are at projective
distance at least `arccos c`. -/
theorem arccos_le_sep_of_abs_inner_le {d : ℕ} {x y : S d} {c : ℝ}
    (h : |⟪x.val, y.val⟫_ℝ| ≤ c) : Real.arccos c ≤ sep x y := by
  apply le_min
  · rw [angle_formula]
    exact Real.arccos_le_arccos ((le_abs_self _).trans h)
  · rw [angle_formula]
    change Real.arccos c ≤ Real.arccos ⟪x.val, -y.val⟫_ℝ
    rw [inner_neg_right]
    exact Real.arccos_le_arccos ((neg_le_abs _).trans h)

/-- An integer vector as a real vector. -/
def intVec {e : ℕ} (z : Fin (e + 1) → ℤ) : EuclideanSpace ℝ (Fin (e + 1)) :=
  WithLp.toLp 2 fun j => (z j : ℝ)

theorem inner_intVec {e : ℕ} (z w : Fin (e + 1) → ℤ) :
    ⟪intVec z, intVec w⟫_ℝ = ((∑ j, z j * w j : ℤ) : ℝ) := by
  simp only [intVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  push_cast
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- A nonzero integer vector has squared length at least `1`. -/
theorem one_le_sum_sq_of_ne_zero {k : ℕ} {z : Fin k → ℤ} (hz : z ≠ 0) : 1 ≤ ∑ j, z j ^ 2 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
  have h1 : 1 ≤ z j ^ 2 := by
    have hj' : z j ≠ 0 := hj
    rcases lt_or_gt_of_ne hj' with h | h <;> nlinarith
  exact h1.trans (Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ j))

/-- Integer vectors of squared length `r` that are neither equal nor opposite have
`|⟪x, y⟫| ≤ r − 1`. -/
theorem abs_dot_le_of_ne {k : ℕ} {r : ℤ} {z w : Fin k → ℤ} (hz : ∑ j, z j ^ 2 = r)
    (hw : ∑ j, w j ^ 2 = r) (h₁ : z ≠ w) (h₂ : z ≠ -w) : |∑ j, z j * w j| ≤ r - 1 := by
  have e₁ : ∑ j, (z - w) j ^ 2 = 2 * r - 2 * ∑ j, z j * w j := by
    simp only [Pi.sub_apply, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hz, hw,
      mul_assoc, ← Finset.mul_sum]
    ring
  have e₂ : ∑ j, (z + w) j ^ 2 = 2 * r + 2 * ∑ j, z j * w j := by
    simp only [Pi.add_apply, add_sq, Finset.sum_add_distrib, hz, hw, mul_assoc, ← Finset.mul_sum]
    ring
  have p₁ := one_le_sum_sq_of_ne_zero (sub_ne_zero.mpr h₁)
  have p₂ := one_le_sum_sq_of_ne_zero
    (show z + w ≠ 0 from fun h => h₂ (eq_neg_of_add_eq_zero_left h))
  rw [e₁] at p₁
  rw [e₂] at p₂
  rw [abs_le]
  constructor <;> omega

/-- **Integer codes.** `m ≥ 2` integer vectors of squared length `r ≥ 1`, pairwise neither equal
nor opposite, span lines at pairwise angle at least `arccos (1 − 1/r)`. -/
theorem arccos_le_projCode_of_intVectors {e m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r)
    (z : Fin m → Fin (e + 1) → ℤ) (hnorm : ∀ i, ∑ j, z i j ^ 2 = r)
    (hpm : ∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j) :
    Real.arccos (1 - 1 / r) ≤ projCode e m := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr'
  have hss : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr'.le
  have hinner (i j : Fin m) : ⟪(Real.sqrt r)⁻¹ • intVec (z i), (Real.sqrt r)⁻¹ • intVec (z j)⟫_ℝ =
      ((∑ c, z i c * z j c : ℤ) : ℝ) / r := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_intVec, ← mul_assoc, ← mul_inv, hss,
      div_eq_inv_mul]
  let u (i : Fin m) : S e := ⟨(Real.sqrt r)⁻¹ • intVec (z i), by
    have h : ‖(Real.sqrt r)⁻¹ • intVec (z i)‖ ^ 2 = 1 := by
      have hn : ∑ c, z i c * z i c = r := by rw [← hnorm i]; simp [sq]
      rw [← real_inner_self_eq_norm_sq, hinner, hn]
      push_cast
      exact div_self hr'.ne'
    rw [mem_sphere_zero_iff_norm]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h⟩
  refine le_projCode_of_lifted_code hm u fun i j hij => arccos_le_sep_of_abs_inner_le ?_
  change |⟪(Real.sqrt r)⁻¹ • intVec (z i), (Real.sqrt r)⁻¹ • intVec (z j)⟫_ℝ| ≤ 1 - 1 / r
  rw [hinner, abs_div, abs_of_pos hr', div_le_iff₀ hr', sub_mul, one_div,
    inv_mul_cancel₀ hr'.ne', one_mul]
  have h := abs_dot_le_of_ne (hnorm i) (hnorm j) (hpm i j hij).1 (hpm i j hij).2
  have h' : (|∑ c, z i c * z j c| : ℝ) ≤ ((r : ℤ) : ℝ) - 1 := by exact_mod_cast h
  push_cast at h' ⊢
  linarith

/-! ### The cube -/

/-- The vertex `(1, ±1, …, ±1)` of the cube for a sign pattern `s`. -/
def cubeVertex {e : ℕ} (s : Fin e → Fin 2) : Fin (e + 1) → ℤ :=
  Fin.cons 1 fun k => if s k = 0 then 1 else -1

/-- **The cube.** The vertices of the cube `{±1}^{e+1}` span `2^e` lines at pairwise angle at
least `arccos (1 − 1/(e+1))`: `p_{2^e}(ℝP^e) ≥ arccos (1 − 1/(e+1))` (Remark 4.2 of
arXiv:2106.14677). -/
theorem arccos_le_projCode_cube {e : ℕ} (he : 1 ≤ e) :
    Real.arccos (1 - 1 / (e + 1 : ℕ)) ≤ projCode e (2 ^ e) := by
  refine arccos_le_projCode_of_intVectors ?_ (by omega)
    (fun i => cubeVertex (finFunctionFinEquiv.symm i)) (fun i => ?_) (fun i j hij => ?_)
  · calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  · rw [Fin.sum_univ_succ]
    simp only [cubeVertex, Fin.cons_zero, Fin.cons_succ]
    have : ∀ k : Fin e, (if (finFunctionFinEquiv.symm i) k = 0 then (1 : ℤ) else -1) ^ 2 = 1 := by
      intro k; split_ifs <;> norm_num
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    ring
  · have hs : finFunctionFinEquiv.symm i ≠ finFunctionFinEquiv.symm j :=
      fun h => hij (finFunctionFinEquiv.symm.injective h)
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hs
    constructor
    · intro h
      have := congrFun h k.succ
      simp only [cubeVertex, Fin.cons_succ] at this
      apply hk
      have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
      rcases h2 ((finFunctionFinEquiv.symm i) k) with h1 | h1 <;>
        rcases h2 ((finFunctionFinEquiv.symm j) k) with h3 | h3 <;>
        simp_all
    · intro h
      have := congrFun h 0
      simp [cubeVertex] at this

/-! ### Integer points in a box -/

/-- From a finite set of integer vectors that is closed under negation and avoids `0`, one can
choose `m` vectors, no two equal or opposite, as soon as `2m ≤ |T| + 1`. -/
theorem exists_pairwise_ne_neg {k : ℕ} (T : Finset (Fin k → ℤ)) (hT : ∀ x ∈ T, -x ∈ T)
    (h0 : (0 : Fin k → ℤ) ∉ T) (m : ℕ) (hm : 2 * m ≤ T.card + 1) :
    ∃ z : Fin m → Fin k → ℤ, (∀ i, z i ∈ T) ∧ ∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j := by
  classical
  induction m generalizing T with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨x, hx⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
    have hxn : x ≠ -x := by
      intro h
      apply h0
      have hx0 : x = 0 := by
        funext j
        have := congrFun h j
        simp only [Pi.neg_apply] at this
        simp only [Pi.zero_apply]
        omega
      exact hx0 ▸ hx
    let T' := (T.erase x).erase (-x)
    have hcard : T'.card + 2 = T.card := by
      have h1 : -x ∈ T.erase x := Finset.mem_erase.mpr ⟨hxn.symm, hT x hx⟩
      rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem hx]
      have := Finset.card_pos.mpr ⟨x, hx⟩
      have : 2 ≤ T.card := by
        have := Finset.card_le_card (show {x, -x} ⊆ T by
          intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hx
          · rw [Finset.mem_singleton.mp hy]; exact hT x hx)
        rwa [Finset.card_pair hxn] at this
      omega
    obtain ⟨z, hzT, hz⟩ := ih T' (fun y hy => by
        simp only [T', Finset.mem_erase] at hy ⊢
        refine ⟨fun h => hy.2.1 (neg_injective h), fun h => hy.1 (by rw [← h, neg_neg]),
          hT y hy.2.2⟩)
      (fun h => h0 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))) (by omega)
    refine ⟨Fin.cons x z, fun i => ?_, fun i j hij => ?_⟩
    · refine Fin.cases hx (fun i => ?_) i
      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hzT i))
    · have hmem (i : Fin m) : z i ≠ x ∧ z i ≠ -x := by
        have h := hzT i
        simp only [T', Finset.mem_erase] at h
        exact ⟨h.2.1, h.1⟩
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          refine ⟨fun h => (hmem j).1 h.symm, fun h => (hmem j).2 ?_⟩
          rw [h, neg_neg]
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact hmem i
        | succ j =>
          simp only [Fin.cons_succ]
          exact hz i j fun h => hij (by rw [h])

/-- The counting inequality `(2n+1)^{e+1} − 1 > 2(e+1)n^{e+1}` behind the lattice code. -/
theorem lattice_count {e n : ℕ} (he : 1 ≤ e) (hn : 1 ≤ n) :
    (e + 1) * n ^ 2 * (2 * n ^ (e - 1)) < (2 * n + 1) ^ (e + 1) - 1 := by
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
  show (f + 2) * n ^ 2 * (2 * n ^ f) < (2 * n + 1) ^ (f + 2) - 1
  have h2 : 2 * (f + 2) ≤ 2 ^ (f + 2) := by
    have := Nat.lt_two_pow_self (n := f + 1)
    rw [pow_succ]
    omega
  have hb : (2 * n) ^ (f + 1) + 1 ≤ (2 * n + 1) ^ (f + 1) := by
    simpa using pow_add_pow_le (Nat.zero_le (2 * n)) (Nat.zero_le 1) (Nat.succ_ne_zero f)
  have hg : (2 * n) ^ (f + 2) + (2 * n + 1) ≤ (2 * n + 1) ^ (f + 2) := by
    calc (2 * n) ^ (f + 2) + (2 * n + 1) = 2 * n * (2 * n) ^ (f + 1) + (2 * n + 1) := by ring
      _ ≤ (2 * n + 1) * (2 * n) ^ (f + 1) + (2 * n + 1) := by gcongr; omega
      _ = (2 * n + 1) * ((2 * n) ^ (f + 1) + 1) := by ring
      _ ≤ (2 * n + 1) * (2 * n + 1) ^ (f + 1) := by gcongr
      _ = (2 * n + 1) ^ (f + 2) := by ring
  calc (f + 2) * n ^ 2 * (2 * n ^ f) = 2 * (f + 2) * n ^ (f + 2) := by ring
    _ ≤ 2 ^ (f + 2) * n ^ (f + 2) := Nat.mul_le_mul_right _ h2
    _ = (2 * n) ^ (f + 2) := by ring
    _ < (2 * n + 1) ^ (f + 2) - 1 := by omega

/-- **Integer points in a box.** For `e ≥ 1` and `n ≥ 1`, some sphere `‖x‖² = r` with
`1 ≤ r ≤ (e+1)n²` in `ℤ^{e+1}` carries more than `n^{e−1}` lines among the integer points of
`[−n, n]^{e+1}`, so `p_{n^{e−1}+1}(ℝP^e) ≥ arccos (1 − 1/((e+1)n²))` (Remark 4.2 of
arXiv:2106.14677). -/
theorem arccos_le_projCode_lattice {e n : ℕ} (he : 1 ≤ e) (hn : 1 ≤ n) :
    Real.arccos (1 - 1 / ((e + 1) * n ^ 2 : ℕ)) ≤ projCode e (n ^ (e - 1) + 1) := by
  classical
  let box : Finset (Fin (e + 1) → ℤ) :=
    (Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n).erase 0
  let f : (Fin (e + 1) → ℤ) → ℕ := fun x => ∑ j, (x j).natAbs ^ 2
  let t : Finset ℕ := Finset.Icc 1 ((e + 1) * n ^ 2)
  have hf : ∀ x ∈ box, f x ∈ t := by
    intro x hx
    simp only [box, Finset.mem_erase, Fintype.mem_piFinset, Finset.mem_Icc] at hx
    simp only [t, Finset.mem_Icc]
    constructor
    · have := one_le_sum_sq_of_ne_zero hx.1
      have hcast : ((f x : ℕ) : ℤ) = ∑ j, x j ^ 2 := by
        simp only [f]; push_cast; simp
      omega
    · calc f x = ∑ j, (x j).natAbs ^ 2 := rfl
        _ ≤ ∑ _j : Fin (e + 1), n ^ 2 := Finset.sum_le_sum fun j _ => by
            have := hx.2 j
            exact Nat.pow_le_pow_left (by omega) 2
        _ = (e + 1) * n ^ 2 := by simp
  have hbox : box.card = (2 * n + 1) ^ (e + 1) - 1 := by
    simp only [box]
    rw [Finset.card_erase_of_mem (by simp), Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 2
    omega
  have hcount : t.card * (2 * n ^ (e - 1)) < box.card := by
    rw [hbox]
    simp only [t, Nat.card_Icc, Nat.add_sub_cancel]
    exact lattice_count he hn
  obtain ⟨r, hr, hlarge⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hcount
  simp only [t, Finset.mem_Icc] at hr
  let T := box.filter fun x => f x = r
  have hT : ∀ x ∈ T, -x ∈ T := by
    intro x hx
    simp only [T, box, Finset.mem_filter, Finset.mem_erase, Fintype.mem_piFinset,
      Finset.mem_Icc] at hx ⊢
    refine ⟨⟨neg_ne_zero.mpr hx.1.1, fun j => ⟨by simp only [Pi.neg_apply]; linarith [(hx.1.2 j).2],
      by simp only [Pi.neg_apply]; linarith [(hx.1.2 j).1]⟩⟩, ?_⟩
    simp only [f, Pi.neg_apply, Int.natAbs_neg]
    exact hx.2
  have h0 : (0 : Fin (e + 1) → ℤ) ∉ T := by simp [T, box]
  obtain ⟨z, hzT, hz⟩ := exists_pairwise_ne_neg T hT h0 (n ^ (e - 1) + 1) (by
    have : 2 * n ^ (e - 1) < T.card := hlarge
    omega)
  have hnorm : ∀ i, ∑ j, z i j ^ 2 = (r : ℤ) := by
    intro i
    have h := (Finset.mem_filter.mp (hzT i)).2
    rw [← h]
    simp only [f]; push_cast; simp
  have hm : 2 ≤ n ^ (e - 1) + 1 := by have := Nat.one_le_pow (e - 1) n hn; omega
  refine le_trans ?_ (arccos_le_projCode_of_intVectors hm hr.1 z hnorm hz)
  apply Real.arccos_le_arccos
  have h1 : (0 : ℝ) < r := by exact_mod_cast hr.1
  have h2 : (r : ℝ) ≤ ((e + 1) * n ^ 2 : ℕ) := by exact_mod_cast hr.2
  have := one_div_le_one_div_of_le h1 h2
  linarith

/-- `arccos (1 − x) ≥ x` for `0 ≤ x ≤ 1`, from `cos x ≥ 1 − x²/2`. -/
theorem le_arccos_one_sub {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : x ≤ Real.arccos (1 - x) := by
  have hc : 1 - x ≤ Real.cos x := by
    have := Real.one_sub_sq_div_two_le_cos (x := x)
    nlinarith
  have hx : x ≤ Real.pi := h₁.trans (by linarith [Real.two_le_pi])
  calc x = Real.arccos (Real.cos x) := (Real.arccos_cos h₀ hx).symm
    _ ≤ Real.arccos (1 - x) := Real.arccos_le_arccos hc

section Circle

open Real

/-- `m` equally spaced lines in the plane: `p_m(ℝP¹) ≥ π/m`. From Remark 4.2 of
arXiv:2106.14677 (the case `d = 1` of the bound cited there). -/
theorem projCode_circle {m : ℕ} (hm : 2 ≤ m) : π / m ≤ projCode 1 m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have key : ∀ i j : Fin m, i < j → π / m ≤ sep (circlePoint (i * (π / m)))
      (circlePoint (j * (π / m))) := by
    intro i j hij
    have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have hj : (j : ℝ) ≤ m - 1 := by
      have : j.val + 1 ≤ m := j.isLt
      have : ((j.val + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast this
      push_cast at this; linarith
    have hi : (0 : ℝ) ≤ i := by positivity
    have hpm : 0 < π / m := div_pos pi_pos hm'
    have hmul : (m : ℝ) * (π / m) = π := by field_simp
    have h1 : (i : ℝ) * (π / m) + π / m ≤ j * (π / m) := by nlinarith
    have h2 : (j : ℝ) * (π / m) - i * (π / m) ≤ π - π / m := by nlinarith
    rw [sep, neg_right, angle_circlePoint (by linarith) (by linarith)]
    exact le_min (by linarith) (by linarith)
  refine le_projCode_of_lifted_code hm (fun i => circlePoint (i * (π / m))) fun i j hij => ?_
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · have := key j i h
    simp only [sep, neg_right] at this ⊢
    rwa [comm (circlePoint (i * (π / m)))]

end Circle

end TopComb.OddMaps
