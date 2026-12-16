module

public import TopComb.Index.GIndex
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction

@[expose] public section

/-!
# The `ℤ/p`-index of a sphere with the free cyclic action

The group `ℤ/p` (as `Multiplicative (ZMod p)`) acts on the unit sphere `S(ℂⁿ) = S^{2n-1}` of
`ℂⁿ` diagonally, `k • z = (e^{2πi a_j k/p} z_j)_j` for units `a_j` of `ℤ/p` (`diagSphere p a`),
and by the scalar action `k • z = e^{2πik/p} z` (`cyclicAction`, the case `a_j = 1`). For `p ≥ 2`
these actions are free, and `ind_{ℤ/p} S(ℂ^{m+1}) = 2m + 1` (`gIndex_sphereW`; for the scalar
action `gIndex_sphere`, through the equivariant homeomorphism `S (m + 1) ≅ diagSphere p 1`).

* The lower bound is Dold's theorem (`TopComb.GIndex.natCast_lt_gIndex_of_isConnBelow`):
  `S^{2m+1}` is `2m`-connected.
* The upper bound is an explicit `ℤ/p`-map `S(ℂ^{m+1}) → E_{2m+1}(ℤ/p)` (`sphereMapW`). On the
  circle, the angle of a point is compared with the `2p` centres `πj/p`; the centres with even `j`
  are the vertices of one level, those with odd `j` of the next, and the normalized tent functions
  of radius `π/p` around the centres are barycentric coordinates in the join of the two levels
  (`circleWeight`). The coordinate `z_j` of `z ∈ S(ℂ^{m+1})` contributes these weights, scaled by
  `|z_j|²`, to the levels `2j` and `2j + 1`, at the vertices shifted by `a_j`.

## References

* A. Dold, *Simple proofs of some Borsuk–Ulam results*, Contemp. Math. 19 (1983), 65–69.
* J. Matoušek, *Using the Borsuk–Ulam Theorem*, Section 6.2.
-/

noncomputable section

namespace TopComb.CyclicSphere

open Real Complex Filter Topology

/-! ### Rotations of the circle -/

section Circle

variable (p : ℕ) [NeZero p]

/-- Rotation by `2πk/p`, as an angle. -/
def rot : ZMod p →+ Real.Angle :=
  ZMod.lift p ⟨zmultiplesHom _ ((2 * π / p : ℝ) : Real.Angle), by
    rw [zmultiplesHom_apply, ← Real.Angle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne p)), Real.Angle.coe_two_pi]⟩

theorem rot_eq (k : ZMod p) : rot p k = (((k.val : ℝ) / p * (2 * π) : ℝ) : Real.Angle) := by
  have hk : ((k.val : ℤ) : ZMod p) = k := by simp
  conv_lhs => rw [← hk]
  rw [rot, ZMod.lift_coe, zmultiplesHom_apply, ← Real.Angle.coe_zsmul, zsmul_eq_mul,
    Int.cast_natCast]
  congr 1
  ring

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

theorem norm_rot (k : ZMod p) :
    ‖rot p k‖ = 2 * π * ((min (k.val % p) (p - k.val % p) : ℕ) / p) := by
  rw [rot_eq]
  exact AddCircle.norm_div_natCast (p := 2 * π)

/-- Two rotations closer than `2π/p` agree. -/
theorem eq_zero_of_norm_rot_lt {k : ZMod p} (h : ‖rot p k‖ < 2 * π / p) : k = 0 := by
  rw [norm_rot] at h
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  set M := min (k.val % p) (p - k.val % p) with hMdef
  have h1 : (M : ℝ) / p < 1 / p :=
    lt_of_mul_lt_mul_left (h.trans_eq (by ring : 2 * π / p = 2 * π * (1 / p)))
      (by positivity : (0 : ℝ) ≤ 2 * π)
  have h2 : (M : ℝ) < 1 := (div_lt_div_iff_of_pos_right hp).mp h1
  have hM0 : M = 0 := Nat.lt_one_iff.mp (by exact_mod_cast h2)
  have hval : k.val < p := ZMod.val_lt k
  have hmod : k.val % p = k.val := Nat.mod_eq_of_lt hval
  rw [hMdef, hmod] at hM0
  have : k.val = 0 := by omega
  exact (ZMod.val_eq_zero k).mp this

/-- The centres of the tents: `rot k` for `e = 0` and `rot k + π/p` for `e = 1`. -/
def center (e : Fin 2) (k : ZMod p) : Real.Angle :=
  rot p k + (((e : ℕ) * (π / p) : ℝ) : Real.Angle)

theorem center_add (e : Fin 2) (k l : ZMod p) : center p e (k + l) = rot p k + center p e l := by
  simp only [center, map_add]
  abel

/-- The tent of radius `π/p` and height `1` around `c`. -/
def tent (c x : Real.Angle) : ℝ := max 0 (1 - p / π * ‖x - c‖)

omit [NeZero p] in
theorem tent_nonneg (c x : Real.Angle) : 0 ≤ tent p c x := le_max_left _ _

omit [NeZero p] in
theorem continuous_tent (c : Real.Angle) : Continuous (tent p c) := by
  unfold tent
  fun_prop

theorem tent_pos_iff {c x : Real.Angle} : 0 < tent p c x ↔ ‖x - c‖ < π / p := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  unfold tent
  rw [lt_max_iff]
  simp only [lt_self_iff_false, false_or, sub_pos]
  rw [lt_div_iff₀ hp, ← lt_div_iff₀' (by positivity : (0 : ℝ) < p / π)]
  field_simp

/-- At most one centre of each parity is within `π/p` of a point. -/
theorem eq_of_tent_pos {e : Fin 2} {k l : ZMod p} {x : Real.Angle}
    (hk : 0 < tent p (center p e k) x) (hl : 0 < tent p (center p e l) x) : k = l := by
  rw [tent_pos_iff] at hk hl
  have hsub : center p e k - center p e l = rot p (k - l) := by
    have := center_add p e (k - l) l
    rw [sub_add_cancel] at this
    rw [this]
    abel
  have hnorm : ‖rot p (k - l)‖ < 2 * π / p := by
    rw [← hsub]
    calc ‖center p e k - center p e l‖ = ‖(x - center p e l) - (x - center p e k)‖ := by
            congr 1; abel
      _ ≤ ‖x - center p e l‖ + ‖x - center p e k‖ := norm_sub_le _ _
      _ < π / p + π / p := add_lt_add hl hk
      _ = 2 * π / p := by ring
  exact sub_eq_zero.mp (eq_zero_of_norm_rot_lt p hnorm)

theorem norm_coe_le_abs (t : ℝ) : ‖(t : Real.Angle)‖ ≤ |t| := by
  have h := AddCircle.norm_eq' (2 * π) (by positivity) (x := t)
  change ‖(t : AddCircle (2 * π))‖ ≤ |t|
  rw [h]
  have hr := round_le ((2 * π)⁻¹ * t) 0
  simp only [Int.cast_zero, sub_zero] at hr
  calc 2 * π * |(2 * π)⁻¹ * t - round ((2 * π)⁻¹ * t)| ≤ 2 * π * |(2 * π)⁻¹ * t| :=
        mul_le_mul_of_nonneg_left hr (by positivity)
    _ = |t| := by
        rw [abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), ← mul_assoc,
          mul_inv_cancel₀ (by positivity), one_mul]

/-- Every point is within `π/p` of some centre. -/
theorem exists_tent_pos (x : Real.Angle) : ∃ e k, 0 < tent p (center p e k) x := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  set m : ℤ := round (t * p / π) with hm
  have hm2 := Int.emod_two_eq_zero_or_one m
  have hdecomp : 2 * (m / 2) + m % 2 = m := by omega
  have he : (m % 2).toNat < 2 := by omega
  refine ⟨⟨(m % 2).toNat, he⟩, ((m / 2 : ℤ) : ZMod p), (tent_pos_iff p).mpr ?_⟩
  have hc : center p ⟨(m % 2).toNat, he⟩ ((m / 2 : ℤ) : ZMod p) =
      ((m * (π / p) : ℝ) : Real.Angle) := by
    rw [center, rot, ZMod.lift_coe, zmultiplesHom_apply, ← Real.Angle.coe_zsmul, zsmul_eq_mul,
      ← Real.Angle.coe_add]
    congr 1
    have hcast : (((m % 2).toNat : ℕ) : ℝ) = ((m % 2 : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    simp only [hcast]
    have : (m : ℝ) = 2 * ((m / 2 : ℤ) : ℝ) + ((m % 2 : ℤ) : ℝ) := by
      exact_mod_cast hdecomp.symm
    rw [this]
    field_simp
  have hround := abs_sub_round (t * p / π)
  rw [← hm] at hround
  calc ‖((t : ℝ) : Real.Angle) - center p ⟨(m % 2).toNat, he⟩ ((m / 2 : ℤ) : ZMod p)‖
      = ‖((t - m * (π / p) : ℝ) : Real.Angle)‖ := by rw [hc, Real.Angle.coe_sub]
    _ ≤ |t - m * (π / p)| := norm_coe_le_abs _
    _ = π / p * |t * p / π - m| := by
        rw [← abs_of_pos (by positivity : (0 : ℝ) < π / p), ← abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < π / p)]
        congr 1
        field_simp
    _ ≤ π / p * (1 / 2) := mul_le_mul_of_nonneg_left hround (by positivity)
    _ < π / p := by linarith [(by positivity : (0 : ℝ) < π / p)]

/-- The sum of all tents at a point. -/
def total (x : Real.Angle) : ℝ := ∑ e : Fin 2, ∑ k : ZMod p, tent p (center p e k) x

theorem total_pos (x : Real.Angle) : 0 < total p x := by
  obtain ⟨e, k, h⟩ := exists_tent_pos p x
  exact lt_of_lt_of_le h ((Finset.single_le_sum (fun k _ => tent_nonneg p _ x)
    (Finset.mem_univ k)).trans (Finset.single_le_sum (f := fun e => ∑ k : ZMod p,
      tent p (center p e k) x) (fun e _ => Finset.sum_nonneg fun k _ => tent_nonneg p _ x)
      (Finset.mem_univ e)))

theorem continuous_total : Continuous (total p) := by
  unfold total
  exact continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun k _ =>
    continuous_tent p _

theorem tent_rot_add (e : Fin 2) (k l : ZMod p) (x : Real.Angle) :
    tent p (center p e (k + l)) (rot p k + x) = tent p (center p e l) x := by
  rw [center_add]
  unfold tent
  rw [show rot p k + x - (rot p k + center p e l) = x - center p e l by abel]

theorem total_rot_add (k : ZMod p) (x : Real.Angle) : total p
    (rot p k + x) = total p x := by
  unfold total
  refine Finset.sum_congr rfl fun e _ => ?_
  exact (Fintype.sum_equiv (Equiv.addLeft k) (fun l => tent p (center p e l) x)
    (fun l => tent p (center p e l) (rot p k + x))
    (fun l => (tent_rot_add p e k l x).symm)).symm

/-- The barycentric weight of the vertex `(e, k)` at a point of the circle. -/
def circleWeight (e : Fin 2) (k : ZMod p) (x : Real.Angle) : ℝ :=
  tent p (center p e k) x / total p x

theorem circleWeight_nonneg (e : Fin 2) (k : ZMod p) (x : Real.Angle) :
    0 ≤ circleWeight p e k x :=
  div_nonneg (tent_nonneg p _ _) (total_pos p x).le

theorem circleWeight_le_one (e : Fin 2) (k : ZMod p) (x : Real.Angle) :
    circleWeight p e k x ≤ 1 := by
  rw [circleWeight, div_le_one (total_pos p x)]
  exact (Finset.single_le_sum (fun k _ => tent_nonneg p _ x) (Finset.mem_univ k)).trans
    (Finset.single_le_sum (f := fun e => ∑ k : ZMod p, tent p (center p e k) x)
      (fun e _ => Finset.sum_nonneg fun k _ => tent_nonneg p _ x) (Finset.mem_univ e))

theorem sum_circleWeight (x : Real.Angle) :
    ∑ e : Fin 2, ∑ k : ZMod p, circleWeight p e k x = 1 := by
  simp only [circleWeight, ← Finset.sum_div]
  exact div_self (total_pos p x).ne'

theorem continuous_circleWeight (e : Fin 2) (k : ZMod p) : Continuous (circleWeight p e k) :=
  (continuous_tent p _).div (continuous_total p) fun x => (total_pos p x).ne'

theorem circleWeight_rot_add (e : Fin 2) (k l : ZMod p) (x : Real.Angle) :
    circleWeight p e (k + l) (rot p k + x) = circleWeight p e l x := by
  rw [circleWeight, tent_rot_add, total_rot_add, circleWeight]

theorem eq_of_circleWeight_ne_zero {e : Fin 2} {k l : ZMod p} {x : Real.Angle}
    (hk : circleWeight p e k x ≠ 0) (hl : circleWeight p e l x ≠ 0) : k = l := by
  have pos : ∀ {k}, circleWeight p e k x ≠ 0 → 0 < tent p (center p e k) x := fun h =>
    lt_of_le_of_ne (tent_nonneg p _ _) (fun h0 => h (by rw [circleWeight, ← h0, zero_div]))
  exact eq_of_tent_pos p (pos hk) (pos hl)

end Circle

/-! ### The cyclic action on `S(ℂⁿ)` -/

section Sphere

variable (p : ℕ) [NeZero p]

/-- The character `ℤ/p → S¹`, `k ↦ e^{2πik/p}`. -/
def chi : Multiplicative (ZMod p) →* Circle where
  toFun g := (rot p g.toAdd).toCircle
  map_one' := by simp
  map_mul' g h := by simp [Real.Angle.toCircle_add]

/-- The unit sphere `S(ℂⁿ) = S^{2n-1}`. -/
abbrev S (n : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1

theorem norm_circle_smul (c : Circle) {n : ℕ} (z : S n) : ‖(c : ℂ) • z.1‖ = 1 := by
  rw [norm_smul, Circle.norm_coe, one_mul, ← mem_sphere_zero_iff_norm]
  exact z.2

/-- The cyclic action `k • z = e^{2πik/p} z` on `S(ℂⁿ)`. -/
instance cyclicSMul (n : ℕ) : SMul (Multiplicative (ZMod p)) (S n) :=
  ⟨fun g z => ⟨(chi p g : ℂ) • z.1, mem_sphere_zero_iff_norm.mpr (norm_circle_smul _ z)⟩⟩

theorem smul_coe {n : ℕ} (g : Multiplicative (ZMod p)) (z : S n) :
    ((g • z : S n) : EuclideanSpace ℂ (Fin n)) = (chi p g : ℂ) • z.1 := rfl

instance cyclicAction (n : ℕ) : MulAction (Multiplicative (ZMod p)) (S n) where
  one_smul z := Subtype.ext (by rw [smul_coe, map_one, Circle.coe_one, one_smul])
  mul_smul g h z := Subtype.ext (by
    rw [smul_coe, smul_coe, smul_coe, map_mul, Circle.coe_mul, mul_smul])

instance (n : ℕ) : ContinuousConstSMul (Multiplicative (ZMod p)) (S n) :=
  ⟨fun _ => Continuous.subtype_mk ((continuous_const_smul _).comp continuous_subtype_val) _⟩

/-- The angle of a complex number. -/
def ang (w : ℂ) : Real.Angle := (arg w : Real.Angle)

theorem ang_chi_mul (g : Multiplicative (ZMod p)) {w : ℂ} (hw : w ≠ 0) :
    ang ((chi p g : ℂ) * w) = rot p g.toAdd + ang w := by
  rw [ang, arg_mul_coe_angle (Circle.coe_ne_zero _) hw, ang]
  congr 1
  exact Real.Angle.arg_toCircle _

/-- The weight that a coordinate `w` contributes to the vertex `(e, k)`: `|w|²` times the circle
weight of its angle, and `0` for `w = 0`. -/
def coordWeight (e : Fin 2) (k : ZMod p) (w : ℂ) : ℝ :=
  if w = 0 then 0 else ‖w‖ ^ 2 * circleWeight p e k (ang w)

theorem coordWeight_nonneg (e : Fin 2) (k : ZMod p) (w : ℂ) : 0 ≤ coordWeight p e k w := by
  unfold coordWeight
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (sq_nonneg _) (circleWeight_nonneg p e k _)

theorem coordWeight_le (e : Fin 2) (k : ZMod p) (w : ℂ) : coordWeight p e k w ≤ ‖w‖ ^ 2 := by
  unfold coordWeight
  split_ifs
  · exact sq_nonneg _
  · exact mul_le_of_le_one_right (sq_nonneg _) (circleWeight_le_one p e k _)

theorem continuous_coordWeight (e : Fin 2) (k : ZMod p) : Continuous (coordWeight p e k) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    have h0 : coordWeight p e k 0 = 0 := by simp [coordWeight]
    rw [ContinuousAt, h0]
    have hlim : Tendsto (fun w : ℂ => ‖w‖ ^ 2) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun w : ℂ => ‖w‖ ^ 2) := continuous_norm.pow 2
      simpa using hc.tendsto 0
    exact squeeze_zero (fun w => coordWeight_nonneg p e k w) (fun w => coordWeight_le p e k w)
      hlim
  · have heq : (fun w => ‖w‖ ^ 2 * circleWeight p e k (ang w)) =ᶠ[𝓝 w] coordWeight p e k :=
      (eventually_ne_nhds hw).mono fun w' hw' => by simp [coordWeight, hw']
    refine ContinuousAt.congr ?_ heq
    exact ((continuous_norm.pow 2).continuousAt).mul
      ((continuous_circleWeight p e k).continuousAt.comp (continuousAt_arg_coe_angle hw))

theorem coordWeight_chi_mul (e : Fin 2) (g : Multiplicative (ZMod p)) (k : ZMod p) (w : ℂ) :
    coordWeight p e (g.toAdd + k) ((chi p g : ℂ) * w) = coordWeight p e k w := by
  by_cases hw : w = 0
  · simp [coordWeight, hw]
  · have hw' : (chi p g : ℂ) * w ≠ 0 := mul_ne_zero (Circle.coe_ne_zero _) hw
    rw [coordWeight, ite_eq_right hw', coordWeight, ite_eq_right hw, ang_chi_mul p g hw, norm_mul,
      Circle.norm_coe, one_mul, circleWeight_rot_add]

theorem sum_coordWeight (w : ℂ) : ∑ e : Fin 2, ∑ k : ZMod p, coordWeight p e k w = ‖w‖ ^ 2 := by
  by_cases hw : w = 0
  · simp [coordWeight, hw]
  · simp only [coordWeight, ite_eq_right hw, ← Finset.mul_sum, sum_circleWeight, mul_one]

theorem eq_of_coordWeight_ne_zero {e : Fin 2} {k l : ZMod p} {w : ℂ}
    (hk : coordWeight p e k w ≠ 0) (hl : coordWeight p e l w ≠ 0) : k = l := by
  have hw : w ≠ 0 := fun h => hk (by simp [coordWeight, h])
  simp only [coordWeight, ite_eq_right hw] at hk hl
  exact eq_of_circleWeight_ne_zero p (right_ne_zero_of_mul hk) (right_ne_zero_of_mul hl)

/-! ### The levels of `E_{2m+1}(ℤ/p)` and the connectivity of `S(ℂ^{m+1})` -/

variable {m : ℕ}

/-- The coordinate of `z ∈ ℂ^{m+1}` that feeds the level `i ∈ Fin (2m + 2)`: `z_{⌊i/2⌋}`. -/
def half (i : Fin (2 * m + 1 + 1)) : Fin (m + 1) := ⟨i.val / 2, by omega⟩

/-- The parity of the level `i`. -/
def par (i : Fin (2 * m + 1 + 1)) : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ two_pos⟩

private theorem sum_fin_two_mul (N : ℕ) (A : ℕ → ℕ → ℝ) :
    ∑ i : Fin (2 * N), A (i.val / 2) (i.val % 2) = ∑ j : Fin N, (A j 0 + A j 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => A (i / 2) (i % 2)),
    Fin.sum_univ_eq_sum_range (fun j => A j 0 + A j 1)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]
    congr 2
    · rw [show (2 * N) / 2 = N by omega, show (2 * N) % 2 = 0 by omega]
    · rw [show (2 * N + 1) / 2 = N by omega, show (2 * N + 1) % 2 = 1 by omega]

/-- `S(ℂ^{m+1}) = S^{2m+1}` is `2m`-connected. -/
theorem isConnBelow_S (m : ℕ) : TopologicalSpace.IsConnBelow (2 * m + 1) (S (m + 1)) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin (m + 1))) = 2 * m + 1 + 1 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace, Fintype.card_fin]
    ring
  refine ⟨?_, fun x k hk => ?_⟩
  · exact (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  · exact TauCeti.subsingleton_homotopyGroup_sphere_of_lt hfin (by simpa using hk) x

end Sphere

/-! ### Free diagonal actions

A linear `ℤ/p`-action on `ℂⁿ` that preserves the unit sphere is unitary, hence diagonal in a
unitary basis: the generator acts by `e^{2πi a_j/p}` on the `j`-th basis vector. It is free on the
sphere exactly when every `a_j` is a unit of `ℤ/p`. -/

section Weighted

variable (p : ℕ) [NeZero p] {n : ℕ}

/-- `S(ℂⁿ)` with the action `k • z = (e^{2πi a_j k/p} z_j)_j` of the weights `a_j ∈ (ℤ/p)ˣ`. -/
def diagSphere (_a : Fin n → (ZMod p)ˣ) : Type := S n

instance (a : Fin n → (ZMod p)ˣ) : TopologicalSpace (diagSphere p a) :=
  inferInstanceAs (TopologicalSpace (S n))

/-- The scalar by which `g` acts on the `j`-th coordinate. -/
def wchi (a : Fin n → (ZMod p)ˣ) (g : Multiplicative (ZMod p)) (j : Fin n) : Circle :=
  chi p (Multiplicative.ofAdd ((a j : ZMod p) * g.toAdd))

theorem wchi_one (a : Fin n → (ZMod p)ˣ) (j : Fin n) : wchi p a 1 j = 1 := by
  simp [wchi]

theorem wchi_mul (a : Fin n → (ZMod p)ˣ) (g h : Multiplicative (ZMod p)) (j : Fin n) :
    wchi p a (g * h) j = wchi p a g j * wchi p a h j := by
  rw [wchi, wchi, wchi, ← map_mul, toAdd_mul, mul_add, ofAdd_add]

/-- The action of `g` on `ℂⁿ`. -/
def wsmulFun (a : Fin n → (ZMod p)ˣ) (g : Multiplicative (ZMod p))
    (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun j => (wchi p a g j : ℂ) * z j)

theorem wsmulFun_apply (a : Fin n → (ZMod p)ˣ) (g : Multiplicative (ZMod p))
    (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    wsmulFun p a g z j = (wchi p a g j : ℂ) * z j := rfl

theorem norm_wsmulFun (a : Fin n → (ZMod p)ˣ) (g : Multiplicative (ZMod p))
    (z : EuclideanSpace ℂ (Fin n)) : ‖wsmulFun p a g z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [wsmulFun_apply, norm_mul, Circle.norm_coe, one_mul]

theorem continuous_wsmulFun (a : Fin n → (ZMod p)ˣ) (g : Multiplicative (ZMod p)) :
    Continuous (wsmulFun p a g) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j => continuous_const.mul (PiLp.continuous_apply 2 _ j))

/-- The point of `ℂⁿ` underlying a point of `diagSphere p a`. -/
def diagSphere.val {a : Fin n → (ZMod p)ˣ} (z : diagSphere p a) : EuclideanSpace ℂ (Fin n) :=
  (show S n from z).1

omit [NeZero p] in
theorem diagSphere.continuous_val (a : Fin n → (ZMod p)ˣ) :
    Continuous (diagSphere.val p (a := a)) :=
  continuous_subtype_val

instance wSMul (a : Fin n → (ZMod p)ˣ) : SMul (Multiplicative (ZMod p)) (diagSphere p a) :=
  ⟨fun g z => (⟨wsmulFun p a g (diagSphere.val p z), by
    rw [mem_sphere_zero_iff_norm, norm_wsmulFun]
    exact mem_sphere_zero_iff_norm.mp (show S n from z).2⟩ : S n)⟩

theorem diagSphere.val_smul {a : Fin n → (ZMod p)ˣ} (g : Multiplicative (ZMod p))
    (z : diagSphere p a) : diagSphere.val p (g • z) = wsmulFun p a g (diagSphere.val p z) := rfl

omit [NeZero p] in
theorem diagSphere.ext {a : Fin n → (ZMod p)ˣ} {z w : diagSphere p a}
    (h : diagSphere.val p z = diagSphere.val p w) : z = w :=
  Subtype.ext (p := fun x => x ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) h

instance wAction (a : Fin n → (ZMod p)ˣ) :
    MulAction (Multiplicative (ZMod p)) (diagSphere p a) where
  one_smul z := diagSphere.ext p (by
    rw [diagSphere.val_smul]
    ext j
    rw [wsmulFun_apply, wchi_one, Circle.coe_one, one_mul])
  mul_smul g h z := diagSphere.ext p (by
    rw [diagSphere.val_smul, diagSphere.val_smul, diagSphere.val_smul]
    ext j
    rw [wsmulFun_apply, wsmulFun_apply, wsmulFun_apply, wchi_mul, Circle.coe_mul, mul_assoc])

instance (a : Fin n → (ZMod p)ˣ) :
    ContinuousConstSMul (Multiplicative (ZMod p)) (diagSphere p a) :=
  ⟨fun g => Continuous.subtype_mk
    ((continuous_wsmulFun p a g).comp (diagSphere.continuous_val p a)) _⟩

variable {m : ℕ}

/-- The barycentric coordinates of the image of `z` for the weights `a`. -/
def coordsW (a : Fin (m + 1) → (ZMod p)ˣ) (z : EuclideanSpace ℂ (Fin (m + 1)))
    (v : Σ _ : Fin (2 * m + 1 + 1), Multiplicative (ZMod p)) : ℝ :=
  coordWeight p (par v.1) ((a (half v.1) : ZMod p) * v.2.toAdd) (z (half v.1))

theorem sum_coordsW (a : Fin (m + 1) → (ZMod p)ˣ) (z : S (m + 1)) :
    ∑ v, coordsW p a z.1 v = 1 := by
  rw [Fintype.sum_sigma]
  have h : ∀ i : Fin (2 * m + 1 + 1), ∑ g : Multiplicative (ZMod p), coordsW p a z.1 ⟨i, g⟩ =
      (fun (j e : ℕ) => if hj : j < m + 1 then if he : e < 2 then
        ∑ k : ZMod p, coordWeight p ⟨e, he⟩ k (z.1 ⟨j, hj⟩) else 0 else 0)
        (i.val / 2) (i.val % 2) := by
    intro i
    have hj : i.val / 2 < m + 1 := by omega
    have he : i.val % 2 < 2 := Nat.mod_lt _ two_pos
    simp only [dite_eq_left hj, dite_eq_left he]
    exact Fintype.sum_equiv (Multiplicative.toAdd.trans (Units.mulLeft (a (half i)))) _ _
      fun g => rfl
  rw [Finset.sum_congr rfl fun i _ => h i]
  have h2 := sum_fin_two_mul (m + 1) (fun (j e : ℕ) => if hj : j < m + 1 then if he : e < 2 then
        ∑ k : ZMod p, coordWeight p ⟨e, he⟩ k (z.1 ⟨j, hj⟩) else 0 else 0)
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring] at h2
  rw [h2]
  have hnorm : ‖z.1‖ ^ 2 = 1 := by
    rw [norm_eq_of_mem_sphere z, one_pow]
  refine Eq.trans ?_ hnorm
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.is_lt, dite_eq_left, Nat.ofNat_pos, Nat.one_lt_ofNat]
  rw [← sum_coordWeight p (z.1 j), Fin.sum_univ_two]
  rfl

theorem eq_of_coordsW_ne_zero (a : Fin (m + 1) → (ZMod p)ˣ) (z : EuclideanSpace ℂ (Fin (m + 1)))
    (v w : Σ _ : Fin (2 * m + 1 + 1), Multiplicative (ZMod p)) (hv : coordsW p a z v ≠ 0)
    (hw : coordsW p a z w ≠ 0) (h : v.1 = w.1) : v = w := by
  obtain ⟨i, g⟩ := v
  obtain ⟨i', g'⟩ := w
  simp only at h
  subst h
  unfold coordsW at hv hw
  have := eq_of_coordWeight_ne_zero p hv hw
  simp only [Units.mul_right_inj] at this
  rw [Multiplicative.toAdd.injective this]

/-- The point of `E_{2m+1}(ℤ/p)` with barycentric coordinates `coordsW p a z`. -/
def sphereMapWFun (a : Fin (m + 1) → (ZMod p)ˣ) (z : diagSphere p a) :
    GIndex.EG (Multiplicative (ZMod p)) (2 * m + 1) :=
  ⟨Finsupp.equivFunOnFinite.symm (coordsW p a (diagSphere.val p z)),
    (TauCeti.mem_indexedJoin_realization_iff).mpr
    ⟨fun v => coordWeight_nonneg p _ _ _,
      by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; exact sum_coordsW p a _,
      fun v w hv hw h => eq_of_coordsW_ne_zero p a _ v w hv hw h⟩⟩

theorem continuous_sphereMapWFun (a : Fin (m + 1) → (ZMod p)ˣ) :
    Continuous (sphereMapWFun p a) := by
  let K := GIndex.E (Multiplicative (ZMod p)) (2 * m + 1)
  let C : Set K.Realization :=
    {x | (x.1.support : Set (Σ _ : Fin (2 * m + 1 + 1), Multiplicative (ZMod p))) ⊆ Set.univ}
  have hC : IsCompact C := K.isCompact_setOf_support_subset Set.univ Set.finite_univ
  let F' : diagSphere p a → C := fun z ↦ ⟨sphereMapWFun p a z, by simp [C]⟩
  have hF' : Continuous F' := by
    refine (K.isClosedEmbedding_realization_coe_restrict hC).continuous_iff.2 (continuous_pi ?_)
    intro v
    exact (continuous_coordWeight p _ _).comp
      ((PiLp.continuous_apply 2 _ _).comp (diagSphere.continuous_val p a))
  exact continuous_subtype_val.comp hF'

theorem sphereMapWFun_smul (a : Fin (m + 1) → (ZMod p)ˣ) (g : Multiplicative (ZMod p))
    (z : diagSphere p a) : sphereMapWFun p a (g • z) = g • sphereMapWFun p a z := by
  apply Subtype.ext
  rw [GIndex.smul_val]
  ext v
  have hv : v = g • (g⁻¹ • v) := (smul_inv_smul g v).symm
  conv_rhs => rw [hv, Finsupp.mapDomain_apply_of_injective (MulAction.injective g)]
  obtain ⟨i, h⟩ := v
  change coordsW p a (diagSphere.val p (g • z)) ⟨i, h⟩ =
    coordsW p a (diagSphere.val p z) ⟨i, g⁻¹ * h⟩
  unfold coordsW
  rw [diagSphere.val_smul, wsmulFun_apply, wchi, ← coordWeight_chi_mul p (par i)
    (Multiplicative.ofAdd ((a (half i) : ZMod p) * g.toAdd))
    ((a (half i) : ZMod p) * Multiplicative.toAdd (g⁻¹ * h))]
  congr 1
  simp only [toAdd_ofAdd, toAdd_mul, toAdd_inv]
  ring

/-- The `ℤ/p`-map `S(ℂ^{m+1}) → E_{2m+1}(ℤ/p)` for the weights `a`. -/
def sphereMapW (a : Fin (m + 1) → (ZMod p)ˣ) :
    EquivariantMap (Multiplicative (ZMod p)) (diagSphere p a)
      (GIndex.EG (Multiplicative (ZMod p)) (2 * m + 1)) where
  toFun := sphereMapWFun p a
  continuous_toFun := continuous_sphereMapWFun p a
  map_smul' := sphereMapWFun_smul p a

/-- **The `ℤ/p`-index of `S^{2m+1}` with a free diagonal action**: for units `a_j` of `ℤ/p`,
`ind_{ℤ/p} S(ℂ^{m+1}) = 2m + 1` for the action `k • z = (e^{2πi a_j k/p} z_j)_j`. -/
theorem gIndex_sphereW [Fact (1 < p)] (a : Fin (m + 1) → (ZMod p)ˣ) :
    GIndex.gIndex (Multiplicative (ZMod p)) (diagSphere p a) = (2 * m + 1 : ℕ) :=
  le_antisymm (GIndex.gIndex_le_of_map (sphereMapW p a))
    (GIndex.natCast_succ_le_gIndex_of_isConnBelow
      (show TopologicalSpace.IsConnBelow (2 * m + 1) (S (m + 1)) from isConnBelow_S m))

/-! ### The scalar action -/

theorem wchi_one_weights (g : Multiplicative (ZMod p)) (j : Fin n) :
    wchi p (fun _ => (1 : (ZMod p)ˣ)) g j = chi p g := by
  simp [wchi]

/-- The identity `S(ℂⁿ) → diagSphere p 1` is equivariant for the scalar action. -/
def toDiagSphere (n : ℕ) :
    EquivariantMap (Multiplicative (ZMod p)) (S n) (diagSphere p fun _ : Fin n => 1) where
  toFun z := z
  continuous_toFun := continuous_id
  map_smul' g z := diagSphere.ext p (by
    rw [diagSphere.val_smul]
    ext j
    rw [wsmulFun_apply, wchi_one_weights]
    rfl)

/-- The identity `diagSphere p 1 → S(ℂⁿ)` is equivariant for the scalar action. -/
def ofDiagSphere (n : ℕ) :
    EquivariantMap (Multiplicative (ZMod p)) (diagSphere p fun _ : Fin n => 1) (S n) where
  toFun z := z
  continuous_toFun := continuous_id
  map_smul' g z := ((toDiagSphere p n).map_smul' g z).symm

/-- **The `ℤ/p`-index of `S^{2m+1}` with the free scalar action**:
`ind_{ℤ/p} S(ℂ^{m+1}) = 2m + 1` for `k • z = e^{2πik/p} z`, `p ≥ 2`. -/
theorem gIndex_sphere [Fact (1 < p)] (m : ℕ) :
    GIndex.gIndex (Multiplicative (ZMod p)) (S (m + 1)) = (2 * m + 1 : ℕ) :=
  le_antisymm ((GIndex.gIndex_mono (toDiagSphere p (m + 1))).trans_eq (gIndex_sphereW p _))
    ((gIndex_sphereW p _).symm.trans_le (GIndex.gIndex_mono (ofDiagSphere p (m + 1))))

end Weighted

end TopComb.CyclicSphere
