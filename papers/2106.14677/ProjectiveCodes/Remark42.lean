module

public import ProjectiveCodes.CaratheodoryResults
public import ProjectiveCodes.Moments
public import TopComb.OddMaps.LatticeCodes
public import TopComb.OddMaps.Hexacosichoron
public import TopComb.OddMaps.CaratheodoryRips
public import TopComb.Rips.OrthogonalCircles

@[expose] public section

/-!
# Bounds from explicit codes

Remark 4.2 of arXiv:2106.14677: lower bounds for projective codes from the lines through the
vertices of the cube, through integer points of a box, and through the vertices of the 600-cell, and
the resulting upper bounds for the `ℤ/2`-Carathéodory number by Corollary 4.1
(`TopComb.OddMaps.caraNum_le_of_code`). The codes are in the library
(`TopComb/OddMaps/LatticeCodes.lean`, `TopComb/OddMaps/Hexacosichoron.lean`). For the integer
points, the library counts lines rather than points: some sphere `S_r` has more than `2n^{d−2}`
points (`TopComb.OddMaps.lattice_count`), and since `S_r = −S_r` these span more than `n^{d−2}`
lines.

For the circle, equally spaced lines give `p_m(ℝP¹) ≥ π/m` (`TopComb.OddMaps.projCode_circle`),
and Lemma 2.1, applied to the symmetric trigonometric moment curve as a continuous odd map on the
unit circle (`TopComb.Circle.smOnCircle`), gives the matching lower bound for `c_{2k}(S¹)`, so
`c_{2k}(S¹) = 2πk/(2k+1)` (`caraNum_circle_even`). The circle critical-scale bound supplies the
upper bound in odd degree, giving `c_{2k+1}(S¹) = 2πk/(2k+1)` (`remark_4_2_circle`).

Orthogonal circle samples give `c_{2kd+2d−1}(S^{2d−1}) ≤ 2πk/(2k+1)` for every `d ≥ 1`,
the bound from arXiv:1907.06276 cited in Remark 4.2. Its specialization at `d = 2`, `k = 14`
is `c₅₉(S³) ≤ π − π/29`.
-/

noncomputable section
open scoped BigOperators InnerProductSpace
open Real Set TopComb TopComb.Rips TopComb.OddMaps TopComb.Circle

namespace ProjectiveCodes

/-! ### The cube, integer points and the 600-cell -/

/-- Remark 4.2 of arXiv:2106.14677, the cube: the vectors of `ℝ^d` with coordinates `±1` span
`2^{d−1}` lines at pairwise angle at least `arccos (1 − 1/d)`, so
`p_{2^{d−1}}(ℝP^{d−1}) ≥ arccos (1 − 1/d)`. -/
theorem remark_4_2_cube {d : ℕ} (hd : 2 ≤ d) :
    Real.arccos (1 - 1 / d) ≤ projCode (d - 1) (2 ^ (d - 1)) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  simpa using arccos_le_projCode_cube (e := e) (by omega)

/-- Remark 4.2 of arXiv:2106.14677, the cube, with Corollary 4.1:
`c_{2^{d−1}−1}(S^{d−1}) ≤ π − arccos (1 − 1/d)`. -/
theorem remark_4_2_cube_cara {d : ℕ} (hd : 2 ≤ d) :
    caraNum (d - 1) (2 ^ (d - 1) - 1) ≤ π - Real.arccos (1 - 1 / d) := by
  have h1 : 2 ≤ 2 ^ (d - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine caraNum_le_of_code (by omega) ?_
  rw [Nat.sub_add_cancel (by omega)]
  exact remark_4_2_cube hd

/-- Remark 4.2 of arXiv:2106.14677, integer points: for `d ≥ 2` and `n ≥ 1`,
`p_{n^{d−2}+1}(ℝP^{d−1}) ≥ arccos (1 − 1/(dn²))`. -/
theorem remark_4_2_lattice {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    Real.arccos (1 - 1 / (d * n ^ 2)) ≤ projCode (d - 1) (n ^ (d - 2) + 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have h := arccos_le_projCode_lattice (e := e) (by omega) hn
  simp only [Nat.add_sub_cancel] at h ⊢
  rw [show e + 1 - 2 = e - 1 by omega]
  push_cast at h ⊢
  exact h

/-- Remark 4.2 of arXiv:2106.14677, integer points, with Corollary 4.1:
`c_{n^{d−2}}(S^{d−1}) ≤ π − arccos (1 − 1/(dn²))`. -/
theorem remark_4_2_lattice_cara {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    caraNum (d - 1) (n ^ (d - 2)) ≤ π - Real.arccos (1 - 1 / (d * n ^ 2)) :=
  caraNum_le_of_code (Nat.one_le_pow _ _ hn) (remark_4_2_lattice hd hn)

/-- Remark 4.2 of arXiv:2106.14677, integer points: `π − c_{n^{d−2}}(S^{d−1}) ≥ 1/(dn²)`, the
explicit form of `π − c_{n^{d−2}}(S^{d−1}) = Ω(1/(dn²))`. -/
theorem remark_4_2_lattice_asymptotic {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    1 / (d * n ^ 2 : ℝ) ≤ π - caraNum (d - 1) (n ^ (d - 2)) := by
  have h₀ : (1 : ℝ) ≤ d * n ^ 2 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have : (1 : ℝ) ≤ n ^ 2 := one_le_pow₀ (by exact_mod_cast hn)
    nlinarith
  have h := le_arccos_one_sub (x := 1 / (d * n ^ 2 : ℝ)) (by positivity)
    ((div_le_one (by linarith)).mpr h₀)
  have := remark_4_2_lattice_cara hd hn
  linarith

/-- Remark 4.2 of arXiv:2106.14677, the 600-cell: its 120 vertices span 60 lines in `ℝ⁴` with
minimal angle `π/5`, so `p_{60}(ℝP³) ≥ π/5`. -/
theorem remark_4_2_hexacosichoron : π / 5 ≤ projCode 3 60 :=
  Hexacosichoron.pi_div_five_le_projCode

/-- Remark 4.2 of arXiv:2106.14677, the 600-cell, with Corollary 4.1:
`c_{59}(S³) ≤ π − π/5`. -/
theorem remark_4_2_hexacosichoron_cara : caraNum 3 59 ≤ π - π / 5 :=
  caraNum_le_of_code (by norm_num) Hexacosichoron.pi_div_five_le_projCode

/-! ### The circle -/

/-- Lemma 2.1 of arXiv:2106.14677 as a lower bound: `c_{2k}(S¹) ≥ 2πk/(2k+1)`. -/
theorem le_caraNum_circle_even (k : ℕ) : 2 * π * k / (2 * k + 1) ≤ caraNum 1 (2 * k) := by
  apply le_csInf ⟨π, caraProperty_pi 1 (2 * k)⟩
  rintro t ⟨-, ht⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨A, hA, h0⟩ := ht (smOnCircle k) (smOnCircle_neg k)
  let X : Set ℝ := {s | circlePoint s ∈ A}
  refine lemma_2_1 X (fun s hs s' hs' => (hA _ hs _ hs').trans_lt hlt) ?_
  have himg : smOnCircle k '' A = WithLp.ofLp '' (symTrigMoment k '' X) := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨s, rfl⟩ := circlePoint_surjective x
      exact ⟨symTrigMoment k s, ⟨s, hx, rfl⟩, (smOnCircle_circlePoint k s).symm⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨circlePoint s, hs, smOnCircle_circlePoint k s⟩
  let L := (WithLp.linearEquiv 2 ℝ (Fin (2 * k) → ℝ)).symm.toLinearMap
  have hL : L '' (smOnCircle k '' A) = symTrigMoment k '' X := by
    rw [himg, ← image_comp]
    exact (image_congr fun v _ => rfl).trans (image_id _)
  rw [← hL, ← LinearMap.image_convexHull]
  exact ⟨0, h0, map_zero L⟩

/-- The circle in even degree, beyond Remark 4.2 of arXiv:2106.14677: `c_{2k}(S¹) = 2πk/(2k+1)`,
by equally spaced lines (Corollary 4.1) and Lemma 2.1. -/
theorem caraNum_circle_even {k : ℕ} (hk : 1 ≤ k) :
    caraNum 1 (2 * k) = 2 * π * k / (2 * k + 1) := by
  refine le_antisymm ?_ (le_caraNum_circle_even k)
  have h := caraNum_le_of_code (d := 1) (n := 2 * k) (by omega)
    (projCode_circle (m := 2 * k + 1) (by omega))
  have hk' : (0 : ℝ) < 2 * k + 1 := by positivity
  refine h.trans (le_of_eq ?_)
  push_cast
  field_simp
  ring

/-- Remark 4.2 of arXiv:2106.14677, the circle in odd degree, lower bound:
`c_{2k+1}(S¹) ≥ 2πk/(2k+1)`. -/
theorem le_caraNum_circle_odd (k : ℕ) : 2 * π * k / (2 * k + 1) ≤ caraNum 1 (2 * k + 1) :=
  (le_caraNum_circle_even k).trans (caraNum_le_caraNum_succ 1 (2 * k))

/-- Remark 4.2 of arXiv:2106.14677, the circle: `c_{2k+1}(S¹) = 2πk/(2k+1)`. -/
theorem remark_4_2_circle (k : ℕ) :
    caraNum 1 (2 * k + 1) = 2 * π * k / (2 * k + 1) :=
  le_antisymm (caraNum_circle_odd_le k) (le_caraNum_circle_odd k)

/-! ### Odd spheres -/

/-- Remark 4.2 of arXiv:2106.14677, the bound cited from arXiv:1907.06276:
`c_{2kd+2d−1}(S^{2d−1}) ≤ 2πk/(2k+1)` for `d ≥ 1`. -/
theorem remark_4_2_odd_sphere (k : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    caraNum (2 * d - 1) (2 * k * d + 2 * d - 1) ≤ 2 * π * k / (2 * k + 1) :=
  (caraNum_le_cnk (2 * d - 1) (2 * k * d + 2 * d - 1)).trans (cnk_sphere_odd_le k hd)

/-- Remark 4.2 of arXiv:2106.14677, the comparison with the 600-cell bound:
`c₅₉(S³) ≤ π − π/29`, from the cited odd-sphere bound with `d = 2` and `k = 14`. -/
theorem remark_4_2_hexacosichoron_circles : caraNum 3 59 ≤ π - π / 29 := by
  have h := remark_4_2_odd_sphere 14 (d := 2) (by norm_num)
  convert h using 1; norm_num; ring

/-! ### The comparison of the two bounds -/

/-- Remark 4.2 of arXiv:2106.14677, the earlier bound: for `e ≥ 1` and every `k` with
`m ≤ 2ke + 2e − 1`, the bound of arXiv:1907.06276 and the monotonicity of `c_m` give
`c_m(S^{2e−1}) ≤ 2πk/(2k+1)`. -/
theorem remark_4_2_abf_bound {e m : ℕ} (he : 1 ≤ e) (k : ℕ) (hk : m ≤ 2 * k * e + 2 * e - 1) :
    caraNum (2 * e - 1) m ≤ 2 * π * k / (2 * k + 1) :=
  (monotone_nat_of_le_succ (caraNum_le_caraNum_succ (2 * e - 1)) hk).trans
    (remark_4_2_odd_sphere k he)

/-- Remark 4.2 of arXiv:2106.14677, what the earlier bound gives: for every `k` admissible in
`remark_4_2_abf_bound`, the resulting lower bound `π − 2πk/(2k+1)` for `π − c_m(S^{2e−1})` is at
most `2eπ/(m + 1)`, that is, of order `1/m`; for `d = 2e` and `m = n^{d−2}` this is the
`Ω(1/n^{d−2})` of the remark. -/
theorem remark_4_2_abf_margin {e m : ℕ} (he : 1 ≤ e) (k : ℕ) (hk : m ≤ 2 * k * e + 2 * e - 1) :
    π - 2 * π * k / (2 * k + 1) ≤ 2 * e * π / (m + 1) := by
  have hk' : (m : ℝ) + 1 ≤ 2 * e * (2 * k + 1) := by
    have : m + 1 ≤ 2 * e * (2 * k + 1) := by
      have : m + 1 ≤ 2 * k * e + 2 * e := by omega
      nlinarith
    exact_mod_cast this
  have h1 : (0 : ℝ) < 2 * k + 1 := by positivity
  have h2 : (0 : ℝ) < m + 1 := by positivity
  have hpi : π - 2 * π * k / (2 * k + 1) = π / (2 * k + 1) := by
    field_simp
    ring
  rw [hpi, div_le_div_iff₀ h1 h2]
  nlinarith [Real.pi_pos]

/-- Remark 4.2 of arXiv:2106.14677, "substantially improves": for even `d = 2e ≥ 6` and
`n ≥ 4e`, the lower bound `π − c_{n^{d−2}}(S^{d−1}) ≥ 1/(dn²)` from the codes `S_r` and
Corollary 4.1 is strictly larger than every lower bound `π − 2πk/(2k+1)` that the earlier bound of
arXiv:1907.06276 gives for `c_{n^{d−2}}(S^{d−1})`. -/
theorem remark_4_2_improves {e n : ℕ} (he : 3 ≤ e) (hn : 4 * e ≤ n) (k : ℕ)
    (hk : n ^ (2 * e - 2) ≤ 2 * k * e + 2 * e - 1) :
    π - 2 * π * k / (2 * k + 1) < 1 / ((2 * e : ℕ) * n ^ 2 : ℝ) ∧
      1 / ((2 * e : ℕ) * n ^ 2 : ℝ) ≤ π - caraNum (2 * e - 1) (n ^ (2 * e - 2)) := by
  refine ⟨(remark_4_2_abf_margin (by omega) k hk).trans_lt ?_, ?_⟩
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hn4 : (4 * e : ℝ) ≤ n := by exact_mod_cast hn
    have he0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
    have hpow : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ (2 * e - 2) :=
      pow_le_pow_right₀ hn1 (by omega)
    have hsq : (16 * e ^ 2 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hpi : π ≤ 4 := Real.pi_le_four
    have hkey : 4 * (e : ℝ) ^ 2 * π * n ^ 2 < (n : ℝ) ^ (2 * e - 2) + 1 := by
      have h4 : (n : ℝ) ^ 4 = n ^ 2 * n ^ 2 := by ring
      have hn2 : (0 : ℝ) < n ^ 2 := by positivity
      have h1 : 4 * (e : ℝ) ^ 2 * π * n ^ 2 ≤ 16 * e ^ 2 * n ^ 2 := by
        have := mul_le_mul_of_nonneg_left hpi (by positivity : (0 : ℝ) ≤ 4 * e ^ 2 * n ^ 2)
        nlinarith
      have h2 : (16 * e ^ 2 : ℝ) * n ^ 2 ≤ n ^ 2 * n ^ 2 :=
        mul_le_mul_of_nonneg_right hsq hn2.le
      linarith
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have h := remark_4_2_lattice_asymptotic (d := 2 * e) (n := n) (by omega) (by omega)
    convert h using 3

end ProjectiveCodes
