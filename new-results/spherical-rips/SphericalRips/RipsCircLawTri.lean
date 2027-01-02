import SphericalRips.RipsCircLawAct
import SphericalRips.RipsLawInit
import SphericalRips.RipsSymCircle

/-!
# The regular triangle laws on the circle

Manuscript, Proposition `prop:circle`: *for `N ≥ 3` the space `C_N(u₃)` is the circle
`SO(2)/C₃` of regular triangle laws.* In the non-merging law spaces `C'_N` of the circle the
space `C_N(u₃)` also contains laws with split weights, and the statement becomes a homotopy
equivalence with an explicit, rotation-equivariant map from `K ⧸ C₃` (`K ≅ SO(2)` the rotations
about the pole of `S²`, `C₃` its subgroup of order three). The name `C'_N` is used for the circle
case to avoid a clash with the manuscript's `B'_N`, which denotes a different space of laws on
`S²`.

* `triLab z`: the regular triangle `z · {1, ω, ω²}` with labeled vertices;
* `triHomeo : K ⧸ C₃ ≃ₜ Q₁`: the regular triangles inscribed in the circle (the library's
  `SimplexSpace 1`) form the circle `K ⧸ C₃`;
* `triIncl : K ⧸ C₃ → C_N(b)` (for `-cos b ≥ 1/2`): the uniform law on the rotated triangle,
  `K`-equivariant (`triIncl_mul`), the orbit map of the law `triBase` fixed by `C₃`
  (`triIncl_eq_smul`, `triBase_fixed`);
* `triangle_hequiv_crit`: `triIncl : K ⧸ C₃ → C_N(u₃)` is a homotopy equivalence (`N ≥ 3`);
* `triangle_hequiv`: the same at every bound `b ∈ [u₃, u₃ + ε]` (Proposition `prop:initial`).
-/

noncomputable section

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

open Finset Topology Real
open scoped RealInnerProductSpace

namespace SphericalRips.CircLaw

open SphericalRips.Law SphericalRips.Attach TopComb.Rips.Plateau
open SphericalRips.ModelHom (K angle C3 mem_C3 circleOf continuous_angle toK angle_toK
  re_sq_add_im_sq)

/-! ## The regular triangle in coordinates -/

section Coords

theorem sqrt_three_mul_self : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

theorem sqrt_three_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem eu2_eq_vec (v : Eu 2) : v = !₂[v 0, v 1] := eu2_ext (by simp) (by simp)

theorem poly_three_zero : poly 3 0 = !₂[1, 0] := by simp [poly, polyZ]

theorem poly_three_one : poly 3 1 = !₂[-1 / 2, √3 / 2] := by
  have e : (2 : ℝ) * π * ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ) = π - π / 3 := by push_cast; ring
  have h1 : ((1 : Fin 3).val : ℤ) = 1 := rfl
  rw [poly, h1, polyZ, e, cos_pi_sub, sin_pi_sub, cos_pi_div_three, sin_pi_div_three]
  congr 1; norm_num

theorem poly_three_two : poly 3 2 = !₂[-1 / 2, -(√3 / 2)] := by
  have e : (2 : ℝ) * π * ((2 : ℤ) : ℝ) / ((3 : ℕ) : ℝ) = π / 3 + π := by push_cast; ring
  have h1 : ((2 : Fin 3).val : ℤ) = 2 := rfl
  rw [poly, h1, polyZ, e, cos_add_pi, sin_add_pi, cos_pi_div_three, sin_pi_div_three]
  congr 1; norm_num

theorem poly_three_sum : poly 3 0 + poly 3 1 + poly 3 2 = 0 := by
  rw [poly_three_zero, poly_three_one, poly_three_two]
  refine eu2_ext ?_ ?_ <;> simp <;> ring

theorem inner_poly_three {i j : Fin 3} (h : i ≠ j) : ⟪poly 3 i, poly 3 j⟫ = -1 / 2 := by
  have e := sqrt_three_mul_self
  have e2 := sqrt_three_sq
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl h
    | (simp [poly_three_zero, poly_three_one, poly_three_two, inner_two]; try nlinarith [e, e2])

/-- The cube roots of unity, `ω^j` with coordinates those of the vertex `j` of the triangle. -/
def cw (j : Fin 3) : Circle :=
  circleOf (poly 3 j 0) (poly 3 j 1)
    (by rw [← norm_sq_eu2, show ‖poly 3 j‖ = 1 from norm_polyZ 3 _]; norm_num)

theorem circleOf_re (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : (circleOf a b h : ℂ).re = a := rfl

theorem circleOf_im (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : (circleOf a b h : ℂ).im = b := rfl

theorem cw_re (j : Fin 3) : (cw j : ℂ).re = poly 3 j 0 := rfl

theorem cw_im (j : Fin 3) : (cw j : ℂ).im = poly 3 j 1 := rfl

theorem circle_ext_coords {z w : Circle} (h1 : (z : ℂ).re = (w : ℂ).re)
    (h2 : (z : ℂ).im = (w : ℂ).im) : z = w :=
  Circle.ext (Complex.ext h1 h2)

/-- The rotation `circRot z` applied to `(1, 0)`. -/
theorem rot_circRot_e0 (z : Circle) :
    rot 2 (circRot z) (poly 3 0) = !₂[(z : ℂ).re, (z : ℂ).im] := by
  rw [rot_circRot_apply, poly_three_zero]; simp

/-- **The rotations by the cube roots of unity permute the vertices**: `ω^j · v_i = v_{i+j}`. -/
theorem rot_cw_poly (i j : Fin 3) : rot 2 (circRot (cw j)) (poly 3 i) = poly 3 (i + j) := by
  have e := sqrt_three_mul_self
  have e2 := sqrt_three_sq
  rw [rot_circRot_apply, cw_re, cw_im]
  fin_cases i <;> fin_cases j <;> refine eu2_ext ?_ ?_
  all_goals (simp [poly_three_zero, poly_three_one, poly_three_two]; try nlinarith [e, e2])

theorem rot_circRot_mul (z w : Circle) (v : Eu 2) :
    rot 2 (circRot (z * w)) v = rot 2 (circRot z) (rot 2 (circRot w) v) := by
  rw [map_mul, map_mul]; rfl

theorem circle_eq_of_rot_e0 {z w : Circle}
    (h : rot 2 (circRot z) (poly 3 0) = rot 2 (circRot w) (poly 3 0)) : z = w := by
  rw [rot_circRot_e0, rot_circRot_e0] at h
  have h0 := congrArg (fun v : Eu 2 => v 0) h
  have h1 := congrArg (fun v : Eu 2 => v 1) h
  simp at h0 h1
  exact circle_ext_coords h0 h1

theorem cw_zero : cw 0 = 1 := circle_ext_coords (by simp [cw_re, poly_three_zero])
  (by simp [cw_im, poly_three_zero])

/-- **The cube roots of unity.** -/
theorem pow_three_eq_one_iff (w : Circle) : w ^ 3 = 1 ↔ ∃ j, w = cw j := by
  have hn := re_sq_add_im_sq w
  have e := sqrt_three_mul_self
  constructor
  · intro hw
    have hc : ((w : ℂ)) ^ 3 = 1 := by
      have := congrArg (fun u : Circle => (u : ℂ)) hw
      simpa using this
    have hre := congrArg Complex.re hc
    have him := congrArg Complex.im hc
    simp [pow_succ, Complex.mul_re, Complex.mul_im] at hre him
    set x := (w : ℂ).re
    set y := (w : ℂ).im
    have hy : y * (3 * x ^ 2 - y ^ 2) = 0 := by linear_combination him
    rcases mul_eq_zero.1 hy with hy0 | hy0
    · have hx : x = 1 := by
        have hx2 : x ^ 2 = 1 := by rw [hy0] at hn; linarith
        have : x ^ 3 = 1 := by rw [hy0] at hre; linear_combination hre
        nlinarith
      exact ⟨0, circle_ext_coords (by rw [cw_re, poly_three_zero]; simpa using hx)
        (by rw [cw_im, poly_three_zero]; simpa using hy0)⟩
    · have hx2 : x ^ 2 = 1 / 4 := by nlinarith
      have hx : x = -1 / 2 := by
        have : x * (-8 * x ^ 2) = 1 := by nlinarith
        rw [hx2] at this; linarith
      have hy2 : (y - √3 / 2) * (y + √3 / 2) = 0 := by nlinarith
      rcases mul_eq_zero.1 hy2 with h | h
      · exact ⟨1, circle_ext_coords (by rw [cw_re, poly_three_one]; simpa using hx)
          (by rw [cw_im, poly_three_one]; simp; linarith)⟩
      · exact ⟨2, circle_ext_coords (by rw [cw_re, poly_three_two]; simpa using hx)
          (by rw [cw_im, poly_three_two]; simp; linarith)⟩
  · rintro ⟨j, rfl⟩
    refine circle_eq_of_rot_e0 ?_
    rw [pow_succ, pow_succ, pow_one, rot_circRot_mul, rot_circRot_mul, map_one, map_one]
    rw [rot_cw_poly, rot_cw_poly, rot_cw_poly]
    congr 1
    fin_cases j <;> rfl

end Coords

/-! ## Labeled regular triangles -/

section Tri

/-- The vertex `i` of the regular triangle rotated by `z`. -/
def triVec (z : Circle) (i : Fin 3) : Eu 2 := rot 2 (circRot z) (poly 3 i)

theorem norm_triVec (z : Circle) (i : Fin 3) : ‖triVec z i‖ = 1 := by
  rw [triVec, norm_rot]; exact norm_polyZ 3 _

theorem triVec_mul (z w : Circle) (i : Fin 3) :
    triVec (z * w) i = rot 2 (circRot z) (triVec w i) := by
  exact rot_circRot_mul z w _

theorem triVec_cw (z : Circle) (i j : Fin 3) : triVec (z * cw j) i = triVec z (i + j) := by
  rw [triVec_mul, triVec, rot_cw_poly]; rfl

theorem inner_triVec (z : Circle) {i j : Fin 3} (h : i ≠ j) :
    ⟪triVec z i, triVec z j⟫ = -1 / 2 := by
  rw [triVec, triVec, inner_rot, inner_poly_three h]

theorem triVec_sum (z : Circle) : triVec z 0 + triVec z 1 + triVec z 2 = 0 := by
  simp only [triVec, ← map_add, poly_three_sum, map_zero]

/-- **The regular triangle rotated by `z`**, with labeled vertices. -/
def triLab (z : Circle) : LabelledSimplex 1 (Fin (1 + 2)) :=
  ⟨fun i => ⟨triVec z i, mem_sphere_zero_iff_norm.2 (norm_triVec z i)⟩, fun i j hij => by
    change ⟪triVec z i, triVec z j⟫ = _
    rw [inner_triVec z hij]; norm_num⟩

theorem triLab_vertex (z : Circle) (i : Fin 3) : ((triLab z).vertex i : Eu 2) = triVec z i := rfl

theorem continuous_triVec (i : Fin 3) : Continuous fun z : Circle => triVec z i := by
  unfold triVec
  exact (continuous_rot_apply (m := 2)).comp (f := fun z : Circle => (circRot z, poly 3 i))
    (continuous_circRot.prodMk continuous_const)

theorem continuous_triLab : Continuous triLab := by
  apply continuous_induced_rng.2
  exact continuous_pi fun i => Continuous.subtype_mk (continuous_triVec i) _

/-- The uniform law on the rotated triangle. -/
def triLaw (z : Circle) : SimplexSpace 1 := LabelledSimplex.law (card_fin_vert 1) (triLab z)

theorem continuous_triLaw : Continuous triLaw :=
  (LabelledSimplex.continuous_law (card_fin_vert 1)).comp continuous_triLab

theorem law_perm (σ : Equiv.Perm (Fin (1 + 2))) (b : LabelledSimplex 1 (Fin (1 + 2))) :
    LabelledSimplex.law (card_fin_vert 1) (((σ, 1) : Equiv.Perm (Fin (1 + 2)) × ℤˣ) • b) =
      LabelledSimplex.law (card_fin_vert 1) b := by
  rw [LabelledSimplex.law_smul, one_smul]

theorem triLaw_cw (z : Circle) (j : Fin 3) : triLaw (z * cw j) = triLaw z := by
  have : triLab (z * cw j) = (((Equiv.addRight j).symm, 1) : Equiv.Perm (Fin (1 + 2)) × ℤˣ) •
      triLab z := by
    refine LabelledSimplex.ext fun i => Subtype.ext ?_
    rw [LabelledSimplex.vertex_smul]
    change triVec (z * cw j) i = ((1 : ℤˣ) • (triLab z).vertex _ : Eu 2)
    rw [one_smul, triVec_cw]
    rfl
  rw [triLaw, this, law_perm]; rfl

theorem triLaw_eq_iff (z w : Circle) : triLaw z = triLaw w ↔ ∃ j, w = z * cw j := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := LabelledSimplex.exists_perm_smul_eq (card_fin_vert 1) h
    have h0 := congrArg (fun b : LabelledSimplex 1 (Fin (1 + 2)) => ((b.vertex 0 : Eu 2))) hσ
    simp only [LabelledSimplex.vertex_smul, one_smul] at h0
    set j := σ⁻¹ 0
    change triVec w j = triVec z 0 at h0
    have h1 : triVec w j = rot 2 (circRot (w * cw j)) (poly 3 0) := by
      rw [← triVec, triVec_cw, zero_add]
    rw [h1, triVec, rot_circRot_e0, rot_circRot_e0] at h0
    have hre := congrArg (fun v : Eu 2 => v 0) h0
    have him := congrArg (fun v : Eu 2 => v 1) h0
    simp at hre him
    have hzw : z = w * cw j := circle_ext_coords hre.symm him.symm
    refine ⟨-j, ?_⟩
    have hinv : cw j * cw (-j) = 1 := by
      refine circle_eq_of_rot_e0 ?_
      rw [rot_circRot_mul, map_one, map_one]
      rw [rot_cw_poly, rot_cw_poly]
      congr 1
      simp
    rw [hzw, mul_assoc, hinv, mul_one]
  · rintro ⟨j, rfl⟩
    exact (triLaw_cw z j).symm

end Tri

/-! ## The circle of regular triangles -/

section Homeo

/-- The second vertex of a regular triangle in the plane, given the first. -/
theorem triangle_second (a b c d : ℝ) (hn0 : a ^ 2 + b ^ 2 = 1) (hn1 : c ^ 2 + d ^ 2 = 1)
    (h01 : a * c + b * d = -1 / 2) :
    (c = a * (-1 / 2) - b * (√3 / 2) ∧ d = b * (-1 / 2) + a * (√3 / 2)) ∨
      (c = a * (-1 / 2) - b * (-(√3 / 2)) ∧ d = b * (-1 / 2) + a * (-(√3 / 2))) := by
  have hs2 : (a * d - b * c) ^ 2 = 3 / 4 := by
    linear_combination (c ^ 2 + d ^ 2) * hn0 + hn1 - (a * c + b * d - 1 / 2) * h01
  have hc : c = a * (-1 / 2) - b * (a * d - b * c) := by
    linear_combination (-c) * hn0 + a * h01
  have hd : d = b * (-1 / 2) + a * (a * d - b * c) := by
    linear_combination (-d) * hn0 + b * h01
  have hs : (a * d - b * c - √3 / 2) * (a * d - b * c + √3 / 2) = 0 := by
    linear_combination hs2 - sqrt_three_sq / 4
  rcases mul_eq_zero.1 hs with h | h
  · left
    have h' : a * d - b * c = √3 / 2 := by linarith
    exact ⟨by rw [← h']; exact hc, by rw [← h']; exact hd⟩
  · right
    have h' : a * d - b * c = -(√3 / 2) := by linarith
    exact ⟨by rw [← h']; exact hc, by rw [← h']; exact hd⟩

theorem triVec_circleOf (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) (i : Fin 3) :
    triVec (circleOf a b h) i =
      !₂[a * poly 3 i 0 - b * poly 3 i 1, b * poly 3 i 0 + a * poly 3 i 1] := by
  rw [triVec, rot_circRot_apply, circleOf_re, circleOf_im]

/-- The law of the triangle of a rotation about the pole. -/
def triLawK (k : K) : SimplexSpace 1 := triLaw (angle k)

theorem triLawK_eq_iff (a b : K) : triLawK a = triLawK b ↔ a⁻¹ * b ∈ C3 := by
  rw [triLawK, triLawK, triLaw_eq_iff, mem_C3, map_mul, map_inv, pow_three_eq_one_iff]
  constructor
  · rintro ⟨j, hj⟩; exact ⟨j, by rw [hj]; group⟩
  · rintro ⟨j, hj⟩; exact ⟨j, by rw [← hj]; group⟩

/-- The regular triangle of a coset of `C₃`. -/
def triMapFun : K ⧸ C3 → SimplexSpace 1 :=
  Quotient.lift triLawK fun a b hab => (triLawK_eq_iff a b).2 (QuotientGroup.leftRel_apply.1 hab)

theorem triMapFun_mk (k : K) : triMapFun (QuotientGroup.mk k) = triLawK k := rfl

theorem continuous_triMapFun : Continuous triMapFun :=
  continuous_quot_lift _ (continuous_triLaw.comp continuous_angle)

theorem triMapFun_injective : Function.Injective triMapFun := by
  intro x y h
  induction x using QuotientGroup.induction_on with
  | H a =>
  induction y using QuotientGroup.induction_on with
  | H b =>
  exact QuotientGroup.eq.2 ((triLawK_eq_iff a b).1 h)

theorem triMapFun_surjective : Function.Surjective triMapFun := by
  intro P
  obtain ⟨B, rfl⟩ := LabelledSimplex.law_surjective (card_fin_vert 1) P
  set v0 : Eu 2 := (B.vertex 0).1
  set v1 : Eu 2 := (B.vertex 1).1
  set v2 : Eu 2 := (B.vertex 2).1
  have hn0 : v0 0 ^ 2 + v0 1 ^ 2 = 1 := by rw [← norm_sq_eu2]; simp [v0]
  have hn1 : v1 0 ^ 2 + v1 1 ^ 2 = 1 := by rw [← norm_sq_eu2]; simp [v1]
  have h01 : v0 0 * v1 0 + v0 1 * v1 1 = -1 / 2 := by
    rw [← inner_eu2]
    have := B.inner_vertex (show (0 : Fin (1 + 2)) ≠ 1 by decide)
    change ⟪v0, v1⟫ = _ at this
    rw [this]; norm_num
  have hsum : v0 + v1 + v2 = 0 := by
    have := LabelledSimplex.sum_vertex (card_fin_vert 1) B
    rw [Fin.sum_univ_three] at this; exact this
  have key := triangle_second (v0 0) (v0 1) (v1 0) (v1 1) hn0 hn1 h01
  refine ⟨QuotientGroup.mk (toK (circleOf (v0 0) (v0 1) hn0)), ?_⟩
  rw [triMapFun_mk, triLawK, angle_toK]
  have ht0 : triVec (circleOf (v0 0) (v0 1) hn0) 0 = v0 := by
    rw [triVec_circleOf, poly_three_zero]; refine eu2_ext ?_ ?_ <;> simp
  rcases key with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · have ht1 : triVec (circleOf (v0 0) (v0 1) hn0) 1 = v1 := by
      rw [triVec_circleOf, poly_three_one]; refine eu2_ext ?_ ?_ <;> simp <;> linarith
    have ht2 : triVec (circleOf (v0 0) (v0 1) hn0) 2 = v2 := by
      have h1 := triVec_sum (circleOf (v0 0) (v0 1) hn0)
      rw [ht0, ht1] at h1
      have : v0 + v1 + triVec (circleOf (v0 0) (v0 1) hn0) 2 = v0 + v1 + v2 := by
        rw [h1, hsum]
      exact add_left_cancel this
    have hB : triLab (circleOf (v0 0) (v0 1) hn0) = B := by
      refine LabelledSimplex.ext fun i => Subtype.ext ?_
      fin_cases i
      · exact ht0
      · exact ht1
      · exact ht2
    rw [← hB]; rfl
  · have ht2 : triVec (circleOf (v0 0) (v0 1) hn0) 2 = v1 := by
      rw [triVec_circleOf, poly_three_two]; refine eu2_ext ?_ ?_ <;> simp <;> linarith
    have ht1 : triVec (circleOf (v0 0) (v0 1) hn0) 1 = v2 := by
      have h1 := triVec_sum (circleOf (v0 0) (v0 1) hn0)
      rw [ht0, ht2] at h1
      have h2 : v0 + triVec (circleOf (v0 0) (v0 1) hn0) 1 + v1 = v0 + v1 + v2 := by
        rw [h1, hsum]
      have : v0 + v1 + triVec (circleOf (v0 0) (v0 1) hn0) 1 = v0 + v1 + v2 := by
        rw [← h2]; abel
      exact add_left_cancel this
    have hB : (((Equiv.swap (1 : Fin (1 + 2)) 2), 1) : Equiv.Perm (Fin (1 + 2)) × ℤˣ) •
        triLab (circleOf (v0 0) (v0 1) hn0) = B := by
      refine LabelledSimplex.ext fun i => Subtype.ext ?_
      rw [LabelledSimplex.vertex_smul, one_smul]
      fin_cases i
      · exact ht0
      · exact ht2
      · exact ht1
    rw [← hB, law_perm]; rfl

/-- **The regular triangles inscribed in the circle form the circle `K ⧸ C₃`.** -/
def triHomeo : K ⧸ C3 ≃ₜ SimplexSpace 1 :=
  continuous_triMapFun.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨triMapFun_injective, triMapFun_surjective⟩)

theorem triHomeo_mk (k : K) : triHomeo (QuotientGroup.mk k) = triLaw (angle k) := rfl

end Homeo

/-! ## The triangle laws in the circle law spaces -/

section Incl

variable {N : ℕ} {α : ℝ}

/-- The homeomorphism `K ⧸ C₃ ≃ₜ Q₁` as a continuous map. -/
def triMapC : C(K ⧸ C3, SimplexSpace 1) := ⟨triHomeo, triHomeo.continuous⟩

/-- **The regular triangle laws** `K ⧸ C₃ → C_N(b)` (for `-cos b ≥ 1/2`, `N ≥ 3`): the uniform
law on the regular triangle `angle(k) · {1, ω, ω²}`. -/
def triIncl (hN : 3 ≤ N) (hα : 1 / (((1 : ℕ) : ℝ) + 1) ≤ α) :
    C(K ⧸ C3, BLaw 2 N α fun _ => True) :=
  (simplexIncl (n := 1) (by omega : 1 + 2 ≤ N) hα).comp triMapC

theorem triIncl_mk (hN : 3 ≤ N) (hα : 1 / (((1 : ℕ) : ℝ) + 1) ≤ α) (k : K) :
    triIncl hN hα (QuotientGroup.mk k) =
      BLaw.mk (simplexLab (n := 1) (by omega : 1 + 2 ≤ N) hα (triLab (angle k))) := by
  change simplexIncl _ hα (LabelledSimplex.law (card_fin_vert 1) (triLab (angle k))) = _
  exact simplexIncl_law _ hα _

theorem simplexLab_triLab_mul (hN' : 1 + 2 ≤ N) (hα : 1 / (((1 : ℕ) : ℝ) + 1) ≤ α)
    (z w : Circle) :
    simplexLab hN' hα (triLab (z * w)) = rotLabC (circRot z) (simplexLab hN' hα (triLab w)) := by
  refine Subtype.ext (Prod.ext (funext fun j => ?_) rfl)
  change (simplexTup (N := N) (triLab (z * w))).1 j =
    rot 2 (circRot z) ((simplexTup (N := N) (triLab w)).1 j)
  simp only [simplexTup]
  split_ifs <;> exact triVec_mul z w _

/-- **The triangle laws are `K`-equivariant**: `triIncl [k k'] = k • triIncl [k']`. -/
theorem triIncl_mul (hN : 3 ≤ N) (hα : 1 / (((1 : ℕ) : ℝ) + 1) ≤ α) (k k' : K) :
    triIncl hN hα (QuotientGroup.mk (k * k')) = k • triIncl hN hα (QuotientGroup.mk k') := by
  rw [triIncl_mk, triIncl_mk, kSmul_mk, map_mul, simplexLab_triLab_mul]
  rfl

/-- The uniform law on the standard regular triangle `{1, ω, ω²}`. -/
def triBase (hN : 3 ≤ N) (hα : 1 / (((1 : ℕ) : ℝ) + 1) ≤ α) : BLaw 2 N α fun _ => True :=
  triIncl hN hα (QuotientGroup.mk 1)

/-- **`triIncl` is the orbit map of `triBase`.** -/
theorem triIncl_eq_smul (hN : 3 ≤ N) (hα : 1 / (((1 : ℕ) : ℝ) + 1) ≤ α) (k : K) :
    triIncl hN hα (QuotientGroup.mk k) = k • triBase hN hα := by
  rw [triBase, ← triIncl_mul, mul_one]

/-- **`triBase` is fixed by `C₃`.** -/
theorem triBase_fixed (hN : 3 ≤ N) (hα : 1 / (((1 : ℕ) : ℝ) + 1) ≤ α) {c : K} (hc : c ∈ C3) :
    c • triBase hN hα = triBase hN hα := by
  rw [← triIncl_eq_smul, triBase]
  congr 1
  exact QuotientGroup.eq.2 (by simpa using inv_mem hc)

theorem mono_comp_triIncl (hN : 3 ≤ N) (hα : 1 / (((1 : ℕ) : ℝ) + 1) ≤ α) {α' : ℝ}
    (h : α ≤ α') : (BLaw.mono h).comp (triIncl hN hα) = triIncl hN (hα.trans h) := by
  rw [triIncl, triIncl, ← ContinuousMap.comp_assoc, mono_comp_simplexIncl]

theorem pad_comp_triIncl (hN : 3 ≤ N) (hα : 1 / (((1 : ℕ) : ℝ) + 1) ≤ α)
    (hαb : BandParam 2 α) :
    (BLaw.pad hαb).comp (triIncl hN hα) = triIncl (N := N + 1) (by omega) hα := by
  rw [triIncl, triIncl, ← ContinuousMap.comp_assoc]
  exact congrArg (fun f => ContinuousMap.comp f triMapC)
    (pad_comp_simplexIncl (n := 1) (by omega) hα hαb)

end Incl

/-! ## The triangle laws near `u₃` -/

/-- **`C_N(u₃)` is the circle of regular triangle laws** (Proposition `prop:circle`, first
assertion): for `N ≥ 3`, `triIncl : K ⧸ C₃ → C_N(u₃)` is a homotopy equivalence. -/
theorem triangle_hequiv_crit {N : ℕ} (hN : 3 ≤ N) :
    ∃ e : ContinuousMap.HomotopyEquiv (K ⧸ C3) (BLaw 2 N (-cos (zeta 1)) fun _ => True),
      e.toFun = triIncl hN (le_neg_cos_zeta 1) :=
  ⟨triHomeo.toHomotopyEquiv.trans (simplexHEquivCrit (n := 1) (by omega)), by
    change (simplexIncl _ (le_neg_cos_zeta 1)).comp triMapC = _; rfl⟩

/-- **The triangle laws slightly above `u₃`** (Proposition `prop:initial` on the circle): there is
`ε > 0` such that `triIncl : K ⧸ C₃ → C_N(b)` is a homotopy equivalence for every
`b ∈ [u₃, u₃ + ε]` and every `N ≥ 3`. -/
theorem triangle_hequiv :
    ∃ ε > 0, zeta 1 + ε < π ∧ ∀ b (hb : zeta 1 ≤ b), b ≤ zeta 1 + ε → ∀ (hbπ : b ≤ π) (N : ℕ)
      (hN : 3 ≤ N), ∃ e : ContinuousMap.HomotopyEquiv (K ⧸ C3) (BLaw 2 N (-cos b) fun _ => True),
        e.toFun = triIncl hN (one_div_le_neg_cos hb hbπ) := by
  obtain ⟨ε, hε, hεπ, h⟩ := bLaw_initial (n := 1) le_rfl
  refine ⟨ε, hε, hεπ, fun b hb hbε hbπ N hN => ?_⟩
  obtain ⟨e, he⟩ := h b hb hbε hbπ N (by omega)
  refine ⟨triHomeo.toHomotopyEquiv.trans e, ?_⟩
  change e.toFun.comp triMapC = _
  rw [he]; rfl

end SphericalRips.CircLaw
