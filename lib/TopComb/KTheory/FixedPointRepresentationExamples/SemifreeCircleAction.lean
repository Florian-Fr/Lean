module

public import TopComb.TransformationGroups.InvolutionFixedDegrees
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

/-!
# A semifree circle action on `S² × S⁵` with fixed point set `S¹ + S⁵`

Let `S²` be the unit sphere of `ℝ × ℂ` and `S⁵` the unit sphere of `ℂ² × ℂ`. For `(a, b) ∈ S²` the
matrix `P = ½ [[1 + a, b], [b̄, 1 - a]]` is the projection of `ℂ²` onto a line, and every line of
`ℂ²` occurs once: `S²` is the projective line with its tautological line bundle. The circle group
acts on `S² × S⁵` by

`t ((a, b), (v, w)) = ((a, t b), (diag(t, 1) (t⁻¹ P v + (1 - P) v), w))`.

This action is smooth and semifree. Over the pole `a = 1` it is trivial on `S⁵`, and over the pole
`a = -1` it is the action `(v₁, v₂, w) ↦ (t v₁, t⁻¹ v₂, w)` with the fixed circle `v = 0`. Hence the
fixed point set is the disjoint union of `S⁵` and `S¹`.

* `TopComb.semifreeCircleAction`: the action;
* `TopComb.contMDiffSMul_semifreeCircleAction`, `TopComb.semifree_semifreeCircleAction`: it is
  smooth and semifree;
* `TopComb.nonempty_fixedPoints_semifreeCircleAction_homeomorph`: the fixed point set;
* `TopComb.exists_finrank_fixedTangentSubspace_semifreeCircleAction`: the fixed point set has the
  dimensions `1` and `5` at two suitable fixed points.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups*, Exercise VI.13 (p. 367).
-/

noncomputable section

open Set Topology Function Metric Module MulAction
open scoped Manifold ContDiff ComplexConjugate

namespace TopComb

/-! ### The formula in complex coordinates -/

section Algebra

variable {t s r q a b b' v w v' w' : ℂ}

/-- The norm of `diag(t, 1) (t⁻¹ P + 1 - P) (v, w)`: here `s`, `b'`, `v'`, `w'` stand for the
conjugates of `t`, `b`, `v`, `w`. -/
theorem projectionTwist_normSq (ht : t * s = 1) (hb : a ^ 2 + b * b' = 1) :
    (t * v + (1 - t) / 2 * ((1 + a) * v + b * w)) *
        (s * v' + (1 - s) / 2 * ((1 + a) * v' + b' * w')) +
      (w + (s - 1) / 2 * (b' * v + (1 - a) * w)) *
        (w' + (t - 1) / 2 * (b * v' + (1 - a) * w')) = v * v' + w * w' := by
  have h1 : ((1 + a) * v + b * w) * ((1 + a) * v' + b' * w') +
      (b' * v + (1 - a) * w) * (b * v' + (1 - a) * w') =
        2 * (v' * ((1 + a) * v + b * w) + w' * (b' * v + (1 - a) * w)) := by
    linear_combination (v * v' + w * w') * hb
  linear_combination (v * v' - (v * ((1 + a) * v' + b' * w') + v' * ((1 + a) * v + b * w)) / 2 +
    (((1 + a) * v + b * w) * ((1 + a) * v' + b' * w') +
      (b' * v + (1 - a) * w) * (b * v' + (1 - a) * w')) / 4) * ht + (2 - t - s) / 4 * h1

/-- The first coordinate of the composition of two transformations. -/
theorem projectionTwist_comp_fst (ht : t * s = 1) (hb : a ^ 2 + b * b' = 1) :
    r * (t * v + (1 - t) / 2 * ((1 + a) * v + b * w)) + (1 - r) / 2 *
        ((1 + a) * (t * v + (1 - t) / 2 * ((1 + a) * v + b * w)) +
          t * b * (w + (s - 1) / 2 * (b' * v + (1 - a) * w))) =
      r * t * v + (1 - r * t) / 2 * ((1 + a) * v + b * w) := by
  linear_combination (1 - r) / 2 * ((1 - t) / 2 * v * hb + b / 2 * (b' * v + (1 - a) * w) * ht)

/-- The second coordinate of the composition of two transformations. -/
theorem projectionTwist_comp_snd (ht : t * s = 1) (hb : a ^ 2 + b * b' = 1) :
    w + (s - 1) / 2 * (b' * v + (1 - a) * w) + (q - 1) / 2 *
        (s * b' * (t * v + (1 - t) / 2 * ((1 + a) * v + b * w)) +
          (1 - a) * (w + (s - 1) / 2 * (b' * v + (1 - a) * w))) =
      w + (q * s - 1) / 2 * (b' * v + (1 - a) * w) := by
  linear_combination (q - 1) / 2 * ((s - 1) / 2 * w * hb +
    (b' * v - b' * ((1 + a) * v + b * w) / 2) * ht)

end Algebra

/-! ### The action on the Euclidean spaces -/

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "E₆" => EuclideanSpace ℝ (Fin 6)

/-- The complex number `x₁ + i x₂` of a vector `(x₀, x₁, x₂)`. -/
def equatorCoord (x : E₃) : ℂ := ⟨x 1, x 2⟩

/-- The complex numbers `y_j + i y_{j+3}`, `j = 0, 1, 2`, of a vector `y ∈ ℝ⁶`. -/
def tripleCoord (y : E₆) (j : Fin 3) : ℂ := ⟨y (Fin.castAdd 3 j), y (Fin.natAdd 3 j)⟩

/-- The rotation `(a, b) ↦ (a, t b)` of `ℝ × ℂ = ℝ³`. -/
def equatorRotation (t : ℂ) (x : E₃) : E₃ :=
  !₂[x 0, (t * equatorCoord x : ℂ).re, (t * equatorCoord x : ℂ).im]

/-- The complex coordinates of the second component of the action. -/
def twistCoord (t : ℂ) (x : E₃) (y : E₆) : Fin 3 → ℂ :=
  ![t * tripleCoord y 0 + (1 - t) / 2 *
      ((1 + (x 0 : ℂ)) * tripleCoord y 0 + equatorCoord x * tripleCoord y 1),
    tripleCoord y 1 + (conj t - 1) / 2 *
      (conj (equatorCoord x) * tripleCoord y 0 + (1 - (x 0 : ℂ)) * tripleCoord y 1),
    tripleCoord y 2]

/-- The second component of the action. -/
def tripleTwist (t : ℂ) (x : E₃) (y : E₆) : E₆ :=
  WithLp.toLp 2 (Fin.append (fun j => (twistCoord t x y j).re) fun j => (twistCoord t x y j).im)

theorem equatorCoord_rotation (t : ℂ) (x : E₃) :
    equatorCoord (equatorRotation t x) = t * equatorCoord x := rfl

theorem equatorRotation_zero (t : ℂ) (x : E₃) : equatorRotation t x 0 = x 0 := rfl

theorem tripleCoord_tripleTwist (t : ℂ) (x : E₃) (y : E₆) (j : Fin 3) :
    tripleCoord (tripleTwist t x y) j = twistCoord t x y j :=
  Complex.ext
    (Fin.append_left (fun j => (twistCoord t x y j).re) (fun j => (twistCoord t x y j).im) j)
    (Fin.append_right (fun j => (twistCoord t x y j).re) (fun j => (twistCoord t x y j).im) j)

theorem ext_equatorCoord {x x' : E₃} (h0 : x 0 = x' 0) (h : equatorCoord x = equatorCoord x') :
    x = x' := by
  ext j
  fin_cases j
  · exact h0
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

theorem ext_tripleCoord {y y' : E₆} (h : ∀ j, tripleCoord y j = tripleCoord y' j) :
    y = y' := by
  ext j
  induction j using Fin.addCases (m := 3) (n := 3) with
  | left j => exact congrArg Complex.re (h j)
  | right j => exact congrArg Complex.im (h j)

theorem norm_sq_eq_equatorCoord (x : E₃) :
    ‖x‖ ^ 2 = x 0 ^ 2 + Complex.normSq (equatorCoord x) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, equatorCoord, Complex.normSq_mk]
  ring

theorem norm_sq_eq_tripleCoord (y : E₆) :
    ‖y‖ ^ 2 = Complex.normSq (tripleCoord y 0) + Complex.normSq (tripleCoord y 1) +
      Complex.normSq (tripleCoord y 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add (a := 3) (b := 3), Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [tripleCoord, Complex.normSq_mk]
  ring

theorem equator_equation {x : E₃} (hx : ‖x‖ = 1) :
    (x 0 : ℂ) ^ 2 + equatorCoord x * conj (equatorCoord x) = 1 := by
  rw [Complex.mul_conj, ← Complex.ofReal_pow, ← Complex.ofReal_add, ← norm_sq_eq_equatorCoord, hx]
  norm_num

theorem circle_mul_conj (t : Circle) : (t : ℂ) * conj (t : ℂ) = 1 := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]

theorem norm_equatorRotation (t : Circle) (x : E₃) : ‖equatorRotation t x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_equatorCoord,
    norm_sq_eq_equatorCoord, equatorCoord_rotation, equatorRotation_zero, map_mul,
    Circle.normSq_coe, one_mul]

theorem norm_tripleTwist (t : Circle) {x : E₃} (hx : ‖x‖ = 1) (y : E₆) :
    ‖tripleTwist t x y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_tripleCoord,
    norm_sq_eq_tripleCoord, tripleCoord_tripleTwist, tripleCoord_tripleTwist,
    tripleCoord_tripleTwist]
  refine congrArg (· + Complex.normSq (tripleCoord y 2)) ?_
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_add]
  simp only [← Complex.mul_conj]
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  refine Eq.trans ?_ (projectionTwist_normSq (circle_mul_conj t) (equator_equation hx))
  simp [twistCoord, h2]

theorem equatorRotation_mul (s t : ℂ) (x : E₃) :
    equatorRotation (s * t) x = equatorRotation s (equatorRotation t x) :=
  ext_equatorCoord rfl (by
    rw [equatorCoord_rotation, equatorCoord_rotation, equatorCoord_rotation, mul_assoc])

theorem tripleTwist_mul (s t : Circle) {x : E₃} (hx : ‖x‖ = 1) (y : E₆) :
    tripleTwist (s * t) x y = tripleTwist s (equatorRotation t x) (tripleTwist t x y) :=
  ext_tripleCoord fun j => by
    rw [tripleCoord_tripleTwist, tripleCoord_tripleTwist]
    have h1 := circle_mul_conj t
    have h2 := equator_equation hx
    fin_cases j
    · have h3 := projectionTwist_comp_fst (r := (s : ℂ)) (v := tripleCoord y 0)
        (w := tripleCoord y 1) h1 h2
      simpa [twistCoord, tripleCoord_tripleTwist, equatorCoord_rotation, equatorRotation_zero]
        using h3.symm
    · have h3 := projectionTwist_comp_snd (q := conj (s : ℂ)) (v := tripleCoord y 0)
        (w := tripleCoord y 1) h1 h2
      simpa [twistCoord, tripleCoord_tripleTwist, equatorCoord_rotation, equatorRotation_zero]
        using h3.symm
    · exact (tripleCoord_tripleTwist t x y 2).symm

theorem equatorRotation_one (x : E₃) : equatorRotation 1 x = x :=
  ext_equatorCoord rfl (by rw [equatorCoord_rotation, one_mul])

theorem tripleTwist_one (x : E₃) (y : E₆) : tripleTwist 1 x y = y :=
  ext_tripleCoord fun j => by
    rw [tripleCoord_tripleTwist]
    fin_cases j <;> simp [twistCoord]

/-! ### Smoothness -/

theorem contDiff_equatorCoord : ContDiff ℝ ∞ equatorCoord :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)

theorem contDiff_tripleCoord (j : Fin 3) : ContDiff ℝ ∞ fun y : E₆ => tripleCoord y j :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd 3 j)).contDiff.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd 3 j)).contDiff)

theorem contDiff_twistCoord (j : Fin 3) :
    ContDiff ℝ ∞ fun p : ℂ × E₃ × E₆ => twistCoord p.1 p.2.1 p.2.2 j := by
  have ht : ContDiff ℝ ∞ fun p : ℂ × E₃ × E₆ => p.1 := contDiff_fst
  have ht' : ContDiff ℝ ∞ fun p : ℂ × E₃ × E₆ => conj p.1 := Complex.conjCLE.contDiff.comp ht
  have hx : ContDiff ℝ ∞ fun p : ℂ × E₃ × E₆ => p.2.1 := contDiff_fst.comp contDiff_snd
  have ha : ContDiff ℝ ∞ fun p : ℂ × E₃ × E₆ => ((p.2.1 0 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hx)
  have hb : ContDiff ℝ ∞ fun p : ℂ × E₃ × E₆ => equatorCoord p.2.1 :=
    contDiff_equatorCoord.comp hx
  have hb' : ContDiff ℝ ∞ fun p : ℂ × E₃ × E₆ => conj (equatorCoord p.2.1) :=
    Complex.conjCLE.contDiff.comp hb
  have hy : ∀ j, ContDiff ℝ ∞ fun p : ℂ × E₃ × E₆ => tripleCoord p.2.2 j := fun j =>
    (contDiff_tripleCoord j).comp (contDiff_snd.comp contDiff_snd)
  have h0 := hy 0
  have h1 := hy 1
  fin_cases j
  · exact (ht.mul h0).add (((contDiff_const.sub ht).div_const _).mul
      (((contDiff_const.add ha).mul h0).add (hb.mul h1)))
  · exact h1.add (((ht'.sub contDiff_const).div_const _).mul
      ((hb'.mul h0).add ((contDiff_const.sub ha).mul h1)))
  · exact hy 2

theorem contDiff_tripleTwist :
    ContDiff ℝ ∞ fun p : ℂ × E₃ × E₆ => tripleTwist p.1 p.2.1 p.2.2 := by
  refine contDiff_euclidean.2 fun j => ?_
  induction j using Fin.addCases (m := 3) (n := 3) with
  | left j =>
    have h := Complex.reCLM.contDiff.comp (contDiff_twistCoord j)
    rwa [show Complex.reCLM ∘ (fun p : ℂ × E₃ × E₆ => twistCoord p.1 p.2.1 p.2.2 j) = _ from
      funext fun p => (congrArg Complex.re (tripleCoord_tripleTwist p.1 p.2.1 p.2.2 j)).symm] at h
  | right j =>
    have h := Complex.imCLM.contDiff.comp (contDiff_twistCoord j)
    rwa [show Complex.imCLM ∘ (fun p : ℂ × E₃ × E₆ => twistCoord p.1 p.2.1 p.2.2 j) = _ from
      funext fun p => (congrArg Complex.im (tripleCoord_tripleTwist p.1 p.2.1 p.2.2 j)).symm] at h

theorem contDiff_equatorRotation :
    ContDiff ℝ ∞ fun p : ℂ × E₃ × E₆ => equatorRotation p.1 p.2.1 := by
  have hx : ContDiff ℝ ∞ fun p : ℂ × E₃ × E₆ => p.2.1 := contDiff_fst.comp contDiff_snd
  have hb : ContDiff ℝ ∞ fun p : ℂ × E₃ × E₆ => p.1 * equatorCoord p.2.1 :=
    contDiff_fst.mul (contDiff_equatorCoord.comp hx)
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hx
  · exact Complex.reCLM.contDiff.comp hb
  · exact Complex.imCLM.contDiff.comp hb

/-! ### The action on the product of the spheres -/

local notation "S²" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "S⁵" => sphere (0 : EuclideanSpace ℝ (Fin 6)) 1

/-- **The semifree action of the circle group on `S² × S⁵`**:
`t ((a, b), (v, w)) = ((a, t b), (diag(t, 1) (t⁻¹ P v + (1 - P) v), w))`, where `P` is the
projection of `ℂ²` onto the line which corresponds to the point `(a, b)` of `S²`. -/
@[reducible]
def semifreeCircleAction : MulAction Circle (S² × S⁵) where
  smul t p := (⟨equatorRotation t p.1, mem_sphere_zero_iff_norm.2
      ((norm_equatorRotation t _).trans (norm_eq_of_mem_sphere p.1))⟩,
    ⟨tripleTwist t p.1 p.2, mem_sphere_zero_iff_norm.2
      ((norm_tripleTwist t (norm_eq_of_mem_sphere p.1) _).trans (norm_eq_of_mem_sphere p.2))⟩)
  one_smul _ := Prod.ext (Subtype.ext (equatorRotation_one _)) (Subtype.ext (tripleTwist_one _ _))
  mul_smul s t p := Prod.ext (Subtype.ext (equatorRotation_mul _ _ _))
    (Subtype.ext (tripleTwist_mul s t (norm_eq_of_mem_sphere p.1) _))

/-- The semifree action of the circle group on `S² × S⁵` is smooth. -/
theorem contMDiffSMul_semifreeCircleAction :
    letI := semifreeCircleAction
    ContMDiffSMul (𝓡 1) ((𝓡 2).prod (𝓡 5)) ∞ Circle (S² × S⁵) := by
  let _ := semifreeCircleAction
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have : Fact (finrank ℝ E₃ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : Fact (finrank ℝ E₆ = 5 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have ht : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun t : Circle => (t : ℂ) := contMDiff_coe_sphere
  have h2 : ContMDiff (𝓡 2) 𝓘(ℝ, E₃) ∞ fun x : S² => (x : E₃) := contMDiff_coe_sphere
  have h5 : ContMDiff (𝓡 5) 𝓘(ℝ, E₆) ∞ fun x : S⁵ => (x : E₆) := contMDiff_coe_sphere
  have h : ContMDiff ((𝓡 1).prod ((𝓡 2).prod (𝓡 5))) 𝓘(ℝ, ℂ × E₃ × E₆) ∞
      fun p : Circle × S² × S⁵ => ((p.1 : ℂ), (p.2.1 : E₃), (p.2.2 : E₆)) :=
    (ht.comp contMDiff_fst).prodMk_space ((h2.comp (contMDiff_fst.comp contMDiff_snd)).prodMk_space
      (h5.comp (contMDiff_snd.comp contMDiff_snd)))
  exact ⟨((contDiff_equatorRotation.contMDiff.comp h).codRestrict_sphere fun p =>
      (p.1 • p.2).1.2).prodMk ((contDiff_tripleTwist.contMDiff.comp h).codRestrict_sphere fun p =>
      (p.1 • p.2).2.2)⟩

/-! ### The fixed point set -/

/-- The pole `(ε, 0)`, `ε = ± 1`, of `S²`. -/
def equatorAxisPoint (ε : ℝ) (hε : ε ^ 2 = 1) : S² :=
  ⟨!₂[ε, 0, 0], mem_sphere_zero_iff_norm.2 (by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    simp [hε])⟩

/-- The inclusion of the fixed sphere `S⁵`, over the pole `(1, 0)`. -/
def fixedSphereMap (y : S⁵) : S² × S⁵ := (equatorAxisPoint 1 (by norm_num), y)

/-- The inclusion of the fixed circle `S¹`, over the pole `(-1, 0)`: its points have the complex
coordinates `(0, 0, z)`. -/
def fixedCircleMap (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : S² × S⁵ :=
  (equatorAxisPoint (-1) (by norm_num), ⟨!₂[0, 0, (z : EuclideanSpace ℝ (Fin 2)) 0, 0, 0,
    (z : EuclideanSpace ℝ (Fin 2)) 1], mem_sphere_zero_iff_norm.2 (by
      have h := EuclideanSpace.real_norm_sq_eq (z : EuclideanSpace ℝ (Fin 2))
      rw [norm_eq_of_mem_sphere, Fin.sum_univ_two] at h
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_six]
      simp [← h])⟩)

theorem equatorCoord_equatorAxisPoint {ε : ℝ} (hε : ε ^ 2 = 1) :
    equatorCoord (equatorAxisPoint ε hε) = 0 := rfl

theorem smul_fixedSphereMap (t : Circle) (y : S⁵) :
    letI := semifreeCircleAction
    t • fixedSphereMap y = fixedSphereMap y := by
  let _ := semifreeCircleAction
  refine Prod.ext (Subtype.ext (ext_equatorCoord rfl ?_))
    (Subtype.ext (ext_tripleCoord fun j => ?_))
  · exact mul_zero _
  · refine (tripleCoord_tripleTwist _ _ _ j).trans ?_
    have h : ((fixedSphereMap y).1 : E₃) 0 = 1 := rfl
    have h' : equatorCoord (fixedSphereMap y).1 = 0 := rfl
    fin_cases j
    · simp only [twistCoord, h, h']
      simp
      ring_nf
    · simp [twistCoord, h, h']
    · rfl

theorem smul_fixedCircleMap (t : Circle) (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    letI := semifreeCircleAction
    t • fixedCircleMap z = fixedCircleMap z := by
  let _ := semifreeCircleAction
  refine Prod.ext (Subtype.ext (ext_equatorCoord rfl ?_))
    (Subtype.ext (ext_tripleCoord fun j => ?_))
  · exact mul_zero _
  · refine (tripleCoord_tripleTwist _ _ _ j).trans ?_
    have h0 : tripleCoord (fixedCircleMap z).2 0 = 0 := rfl
    have h1 : tripleCoord (fixedCircleMap z).2 1 = 0 := rfl
    fin_cases j
    · simp [twistCoord, h0, h1]
    · simp [twistCoord, h0, h1]
    · rfl

/-- **The fixed points of an element `t ≠ 1`** are the points of the sphere `S⁵` over the pole
`(1, 0)` and of the circle `S¹` over the pole `(-1, 0)`. -/
theorem mem_range_of_smul_eq {t : Circle} (ht : t ≠ 1) {p : S² × S⁵}
    (hp : letI := semifreeCircleAction; t • p = p) :
    p ∈ range fixedCircleMap ∪ range fixedSphereMap := by
  have ht' : (t : ℂ) - 1 ≠ 0 := fun h => ht (Circle.coe_injective
    ((sub_eq_zero.1 h).trans Circle.coe_one.symm))
  have ht2 : conj (t : ℂ) - 1 ≠ 0 := fun h => ht' (by
    have h1 := congrArg conj h
    rwa [map_sub, Complex.conj_conj, map_one, map_zero] at h1)
  obtain ⟨x, y⟩ := p
  have h1 : equatorRotation t x = x := congrArg (fun p : S² × S⁵ => (p.1 : E₃)) hp
  have h2 : tripleTwist t x y = y := congrArg (fun p : S² × S⁵ => (p.2 : E₆)) hp
  have hb : equatorCoord x = 0 := by
    have h3 := congrArg equatorCoord h1
    rw [equatorCoord_rotation] at h3
    have h4 : ((t : ℂ) - 1) * equatorCoord x = 0 := by rw [sub_mul, h3, one_mul, sub_self]
    exact (mul_eq_zero.1 h4).resolve_left ht'
  have hx := norm_sq_eq_equatorCoord (x : E₃)
  rw [hb, map_zero, add_zero, norm_eq_of_mem_sphere] at hx
  have h5 : (x : E₃) 0 = -1 ∨ (x : E₃) 0 = 1 := by
    have : ((x : E₃) 0 + 1) * ((x : E₃) 0 - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  rcases h5 with h5 | h5
  · left
    have h6 : ∀ j, twistCoord t x y j = tripleCoord y j := fun j =>
      (tripleCoord_tripleTwist t x y j).symm.trans (congrArg (tripleCoord · j) h2)
    have h7 : tripleCoord y 0 = 0 := by
      have h8 : (t : ℂ) * tripleCoord y 0 + (1 - t) / 2 * ((1 + (((x : E₃) 0 : ℝ) : ℂ)) *
        tripleCoord y 0 + equatorCoord x * tripleCoord y 1) = tripleCoord y 0 := h6 0
      rw [h5, hb, Complex.ofReal_neg, Complex.ofReal_one] at h8
      exact (mul_eq_zero.1 (show ((t : ℂ) - 1) * tripleCoord y 0 = 0 by
        linear_combination h8)).resolve_left ht'
    have h8 : tripleCoord y 1 = 0 := by
      have h9 : tripleCoord y 1 + (conj (t : ℂ) - 1) / 2 * (conj (equatorCoord x) *
        tripleCoord y 0 + (1 - (((x : E₃) 0 : ℝ) : ℂ)) * tripleCoord y 1) = tripleCoord y 1 := h6 1
      rw [h5, h7, Complex.ofReal_neg, Complex.ofReal_one] at h9
      exact (mul_eq_zero.1 (show (conj (t : ℂ) - 1) * tripleCoord y 1 = 0 by
        linear_combination h9)).resolve_left ht2
    have h9 := norm_sq_eq_tripleCoord (y : E₆)
    rw [h7, h8, map_zero, zero_add, zero_add, norm_eq_of_mem_sphere, tripleCoord,
      Complex.normSq_mk] at h9
    refine ⟨⟨!₂[(y : E₆) 2, (y : E₆) 5], mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, h9]
      exact congrArg₂ (· + ·) (sq _) (sq _)
    · refine Prod.ext (Subtype.ext (ext_equatorCoord h5.symm hb.symm))
        (Subtype.ext (ext_tripleCoord fun j => ?_))
      fin_cases j
      · exact h7.symm
      · exact h8.symm
      · rfl
  · exact .inr ⟨y, Prod.ext (Subtype.ext (ext_equatorCoord h5.symm hb.symm)) rfl⟩

/-- The action on `S² × S⁵` is semifree: a point which is fixed by an element `t ≠ 1` is fixed by
the circle group. -/
theorem semifree_semifreeCircleAction {t : Circle} (ht : t ≠ 1) {p : S² × S⁵}
    (hp : letI := semifreeCircleAction; t • p = p) (s : Circle) :
    letI := semifreeCircleAction
    s • p = p := by
  rcases mem_range_of_smul_eq ht hp with ⟨z, rfl⟩ | ⟨y, rfl⟩
  · exact smul_fixedCircleMap s z
  · exact smul_fixedSphereMap s y

/-- **The fixed point set** of the action on `S² × S⁵` is the union of the images of `S¹` and
`S⁵`. -/
theorem fixedPoints_semifreeCircleAction :
    letI := semifreeCircleAction
    fixedPoints Circle (S² × S⁵) = range fixedCircleMap ∪ range fixedSphereMap := by
  let _ := semifreeCircleAction
  refine Subset.antisymm (fun p hp => ?_) ?_
  · have h : Circle.exp Real.pi ≠ 1 := fun h => by
      have h1 := congrArg ((↑) : Circle → ℂ) h
      rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at h1
      norm_num at h1
    exact mem_range_of_smul_eq h (hp _)
  · rintro _ (⟨z, rfl⟩ | ⟨y, rfl⟩) s
    · exact smul_fixedCircleMap s z
    · exact smul_fixedSphereMap s y

theorem continuous_fixedCircleMap : Continuous fixedCircleMap := by
  refine continuous_const.prodMk (.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j => ?_)) _)
  have h : ∀ i, Continuous fun z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      (z : EuclideanSpace ℝ (Fin 2)) i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
  fin_cases j
  · exact continuous_const
  · exact continuous_const
  · exact h 0
  · exact continuous_const
  · exact continuous_const
  · exact h 1

/-- **The fixed point set of the action on `S² × S⁵` is the disjoint union of `S¹` and `S⁵`.** -/
theorem nonempty_fixedPoints_semifreeCircleAction_homeomorph :
    letI := semifreeCircleAction
    Nonempty (fixedPoints Circle (S² × S⁵) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊕ S⁵) := by
  let _ := semifreeCircleAction
  let f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊕ S⁵ → S² × S⁵ :=
    Sum.elim fixedCircleMap fixedSphereMap
  have hf : Continuous f :=
    continuous_fixedCircleMap.sumElim (continuous_const.prodMk continuous_id)
  have h0 : ∀ z y, fixedCircleMap z ≠ fixedSphereMap y := fun z y h => by
    have h1 : (-1 : ℝ) = 1 := congrArg (fun p : S² × S⁵ => (p.1 : E₃) 0) h
    norm_num at h1
  have h1 : Injective fixedCircleMap := fun z z' h => by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    · exact congrArg (fun p : S² × S⁵ => (p.2 : E₆) 2) h
    · exact congrArg (fun p : S² × S⁵ => (p.2 : E₆) 5) h
  have h2 : Injective fixedSphereMap := fun y y' h => congrArg Prod.snd h
  have hinj : Injective f := h1.sumElim h2 h0
  have hr : range f = fixedPoints Circle (S² × S⁵) :=
    (Sum.elim_range _ _).trans fixedPoints_semifreeCircleAction.symm
  exact ⟨((hf.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans (.setCongr hr)).symm⟩

/-- **The dimensions of the fixed point set of the action on `S² × S⁵`**: there are fixed points `x`
and `y` such that the spaces of the fixed tangent vectors at `x` and `y` have the dimensions `1` and
`5`. -/
theorem exists_finrank_fixedTangentSubspace_semifreeCircleAction :
    letI := semifreeCircleAction
    ∃ x ∈ fixedPoints Circle (S² × S⁵), ∃ y ∈ fixedPoints Circle (S² × S⁵),
      finrank ℝ (TauCeti.fixedTangentSubspace ((𝓡 2).prod (𝓡 5)) Circle x) = 1 ∧
        finrank ℝ (TauCeti.fixedTangentSubspace ((𝓡 2).prod (𝓡 5)) Circle y) = 5 := by
  let _ := semifreeCircleAction
  have := contMDiffSMul_semifreeCircleAction
  obtain ⟨e⟩ := nonempty_fixedPoints_semifreeCircleAction_homeomorph
  have hS : ∀ (n : ℕ) (z : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      IsLocallyEuclideanAt z n := fun n z => by
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) z
  have hF := isLocallyEuclideanAt_fixedPoints_of_contMDiffSMul (G := Circle) (M := S² × S⁵)
    ((𝓡 2).prod (𝓡 5)) (𝓡 1)
  let z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let y : S⁵ := ⟨EuclideanSpace.single 0 1, by simp⟩
  exact ⟨e.symm (.inl z), (e.symm (.inl z)).2, e.symm (.inr y), (e.symm (.inr y)).2,
    (hF _).eq ((hS 1 z).map (e.symm.isOpenEmbedding.comp IsOpenEmbedding.inl)),
    (hF _).eq ((hS 5 y).map (e.symm.isOpenEmbedding.comp IsOpenEmbedding.inr))⟩

end TopComb
