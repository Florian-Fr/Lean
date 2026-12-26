module

public import TopComb.LengthSpaces.ComparisonAngle
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.LinearCombination

/-!
# Alexandrov's lemma for the angle at the apex

Two comparison triangles in the plane of curvature `κ` with sides `a`, `r`, `p` and `r`, `b`, `q`
are placed on different sides of the common side `r`, from the vertex `o` to the foot `R`. If the
angles at `R` add up to at least `π`, then the angles at `o` add up to at most the angle opposite
`p + q` in the comparison triangle with sides `a`, `b`, `p + q` (`compAngle_add_compAngle_le`).
Together with `le_cevianDist_iff_pi_le` and `le_cevianDist_iff_compAngle_le`, which treat the angles
at the other vertices, this is the lemma of A. D. Alexandrov on the straightening of a
quadrilateral; see D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Lemma
4.3.3.

The proof has two parts. If the angles at `o` add up to at most `π`, the statement is the triangle
inequality in the model plane, which here is an identity for the diagonal of the quadrilateral. The
other case does not occur: the origin would be a combination with nonnegative coefficients of the
four vertices as points of a sphere or a hyperboloid, and then the perimeter of the quadrilateral
would be at least `2π / √κ` (`two_pi_le_angle_add`).

## Main results

* `IsModelTriangle.sn_mul_cos_compAngle`, `IsModelTriangle.sn_mul_sin_compAngle`: the law of
  cotangents, without division, and the law of sines.
* `two_pi_le_angle_add`: a closed quadrilateral on a sphere that is not contained in an open
  half-space has length at least `2π`.
* `compAngle_add_compAngle_le`
-/

@[expose] public section

open Real Set TauCeti

namespace TopComb.LengthSpaces

variable {κ a b p q r : ℝ}

theorem cs_eq_one_sub (κ r : ℝ) : curvatureCosine κ r = 1 - 2 * κ * hav κ r := by
  have := mul_hav κ r
  linear_combination 2 * this

theorem sn_sq_eq (κ r : ℝ) : curvatureSine κ r ^ 2 = 4 * hav κ r * (1 - κ * hav κ r) := by
  have h1 := sn_add κ (r / 2) (r / 2)
  have h2 := curvatureCosine_sq_add_mul_curvatureSine_sq κ (r / 2)
  rw [add_halves] at h1
  rw [h1, hav]
  linear_combination 4 * curvatureSine κ (r / 2) ^ 2 * h2

theorem hav_add_add_hav_sub (κ x y : ℝ) :
    hav κ (x + y) + hav κ (x - y) = 2 * hav κ x + 2 * hav κ y - 4 * κ * hav κ x * hav κ y := by
  have h1 := sn_add κ (x / 2) (y / 2)
  have h2 := sn_sub κ (x / 2) (y / 2)
  have h3 := curvatureCosine_sq_add_mul_curvatureSine_sq κ (x / 2)
  have h4 := curvatureCosine_sq_add_mul_curvatureSine_sq κ (y / 2)
  rw [← add_div] at h1
  rw [← sub_div] at h2
  simp only [hav]
  rw [h1, h2]
  linear_combination 2 * curvatureSine κ (y / 2) ^ 2 * h3 + 2 * curvatureSine κ (x / 2) ^ 2 * h4

namespace IsModelTriangle

/-- The law of cosines for all real `κ`, in terms of `hav`. -/
theorem two_mul_hav (h : IsModelTriangle κ a r p) (ha : 0 < a) (hr : 0 < r) :
    2 * hav κ p = 2 * hav κ a + 2 * hav κ r - 4 * κ * hav κ a * hav κ r -
      curvatureSine κ a * curvatureSine κ r * cos (compAngle κ a r p) := by
  rw [h.cos_compAngle]
  have h1 := compHav_mul (c := p) (h.sn_pos₁ ha).ne' (h.sn_pos₂ hr).ne'
  linear_combination hav_add_add_hav_sub κ a r - hav_add_sub_hav_sub κ a r - 2 * h1

/-- The law of cotangents without division. -/
theorem sn_mul_cos_compAngle (h : IsModelTriangle κ a r p) (ha : 0 < a) (hr : 0 < r) (hp : 0 < p) :
    curvatureSine κ p * cos (compAngle κ p r a) = curvatureCosine κ a * curvatureSine κ r -
      curvatureSine κ a * curvatureCosine κ r * cos (compAngle κ a r p) := by
  have h' : IsModelTriangle κ p r a := h.rotate.swap
  have h1 := h.two_mul_hav ha hr
  have h2 := h'.two_mul_hav hp hr
  have h3 := (h.sn_pos₂ hr).ne'
  refine mul_right_cancel₀ h3 ?_
  rw [cs_eq_one_sub κ a, cs_eq_one_sub κ r]
  linear_combination h2 + (1 - 2 * κ * hav κ r) * h1 - (1 - 2 * κ * hav κ a) * sn_sq_eq κ r

/-- The law of sines without division. -/
theorem sn_mul_sin_compAngle (h : IsModelTriangle κ a r p) (ha : 0 < a) (hr : 0 < r) (hp : 0 < p) :
    curvatureSine κ p * sin (compAngle κ p r a) = curvatureSine κ a * sin (compAngle κ a r p) := by
  have h' : IsModelTriangle κ p r a := h.rotate.swap
  have h1 := h.two_mul_hav ha hr
  have h2 := h.sn_mul_cos_compAngle ha hr hp
  have h3 := sin_sq_add_cos_sq (compAngle κ a r p)
  have h4 := sin_sq_add_cos_sq (compAngle κ p r a)
  have h5 (x y : ℝ) : 0 ≤ sin (compAngle κ x r y) :=
    sin_nonneg_of_nonneg_of_le_pi (compAngle_nonneg _ _ _ _) (compAngle_le_pi _ _ _ _)
  refine (sq_eq_sq₀ (mul_nonneg h'.sn_nonneg₁ (h5 _ _)) (mul_nonneg h.sn_nonneg₁ (h5 _ _))).1 ?_
  have e : (curvatureSine κ p * sin (compAngle κ p r a)) ^ 2 = curvatureSine κ p ^ 2 -
      (curvatureSine κ p * cos (compAngle κ p r a)) ^ 2 := by
    linear_combination curvatureSine κ p ^ 2 * h4
  have e' : hav κ p = (2 * hav κ a + 2 * hav κ r - 4 * κ * hav κ a * hav κ r -
      curvatureSine κ a * curvatureSine κ r * cos (compAngle κ a r p)) / 2 := by linarith
  have s1 := sn_sq_eq κ a
  have s2 := sn_sq_eq κ r
  rw [e, h2, sn_sq_eq κ p, e', cs_eq_one_sub, cs_eq_one_sub, mul_pow (curvatureSine κ a)]
  generalize cos (compAngle κ a r p) = c at *
  generalize sin (compAngle κ a r p) = s at *
  generalize curvatureSine κ a = sa at *
  generalize curvatureSine κ r = sr at *
  generalize hav κ a = A at *
  generalize hav κ r = R at *
  linear_combination -sa ^ 2 * h3 - s1 - ((1 - 2 * κ * A) ^ 2 + κ * sa ^ 2 * c ^ 2) * s2

end IsModelTriangle

section Quadrilateral

/-- The two expressions for the distance of `A` and `B` in the plane quadrilateral, by the angles at
`o` and at the foot `R`. -/
private theorem diagonal_eq (h₁ : IsModelTriangle κ a r p) (h₂ : IsModelTriangle κ b r q)
    (ha : 0 < a)
    (hb : 0 < b) (hr : 0 < r) (hp : 0 < p) (hq : 0 < q) :
    2 * hav κ a + 2 * hav κ b - 4 * κ * hav κ a * hav κ b - curvatureSine κ a * curvatureSine κ b *
        cos (compAngle κ a r p + compAngle κ b r q) =
      2 * hav κ p + 2 * hav κ q - 4 * κ * hav κ p * hav κ q - curvatureSine κ p *
      curvatureSine κ q *
        cos (compAngle κ p r a + compAngle κ q r b) := by
  have c1 := h₁.sn_mul_cos_compAngle ha hr hp
  have c2 := h₂.sn_mul_cos_compAngle hb hr hq
  have s1 := h₁.sn_mul_sin_compAngle ha hr hp
  have s2 := h₂.sn_mul_sin_compAngle hb hr hq
  have e1 := h₁.two_mul_hav ha hr
  have e2 := h₂.two_mul_hav hb hr
  have sr := sn_sq_eq κ r
  have e3 : curvatureSine κ p * curvatureSine κ q * cos (compAngle κ p r a + compAngle κ q r b) =
      (curvatureSine κ p * cos (compAngle κ p r a)) *
      (curvatureSine κ q * cos (compAngle κ q r b)) -
      (curvatureSine κ p * sin (compAngle κ p r a)) *
      (curvatureSine κ q * sin (compAngle κ q r b)) := by
    rw [cos_add]; ring
  rw [e3, c1, c2, s1, s2, cos_add]
  have e1' : hav κ p = (2 * hav κ a + 2 * hav κ r - 4 * κ * hav κ a * hav κ r -
      curvatureSine κ a * curvatureSine κ r * cos (compAngle κ a r p)) / 2 := by linarith
  have e2' : hav κ q = (2 * hav κ b + 2 * hav κ r - 4 * κ * hav κ b * hav κ r -
      curvatureSine κ b * curvatureSine κ r * cos (compAngle κ b r q)) / 2 := by linarith
  rw [e1', e2', cs_eq_one_sub κ a, cs_eq_one_sub κ b, cs_eq_one_sub κ r]
  linear_combination ((1 - 2 * κ * hav κ a) * (1 - 2 * κ * hav κ b) + κ *
  (curvatureSine κ a * cos (compAngle κ a r p)) *
    (curvatureSine κ b * cos (compAngle κ b r q))) * sr

/-- The sine of the sum of the angles at the foot. -/
private theorem sin_foot (h₁ : IsModelTriangle κ a r p) (h₂ : IsModelTriangle κ b r q) (ha : 0 < a)
    (hb : 0 < b) (hr : 0 < r) (hp : 0 < p) (hq : 0 < q) :
    curvatureSine κ p * curvatureSine κ q * sin (compAngle κ p r a + compAngle κ q r b) =
      curvatureSine κ r * (curvatureSine κ b * sin (compAngle κ b r q) * curvatureCosine κ a +
        curvatureSine κ a * sin (compAngle κ a r p) * curvatureCosine κ b) -
      curvatureCosine κ r * (curvatureSine κ a * curvatureSine κ b *
        sin (compAngle κ a r p + compAngle κ b r q)) := by
  have c1 := h₁.sn_mul_cos_compAngle ha hr hp
  have c2 := h₂.sn_mul_cos_compAngle hb hr hq
  have s1 := h₁.sn_mul_sin_compAngle ha hr hp
  have s2 := h₂.sn_mul_sin_compAngle hb hr hq
  have e3 : curvatureSine κ p * curvatureSine κ q * sin (compAngle κ p r a + compAngle κ q r b) =
      (curvatureSine κ p * sin (compAngle κ p r a)) *
      (curvatureSine κ q * cos (compAngle κ q r b)) +
      (curvatureSine κ p * cos (compAngle κ p r a)) *
      (curvatureSine κ q * sin (compAngle κ q r b)) := by
    rw [sin_add]; ring
  rw [e3, c1, c2, s1, s2, sin_add]
  ring

open InnerProductGeometry in
/-- **A closed quadrilateral on a sphere that is not contained in an open half-space has length at
least `2π`.** The vertices are nonzero vectors with a relation with nonnegative coefficients. -/
theorem two_pi_le_angle_add {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x o y z : V}
    (hx : x ≠ 0) (hy : y ≠ 0) {u v s t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (huv : 0 < u ∨ 0 < v) (h : u • x + v • y + s • o + t • z = 0) :
    2 * π ≤ angle x o + angle o y + angle y z + angle z x := by
  have key {x y : V} (hy : y ≠ 0) {u t : ℝ} (hu : 0 < u) (ht : 0 ≤ t) (h : t • x + u • y = 0) :
      angle x y = π := by
    have h1 : t ≠ 0 := by
      rintro rfl
      simp [hu.ne', hy] at h
    have h2 : y = (-(t / u)) • x := by
      rw [neg_smul, div_eq_inv_mul, mul_smul, eq_neg_of_add_eq_zero_left h, smul_neg, neg_neg,
        smul_smul,
        inv_mul_cancel₀ hu.ne', one_smul]
    refine angle_eq_pi_iff.2 ⟨?_, _, neg_lt_zero.2 (by positivity), h2⟩
    rintro rfl
    simp [hu.ne', hy] at h
  have hsum : u • x + t • z = -(s • o + v • y) := by
    rw [eq_neg_iff_add_eq_zero, ← h]; abel
  by_cases h0 : s • o + v • y = 0
  · rcases huv with hu' | hv'
    · have h1 := key hx hu' ht (x := z) (by rw [add_comm, hsum, h0, neg_zero])
      have h2 := angle_le_angle_add_angle x o y
      have h3 := angle_le_angle_add_angle x y z
      rw [angle_comm z x] at h1 ⊢
      linarith
    · have h1 := key hy hv' hs h0
      have h2 := angle_le_angle_add_angle o x y
      have h3 := angle_le_angle_add_angle x z y
      rw [angle_comm o x] at h2
      rw [angle_comm x z, angle_comm z y] at h3
      linarith
  · have hspan {x y : V} {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
        u • x + t • y ∈ Submodule.span NNReal {x, y} :=
      Submodule.mem_span_pair.2 ⟨⟨u, hu⟩, ⟨t, ht⟩, rfl⟩
    have h1 := angle_eq_angle_add_add_angle_add_of_mem_span h0 (hspan (x := o) (y := y) hs hv)
    have h2 := angle_eq_angle_add_add_angle_add_of_mem_span (x := x) (z := z)
      (by rw [hsum]; exact neg_ne_zero.2 h0) (hspan hu ht)
    rw [hsum, angle_neg_right, angle_neg_left] at h2
    have h3 := angle_le_angle_add_angle x o (s • o + v • y)
    have h4 := angle_le_angle_add_angle (s • o + v • y) y z
    rw [angle_comm z x]
    linarith

private theorem inner_vec (x y z x' y' z' : ℝ) :
    inner ℝ (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) !₂[x', y', z'] = x * x' + y * y' + z * z' := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

private theorem angle_eq_sqrt_mul (hκ : 0 < κ) {v w : EuclideanSpace ℝ (Fin 3)}
    (hv : inner ℝ v v = 1)
    (hw : inner ℝ w w = 1) {d : ℝ} (hd : 0 ≤ d) (hd' : √κ * d ≤ π)
    (h : inner ℝ v w = curvatureCosine κ d) :
    InnerProductGeometry.angle v w = √κ * d := by
  have h1 (v : EuclideanSpace ℝ (Fin 3)) (hv : inner ℝ v v = 1) : ‖v‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hv
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).1 hv
  rw [InnerProductGeometry.angle, h1 v hv, h1 w hw, h, curvatureCosine_of_pos hκ, mul_one, div_one,
    arccos_cos (by positivity) hd']

/-- If the angles at the foot of the quadrilateral add up to at least `π`, then the angles at the
apex add up to at most `π`. -/
theorem compAngle_add_compAngle_le_pi (h₁ : IsModelTriangle κ a r p) (h₂ : IsModelTriangle κ b r q)
    (ha : 0 < a)
    (hb : 0 < b) (hr : 0 < r) (hp : 0 < p) (hq : 0 < q) (hper : √κ * (a + b + p + q) < 2 * π)
    (hf : π ≤ compAngle κ p r a + compAngle κ q r b) :
    compAngle κ a r p + compAngle κ b r q ≤ π := by
  by_contra! hlt
  have sa := h₁.sn_pos₁ ha
  have sb := h₂.sn_pos₁ hb
  have sr := h₁.sn_pos₂ hr
  have sp := h₁.rotate.swap.sn_pos₁ hp
  have sq := h₂.rotate.swap.sn_pos₁ hq
  have hs := sin_foot h₁ h₂ ha hb hr hp hq
  have hfs : curvatureSine κ p * curvatureSine κ q * sin (compAngle κ p r a + compAngle κ q r b) ≤
    0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    rw [← sin_sub_two_pi]
    exact sin_nonpos_of_nonpos_of_neg_pi_le
      (by linarith [compAngle_le_pi κ p r a, compAngle_le_pi κ q r b])
      (by linarith)
  have c1 := h₁.two_mul_hav ha hr
  have c2 := h₂.two_mul_hav hb hr
  have t1 := compAngle_le_pi κ a r p
  have t2 := compAngle_le_pi κ b r q
  have t1' : 0 < compAngle κ a r p := by linarith
  have t2' : 0 < compAngle κ b r q := by linarith
  have hsum : sin (compAngle κ a r p + compAngle κ b r q) ≤ 0 := by
    rw [← sin_sub_two_pi]
    exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
  have s1 : 0 ≤ sin (compAngle κ a r p) := sin_nonneg_of_nonneg_of_le_pi t1'.le t1
  have s2 : 0 ≤ sin (compAngle κ b r q) := sin_nonneg_of_nonneg_of_le_pi t2'.le t2
  -- not both angles at the apex are equal to `π`
  have hne : 0 < sin (compAngle κ a r p) ∨ 0 < sin (compAngle κ b r q) := by
    by_contra! hcon
    have e1 : compAngle κ a r p = π := t1.antisymm
      (not_lt.1 fun h => (sin_pos_of_pos_of_lt_pi t1' h).not_ge hcon.1)
    have e2 : compAngle κ b r q = π := t2.antisymm
      (not_lt.1 fun h => (sin_pos_of_pos_of_lt_pi t2' h).not_ge hcon.2)
    have f1 := h₁.sn_mul_cos_compAngle ha hr hp
    have f2 := (compAngle_eq_pi_iff h₁ ha hr).1 e1
    have f3 := (compAngle_eq_pi_iff h₂ hb hr).1 e2
    have f4 := h₂.sn_mul_cos_compAngle hb hr hq
    have f5 := sn_add κ a r
    have f6 := sn_add κ b r
    rw [e1, cos_pi] at f1
    rw [e2, cos_pi] at f4
    rw [← f2] at f5
    rw [← f3] at f6
    have g1 : cos (compAngle κ p r a) = 1 := mul_left_cancel₀ sp.ne' (by linarith)
    have g2 : cos (compAngle κ q r b) = 1 := mul_left_cancel₀ sq.ne' (by linarith)
    have g3 : compAngle κ p r a = 0 := by
      rw [← arccos_cos (compAngle_nonneg κ p r a) (compAngle_le_pi _ _ _ _), g1, arccos_one]
    have g4 : compAngle κ q r b = 0 := by
      rw [← arccos_cos (compAngle_nonneg κ q r b) (compAngle_le_pi _ _ _ _), g2, arccos_one]
    linarith [pi_pos]
  -- the coefficients of the relation
  set u := curvatureSine κ r * (curvatureSine κ b * sin (compAngle κ b r q)) with hu
  set v := curvatureSine κ r * (curvatureSine κ a * sin (compAngle κ a r p)) with hv
  set t := -(curvatureSine κ a * curvatureSine κ b * sin (compAngle κ a r p + compAngle κ b r q))
    with ht
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  have ht0 : 0 ≤ t := neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum)
  have huv : 0 < u ∨ 0 < v := hne.symm.imp (fun h => by positivity) fun h => by positivity
  have hrel : u * curvatureCosine κ a + v * curvatureCosine κ b + t * curvatureCosine κ r ≤ 0 := by
    rw [hu, hv, ht]; linarith
  rcases le_or_gt κ 0 with hκ | hκ
  · have hcs (d : ℝ) (hd : 0 ≤ d) : 0 < curvatureCosine κ d :=
      cs_pos hd (by rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; positivity)
    have := hcs a ha.le
    have := hcs b hb.le
    have := hcs r hr.le
    rcases huv with h | h <;> nlinarith [mul_nonneg ht0 (hcs r hr.le).le,
      mul_nonneg hu0 (hcs a ha.le).le,
      mul_nonneg hv0 (hcs b hb.le).le, mul_pos h (hcs a ha.le), mul_pos h (hcs b hb.le)]
  · have hk := sq_sqrt hκ.le
    have qa := curvatureCosine_sq_add_mul_curvatureSine_sq κ a
    have qb := curvatureCosine_sq_add_mul_curvatureSine_sq κ b
    have qr := curvatureCosine_sq_add_mul_curvatureSine_sq κ r
    have ga := sin_sq_add_cos_sq (compAngle κ a r p)
    have gb := sin_sq_add_cos_sq (compAngle κ b r q)
    set A : EuclideanSpace ℝ (Fin 3) := !₂[curvatureCosine κ a, √κ * curvatureSine κ a *
      cos (compAngle κ a r p),
      √κ * curvatureSine κ a * sin (compAngle κ a r p)] with hA
    set B : EuclideanSpace ℝ (Fin 3) := !₂[curvatureCosine κ b, √κ * curvatureSine κ b *
      cos (compAngle κ b r q),
      -(√κ * curvatureSine κ b * sin (compAngle κ b r q))] with hB
    set R : EuclideanSpace ℝ (Fin 3) := !₂[curvatureCosine κ r, √κ * curvatureSine κ r, 0] with hR
    set o : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0] with ho
    have nA : inner ℝ A A = 1 := by
      rw [hA, inner_vec]
      linear_combination qa + κ * curvatureSine κ a ^ 2 * ga + curvatureSine κ a ^ 2 *
        (sin (compAngle κ a r p) ^ 2 + cos (compAngle κ a r p) ^ 2) * hk
    have nB : inner ℝ B B = 1 := by
      rw [hB, inner_vec]
      linear_combination qb + κ * curvatureSine κ b ^ 2 * gb + curvatureSine κ b ^ 2 *
        (sin (compAngle κ b r q) ^ 2 + cos (compAngle κ b r q) ^ 2) * hk
    have nR : inner ℝ R R = 1 := by
      rw [hR, inner_vec]
      linear_combination qr + curvatureSine κ r ^ 2 * hk
    have no : inner ℝ o o = 1 := by rw [ho, inner_vec]; ring
    have a1 : InnerProductGeometry.angle A o = √κ * a :=
      angle_eq_sqrt_mul hκ nA no ha.le h₁.lt₁.le (by rw [hA, ho, inner_vec]; ring)
    have a2 : InnerProductGeometry.angle o B = √κ * b :=
      angle_eq_sqrt_mul hκ no nB hb.le h₂.lt₁.le (by rw [hB, ho, inner_vec]; ring)
    have a3 : InnerProductGeometry.angle B R = √κ * q :=
      angle_eq_sqrt_mul hκ nB nR hq.le h₂.lt₃.le (by
        rw [hB, hR, inner_vec]
        rw [cs_eq_one_sub κ q, cs_eq_one_sub κ b, cs_eq_one_sub κ r]
        linear_combination κ * c2 + curvatureSine κ b * curvatureSine κ r *
        cos (compAngle κ b r q) * hk)
    have a4 : InnerProductGeometry.angle R A = √κ * p :=
      angle_eq_sqrt_mul hκ nR nA hp.le h₁.lt₃.le (by
        rw [hA, hR, inner_vec]
        rw [cs_eq_one_sub κ p, cs_eq_one_sub κ a, cs_eq_one_sub κ r]
        linear_combination κ * c1 + curvatureSine κ a * curvatureSine κ r *
        cos (compAngle κ a r p) * hk)
    have hne0 (w : EuclideanSpace ℝ (Fin 3)) (hw : inner ℝ w w = 1) : w ≠ 0 := by
      rintro rfl; simp at hw
    have := two_pi_le_angle_add (hne0 A nA) (hne0 B nB) (o := o) (z := R) hu0 hv0
      (s := -(u * curvatureCosine κ a + v * curvatureCosine κ b + t * curvatureCosine κ r))
      (by linarith)
      ht0 huv (by
        ext i
        fin_cases i
        · simp [hA, hB, hR, ho]
          ring
        · simp [hA, hB, hR, ho]
          rw [hu, hv, ht, sin_add]; ring
        · simp [hA, hB, hR, ho]
          rw [hu, hv]; ring)
    rw [a1, a2, a3, a4] at this
    linarith

/-- **Alexandrov's lemma for the angle at the apex.** Let two comparison triangles with sides `a`,
`r`, `p` and `b`, `r`, `q` have the side `r` in common, and let the angles at one end point of this
side, opposite `a` and `b`, add up to at least `π`. If the perimeter `a + b + p + q` is less than
`2π / √κ`, then the angles at the other end point add up to at most the angle opposite `p + q` in
the comparison triangle with sides `a`, `b`, `p + q`. -/
theorem compAngle_add_compAngle_le (h₁ : IsModelTriangle κ a r p) (h₂ : IsModelTriangle κ b r q)
    (h : IsModelTriangle κ a b (p + q)) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hp : 0 < p)
    (hq : 0 < q)
    (hf : π ≤ compAngle κ p r a + compAngle κ q r b) :
    compAngle κ a r p + compAngle κ b r q ≤ compAngle κ a b (p + q) := by
  have hle := compAngle_add_compAngle_le_pi h₁ h₂ ha hb hr hp hq
    (by rw [add_assoc (a + b)]; exact h.perimeter_lt) hf
  have h1 := diagonal_eq h₁ h₂ ha hb hr hp hq
  have h2 := h.two_mul_hav ha hb
  have h3 := hav_add_add_hav_sub κ p q
  have h4 := hav_add_sub_hav_sub κ p q
  have h5 := mul_pos (h₁.sn_pos₁ ha) (h₂.sn_pos₁ hb)
  have h6 := mul_pos (h₁.rotate.swap.sn_pos₁ hp) (h₂.rotate.swap.sn_pos₁ hq)
  have h7 := neg_one_le_cos (compAngle κ p r a + compAngle κ q r b)
  have h8 : cos (compAngle κ a b (p + q)) ≤ cos (compAngle κ a r p + compAngle κ b r q) := by
    refine le_of_mul_le_mul_left ?_ h5
    nlinarith
  exact (strictAntiOn_cos.le_iff_ge ⟨compAngle_nonneg _ _ _ _, compAngle_le_pi _ _ _ _⟩
    ⟨add_nonneg (compAngle_nonneg _ _ _ _) (compAngle_nonneg _ _ _ _), hle⟩).1 h8

end Quadrilateral

end TopComb.LengthSpaces
