module

public import TopComb.Index.FixedSetOrientation.DiagonalSpheres
public import TopComb.Index.OrbitDegreeCorollaries.TargetManifold
public import TopComb.Index.TangentRotation.Action
public import TopComb.Index.TangentRotation.TwoPointFibre

/-!
# An equivariant map of degree two to `S⁵`

The circle acts on `S² × S³`, the unit sphere bundle of `ℂ ⊕ TS²`, by the rotations of the tangent
planes of `S²` (`TopComb.TangentRotation.Source`), and on the unit sphere `S⁵` of `ℂ ⊕ ℂ²` by the
scalar multiplication on `ℂ²`. The isotropic vector `w - i (n × w)` in `ℂ³` of a tangent vector
`w ≠ 0` of `S²` at `n` is determined by its first two coordinates up to the sign of the third one,
and these two coordinates do not vanish simultaneously. This gives an equivariant map

`(n, (a, v)) ↦ (a + i ⟨n, v⟩, ζ₀, ζ₁) / |·|`, where `ζ = w - i (n × w)`, `w = v - ⟨n, v⟩ n`,

of `S² × S³` to `S⁵` (`blowDown`). It is the pullback of the blow-down map `S(ℂ ⊕ γ) → S⁵` for the
tautological line bundle `γ` over `ℂP¹` along the map `S² → ℂP¹` of degree `2` given by the conic
`ζ₀² + ζ₁² + ζ₂² = 0`. Its degree is `2` or `-2` (`degree_blowDown`).
-/

@[expose] public section

noncomputable section

open Set Metric Module Topology MulAction TauCeti

namespace TopComb.TangentRotation

open OrbitDegree

/-- The representation `ℂ ⊕ ℂ²` of the circle, trivial on `ℂ` and by scalar multiplication on `ℂ²`.
-/
abbrev targetRep : Circle →* (EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 3)) :=
  diagonalRep ![1, MonoidHom.id Circle, MonoidHom.id Circle]

/-- The unit sphere `S⁵` of `ℂ ⊕ ℂ²`. -/
abbrev Target : Type := sphere (0 : EuclideanSpace ℂ (Fin 3)) 1

/-- The vector `(a + i ⟨n, v⟩, ζ₀, ζ₁)`. -/
def coord (p : Source) : EuclideanSpace ℂ (Fin 3) :=
  !₂[⟨p.2.1 0, axial p.1.1 p.2.1⟩, tangential p.1.1 p.2.1 0, tangential p.1.1 p.2.1 1]

variable {p q : Source}

theorem source_sq (p : Source) : p.2.1 0 ^ 2 + axial p.1.1 p.2.1 ^ 2 +
    (tang p.1.1 p.2.1 0 ^ 2 + tang p.1.1 p.2.1 1 ^ 2 + tang p.1.1 p.2.1 2 ^ 2) = 1 :=
  (sum_tang_sq (axis_sq p.1.2)).trans (point_sq p.2.2)

/-- The tangential parts `w` and `n × w` have the same length. -/
theorem tang_sq_eq_turn_sq (p : Source) :
    tang p.1.1 p.2.1 0 ^ 2 + tang p.1.1 p.2.1 1 ^ 2 + tang p.1.1 p.2.1 2 ^ 2 =
      turn p.1.1 p.2.1 0 ^ 2 + turn p.1.1 p.2.1 1 ^ 2 + turn p.1.1 p.2.1 2 ^ 2 := by
  have h := congrArg Complex.re (tangential_isotropic (x := p.2.1) (axis_sq p.1.2))
  simp only [tangential, pow_two, Complex.add_re, Complex.mul_re, Complex.zero_re] at h
  linear_combination h

theorem coord_ne_zero (p : Source) : coord p ≠ 0 := by
  intro h
  have h0 : (⟨p.2.1 0, axial p.1.1 p.2.1⟩ : ℂ) = 0 := congrArg (fun y => y 0) h
  have h1 : tangential p.1.1 p.2.1 0 = 0 := congrArg (fun y => y 1) h
  have h2 : tangential p.1.1 p.2.1 1 = 0 := congrArg (fun y => y 2) h
  have h3 := tangential_isotropic (x := p.2.1) (axis_sq p.1.2)
  rw [h1, h2] at h3
  have h4 : tangential p.1.1 p.2.1 2 = 0 := by simpa using h3
  have h5 := source_sq p
  rw [show p.2.1 0 = 0 from congrArg Complex.re h0,
    show axial p.1.1 p.2.1 = 0 from congrArg Complex.im h0,
    show tang p.1.1 p.2.1 0 = 0 from congrArg Complex.re h1,
    show tang p.1.1 p.2.1 1 = 0 from congrArg Complex.re h2,
    show tang p.1.1 p.2.1 2 = 0 from congrArg Complex.re h4] at h5
  norm_num at h5

theorem continuous_axis_apply (j : Fin 3) : Continuous fun p : Source => p.1.1 j :=
  (PiLp.continuous_apply 2 _ j).comp (continuous_subtype_val.comp continuous_axis)

theorem continuous_point_apply (j : Fin 4) : Continuous fun p : Source => p.2.1 j :=
  (PiLp.continuous_apply 2 _ j).comp (continuous_subtype_val.comp continuous_point)

theorem continuous_coord : Continuous coord := by
  have h3 := continuous_axis_apply
  have h4 := continuous_point_apply
  have h5 : Continuous fun p : Source => axial p.1.1 p.2.1 :=
    (((h3 0).mul (h4 1)).add ((h3 1).mul (h4 2))).add ((h3 2).mul (h4 3))
  have hc {f g : Source → ℝ} (hf : Continuous f) (hg : Continuous g) :
      Continuous fun p => (⟨f p, g p⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hc (h4 0) h5
  · exact hc ((h4 1).sub (h5.mul (h3 0))) (((h3 1).mul (h4 3)).sub ((h3 2).mul (h4 2))).neg
  · exact hc ((h4 2).sub (h5.mul (h3 1))) (((h3 2).mul (h4 1)).sub ((h3 0).mul (h4 3))).neg

/-- **The map** `(n, (a, v)) ↦ (a + i ⟨n, v⟩, ζ₀, ζ₁) / |·|` from `S² × S³` to `S⁵`. -/
def blowDown : C(Source, Target) where
  toFun p := ⟨(‖coord p‖⁻¹ : ℝ) • coord p, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (coord_ne_zero p))]⟩
  continuous_toFun := by
    have h : Continuous fun p => ‖coord p‖⁻¹ :=
      continuous_coord.norm.inv₀ fun p => norm_ne_zero_iff.2 (coord_ne_zero p)
    exact Continuous.subtype_mk (Continuous.smul h continuous_coord) _

theorem coe_blowDown (p : Source) :
    (blowDown p : EuclideanSpace ℂ (Fin 3)) = (‖coord p‖⁻¹ : ℝ) • coord p := rfl

/-- If `u` is a linear isometry with `coord q = u (coord p)`, then `blowDown q = u (blowDown p)`. -/
theorem blowDown_eq_of_coord (u : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 3))
    (h : coord q = u (coord p)) :
    (blowDown q : EuclideanSpace ℂ (Fin 3)) = u (blowDown p) := by
  rw [coe_blowDown, coe_blowDown, h, u.norm_map, map_smul]

theorem coord_smul (c : Circle) (p : Source) : coord (c • p) = targetRep c (coord p) := by
  have h (i : Fin 3) := tangential_smul (z := c) (x := p.2.1) (axis_sq p.1.2) i
  have h' := axial_rot (z := c) (x := p.2.1) (axis_sq p.1.2)
  ext i
  fin_cases i
  · exact (congrArg (fun t => (⟨p.2.1 0, t⟩ : ℂ)) h').trans (one_mul _).symm
  · exact h 0
  · exact h 1

/-- The map is equivariant. -/
theorem blowDown_smul (c : Circle) (p : Source) :
    (blowDown (c • p) : EuclideanSpace ℂ (Fin 3)) = targetRep c (blowDown p) :=
  blowDown_eq_of_coord _ (coord_smul c p)

/-- Two points with the same image have proportional coordinates. -/
theorem exists_coord_eq (h : blowDown p = blowDown q) :
    ∃ l : ℝ, 0 < l ∧ ∀ i, coord p i = l * coord q i := by
  have hp := norm_pos_iff.2 (coord_ne_zero p)
  have hq := norm_pos_iff.2 (coord_ne_zero q)
  refine ⟨‖coord p‖ * ‖coord q‖⁻¹, mul_pos hp (inv_pos.2 hq), fun i => ?_⟩
  have h1 : (‖coord p‖⁻¹ : ℝ) • coord p = (‖coord q‖⁻¹ : ℝ) • coord q := congrArg Subtype.val h
  have h2 : coord p = (‖coord p‖ * ‖coord q‖⁻¹ : ℝ) • coord q := by
    rw [mul_smul, ← h1, smul_inv_smul₀ hp.ne']
  exact congrArg (fun y => y i) h2

/-! ### Injectivity -/

/-- The open set of the points with `Im ζ₂ > 0`. -/
def upper : Set Source := {p | turn p.1.1 p.2.1 2 < 0}

theorem isOpen_upper : IsOpen upper := by
  have h3 := continuous_axis_apply
  have h4 := continuous_point_apply
  exact isOpen_lt (((h3 0).mul (h4 2)).sub ((h3 1).mul (h4 1))) continuous_const

/-- A point with `w ≠ 0` is determined by `a`, `⟨n, v⟩` and `ζ`. -/
theorem eq_of_tangential_eq (h0 : p.2.1 0 = q.2.1 0)
    (h1 : axial p.1.1 p.2.1 = axial q.1.1 q.2.1) (h2 : tang p.1.1 p.2.1 = tang q.1.1 q.2.1)
    (h3 : turn p.1.1 p.2.1 = turn q.1.1 q.2.1)
    (h : tang q.1.1 q.2.1 0 ^ 2 + tang q.1.1 q.2.1 1 ^ 2 + tang q.1.1 q.2.1 2 ^ 2 ≠ 0) : p = q := by
  have hp := cross_tang_turn (x := p.2.1) (axis_sq p.1.2)
  have hq := cross_tang_turn (x := q.2.1) (axis_sq q.1.2)
  rw [h2, h3] at hp
  have hn : p.1.1 = q.1.1 := by
    ext i
    fin_cases i
    · exact mul_left_cancel₀ h (hp.1.trans hq.1.symm)
    · exact mul_left_cancel₀ h (hp.2.1.trans hq.2.1.symm)
    · exact mul_left_cancel₀ h (hp.2.2.trans hq.2.2.symm)
  refine Prod.ext (Subtype.ext hn) (Subtype.ext (PiLp.ext fun i => ?_))
  refine Fin.cases h0 (fun i => ?_) i
  rw [apply_succ_eq (n := p.1.1), h2, h1, hn, ← apply_succ_eq (n := q.1.1)]

/-- The map is injective on the set of the points with `Im ζ₂ > 0`. -/
theorem injOn_blowDown : InjOn blowDown upper := by
  intro p hp q hq h
  obtain ⟨l, hl, hc⟩ := exists_coord_eq h
  have h0 : (⟨p.2.1 0, axial p.1.1 p.2.1⟩ : ℂ) = l * ⟨q.2.1 0, axial q.1.1 q.2.1⟩ := hc 0
  have h1 : tangential p.1.1 p.2.1 0 = l * tangential q.1.1 q.2.1 0 := hc 1
  have h2 : tangential p.1.1 p.2.1 1 = l * tangential q.1.1 q.2.1 1 := hc 2
  have h3 : tangential p.1.1 p.2.1 2 = l * tangential q.1.1 q.2.1 2 := by
    have h4 := tangential_isotropic (x := p.2.1) (axis_sq p.1.2)
    have h5 := tangential_isotropic (x := q.2.1) (axis_sq q.1.2)
    rw [h1, h2] at h4
    have h6 : tangential p.1.1 p.2.1 2 ^ 2 = (l * tangential q.1.1 q.2.1 2) ^ 2 := by
      linear_combination h4 - (l : ℂ) ^ 2 * h5
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 h6).resolve_right fun h7 => ?_
    have h8 := congrArg Complex.im h7
    simp only [tangential, Complex.neg_im, Complex.im_ofReal_mul] at h8
    have h9 : 0 < l * -turn q.1.1 q.2.1 2 := mul_pos hl (neg_pos.2 hq)
    have h10 : turn p.1.1 p.2.1 2 < 0 := hp
    linarith
  have e0 := congrArg Complex.re h0
  have e1 := congrArg Complex.im h0
  have t0 := congrArg Complex.re h1
  have t1 := congrArg Complex.re h2
  have t2 := congrArg Complex.re h3
  have r0 := congrArg Complex.im h1
  have r1 := congrArg Complex.im h2
  have r2 := congrArg Complex.im h3
  simp only [tangential, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at e0 e1 t0 t1 t2 r0 r1 r2
  have hl1 : l = 1 := by
    have h4 := source_sq p
    rw [e0, e1, t0, t1, t2] at h4
    have h5 : l ^ 2 = 1 := by linear_combination h4 - l ^ 2 * source_sq q
    exact (pow_eq_one_iff_of_nonneg hl.le two_ne_zero).1 h5
  rw [hl1, one_mul] at e0 e1 t0 t1 t2 r0 r1 r2
  refine eq_of_tangential_eq e0 e1 ?_ ?_ ?_
  · ext i
    fin_cases i
    exacts [t0, t1, t2]
  · ext i
    fin_cases i
    exacts [neg_injective r0, neg_injective r1, neg_injective r2]
  · rw [tang_sq_eq_turn_sq]
    have h4 : turn q.1.1 q.2.1 2 < 0 := hq
    have h5 := pow_pos (neg_pos.2 h4) 2
    nlinarith [sq_nonneg (turn q.1.1 q.2.1 0), sq_nonneg (turn q.1.1 q.2.1 1)]

/-! ### The symmetry and the fibre -/

/-- A map to `S² × S³` with continuous coordinates is continuous. -/
theorem continuous_of_apply {X : Type*} [TopologicalSpace X] {h : X → Source}
    (h1 : ∀ i, Continuous fun x => (h x).1.1 i) (h2 : ∀ i, Continuous fun x => (h x).2.1 i) :
    Continuous h := by
  have h3 : Continuous fun x => (h x).1 :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi h1)).subtype_mk _
  have h4 : Continuous fun x => (h x).2 :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi h2)).subtype_mk _
  exact h3.prodMk h4

/-- The quarter turns `(n₀, n₁, n₂) ↦ (-n₁, n₀, n₂)` and `(a, v₀, v₁, v₂) ↦ (-v₂, v₀, v₁, a)`. -/
def quarterTurn : Source ≃ₜ Source where
  toFun p := (⟨!₂[-p.1.1 1, p.1.1 0, p.1.1 2], mem_sphere_of_sum_sq (by
      have h := axis_sq p.1.2
      simp only [Fin.sum_univ_three, Matrix.cons_val]
      linear_combination h)⟩,
    ⟨!₂[-p.2.1 3, p.2.1 1, p.2.1 2, p.2.1 0], mem_sphere_of_sum_sq (by
      have h := point_sq p.2.2
      simp only [Fin.sum_univ_four, Matrix.cons_val]
      linear_combination h)⟩)
  invFun p := (⟨!₂[p.1.1 1, -p.1.1 0, p.1.1 2], mem_sphere_of_sum_sq (by
      have h := axis_sq p.1.2
      simp only [Fin.sum_univ_three, Matrix.cons_val]
      linear_combination h)⟩,
    ⟨!₂[p.2.1 3, p.2.1 1, p.2.1 2, -p.2.1 0], mem_sphere_of_sum_sq (by
      have h := point_sq p.2.2
      simp only [Fin.sum_univ_four, Matrix.cons_val]
      linear_combination h)⟩)
  left_inv p := by
    refine Prod.ext (Subtype.ext (PiLp.ext fun i => ?_)) (Subtype.ext (PiLp.ext fun i => ?_)) <;>
      fin_cases i <;> simp
  right_inv p := by
    refine Prod.ext (Subtype.ext (PiLp.ext fun i => ?_)) (Subtype.ext (PiLp.ext fun i => ?_)) <;>
      fin_cases i <;> simp
  continuous_toFun := by
    have h3 := continuous_axis_apply
    have h4 := continuous_point_apply
    refine continuous_of_apply (fun i => ?_) fun i => ?_ <;> fin_cases i
    exacts [(h3 1).neg, h3 0, h3 2, (h4 3).neg, h4 1, h4 2, h4 0]
  continuous_invFun := by
    have h3 := continuous_axis_apply
    have h4 := continuous_point_apply
    refine continuous_of_apply (fun i => ?_) fun i => ?_ <;> fin_cases i
    exacts [h3 1, (h3 0).neg, h3 2, h4 3, h4 1, h4 2, (h4 0).neg]

/-- The multiplication of the first coordinate by `c`. -/
abbrev firstRep : Circle →* (EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 3)) :=
  diagonalRep ![MonoidHom.id Circle, 1, 1]

/-- The homeomorphism of the unit sphere given by a linear isometry. -/
def sphereHomeomorph (u : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 3)) :
    Target ≃ₜ Target :=
  u.toHomeomorph.subtype fun x => by
    simp

/-- The base point `n = (0, 1, 0)`, `(a, v) = (0, (1, 0, 0))`. -/
def basePoint : Source :=
  (⟨!₂[0, 1, 0], mem_sphere_of_sum_sq (by simp [Fin.sum_univ_three])⟩,
    ⟨!₂[0, 1, 0, 0], mem_sphere_of_sum_sq (by simp [Fin.sum_univ_four])⟩)

theorem coord_quarterTurn (c : Circle) (hc : (c : ℂ) = Complex.I) (p : Source) :
    coord (quarterTurn (quarterTurn p)) = firstRep c (firstRep c (coord p)) := by
  ext i
  fin_cases i
  · change (⟨-p.2.1 0, -p.1.1 0 * p.2.1 1 + -p.1.1 1 * p.2.1 2 + p.1.1 2 * -p.2.1 3⟩ : ℂ) =
      c * (c * ⟨p.2.1 0, axial p.1.1 p.2.1⟩)
    rw [hc, ← mul_assoc, Complex.I_mul_I]
    refine Complex.ext ?_ ?_
    · simp
    · simp only [Complex.mul_im, Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im,
        axial]
      ring
  · change tangential _ _ 0 = 1 * (1 * tangential _ _ 0)
    rw [one_mul, one_mul]
    refine Complex.ext ?_ ?_
    · change p.2.1 1 - (-p.1.1 0 * p.2.1 1 + -p.1.1 1 * p.2.1 2 + p.1.1 2 * -p.2.1 3) *
        -p.1.1 0 = p.2.1 1 - axial p.1.1 p.2.1 * p.1.1 0
      simp only [axial]
      ring
    · change -(-p.1.1 1 * -p.2.1 3 - p.1.1 2 * p.2.1 2) = -(p.1.1 1 * p.2.1 3 - p.1.1 2 * p.2.1 2)
      ring
  · change tangential _ _ 1 = 1 * (1 * tangential _ _ 1)
    rw [one_mul, one_mul]
    refine Complex.ext ?_ ?_
    · change p.2.1 2 - (-p.1.1 0 * p.2.1 1 + -p.1.1 1 * p.2.1 2 + p.1.1 2 * -p.2.1 3) *
        -p.1.1 1 = p.2.1 2 - axial p.1.1 p.2.1 * p.1.1 1
      simp only [axial]
      ring
    · change -(p.1.1 2 * p.2.1 1 - -p.1.1 0 * -p.2.1 3) = -(p.1.1 2 * p.2.1 1 - p.1.1 0 * p.2.1 3)
      ring

theorem basePoint_mem_upper : basePoint ∈ upper := by
  change (0 : ℝ) * 0 - 1 * 1 < 0
  norm_num

theorem quarterTurn_basePoint_ne : quarterTurn (quarterTurn basePoint) ≠ basePoint := fun h => by
  have h1 : (-1 : ℝ) = 1 := congrArg (fun p : Source => p.1.1 1) h
  norm_num at h1

theorem coord_basePoint : coord basePoint = !₂[0, 1, 0] := by
  ext i
  fin_cases i <;> refine Complex.ext ?_ ?_ <;>
    simp [coord, basePoint, tangential, tang, turn, axial]

/-- The fibre through the base point consists of two points. -/
theorem fibre_basePoint : blowDown ⁻¹' {blowDown basePoint} =
    {basePoint, quarterTurn (quarterTurn basePoint)} := by
  refine Subset.antisymm (fun p hp => ?_) ?_
  · obtain ⟨l, hl, hc⟩ := exists_coord_eq (show blowDown p = blowDown basePoint from hp)
    rw [coord_basePoint] at hc
    have h0 : (⟨p.2.1 0, axial p.1.1 p.2.1⟩ : ℂ) = l * 0 := hc 0
    have h1 : tangential p.1.1 p.2.1 0 = l * 1 := hc 1
    have h2 : tangential p.1.1 p.2.1 1 = l * 0 := hc 2
    rw [mul_zero] at h0 h2
    rw [mul_one] at h1
    have a0 : p.2.1 0 = 0 := congrArg Complex.re h0
    have s0 : p.1.1 0 * p.2.1 1 + p.1.1 1 * p.2.1 2 + p.1.1 2 * p.2.1 3 = 0 := congrArg Complex.im h0
    have t0 : p.2.1 1 - axial p.1.1 p.2.1 * p.1.1 0 = l := congrArg Complex.re h1
    have t1 : p.2.1 2 - axial p.1.1 p.2.1 * p.1.1 1 = 0 := congrArg Complex.re h2
    have r1 : -(p.1.1 2 * p.2.1 1 - p.1.1 0 * p.2.1 3) = 0 := congrArg Complex.im h2
    rw [show axial p.1.1 p.2.1 = 0 from s0, zero_mul, sub_zero] at t0 t1
    have hn := axis_sq p.1.2
    have hx := point_sq p.2.2
    rw [a0, t1] at hx
    rw [t1] at s0
    have n0 : p.1.1 0 = 0 := by
      linear_combination (-p.1.1 0) * hx + p.2.1 1 * s0 + p.2.1 3 * r1
    have n2 : p.1.1 2 = 0 := by
      linear_combination (-p.1.1 2) * hx + p.2.1 3 * s0 - p.2.1 1 * r1
    have r0 : -(p.1.1 1 * p.2.1 3 - p.1.1 2 * p.2.1 2) = 0 := congrArg Complex.im h1
    rw [n0, n2] at hn
    have n1 : p.1.1 1 = 1 ∨ p.1.1 1 = -1 := sq_eq_one_iff.1 (by linarith)
    have x3 : p.2.1 3 = 0 := by
      rw [n2] at r0
      rcases n1 with h | h <;> rw [h] at r0 <;> linarith
    have x1 : p.2.1 1 = 1 := by
      rw [x3] at hx
      nlinarith
    have z : (0 : ℝ) = -0 := neg_zero.symm
    rcases n1 with h | h
    · refine .inl (Prod.ext (Subtype.ext (PiLp.ext fun i => ?_))
        (Subtype.ext (PiLp.ext fun i => ?_))) <;> fin_cases i
      exacts [n0, h, n2, a0, x1, t1, x3]
    · refine .inr (Prod.ext (Subtype.ext (PiLp.ext fun i => ?_))
        (Subtype.ext (PiLp.ext fun i => ?_))) <;> fin_cases i
      exacts [n0.trans z, h, n2, a0.trans z, x1, t1, x3.trans z]
  · rintro p (rfl | rfl)
    · rfl
    · obtain ⟨c, hc⟩ : ∃ c : Circle, (c : ℂ) = Complex.I :=
        ⟨⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩, rfl⟩
      refine Subtype.ext ?_
      rw [coe_blowDown, coe_blowDown, coord_quarterTurn c hc, coord_basePoint]
      have h : firstRep c (firstRep c !₂[0, 1, 0]) = !₂[(0 : ℂ), 1, 0] := by
        ext i
        fin_cases i <;> simp
      rw [h]

/-! ### The degree -/

/-- **The degree of the map** is `2` or `-2`, for all manifold structures and orientations of the
source and of the target. Here `X` and `Y` are homeomorphic to `S² × S³` and to `S⁵`. -/
theorem degree_blowDown {X Y E F : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F Y]
    {n : ℕ} (oX : HomologicalOrientation X E n) (oY : HomologicalOrientation Y F n)
    (hE : finrank ℝ E = n) (hF : finrank ℝ F = n) (e : X ≃ₜ Source) (e' : Y ≃ₜ Target)
    (f : C(X, Y)) (h : ∀ x, e' (f x) = blowDown (e x)) :
    oX.degree oY hE f = 2 ∨ oX.degree oY hE f = -2 := by
  obtain ⟨c, hc⟩ : ∃ c : Circle, (c : ℂ) = Complex.I :=
    ⟨⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩, rfl⟩
  have hf (x : X) : f x = e'.symm (blowDown (e x)) := (e'.eq_symm_apply).2 (h x)
  let A : X ≃ₜ X := (e.trans quarterTurn).trans e.symm
  let B : Y ≃ₜ Y := (e'.trans (sphereHomeomorph (firstRep c))).trans e'.symm
  have hAA (x : X) : A (A x) = e.symm (quarterTurn (quarterTurn (e x))) := by simp [A]
  have hfib (x : X) : f x = f (e.symm basePoint) ↔ blowDown (e x) = blowDown basePoint := by
    rw [hf, hf, e'.symm.injective.eq_iff, e.apply_symm_apply]
  refine degree_eq_two_or_eq_neg_two oX oY hE hF f A B (fun x => ?_) (p := e.symm basePoint) ?_ ?_
    (U := e ⁻¹' upper) (isOpen_upper.preimage e.continuous) ?_ ?_
  · rw [hAA, hf, hf, e.apply_symm_apply]
    simp only [B, Homeomorph.trans_apply, e'.apply_symm_apply]
    exact congrArg e'.symm (Subtype.ext
      (blowDown_eq_of_coord ((firstRep c).trans (firstRep c)) (coord_quarterTurn c hc (e x))))
  · rw [hAA, e.apply_symm_apply]
    exact fun h => quarterTurn_basePoint_ne (e.symm.injective h)
  · ext x
    rw [hAA, e.apply_symm_apply, mem_preimage, mem_singleton_iff, hfib]
    have h1 := Set.ext_iff.1 fibre_basePoint (e x)
    rw [mem_preimage, mem_singleton_iff] at h1
    rw [h1, mem_insert_iff, mem_singleton_iff, mem_insert_iff, mem_singleton_iff,
      e.eq_symm_apply, e.eq_symm_apply]
  · rw [mem_preimage, e.apply_symm_apply]
    exact basePoint_mem_upper
  · intro x hx y hy hxy
    rw [hf, hf] at hxy
    exact e.injective (injOn_blowDown hx hy (e'.symm.injective hxy))

/-- The action of the circle on `S⁵`. -/
instance targetAction : MulAction Circle Target := sphereAction targetRep

/-- The map as an equivariant map in the sense of `TopComb.OrbitDegree.IsEquiv`. -/
theorem isEquiv_blowDown : IsEquiv targetRep blowDown := blowDown_smul

theorem finrank_fixedVec_bot :
    finrank ℝ (fixedVec targetRep (⊥ : Subgroup Circle)) = 4 + 1 + 1 := by
  rw [finrank_fixedVec_diagonalRep (fun _ => True) fun i => by simp]
  simp

/-- **The degree of the map** is `2` or `-2`, for all choices of the manifold structure and of the
orientations. -/
theorem deg_blowDown (r : FixedRow targetRep Source (⊥ : Subgroup Circle)) :
    r.deg blowDown isEquiv_blowDown = 2 ∨ r.deg blowDown isEquiv_blowDown = -2 := by
  have := r.connectedSpace
  let e' := (fixedSphereEquiv (ρ := targetRep) (fun _ _ => rfl)
    (⊥ : Subgroup Circle)).symm.trans (fixedSubMulActionBotHomeomorph Circle Target)
  have : ConnectedSpace (sphere (0 : fixedVec targetRep (⊥ : Subgroup Circle)) 1) :=
    BoundaryDegree.connectedSpace_sphere (m := r.m)
  exact degree_blowDown r.o r.oS r.finrank_eq finrank_euclideanSpace_fin
    (fixedSubMulActionBotHomeomorph Circle Source) e' _ fun x => Subtype.ext rfl

/-- There are such choices: `S² × S³` and `S⁵` are orientable. -/
theorem nonempty_fixedRow :
    Nonempty (FixedRow targetRep Source (⊥ : Subgroup Circle)) := by
  have : Fact (finrank ℝ (fixedVec targetRep (⊥ : Subgroup Circle)) = 4 + 1 + 1) :=
    ⟨finrank_fixedVec_bot⟩
  have hd : finrank ℝ Model = 4 + 1 := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := Source) hd
  obtain ⟨oV⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := fixedVec targetRep (⊥ : Subgroup Circle)) finrank_fixedVec_bot
  let e := fixedSubMulActionBotHomeomorph Circle Source
  let _ : ChartedSpace Model (fixedSubMulAction (⊥ : Subgroup Circle) Source) := e.symm.chartedSpace
  exact ⟨{
    E := Model
    connectedSpace := e.symm.surjective.connectedSpace e.symm.continuous
    m := 4
    finrank_eq := hd
    o := o.comap e.isOpenEmbedding
    oS := EquivHopf.sphereBoundaryOrientation (m := 4) oV }⟩

/-- The degree of the map as a map between manifolds is `2` or `-2`, for all choices of the manifold
structures and of the orientations. -/
theorem deg_blowDown_manifold (r : DegreeRow Source Target (⊥ : Subgroup Circle))
    (h : ∀ (c : Circle) p, blowDown (c • p) = c • blowDown p) :
    r.deg blowDown h = 2 ∨ r.deg blowDown h = -2 := by
  have := r.connectedSpace
  have := r.connectedSpace'
  exact degree_blowDown r.o r.o' r.finrank_eq r.finrank_eq'
    (fixedSubMulActionBotHomeomorph Circle Source)
    (fixedSubMulActionBotHomeomorph Circle Target) _ fun x => rfl

theorem nonempty_degreeRow :
    Nonempty (DegreeRow Source Target (⊥ : Subgroup Circle)) := by
  obtain ⟨r⟩ := nonempty_fixedRow
  let e := fixedSphereEquiv (ρ := targetRep) (fun _ _ => rfl) (⊥ : Subgroup Circle)
  have : ConnectedSpace (sphere (0 : fixedVec targetRep (⊥ : Subgroup Circle)) 1) :=
    BoundaryDegree.connectedSpace_sphere (m := r.m)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (r.m + 1)))
    (fixedSubMulAction (⊥ : Subgroup Circle) Target) := e.symm.chartedSpace
  exact ⟨{
    E := r.E
    F := EuclideanSpace ℝ (Fin (r.m + 1))
    connectedSpace := r.connectedSpace
    connectedSpace' := e.symm.surjective.connectedSpace e.symm.continuous
    m := r.m
    finrank_eq := r.finrank_eq
    finrank_eq' := finrank_euclideanSpace_fin
    o := r.o
    o' := r.oS.comap e.isOpenEmbedding }⟩

/-- The fixed set of the circle in `S⁵` is a circle. -/
theorem coveringDim_fixed_target :
    coveringDim (fixedSubMulAction (⊤ : Subgroup Circle) Target) = (1 : ℕ) := by
  refine coveringDim_fixedSphere (ρ := targetRep) (fun _ _ => rfl) ?_
  obtain ⟨c, hc⟩ := exists_ne_one
  rw [finrank_fixedVec_diagonalRep (fun i => i = 0) fun i => ?_]
  · simp
  · fin_cases i
    · simp
    · simpa using ⟨c, hc⟩
    · simpa using ⟨c, hc⟩

end TopComb.TangentRotation
