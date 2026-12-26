module

public import TopComb.HyperbolicPlane.LengthMetric
public import TopComb.HyperbolicPlane.Homogeneity
public import TauCeti.Analysis.Complex.Conformal.Poincare.Isometry.Classification
public import TauCeti.Analysis.Complex.Conformal.Poincare.OrthogonalCircle

/-!
# Motions and lines of the disc of curvature `-1`

The points of `ScaledSpace 2 PoincareDisc`, the open unit disc with its metric of curvature `-1`,
are written as complex numbers by `discCoe`.

## Main results

* `isometry_disc_iff_exists_formula`: the isometries of the disc are exactly the maps
  `z ↦ (α z + β) / (β̄ z + ᾱ)` and `z ↦ (α z̄ + β) / (β̄ z̄ + ᾱ)` with `|α|² - |β|² = 1`.
* `closure_elementaryDiscMotions`: rotations, reflections in diameters and inversions in circles
  orthogonal to the unit circle generate the isometry group.
* `exists_isometry_range_discCoe_iff`: the lines are the diameters and the arcs of circles
  orthogonal to the unit circle.
* `exists_isometryEquiv_disc_diameter`: two points are mapped to one diameter by an isometry.
* `isFullyHomogeneous_disc`, `isIsotropic_disc`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS 2001, Section 5.3.1.
-/

@[expose] public section

open Set Filter Complex TauCeti TopComb.MetricConvergence
open scoped UpperHalfPlane ComplexConjugate

noncomputable section

namespace TopComb.HyperbolicPlane

/-! ### Two families of isometries -/

/-- Complex conjugation as an isometry of the disc. -/
def discConj : ScaledSpace 2 PoincareDisc ≃ᵢ ScaledSpace 2 PoincareDisc :=
  scaledCongr 2 PoincareDisc.starIsometryEquiv

theorem discCoe_discConj (z : ScaledSpace 2 PoincareDisc) :
    discCoe (discConj z) = conj (discCoe z) := by
  change ((PoincareDisc.toUnitDisc (PoincareDisc.starIsometryEquiv ((toScaled 2).symm z)) :
    Complex.UnitDisc) : ℂ) = _
  rw [PoincareDisc.starIsometryEquiv_apply]
  simp [discCoe]

/-- The isometry `z ↦ u (z - a) / (1 - ā z)` of the disc. -/
def discAut (u : Circle) (a : Complex.UnitDisc) :
    ScaledSpace 2 PoincareDisc ≃ᵢ ScaledSpace 2 PoincareDisc :=
  scaledCongr 2 (PoincareDisc.unitDiscStandardAutomorphismIsometryEquiv u a)

theorem discCoe_discAut (u : Circle) (a : Complex.UnitDisc) (z : ScaledSpace 2 PoincareDisc) :
    discCoe (discAut u a z) = u * ((discCoe z - a) / (1 - conj (a : ℂ) * discCoe z)) := by
  change ((PoincareDisc.toUnitDisc (PoincareDisc.unitDiscStandardAutomorphismIsometryEquiv u a
    ((toScaled 2).symm z)) : Complex.UnitDisc) : ℂ) = _
  rw [PoincareDisc.unitDiscStandardAutomorphismIsometryEquiv_apply,
    PoincareDisc.toUnitDisc_toPoincare, coe_unitDiscStandardAutomorphismEquiv_apply]
  rfl

private theorem one_sub_ne_zero {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) : 1 - conj a * w ≠ 0 := by
  intro h
  have h1 : ‖conj a * w‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_mul, norm_conj] at h1
  nlinarith [norm_nonneg a, norm_nonneg w]

/-- The isometries of the disc in terms of `discAut` and `discConj`. -/
theorem isometry_disc_iff_exists_discAut
    {f : ScaledSpace 2 PoincareDisc → ScaledSpace 2 PoincareDisc} :
    Isometry f ↔ ∃ (u : Circle) (a : Complex.UnitDisc),
      (∀ z, f z = discAut u a z) ∨ ∀ z, f z = discAut u a (discConj z) := by
  constructor
  · intro hf
    have h1 : Isometry fun z : PoincareDisc ↦ (toScaled 2).symm (f (toScaled 2 z)) := by
      refine Isometry.of_dist_eq fun x y ↦ ?_
      have h2 := hf.dist_eq (toScaled 2 x) (toScaled 2 y)
      rw [dist_toScaled, dist_scaledSpace] at h2
      exact mul_left_cancel₀ (by norm_num) h2
    have h2 :=
      PoincareDisc.isometry_iff_exists_eq_unitDiscStandardAutomorphismIsometryEquiv_or_comp_star.1
        h1
    obtain ⟨u, a, h | h⟩ := h2
    · exact ⟨u, a, .inl fun z ↦ congrArg (toScaled 2) (h ((toScaled 2).symm z))⟩
    · exact ⟨u, a, .inr fun z ↦ congrArg (toScaled 2) (h ((toScaled 2).symm z))⟩
  · rintro ⟨u, a, h | h⟩
    · rw [funext h]
      exact (discAut u a).isometry
    · rw [funext h]
      exact (discAut u a).isometry.comp discConj.isometry

/-! ### Linear fractional form -/

private theorem exists_coeff (u : Circle) (a : Complex.UnitDisc) :
    ∃ α β : ℂ, ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1 ∧ ∀ w : ℂ, ‖w‖ < 1 →
      (u : ℂ) * ((w - a) / (1 - conj (a : ℂ) * w)) = (α * w + β) / (conj β * w + conj α) := by
  let v : ℂ := Circle.exp (arg (u : ℂ) / 2)
  have hv : v ^ 2 = u := by
    have h1 : v ^ 2 = ((Circle.exp (arg (u : ℂ) / 2) ^ 2 : Circle) : ℂ) := by simp [v]
    rw [h1, ← Circle.exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
      Circle.exp_arg]
  have hvn : ‖v‖ = 1 := Circle.norm_coe _
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hvn]; exact one_ne_zero)
  have hvc : conj v = v⁻¹ := (Complex.inv_eq_conj hvn).symm
  have ha : ‖(a : ℂ)‖ < 1 := a.norm_lt_one
  have hs2 : 0 < 1 - ‖(a : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (a : ℂ)]
  let s : ℝ := √(1 - ‖(a : ℂ)‖ ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 hs2
  have hsq : s ^ 2 = 1 - ‖(a : ℂ)‖ ^ 2 := Real.sq_sqrt hs2.le
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  refine ⟨v / s, -(v * a) / s, ?_, fun w hw ↦ ?_⟩
  · rw [norm_div, norm_div, norm_neg, norm_mul, hvn, norm_real, Real.norm_of_nonneg hs.le, one_mul,
      div_pow, div_pow, ← sub_div, one_pow, ← hsq, div_self (pow_ne_zero 2 hs.ne')]
  · have h1 := one_sub_ne_zero ha hw
    have h2 : conj (-(v * a) / s) * w + conj (v / s) = v⁻¹ / s * (1 - conj (a : ℂ) * w) := by
      simp only [map_div₀, map_neg, map_mul, conj_ofReal, hvc]
      ring
    rw [h2, ← hv]
    field_simp
    ring

private theorem exists_discAut {α β : ℂ} (h : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1) :
    ∃ (u : Circle) (a : Complex.UnitDisc), ∀ w : ℂ, ‖w‖ < 1 →
      (u : ℂ) * ((w - a) / (1 - conj (a : ℂ) * w)) = (α * w + β) / (conj β * w + conj α) := by
  have hα : 0 < ‖α‖ := by
    by_contra h1
    have h2 : ‖α‖ = 0 := le_antisymm (not_lt.1 h1) (norm_nonneg _)
    rw [h2] at h
    nlinarith [sq_nonneg ‖β‖]
  have hα0 : α ≠ 0 := norm_pos_iff.1 hα
  have hαc : conj α ≠ 0 := (map_ne_zero _).2 hα0
  have hlt : ‖β‖ < ‖α‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 hα.le ?_
    linarith
  have ha : ‖-β / α‖ < 1 := by rwa [norm_div, norm_neg, div_lt_one hα]
  refine ⟨Circle.ofConjDivSelf α⁻¹ (inv_ne_zero hα0), Complex.UnitDisc.mk _ ha, fun w hw ↦ ?_⟩
  have h1 := one_sub_ne_zero ha hw
  rw [Complex.UnitDisc.coe_mk]
  have h2 : conj β * w + conj α = conj α * (1 - conj (-β / α) * w) := by
    rw [map_div₀, map_neg]
    field_simp
    ring
  have h3 : ((Circle.ofConjDivSelf α⁻¹ (inv_ne_zero hα0) : Circle) : ℂ) = α / conj α := by
    simp [Circle.ofConjDivSelf, div_eq_mul_inv, mul_comm]
  rw [h2, h3]
  generalize 1 - conj (-β / α) * w = D at h1
  field_simp
  ring

/-- **The motions of the disc.** The isometries of the open unit disc with the metric of curvature
`-1` are exactly the maps `z ↦ (α z + β) / (β̄ z + ᾱ)` and `z ↦ (α z̄ + β) / (β̄ z̄ + ᾱ)` with
complex numbers `α`, `β` such that `|α|² - |β|² = 1`. -/
theorem isometry_disc_iff_exists_formula
    {f : ScaledSpace 2 PoincareDisc → ScaledSpace 2 PoincareDisc} :
    Isometry f ↔ ∃ α β : ℂ, ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1 ∧
      ((∀ z, discCoe (f z) = (α * discCoe z + β) / (conj β * discCoe z + conj α)) ∨
        ∀ z, discCoe (f z) =
          (α * conj (discCoe z) + β) / (conj β * conj (discCoe z) + conj α)) := by
  have hc (z : ScaledSpace 2 PoincareDisc) : ‖conj (discCoe z)‖ < 1 := by
    rw [norm_conj]; exact norm_discCoe_lt_one z
  rw [isometry_disc_iff_exists_discAut]
  constructor
  · rintro ⟨u, a, h⟩
    obtain ⟨α, β, h1, h2⟩ := exists_coeff u a
    refine ⟨α, β, h1, h.imp (fun h z ↦ ?_) fun h z ↦ ?_⟩
    · rw [h, discCoe_discAut, h2 _ (norm_discCoe_lt_one z)]
    · rw [h, discCoe_discAut, discCoe_discConj, h2 _ (hc z)]
  · rintro ⟨α, β, h1, h⟩
    obtain ⟨u, a, h2⟩ := exists_discAut h1
    refine ⟨u, a, h.imp (fun h z ↦ discCoe_injective ?_) fun h z ↦ discCoe_injective ?_⟩
    · rw [h, discCoe_discAut, h2 _ (norm_discCoe_lt_one z)]
    · rw [h, discCoe_discAut, discCoe_discConj, h2 _ (hc z)]

/-- Every isometry of the disc to itself is surjective. -/
theorem exists_isometryEquiv_of_isometry_disc
    {f : ScaledSpace 2 PoincareDisc → ScaledSpace 2 PoincareDisc} (hf : Isometry f) :
    ∃ F : ScaledSpace 2 PoincareDisc ≃ᵢ ScaledSpace 2 PoincareDisc, ⇑F = f := by
  obtain ⟨u, a, h | h⟩ := isometry_disc_iff_exists_discAut.1 hf
  · exact ⟨discAut u a, (funext h).symm⟩
  · exact ⟨discConj.trans (discAut u a), (funext h).symm⟩

/-! ### Generators -/

theorem inversion_eq_div (c : ℂ) (R : ℝ) {z : ℂ} (hz : z ≠ c) :
    EuclideanGeometry.inversion c R z =
      (c * conj z - (‖c‖ ^ 2 - R ^ 2 : ℝ)) / (conj z - conj c) := by
  have h1 : z - c ≠ 0 := sub_ne_zero.2 hz
  have h2 : conj z - conj c ≠ 0 := by rw [← map_sub]; exact (map_ne_zero _).2 h1
  have h3 : ((dist z c : ℝ) : ℂ) ^ 2 = (z - c) * (conj z - conj c) := by
    rw [dist_eq_norm, ← ofReal_pow, ← normSq_eq_norm_sq, ← mul_conj, map_sub]
  have h4 : ((‖c‖ : ℝ) : ℂ) ^ 2 = c * conj c := by
    rw [← ofReal_pow, ← normSq_eq_norm_sq, ← mul_conj]
  rw [EuclideanGeometry.inversion, vsub_eq_sub, vadd_eq_add, div_pow, real_smul, ofReal_div,
    ofReal_pow, ofReal_pow, h3]
  push_cast
  rw [h4]
  field_simp
  ring

/-- The inversion in a circle that is orthogonal to the unit circle is an isometry of the disc. -/
theorem exists_isometryEquiv_disc_inversion {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ‖c‖ ^ 2 = R ^ 2 + 1) :
    ∃ F : ScaledSpace 2 PoincareDisc ≃ᵢ ScaledSpace 2 PoincareDisc,
      ∀ z, discCoe (F z) = EuclideanGeometry.inversion c R (discCoe z) := by
  have hR0 : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  have h1 : ‖I * c / R‖ ^ 2 - ‖-I / (R : ℂ)‖ ^ 2 = 1 := by
    rw [norm_div, norm_div, norm_mul, norm_neg, norm_I, one_mul, norm_real,
      Real.norm_of_nonneg hR.le, div_pow, div_pow, ← sub_div, hc, one_pow, add_sub_cancel_right,
      div_self (pow_ne_zero 2 hR.ne')]
  obtain ⟨u, a, h2⟩ := exists_discAut h1
  refine ⟨discConj.trans (discAut u a), fun z ↦ ?_⟩
  have hz := norm_discCoe_lt_one z
  have hne : discCoe z ≠ c := by
    intro h
    rw [h] at hz
    nlinarith [norm_nonneg c]
  change discCoe (discAut u a (discConj z)) = _
  have h3 : conj (discCoe z) - conj c ≠ 0 := by
    rw [← map_sub]; exact (map_ne_zero _).2 (sub_ne_zero.2 hne)
  rw [discCoe_discAut, discCoe_discConj, h2 _ (by rwa [norm_conj]), inversion_eq_div c R hne, hc,
    add_sub_cancel_left]
  have h4 : conj (-I / (R : ℂ)) * conj (discCoe z) + conj (I * c / R) =
      I / R * (conj (discCoe z) - conj c) := by
    simp only [map_div₀, map_neg, map_mul, conj_I, conj_ofReal]
    ring
  rw [h4, ofReal_one]
  field_simp
  ring

/-- The **elementary motions of the disc**: the rotations about the centre, the reflections in the
diameters `ℝ v`, `|v| = 1`, and the inversions in circles orthogonal to the unit circle. -/
def elementaryDiscMotions : Set (ScaledSpace 2 PoincareDisc ≃ᵢ ScaledSpace 2 PoincareDisc) :=
  {F | (∃ u : Circle, ∀ z, discCoe (F z) = u * discCoe z) ∨
    (∃ v : Circle, ∀ z, discCoe (F z) = v ^ 2 * conj (discCoe z)) ∨
    ∃ (c : ℂ) (R : ℝ), 0 < R ∧ ‖c‖ ^ 2 = R ^ 2 + 1 ∧
      ∀ z, discCoe (F z) = EuclideanGeometry.inversion c R (discCoe z)}

private theorem discConj_mem : discConj ∈ Subgroup.closure elementaryDiscMotions :=
  Subgroup.subset_closure (.inr (.inl ⟨1, fun z ↦ by simp [discCoe_discConj]⟩))

private theorem discAut_mem (u : Circle) (a : Complex.UnitDisc) :
    discAut u a ∈ Subgroup.closure elementaryDiscMotions := by
  have hrot (u : Circle) : discAut u 0 ∈ Subgroup.closure elementaryDiscMotions :=
    Subgroup.subset_closure (.inl ⟨u, fun z ↦ by simp [discCoe_discAut]⟩)
  by_cases ha0 : a = 0
  · rw [ha0]; exact hrot u
  have ha0' : (a : ℂ) ≠ 0 := fun h ↦ ha0 (Complex.UnitDisc.coe_injective (by simpa using h))
  have hac : conj (a : ℂ) ≠ 0 := (map_ne_zero _).2 ha0'
  have ha := a.norm_lt_one
  have hpos : 0 < ‖(a : ℂ)‖ := norm_pos_iff.2 ha0'
  have h1 : 1 < ‖(a : ℂ)⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ hpos).2 ha
  have h2 : 0 < ‖(a : ℂ)⁻¹‖ ^ 2 - 1 := by nlinarith
  have h3 : ‖(a : ℂ)⁻¹‖ ^ 2 = √(‖(a : ℂ)⁻¹‖ ^ 2 - 1) ^ 2 + 1 := by
    rw [Real.sq_sqrt h2.le, sub_add_cancel]
  obtain ⟨N, hN⟩ := exists_isometryEquiv_disc_inversion (Real.sqrt_pos.2 h2) h3
  let w : Circle := Circle.ofConjDivSelf (a : ℂ) ha0'
  have hw : (w : ℂ) = conj (a : ℂ) / a := rfl
  have key : discAut u a = discAut (-(u * w⁻¹)) 0 * (N * discConj) := by
    refine IsometryEquiv.ext fun z ↦ discCoe_injective ?_
    change _ = discCoe (discAut (-(u * w⁻¹)) 0 (N (discConj z)))
    have hz := norm_discCoe_lt_one z
    have hne : discCoe (discConj z) ≠ (a : ℂ)⁻¹ := by
      intro h
      have h4 := norm_discCoe_lt_one (discConj z)
      rw [h] at h4
      exact h4.not_gt h1
    have h5 := one_sub_ne_zero ha hz
    have h6 : discCoe z - (conj (a : ℂ))⁻¹ ≠ 0 := by
      intro h
      apply h5
      rw [sub_eq_zero.1 h, mul_inv_cancel₀ hac, sub_self]
    rw [discCoe_discAut, discCoe_discAut, hN, inversion_eq_div _ _ hne, discCoe_discConj, conj_conj,
      map_inv₀, sub_eq_iff_eq_add'.2 h3]
    have h7 : discCoe z - (conj (a : ℂ))⁻¹ = -(1 - conj (a : ℂ) * discCoe z) / conj (a : ℂ) := by
      field_simp
      ring
    rw [h7]
    simp only [Circle.coe_neg, Circle.coe_mul, Circle.coe_inv, hw, Complex.UnitDisc.coe_zero,
      map_zero, zero_mul, sub_zero, div_one, ofReal_one]
    generalize 1 - conj (a : ℂ) * discCoe z = D at h5
    field_simp
  rw [key]
  exact mul_mem (hrot _) (mul_mem (Subgroup.subset_closure (.inr (.inr ⟨_, _, Real.sqrt_pos.2 h2,
    h3, hN⟩))) discConj_mem)

/-- **The elementary motions of the disc generate its isometry group.** -/
theorem closure_elementaryDiscMotions : Subgroup.closure elementaryDiscMotions = ⊤ := by
  refine eq_top_iff.2 fun F _ ↦ ?_
  obtain ⟨u, a, h | h⟩ := isometry_disc_iff_exists_discAut.1 F.isometry
  · rw [IsometryEquiv.ext h]
    exact discAut_mem u a
  · have : F = discAut u a * discConj := IsometryEquiv.ext h
    rw [this]
    exact mul_mem (discAut_mem u a) discConj_mem

/-! ### Lines -/

/-- **The lines of the disc.** A subset of the plane is the image of a line of the disc of curvature
`-1` if and only if it is a diameter or the intersection of the disc with a circle orthogonal to the
unit circle. -/
theorem exists_isometry_range_discCoe_iff {S : Set ℂ} :
    (∃ γ : ℝ → ScaledSpace 2 PoincareDisc, Isometry γ ∧ range (discCoe ∘ γ) = S) ↔
      (∃ v : ℂ, ‖v‖ = 1 ∧ S = Metric.ball 0 1 ∩ {z : ℂ | (v * z).im = 0}) ∨
        ∃ (c : ℂ) (R : ℝ), 0 < R ∧ ‖c‖ ^ 2 = R ^ 2 + 1 ∧
          S = Metric.ball 0 1 ∩ Metric.sphere c R := by
  rw [← PoincareDisc.exists_isometry_range_coe_toUnitDisc_eq_iff]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨fun t ↦ (toScaled 2).symm (γ (2 * t)), Isometry.of_dist_eq fun s t ↦ ?_, ?_⟩
    · have h1 := hγ.dist_eq (2 * s) (2 * t)
      rw [dist_scaledSpace, Real.dist_eq, ← mul_sub, abs_mul] at h1
      exact mul_left_cancel₀ (by norm_num) h1
    · exact (mul_left_surjective₀ (two_ne_zero (α := ℝ))).range_comp (discCoe ∘ γ)
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨fun t ↦ toScaled 2 (γ (t / 2)), Isometry.of_dist_eq fun s t ↦ ?_, ?_⟩
    · rw [dist_toScaled, hγ.dist_eq, Real.dist_eq, Real.dist_eq, ← abs_mul]
      congr 1
      ring
    · exact Function.Surjective.range_comp (f := fun t : ℝ ↦ t / 2)
        (fun t ↦ ⟨t * 2, mul_div_cancel_right₀ t two_ne_zero⟩)
        fun t ↦ ((PoincareDisc.toUnitDisc (γ t) : Complex.UnitDisc) : ℂ)

/-! ### Homogeneity -/

/-- For two points of the disc some isometry maps the first point to the centre and the second one
to a point of the radius `[0, 1)`. -/
theorem exists_isometryEquiv_disc_diameter (z w : ScaledSpace 2 PoincareDisc) :
    ∃ F : ScaledSpace 2 PoincareDisc ≃ᵢ ScaledSpace 2 PoincareDisc,
      discCoe (F z) = 0 ∧ ∃ r : ℝ, 0 ≤ r ∧ discCoe (F w) = r := by
  let a : Complex.UnitDisc := Complex.UnitDisc.mk (discCoe z) (norm_discCoe_lt_one z)
  let q : ℂ := (discCoe w - a) / (1 - conj (a : ℂ) * discCoe w)
  refine ⟨discAut (Circle.exp (-arg q)) a, ?_, ‖q‖, norm_nonneg _, ?_⟩
  · rw [discCoe_discAut]
    simp [a]
  · rw [discCoe_discAut]
    change _ * q = _
    nth_rw 2 [← norm_mul_exp_arg_mul_I q]
    rw [Circle.coe_exp, mul_left_comm, ← Complex.exp_add]
    simp

/-- **The disc of curvature `-1` is fully homogeneous.** -/
theorem isFullyHomogeneous_disc : IsFullyHomogeneous (ScaledSpace 2 PoincareDisc) :=
  isFullyHomogeneous_upperHalfPlane.of_isometryEquiv inversionIsometryEquiv

/-- **The disc of curvature `-1` is isotropic.** -/
theorem isIsotropic_disc :
    IsIsotropic (⊤ : Subgroup (ScaledSpace 2 PoincareDisc ≃ᵢ ScaledSpace 2 PoincareDisc)) :=
  isIsotropic_upperHalfPlane.of_isometryEquiv inversionIsometryEquiv

end TopComb.HyperbolicPlane
