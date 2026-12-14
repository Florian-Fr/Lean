module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section

/-!
# The 2-sphere as a suspension of the circle

The clutching construction glues bundles over the two hemispheres of `S²` along the equator. Here
`S²` is the unit sphere of `ℝ³` (the same type as `TopComb.Examples.Sphere 2`), parametrized by
the cylinder `[0, 1] × S¹` through
`(t, z) ↦ (sin (π t) Re z, sin (π t) Im z, - cos (π t))`,
which collapses `{0} × S¹` to the south pole and `{1} × S¹` to the north pole. For a compact
Hausdorff space `X`, the induced map `X × [0, 1] × S¹ → X × S²` is a quotient map, and continuous
functions on the cylinder that are constant on the two ends descend to `X × S²`.

* `TopComb.KTheory.Sphere2`: the unit sphere of `ℝ³`;
* `TopComb.KTheory.suspPt`: the parametrization, with `suspPt_eq_iff` and `suspPt_surjective`;
* `TopComb.KTheory.isQuotientMap_suspMap`, `TopComb.KTheory.descendS2`: descent of functions.
-/

noncomputable section

namespace TopComb.KTheory

open Real Metric

/-- The unit sphere of `ℝ³`. -/
abbrev Sphere2 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The vector `(sin (π t) Re z, sin (π t) Im z, - cos (π t))`. -/
def suspVec (t : unitInterval) (z : Circle) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![sin (π * t) * (z : ℂ).re, sin (π * t) * (z : ℂ).im, -cos (π * t)]

theorem suspVec_apply (t : unitInterval) (z : Circle) (i : Fin 3) :
    suspVec t z i = ![sin (π * t) * (z : ℂ).re, sin (π * t) * (z : ℂ).im, -cos (π * t)] i := rfl

theorem norm_circle_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Complex.sq_norm (z : ℂ)
  rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
  linarith

theorem suspVec_mem (t : unitInterval) (z : Circle) : suspVec t z ∈ sphere (0 : _) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [suspVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_pow, neg_sq]
  have h1 := norm_circle_sq z
  have h2 := sin_sq_add_cos_sq (π * t)
  linear_combination sin (π * t) ^ 2 * h1 + h2

theorem continuous_suspVec : Continuous fun p : unitInterval × Circle => suspVec p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The parametrization of `S²` by the cylinder `[0, 1] × S¹`. -/
def suspPt : C(unitInterval × Circle, Sphere2) :=
  ⟨fun p => ⟨suspVec p.1 p.2, suspVec_mem p.1 p.2⟩,
    continuous_suspVec.subtype_mk _⟩

theorem suspPt_apply_coe (t : unitInterval) (z : Circle) :
    (suspPt (t, z) : EuclideanSpace ℝ (Fin 3)) = suspVec t z := rfl

theorem suspPt_eq_iff {t t' : unitInterval} {z z' : Circle} :
    suspPt (t, z) = suspPt (t', z') ↔ t = t' ∧ (t = 0 ∨ t = 1 ∨ z = z') := by
  constructor
  · intro h
    have hv : suspVec t z = suspVec t' z' := congrArg Subtype.val h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hv
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hv
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hv
    simp only [suspVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, neg_inj] at h0 h1 h2
    have htt : t = t' := by
      have hmem : ∀ s : unitInterval, π * s ∈ Set.Icc 0 π := fun s =>
        ⟨by have := s.2.1; positivity, by nlinarith [s.2.2, pi_pos]⟩
      have := injOn_cos (hmem t) (hmem t') h2
      exact Subtype.ext (by nlinarith [pi_pos])
    subst htt
    refine ⟨rfl, ?_⟩
    by_cases h01 : t = 0 ∨ t = 1
    · rcases h01 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    simp only [not_or] at h01
    have hpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => h01.1 (Subtype.ext h.symm)
    have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => h01.2 (Subtype.ext h)
    have hs : sin (π * t) ≠ 0 :=
      (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])).ne'
    right; right
    apply Circle.ext
    apply Complex.ext
    · exact mul_left_cancel₀ hs h0
    · exact mul_left_cancel₀ hs h1
  · rintro ⟨rfl, h | h | rfl⟩
    · subst h; apply Subtype.ext; change suspVec _ z = suspVec _ z'
      ext i; fin_cases i <;> simp [suspVec]
    · subst h; apply Subtype.ext; change suspVec _ z = suspVec _ z'
      ext i; fin_cases i <;> simp [suspVec]
    · rfl

theorem suspPt_zero (z : Circle) : suspPt (0, z) = suspPt (0, 1) :=
  suspPt_eq_iff.2 ⟨rfl, Or.inl rfl⟩

theorem suspPt_one (z : Circle) : suspPt (1, z) = suspPt (1, 1) :=
  suspPt_eq_iff.2 ⟨rfl, Or.inr (Or.inl rfl)⟩

theorem suspPt_surjective : Function.Surjective suspPt := by
  rintro ⟨v, hv⟩
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, one_pow] at hv
  set a := v 0
  set b := v 1
  set c := v 2
  have hc1 : -1 ≤ -c := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (c - 1)]
  have hc2 : -c ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (c + 1)]
  set t : unitInterval := ⟨arccos (-c) / π, div_nonneg (arccos_nonneg _) pi_pos.le,
    (div_le_one pi_pos).2 (arccos_le_pi _)⟩
  have hπt : π * (t : ℝ) = arccos (-c) := by
    simp only [t]; field_simp
  set r := √(a ^ 2 + b ^ 2)
  have hsin : sin (π * t) = r := by
    rw [hπt, sin_arccos, neg_sq]; congr 1; linarith
  have hcos : cos (π * t) = -c := by rw [hπt, cos_arccos hc1 hc2]
  by_cases hr : r = 0
  · have hab : a ^ 2 + b ^ 2 = 0 := by
      rw [Real.sqrt_eq_zero (by positivity)] at hr; exact hr
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    refine ⟨(t, 1), Subtype.ext ?_⟩
    change suspVec t 1 = v
    ext i; fin_cases i <;> simp [suspVec, hsin, hr, hcos, ha, hb, a, b, c]
  · have hrpos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    have hnorm : ‖((a : ℂ) + b * Complex.I) / r‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrpos.le, div_eq_one_iff_eq hr,
        Complex.norm_eq_sqrt_sq_add_sq]
      simp [r]
    let z : Circle := ⟨((a : ℂ) + b * Complex.I) / r, mem_sphere_zero_iff_norm.2 hnorm⟩
    have hz : (z : ℂ) = ((a : ℂ) + b * Complex.I) / r := rfl
    have hre : (z : ℂ).re = a / r := by
      rw [hz, Complex.div_ofReal_re]; simp
    have him : (z : ℂ).im = b / r := by
      rw [hz, Complex.div_ofReal_im]; simp
    refine ⟨(t, z), Subtype.ext ?_⟩
    change suspVec t z = v
    ext i; fin_cases i
    · simp [suspVec, hsin, hre, a]; field_simp
    · simp [suspVec, hsin, him, b]; field_simp
    · simp [suspVec, hcos, c]

variable {X : Type*} [TopologicalSpace X]

/-- The map `X × [0, 1] × S¹ → X × S²`. -/
def suspMap (X : Type*) [TopologicalSpace X] : C(X × unitInterval × Circle, X × Sphere2) :=
  ⟨fun p => (p.1, suspPt (p.2.1, p.2.2)), by fun_prop⟩

@[simp]
theorem suspMap_apply (p : X × unitInterval × Circle) :
    suspMap X p = (p.1, suspPt (p.2.1, p.2.2)) := rfl

theorem suspMap_surjective : Function.Surjective (suspMap X) := by
  rintro ⟨x, q⟩
  obtain ⟨⟨t, z⟩, h⟩ := suspPt_surjective q
  exact ⟨(x, t, z), by simp [h]⟩

theorem isQuotientMap_suspMap [CompactSpace X] [T2Space X] :
    Topology.IsQuotientMap (suspMap X) :=
  IsClosedMap.isQuotientMap ((suspMap X).continuous.isClosedMap) (suspMap X).continuous
    suspMap_surjective

theorem suspMap_eq_iff {p q : X × unitInterval × Circle} :
    suspMap X p = suspMap X q ↔ p.1 = q.1 ∧ p.2.1 = q.2.1 ∧
      (p.2.1 = 0 ∨ p.2.1 = 1 ∨ p.2.2 = q.2.2) := by
  obtain ⟨x, t, z⟩ := p
  obtain ⟨x', t', z'⟩ := q
  simp [suspMap_apply, Prod.ext_iff, suspPt_eq_iff]

/-- A continuous function on the cylinder `X × [0, 1] × S¹` that is constant on the two ends
descends to `X × S²`. -/
def descendS2 [CompactSpace X] [T2Space X] {Y : Type*} [TopologicalSpace Y]
    (F : C(X × unitInterval × Circle, Y)) (h0 : ∀ x z, F (x, 0, z) = F (x, 0, 1))
    (h1 : ∀ x z, F (x, 1, z) = F (x, 1, 1)) : C(X × Sphere2, Y) :=
  isQuotientMap_suspMap.lift F <| by
    intro p q hpq
    obtain ⟨x, t, z⟩ := p
    obtain ⟨x', t', z'⟩ := q
    obtain ⟨hx, ht, h⟩ := suspMap_eq_iff.1 hpq
    simp only at hx ht h
    subst hx ht
    rcases h with h | h | h
    · subst h; rw [h0, h0 x z']
    · subst h; rw [h1, h1 x z']
    · subst h; rfl

@[simp]
theorem descendS2_apply [CompactSpace X] [T2Space X] {Y : Type*} [TopologicalSpace Y]
    (F : C(X × unitInterval × Circle, Y)) (h0 : ∀ x z, F (x, 0, z) = F (x, 0, 1))
    (h1 : ∀ x z, F (x, 1, z) = F (x, 1, 1)) (p : X × unitInterval × Circle) :
    descendS2 F h0 h1 (suspMap X p) = F p := by
  unfold descendS2
  rw [← ContinuousMap.comp_apply, Topology.IsQuotientMap.lift_comp]

/-- Two continuous functions on `X × S²` agreeing on the cylinder agree. -/
theorem ext_suspMap {Y : Type*} {f g : X × Sphere2 → Y}
    (h : ∀ p, f (suspMap X p) = g (suspMap X p)) : f = g := by
  funext q
  obtain ⟨p, rfl⟩ := suspMap_surjective q
  exact h p

end TopComb.KTheory
