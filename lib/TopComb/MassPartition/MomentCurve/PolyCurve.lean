module

public import TopComb.MassPartition.Reductions
public import Mathlib.Algebra.Polynomial.Basis
public import TopComb.MassPartition.MomentCurve.SignRegions
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Polynomial curves and interval masses

A `PolyCurve d` is a curve `γ(t) = (b₁(t), …, b_d(t))` in `ℝ^d` such that `1, b₁, …, b_d` is a
basis of the polynomials of degree at most `d`. The moment curve `(t, t², …, t^d)` is one
(`PolyCurve.moment`); so is any curve obtained from it by an invertible affine change of the
coordinates.

The value of the oriented hyperplane `p = (u, a) ∈ ℝ^{d+1}` (of `TestMap.lean`) at `γ(t)` is
`(γ.valPoly p).eval t` for a polynomial `γ.valPoly p` of degree at most `d`, linear in `p`
(`hypValue_point`). Since `1, b₁, …, b_d` is a basis, `p ↦ γ.valPoly p` is a linear isomorphism
onto the polynomials of degree at most `d`: `valPoly_injective`, `exists_valPoly_eq`. In particular
a hyperplane `p ≠ 0` meets the curve in at most `d` points.

`γ.intervalMass s t` is the normalized Lebesgue measure of the parameter interval `[s, t]`,
pushed forward along `γ`.

* `PolyCurve.isMass_intervalMass`: it is a mass, and a probability measure for `s < t`;
* `PolyCurve.intervalMass_orthant_eq_iff`: an orthant of `k` oriented hyperplanes has mass
  `2^{-k}` exactly when the sign region of their polynomials in `(s, t)` has length
  `(t − s)/2^k`.

These are the intervals on a moment curve of arXiv:1509.02959, Theorem 1.3.
-/

@[expose] public section

noncomputable section

open Finset Polynomial MeasureTheory ProbabilityTheory
open TopComb.Products

namespace TopComb.MassPartition

/-- A polynomial curve `t ↦ (b₁(t), …, b_d(t))` in `ℝ^d` such that `1, b₁, …, b_d` is a basis of
the polynomials of degree at most `d`. -/
structure PolyCurve (d : ℕ) where
  /-- The coordinate polynomials `b₁, …, b_d`. -/
  poly : Fin d → ℝ[X]
  natDegree_le : ∀ i, (poly i).natDegree ≤ d
  linearIndependent : LinearIndependent ℝ (Fin.cons 1 poly : Fin (d + 1) → ℝ[X])

namespace PolyCurve

variable {d k : ℕ} (γ : PolyCurve d)

/-- The point `γ(t) = (b₁(t), …, b_d(t))`. -/
def point (t : ℝ) : E d := WithLp.toLp 2 fun i => (γ.poly i).eval t

theorem continuous_point : Continuous γ.point :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (γ.poly i).continuous)

theorem measurable_point : Measurable γ.point := γ.continuous_point.measurable

/-- The polynomial `t ↦ ⟪u, γ(t)⟫ − a` of the oriented hyperplane `p = (u, a)`, as a linear map
of `p`. -/
def valPolyₗ : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] ℝ[X] where
  toFun p := ∑ i : Fin d, p (Fin.castSucc i) • γ.poly i - p (Fin.last d) • (1 : ℝ[X])
  map_add' p q := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c p := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← smul_sub,
      RingHom.id_apply]

/-- The polynomial `t ↦ ⟪u, γ(t)⟫ − a` of the oriented hyperplane `p = (u, a)` along `γ`. -/
def valPoly (p : EuclideanSpace ℝ (Fin (d + 1))) : ℝ[X] := γ.valPolyₗ p

theorem valPoly_def (p : EuclideanSpace ℝ (Fin (d + 1))) :
    γ.valPoly p = ∑ i : Fin d, p (Fin.castSucc i) • γ.poly i - p (Fin.last d) • (1 : ℝ[X]) :=
  rfl

theorem valPoly_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin (d + 1))) :
    γ.valPoly (c • p) = c • γ.valPoly p := γ.valPolyₗ.map_smul c p

theorem valPoly_neg (p : EuclideanSpace ℝ (Fin (d + 1))) :
    γ.valPoly (-p) = -γ.valPoly p := γ.valPolyₗ.map_neg p

theorem hypValue_point (p : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    hypValue p (γ.point t) = (γ.valPoly p).eval t := by
  rw [hypValue_eq, valPoly_def, eval_sub, eval_finsetSum]
  simp [point, eval_smul, smul_eq_mul]

theorem natDegree_valPoly_le (p : EuclideanSpace ℝ (Fin (d + 1))) :
    (γ.valPoly p).natDegree ≤ d := by
  rw [valPoly_def]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_smul_le _ _).trans (γ.natDegree_le i)
  · exact (natDegree_smul_le _ _).trans (by simp)

/-- **The basis property**: only the zero vector has the zero polynomial. -/
theorem valPoly_injective : Function.Injective γ.valPoly := by
  rw [show γ.valPoly = γ.valPolyₗ from rfl, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have key := Fintype.linearIndependent_iff.mp γ.linearIndependent
    (Fin.cons (-p (Fin.last d)) fun i => p (Fin.castSucc i)) (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hp' : ∑ i : Fin d, p (Fin.castSucc i) • γ.poly i - p (Fin.last d) • (1 : ℝ[X]) = 0 :=
        hp
      rw [neg_smul, neg_add_eq_sub]
      exact hp')
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa using key 0
  · simpa using key i.succ

theorem valPoly_ne_zero {p : EuclideanSpace ℝ (Fin (d + 1))} (hp : p ≠ 0) : γ.valPoly p ≠ 0 :=
  fun h => hp (γ.valPoly_injective (h.trans (map_zero γ.valPolyₗ).symm))

theorem valPoly_mem_degreeLT (p : EuclideanSpace ℝ (Fin (d + 1))) :
    γ.valPoly p ∈ degreeLT ℝ (d + 1) := by
  rw [mem_degreeLT]
  refine (degree_le_natDegree).trans_lt ?_
  exact_mod_cast Nat.lt_succ_of_le (γ.natDegree_valPoly_le p)

/-- **Every polynomial of degree at most `d` is the polynomial of a hyperplane** along `γ`. -/
theorem exists_valPoly_eq {P : ℝ[X]} (hP : P.natDegree ≤ d) :
    ∃ p : EuclideanSpace ℝ (Fin (d + 1)), γ.valPoly p = P := by
  let f : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] degreeLT ℝ (d + 1) :=
    γ.valPolyₗ.codRestrict _ γ.valPoly_mem_degreeLT
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) =
      Module.finrank ℝ (degreeLT ℝ (d + 1)) := by
    rw [(degreeLTEquiv ℝ (d + 1)).finrank_eq, finrank_euclideanSpace, Module.finrank_fin_fun]
    simp
  have hinj : Function.Injective f := fun p q h =>
    γ.valPoly_injective (congrArg Subtype.val h)
  have : FiniteDimensional ℝ (degreeLT ℝ (d + 1)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv ℝ (d + 1)).symm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj
  have hPmem : P ∈ degreeLT ℝ (d + 1) := by
    rw [mem_degreeLT]
    refine (degree_le_natDegree).trans_lt ?_
    exact_mod_cast Nat.lt_succ_of_le hP
  obtain ⟨p, hp⟩ := hsurj ⟨P, hPmem⟩
  exact ⟨p, congrArg Subtype.val hp⟩

/-- The point of the curve `γ(t)` lies on the hyperplane `⟪u, y⟫ = a` exactly at the roots of
`γ.valPoly (hypPoint u a)`. -/
theorem inner_point_eq_iff (u : E d) (a t : ℝ) :
    inner ℝ u (γ.point t) = a ↔ (γ.valPoly (hypPoint u a)).eval t = 0 := by
  rw [← hypValue_point, hypValue_hypPoint, sub_eq_zero]

/-! ### The moment curve -/

/-- The moment curve `t ↦ (t, t², …, t^d)`. -/
def moment (d : ℕ) : PolyCurve d where
  poly i := X ^ (i.val + 1)
  natDegree_le i := by rw [natDegree_X_pow]; exact i.isLt
  linearIndependent := by
    have : (Fin.cons 1 (fun i : Fin d => X ^ (i.val + 1)) : Fin (d + 1) → ℝ[X]) =
        fun i : Fin (d + 1) => (X : ℝ[X]) ^ (i : ℕ) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    rw [this]
    have h := (basisMonomials ℝ).linearIndependent.comp (fun i : Fin (d + 1) => (i : ℕ))
      Fin.val_injective
    convert h using 1
    funext i
    simp [coe_basisMonomials, monomial_one_right_eq_X_pow]

theorem moment_point (d : ℕ) (t : ℝ) : (moment d).point t = momentCurve d t := by
  ext i
  simp [point, moment, momentCurve, MomentCurve.point]

/-! ### Interval masses -/

/-- The normalized Lebesgue measure of the parameter interval `[s, t]`, pushed forward along the
curve `γ`. -/
def intervalMass (s t : ℝ) : Measure (E d) := (cond volume (Set.Icc s t)).map γ.point

instance isProbabilityMeasure_intervalMass {s t : ℝ} [Fact (s < t)] :
    IsProbabilityMeasure (γ.intervalMass s t) := by
  have hst : s < t := Fact.out
  have : IsProbabilityMeasure (cond volume (Set.Icc s t)) :=
    cond_isProbabilityMeasure_of_finite (by simp [Real.volume_Icc, hst])
      (by simp [Real.volume_Icc])
  exact (Measure.isProbabilityMeasure_map_iff γ.measurable_point.aemeasurable).mpr this

theorem intervalMass_apply (s t : ℝ) {A : Set (E d)} (hA : MeasurableSet A) :
    γ.intervalMass s t A =
      (volume (Set.Icc s t))⁻¹ * volume (Set.Icc s t ∩ γ.point ⁻¹' A) := by
  rw [intervalMass, Measure.map_apply γ.measurable_point hA, cond_apply measurableSet_Icc]

/-- **Interval masses are masses.** A hyperplane meets the curve in finitely many points. -/
theorem isMass_intervalMass (s t : ℝ) : IsMass (γ.intervalMass s t) := by
  refine ⟨?_, fun u hu a => ?_⟩
  · rw [intervalMass]
    infer_instance
  · have hmeas : MeasurableSet {y : E d | inner ℝ u y = a} :=
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
    rw [intervalMass, Measure.map_apply γ.measurable_point hmeas]
    refine cond_absolutelyContinuous (measure_mono_null (fun t ht => ?_)
      ((γ.valPoly (hypPoint u a)).roots.toFinset.finite_toSet.measure_zero volume))
    have h0 := (γ.inner_point_eq_iff u a t).mp ht
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (mem_roots (γ.valPoly_ne_zero (hypPoint_ne_zero hu a))).mpr h0

/-- The mass of an orthant of `k` oriented hyperplanes: the length of the sign region of their
polynomials in `(s, t)`, divided by `t − s`. -/
theorem intervalMass_orthant (s t : ℝ) (x : Fin k → EuclideanSpace ℝ (Fin (d + 1)))
    (β : Fin k → ZMod 2) :
    γ.intervalMass s t (orthant x β) =
      volume (signRegion (fun i => γ.valPoly (x i)) s t β) / ENNReal.ofReal (t - s) := by
  rw [γ.intervalMass_apply s t (measurableSet_orthant x β), Real.volume_Icc, div_eq_mul_inv,
    mul_comm]
  congr 1
  have hpre : Set.Icc s t ∩ γ.point ⁻¹' orthant x β =
      Set.Icc s t ∩ {u | ∀ i, 0 < walshSign (β i) * (γ.valPoly (x i)).eval u} := by
    ext u
    simp [orthant, hypValue_point]
  have hreg : signRegion (fun i => γ.valPoly (x i)) s t β =
      Set.Ioo s t ∩ {u | ∀ i, 0 < walshSign (β i) * (γ.valPoly (x i)).eval u} := by
    ext u; simp [signRegion]
  rw [hpre, hreg]
  exact measure_congr (ae_eq_set_inter Ioo_ae_eq_Icc.symm .rfl)

/-- **Equiparted intervals.** An orthant of `k` oriented hyperplanes has mass `2^{-k}` exactly
when the sign region of their polynomials in `(s, t)` has length `(t − s)/2^k`. -/
theorem intervalMass_orthant_eq_iff {s t : ℝ} (hst : s < t)
    (x : Fin k → EuclideanSpace ℝ (Fin (d + 1))) (β : Fin k → ZMod 2) :
    γ.intervalMass s t (orthant x β) = (2 ^ k)⁻¹ ↔
      volume.real (signRegion (fun i => γ.valPoly (x i)) s t β) = (t - s) / 2 ^ k := by
  have hL : 0 < t - s := sub_pos.mpr hst
  rw [γ.intervalMass_orthant, ← ofReal_measureReal (volume_signRegion_ne_top _ s t β),
    ← ENNReal.ofReal_div_of_pos hL,
    show ((2 : ENNReal) ^ k)⁻¹ = ENNReal.ofReal ((2 ^ k)⁻¹) by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
      simp,
    ENNReal.ofReal_eq_ofReal_iff (div_nonneg measureReal_nonneg hL.le) (by positivity)]
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [h]
    field_simp

end PolyCurve

end TopComb.MassPartition
