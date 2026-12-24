module

public import TopComb.TransformationGroups.EquivariantJoinMapsDifference
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# Equivariant maps on the next sphere from maps on a fundamental domain

Let the finite group `G` of order `p` act on `ℂⁿ` through a homomorphism `u : G → S¹`, and let
`u(g₀) = e^{2πi/p}`. The sphere `S(n + 1)`, the join of `S(n)` with the circle, is the union of the
translates of a copy of `D(n) × [-1, 1]`, where `[-1, 1]` parametrizes the arc from `1` to
`e^{2πi/p}`.

`TopComb.joinedOverSphere_of_sliceCondition`: a map on `D(n) × [-1, 1] × I` whose time slices
satisfy the compatibility conditions `TopComb.SliceCondition` on `S(n)` and on the two ends of
`[-1, 1]` defines an equivariant map on `S(n + 1) × I`.

This is used in the proof of G. E. Bredon, *Introduction to Compact Transformation Groups*, Theorem
VI.10.2 (p. 355), for `G = ℤ_p`.
-/

noncomputable section

open Metric Set Topology unitInterval

namespace TopComb

/-- The point `e^{πi(r+1)/p}` of the circle. -/
def arcPoint (p : ℕ) (r : ℝ) : UnitC :=
  ⟨Complex.exp ((Real.pi * (r + 1) / p : ℝ) * Complex.I),
    mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _)⟩

theorem continuous_arcPoint (p : ℕ) : Continuous (arcPoint p) := by
  unfold arcPoint
  fun_prop

theorem coe_arcPoint (p : ℕ) (r : ℝ) :
    (arcPoint p r : ℂ) = Complex.exp ((Real.pi * (r + 1) / p : ℝ) * Complex.I) := rfl

/-- The generator `e^{2πi/p}` of the group of the roots of unity. -/
theorem coe_arcPoint_one (p : ℕ) :
    (arcPoint p 1 : ℂ) = Complex.exp (2 * Real.pi * Complex.I / p) := by
  rw [coe_arcPoint]
  congr 1
  push_cast
  ring

theorem arcPoint_pow {p : ℕ} (hp : p ≠ 0) (r : ℝ) :
    ((arcPoint p r ^ p : UnitC) : ℂ) = Complex.exp ((Real.pi * (r + 1) : ℝ) * Complex.I) := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rw [Metric.unitSphere.coe_pow, coe_arcPoint, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

section

variable {G M : Type} [Group G] [TopologicalSpace M] [MulAction G M] {n : ℕ}

/-- The compatibility conditions for a map `q` on `D(n) × [-1, 1]`: on `S(n)` it is equivariant and
independent of the second coordinate, and the values at the end `1` are the transforms by `g₀` of
the values at the end `-1`. -/
structure SliceCondition (u : G →* UnitC) (g₀ : G) (q : DiskCylinder n → M) : Prop where
  side : ∀ (g : G) (z z' : DiskCylinder n), ‖z.1.1‖ = 1 →
    z'.1.1 = ((u g : UnitC) : ℂ) • z.1.1 → q z' = g • q z
  ends : ∀ z z' : DiskCylinder n, z.1.2 = 1 → z'.1.2 = -1 →
    z'.1.1 = ((u g₀⁻¹ : UnitC) : ℂ) • z.1.1 → q z = g₀ • q z'

variable [ContinuousConstSMul G M] {x y : M}

/-- **Equivariant maps on `S(n + 1) × I` from maps on a fundamental domain.** -/
theorem joinedOverSphere_of_sliceCondition [Finite G] {u : G →* UnitC}
    (hu : Function.Injective u) {g₀ : G} (hg₀ : u g₀ = arcPoint (Nat.card G) 1)
    (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) (Ψ : C(DiskCylinder n × I, M))
    (hΨ : ∀ t, SliceCondition u g₀ fun z => Ψ (z, t)) (h0 : ∀ z, Ψ (z, 0) = x)
    (h1 : ∀ z, Ψ (z, 1) = y) : JoinedOverSphere u (fun g z => g • z) (n + 1) x y := by
  set p := Nat.card G
  have hp : p ≠ 0 := Nat.card_pos.ne'
  have hp0 : 0 < p := Nat.card_pos
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hn : ∀ (g : G) (v : CDisk n) (r : Icc (-1 : ℝ) 1),
      ((((u g⁻¹ • v : CDisk n) : EuclideanSpace ℂ (Fin n)), (r : ℝ)) :
        EuclideanSpace ℂ (Fin n) × ℝ) ∈ closedBall (0 : EuclideanSpace ℂ (Fin n) × ℝ) 1 :=
    fun g v r => mem_closedBall_zero_iff.2 (max_le (mem_closedBall_zero_iff.1 (u g⁻¹ • v).2)
      (abs_le.2 r.2))
  let m : G → CDisk n → Icc (-1 : ℝ) 1 → DiskCylinder n := fun g v r => ⟨_, hn g v r⟩
  let f₀ : CDisk n × (G × Icc (-1 : ℝ) 1) × I → M := fun a =>
    a.2.1.1 • Ψ (m a.2.1.1 a.1 a.2.1.2, a.2.2)
  have hf₀ : Continuous f₀ := by
    have h2 : Continuous fun b : G × (CDisk n × Icc (-1 : ℝ) 1 × I) =>
        b.1 • Ψ (m b.1 b.2.1 b.2.2.1, b.2.2.2) :=
      continuous_prod_of_discrete_left.2 fun g =>
        (Ψ.continuous.comp (.prodMk (.subtype_mk (by fun_prop) _) (by fun_prop))).const_smul g
    exact h2.comp (f := fun a : CDisk n × (G × Icc (-1 : ℝ) 1) × I =>
      (a.2.1.1, (a.1, a.2.1.2, a.2.2))) (by fun_prop)
  let f : C(CDisk n × (G × Icc (-1 : ℝ) 1) × I, M) := ⟨f₀, hf₀⟩
  have hf : ∀ v g r t, f (v, (g, r), t) = g • Ψ (m g v r, t) := fun _ _ _ _ => rfl
  let e : C(G × Icc (-1 : ℝ) 1, UnitC) :=
    ⟨fun a => u a.1 * arcPoint p a.2, by
      have := continuous_arcPoint p
      have h2 : Continuous u := continuous_of_discreteTopology
      fun_prop⟩
  have he' : ∀ g r, e (g, r) = u g * arcPoint p r := fun _ _ => rfl
  -- the map `e` is surjective
  have he : Function.Surjective e := fun c => by
    set θ := Complex.arg (-((c ^ p : UnitC) : ℂ))
    have hθ := Complex.arg_mem_Ioc (-((c ^ p : UnitC) : ℂ))
    have hπ := Real.pi_pos
    let r : Icc (-1 : ℝ) 1 := ⟨θ / Real.pi, (le_div_iff₀ hπ).2 (by linarith [hθ.1]),
      (div_le_one hπ).2 hθ.2⟩
    have h2 : arcPoint p r ^ p = c ^ p := by
      refine Subtype.ext ((arcPoint_pow hp _).trans ?_)
      have h3 : ((Real.pi * ((r : ℝ) + 1) : ℝ) : ℂ) * Complex.I =
          (θ : ℂ) * Complex.I + Real.pi * Complex.I := by
        have h4 : Real.pi * ((r : ℝ) + 1) = θ + Real.pi := by
          change Real.pi * (θ / Real.pi + 1) = _
          field_simp
        rw [h4]
        push_cast
        ring
      have h5 := Complex.norm_mul_exp_arg_mul_I (-((c ^ p : UnitC) : ℂ))
      rw [norm_neg, mem_sphere_zero_iff_norm.1 (c ^ p).2, Complex.ofReal_one, one_mul] at h5
      rw [h3, Complex.exp_add, h5, Complex.exp_pi_mul_I, mul_neg_one, neg_neg]
    have h3 : ((c * (arcPoint p r)⁻¹ : UnitC) : ℂ) ^ p = 1 := by
      rw [← Metric.unitSphere.coe_pow, mul_pow, inv_pow, h2, mul_inv_cancel,
        Metric.unitSphere.coe_one]
    have : NeZero p := ⟨hp⟩
    obtain ⟨i, -, hi⟩ := (Complex.isPrimitiveRoot_exp p hp).eq_pow_of_pow_eq_one h3
    refine ⟨(g₀ ^ i, r), ?_⟩
    rw [he', map_pow, hg₀]
    have h4 : arcPoint p 1 ^ i = c * (arcPoint p r)⁻¹ :=
      Subtype.ext (by rw [Metric.unitSphere.coe_pow, coe_arcPoint_one, hi])
    rw [h4, inv_mul_cancel_right]
  -- the values on the ends of adjacent domains agree
  have hend : ∀ (v : CDisk n) (g : G) (r r' : Icc (-1 : ℝ) 1) (t : I), (r : ℝ) = 1 →
      (r' : ℝ) = -1 → f (v, (g, r), t) = f (v, (g * g₀, r'), t) := fun v g r r' t hr hr' => by
    rw [hf, hf, mul_smul]
    refine congrArg (g • ·) ((hΨ t).ends (m g v r) (m (g * g₀) v r') hr hr' ?_)
    change ((u (g * g₀)⁻¹ : UnitC) : ℂ) • (v : EuclideanSpace ℂ (Fin n)) =
      ((u g₀⁻¹ : UnitC) : ℂ) • ((u g⁻¹ : UnitC) : ℂ) • (v : EuclideanSpace ℂ (Fin n))
    rw [mul_inv_rev, map_mul, Metric.unitSphere.coe_mul, mul_smul]
  have hP : ∀ (v : CDisk n) a b t, e a = e b → f (v, a, t) = f (v, b, t) := by
    rintro v ⟨g, r⟩ ⟨g', r'⟩ t h
    rw [he', he'] at h
    -- the difference of the parameters is `0` or `± 2`
    have h2 : arcPoint p r ^ p = arcPoint p r' ^ p := by
      have h3 : ∀ g : G, u g ^ p = 1 := fun g => by rw [← map_pow, pow_card_eq_one', map_one]
      have h4 := congrArg (· ^ p) h
      simpa only [mul_pow, h3, one_mul] using h4
    have h3 := congrArg (Subtype.val : UnitC → ℂ) h2
    rw [arcPoint_pow hp, arcPoint_pow hp, Complex.exp_eq_exp_iff_exists_int] at h3
    obtain ⟨k, hk⟩ := h3
    have h4 : (r : ℝ) = r' + 2 * k := by
      have h5 : ((Real.pi * ((r : ℝ) + 1) : ℝ) : ℂ) =
          ((Real.pi * ((r' : ℝ) + 1) + k * (2 * Real.pi) : ℝ) : ℂ) := by
        refine mul_right_cancel₀ Complex.I_ne_zero (hk.trans ?_)
        push_cast
        ring
      have h6 := Complex.ofReal_injective h5
      have h7 : Real.pi * ((r : ℝ) + 1) = Real.pi * (r' + 2 * k + 1) := by linarith
      linarith [mul_left_cancel₀ Real.pi_pos.ne' h7]
    have hr := r.2
    have hr' := r'.2
    have hk1 : k ≤ 1 := by
      have : (k : ℝ) ≤ 1 := by linarith [hr.2, hr'.1]
      exact_mod_cast this
    have hk2 : -1 ≤ k := by
      have : (-1 : ℝ) ≤ k := by linarith [hr.1, hr'.2]
      exact_mod_cast this
    have ha : arcPoint p (-1) = 1 := Subtype.ext (by simp [coe_arcPoint])
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = -1 := by omega
    · obtain rfl : r = r' := Subtype.ext (by simpa using h4)
      obtain rfl : g = g' := hu (mul_right_cancel h)
      rfl
    · push_cast at h4
      have h5 : (r : ℝ) = 1 := by linarith [hr.2, hr'.1]
      have h6 : (r' : ℝ) = -1 := by linarith [hr.2, hr'.1]
      rw [h5, h6, ha, mul_one, ← hg₀, ← map_mul] at h
      obtain rfl := hu h
      exact hend v g r r' t h5 h6
    · push_cast at h4
      have h5 : (r' : ℝ) = 1 := by linarith [hr'.2, hr.1]
      have h6 : (r : ℝ) = -1 := by linarith [hr'.2, hr.1]
      rw [h5, h6, ha, mul_one, ← hg₀, ← map_mul] at h
      obtain rfl := hu h
      exact (hend v g' r' r t h5 h6).symm
  have hS : ∀ (v : CDisk n) a b t, ‖(v : EuclideanSpace ℂ (Fin n))‖ = 1 →
      f (v, a, t) = f (v, b, t) := by
    rintro v ⟨g, r⟩ ⟨g', r'⟩ t hv
    rw [hf, hf, (hΨ t).side (g'⁻¹ * g) (m g v r) (m g' v r')
      ((norm_smul_disk (u g⁻¹) v).trans hv) ?_, ← mul_smul, mul_inv_cancel_left]
    change ((u g'⁻¹ : UnitC) : ℂ) • (v : EuclideanSpace ℂ (Fin n)) =
      ((u (g'⁻¹ * g) : UnitC) : ℂ) • ((u g⁻¹ : UnitC) : ℂ) • (v : EuclideanSpace ℂ (Fin n))
    rw [← mul_smul, ← Metric.unitSphere.coe_mul, ← map_mul, mul_inv_cancel_right]
  obtain ⟨F, hF⟩ := exists_descend_diskJoin e he f hS hP
  refine ⟨F, fun g z t => ?_, fun z => ?_, fun z => ?_⟩
  · obtain ⟨⟨v, c⟩, rfl⟩ := diskJoinMap_surjective z
    obtain ⟨⟨h, r⟩, rfl⟩ := he c
    have h2 : u g * e (h, r) = e (g * h, r) := by rw [he', he', map_mul, mul_assoc]
    rw [← diskJoinMap_smul, h2, hF, hF, hf, hf, mul_smul]
    have h3 : m (g * h) (u g • v) r = m h v r := by
      refine Subtype.ext (Prod.ext ?_ rfl)
      change ((u (g * h)⁻¹ : UnitC) : ℂ) • ((u g : UnitC) : ℂ) • (v : EuclideanSpace ℂ (Fin n)) =
        ((u h⁻¹ : UnitC) : ℂ) • (v : EuclideanSpace ℂ (Fin n))
      rw [← mul_smul, ← Metric.unitSphere.coe_mul, ← map_mul, mul_inv_rev, inv_mul_cancel_right]
    rw [h3]
  · obtain ⟨⟨v, c⟩, rfl⟩ := diskJoinMap_surjective z
    obtain ⟨⟨h, r⟩, rfl⟩ := he c
    rw [hF, hf, h0, hx]
  · obtain ⟨⟨v, c⟩, rfl⟩ := diskJoinMap_surjective z
    obtain ⟨⟨h, r⟩, rfl⟩ := he c
    rw [hF, hf, h1, hy]

end

end TopComb
