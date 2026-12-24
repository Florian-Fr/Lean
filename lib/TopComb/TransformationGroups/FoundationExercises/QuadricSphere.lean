module

public import TauCeti.Topology.Algebra.Projectivization
public import TopComb.TransformationGroups.FoundationExercises.ConformalSphere

/-!
# The sphere as a quadric in projective space

T. tom Dieck, *Transformation Groups*, Exercise I.(2.19).16, the second construction of conformal
automorphisms of `Sⁿ`. The map `y ↦ [(1 + yₙ₊₁)/√2, y₁, …, yₙ, (1 - yₙ₊₁)/√2]` embeds `Sⁿ` into
`ℝPⁿ⁺¹`, with image the quadric `Q` with the equation `x₁² + ⋯ + xₙ² - 2 x₀ xₙ₊₁ = 0`.

* `TopComb.quadricForm`, `TopComb.quadricBilin`: the quadratic form and its bilinear form.
* `TopComb.sphereToQuadric`, `TopComb.isEmbedding_sphereToQuadric`,
  `TopComb.mk_mem_range_sphereToQuadric_iff`: the embedding of `Sⁿ` and its image.
* `TopComb.quadricMetric x u = 2 (⟨x, x⟩ ⟨u, u⟩ - ⟨x, u⟩²) / ⟨x, x⟩²`: the metric of `Q`. The
  tangent space of `Q` at `[x]` is the quotient by `ℝ x` of the space of the `u` with `B(x, u) = 0`,
  and the metric is well defined on it (`TopComb.quadricMetric_smul_add_smul`). The embedding is
  isometric (`TopComb.quadricMetric_sphereVector`).
* `TopComb.quadricMetric_mulVec`: the group `G` of the linear transformations which leave the form
  invariant acts conformally on `Q`.
* `TopComb.quadricConformalHom`: the resulting homomorphism of `G` to the group of the conformal
  automorphisms of `Sⁿ`.
-/

@[expose] public section

noncomputable section

open Matrix MulAction Metric Set Topology
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace TopComb

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ}

/-! ### The form and the coordinates -/

/-- The quadratic form `q(x) = x₁² + ⋯ + xₙ² - 2 x₀ xₙ₊₁` on `ℝⁿ⁺²`. -/
def quadricForm (x : Fin (n + 2) → ℝ) : ℝ :=
  ∑ i : Fin n, x i.castSucc.succ ^ 2 - 2 * x 0 * x (Fin.last (n + 1))

/-- The bilinear form `x₁ u₁ + ⋯ + xₙ uₙ - x₀ uₙ₊₁ - xₙ₊₁ u₀`, with `B(x, x) = q(x)`. -/
def quadricBilin (x u : Fin (n + 2) → ℝ) : ℝ :=
  ∑ i : Fin n, x i.castSucc.succ * u i.castSucc.succ - x 0 * u (Fin.last (n + 1)) -
    x (Fin.last (n + 1)) * u 0

theorem quadricBilin_self (x : Fin (n + 2) → ℝ) : quadricBilin x x = quadricForm x := by
  simp only [quadricBilin, quadricForm, sq]
  ring

/-- `q(x + u) = q(x) + 2 B(x, u) + q(u)`. -/
theorem quadricForm_add (x u : Fin (n + 2) → ℝ) :
    quadricForm (x + u) = quadricForm x + 2 * quadricBilin x u + quadricForm u := by
  have h : ∑ i : Fin n, (x i.castSucc.succ + u i.castSucc.succ) ^ 2 =
      ∑ i : Fin n, x i.castSucc.succ ^ 2 +
        2 * ∑ i : Fin n, x i.castSucc.succ * u i.castSucc.succ +
        ∑ i : Fin n, u i.castSucc.succ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [quadricForm, quadricBilin, Pi.add_apply, h]
  ring

theorem dotProduct_eq_quadric (x u : Fin (n + 2) → ℝ) :
    x ⬝ᵥ u = x 0 * u 0 + ∑ i : Fin n, x i.castSucc.succ * u i.castSucc.succ +
      x (Fin.last (n + 1)) * u (Fin.last (n + 1)) := by
  rw [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_castSucc, ← Fin.succ_last]
  ring

/-- The linear isomorphism `(y, t) ↦ ((t + yₙ₊₁)/√2, y₁, …, yₙ, (t - yₙ₊₁)/√2)`. -/
def quadricCoordinates (n : ℕ) : (Fin (n + 1) ⊕ Unit → ℝ) ≃ₗ[ℝ] (Fin (n + 2) → ℝ) where
  toFun v := Fin.cons ((√2)⁻¹ * (v (.inr ()) + v (.inl (Fin.last n))))
    (Fin.snoc (α := fun _ => ℝ) (fun i : Fin n => v (.inl i.castSucc))
      ((√2)⁻¹ * (v (.inr ()) - v (.inl (Fin.last n)))))
  invFun x := Sum.elim (Fin.snoc (α := fun _ => ℝ) (fun i : Fin n => x i.castSucc.succ)
    ((√2)⁻¹ * (x 0 - x (Fin.last (n + 1))))) fun _ => (√2)⁻¹ * (x 0 + x (Fin.last (n + 1)))
  map_add' v w := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
      ring
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
        ring
      · simp
  map_smul' c v := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
      ring
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
        ring
      · simp
  left_inv v := by
    have h2 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
    ext (i | ⟨⟩)
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Sum.elim_inl, Fin.snoc_last, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ]
        linear_combination (2 * v (.inl (Fin.last n))) * h2
      · simp
    · simp only [Sum.elim_inr, Fin.snoc_last, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ]
      linear_combination (2 * v (.inr ())) * h2
  right_inv x := by
    have h2 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, Fin.cons_zero]
      linear_combination (2 * x 0) * h2
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, Fin.cons_succ]
        rw [Fin.succ_last]
        linear_combination (2 * x (Fin.last (n + 1))) * h2
      · simp

theorem quadricCoordinates_zero (v : Fin (n + 1) ⊕ Unit → ℝ) :
    quadricCoordinates n v 0 = (√2)⁻¹ * (v (.inr ()) + v (.inl (Fin.last n))) := rfl

theorem quadricCoordinates_last (v : Fin (n + 1) ⊕ Unit → ℝ) :
    quadricCoordinates n v (Fin.last (n + 1)) =
      (√2)⁻¹ * (v (.inr ()) - v (.inl (Fin.last n))) := by
  rw [← Fin.succ_last]
  simp [quadricCoordinates]

theorem quadricCoordinates_castSucc_succ (v : Fin (n + 1) ⊕ Unit → ℝ) (i : Fin n) :
    quadricCoordinates n v i.castSucc.succ = v (.inl i.castSucc) := by
  simp [quadricCoordinates]

/-- In the new coordinates the form `q` is the Lorentz form. -/
theorem quadricForm_quadricCoordinates (v : Fin (n + 1) ⊕ Unit → ℝ) :
    quadricForm (quadricCoordinates n v) = lorentzSq v := by
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
  simp only [quadricForm, quadricCoordinates_zero, quadricCoordinates_last,
    quadricCoordinates_castSucc_succ, lorentzSq, Fin.sum_univ_castSucc]
  linear_combination (-2 * (v (.inr ()) ^ 2 - v (.inl (Fin.last n)) ^ 2)) * h2

theorem quadricBilin_quadricCoordinates (v w : Fin (n + 1) ⊕ Unit → ℝ) :
    quadricBilin (quadricCoordinates n v) (quadricCoordinates n w) = lorentzForm v w := by
  have h1 := quadricForm_add (quadricCoordinates n v) (quadricCoordinates n w)
  have h2 := lorentzSq_add_smul v w 1
  rw [← map_add, quadricForm_quadricCoordinates, quadricForm_quadricCoordinates,
    quadricForm_quadricCoordinates] at h1
  rw [one_smul] at h2
  linarith

/-- The change of the coordinates is orthogonal. -/
theorem dotProduct_quadricCoordinates (v w : Fin (n + 1) ⊕ Unit → ℝ) :
    quadricCoordinates n v ⬝ᵥ quadricCoordinates n w = v ⬝ᵥ w := by
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
  rw [dotProduct_eq_quadric, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
  simp only [quadricCoordinates_zero, quadricCoordinates_last, quadricCoordinates_castSucc_succ,
    Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  linear_combination (2 * (v (.inr ()) * w (.inr ()) +
    v (.inl (Fin.last n)) * w (.inl (Fin.last n)))) * h2

/-! ### The embedding of the sphere -/

/-- The vector `((1 + yₙ₊₁)/√2, y₁, …, yₙ, (1 - yₙ₊₁)/√2)`. -/
def sphereVector (y : EuclideanSpace ℝ (Fin (n + 1))) : Fin (n + 2) → ℝ :=
  quadricCoordinates n (lorentzVector y 1)

theorem sphereVector_ne_zero (y : EuclideanSpace ℝ (Fin (n + 1))) : sphereVector y ≠ 0 :=
  (quadricCoordinates n).map_ne_zero_iff.2 fun h => one_ne_zero (congrFun h (.inr ()))

/-- The map `Sⁿ → ℝPⁿ⁺¹`, `y ↦ [(1 + yₙ₊₁)/√2, y₁, …, yₙ, (1 - yₙ₊₁)/√2]`. -/
def sphereToQuadric (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ℙ ℝ (Fin (n + 2) → ℝ) :=
  Projectivization.mk ℝ (sphereVector y.1) (sphereVector_ne_zero y.1)

/-- The components of the map `Sⁿ → ℝPⁿ⁺¹`. -/
theorem sphereVector_apply (y : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereVector y 0 = 1 / √2 * (1 + y.ofLp (Fin.last n)) ∧
      (∀ i : Fin n, sphereVector y i.castSucc.succ = y.ofLp i.castSucc) ∧
      sphereVector y (Fin.last (n + 1)) = 1 / √2 * (1 - y.ofLp (Fin.last n)) := by
  rw [one_div]
  exact ⟨rfl, fun i => quadricCoordinates_castSucc_succ _ i, quadricCoordinates_last _⟩

theorem sphereToQuadric_injective : Function.Injective (sphereToQuadric (n := n)) := by
  intro x y h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 h
  rw [sphereVector, sphereVector, ← map_smul, (quadricCoordinates n).injective.eq_iff,
    smul_lorentzVector] at hc
  have h1 : c = 1 := by
    have := congrFun hc (.inr ())
    simpa using this
  have h2 := congrArg (lorentzSpatialPart (n + 1)) hc
  rw [h1, one_smul] at h2
  exact Subtype.ext h2.symm

theorem continuous_sphereToQuadric : Continuous (sphereToQuadric (n := n)) :=
  Projectivization.continuous_mk ((quadricCoordinates n).toLinearMap.continuous_of_finiteDimensional
    |>.comp (continuous_lorentzVector.comp (continuous_subtype_val.prodMk continuous_const))) _

/-- **The map `Sⁿ → ℝPⁿ⁺¹` is an embedding.** -/
theorem isEmbedding_sphereToQuadric : IsEmbedding (sphereToQuadric (n := n)) :=
  (continuous_sphereToQuadric.isClosedEmbedding sphereToQuadric_injective).isEmbedding

/-- **The image of `Sⁿ` in `ℝPⁿ⁺¹` is the quadric `Q`** with the equation `q(x) = 0`. -/
theorem mk_mem_range_sphereToQuadric_iff {x : Fin (n + 2) → ℝ} (hx : x ≠ 0) :
    Projectivization.mk ℝ x hx ∈ range (sphereToQuadric (n := n)) ↔ quadricForm x = 0 := by
  obtain ⟨v, rfl⟩ := (quadricCoordinates n).surjective x
  rw [quadricForm_quadricCoordinates]
  have hv : v ≠ 0 := (quadricCoordinates n).map_ne_zero_iff.1 hx
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 hy.symm
    rw [sphereVector, ← map_smul, (quadricCoordinates n).injective.eq_iff, smul_lorentzVector] at hc
    rw [← hc, lorentzSq_lorentzVector, norm_smul, norm_eq_of_mem_sphere, mul_one, mul_one,
      Real.norm_eq_abs, sq_abs, sub_self]
  · intro h
    rw [lorentzSq_eq_norm, sub_eq_zero] at h
    have ht : v (.inr ()) ≠ 0 := fun h0 => hv (by
      rw [h0, zero_pow two_ne_zero, sq_eq_zero_iff, norm_eq_zero] at h
      rw [← lorentzVector_eta v, h, h0]
      ext (i | ⟨⟩) <;> rfl)
    have hn : ‖lorentzSpatialPart (n + 1) v‖ = |v (.inr ())| := by
      rw [← abs_norm]
      exact (sq_eq_sq_iff_abs_eq_abs _ _).1 h
    refine ⟨⟨(v (.inr ()))⁻¹ • lorentzSpatialPart (n + 1) v, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, hn, norm_inv, Real.norm_eq_abs,
        inv_mul_cancel₀ (abs_ne_zero.2 ht)]
    · refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨(v (.inr ()))⁻¹, ?_⟩
      rw [sphereVector, ← map_smul]
      refine congrArg _ ((congrArg _ (lorentzVector_eta v).symm).trans ?_)
      rw [smul_lorentzVector, inv_mul_cancel₀ ht]

/-! ### The metric of the quadric -/

/-- The quadratic form `u ↦ 2 (⟨x, x⟩ ⟨u, u⟩ - ⟨x, u⟩²) / ⟨x, x⟩²`. -/
def quadricMetric (x u : Fin (n + 2) → ℝ) : ℝ :=
  2 * ((x ⬝ᵥ x) * (u ⬝ᵥ u) - (x ⬝ᵥ u) ^ 2) / (x ⬝ᵥ x) ^ 2

/-- The metric is well defined on the tangent spaces of the projective space: it does not change if
`(x, u)` is replaced by `(c x, c u + a x)`. -/
theorem quadricMetric_smul_add_smul {c : ℝ} (hc : c ≠ 0) (a : ℝ) (x u : Fin (n + 2) → ℝ) :
    quadricMetric (c • x) (c • u + a • x) = quadricMetric x u := by
  simp only [quadricMetric, dotProduct_smul, smul_dotProduct, dotProduct_add, add_dotProduct,
    smul_eq_mul, dotProduct_comm u x]
  rcases eq_or_ne (x ⬝ᵥ x) 0 with h | h
  · simp [h]
  · field_simp
    ring

/-- On the tangent spaces of `Q` the metric is `2 q(u) / ⟨x, x⟩`. -/
theorem quadricMetric_eq {x u : Fin (n + 2) → ℝ} (hx : quadricForm x = 0)
    (hu : quadricBilin x u = 0) : quadricMetric x u = 2 * quadricForm u / (x ⬝ᵥ x) := by
  have h1 : (x ⬝ᵥ x) = (x 0 + x (Fin.last (n + 1))) ^ 2 := by
    rw [dotProduct_eq_quadric]
    simp only [quadricForm, sq] at hx ⊢
    linear_combination hx
  have h2 : (x ⬝ᵥ u) = (x 0 + x (Fin.last (n + 1))) * (u 0 + u (Fin.last (n + 1))) := by
    rw [dotProduct_eq_quadric]
    rw [quadricBilin] at hu
    linear_combination hu
  have h3 : (u ⬝ᵥ u) = quadricForm u + (u 0 + u (Fin.last (n + 1))) ^ 2 := by
    rw [dotProduct_eq_quadric]
    simp only [quadricForm, sq]
    ring
  rw [quadricMetric, h2, h3, h1]
  rcases eq_or_ne (x 0 + x (Fin.last (n + 1))) 0 with h | h
  · simp [h]
  · field_simp
    ring

/-- The derivative of `y ↦ ((1 + yₙ₊₁)/√2, y₁, …, yₙ, (1 - yₙ₊₁)/√2)` in the direction `u`, which is
`(uₙ₊₁/√2, u₁, …, uₙ, -uₙ₊₁/√2)`. -/
def sphereVectorDeriv (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (n + 2) → ℝ) :=
  (LinearMap.toContinuousLinearMap (quadricCoordinates n).toLinearMap).comp
    (lorentzInclusion (n + 1))

theorem hasFDerivAt_sphereVector (y : EuclideanSpace ℝ (Fin (n + 1))) :
    HasFDerivAt sphereVector (sphereVectorDeriv n) y := by
  have h : (sphereVector : EuclideanSpace ℝ (Fin (n + 1)) → _) = fun y =>
      sphereVectorDeriv n y + quadricCoordinates n (lorentzVector 0 1) := by
    funext y
    change _ = quadricCoordinates n (lorentzVector y 0) + _
    rw [← map_add, ← lorentzVector_add, add_zero, zero_add]
    rfl
  rw [h]
  exact (sphereVectorDeriv n).hasFDerivAt.add_const _

/-- The derivative of the embedding sends the tangent space of `Sⁿ` at `y` to the tangent space of
the quadric, and it is bijective: a vector `w` with `B(x, w) = 0`, where `x` is the vector of `y`,
is `du + a x` for unique `u ⊥ y` and `a`. -/
theorem quadricBilin_sphereVector_eq_zero_iff (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (w : Fin (n + 2) → ℝ) :
    quadricBilin (sphereVector y.1) w = 0 ↔
      ∃! p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ, inner ℝ y.1 p.1 = 0 ∧
        w = sphereVectorDeriv n p.1 + p.2 • sphereVector y.1 := by
  have hd : ∀ (u : EuclideanSpace ℝ (Fin (n + 1))) (a : ℝ),
      sphereVectorDeriv n u + a • sphereVector y.1 =
        quadricCoordinates n (lorentzVector (u + a • y.1) a) := by
    intro u a
    change quadricCoordinates n (lorentzVector u 0) + a • quadricCoordinates n _ = _
    rw [← map_smul, ← map_add, smul_lorentzVector, ← lorentzVector_add, zero_add, mul_one]
  have hyy : inner ℝ y.1 y.1 = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  obtain ⟨v, rfl⟩ := (quadricCoordinates n).surjective w
  rw [sphereVector, quadricBilin_quadricCoordinates, lorentzForm_eq_inner,
    lorentzSpatialPart_lorentzVector, lorentzVector_time,
    one_mul]
  constructor
  · intro h
    refine ⟨(lorentzSpatialPart (n + 1) v - v (.inr ()) • y.1, v (.inr ())), ⟨?_, ?_⟩, ?_⟩
    · rw [inner_sub_right, inner_smul_right, hyy, mul_one, h]
    · rw [← sphereVector, hd, sub_add_cancel, lorentzVector_eta]
    · rintro ⟨u, a⟩ ⟨-, h2⟩
      rw [← sphereVector, hd, (quadricCoordinates n).injective.eq_iff] at h2
      rw [h2]
      simp
  · rintro ⟨⟨u, a⟩, ⟨h1, h2⟩, -⟩
    rw [← sphereVector, hd, (quadricCoordinates n).injective.eq_iff] at h2
    rw [h2, lorentzSpatialPart_lorentzVector, lorentzVector_time, inner_add_right,
      inner_smul_right, hyy, h1]
    ring

theorem quadricForm_sphereVector (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    quadricForm (sphereVector y.1) = 0 := by
  rw [sphereVector, quadricForm_quadricCoordinates, lorentzSq_lorentzVector,
    norm_eq_of_mem_sphere, sub_self]

theorem dotProduct_sphereVector (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereVector y.1 ⬝ᵥ sphereVector y.1 = 2 := by
  have h := lorentzSq_lorentzVector y.1 1
  rw [norm_eq_of_mem_sphere, lorentzSq] at h
  rw [sphereVector, dotProduct_quadricCoordinates, dotProduct, Fintype.sum_sum_type]
  simp only [← sq, Finset.univ_unique, Finset.sum_singleton, lorentzVector_time] at h ⊢
  linarith

/-- **The embedding of `Sⁿ` is isometric** for the metric of `Q`: the value of the metric at the
image of a tangent vector `u` of `Sⁿ` at `y` is `|u|²`. -/
theorem quadricMetric_sphereVector (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : inner ℝ y.1 u = 0) :
    quadricMetric (sphereVector y.1) (sphereVectorDeriv n u) = ‖u‖ ^ 2 := by
  have h1 : quadricBilin (sphereVector y.1) (sphereVectorDeriv n u) = 0 := by
    refine (quadricBilin_quadricCoordinates _ _).trans ?_
    rw [lorentzForm_eq_inner]
    change inner ℝ y.1 u - 1 * 0 = 0
    rw [hu, mul_zero, sub_zero]
  have h2 : quadricForm (sphereVectorDeriv n u) = ‖u‖ ^ 2 := by
    refine (quadricForm_quadricCoordinates _).trans ?_
    change lorentzSq (lorentzVector u 0) = _
    rw [lorentzSq_lorentzVector, zero_pow two_ne_zero, sub_zero]
  rw [quadricMetric_eq (quadricForm_sphereVector y) h1, h2, dotProduct_sphereVector]
  ring

/-! ### The group of the quadric -/

variable (n) in
/-- The group `G` of the linear transformations of `ℝⁿ⁺²` which leave the form `q` invariant. -/
def quadricGroup : Subgroup (GL (Fin (n + 2)) ℝ) where
  carrier := {B | ∀ x, quadricForm (B.1 *ᵥ x) = quadricForm x}
  mul_mem' {A B} hA hB x := by rw [Units.val_mul, ← mulVec_mulVec, hA, hB]
  one_mem' x := by rw [Units.val_one, one_mulVec]
  inv_mem' {A} hA x := by
    rw [← hA, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]

theorem quadricBilin_mulVec {B : GL (Fin (n + 2)) ℝ} (hB : B ∈ quadricGroup n)
    (x u : Fin (n + 2) → ℝ) : quadricBilin (B.1 *ᵥ x) (B.1 *ᵥ u) = quadricBilin x u := by
  have h := hB (x + u)
  rw [mulVec_add, quadricForm_add, quadricForm_add, hB, hB] at h
  linarith

/-- A linear transformation of `ℝⁿ⁺²` moves nonzero vectors to nonzero vectors. -/
theorem generalLinear_mulVec_ne_zero {m : ℕ} (B : GL (Fin m) ℝ) {x : Fin m → ℝ} (hx : x ≠ 0) :
    B.1 *ᵥ x ≠ 0 := fun h => hx (by
  have h1 := congrArg (B⁻¹.1 *ᵥ ·) h
  simpa only [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec,
    mulVec_zero] using h1)

/-- **The group `G` acts conformally on `Q`.** At the point `[x]` of `Q` the element `B` multiplies
the metric by the factor `⟨x, x⟩ / ⟨B x, B x⟩`. -/
theorem quadricMetric_mulVec {B : GL (Fin (n + 2)) ℝ} (hB : B ∈ quadricGroup n)
    {x u : Fin (n + 2) → ℝ} (hx0 : x ≠ 0) (hx : quadricForm x = 0) (hu : quadricBilin x u = 0) :
    0 < (x ⬝ᵥ x) / ((B.1 *ᵥ x) ⬝ᵥ (B.1 *ᵥ x)) ∧
      quadricMetric (B.1 *ᵥ x) (B.1 *ᵥ u) =
        (x ⬝ᵥ x) / ((B.1 *ᵥ x) ⬝ᵥ (B.1 *ᵥ x)) * quadricMetric x u := by
  have hpos : ∀ {z : Fin (n + 2) → ℝ}, z ≠ 0 → 0 < z ⬝ᵥ z := fun hz =>
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      fun h => hz (dotProduct_self_eq_zero.1 h.symm)
  have h1 := hpos hx0
  have h2 := hpos (generalLinear_mulVec_ne_zero B hx0)
  refine ⟨div_pos h1 h2, ?_⟩
  rw [quadricMetric_eq hx hu, quadricMetric_eq ((hB x).trans hx) ((quadricBilin_mulVec hB x u).trans
    hu), hB]
  field_simp

/-- The conjugation with the change of the coordinates, from the transformations of `ℝⁿ⁺²` to those
of `ℝⁿ⁺¹ × ℝ`. -/
def quadricConj (n : ℕ) : GL (Fin (n + 2)) ℝ →* GL (Fin (n + 1) ⊕ Unit) ℝ :=
  (GeneralLinearGroup.toLin.symm.toMonoidHom.comp
    (LinearMap.GeneralLinearGroup.congrLinearEquiv (quadricCoordinates n).symm).toMonoidHom).comp
      GeneralLinearGroup.toLin.toMonoidHom

theorem quadricCoordinates_quadricConj_mulVec (B : GL (Fin (n + 2)) ℝ)
    (v : Fin (n + 1) ⊕ Unit → ℝ) :
    quadricCoordinates n ((quadricConj n B).1 *ᵥ v) = B.1 *ᵥ quadricCoordinates n v := by
  have h : (quadricConj n B).1 *ᵥ v = (GeneralLinearGroup.toLin (quadricConj n B)).1 v := rfl
  have h1 : GeneralLinearGroup.toLin (quadricConj n B) =
      LinearMap.GeneralLinearGroup.congrLinearEquiv (quadricCoordinates n).symm
        (GeneralLinearGroup.toLin B) := MulEquiv.apply_symm_apply _ _
  rw [h, h1]
  exact ((quadricCoordinates n).apply_symm_apply _).trans rfl

theorem quadricConj_mem {B : GL (Fin (n + 2)) ℝ} (hB : B ∈ quadricGroup n) :
    quadricConj n B ∈ lorentzGroup (n + 1) := fun v => by
  rw [← quadricForm_quadricCoordinates, quadricCoordinates_quadricConj_mulVec, hB,
    quadricForm_quadricCoordinates]

/-- **The conformal automorphisms of `Sⁿ` given by the group `G` of the quadric.** -/
def quadricConformalHom (n : ℕ) : quadricGroup n →*
    conformalGroup (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  (fullLorentzConformalHom n).comp
    (((quadricConj n).comp (quadricGroup n).subtype).codRestrict (lorentzGroup (n + 1))
      fun B => quadricConj_mem B.2)

/-- The embedding of `Sⁿ` into the projective space carries the conformal automorphism given by `B`
to the action `[x] ↦ [B x]` on the quadric. -/
theorem sphereToQuadric_quadricConformalHom (B : quadricGroup n)
    (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereToQuadric ((quadricConformalHom n B).1 y) =
      Projectivization.mk ℝ (B.1.1 *ᵥ sphereVector y.1)
        (generalLinear_mulVec_ne_zero B.1 (sphereVector_ne_zero y.1)) := by
  let A : lorentzGroup (n + 1) := ⟨quadricConj n B.1, quadricConj_mem B.2⟩
  refine ((Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2
    ⟨(A.1.1 *ᵥ lorentzVector y.1 1) (.inr ()), ?_⟩).symm
  change _ • quadricCoordinates n (lorentzVector (A • y).1 1) = _
  rw [← map_smul, ← mulVec_lorentzVector_smul, quadricCoordinates_quadricConj_mulVec]
  rfl

end TopComb
