module

public import TopComb.ProjectiveCohomologyBorel.ElementaryObstruction
public import TopComb.GroupTheory.RotationGroup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic

/-!
# The rotation group on the two-sphere

The sphere `S² = ℂP¹` has a projective class of height one for every commutative ring of
coefficients (`TopComb.exists_isProjectiveClass_sphere`). The group `SO(3)` acts on `S²` by
rotations. No generator of `H²(S²; ℤ)` is the restriction of a class of `H²_{SO(3)}(S²; ℤ)`
(`TopComb.RotationGroup.not_exists_extension_sphere`), and the same holds for the coefficients `ℤ/2`
(`TopComb.RotationGroup.not_exists_extension_sphere_two`): the group of the diagonal matrices in
`SO(3)` is an elementary abelian group of order four without fixed point on `S²`.

References: T. tom Dieck, *Transformation Groups*, III.1, p. 183.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopCat Module Matrix
open scoped DirectSum

namespace TopComb

/-! ### A projective class of the two-sphere -/

/-- A map that induces isomorphisms in cohomology maps projective classes to projective classes. -/
theorem IsProjectiveClass.of_bijective_map {k : Type} [CommRing k] {X Y : TopCat.{0}} {n : ℕ}
    {u : CohomologyGroup k Y 2} (hu : IsProjectiveClass n u) (f : X ⟶ Y)
    (hf : ∀ q, Function.Bijective (cohomologyMap (K := k) f q)) :
    IsProjectiveClass n (cohomologyMap f 2 u) := by
  refine .of_bijective (fun i hi ↦ ?_) fun q hq ↦ ?_
  · refine (congrArg Function.Bijective (funext fun r ↦ ?_)).mp
      ((hf (2 * i)).comp (hu.bijective_smul_power hi))
    rw [Function.comp_apply, map_smul, cohomologyMap_power]
  · have := hu.subsingleton hq
    exact (hf q).2.subsingleton

/-- The two-sphere has a projective class of height one, a generator of `H²(S²; k)`. -/
theorem exists_isProjectiveClass_sphere (k : Type) [CommRing k] :
    ∃ u : CohomologyGroup k (of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) 2,
      IsProjectiveClass 1 u := by
  let ε := singularCohomologyTopCatSphereEquiv k (ModuleCat.of k k) 1
  let u : CohomologyGroup k (TopCat.sphere.{0} 2) 2 := ε.symm (1 : k)
  have hu : IsProjectiveClass 1 u := by
    refine .of_bijective (fun i hi ↦ ?_) fun q hq ↦ ?_
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact bijective_cohomologyUnit k (TopCat.sphere.{0} 2)
      · have h₁ : cohomologyPower u 1 = u := cohomologyCup_one_left _ u
        rw [h₁]
        refine (congrArg Function.Bijective (funext fun r : k ↦ ?_)).mp ε.symm.bijective
        exact (congrArg ε.symm (mul_one r).symm).trans (map_smul ε.symm r (1 : k))
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hq 0 (by omega)).symm
      exact ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_topCatSphere_of_ne k
        (ModuleCat.of k k) 2 q (hq 1 le_rfl).symm)
  let h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ TopCat.sphere.{0} 2 :=
    Homeomorph.ulift.symm
  exact ⟨_, hu.of_bijective_map (ofHom ⟨h, h.continuous⟩) (bijective_cohomologyMap_homeomorph k h)⟩

namespace RotationGroup

/-! ### The action of the rotation group -/

/-- The sphere `S²` in Euclidean space. -/
abbrev Sphere2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

theorem mem_sphere_iff_dotProduct {v : Fin 3 → ℝ} :
    WithLp.toLp 2 v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ v ⬝ᵥ v = 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [dotProduct, sq]

/-- The group `SO(3)` acts on `S²` by `(A, v) ↦ A v`. -/
instance rotationAction : MulAction SO3 Sphere2 where
  smul A v := ⟨WithLp.toLp 2 (A.1 *ᵥ v.1.ofLp), mem_sphere_iff_dotProduct.2
    ((dotProduct_mulVec_mulVec A _ _).trans (mem_sphere_iff_dotProduct.1 v.2))⟩
  one_smul v := Subtype.ext (congrArg (WithLp.toLp 2) (one_mulVec v.1.ofLp))
  mul_smul A B v := Subtype.ext (congrArg (WithLp.toLp 2) (mul_mulVec A B v.1.ofLp))

theorem coe_smul (A : SO3) (v : Sphere2) : ((A • v : Sphere2) : EuclideanSpace ℝ (Fin 3)).ofLp =
    A.1 *ᵥ v.1.ofLp := rfl

instance : ContinuousSMul SO3 Sphere2 where
  continuous_smul := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
    exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec
      ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_snd))

/-! ### The diagonal matrices -/

/-- The signs `(ε₀, ε₁, ε₂)` with product one: an elementary abelian group of order four. -/
def SignGroup : Subgroup (Fin 3 → ℤˣ) where
  carrier := {ε | ε 0 * ε 1 * ε 2 = 1}
  one_mem' := rfl
  mul_mem' {ε δ} h h' := by
    change ε 0 * δ 0 * (ε 1 * δ 1) * (ε 2 * δ 2) = 1
    rw [mul_mul_mul_comm (ε 0), mul_mul_mul_comm (ε 0 * ε 1), show ε 0 * ε 1 * ε 2 = 1 from h,
      show δ 0 * δ 1 * δ 2 = 1 from h', one_mul]
  inv_mem' {ε} h := by
    change (ε 0)⁻¹ * (ε 1)⁻¹ * (ε 2)⁻¹ = 1
    rw [← mul_inv, ← mul_inv, show ε 0 * ε 1 * ε 2 = 1 from h, inv_one]

/-- The diagonal matrices in `SO(3)` with the entries `± 1`. -/
def signMatrix : SignGroup →* SO3 where
  toFun ε := ⟨Matrix.diagonal fun i ↦ ((ε.1 i : ℤ) : ℝ), by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    constructor
    · rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
      refine congrArg _ (funext fun i ↦ ?_)
      change ((ε.1 i : ℤ) : ℝ) * ((ε.1 i : ℤ) : ℝ) = 1
      rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
    · rw [det_diagonal, Fin.prod_univ_three]
      have h : ε.1 0 * ε.1 1 * ε.1 2 = 1 := ε.2
      rw [← Int.cast_mul, ← Int.cast_mul, ← Units.val_mul, ← Units.val_mul, h, Units.val_one,
        Int.cast_one]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' ε δ := Subtype.ext (by
    change _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [diagonal_mul_diagonal]
    simp)

theorem signGroup_sq (ε : SignGroup) : ε ^ 2 = 1 :=
  Subtype.ext (funext fun i ↦ Int.units_sq (ε.1 i))

/-- The diagonal matrices in `SO(3)` have no common fixed point on `S²`. -/
theorem not_exists_fixedPoint : ¬∃ v : Sphere2, ∀ ε, signMatrix ε • v = v := by
  rintro ⟨v, hv⟩
  have h (ε : SignGroup) (i : Fin 3) : ((ε.1 i : ℤ) : ℝ) * v.1.ofLp i = v.1.ofLp i := by
    have h₁ := congrFun (congrArg (fun w : Sphere2 ↦ w.1.ofLp) (hv ε)) i
    exact (mulVec_diagonal _ _ i).symm.trans h₁
  have h₀ (i : Fin 3) : v.1.ofLp i = 0 := by
    obtain ⟨ε, hε⟩ : ∃ ε : SignGroup, ε.1 i = -1 := by
      have h₁ : ![-1, -1, 1] ∈ SignGroup := show (-1 * -1 * 1 : ℤˣ) = 1 by decide
      have h₂ : ![-1, 1, -1] ∈ SignGroup := show (-1 * 1 * -1 : ℤˣ) = 1 by decide
      fin_cases i
      exacts [⟨⟨![-1, -1, 1], h₁⟩, rfl⟩, ⟨⟨![-1, -1, 1], h₁⟩, rfl⟩, ⟨⟨![-1, 1, -1], h₂⟩, rfl⟩]
    have h₁ := h ε i
    rw [hε] at h₁
    push_cast at h₁
    linarith
  have h₁ := mem_sphere_iff_dotProduct.1 v.2
  rw [show v.1.ofLp = 0 from funext h₀, dotProduct_zero] at h₁
  exact zero_ne_one h₁

/-! ### Classes that do not extend -/

/-- **The rotation group on the two-sphere, integral coefficients.** No generator of `H²(S²; ℤ)` is
the restriction of a class of `H²_{SO(3)}(S²; ℤ)`. -/
theorem not_exists_extension_sphere {u : CohomologyGroup ℤ (of Sphere2) 2}
    (hu : Submodule.span ℤ {u} = ⊤) (e : MilnorJoin SO3) :
    ¬∃ y, cohomologyMap (JoinBorel.fiberIncl SO3 Sphere2 e) 2 y = u := by
  rintro ⟨y, rfl⟩
  obtain ⟨u₀, hu₀⟩ := exists_isProjectiveClass_sphere ℤ
  exact not_exists_fixedPoint (JoinBorel.exists_fixedPoint_of_integral_extension
    (hu₀.of_span_eq_top hu) signGroup_sq signMatrix)

/-- **The rotation group on the two-sphere, coefficients `ℤ/2`.** The generator of `H²(S²; ℤ/2)` is
not the restriction of a class of `H²_{SO(3)}(S²; ℤ/2)`. -/
theorem not_exists_extension_sphere_two {u : CohomologyGroup (ZMod 2) (of Sphere2) 2}
    (hu : Submodule.span (ZMod 2) {u} = ⊤) (e : MilnorJoin SO3) :
    ¬∃ y, cohomologyMap (JoinBorel.fiberIncl SO3 Sphere2 e) 2 y = u := by
  rintro ⟨y, rfl⟩
  obtain ⟨u₀, hu₀⟩ := exists_isProjectiveClass_sphere (ZMod 2)
  exact not_exists_fixedPoint (JoinBorel.exists_fixedPoint_of_extension
    (hu₀.of_span_eq_top hu) signGroup_sq signMatrix)

end RotationGroup

end TopComb
