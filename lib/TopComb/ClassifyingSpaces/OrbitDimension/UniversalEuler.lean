module

public import TopComb.ClassifyingSpaces.Circle.CircleLocalization
public import TopComb.ClassifyingSpaces.OrbitDimension.ScalarGysin

/-!
# The Euler class of `ES¹ ×_{S¹} ℂᵈ`

Let `c ∈ H²(BS¹; K)` be the generator. We show that the Euler class of the bundle `ES¹ ×_{S¹} F`
over `BS¹`, `F` a complex vector space of dimension `d`, is `a cᵈ` with `a ∈ K` and, for a field
`K`, `a ≠ 0`. If `a` were zero, `H^*(BS¹; K) → H^*(ES¹ ×_{S¹} S(F); K)` would be injective by the
Gysin sequence, but `cᵈ` is mapped to zero: `S(F)` is covered by `d` open invariant sets with
equivariant maps to `S¹`. This is used in T. tom Dieck, *Transformation Groups* (de Gruyter
1987), III.6, p. 219.

* `TopComb.OrbitDimension.baseChernPow_sphere_eq_zero`: `tᵈ = 0` on the Borel construction of
  `S(F)`;
* `TopComb.OrbitDimension.exists_universalEuler_eq`: the Euler class.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology MulAction TauCeti Bundle Module
open TopComb.PairLocalization (H pull)

namespace TopComb.OrbitDimension

open CircleBorel CircleRelative CircleNumeration

section Sphere

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The open invariant set of the points `z ∈ S(F)` with `c z ≠ 0`, for a linear form `c`. -/
def formSet (c : F →L[ℂ] ℂ) : SubMulAction Circle (Metric.sphere (0 : F) 1) where
  carrier := {z | c z.1 ≠ 0}
  smul_mem' g z hz := by
    have h : c (g • z).1 = (g : ℂ) * c z.1 := c.map_smul (g : ℂ) z.1
    change c (g • z).1 ≠ 0
    rw [h]
    exact mul_ne_zero g.coe_ne_zero hz

/-- The action of the circle on the open set. -/
instance formSetSMul (c : F →L[ℂ] ℂ) : SMul Circle (formSet c) :=
  (SubMulAction.mulAction' (formSet c)).toSMul

/-- The map `z ↦ c z / |c z|` to the circle. -/
def formMap (c : F →L[ℂ] ℂ) : C(formSet c, Circle) where
  toFun z := ⟨c z.1.1 / ‖c z.1.1‖, by
    have h : ‖c z.1.1‖ ≠ 0 := norm_ne_zero_iff.2 z.2
    rw [Submonoid.unitSphere, ← SetLike.mem_coe]
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_div, Complex.norm_real, norm_norm, div_self h]⟩
  continuous_toFun := by
    have hc : Continuous fun z : formSet c ↦ c z.1.1 :=
      c.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
    refine Continuous.subtype_mk (hc.div (Complex.continuous_ofReal.comp hc.norm) fun z ↦ ?_) _
    exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.2)

/-- The map to the circle is equivariant. -/
theorem formMap_smul (c : F →L[ℂ] ℂ) (g : Circle) (z : formSet c) :
    formMap c (g • z) = g ^ 1 * formMap c z := by
  have h : c (g • z).1.1 = (g : ℂ) * c z.1.1 := c.map_smul (g : ℂ) z.1.1
  refine Circle.ext ?_
  change c (g • z).1.1 / ‖c (g • z).1.1‖ = ((g ^ 1 : Circle) : ℂ) * (c z.1.1 / ‖c z.1.1‖)
  rw [h, norm_mul, Circle.norm_coe, one_mul, pow_one, mul_div_assoc]

variable (F) in
/-- **The power** `tᵈ` **vanishes on the Borel construction of** `S(F)`, `d = dim F`. -/
theorem baseChernPow_sphere_eq_zero [FiniteDimensional ℂ F] (K : Type) [CommRing K] {d : ℕ}
    (hd : finrank ℂ F = d) : baseChernPow K (Metric.sphere (0 : F) 1) d = 0 := by
  subst hd
  let b := finBasis ℂ F
  let c (j : Fin (finrank ℂ F)) : F →L[ℂ] ℂ := (b.coord j).toContinuousLinearMap
  have hU (j) : IsOpen (formSet (c j) : Set (Metric.sphere (0 : F) 1)) :=
    isOpen_ne.preimage ((c j).continuous.comp continuous_subtype_val)
  refine Volovikov.cupProd_eq_zero_of_iUnion_eq_univ _ (fun j ↦ range (incl (formSet (c j))))
    (fun j ↦ (isOpenEmbedding_incl _ (hU j)).isOpen_range) (eq_univ_of_forall fun z ↦ ?_)
    fun j ↦ ?_
  · induction z using Quotient.inductionOn with | _ z
    obtain ⟨j, hj⟩ : ∃ j, c j z.2.1 ≠ 0 := by
      by_contra! h
      have h₀ : z.2.1 = 0 := b.ext_elem fun j ↦ (h j).trans
        ((congrFun (congrArg DFunLike.coe (map_zero b.repr)) j).symm)
      have h₁ : ‖z.2.1‖ = 1 := mem_sphere_zero_iff_norm.1 z.2.2
      rw [h₀, norm_zero] at h₁
      exact zero_ne_one h₁
    exact mem_iUnion.2 ⟨j, Quotient.mk _ (z.1, ⟨z.2, hj⟩), rfl⟩
  · refine singularCohomologyMap_subtypeVal_range_eq_zero (ModuleCat.of K K)
      (isOpenEmbedding_incl _ (hU j)) _ ?_
    refine (cohomologyMap_incl_baseChern K (formSet (c j))).trans ?_
    rw [← one_nsmul (baseChern K _)]
    exact nsmul_baseChern_eq_zero K 1 (formMap (c j)) (formMap_smul (c j))

end Sphere

variable {K : Type} [Field K] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] {d : ℕ}
  {u : (thomPair F (universalNumeration.scalarBundle F).Fiber).singularCohomology
    (ModuleCat.of K K) K (ModuleCat.of K K) (2 * d)}

/-- **The Euler class** of `ES¹ ×_{S¹} F` is a nonzero multiple of `cᵈ`. -/
theorem exists_universalEuler_eq (hd : finrank ℂ F = d) (h0 : 0 < d)
    (hu : GeneratesOnFibers F (universalNumeration.scalarBundle F).Fiber u) :
    ∃ a : K, a ≠ 0 ∧ universalEuler u = a • circleChernPow K d := by
  obtain ⟨a, ha⟩ := (bijective_smul_circleChernPow K d).2 (universalEuler u)
  refine ⟨a, fun h ↦ ?_, ha.symm⟩
  have hr : finrank ℝ F = 2 * d := by rw [finrank_real_eq_two_mul_finrank_complex, hd]
  have he : scalarEuler u (ContinuousMap.id (MilnorJoin Circle)) (fun _ _ ↦ rfl) = 0 := by
    have h₀ : universalEuler u = 0 := by
      rw [← ha]
      exact (congrArg (· • circleChernPow K d) h).trans (zero_smul _ _)
    exact (congrArg (pull _ _ _) h₀).trans (map_zero _)
  have hex := universalNumeration.exact_cup_scalarProj (ContinuousMap.id (MilnorJoin Circle))
    (fun _ _ ↦ rfl) hr (by omega) hu (ModuleCat.of K K) 0 (2 * d) (zero_add _)
  have h₁ : pull (ModuleCat.of K K) (TopCat.ofHom (scalarProj (MilnorJoin Circle) F)) (2 * d)
      (circleChernPow K d) = 0 := by
    refine Eq.trans
      (DirectSum.of_injective (β := CohomologyGroup K (TopCat.of (Base _))) (2 * d) ?_)
      (baseChernPow_sphere_eq_zero F K hd)
    change cohomologyOf (2 * d) (cohomologyMap (TopCat.ofHom (baseProj (Metric.sphere (0 : F) 1)))
      (2 * d) (circleChernPow K d)) = cohomologyOf (2 * d) (baseChernPow K _ d)
    rw [← cohomologyRingMap_of, cohomologyOf_circleChernPow, map_pow, cohomologyRingMap_of,
      cohomologyOf_baseChernPow]
    rfl
  obtain ⟨x, hx⟩ := (hex _).1 h₁
  have h₂ : circleChernPow K d = 0 := by
    rw [← hx, he, cupRight, map_zero, LinearMap.zero_apply]
  have h₃ := (bijective_smul_circleChernPow K d).1 (a₁ := 1) (a₂ := 0) (by
    change (1 : K) • circleChernPow K d = (0 : K) • circleChernPow K d
    rw [h₂, smul_zero, smul_zero])
  exact one_ne_zero h₃

end TopComb.OrbitDimension
