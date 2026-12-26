module

public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
public import TauCeti.Geometry.Sphere.Circle
public import TopComb.MomentAngleTor.SmallCochains
public import TopComb.Covering.CharacteristicClass

/-!
# Removing a coordinate hyperplane

Let `openPart σ` be the set of the points `x` of `ℂ^ι` with `x i ≠ 0` for all `i ∉ σ`. For `i ∉ σ`
the space `openPart σ` is homotopy equivalent to the product of a circle and `openPart (σ ∪ {i})`.
Hence each cohomology class of `openPart σ` is uniquely `b + u i ⌣ c` for classes `b`, `c` that are
restrictions of classes of `openPart (σ ∪ {i})`, where `u i` is the pullback of a fixed class of
`ℂ ∖ {0}`, over every commutative ring.

## Main definitions and statements

* `TopComb.MomentAngleTor.openPart`: the open sets.
* `TopComb.MomentAngleTor.puncturedClass`: the generator of `H¹(ℂ ∖ {0}; R)`.
* `TopComb.MomentAngleTor.exists_eq_add_cup_coordClass`,
  `TopComb.MomentAngleTor.eq_zero_of_add_cup_coordClass_eq_zero`: the decomposition.
* `TopComb.MomentAngleTor.bijective_cohomologyMap_openPartIncl_zero`: degree zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TauCeti

namespace TopComb.MomentAngleTor

variable (R : Type) [CommRing R]

/-! ### The generator for the punctured plane -/

/-- The punctured plane. -/
abbrev Punctured : TopCat.{0} := TopCat.of ({0}ᶜ : Set ℂ)

/-- The radial projection of the punctured plane to the circle. -/
def radialCircle : C(({0}ᶜ : Set ℂ), Circle) where
  toFun z := ⟨z.1 / ‖z.1‖, by
    have h : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr z.2
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      norm_div, Complex.norm_real, norm_norm, div_self h]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.div continuous_subtype_val
      (Complex.continuous_ofReal.comp continuous_subtype_val.norm) fun z => ?_) _
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.2)

theorem radialCircle_val (z : ({0}ᶜ : Set ℂ)) : (radialCircle z : ℂ) = z.1 / ‖z.1‖ := rfl

/-- The sphere of dimension one is the circle. -/
def sphereHomeo : TopCat.sphere.{0} (0 + 1) ≃ₜ Circle :=
  sphereOneHomeomorphCircle.{0}.trans Homeomorph.ulift

/-- The projection of the punctured plane to the sphere of dimension one. -/
def radialMap : Punctured ⟶ TopCat.sphere.{0} (0 + 1) :=
  TopCat.ofHom ((⟨sphereHomeo.symm, sphereHomeo.symm.continuous⟩ :
    C(Circle, TopCat.sphere.{0} (0 + 1))).comp radialCircle)

/-- The generator of the first cohomology group of the punctured plane. -/
def puncturedClass : CohomologyGroup R Punctured 1 :=
  cohomologyMap radialMap 1
    ((singularCohomologyTopCatSphereEquiv R (𝟙_ (ModuleCat.{0} R)) 0).symm (1 : R))

/-! ### The open sets -/

variable {ι : Type} [DecidableEq ι]

/-- The points of `ℂ^ι` whose coordinates outside `σ` are not zero. -/
def openPart (σ : Finset ι) : Set (ι → ℂ) := {x | ∀ i ∉ σ, x i ≠ 0}

omit [DecidableEq ι] in
theorem openPart_mono {σ τ : Finset ι} (h : σ ⊆ τ) : openPart σ ⊆ openPart τ :=
  fun _ hx i hi => hx i fun h' => hi (h h')

theorem openPart_inter (σ τ : Finset ι) : openPart σ ∩ openPart τ = openPart (σ ∩ τ) := by
  ext x
  constructor
  · rintro ⟨h, h'⟩ i hi
    by_cases hσ : i ∈ σ
    · exact h' i fun hτ => hi (Finset.mem_inter.mpr ⟨hσ, hτ⟩)
    · exact h i hσ
  · exact fun h => ⟨openPart_mono Finset.inter_subset_left h,
      openPart_mono Finset.inter_subset_right h⟩

omit [DecidableEq ι] in
theorem isOpen_openPart [Finite ι] (σ : Finset ι) : IsOpen (openPart σ) := by
  have : openPart σ = ⋂ i, {x : ι → ℂ | i ∉ σ → x i ≠ 0} := by
    ext x
    simp [openPart]
  rw [this]
  refine isOpen_iInter_of_finite fun i => ?_
  by_cases h : i ∈ σ
  · simp [h]
  · have h' : {x : ι → ℂ | i ∉ σ → x i ≠ 0} = (fun x => x i) ⁻¹' ({0}ᶜ : Set ℂ) := by
      ext x
      simp [h]
    rw [h']
    exact isOpen_compl_singleton.preimage (continuous_apply i)

omit [DecidableEq ι] in
theorem isPathConnected_openPart (σ : Finset ι) : IsPathConnected (openPart σ) := by
  classical
  have : openPart σ = Set.univ.pi fun i => if i ∈ σ then (Set.univ : Set ℂ) else {0}ᶜ := by
    ext x
    refine ⟨fun h i _ => ?_, fun h i hi => ?_⟩
    · dsimp only
      split_ifs with hi
      · trivial
      · exact h i hi
    · have := h i (Set.mem_univ i)
      dsimp only at this
      rwa [ite_eq_right hi] at this
  rw [this]
  refine IsPathConnected.pi fun i => ?_
  split_ifs
  · exact isPathConnected_univ
  · exact isPathConnected_compl_singleton_of_one_lt_rank (by simp) 0

omit [DecidableEq ι] in
theorem continuous_openPart_apply (σ : Finset ι) (i : ι) :
    Continuous fun x : openPart σ => x.1 i := (continuous_apply i).comp continuous_subtype_val

instance (σ : Finset ι) : PathConnectedSpace (openPart σ) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_openPart σ)

/-- The inclusion of `openPart σ` into `openPart τ` for `σ ⊆ τ`. -/
def openPartIncl {σ τ : Finset ι} (h : σ ⊆ τ) :
    TopCat.of (openPart σ) ⟶ TopCat.of (openPart τ) :=
  TopCat.ofHom (ContinuousMap.inclusion (openPart_mono h))

/-- The coordinate `i` as a map from `openPart σ` to the punctured plane. -/
def openCoord {σ : Finset ι} {i : ι} (hi : i ∉ σ) : TopCat.of (openPart σ) ⟶ Punctured :=
  TopCat.ofHom ⟨fun x => ⟨x.1 i, x.2 i hi⟩,
    (continuous_openPart_apply σ i).subtype_mk _⟩

/-- The class of the coordinate `i`. -/
def coordClass {σ : Finset ι} {i : ι} (hi : i ∉ σ) :
    CohomologyGroup R (TopCat.of (openPart σ)) 1 :=
  cohomologyMap (openCoord hi) 1 (puncturedClass R)

section Equivalence

variable {σ : Finset ι} {i : ι} (hi : i ∉ σ)

/-- The map from `openPart σ` to the product of the circle and `openPart (σ ∪ {i})`. -/
def circleSplit : C(openPart σ, Circle × openPart (insert i σ)) where
  toFun x := (radialCircle ⟨x.1 i, x.2 i hi⟩, ⟨x.1, openPart_mono (Finset.subset_insert i σ) x.2⟩)
  continuous_toFun := (radialCircle.continuous.comp
    ((continuous_openPart_apply σ i).subtype_mk _)).prodMk (continuous_subtype_val.subtype_mk _)

/-- The map that replaces the coordinate `i` by a point of the circle. -/
def circleReplace : C(Circle × openPart (insert i σ), openPart σ) where
  toFun p := ⟨Function.update p.2.1 i p.1, fun j hj => by
    rcases eq_or_ne j i with rfl | hne
    · rw [Function.update_self]
      exact Circle.coe_ne_zero _
    · rw [Function.update_of_ne hne]
      exact p.2.2 j (by simp [hne, hj])⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_snd).update i
      (continuous_subtype_val.comp continuous_fst)

/-- The space `openPart σ` is homotopy equivalent to the product. -/
def circleSplitEquiv : ContinuousMap.HomotopyEquiv (openPart σ)
    (Circle × openPart (insert i σ)) where
  toFun := circleSplit hi
  invFun := circleReplace hi
  left_inv := by
    refine ⟨⟨⟨fun p => ⟨Function.update p.2.1 i
      (((1 - (p.1 : ℝ)) / ‖p.2.1 i‖ + (p.1 : ℝ) : ℝ) * p.2.1 i), fun j hj => ?_⟩, ?_⟩, ?_, ?_⟩⟩
    · rcases eq_or_ne j i with rfl | hne
      · rw [Function.update_self]
        have h := norm_pos_iff.mpr (p.2.2 j hj)
        refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt ?_)) (p.2.2 j hj)
        rcases eq_or_lt_of_le p.1.2.1 with h₀ | h₀
        · have : (p.1 : ℝ) = 0 := h₀.symm
          rw [this]
          positivity
        · have := div_nonneg (sub_nonneg.mpr p.1.2.2) h.le
          linarith
      · rw [Function.update_of_ne hne]
        exact p.2.2 j hj
    · refine Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).update i ?_) _
      have h₁ : Continuous fun p : unitInterval × openPart σ => p.2.1 i :=
        (continuous_openPart_apply σ i).comp continuous_snd
      refine (Complex.continuous_ofReal.comp (((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).div h₁.norm fun p =>
          norm_ne_zero_iff.mpr (p.2.2 i hi)).add (continuous_subtype_val.comp continuous_fst))).mul
            h₁
    · intro x
      refine Subtype.ext ?_
      change Function.update x.1 i _ = Function.update x.1 i (x.1 i / ‖x.1 i‖)
      congr 1
      simp only [Set.Icc.coe_zero, sub_zero, add_zero]
      push_cast
      ring
    · intro x
      refine Subtype.ext ?_
      change Function.update x.1 i _ = x.1
      simp
  right_inv := by
    refine ⟨⟨⟨fun p => (p.2.1, ⟨Function.update p.2.2.1 i
      ((1 - (p.1 : ℝ) : ℝ) * (p.2.1 : ℂ) + ((p.1 : ℝ) : ℂ) * p.2.2.1 i), fun j hj => ?_⟩), ?_⟩,
        ?_, ?_⟩⟩
    · have hne : j ≠ i := fun h => hj (h ▸ Finset.mem_insert_self _ _)
      rw [Function.update_of_ne hne]
      exact p.2.2.2 j hj
    · refine Continuous.prodMk (by fun_prop) (Continuous.subtype_mk
        ((by fun_prop : Continuous fun p : unitInterval × (Circle × openPart (insert i σ)) =>
          p.2.2.1).update i ?_) _)
      have h₁ : Continuous fun p : unitInterval × (Circle × openPart (insert i σ)) =>
        p.2.2.1 i :=
          (continuous_openPart_apply (insert i σ) i).comp (continuous_snd.comp continuous_snd)
      have h₂ : Continuous fun p : unitInterval × (Circle × openPart (insert i σ)) =>
        (p.2.1 : ℂ) := by fun_prop
      have h₃ : Continuous fun p : unitInterval × (Circle × openPart (insert i σ)) =>
        (p.1 : ℝ) := by fun_prop
      exact ((Complex.continuous_ofReal.comp (continuous_const.sub h₃)).mul h₂).add
        ((Complex.continuous_ofReal.comp h₃).mul h₁)
    · rintro ⟨s, y⟩
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change (s : ℂ) = Function.update y.1 i (s : ℂ) i / ‖Function.update y.1 i (s : ℂ) i‖
        simp
      · change Function.update y.1 i _ = Function.update y.1 i (s : ℂ)
        simp
    · rintro ⟨s, y⟩
      refine Prod.ext rfl (Subtype.ext ?_)
      change Function.update y.1 i _ = y.1
      simp

/-- The map to the product with the sphere of dimension one. -/
def sphereSplit : TopCat.of (openPart σ) ⟶
    TopCat.sphere.{0} (0 + 1) ⊗ TopCat.of (openPart (insert i σ)) :=
  lift (openCoord hi ≫ radialMap) (openPartIncl (Finset.subset_insert i σ))

theorem bijective_cohomologyMap_sphereSplit (n : ℕ) :
    Function.Bijective (cohomologyMap (K := R) (sphereSplit hi) n) := by
  let e : ContinuousMap.HomotopyEquiv (openPart σ)
      (TopCat.sphere.{0} (0 + 1) × openPart (insert i σ)) := (circleSplitEquiv hi).trans
    (sphereHomeo.symm.prodCongr
      (Homeomorph.refl _)).toHomotopyEquiv
  have h := e.isIso_singularCohomologyMap (ModuleCat.of R R) R (ModuleCat.of R R) n
  have he : sphereSplit hi = TopCat.ofHom e.toFun := by
    apply CartesianMonoidalCategory.hom_ext
    · exact (lift_fst _ _).trans rfl
    · exact (lift_snd _ _).trans rfl
  rw [he]
  exact (asIso (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
    (M := ModuleCat.of R R) (TopCat.ofHom e.toFun) n)).toLinearEquiv.bijective

/-- The formula for the pullback of the decomposition of the cohomology of the product. -/
theorem cohomologyMap_sphereSplit {n q : ℕ} (h : 1 + q = n)
    (b : CohomologyGroup R (TopCat.of (openPart (insert i σ))) n)
    (c : CohomologyGroup R (TopCat.of (openPart (insert i σ))) q) :
    cohomologyMap (sphereSplit hi) n (TopCat.singularCohomologySphereProdEquiv
      (TopCat.of (openPart (insert i σ))) 0 q n h (b, c)) =
      cohomologyMap (openPartIncl (Finset.subset_insert i σ)) n b +
        cohomologyCup h (coordClass R hi)
          (cohomologyMap (openPartIncl (Finset.subset_insert i σ)) q c) := by
  have e₁ : sphereSplit hi ≫ snd _ _ = openPartIncl (Finset.subset_insert i σ) := lift_snd _ _
  have e₂ : sphereSplit hi ≫ fst _ _ = openCoord hi ≫ radialMap := lift_fst _ _
  rw [TopCat.singularCohomologySphereProdEquiv_apply, map_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact (cohomologyMap_comp (sphereSplit hi) (snd _ _) n b).symm.trans (by rw [e₁])
  · refine (cohomologyMap_cup (sphereSplit hi) h _ _).trans (congrArg₂ (fun x y =>
      cohomologyCup h x y) ?_ ?_)
    · refine (cohomologyMap_comp (sphereSplit hi) (fst _ _) 1 _).symm.trans ?_
      rw [e₂, cohomologyMap_comp]
      rfl
    · exact (cohomologyMap_comp (sphereSplit hi) (snd _ _) q c).symm.trans (by rw [e₁])

/-- **Each class of `openPart σ` in positive degree is a sum `b + u i ⌣ c`** with restrictions `b`,
`c` of classes of `openPart (σ ∪ {i})`. -/
theorem exists_eq_add_cup_coordClass {n q : ℕ} (h : 1 + q = n)
    (z : CohomologyGroup R (TopCat.of (openPart σ)) n) : ∃ b c, z =
      cohomologyMap (openPartIncl (Finset.subset_insert i σ)) n b + cohomologyCup h
        (coordClass R hi) (cohomologyMap (openPartIncl (Finset.subset_insert i σ)) q c) := by
  obtain ⟨y, rfl⟩ := (bijective_cohomologyMap_sphereSplit R hi n).2 z
  obtain ⟨⟨b, c⟩, rfl⟩ := (TopCat.singularCohomologySphereProdEquiv
    (TopCat.of (openPart (insert i σ))) 0 q n h).surjective y
  exact ⟨b, c, cohomologyMap_sphereSplit R hi h b c⟩

/-- The summands of the decomposition are unique. -/
theorem eq_zero_of_add_cup_coordClass_eq_zero {n q : ℕ} (h : 1 + q = n)
    {b : CohomologyGroup R (TopCat.of (openPart (insert i σ))) n}
    {c : CohomologyGroup R (TopCat.of (openPart (insert i σ))) q}
    (hbc : cohomologyMap (openPartIncl (Finset.subset_insert i σ)) n b + cohomologyCup h
      (coordClass R hi) (cohomologyMap (openPartIncl (Finset.subset_insert i σ)) q c) = 0) :
    b = 0 ∧ c = 0 := by
  rw [← cohomologyMap_sphereSplit R hi h] at hbc
  have h₁ := (bijective_cohomologyMap_sphereSplit R hi n).1 (hbc.trans (map_zero _).symm)
  exact Prod.mk.inj ((LinearEquiv.map_eq_zero_iff _).mp h₁)

end Equivalence

omit [DecidableEq ι] in
/-- In degree zero the restrictions between the open sets are isomorphisms. -/
theorem bijective_cohomologyMap_openPartIncl_zero {σ τ : Finset ι} (h : σ ⊆ τ) :
    Function.Bijective (cohomologyMap (K := R) (openPartIncl h) 0) := by
  have h₁ : cohomologyMap (openPartIncl h) 0 (TopCat.singularCohomologyZeroOne (k := R) _) =
      TopCat.singularCohomologyZeroOne _ :=
    singularCohomologyMap_singularCohomologyZeroOne (openPartIncl h)
  have x : openPart σ := PathConnectedSpace.nonempty.some
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun b hb => ?_
    have e := eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne
      (X := TopCat.of (openPart τ)) (openPartIncl h x) b
    rw [e, map_smul, h₁] at hb
    have := congrArg (singularCohomologyZeroEval (X := TopCat.of (openPart σ)) x) hb
    rw [map_smul, singularCohomologyZeroEval_singularCohomologyZeroOne, map_zero, smul_eq_mul,
      mul_one] at this
    rw [e, this, zero_smul]
  · intro c
    refine ⟨singularCohomologyZeroEval (X := TopCat.of (openPart σ)) x c •
      TopCat.singularCohomologyZeroOne _, ?_⟩
    rw [map_smul, h₁]
    exact (eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne
      (X := TopCat.of (openPart σ)) x c).symm

end TopComb.MomentAngleTor
