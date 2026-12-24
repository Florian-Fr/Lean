module

public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TopComb.GCW.HopfTheorem.MapDegree

/-!
# Reduced cohomology in degree zero and spaces with two path components

The group `H̃⁰(U; ℤ)` is the cokernel of `H⁰(pt; ℤ) → H⁰(U; ℤ)`. Its elements are the integral
functions on the set of path components of `U` modulo the constant functions.

* `TopComb.reducedCohomologyZero`, `TopComb.reducedPullback`: the group `H̃⁰(U; ℤ)` and the induced
  homomorphisms.
* `TopComb.valueDifference`: the difference `u(x) - u(y)` of the values at two points.
* `TopComb.nonempty_reducedOrientation_iff`: `H̃⁰(U; ℤ) ≅ ℤ` if and only if `U` has two path
  components.
* `TopComb.ReducedOrientation`, `TopComb.reducedDegree`: the degree of a map between spaces with
  `H̃⁰ ≅ ℤ` which are oriented by a generator, `f^* z(V) = d(f) z(U)`.
* `TopComb.reducedDegree_mem`: the degree is `-1`, `0` or `1`.
* `TopComb.joined_of_reducedDegree_eq`: maps of the same degree `d ≠ 0` agree on path components.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti

namespace TopComb

open Fundamental

attribute [local instance 2000] ModuleCat.instLinear

variable {U V T : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace T]

/-! ### Values of classes of degree zero -/

/-- The value `u(x)` of a class `u ∈ H⁰(U; ℤ)` at a point `x`. -/
def pointValue (x : U) : integralCohomology U 0 →ₗ[ℤ] ℤ :=
  singularCohomologyZeroEval (k := ℤ) (X := TopCat.of U) x

theorem pointValue_ext {u v : integralCohomology U 0}
    (h : ∀ x : U, pointValue x u = pointValue x v) : u = v :=
  singularCohomologyZero_ext (k := ℤ) (X := TopCat.of U) h

theorem pointValue_pullback (f : C(U, V)) (x : U) (v : integralCohomology V 0) :
    pointValue x (integralPullback f 0 v) = pointValue (f x) v :=
  singularCohomologyZeroEval_naturality (k := ℤ) (TopCat.ofHom f) x v

theorem pointValue_eq_of_joined {x y : U} (h : Joined x y) (u : integralCohomology U 0) :
    pointValue x u = pointValue y u :=
  singularCohomologyZeroEval_eq_of_joined (k := ℤ) (X := TopCat.of U) h u

theorem exists_pointValue_eq (f : U → ℤ) (hf : ∀ x y : U, Joined x y → f x = f y) :
    ∃ u : integralCohomology U 0, ∀ x : U, pointValue x u = f x :=
  exists_singularCohomologyZeroEval_eq (k := ℤ) (X := TopCat.of U) f hf

/-! ### The group `H̃⁰(U; ℤ)` -/

variable (U) in
/-- The image of `H⁰(pt; ℤ) → H⁰(U; ℤ)`: the constant functions. -/
def constantClasses : Submodule ℤ (integralCohomology U 0) :=
  LinearMap.range (integralPullback (ContinuousMap.const U PUnit.unit) 0)

/-- The constant classes are those with constant values. -/
theorem mem_constantClasses_iff {u : integralCohomology U 0} :
    u ∈ constantClasses U ↔ ∀ x y : U, pointValue x u = pointValue y u := by
  constructor
  · rintro ⟨c, rfl⟩ x y
    rw [pointValue_pullback, pointValue_pullback]
  · intro h
    rcases isEmpty_or_nonempty U with hU | ⟨⟨x₀⟩⟩
    · exact ⟨0, pointValue_ext fun x ↦ isEmptyElim x⟩
    · obtain ⟨c, hc⟩ := exists_pointValue_eq (U := PUnit) (fun _ ↦ pointValue x₀ u) fun _ _ _ ↦ rfl
      refine ⟨c, pointValue_ext fun x ↦ ?_⟩
      rw [pointValue_pullback, hc]
      exact h _ _

variable (U) in
/-- **Reduced cohomology in degree zero**: `H̃⁰(U; ℤ)`, the cokernel of `H⁰(pt; ℤ) → H⁰(U; ℤ)`. -/
def reducedCohomologyZero : ModuleCat.{0} ℤ :=
  @ModuleCat.of ℤ _ (integralCohomology U 0 ⧸ constantClasses U) _
    (Submodule.Quotient.module (constantClasses U))

/-- The projection `H⁰(U; ℤ) → H̃⁰(U; ℤ)`. -/
def reducedClass : integralCohomology U 0 →ₗ[ℤ] reducedCohomologyZero U :=
  (constantClasses U).mkQ

theorem reducedClass_surjective : Function.Surjective (reducedClass (U := U)) :=
  Submodule.Quotient.mk_surjective _

theorem reducedClass_eq_iff {u v : integralCohomology U 0} :
    reducedClass u = reducedClass v ↔ u - v ∈ constantClasses U :=
  Submodule.Quotient.eq _

/-- The homomorphism `f^* : H̃⁰(V; ℤ) → H̃⁰(U; ℤ)`. -/
def reducedPullback (f : C(U, V)) : reducedCohomologyZero V →ₗ[ℤ] reducedCohomologyZero U :=
  (constantClasses V).mapQ (constantClasses U) (integralPullback f 0) fun u hu ↦
    mem_constantClasses_iff.2 fun x y ↦ by
    rw [pointValue_pullback, pointValue_pullback]
    exact mem_constantClasses_iff.1 hu _ _

/-- The difference `u(x) - u(y)` of the values at two points, for `u` in `H̃⁰(U; ℤ)`. -/
def valueDifference (x y : U) : reducedCohomologyZero U →ₗ[ℤ] ℤ :=
  (constantClasses U).liftQ (pointValue x - pointValue y) fun _ hu ↦
    sub_eq_zero.2 (mem_constantClasses_iff.1 hu x y)

theorem valueDifference_mk (x y : U) (u : integralCohomology U 0) :
    valueDifference x y (reducedClass u) = pointValue x u - pointValue y u := rfl

theorem valueDifference_pullback (f : C(U, V)) (x y : U) (v : reducedCohomologyZero V) :
    valueDifference x y (reducedPullback f v) = valueDifference (f x) (f y) v := by
  obtain ⟨v, rfl⟩ := reducedClass_surjective v
  exact congrArg₂ (fun a b : ℤ ↦ a - b) (pointValue_pullback f x v) (pointValue_pullback f y v)

theorem reducedCohomologyZero_ext {u v : reducedCohomologyZero U}
    (h : ∀ x y : U, valueDifference x y u = valueDifference x y v) : u = v := by
  obtain ⟨u, rfl⟩ := reducedClass_surjective u
  obtain ⟨v, rfl⟩ := reducedClass_surjective v
  refine reducedClass_eq_iff.2 (mem_constantClasses_iff.2 fun x y ↦ ?_)
  have := h x y
  rw [valueDifference_mk, valueDifference_mk] at this
  rw [map_sub, map_sub]
  linarith

theorem valueDifference_eq_of_joined {x x' y y' : U} (hx : Joined x x') (hy : Joined y y')
    (u : reducedCohomologyZero U) : valueDifference x y u = valueDifference x' y' u := by
  obtain ⟨u, rfl⟩ := reducedClass_surjective u
  rw [valueDifference_mk, valueDifference_mk, pointValue_eq_of_joined hx,
    pointValue_eq_of_joined hy]

theorem valueDifference_self (x : U) (u : reducedCohomologyZero U) : valueDifference x x u = 0 := by
  obtain ⟨u, rfl⟩ := reducedClass_surjective u
  rw [valueDifference_mk, sub_self]

theorem valueDifference_swap (x y : U) (u : reducedCohomologyZero U) :
    valueDifference y x u = -valueDifference x y u := by
  obtain ⟨u, rfl⟩ := reducedClass_surjective u
  rw [valueDifference_mk, valueDifference_mk, neg_sub]

theorem exists_valueDifference_eq (f : U → ℤ) (hf : ∀ x y : U, Joined x y → f x = f y) :
    ∃ u : reducedCohomologyZero U, ∀ x y, valueDifference x y u = f x - f y := by
  obtain ⟨u, hu⟩ := exists_pointValue_eq f hf
  exact ⟨reducedClass u, fun x y ↦ by rw [valueDifference_mk, hu, hu]⟩

theorem reducedPullback_id (u : reducedCohomologyZero U) :
    reducedPullback (ContinuousMap.id U) u = u :=
  reducedCohomologyZero_ext fun x y ↦ by rw [valueDifference_pullback]; rfl

theorem reducedPullback_comp (g : C(V, T)) (f : C(U, V)) (u : reducedCohomologyZero T) :
    reducedPullback (g.comp f) u = reducedPullback f (reducedPullback g u) :=
  reducedCohomologyZero_ext fun x y ↦ by
    rw [valueDifference_pullback, valueDifference_pullback, valueDifference_pullback]
    rfl

/-- Maps which agree on path components induce the same homomorphism on `H̃⁰`. -/
theorem reducedPullback_eq_of_joined {f g : C(U, V)} (h : ∀ x, Joined (f x) (g x)) :
    reducedPullback f = reducedPullback g :=
  LinearMap.ext fun v ↦ reducedCohomologyZero_ext fun x y ↦ by
    rw [valueDifference_pullback, valueDifference_pullback,
      valueDifference_eq_of_joined (h x) (h y)]

/-! ### Two path components -/

variable (U) in
/-- A space with two path components: there are two points which are not joined by a path, and every
point is joined to one of them. -/
theorem card_zerothHomotopy_eq_two_iff : Nat.card (ZerothHomotopy U) = 2 ↔
    ∃ x y : U, ¬ Joined x y ∧ ∀ z, Joined z x ∨ Joined z y := by
  have hq (x y : U) : ZerothHomotopy.mk x = ZerothHomotopy.mk y ↔ Joined x y := Quotient.eq
  rw [Nat.card_eq_two_iff]
  constructor
  · rintro ⟨a, b, hab, h⟩
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
    refine ⟨x, y, fun hj ↦ hab ((hq x y).2 hj), fun z ↦ ?_⟩
    have : ZerothHomotopy.mk z ∈ ({ZerothHomotopy.mk x, ZerothHomotopy.mk y} : Set _) :=
      h.ge (Set.mem_univ _)
    exact this.imp (hq z x).1 (hq z y).1
  · rintro ⟨x, y, hxy, h⟩
    refine ⟨.mk x, .mk y, fun he ↦ hxy ((hq x y).1 he), Set.eq_univ_of_forall fun c ↦ ?_⟩
    obtain ⟨z, rfl⟩ := ZerothHomotopy.mk_surjective c
    exact (h z).imp (hq z x).2 (hq z y).2

variable (U) in
/-- A **reduced orientation** of `U`: an identification of `H̃⁰(U; ℤ)` with `ℤ`. The generator
`z(U)` is the class sent to `1`. -/
abbrev ReducedOrientation : Type := reducedCohomologyZero U ≃ₗ[ℤ] ℤ

/-- In a space with two path components, represented by `x` and `y`, the difference of the values at
`x` and `y` is an isomorphism `H̃⁰(U; ℤ) ≅ ℤ`. -/
def differenceOrientation {x y : U} (h : ¬ Joined x y) (hU : ∀ z, Joined z x ∨ Joined z y) :
    ReducedOrientation U :=
  LinearEquiv.ofBijective (valueDifference x y) (by
    classical
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun u hu ↦ reducedCohomologyZero_ext fun a b ↦ ?_
      rw [map_zero]
      rcases hU a with ha | ha <;> rcases hU b with hb | hb <;>
        rw [valueDifference_eq_of_joined ha hb]
      · exact valueDifference_self _ _
      · exact hu
      · rw [valueDifference_swap, hu, neg_zero]
      · exact valueDifference_self _ _
    · intro d
      obtain ⟨u, hu⟩ := exists_valueDifference_eq (fun z : U ↦ if Joined z x then d else 0)
        fun a b hab ↦ by
          have : Joined a x ↔ Joined b x := ⟨hab.symm.trans, hab.trans⟩
          simp only [this]
      refine ⟨u, ?_⟩
      rw [hu, ite_eq_left (Joined.refl x), ite_eq_right fun hj ↦ h hj.symm, sub_zero])

/-- Two points `x` and `y` of a space with `H̃⁰(U; ℤ) ≅ ℤ` which are not joined by a path, and every
point is joined to one of them. -/
theorem ReducedOrientation.exists_points (o : ReducedOrientation U) :
    ∃ x y : U, ¬ Joined x y ∧ ∀ z, Joined z x ∨ Joined z y := by
  classical
  have h1 : o.symm 1 ≠ 0 := fun h ↦ one_ne_zero (o.symm.map_eq_zero_iff.1 h)
  obtain ⟨x, y, hxy⟩ : ∃ x y : U, valueDifference x y (o.symm 1) ≠ 0 := by
    by_contra! h
    exact h1 (reducedCohomologyZero_ext fun x y ↦ (h x y).trans (map_zero _).symm)
  have hj : ¬ Joined x y := fun hj ↦ hxy <| by
    rw [valueDifference_eq_of_joined hj (Joined.refl y), valueDifference_self]
  refine ⟨x, y, hj, fun z ↦ ?_⟩
  by_contra! hz
  -- the characteristic functions of the components of `x` and `y` are linearly independent
  have hc (a : U) : ∃ u : reducedCohomologyZero U, ∀ p q, valueDifference p q u =
      (if Joined p a then 1 else 0) - if Joined q a then 1 else 0 :=
    exists_valueDifference_eq (fun p ↦ if Joined p a then (1 : ℤ) else 0) fun p q hpq ↦ by
      have : Joined p a ↔ Joined q a := ⟨hpq.symm.trans, hpq.trans⟩
      simp only [this]
  obtain ⟨u, hu⟩ := hc x
  obtain ⟨v, hv⟩ := hc y
  have hrel : o v • u = o u • v := o.injective (by
    rw [map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, mul_comm])
  have e1 := congrArg (valueDifference x z) hrel
  have e2 := congrArg (valueDifference y z) hrel
  have hyx : ¬ Joined y x := fun h ↦ hj h.symm
  rw [map_zsmul, map_zsmul, hu, hv, ite_eq_left (Joined.refl x), ite_eq_right hz.1,
    ite_eq_right hj, ite_eq_right hz.2] at e1
  rw [map_zsmul, map_zsmul, hu, hv, ite_eq_right hyx, ite_eq_right hz.1,
    ite_eq_left (Joined.refl y), ite_eq_right hz.2] at e2
  have hv0 : v = 0 := o.map_eq_zero_iff.1 (by simpa using e1)
  have h2 := hv y z
  rw [hv0, map_zero, ite_eq_left (Joined.refl y), ite_eq_right hz.2] at h2
  norm_num at h2

variable (U) in
/-- **`H̃⁰(U; ℤ) ≅ ℤ` if and only if `U` has two path components.** -/
theorem nonempty_reducedOrientation_iff :
    Nonempty (ReducedOrientation U) ↔ Nat.card (ZerothHomotopy U) = 2 := by
  rw [card_zerothHomotopy_eq_two_iff]
  exact ⟨fun ⟨o⟩ ↦ o.exists_points, fun ⟨_, _, h, hU⟩ ↦ ⟨differenceOrientation h hU⟩⟩

/-! ### Orientations and degrees -/

namespace ReducedOrientation

variable (o : ReducedOrientation U)

/-- The generator `z(U)`. -/
def generator : reducedCohomologyZero U := o.symm 1

theorem eq_smul_generator (u : reducedCohomologyZero U) : u = o u • o.generator := by
  apply o.injective
  rw [map_zsmul, generator, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

theorem valueDifference_eq (x y : U) (u : reducedCohomologyZero U) :
    valueDifference x y u = o u * valueDifference x y o.generator := by
  conv_lhs => rw [o.eq_smul_generator u, map_zsmul, smul_eq_mul]

/-- The value of the generator is `1` or `-1` on the difference of points in different path
components. -/
theorem valueDifference_generator {x y : U} (h : ¬ Joined x y) :
    valueDifference x y o.generator = 1 ∨ valueDifference x y o.generator = -1 := by
  classical
  obtain ⟨u, hu⟩ := exists_valueDifference_eq (fun z : U ↦ if Joined z x then (1 : ℤ) else 0)
    fun a b hab ↦ by
      have : Joined a x ↔ Joined b x := ⟨hab.symm.trans, hab.trans⟩
      simp only [this]
  have h1 := o.valueDifference_eq x y u
  rw [hu, ite_eq_left (Joined.refl x), ite_eq_right fun hj ↦ h hj.symm, sub_zero] at h1
  exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans h1.symm))

theorem valueDifference_generator_eq_zero_iff {x y : U} :
    valueDifference x y o.generator = 0 ↔ Joined x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hj
    rcases o.valueDifference_generator hj with h1 | h1 <;> rw [h1] at h <;> norm_num at h
  · rw [valueDifference_eq_of_joined h (Joined.refl y), valueDifference_self]

/-- In a space with two path components the component of `x` is determined by the difference of the
values of the generator at `x` and `y`, if this difference is not zero. -/
theorem joined_of_valueDifference_eq {x y x' y' : U} (h : ¬ Joined x y)
    (he : valueDifference x y o.generator = valueDifference x' y' o.generator) :
    Joined x x' ∧ Joined y y' := by
  have hne : valueDifference x y o.generator ≠ 0 :=
    fun h0 ↦ h (o.valueDifference_generator_eq_zero_iff.1 h0)
  have h' : ¬ Joined x' y' :=
    fun hj ↦ hne (he.trans (o.valueDifference_generator_eq_zero_iff.2 hj))
  have hU (z : U) : Joined z x ∨ Joined z y := by
    obtain ⟨a, b, -, hab⟩ := o.exists_points
    rcases hab x with hx | hx <;> rcases hab y with hy | hy
    · exact absurd (hx.trans hy.symm) h
    · exact (hab z).imp (·.trans hx.symm) (·.trans hy.symm)
    · exact (hab z).symm.imp (·.trans hx.symm) (·.trans hy.symm)
    · exact absurd (hx.trans hy.symm) h
  rcases hU x' with hx | hx <;> rcases hU y' with hy | hy
  · exact absurd (hx.trans hy.symm) h'
  · exact ⟨hx.symm, hy.symm⟩
  · rw [valueDifference_eq_of_joined hx hy, valueDifference_swap x y] at he
    exact absurd (self_eq_neg.1 he) hne
  · exact absurd (hx.trans hy.symm) h'

end ReducedOrientation

/-- The **degree** of a map between spaces with `H̃⁰ ≅ ℤ`: `f^* z(V) = d(f) z(U)`. -/
def reducedDegree (oU : ReducedOrientation U) (oV : ReducedOrientation V) (f : C(U, V)) : ℤ :=
  oU (reducedPullback f oV.generator)

variable (oU : ReducedOrientation U) (oV : ReducedOrientation V)

theorem reducedDegree_spec (f : C(U, V)) :
    reducedPullback f oV.generator = reducedDegree oU oV f • oU.generator :=
  oU.eq_smul_generator _

/-- The degree in terms of values at points. -/
theorem reducedDegree_mul (f : C(U, V)) (x y : U) :
    reducedDegree oU oV f * valueDifference x y oU.generator =
      valueDifference (f x) (f y) oV.generator := by
  rw [← valueDifference_pullback, reducedDegree_spec oU oV, map_zsmul, smul_eq_mul]

theorem reducedDegree_eq_of_joined {f g : C(U, V)} (h : ∀ x, Joined (f x) (g x)) :
    reducedDegree oU oV f = reducedDegree oU oV g := by
  rw [reducedDegree, reducedPullback_eq_of_joined h, reducedDegree]

theorem reducedDegree_eq_of_homotopic {f g : C(U, V)} (h : f.Homotopic g) :
    reducedDegree oU oV f = reducedDegree oU oV g :=
  reducedDegree_eq_of_joined oU oV fun x ↦ h.elim fun F ↦ ⟨F.evalAt x⟩

/-- The degree is zero if and only if `f` maps `U` to one path component of `V`. -/
theorem reducedDegree_eq_zero_iff (f : C(U, V)) :
    reducedDegree oU oV f = 0 ↔ ∀ x y, Joined (f x) (f y) := by
  constructor
  · intro h x y
    rw [← oV.valueDifference_generator_eq_zero_iff, ← reducedDegree_mul oU oV f x y, h, zero_mul]
  · intro h
    obtain ⟨x, y, hxy, -⟩ := oU.exists_points
    have h1 := reducedDegree_mul oU oV f x y
    rw [oV.valueDifference_generator_eq_zero_iff.2 (h x y)] at h1
    exact (mul_eq_zero.1 h1).resolve_right
      fun h0 ↦ hxy (oU.valueDifference_generator_eq_zero_iff.1 h0)

/-- **The degree of a map between spaces with two path components** is `-1`, `0` or `1`. -/
theorem reducedDegree_mem (f : C(U, V)) :
    reducedDegree oU oV f = -1 ∨ reducedDegree oU oV f = 0 ∨ reducedDegree oU oV f = 1 := by
  obtain ⟨x, y, hxy, -⟩ := oU.exists_points
  have h1 := reducedDegree_mul oU oV f x y
  by_cases hj : Joined (f x) (f y)
  · rw [oV.valueDifference_generator_eq_zero_iff.2 hj] at h1
    exact .inr (.inl ((mul_eq_zero.1 h1).resolve_right
      fun h0 ↦ hxy (oU.valueDifference_generator_eq_zero_iff.1 h0)))
  · rcases oU.valueDifference_generator hxy with h2 | h2 <;>
      rcases oV.valueDifference_generator hj with h3 | h3 <;> rw [h2, h3] at h1 <;> omega

/-- **Maps of the same degree `d ≠ 0`** between spaces with two path components agree on path
components. -/
theorem joined_of_reducedDegree_eq {f g : C(U, V)}
    (h : reducedDegree oU oV f = reducedDegree oU oV g) (h0 : reducedDegree oU oV f ≠ 0) (x : U) :
    Joined (f x) (g x) := by
  obtain ⟨y, hxy⟩ : ∃ y, ¬ Joined x y := by
    obtain ⟨a, b, hab, -⟩ := oU.exists_points
    by_contra! hx
    exact hab ((hx a).symm.trans (hx b))
  have h1 := reducedDegree_mul oU oV f x y
  have h2 := reducedDegree_mul oU oV g x y
  rw [← h, h1] at h2
  refine (oV.joined_of_valueDifference_eq (fun hj ↦ ?_) h2).1
  rw [oV.valueDifference_generator_eq_zero_iff.2 hj] at h1
  exact (mul_ne_zero h0 fun h3 ↦ hxy (oU.valueDifference_generator_eq_zero_iff.1 h3)) h1

theorem reducedDegree_comp (oT : ReducedOrientation T) (g : C(V, T)) (f : C(U, V)) :
    reducedDegree oU oT (g.comp f) = reducedDegree oV oT g * reducedDegree oU oV f := by
  rw [reducedDegree, reducedPullback_comp, reducedDegree_spec oV oT, map_zsmul, map_zsmul,
    smul_eq_mul]
  rfl

theorem reducedDegree_id : reducedDegree oU oU (ContinuousMap.id U) = 1 := by
  rw [reducedDegree, reducedPullback_id, ReducedOrientation.generator, LinearEquiv.apply_symm_apply]

/-- If an isomorphism `H̃⁰(V; ℤ) ≅ H̃⁰(U; ℤ)` commutes with the homomorphisms induced by the
self-maps `a` of `U` and `b` of `V`, then `a` and `b` have the same degree. -/
theorem reducedDegree_eq_of_commute (φ : reducedCohomologyZero V ≃ₗ[ℤ] reducedCohomologyZero U)
    {a : C(U, U)} {b : C(V, V)} (h : ∀ v, φ (reducedPullback b v) = reducedPullback a (φ v)) :
    reducedDegree oV oV b = reducedDegree oU oU a := by
  have h1 := h oV.generator
  rw [reducedDegree_spec oV oV, map_zsmul, oU.eq_smul_generator (φ oV.generator), map_zsmul,
    reducedDegree_spec oU oU, smul_smul, smul_smul, mul_comm] at h1
  have h2 := congrArg oU h1
  have h3 : oU oU.generator = 1 := oU.apply_symm_apply 1
  rw [map_zsmul, map_zsmul, h3, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h2
  refine mul_left_cancel₀ (fun h0 ↦ ?_) h2
  have h4 : oV.generator = 0 := φ.map_eq_zero_iff.1 (oU.map_eq_zero_iff.1 h0)
  have h5 : oV oV.generator = 1 := oV.apply_symm_apply 1
  rw [h4, map_zero] at h5
  exact zero_ne_one h5

end TopComb
