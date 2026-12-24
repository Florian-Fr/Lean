module

public import TopComb.ClassifyingSpaces.CircleActions.CohomologySpheres

/-!
# Euler classes and degrees for circle actions on cohomology spheres

Let `K` be a field, `G = S¹`, and let `X` be a `G`-space with the cohomology of `Sⁿ` whose fixed
point set `X^G` has the cohomology of `Sʳ`. If the localization theorem holds for `X^G ⊆ X`, then
the Thom class of `X` restricts to the product of the Thom class of `X^G` with a nonzero class
`e(X, X^G) ∈ H^{n-r}(BG; K)`, the Euler class. The Euler classes compare the degree of an
equivariant map with the degree of the map of fixed point sets. If there are no fixed points, the
Euler class lies in `H^{n+1}(BG; K)` and is obtained from the connecting map of the Gysin sequence.
See T. tom Dieck, *Transformation Groups*, de Gruyter 1987, III.(4.24)-(4.29).

* `TopComb.CircleEuler.SphereAction`: the hypotheses for a nonempty fixed point set;
* `TopComb.CircleEuler.SphereAction.bijective_restriction`: the case `r = n`;
* `TopComb.CircleEuler.euler`, `TopComb.CircleEuler.euler_spec`,
  `TopComb.CircleEuler.euler_ne_zero`, `TopComb.CircleEuler.degree_formula`,
  `TopComb.CircleEuler.degree_ne_zero_iff`;
* `TopComb.CircleEuler.IsSphere.freeEuler`, `TopComb.CircleEuler.IsSphere.freeEuler_spec`,
  `TopComb.CircleEuler.IsSphere.freeEuler_degree`: the case without fixed points.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti MulAction Topology Module

namespace TopComb.CircleEuler

open CircleBorel CircleNumeration
open CircleRelative (incl)

/-! ### The inclusion of the fixed point set -/

section Inclusion

variable {K : Type} [Field K] {X Y : Type} [TopologicalSpace X] [MulAction Circle X]
  [TopologicalSpace Y] [MulAction Circle Y]

/-- The inclusion of the fixed point set. -/
abbrev fixedInclusion (X : Type) [TopologicalSpace X] [MulAction Circle X] :
    EquivariantMap Circle (fixedSetSubMulAction Circle X) X :=
  Volovikov.subMulActionIncl (fixedSetSubMulAction Circle X)

/-- The map of Borel constructions induced by the inclusion of the fixed point set. -/
theorem borelInduced_fixedInclusion :
    borelInduced (fixedInclusion X) = incl (fixedSetSubMulAction Circle X) :=
  ContinuousMap.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl

omit [TopologicalSpace X] in
/-- The points of the fixed point set are fixed. -/
theorem nonempty_fixedPoints_fixedSet (h : Nonempty (fixedSetSubMulAction Circle X)) :
    (fixedPoints Circle (fixedSetSubMulAction Circle X)).Nonempty :=
  ⟨h.some, fun g ↦ fixedSet_smul X g _⟩

omit [TopologicalSpace X] in
/-- If the fixed point set is nonempty, there is a fixed point. -/
theorem nonempty_fixedPoints_of_fixedSet (h : Nonempty (fixedSetSubMulAction Circle X)) :
    (fixedPoints Circle X).Nonempty :=
  ⟨h.some, h.some.2⟩

/-- The restriction to the fixed point set is natural. -/
theorem restriction_natural (f : EquivariantMap Circle X Y) {i : ℕ} (z : ReducedBorel K Y i) :
    reducedBorelPull (fixedEquivariant f) i (reducedBorelPull (fixedInclusion Y) i z) =
      reducedBorelPull (fixedInclusion X) i (reducedBorelPull f i z) := by
  rw [← reducedBorelPull_comp, ← reducedBorelPull_comp]
  rfl

end Inclusion

variable (K : Type) [Field K]

/-- **The hypotheses for the Euler class** `e(X, X^G)`, `G = S¹`: the space `X` has the cohomology
of `Sⁿ`, the fixed point set has the cohomology of `Sʳ`, and the localization theorem holds for the
fixed point set. -/
structure SphereAction (X : Type) [TopologicalSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X] (n r : ℕ) : Prop where
  /-- The space is a cohomology sphere of dimension `n`. -/
  sphere : IsSphere K X n
  /-- The fixed point set is a cohomology sphere of dimension `r`. -/
  fixed : IsSphere K (fixedSetSubMulAction Circle X) r
  /-- The restriction to the fixed point set is an isomorphism after inverting `t`. -/
  localIso : IsCircleLocalIso K (fixedSetSubMulAction Circle X)

namespace SphereAction

variable {K} {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  {n r : ℕ} (h : SphereAction K X n r)

include h

/-- There is a fixed point. -/
theorem nonempty : (fixedPoints Circle X).Nonempty :=
  nonempty_fixedPoints_of_fixedSet h.fixed.nonempty

/-- The fixed point set has a fixed point. -/
theorem nonempty_fixed : (fixedPoints Circle (fixedSetSubMulAction Circle X)).Nonempty :=
  nonempty_fixedPoints_fixedSet h.fixed.nonempty

/-- The restriction `H^*_G(X; K) → H^*_G(X^G; K)` is injective. -/
theorem injective_borelPull (i : ℕ) :
    Function.Injective (borelPull (K := K) (fixedInclusion X) i) := by
  obtain ⟨k, hk, -⟩ := h.localIso
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦
    h.sphere.eq_zero_of_pow_mul h.nonempty k x (hk _ ?_)
  rw [borelPull, borelInduced_fixedInclusion] at hx
  exact (cohomologyRingMap_of _ i x).trans ((congrArg _ hx).trans (map_zero _))

/-- The restriction to the fixed point set is injective on reduced Borel cohomology. -/
theorem injective_reducedBorelPull (i : ℕ) :
    Function.Injective (reducedBorelPull (K := K) (fixedInclusion X) i) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
  exact (Submodule.Quotient.mk_eq_zero _).2
    ⟨w, h.injective_borelPull i ((borelPull_basePull (fixedInclusion X) w).trans hw)⟩

/-- The dimension of the fixed point set is at most the dimension of the sphere. -/
theorem le : r ≤ n := by
  by_contra! hr
  have := h.fixed.subsingleton_reducedBorel hr
  have := (h.injective_reducedBorelPull n).subsingleton
  have := (h.sphere.thom h.nonempty).injective.subsingleton
  have e := h.sphere.finrank_reduced
  rw [finrank_zero_of_subsingleton] at e
  exact zero_ne_one e

end SphereAction

/-- **The case of equal dimensions.** If `X` and `X^G` are cohomology spheres of the same dimension,
then the restriction `H^i(X; K) → H^i(X^G; K)` is an isomorphism for every `i`. -/
theorem SphereAction.bijective_restriction {K : Type} [Field K] {X : Type} [TopologicalSpace X]
    [MulAction Circle X] [ContinuousSMul Circle X] {n : ℕ} (h : SphereAction K X n n) (i : ℕ) :
    Function.Bijective (ordinaryPull (K := K) (fixedInclusion X) i) := by
  have hr : Function.Bijective (reducedPull (K := K) (fixedInclusion X) i) := by
    by_cases hi : i = n
    · subst hi
      have := h.sphere.finiteDimensional i
      have := h.fixed.finiteDimensional i
      have hinj : Function.Injective (reducedPull (K := K) (fixedInclusion X) i) := by
        intro x y hxy
        apply (h.sphere.thom h.nonempty).injective
        apply h.injective_reducedBorelPull i
        apply h.fixed.injective_reducedFiber_top
        rw [reducedFiber_natural, reducedFiber_natural, h.sphere.reducedFiber_thom,
          h.sphere.reducedFiber_thom, hxy]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (h.sphere.finrank_reduced.trans h.fixed.finrank_reduced.symm)).1 hinj⟩
    · have := h.sphere.subsingleton_reduced hi
      have := h.fixed.subsingleton_reduced hi
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  have hc : ∀ y ∈ constants K (fixedSetSubMulAction Circle X) i,
      ∃ x ∈ constants K X i, ordinaryPull (fixedInclusion X) i x = y := by
    intro y hy
    by_cases hi : i = 0
    · subst hi
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
      exact ⟨a • cohomologyOne, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
        by rw [map_smul, cohomologyMap_one]⟩
    · exact ⟨0, zero_mem _, by rw [map_zero, (mem_constants_iff hi).1 hy]⟩
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    have hx' : x ∈ constants K X i := by
      refine (Submodule.Quotient.mk_eq_zero _).1 (hr.1 ?_)
      rw [map_zero]
      exact (congrArg (Submodule.mkQ _) hx).trans (map_zero _)
    by_cases hi : i = 0
    · subst hi
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx'
      rw [map_smul, cohomologyMap_one] at hx
      rw [(smul_eq_zero.1 hx).resolve_right h.fixed.one_ne_zero, zero_smul]
    · exact (mem_constants_iff hi).1 hx'
  · intro y
    obtain ⟨x, hx⟩ := hr.2 (Submodule.Quotient.mk y)
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨z, -, hz⟩ := hc _ ((Submodule.Quotient.eq _).1 hx.symm)
    exact ⟨x + z, by rw [map_add, hz]; abel⟩

/-! ### The Euler class -/

section Euler

variable {K} {X Y : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [TopologicalSpace Y] [MulAction Circle Y] [ContinuousSMul Circle Y] {n r : ℕ}

/-- The Thom class of the fixed point set for a nonzero reduced class is nonzero. -/
theorem SphereAction.thom_fixed_ne_zero (h : SphereAction K X n r)
    {u : Reduced K (fixedSetSubMulAction Circle X) r} (hu : u ≠ 0) :
    h.fixed.thom h.nonempty_fixed u ≠ 0 :=
  fun he ↦ hu ((h.fixed.thom h.nonempty_fixed).map_eq_zero_iff.1 he)

/-- **The Euler class** `e(X, X^G) ∈ H^{n-r}(BG; K)`, `G = S¹`, of a cohomology sphere relative to
its fixed point set, with respect to a class `x` of `X` and a nonzero class `u` of `X^G`. -/
def euler (h : SphereAction K X n r) (x : Reduced K X n)
    {u : Reduced K (fixedSetSubMulAction Circle X) r} (hu : u ≠ 0) : BaseGroup K (n - r) :=
  ((h.fixed.bijective_baseAction h.nonempty_fixed (h.thom_fixed_ne_zero hu)
    (Nat.sub_add_cancel h.le)).2 (reducedBorelPull (fixedInclusion X) n
      (h.sphere.thom h.nonempty x))).choose

variable (hX : SphereAction K X n r) (hY : SphereAction K Y n r)

/-- **The defining property of the Euler class**: the Thom class of `X` restricts to the product of
the Euler class with the Thom class of `X^G`. -/
theorem euler_spec (x : Reduced K X n)
    {u : Reduced K (fixedSetSubMulAction Circle X) r} (hu : u ≠ 0) :
    reducedBorelPull (fixedInclusion X) n (hX.sphere.thom hX.nonempty x) =
      baseAction (Nat.sub_add_cancel hX.le) (euler hX x hu)
        (hX.fixed.thom hX.nonempty_fixed u) :=
  ((hX.fixed.bijective_baseAction hX.nonempty_fixed (hX.thom_fixed_ne_zero hu)
    (Nat.sub_add_cancel hX.le)).2 _).choose_spec.symm

/-- The Euler class is determined by its defining property. -/
theorem eq_euler (x : Reduced K X n) {u : Reduced K (fixedSetSubMulAction Circle X) r}
    (hu : u ≠ 0) {e : BaseGroup K (n - r)}
    (he : reducedBorelPull (fixedInclusion X) n (hX.sphere.thom hX.nonempty x) =
      baseAction (Nat.sub_add_cancel hX.le) e (hX.fixed.thom hX.nonempty_fixed u)) :
    e = euler hX x hu :=
  (hX.fixed.bijective_baseAction hX.nonempty_fixed (hX.thom_fixed_ne_zero hu)
    (Nat.sub_add_cancel hX.le)).1 (he.symm.trans (euler_spec hX x hu))

/-- **The Euler class is not zero.** -/
theorem euler_ne_zero {x : Reduced K X n} (hx : x ≠ 0)
    {u : Reduced K (fixedSetSubMulAction Circle X) r} (hu : u ≠ 0) : euler hX x hu ≠ 0 := by
  intro he
  have h := euler_spec hX x hu
  rw [he, map_zero, LinearMap.zero_apply] at h
  exact hx ((hX.sphere.thom hX.nonempty).map_eq_zero_iff.1
    (hX.injective_reducedBorelPull n (h.trans (map_zero _).symm)))

include hX in
/-- The dimensions of `X` and of `X^G` have the same parity. -/
theorem SphereAction.even_sub : Even (n - r) := by
  by_contra hodd
  have := subsingleton_cohomology_circle_of_odd K (Nat.not_even_iff_odd.1 hodd)
  obtain ⟨x, hx⟩ := hX.sphere.exists_ne_zero
  obtain ⟨u, hu⟩ := hX.fixed.exists_ne_zero
  exact euler_ne_zero hX hx hu (Subsingleton.elim (α := BaseGroup K (n - r)) _ _)

variable {x : Reduced K X n} (hx : x ≠ 0) {y : Reduced K Y n}
  {u : Reduced K (fixedSetSubMulAction Circle X) r} (hu : u ≠ 0)
  {v : Reduced K (fixedSetSubMulAction Circle Y) r} (hv : v ≠ 0) (f : EquivariantMap Circle X Y)

/-- **The degree formula**: `d(f^G) e(Y, Y^G) = d(f) e(X, X^G)`. -/
theorem degree_formula :
    hX.fixed.degree hu v (fixedEquivariant f) • euler hY y hv =
      hX.sphere.degree hx y f • euler hX x hu := by
  have e := restriction_natural f (hY.sphere.thom hY.nonempty y)
  rw [euler_spec hY y hv, baseAction_natural, hX.sphere.thom_natural hX.nonempty,
    hX.fixed.thom_natural hX.nonempty_fixed, hX.sphere.degree_spec hx,
    hX.fixed.degree_spec hu, map_smul, map_smul, map_smul, map_smul, euler_spec hX x hu] at e
  apply (hX.fixed.bijective_baseAction hX.nonempty_fixed (hX.thom_fixed_ne_zero hu)
    (Nat.sub_add_cancel hX.le)).1
  change baseAction _ (_ • _) _ = baseAction _ (_ • _) _
  rw [map_smul, map_smul]
  exact e

include hY hv in
/-- **Nonzero degrees**: the degree of `f` is nonzero if and only if the degree of the map `f^G` of
fixed point sets is nonzero. -/
theorem degree_ne_zero_iff (hy : y ≠ 0) :
    hX.fixed.degree hu v (fixedEquivariant f) ≠ 0 ↔ hX.sphere.degree hx y f ≠ 0 := by
  have e := degree_formula hX hY hx (y := y) hu hv f
  constructor
  · intro hd h
    rw [h, zero_smul] at e
    exact smul_ne_zero hd (euler_ne_zero hY hy hv) e
  · intro hd h
    rw [h, zero_smul] at e
    exact smul_ne_zero hd (euler_ne_zero hX hx hu) e.symm

end Euler

/-! ### Actions without fixed points -/

section Free

variable {K} {X Y : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [TopologicalSpace Y] [MulAction Circle Y] [ContinuousSMul Circle Y] {n : ℕ}

variable (K) in
/-- For a space of finite subgroup type some power of `t` is zero, in characteristic zero. -/
theorem exists_baseClass_pow_eq_zero [CharZero K] (hX : IsFiniteSubgroupType X) :
    ∃ k, baseClass K X ^ k = 0 := by
  obtain ⟨k, hk⟩ := exists_baseChernPow_eq_zero K hX
  exact ⟨k, by rw [← cohomologyOf_baseChernPow, hk, map_zero]⟩

omit [ContinuousSMul Circle X] [ContinuousSMul Circle Y] in
/-- If a power of `t` vanishes for `Y`, then it vanishes for every `X` with an equivariant map to
`Y`. -/
theorem baseClass_pow_eq_zero_of_map (f : EquivariantMap Circle X Y) {k : ℕ}
    (hY : baseClass K Y ^ k = 0) : baseClass K X ^ k = 0 := by
  rw [← cohomologyRingMap_borelInduced_baseClass K f, ← map_pow, hY, map_zero]

namespace IsSphere

variable (h : IsSphere K X n) (ht : ∃ k, baseClass K X ^ k = 0)

include h ht

/-- If a power of `t` is zero, the Borel cohomology of a cohomology sphere of dimension `n` vanishes
in all degrees at least `n`. -/
theorem subsingleton_borelGroup {i : ℕ} (hi : n ≤ i) : Subsingleton (BorelGroup K X i) := by
  obtain ⟨k, hk⟩ := ht
  have key : ∀ (k i : ℕ), n ≤ i → ∀ x : BorelGroup K X i,
      baseClass K X ^ k * cohomologyOf i x = 0 → x = 0 := by
    intro k
    induction k with
    | zero =>
      intro i _ x hx
      rw [pow_zero, one_mul] at hx
      exact injective_cohomologyOf K _ i (hx.trans (map_zero _).symm)
    | succ k ih =>
      intro i hi x hx
      refine (injective_iff_map_eq_zero _).1 (CircleEuler.injective_chernCup
        (h.subsingleton_above (by omega))) x (ih (i + 2) (by omega) _ ?_)
      rw [cohomologyOf_chernCup, ← mul_assoc, ← pow_succ, hx]
  exact subsingleton_of_forall_eq 0 fun x ↦ key k i hi x (by rw [hk, zero_mul])

/-- If a power of `t` is zero, the dimension of the sphere is positive. -/
theorem ne_zero : n ≠ 0 := by
  rintro rfl
  have := h.subsingleton_borelGroup ht le_rfl
  have := (surjective_toFiber_zero K X).subsingleton
  exact h.one_ne_zero (Subsingleton.elim _ _)

/-- The connecting map of the Gysin sequence is bijective in the dimension of the sphere. -/
theorem bijective_gysinDelta (p : ℕ) (hp : n + 1 = p + 2) :
    Function.Bijective (gysinDelta K X n p hp) := by
  obtain rfl : n = p + 1 := by omega
  have := h.subsingleton_borelGroup ht (le_refl (p + 1))
  have := h.subsingleton_borelGroup ht (show p + 1 ≤ p + 2 by omega)
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy ↦ ?_, fun x ↦
    (exact_gysinDelta_chernCup K X p x).1 (Subsingleton.elim _ _)⟩
  obtain ⟨x, rfl⟩ := (exact_toFiber_gysinDelta K X (p + 1) p hp y).1 hy
  rw [Subsingleton.elim x 0, map_zero]

/-- The Borel cohomology just below the dimension of the sphere has dimension one. -/
theorem finrank_borelGroup (p : ℕ) (hp : n + 1 = p + 2) : finrank K (BorelGroup K X p) = 1 := by
  rw [← (LinearEquiv.ofBijective _ (h.bijective_gysinDelta ht p hp)).finrank_eq]
  exact h.2.1 (by omega)

/-- **The dimension of a cohomology sphere without fixed points is odd.** -/
theorem odd : Odd n := by
  have hn := h.ne_zero ht
  by_contra he
  have hp : Odd (n - 1) := by
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.1 he
    exact ⟨k - 1, by omega⟩
  have := subsingleton_cohomology_circle_of_odd K hp
  have := (h.surjective_basePull (show n - 1 < n by omega)).subsingleton
  have e := h.finrank_borelGroup ht (n - 1) (by omega)
  rw [finrank_zero_of_subsingleton] at e
  exact zero_ne_one e

/-- Just below the dimension of the sphere the pullback from `BG` is bijective. -/
theorem bijective_basePull (p : ℕ) (hp : n + 1 = p + 2) :
    Function.Bijective (basePull K X p) := by
  obtain ⟨k, hk⟩ := h.odd ht
  obtain rfl : p = 2 * k := by omega
  let a : K ≃ₗ[K] BaseGroup K (2 * k) := LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton K _ (circleChernPow K k)) (bijective_smul_circleChernPow K k)
  have ha : finrank K (BaseGroup K (2 * k)) = 1 := a.finrank_eq.symm.trans (finrank_self K)
  have : FiniteDimensional K (BaseGroup K (2 * k)) := a.finiteDimensional
  have : FiniteDimensional K (BorelGroup K X (2 * k)) :=
    Module.finite_of_finrank_pos (by rw [h.finrank_borelGroup ht _ hp]; exact one_pos)
  have hs := h.surjective_basePull (show 2 * k < n by omega)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (ha.trans (h.finrank_borelGroup ht _ hp).symm)).2 hs, hs⟩

/-- The degree of the Gysin image: `n + 1 = (n - 1) + 2`. -/
theorem succ_eq : n + 1 = n - 1 + 2 := by
  have := h.ne_zero ht
  omega

omit h ht in
/-- Multiplication by `c ∈ H²(BG; K)` with free choice of the target degree. -/
theorem bijective_cupRight_circleChern (p m : ℕ) (hm : p + 2 = m) : Function.Bijective
    (cupRight (ModuleCat.of K K) (circleChern K) p m hm : BaseGroup K p →ₗ[K] BaseGroup K m) := by
  subst hm
  exact bijective_baseChernCup K p

omit h ht in
/-- **The Euler class of a cohomology sphere without fixed points.** Let `ψ` be the connecting map
of the Gysin sequence of `X → X_G`. For a class `x ∈ H^n(X; K)` the class `ψ(x) ∈ H^{n-1}_G(X; K)`
is the pullback of a unique class `w ∈ H^{n-1}(BG; K)`, and the Euler class of `x` is the product
`c · w ∈ H^{n+1}(BG; K)`. -/
def freeEuler (h : IsSphere K X n) (ht : ∃ k, baseClass K X ^ k = 0) :
    Reduced K X n ≃ₗ[K] BaseGroup K (n + 1) :=
  (Submodule.quotEquivOfEqBot _ ((Submodule.eq_bot_iff _).2 fun _ hx ↦
    (mem_constants_iff (h.ne_zero ht)).1 hx)).trans
  ((LinearEquiv.ofBijective _ (h.bijective_gysinDelta ht (n - 1) (h.succ_eq ht))).trans
    ((LinearEquiv.ofBijective _ (h.bijective_basePull ht (n - 1) (h.succ_eq ht))).symm.trans
      (LinearEquiv.ofBijective _ (bijective_cupRight_circleChern (n - 1) (n + 1)
        (h.succ_eq ht).symm))))

/-- The defining property of the Euler class: if `ψ(x)` is the pullback of `w`, then the Euler class
of `x` is `c · w`. -/
theorem freeEuler_spec {x : OrdinaryGroup K X n} {w : BaseGroup K (n - 1)}
    (hw : basePull K X (n - 1) w = gysinDelta K X n (n - 1) (h.succ_eq ht) x) :
    h.freeEuler ht (Submodule.Quotient.mk x) =
      cupRight (ModuleCat.of K K) (circleChern K) (n - 1) (n + 1) (h.succ_eq ht).symm w := by
  refine congrArg (cupRight (ModuleCat.of K K) (circleChern K) (n - 1) (n + 1)
    (h.succ_eq ht).symm) ?_
  exact (LinearEquiv.symm_apply_eq _).2 hw.symm

/-- The Euler class vanishes upon pullback to the Borel construction. -/
theorem basePull_freeEuler (x : Reduced K X n) :
    basePull K X (n + 1) (h.freeEuler ht x) = 0 := by
  have := h.subsingleton_borelGroup ht n.le_succ
  exact Subsingleton.elim _ _

/-- **The Euler class of an action without fixed points is not zero.** -/
theorem freeEuler_ne_zero {x : Reduced K X n} (hx : x ≠ 0) : h.freeEuler ht x ≠ 0 :=
  fun he ↦ hx ((h.freeEuler ht).map_eq_zero_iff.1 he)

/-- **Naturality of the Euler class** of actions without fixed points. -/
theorem freeEuler_natural (h' : IsSphere K Y n) (ht' : ∃ k, baseClass K Y ^ k = 0)
    (f : EquivariantMap Circle X Y) (y : Reduced K Y n) :
    h.freeEuler ht (reducedPull f n y) = h'.freeEuler ht' y := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨w, hw⟩ := (h'.bijective_basePull ht' (n - 1) (h'.succ_eq ht')).2
    (gysinDelta K Y n (n - 1) (h'.succ_eq ht') y)
  refine Eq.trans ?_ (h'.freeEuler_spec ht' hw).symm
  refine h.freeEuler_spec ht ?_
  rw [gysinDelta_natural, ← hw, borelPull_basePull]

/-- **The degree formula without fixed points**: `e(Y) = d(f) e(X)`. -/
theorem freeEuler_degree (h' : IsSphere K Y n) (ht' : ∃ k, baseClass K Y ^ k = 0)
    {x : Reduced K X n} (hx : x ≠ 0) (y : Reduced K Y n) (f : EquivariantMap Circle X Y) :
    h'.freeEuler ht' y = h.degree hx y f • h.freeEuler ht x := by
  rw [← h.freeEuler_natural ht h' ht' f y, h.degree_spec hx, map_smul]

omit ht in
/-- **An equivariant map to a cohomology sphere without fixed points has nonzero degree.** -/
theorem degree_ne_zero (h' : IsSphere K Y n) (ht' : ∃ k, baseClass K Y ^ k = 0)
    {x : Reduced K X n} (hx : x ≠ 0) {y : Reduced K Y n} (hy : y ≠ 0)
    (f : EquivariantMap Circle X Y) : h.degree hx y f ≠ 0 := by
  have ht : ∃ k, baseClass K X ^ k = 0 :=
    ht'.imp fun _ hk ↦ baseClass_pow_eq_zero_of_map f hk
  intro hd
  have e := h.freeEuler_degree ht h' ht' hx y f
  rw [hd, zero_smul] at e
  exact h'.freeEuler_ne_zero ht' hy e

end IsSphere

end Free

end TopComb.CircleEuler
