module

public import TopComb.ClassifyingSpaces.Circle.CircleGysin
public import TopComb.ClassifyingSpaces.Circle.CohomologyRing
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Circle bundles with polynomial cohomology

Let `P` be a circle space with a numeration, `Y = P/S¹`, and `r : Y → X` a map such that the
composition `P → Y → X` is an isomorphism in cohomology. Then the Gysin sequence of `P → Y` splits,

`Hᵖ⁺²(Y; M) = r^* Hᵖ⁺²(X; M) ⊕ Hᵖ(Y; M) ⌣ e`,

with an Euler class `e` of the line bundle of `P`, and the cohomology ring of `Y` is the
polynomial ring `H^*(X; K)[e]`. For `X` a point this is the argument for `H^*(BS¹; ℤ) = ℤ[c]` of
T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.2, p. 184.

* `TopComb.CircleNumeration.IsLineEulerClass.bijective_split`,
  `TopComb.CircleNumeration.IsLineEulerClass.bijective_low`: the splitting, all coefficients;
* `TopComb.CircleNumeration.IsLineEulerClass.polynomialEquiv`: the isomorphism of `K`-algebras
  `H^*(X; K)[T] ≃ H^*(Y; K)`, `T ↦ e`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology MulAction TauCeti Module DirectSum

namespace TopComb

section Algebra

variable {K : Type} [CommRing K] {X Y : TopCat.{0}} (r : Y ⟶ X) (e : CohomologyGroup K Y 2)

/-- The component of a product with a class of degree two, in degrees at least two. -/
theorem mul_cohomologyOf_two_apply (y : CohomologyRing K Y) (n : ℕ) :
    (y * cohomologyOf 2 e) (n + 2) = cohomologyCup rfl (y n) e := by
  induction y using DirectSum.induction_on with
  | zero => rw [zero_mul, DirectSum.zero_apply, DirectSum.zero_apply, map_zero,
      LinearMap.zero_apply]
  | of p a =>
    change (cohomologyOf p a * cohomologyOf 2 e) (n + 2) = _
    rw [cohomologyOf_mul rfl]
    by_cases h : p = n
    · subst h
      refine (DirectSum.of_eq_same _ _).trans ?_
      rw [DirectSum.of_eq_same]
    · refine (DirectSum.of_eq_of_ne _ _ _ (by omega)).trans ?_
      rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero, LinearMap.zero_apply]
  | add x y hx hy =>
    rw [add_mul, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add, LinearMap.add_apply]

/-- The component of a product with a class of degree two vanishes in degrees below two. -/
theorem mul_cohomologyOf_two_apply_of_lt (y : CohomologyRing K Y) {n : ℕ} (hn : n < 2) :
    (y * cohomologyOf 2 e) n = 0 := by
  induction y using DirectSum.induction_on with
  | zero => rw [zero_mul, DirectSum.zero_apply]
  | of p a =>
    change (cohomologyOf p a * cohomologyOf 2 e) n = _
    rw [cohomologyOf_mul rfl]
    exact DirectSum.of_eq_of_ne _ _ _ (by omega)
  | add x y hx hy => rw [add_mul, DirectSum.add_apply, hx, hy, add_zero]

/-- The ring map `H^*(X; K)[T] → H^*(Y; K)`, `T ↦ e`, of a map `r : Y → X` and a class `e` of degree
two. -/
def polynomialMap : Polynomial (CohomologyRing K X) →ₐ[K] CohomologyRing K Y where
  toRingHom := Polynomial.eval₂RingHom' (cohomologyRingMap r).toRingHom (cohomologyOf 2 e)
    fun _ ↦ commute_of_even even_two e _
  commutes' k := by
    refine (Polynomial.eval₂_C _ _).trans ?_
    exact (cohomologyRingMap r).commutes k

/-- On coefficients the map is the pullback along `r`. -/
@[simp] theorem polynomialMap_C (x : CohomologyRing K X) :
    polynomialMap r e (Polynomial.C x) = cohomologyRingMap r x :=
  Polynomial.eval₂_C _ _

/-- The map sends the variable to `e`. -/
@[simp] theorem polynomialMap_X : polynomialMap r e Polynomial.X = cohomologyOf 2 e :=
  Polynomial.eval₂_X _ _

variable {r e} (hlow : ∀ n < 2, Function.Bijective (cohomologyMap (K := K) r n))
  (hsplit : ∀ p, Function.Bijective
    fun z : CohomologyGroup K X (p + 2) × CohomologyGroup K Y p ↦
      cohomologyMap r (p + 2) z.1 + cohomologyCup rfl z.2 e)

include hlow hsplit

private theorem range_of (n : ℕ) (b : CohomologyGroup K Y n) :
    cohomologyOf n b ∈ (polynomialMap r e).range := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n 2 with hn | hn
    · obtain ⟨a, rfl⟩ := (hlow n hn).2 b
      exact ⟨Polynomial.C (cohomologyOf n a), (polynomialMap_C r e _).trans
        (cohomologyRingMap_of r n a)⟩
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hn
      obtain ⟨⟨a, b'⟩, rfl⟩ := (hsplit p).2 b
      obtain ⟨f, hf⟩ := ih p (by omega) b'
      refine ⟨Polynomial.C (cohomologyOf (p + 2) a) + f * Polynomial.X, ?_⟩
      have hf' : polynomialMap r e f = cohomologyOf p b' := hf
      change polynomialMap r e _ = _
      rw [map_add, map_mul, polynomialMap_C, polynomialMap_X, hf', cohomologyRingMap_of,
        cohomologyOf_mul rfl, map_add]

private theorem eq_zero_of_add_mul {x : CohomologyRing K X} {y : CohomologyRing K Y}
    (h : cohomologyRingMap r x + y * cohomologyOf 2 e = 0) : x = 0 ∧ y = 0 := by
  have h' (n : ℕ) : cohomologyMap r n (x n) + (y * cohomologyOf 2 e) n = 0 := by
    have := congrArg (fun z : CohomologyRing K Y ↦ z n) h
    simp only [DirectSum.add_apply, cohomologyRingMap_apply, DirectSum.zero_apply] at this
    exact this
  have key (p : ℕ) : x (p + 2) = 0 ∧ y p = 0 := by
    have h₁ := h' (p + 2)
    rw [mul_cohomologyOf_two_apply] at h₁
    have h₂ : (x (p + 2), y p) = 0 := (hsplit p).1 (h₁.trans (by
      simp only [Prod.fst_zero, Prod.snd_zero, map_zero, LinearMap.zero_apply, add_zero]))
    exact Prod.ext_iff.1 h₂
  refine ⟨DFinsupp.ext fun n ↦ ?_, DFinsupp.ext fun p ↦ (key p).2⟩
  rcases lt_or_ge n 2 with hn | hn
  · have h₁ := h' n
    rw [mul_cohomologyOf_two_apply_of_lt e y hn, add_zero] at h₁
    exact (hlow n hn).1 (h₁.trans (map_zero _).symm)
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (key p).1

/-- **A polynomial cohomology ring.** Suppose that `r^* : Hⁿ(X; K) → Hⁿ(Y; K)` is bijective for
`n < 2`, and that every class of `Hᵖ⁺²(Y; K)` is `r^*a + b ⌣ e` for unique `a ∈ Hᵖ⁺²(X; K)` and
`b ∈ Hᵖ(Y; K)`. Then `H^*(X; K)[T] → H^*(Y; K)`, `T ↦ e`, is bijective. -/
theorem bijective_polynomialMap : Function.Bijective (polynomialMap r e) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
    induction hd : f.natDegree using Nat.strong_induction_on generalizing f with
    | _ d ih =>
      have h₁ := hf
      rw [← f.divX_mul_X_add, map_add, map_mul, polynomialMap_C, polynomialMap_X, add_comm] at h₁
      obtain ⟨h₂, h₃⟩ := eq_zero_of_add_mul hlow hsplit h₁
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h₂, map_zero]
      · have h₄ := ih f.divX.natDegree (by
          rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega) _ h₃ rfl
        rw [← f.divX_mul_X_add, h₂, h₄, map_zero, zero_mul, add_zero]
  · intro y
    change y ∈ (polynomialMap r e).range
    induction y using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of n b => exact range_of hlow hsplit n b
    | add x y hx hy => exact add_mem hx hy

end Algebra

/-- For coefficients in the ring, the product with an Euler class is the cup product. -/
theorem cupRight_eq_cohomologyCup {K : Type} [CommRing K] {Y : Type} [TopologicalSpace Y]
    {r p m : ℕ} (h : p + r = m) (a : CohomologyGroup K (TopCat.of Y) p)
    (e : CohomologyGroup K (TopCat.of Y) r) :
    cupRight (ModuleCat.of K K) e p m h a = cohomologyCup h a e :=
  congrArg (fun μ ↦ (TopCat.of Y).singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv μ p r m h a e)
    unitors_equal.symm

namespace CircleNumeration.IsLineEulerClass

open CircleNumeration

variable {K : Type} [CommRing K]

/-- The pullback along `P → P/S¹ → X` is the composition of the pullbacks. -/
private theorem pull_comp {P X : Type} [TopologicalSpace P] [MulAction Circle P]
    [TopologicalSpace X] (r : C(orbitRel.Quotient Circle P, X)) (M : ModuleCat.{0} K) (n : ℕ)
    (a : (TopCat.of X).singularCohomology (ModuleCat.of K K) K M n) :
    TopCat.singularCohomologyMap (TopCat.ofHom (r.comp
      ⟨proj (P := P), continuous_quotient_mk'⟩)) n a =
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨proj (P := P), continuous_quotient_mk'⟩) n
        (TopCat.singularCohomologyMap (TopCat.ofHom r) n a) :=
  ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp
    (TopCat.ofHom ⟨proj (P := P), continuous_quotient_mk'⟩) (TopCat.ofHom r) n) a


variable {P : Type} [TopologicalSpace P] [MulAction Circle P] [ContinuousSMul Circle P]
  {N : CircleNumeration P}
  {e : (TopCat.of (orbitRel.Quotient Circle P)).singularCohomology
    (ModuleCat.of K K) K (ModuleCat.of K K) 2} (he : N.IsLineEulerClass 1 e)
  {X : Type} [TopologicalSpace X] (r : C(orbitRel.Quotient Circle P, X)) (M : ModuleCat.{0} K)
  (hr : ∀ n, Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
    (M := M) (TopCat.ofHom (r.comp ⟨proj (P := P), continuous_quotient_mk'⟩)) n))

include he hr

/-- **The splitting of the Gysin sequence in low degrees.** If `P → P/S¹ → X` is an isomorphism in
cohomology, then `Hⁿ(X; M) → Hⁿ(P/S¹; M)` is bijective for `n < 2`. -/
theorem bijective_low {n : ℕ} (hn : n < 2) :
    Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := M) (TopCat.ofHom r) n) := by
  have hinj := (he.exists_gysin M).2 n hn
  constructor
  · intro a b hab
    apply (hr n).1
    rw [pull_comp r M, pull_comp r M, hab]
  · intro b
    obtain ⟨a, ha⟩ := (hr n).2
      (TopCat.singularCohomologyMap (TopCat.ofHom ⟨proj (P := P), continuous_quotient_mk'⟩) n b)
    exact ⟨a, hinj ((pull_comp r M n a).symm.trans ha)⟩

/-- **The splitting of the Gysin sequence.** If `P → P/S¹ → X` is an isomorphism in cohomology, then
every class of `Hᵖ⁺²(P/S¹; M)` is `r^*a + b ⌣ e` for unique classes `a ∈ Hᵖ⁺²(X; M)` and
`b ∈ Hᵖ(P/S¹; M)`. -/
theorem bijective_split (p : ℕ) :
    Function.Bijective fun z : (TopCat.of X).singularCohomology (ModuleCat.of K K) K M (p + 2) ×
        (TopCat.of (orbitRel.Quotient Circle P)).singularCohomology (ModuleCat.of K K) K M p ↦
      TopCat.singularCohomologyMap (TopCat.ofHom r) (p + 2) z.1 +
        cupRight M e p (p + 2) rfl z.2 := by
  obtain ⟨⟨ψ, h₁, h₂, h₃⟩, -⟩ := he.exists_gysin M
  let q (n : ℕ) := (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
    (TopCat.ofHom ⟨proj (P := P), continuous_quotient_mk'⟩) n).hom
  have hq (n : ℕ) (a) : q n (TopCat.singularCohomologyMap (TopCat.ofHom r) n a) =
      TopCat.singularCohomologyMap
        (TopCat.ofHom (r.comp ⟨proj (P := P), continuous_quotient_mk'⟩)) n a :=
    (pull_comp r M n a).symm
  have hψ (y) : ψ (p + 1) p rfl y = 0 := by
    obtain ⟨a, rfl⟩ := (hr (p + 1)).2 y
    rw [pull_comp r M]
    exact (h₂ (p + 1) p rfl _).2 ⟨_, rfl⟩
  have hinj : ∀ b, cupRight M e p (p + 2) rfl b = 0 → b = 0 := fun b hb ↦ by
    obtain ⟨y, rfl⟩ := (h₃ (p + 1) p rfl b).1 hb
    exact hψ y
  have hzero (b) : q (p + 2) (cupRight M e p (p + 2) rfl b) = 0 := (h₁ p (p + 2) rfl _).2 ⟨b, rfl⟩
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ hab
    have hab' : TopCat.singularCohomologyMap (TopCat.ofHom r) (p + 2) a +
        cupRight M e p (p + 2) rfl b = TopCat.singularCohomologyMap (TopCat.ofHom r) (p + 2) a' +
          cupRight M e p (p + 2) rfl b' := hab
    have ha : a = a' := (hr (p + 2)).1 (by
      have := congrArg (q (p + 2)) hab'
      rwa [map_add, map_add, hzero, hzero, add_zero, add_zero, hq, hq] at this)
    subst ha
    refine Prod.ext rfl (sub_eq_zero.1 (hinj _ ?_))
    rw [map_sub, sub_eq_zero]
    exact add_left_cancel hab'
  · intro y
    obtain ⟨a, ha⟩ := (hr (p + 2)).2 (q (p + 2) y)
    obtain ⟨b, hb⟩ := (h₁ p (p + 2) rfl
      (y - TopCat.singularCohomologyMap (TopCat.ofHom r) (p + 2) a)).1 (by
        change q (p + 2) _ = 0
        rw [map_sub, hq, ha, sub_self])
    exact ⟨(a, b), (congrArg _ hb).trans (add_sub_cancel _ _)⟩

omit hr in
/-- **The cohomology ring of a circle quotient over `X`.** Let `r : P/S¹ → X` be a map such that
`P → P/S¹ → X` is an isomorphism in cohomology with coefficients `K`. Then `H^*(P/S¹; K)` is the
polynomial ring `H^*(X; K)[e]` on an Euler class `e` of the line bundle of `P`. -/
def polynomialEquiv
    (hr : ∀ n, Function.Bijective (cohomologyMap (K := K)
      (TopCat.ofHom (r.comp ⟨proj (P := P), continuous_quotient_mk'⟩)) n)) :
    Polynomial (CohomologyRing K (TopCat.of X)) ≃ₐ[K]
      CohomologyRing K (TopCat.of (orbitRel.Quotient Circle P)) :=
  AlgEquiv.ofBijective (polynomialMap (TopCat.ofHom r) e)
    (bijective_polynomialMap (fun _ hn ↦ he.bijective_low r (ModuleCat.of K K) hr hn)
      fun p ↦ by
        convert he.bijective_split r (ModuleCat.of K K) hr p using 2
        exact congrArg (_ + ·) (cupRight_eq_cohomologyCup _ _ _).symm)

omit hr in
/-- The values of the isomorphism. -/
@[simp] theorem polynomialEquiv_apply (hr) (f : Polynomial (CohomologyRing K (TopCat.of X))) :
    he.polynomialEquiv r hr f = polynomialMap (TopCat.ofHom r) e f := rfl

end CircleNumeration.IsLineEulerClass

end TopComb
