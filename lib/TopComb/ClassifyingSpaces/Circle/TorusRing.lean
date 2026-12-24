module

public import TopComb.ClassifyingSpaces.Circle.ProductCircle
public import TopComb.ClassifyingSpaces.Circle.TorusModel
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The cohomology ring of the classifying space of a torus

For the torus `Tⁿ = (S¹)ⁿ` and every commutative ring `K` the cohomology ring of `BTⁿ` is the
polynomial ring `K[t₁, …, tₙ]`, where `tᵢ = (B prᵢ)^* c ∈ H²(BTⁿ; K)` is the pullback of the
generator `c ∈ H²(BS¹; K)` along the projection to the `i`-th factor (T. tom Dieck, *Transformation
Groups*, de Gruyter 1987, III.(2.2), p. 185, for `K = ℤ`).

* `TopComb.exists_circlePowerRingEquiv`: the statement for the power `(BS¹)ⁿ`;
* `TopComb.torusRingEquiv`: `K[t₁, …, tₙ] ≃ H^*(BTⁿ; K)`, for Milnor's model of `BTⁿ`;
* `TopComb.bijective_torusHomogeneous`, `TopComb.subsingleton_cohomology_torus_of_odd`: the
  homogeneous polynomials of degree `d` correspond to `H²ᵈ(BTⁿ; K)`, and the odd groups vanish.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti Module DirectSum

namespace TopComb

variable (K : Type) [CommRing K]

/-- The homeomorphism `Yⁿ⁺¹ ≅ Y × Yⁿ` splitting off the first factor. -/
def finSuccHomeomorph (Y : Type) [TopologicalSpace Y] (n : ℕ) :
    (Fin (n + 1) → Y) ≃ₜ Y × (Fin n → Y) where
  toFun x := (x 0, fun i ↦ x i.succ)
  invFun y := Fin.cons y.1 y.2
  left_inv x := Fin.cons_self_tail x
  right_inv y := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **The cohomology ring of `(BS¹)ⁿ`** is the polynomial ring on the pullbacks of the generator
`c ∈ H²(BS¹; K)` along the coordinate projections. -/
theorem exists_circlePowerRingEquiv (n : ℕ) :
    ∃ e : MvPolynomial (Fin n) K ≃ₐ[K]
      CohomologyRing K (TopCat.of (Fin n → MilnorJoin.Base Circle)),
      ∀ i, e (MvPolynomial.X i) = cohomologyOf 2 (cohomologyMap
        (TopCat.ofHom (ContinuousMap.eval i : C(Fin n → MilnorJoin.Base Circle, _))) 2
          (circleChern K)) := by
  induction n with
  | zero =>
    exact ⟨(MvPolynomial.isEmptyAlgEquiv K (Fin 0)).trans (contractibleRingEquiv K _),
      fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    let h : C(Fin (n + 1) → MilnorJoin.Base Circle,
        MilnorJoin.Base Circle × (Fin n → MilnorJoin.Base Circle)) :=
      ⟨finSuccHomeomorph _ n, (finSuccHomeomorph _ n).continuous⟩
    have hh (m : ℕ) : Function.Bijective (cohomologyMap (K := K) (TopCat.ofHom h) m) :=
      bijective_cohomologyMap_homeomorph K (finSuccHomeomorph _ n) m
    refine ⟨((MvPolynomial.finSuccEquiv K n).trans (Polynomial.mapAlgEquiv e)).trans
      ((circleProductRingEquiv K).trans (cohomologyRingEquiv (TopCat.ofHom h) hh)), fun i ↦ ?_⟩
    simp only [AlgEquiv.trans_apply, cohomologyRingEquiv_apply]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [MvPolynomial.finSuccEquiv_X_zero]
      have h₁ : Polynomial.mapAlgEquiv e Polynomial.X = Polynomial.X := Polynomial.map_X _
      rw [h₁, circleProductRingEquiv_X, cohomologyRingMap_of, ← cohomologyMap_comp]
      rfl
    · rw [MvPolynomial.finSuccEquiv_X_succ]
      have h₁ : Polynomial.mapAlgEquiv e (Polynomial.C (MvPolynomial.X j)) =
          Polynomial.C (e (MvPolynomial.X j)) := Polynomial.map_C _
      rw [h₁, he, circleProductRingEquiv_C, cohomologyRingMap_of, cohomologyRingMap_of,
        ← cohomologyMap_comp, ← cohomologyMap_comp]
      rfl

/-- The class `tᵢ = (B prᵢ)^* c ∈ H²(BTⁿ; K)`. -/
def torusChern {n : ℕ} (i : Fin n) :
    CohomologyGroup K (TopCat.of (MilnorJoin.Base (Fin n → Circle))) 2 :=
  cohomologyMap (TopCat.ofHom (classifyingMap (torusProj i))) 2 (circleChern K)

/-- The existence of the isomorphism `K[t₁, …, tₙ] ≃ H^*(BTⁿ; K)`. -/
theorem exists_torusRingEquiv (n : ℕ) :
    ∃ e : MvPolynomial (Fin n) K ≃ₐ[K]
      CohomologyRing K (TopCat.of (MilnorJoin.Base (Fin n → Circle))),
      ∀ i, e (MvPolynomial.X i) = cohomologyOf 2 (torusChern K i) := by
  obtain ⟨e, he⟩ := exists_circlePowerRingEquiv K n
  let j : C(MilnorJoin.Base (Fin n → Circle), Fin n → MilnorJoin.Base Circle) :=
    (torusClassifyingEquiv n).toFun
  have hj (m : ℕ) : Function.Bijective (cohomologyMap (K := K) (TopCat.ofHom j) m) :=
    (homotopyPullback (torusClassifyingEquiv n) (ModuleCat.of K K) m).bijective
  refine ⟨e.trans (cohomologyRingEquiv (TopCat.ofHom j) hj), fun i ↦ ?_⟩
  rw [AlgEquiv.trans_apply, cohomologyRingEquiv_apply, he, cohomologyRingMap_of,
    ← cohomologyMap_comp]
  exact congrArg (fun f ↦ cohomologyOf 2 (cohomologyMap f 2 (circleChern K)))
    (TopCat.ext fun x ↦ torusClassifyingEquiv_apply n x i)

/-- **The cohomology ring of `BTⁿ`** (T. tom Dieck, *Transformation Groups*, III.(2.2), p. 185): the
isomorphism of `K`-algebras `K[t₁, …, tₙ] ≃ H^*(BTⁿ; K)` that maps the `i`-th variable to
`tᵢ = (B prᵢ)^* c`, for every commutative ring `K`. -/
def torusRingEquiv (n : ℕ) : MvPolynomial (Fin n) K ≃ₐ[K]
    CohomologyRing K (TopCat.of (MilnorJoin.Base (Fin n → Circle))) :=
  (exists_torusRingEquiv K n).choose

/-- The isomorphism maps the `i`-th variable to `tᵢ`. -/
@[simp] theorem torusRingEquiv_X {n : ℕ} (i : Fin n) :
    torusRingEquiv K n (MvPolynomial.X i) = cohomologyOf 2 (torusChern K i) :=
  (exists_torusRingEquiv K n).choose_spec i

/-! ### The grading -/

section Grading

variable {K} {n : ℕ}

private theorem monomial_mem (s : Fin n →₀ ℕ) : ∀ a : K, ∃ x, torusRingEquiv K n
    (MvPolynomial.monomial s a) = cohomologyOf (2 * s.degree) x := by
  induction s using Finsupp.induction_linear with
  | zero =>
    intro a
    refine ⟨cohomologyUnit a, ?_⟩
    exact (torusRingEquiv K n).commutes a
  | add s t hs ht =>
    intro a
    obtain ⟨x, hx⟩ := hs a
    obtain ⟨y, hy⟩ := ht 1
    refine ⟨cohomologyCup (by rw [map_add, mul_add]) x y, ?_⟩
    rw [← cohomologyOf_mul, ← hx, ← hy, ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
  | single i k =>
    have hk : ∀ k : ℕ, ∃ x, cohomologyOf 2 (torusChern K i) ^ k = cohomologyOf (2 * k) x := by
      intro k
      induction k with
      | zero => exact ⟨cohomologyOne, (pow_zero _).trans cohomologyOf_one.symm⟩
      | succ k ih =>
        obtain ⟨x, hx⟩ := ih
        exact ⟨cohomologyCup rfl x (torusChern K i), by
          rw [pow_succ, hx, cohomologyOf_mul rfl]
          rfl⟩
    intro a
    obtain ⟨x, hx⟩ := hk k
    rw [Finsupp.degree_single]
    refine ⟨a • x, ?_⟩
    rw [← mul_one a, ← smul_eq_mul, ← MvPolynomial.smul_monomial, map_smul,
      ← MvPolynomial.X_pow_eq_monomial, map_pow, torusRingEquiv_X, hx, map_smul, smul_eq_mul,
      mul_one]

/-- **The grading.** A homogeneous polynomial of degree `d` is mapped to a class of degree `2d`. -/
theorem torusRingEquiv_of_isHomogeneous {d : ℕ} {f : MvPolynomial (Fin n) K}
    (hf : f.IsHomogeneous d) :
    torusRingEquiv K n f = cohomologyOf (2 * d) (torusRingEquiv K n f (2 * d)) := by
  have h : torusRingEquiv K n f ∈ LinearMap.range
      (cohomologyOf (K := K) (X := TopCat.of (MilnorJoin.Base (Fin n → Circle))) (2 * d)) := by
    rw [f.as_sum, map_sum]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    obtain ⟨x, hx⟩ := monomial_mem s (f.coeff s)
    have hd : s.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hf (MvPolynomial.mem_support_iff.1 hs)
    subst hd
    exact ⟨x, hx.symm⟩
  obtain ⟨x, hx⟩ := h
  rw [← hx]
  exact congrArg _ (DirectSum.of_eq_same _ _).symm

private theorem apply_eq_sum (f : MvPolynomial (Fin n) K) (m : ℕ) :
    torusRingEquiv K n f m = ∑ i ∈ Finset.range (f.totalDegree + 1),
      torusRingEquiv K n (MvPolynomial.homogeneousComponent i f) m := by
  conv_lhs => rw [← f.sum_homogeneousComponent, map_sum]
  exact DirectSum.sum_apply _ _ _

private theorem component_eq_zero {d m : ℕ} (h : m ≠ 2 * d) {f : MvPolynomial (Fin n) K}
    (hf : f.IsHomogeneous d) : torusRingEquiv K n f m = 0 := by
  rw [torusRingEquiv_of_isHomogeneous hf]
  exact DirectSum.of_eq_of_ne _ _ _ h

variable (K n) in
/-- **The homogeneous polynomials of degree `d` in `t₁, …, tₙ` are the group `H²ᵈ(BTⁿ; K)`.** -/
theorem bijective_torusHomogeneous (d : ℕ) :
    Function.Bijective fun f : MvPolynomial.homogeneousSubmodule (Fin n) K d ↦
      torusRingEquiv K n f.1 (2 * d) := by
  constructor
  · intro f g h
    refine Subtype.ext ((torusRingEquiv K n).injective ?_)
    rw [torusRingEquiv_of_isHomogeneous f.2, torusRingEquiv_of_isHomogeneous g.2]
    exact congrArg _ h
  · intro x
    obtain ⟨f, hf⟩ := (torusRingEquiv K n).surjective (cohomologyOf (2 * d) x)
    refine ⟨⟨MvPolynomial.homogeneousComponent d f, MvPolynomial.homogeneousComponent_mem d f⟩, ?_⟩
    have h₁ : torusRingEquiv K n f (2 * d) = x := by
      rw [hf]
      exact DirectSum.of_eq_same _ _
    rw [← h₁, apply_eq_sum]
    by_cases hd : d ∈ Finset.range (f.totalDegree + 1)
    · exact (Finset.sum_eq_single_of_mem d hd fun i _ hi ↦
        component_eq_zero (m := 2 * d) (d := i) (fun h ↦ hi (by omega))
          (MvPolynomial.homogeneousComponent_isHomogeneous i f)).symm
    · rw [Finset.sum_eq_zero fun i hi ↦ component_eq_zero (m := 2 * d) (d := i)
        (fun h ↦ hd ((show i = d by omega) ▸ hi))
        (MvPolynomial.homogeneousComponent_isHomogeneous i f)]
      change torusRingEquiv K n (MvPolynomial.homogeneousComponent d f) (2 * d) = 0
      rw [MvPolynomial.homogeneousComponent_eq_zero d f (by
        rw [Finset.mem_range] at hd; omega), map_zero]
      rfl

variable (K n) in
/-- The cohomology of `BTⁿ` vanishes in odd degrees. -/
theorem subsingleton_cohomology_torus_of_odd {m : ℕ} (hm : Odd m) :
    Subsingleton (CohomologyGroup K (TopCat.of (MilnorJoin.Base (Fin n → Circle))) m) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨f, hf⟩ := (torusRingEquiv K n).surjective (cohomologyOf m x)
  have h := apply_eq_sum f m
  rw [hf, Finset.sum_eq_zero fun i _ ↦ component_eq_zero
    (by obtain ⟨j, rfl⟩ := hm; omega) (MvPolynomial.homogeneousComponent_isHomogeneous i f)] at h
  exact (DirectSum.of_eq_same _ _).symm.trans h

end Grading

end TopComb
