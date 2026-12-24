module

public import TopComb.ClassifyingSpaces.CircleActions.CirclePairs
public import TopComb.ClassifyingSpaces.CircleActions.CircleComplexes

/-!
# Specialization of the Borel cohomology of a pair of circle spaces

Let the circle act on `X` and let `A ⊆ X` be an invariant subspace. Restriction to the fixed points
and evaluation at `t = 1` give a homomorphism `Θ : H^*_G(X, A; K) → H^*(X^G, A^G; K)`, `G = S¹`. If
the localization theorem holds for the fixed point sets of `X` and of `A`, then `Θ` is surjective
with kernel `(c - 1) H^*_G(X, A; K)`, and

`H^*_G(X, A; K) ⊗_{H^*(BG; K)} K_η ≅ H^*(X^G, A^G; K)`

(T. tom Dieck, *Transformation Groups*, de Gruyter 1987, III.(4.15), for pairs and `p = 0`).

* `TopComb.CirclePairs.bijective_powerSum_pair`: for a trivial action the Borel cohomology of the
  pair consists of the polynomials in `t` with coefficients in `H^*(X, A; K)`;
* `TopComb.CirclePairs.pairSpecialization`: the homomorphism `Θ`;
* `TopComb.CirclePairs.pairSpecialization_of_localIso`: surjectivity and the kernel;
* `TopComb.CirclePairs.exists_tensorPairEquiv`: the isomorphism with the tensor product;
* `TopComb.CirclePairs.pairSpecialization_cup`, `TopComb.CirclePairs.pairSpecialization_parity`,
  `TopComb.CirclePairs.pairSpecialization_natural`, `TopComb.CirclePairs.pairSpecialization_forget`,
  `TopComb.CirclePairs.pairSpecialization_delta`: products, degrees, naturality and the exact
  sequences.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti DirectSum MulAction TensorProduct

namespace TopComb.CirclePairs

open CircleBorel
open CircleRelative (incl projection underlying fixed)

/-! ### Trivial actions -/

section Trivial

/-- Polynomials are finitely supported sequences of coefficients. -/
theorem bijective_lsum_monomial (K R : Type*) [CommRing K] [Ring R] [Algebra K R] :
    Function.Bijective (Finsupp.lsum K fun k ↦
      (Polynomial.monomial (R := R) k).restrictScalars K : (ℕ →₀ R) →ₗ[K] Polynomial R) := by
  have h (f : ℕ →₀ R) (n : ℕ) : (Finsupp.lsum K (fun k ↦
      (Polynomial.monomial (R := R) k).restrictScalars K) f).coeff n = f n := by
    induction f using Finsupp.induction_linear with
    | zero => rw [map_zero, Polynomial.coeff_zero, Finsupp.zero_apply]
    | add f g hf hg => rw [map_add, Polynomial.coeff_add, hf, hg, Finsupp.add_apply]
    | single k m =>
      rw [Finsupp.lsum_single, LinearMap.restrictScalars_apply, Polynomial.coeff_monomial,
        Finsupp.single_apply]
  refine ⟨fun f g hfg ↦ Finsupp.ext fun n ↦ ?_, fun p ↦ ?_⟩
  · rw [← h f, hfg, h g]
  · refine ⟨Finsupp.onFinset p.support p.coeff fun _ hn ↦ Polynomial.mem_support_iff.2 hn, ?_⟩
    ext n
    exact h _ n

variable (K : Type) [CommRing K] {X : Type} [TopologicalSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] (A : SubMulAction Circle X) (hX : ∀ (g : Circle) (x : X), g • x = x)

/-- For a trivial action every class in `H^*_G(X; K)` is a polynomial in `t` with coefficients in
`H^*(X; K)`, in a unique way. -/
theorem bijective_powerSum_base : Function.Bijective (powerSum (chern K)
    (cohomologyRingMap (K := K) (TopCat.ofHom (projection hX))).toLinearMap) := by
  have h (x : ℕ →₀ CohomologyRing K (TopCat.of X)) : powerSum (chern K)
      (cohomologyRingMap (K := K) (TopCat.ofHom (projection hX))).toLinearMap x =
      trivialBaseEquiv K hX (Finsupp.lsum K (fun k ↦
        (Polynomial.monomial (R := CohomologyRing K (TopCat.of X)) k).restrictScalars K) x) := by
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | single k m =>
      rw [powerSum_single, Finsupp.lsum_single, LinearMap.restrictScalars_apply,
        ← Polynomial.C_mul_X_pow_eq_monomial, chern_pow_smul]
      refine Eq.trans ?_ (map_mul (trivialBaseEquiv K hX) _ _).symm
      rw [trivialBaseEquiv_C, map_pow, trivialBaseEquiv_X]
      exact (commute_baseClass K _).pow_left k
  have h' := (trivialBaseEquiv K hX).bijective.comp
    (bijective_lsum_monomial K (CohomologyRing K (TopCat.of X)))
  exact (funext h : ⇑(powerSum (chern K) _) = _) ▸ h'

/-- For a trivial action the evaluation at `t = 1` is the specialization at `c = 1`. -/
theorem trivialEvaluation_eq_specialize (z : CohomologyRing K (TopCat.of (Base X))) :
    trivialEvaluation K hX z = specialize (bijective_powerSum_base K hX) z := by
  refine powerSum_induction (p := fun z ↦ trivialEvaluation K hX z =
    specialize (bijective_powerSum_base K hX) z) (bijective_powerSum_base K hX) (fun x y hx hy ↦ ?_)
    ?_ (fun k m ↦ ?_) z
  · rw [map_add, map_add, hx, hy]
  · rw [map_zero, map_zero]
  · rw [specialize_smul_apply, chern_pow_smul, map_mul, map_pow, trivialEvaluation_baseClass,
      one_pow, one_mul]
    exact trivialEvaluation_projection K hX m

/-- The exact triangle of the pair of Borel constructions over the coefficients. -/
def borelTriangleBase : ExactTriangle K (PairCohomology.Total K (CircleRelative.borel A))
    (CohomologyRing K (TopCat.of (Base X))) (CohomologyRing K (TopCat.of (Base A))) where
  j := pairForget K A
  i := (cohomologyRingMap (K := K) (TopCat.ofHom (incl A))).toLinearMap
  d := pairDelta K A
  exact_ji := exact_pairForget K A
  exact_id := exact_pairRestrict K A
  exact_dj := exact_pairDelta K A

/-- **The Borel cohomology of a pair with trivial action**: every class in `H^*_G(X, A; K)` is a
polynomial in `t` with coefficients in `H^*(X, A; K)`, in a unique way. -/
theorem bijective_powerSum_pair : Function.Bijective (powerSum (chern K)
    (PairCohomology.map (K := K) (projectionPair A hX))) := by
  refine ExactTriangle.bijective (cohomologyTriangle K (underlying A)).finsupp
    (borelTriangleBase K A) (h := powerSum (chern K)
      (cohomologyRingMap (K := K) (TopCat.ofHom (projection hX))).toLinearMap)
    (a := powerSum (chern K) (cohomologyRingMap (K := K) (TopCat.ofHom
      (projection (X := A) fun g a ↦ Subtype.ext (hX g a)))).toLinearMap)
    (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) (bijective_powerSum_base K hX)
    (bijective_powerSum_base K _)
  · exact (powerSum_mapRange (pairForget K A).toAddMonoidHom
      (PairCohomology.forget K (underlying A))
      (pairForget_smul K A (chern K))
      (fun m ↦ PairCohomology.forget_map (projectionPair A hX) m) x).symm
  · refine (powerSum_mapRange (cohomologyRingMap (K := K)
      (TopCat.ofHom (incl A))).toRingHom.toAddMonoidHom
      (cohomologyRingMap (K := K) (underlying A).map).toLinearMap
      ((borelTriangle K A).i.map_smul (chern K)) (fun m ↦ ?_) x).symm
    refine (cohomologyRingMap_comp (K := K) (TopCat.ofHom (incl A))
      (TopCat.ofHom (projection hX)) m).symm.trans (Eq.trans ?_
        (cohomologyRingMap_comp (K := K) (TopCat.ofHom
          (projection (X := A) fun g a ↦ Subtype.ext (hX g a))) (underlying A).map m))
    exact congrArg (fun φ ↦ cohomologyRingMap (K := K) φ m)
      (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)
  · exact (powerSum_mapRange (pairDelta K A).toAddMonoidHom (PairCohomology.delta K (underlying A))
      (pairDelta_smul K A (chern K))
      (fun m ↦ (PairCohomology.map_delta (projectionPair A hX) m).symm) x).symm

/-- For a trivial action: the evaluation `H^*_G(X, A; K) → H^*(X, A; K)` at `t = 1`. -/
def pairEvaluation : PairCohomology.Total K (CircleRelative.borel A) →ₗ[K]
    PairCohomology.Total K (underlying A) :=
  specialize (bijective_powerSum_pair K A hX)

/-- The evaluation is compatible with the maps to absolute cohomology. -/
theorem forget_pairEvaluation (x : PairCohomology.Total K (CircleRelative.borel A)) :
    PairCohomology.forget K (underlying A) (pairEvaluation K A hX x) =
      trivialEvaluation K hX (pairForget K A x) := by
  rw [trivialEvaluation_eq_specialize]
  exact (specialize_natural (bijective_powerSum_pair K A hX) (bijective_powerSum_base K hX)
    (pairForget K A).toAddMonoidHom (PairCohomology.forget K (underlying A)).toAddMonoidHom
    (pairForget_smul K A (chern K))
    (fun m ↦ PairCohomology.forget_map (projectionPair A hX) m) x).symm

/-- The connecting map `H^*(A; K) → H^*(X, A; K)`. -/
def underlyingDelta : CohomologyRing K (TopCat.of A) →ₗ[K]
    PairCohomology.Total K (underlying A) :=
  PairCohomology.delta K (underlying A)

/-- For a trivial action the pullbacks along the projections are compatible with the connecting
maps. -/
theorem pairDelta_projection (m : CohomologyRing K (TopCat.of A)) :
    pairDelta K A (cohomologyRingMap (K := K) (TopCat.ofHom
      (projection (X := A) fun g a ↦ Subtype.ext (hX g a))) m) =
      PairCohomology.map (projectionPair A hX) (underlyingDelta K A m) :=
  (PairCohomology.map_delta (projectionPair A hX) m).symm

/-- The evaluation is compatible with the connecting maps. -/
theorem pairEvaluation_delta (y : CohomologyRing K (TopCat.of (Base A))) :
    pairEvaluation K A hX (pairDelta K A y) = underlyingDelta K A
      (trivialEvaluation K (X := A) (fun g a ↦ Subtype.ext (hX g a)) y) := by
  rw [trivialEvaluation_eq_specialize]
  exact specialize_natural (bijective_powerSum_base K _) (bijective_powerSum_pair K A hX)
    (pairDelta K A).toAddMonoidHom (underlyingDelta K A).toAddMonoidHom
    (pairDelta_smul K A (chern K)) (pairDelta_projection K A hX) y

end Trivial

/-! ### Products -/

section Cup

variable (K : Type) [CommRing K] {X : Type} [TopologicalSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] (A : SubMulAction Circle X)

/-- The cup product makes `H^*(X, A; K)` a module over the ring `H^*(X; K)`. -/
instance underlyingModule : Module (CohomologyRing K (TopCat.of X))
    (PairCohomology.Total K (underlying A)) :=
  inferInstanceAs (Module (CohomologyRing K (underlying A).fst) _)

/-- The cup product `H^*_G(X; K) × H^*_G(X, A; K) → H^*_G(X, A; K)`. -/
def pairCup : CohomologyRing K (TopCat.of (Base X)) →+*
    Module.End K (PairCohomology.Total K (CircleRelative.borel A)) :=
  Module.toModuleEnd K (S := CohomologyRing K (CircleRelative.borel A).fst)
    (PairCohomology.Total K (CircleRelative.borel A))

/-- The cup product is the action of the cohomology ring. -/
theorem pairCup_apply (a : CohomologyRing K (CircleRelative.borel A).fst)
    (x : PairCohomology.Total K (CircleRelative.borel A)) : pairCup K A a x = a • x := rfl

/-- The cup product is linear over `H^*(BG; K)` in the first variable. -/
theorem pairCup_smul_left (r : BaseRing K) (a : CohomologyRing K (TopCat.of (Base X)))
    (x : PairCohomology.Total K (CircleRelative.borel A)) :
    pairCup K A (r • a) x = r • pairCup K A a x := by
  rw [baseAlgebra_smul_def, map_mul]
  rfl

/-- The cup product is linear over `H^*(BG; K)` in the second variable. -/
theorem pairCup_smul_right (r : BaseRing K) (a : CohomologyRing K (TopCat.of (Base X)))
    (x : PairCohomology.Total K (CircleRelative.borel A)) :
    pairCup K A a (r • x) = r • pairCup K A a x := by
  have h := congrArg (fun φ : Module.End K _ ↦ φ x)
    (congrArg (pairCup K A) (commute_baseProj K X r a).eq)
  rw [map_mul, map_mul] at h
  exact h.symm

variable {K A}

/-- **The evaluation at** `t = 1` **is multiplicative** for a trivial action. -/
theorem pairEvaluation_cup (hX : ∀ (g : Circle) (x : X), g • x = x)
    (a : CohomologyRing K (TopCat.of (Base X)))
    (x : PairCohomology.Total K (CircleRelative.borel A)) :
    pairEvaluation K A hX (pairCup K A a x) =
      trivialEvaluation K hX a • pairEvaluation K A hX x := by
  rw [trivialEvaluation_eq_specialize]
  refine powerSum_induction (p := fun a ↦ pairEvaluation K A hX (pairCup K A a x) =
    specialize (bijective_powerSum_base K hX) a • pairEvaluation K A hX x)
    (bijective_powerSum_base K hX) (fun a b ha hb ↦ ?_) ?_ (fun k b ↦ ?_) a
  · rw [map_add, LinearMap.add_apply, map_add, ha, hb, map_add, add_smul]
  · rw [map_zero, LinearMap.zero_apply, map_zero, map_zero, zero_smul]
  rw [specialize_smul_apply]
  refine powerSum_induction (p := fun x ↦ pairEvaluation K A hX (pairCup K A _ x) =
    b • pairEvaluation K A hX x) (bijective_powerSum_pair K A hX) (fun x y hx hy ↦ ?_) ?_
    (fun l m ↦ ?_) x
  · rw [map_add, map_add, hx, hy, map_add, smul_add]
  · rw [map_zero, map_zero, smul_zero]
  · rw [pairCup_smul_left, pairCup_smul_right, smul_smul, ← pow_add]
    have h : pairCup K A ((cohomologyRingMap (K := K) (TopCat.ofHom (projection hX))).toLinearMap b)
        (PairCohomology.map (projectionPair A hX) m) =
        PairCohomology.map (projectionPair A hX) (b • m) :=
      (PairCohomology.map_smul_along (projectionPair A hX) b m).symm
    rw [h]
    exact (specialize_smul_apply (bijective_powerSum_pair K A hX) _ _).trans
      (congrArg (b • ·) (specialize_smul_apply (bijective_powerSum_pair K A hX) _ _).symm)

end Cup

/-! ### Parity -/

section Parity

variable (K : Type) [CommRing K]

/-- The part of an element of a graded module in the degrees congruent to `e` modulo two. -/
def parityPart {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)] (e : ℕ) :
    (⨁ n, M n) →ₗ[K] ⨁ n, M n :=
  DirectSum.toModule K ℕ _ fun n ↦ if n % 2 = e then DirectSum.lof K ℕ M n else 0

variable {K}

/-- The parity part of a homogeneous element of the right parity. -/
theorem parityPart_of_eq {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)] {e n : ℕ}
    (h : n % 2 = e) (x : M n) :
    parityPart K e (DirectSum.lof K ℕ M n x) = DirectSum.lof K ℕ M n x := by
  rw [parityPart, DirectSum.toModule_lof, ite_eq_left h]

/-- The parity part of a homogeneous element of the other parity. -/
theorem parityPart_of_ne {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)] {e n : ℕ}
    (h : n % 2 ≠ e) (x : M n) : parityPart K e (DirectSum.lof K ℕ M n x) = 0 := by
  rw [parityPart, DirectSum.toModule_lof, ite_eq_right h, LinearMap.zero_apply]

/-- The components of the parity part. -/
theorem parityPart_apply {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)] {e i : ℕ}
    (h : i % 2 = e) (x : ⨁ n, M n) : parityPart K e x i = x i := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply]
  | of n a =>
    change parityPart K e (DirectSum.lof K ℕ M n a) i = _
    by_cases hn : n % 2 = e
    · rw [parityPart_of_eq hn]
      rfl
    · rw [parityPart_of_ne hn, DirectSum.zero_apply]
      exact (DirectSum.of_eq_of_ne _ _ _ fun h' ↦ hn (by rw [← h', h])).symm

/-- The parity part commutes with the maps of pairs. -/
theorem parityPart_map {P Q : TopPair.{0}} (f : Q ⟶ P) (e : ℕ) (x : PairCohomology.Total K P) :
    parityPart K e (PairCohomology.map f x) = PairCohomology.map f (parityPart K e x) := by
  refine PairCohomology.directSum_ext_apply (K := K)
    ((parityPart K e).toAddMonoidHom.comp (PairCohomology.map f).toAddMonoidHom)
    ((PairCohomology.map f).toAddMonoidHom.comp (parityPart K e).toAddMonoidHom) (fun n z ↦ ?_) x
  change parityPart K e (PairCohomology.map f (PairCohomology.of n z)) =
    PairCohomology.map f (parityPart K e (PairCohomology.of n z))
  rw [PairCohomology.map_of]
  by_cases hn : n % 2 = e
  · rw [parityPart_of_eq hn, parityPart_of_eq hn, PairCohomology.map_of]
  · rw [parityPart_of_ne hn, parityPart_of_ne hn, map_zero]

/-- The parity part commutes with the product with a class of degree two. -/
theorem parityPart_smul {P : TopPair.{0}} (a : CohomologyGroup K P.fst 2) (e : ℕ)
    (x : PairCohomology.Total K P) :
    parityPart K e (cohomologyOf 2 a • x) = cohomologyOf 2 a • parityPart K e x := by
  refine PairCohomology.directSum_ext_apply (K := K)
    ((parityPart K e).toAddMonoidHom.comp (DistribSMul.toAddMonoidHom _ (cohomologyOf 2 a)))
    ((DistribSMul.toAddMonoidHom _ (cohomologyOf 2 a)).comp (parityPart K e).toAddMonoidHom)
    (fun n z ↦ ?_) x
  change parityPart K e (cohomologyOf 2 a • PairCohomology.of n z) =
    cohomologyOf 2 a • parityPart K e (PairCohomology.of n z)
  rw [PairCohomology.cohomologyOf_smul_of rfl]
  by_cases hn : n % 2 = e
  · rw [parityPart_of_eq hn, parityPart_of_eq (by omega), PairCohomology.cohomologyOf_smul_of rfl]
  · rw [parityPart_of_ne hn, parityPart_of_ne (by omega), smul_zero]

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  {A : SubMulAction Circle X}

/-- **Parity.** For a trivial action the evaluation at `t = 1` maps a class of degree `n` to a sum
of classes in degrees congruent to `n` modulo two. -/
theorem pairEvaluation_parity (hX : ∀ (g : Circle) (x : X), g • x = x) {n i : ℕ}
    (y : PairCohomology.Group K (CircleRelative.borel A) n) (hi : i % 2 ≠ n % 2) :
    pairEvaluation K A hX (PairCohomology.of n y) i = 0 := by
  have hc : pairScalar K A (chern K) = cohomologyOf (X := (CircleRelative.borel A).fst) 2
      (cohomologyMap (TopCat.ofHom (baseProj X)) 2 (circleChern K)) := cohomologyRingMap_of _ _ _
  have h := specialize_natural (bijective_powerSum_pair K A hX) (bijective_powerSum_pair K A hX)
    (parityPart K (i % 2)).toAddMonoidHom (parityPart K (i % 2)).toAddMonoidHom
    (fun x ↦ by
      change parityPart K (i % 2) (pairScalar K A (chern K) • x) =
        pairScalar K A (chern K) • parityPart K (i % 2) x
      rw [hc]
      exact parityPart_smul _ _ x)
    (fun m ↦ parityPart_map (projectionPair A hX) _ m) (PairCohomology.of n y)
  have h' : parityPart K (i % 2) (PairCohomology.of (P := CircleRelative.borel A) n y) = 0 :=
    parityPart_of_ne (Ne.symm hi) y
  have h'' := congrArg (fun z : PairCohomology.Total K (underlying A) ↦ z i) h
  have h₀ : specialize (bijective_powerSum_pair K A hX) (parityPart K (i % 2)
      (PairCohomology.of (P := CircleRelative.borel A) n y)) i = 0 := by
    rw [h', map_zero, DirectSum.zero_apply]
  exact ((parityPart_apply rfl _).symm.trans h''.symm).trans h₀

end Parity

/-! ### Restriction to the fixed points -/

section Fixed

variable (K : Type) [CommRing K] {X : Type} [TopologicalSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] (A : SubMulAction Circle X)

/-- **The specialization homomorphism for pairs** `Θ : H^*_G(X, A; K) → H^*(X^G, A^G; K)`,
`G = S¹`: restriction to the fixed points followed by the evaluation at `t = 1`. -/
def pairSpecialization : PairCohomology.Total K (CircleRelative.borel A) →ₗ[K]
    PairCohomology.Total K (underlying (fixed A)) :=
  pairEvaluation K (fixed A) (fixedSet_smul X) ∘ₗ
    PairCohomology.map (borelPairMap (CircleEuler.fixedInclusion X) (fixedInclusion_mem A))

/-- The definition of `Θ` as a composition. -/
theorem pairSpecialization_apply (x : PairCohomology.Total K (CircleRelative.borel A)) :
    pairSpecialization K A x = pairEvaluation K (fixed A) (fixedSet_smul X)
      (PairCohomology.map (borelPairMap (CircleEuler.fixedInclusion X) (fixedInclusion_mem A)) x) :=
  rfl

/-- The homomorphism `Θ` is invariant under the product with `t`. -/
theorem pairSpecialization_chern_smul (x : PairCohomology.Total K (CircleRelative.borel A)) :
    pairSpecialization K A (chern K • x) = pairSpecialization K A x := by
  rw [pairSpecialization_apply, borelPairMap_smul]
  exact specialize_smul _ _

/-- The definition of `Θ` through the specialization at `c = 1`. -/
theorem pairSpecialization_eq_specialize (x : PairCohomology.Total K (CircleRelative.borel A)) :
    pairSpecialization K A x = specialize (bijective_powerSum_pair K (fixed A) (fixedSet_smul X))
      (borelPairPull K (CircleEuler.fixedInclusion X) (fixedInclusion_mem A) x) := rfl

variable {K A}

/-- **The specialization theorem for pairs**, if the restriction to the fixed points is an
isomorphism after inverting `c`. -/
theorem pairSpecialization_of_powerLocalIso (h : PowerLocalIso (chern K)
    (borelPairPull K (CircleEuler.fixedInclusion X) (fixedInclusion_mem A))) :
    Function.Surjective (pairSpecialization K A) ∧
      ∀ x, pairSpecialization K A x = 0 ↔ ∃ z, x = (chern K - 1) • z := by
  obtain ⟨h₁, h₂⟩ := specialize_of_powerLocalIso
    (bijective_powerSum_pair K (fixed A) (fixedSet_smul X)) h
  refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h₁ y
    exact ⟨x, (pairSpecialization_eq_specialize K A x).trans hx⟩
  · rw [pairSpecialization_eq_specialize]
    exact h₂ x

/-- **The specialization theorem for pairs.** If the localization theorem holds for the fixed point
sets of `X` and of `A`, then `Θ` is surjective with kernel `(c - 1) H^*_G(X, A; K)`. -/
theorem pairSpecialization_of_localIso
    (hX : IsCircleLocalIso K (fixedSetSubMulAction Circle X))
    (hA : IsCircleLocalIso K (fixedSetSubMulAction Circle A)) :
    Function.Surjective (pairSpecialization K A) ∧
      ∀ x, pairSpecialization K A x = 0 ↔ ∃ z, x = (chern K - 1) • z :=
  pairSpecialization_of_powerLocalIso (powerLocalIso_fixedPair hX hA)

/-- **The homomorphism** `Θ` **is multiplicative**: for `a ∈ H^*_G(X; K)` and `x ∈ H^*_G(X, A; K)`
the class `Θ(a x)` is the product of `Θ(a) ∈ H^*(X^G; K)` and `Θ(x) ∈ H^*(X^G, A^G; K)`. -/
theorem pairSpecialization_cup (a : CohomologyRing K (TopCat.of (Base X)))
    (x : PairCohomology.Total K (CircleRelative.borel A)) :
    pairSpecialization K A (pairCup K A a x) =
      fixedSpecialization K X a • pairSpecialization K A x := by
  refine Eq.trans ?_ (pairEvaluation_cup (fixedSet_smul X) _ _)
  exact congrArg (pairEvaluation K (fixed A) (fixedSet_smul X)) (PairCohomology.map_smul_along
    (borelPairMap (CircleEuler.fixedInclusion X) (fixedInclusion_mem A)) a x)

/-- **Parity.** The homomorphism `Θ` maps a class of degree `n` to a sum of classes in degrees
congruent to `n` modulo two. -/
theorem pairSpecialization_parity {n i : ℕ}
    (y : PairCohomology.Group K (CircleRelative.borel A) n) (hi : i % 2 ≠ n % 2) :
    pairSpecialization K A (PairCohomology.of n y) i = 0 := by
  rw [pairSpecialization_apply, PairCohomology.map_of]
  exact pairEvaluation_parity _ _ hi

/-- The homomorphisms `Θ` for the pair `(X, A)` and for `X` are compatible with the maps to
absolute cohomology. -/
theorem pairSpecialization_forget (x : PairCohomology.Total K (CircleRelative.borel A)) :
    PairCohomology.forget K (underlying (fixed A)) (pairSpecialization K A x) =
      fixedSpecialization K X (pairForget K A x) := by
  rw [pairSpecialization_apply, forget_pairEvaluation]
  exact congrArg (trivialEvaluation K (fixedSet_smul X)) (PairCohomology.forget_map
    (borelPairMap (CircleEuler.fixedInclusion X) (fixedInclusion_mem A)) x)

/-- The homomorphism `Θ` preserves the relative cup product
`H^*_G(X, A; K) × H^*_G(X, A; K) → H^*_G(X, A; K)`. -/
theorem pairSpecialization_relative_cup
    (x y : PairCohomology.Total K (CircleRelative.borel A)) :
    pairSpecialization K A (pairCup K A (pairForget K A x) y) =
      PairCohomology.forget K (underlying (fixed A)) (pairSpecialization K A x) •
        pairSpecialization K A y := by
  rw [pairSpecialization_cup]
  exact congrArg (fun a : CohomologyRing K (TopCat.of (fixedSetSubMulAction Circle X)) ↦
    a • pairSpecialization K A y) (pairSpecialization_forget x).symm

/-- The homomorphisms `Θ` for `A` and for the pair `(X, A)` are compatible with the connecting maps,
where `X^G ∩ A` is identified with the fixed point set of `A`. -/
theorem pairSpecialization_delta (y : CohomologyRing K (TopCat.of (Base A))) :
    pairSpecialization K A (pairDelta K A y) = underlyingDelta K (fixed A)
      (cohomologyRingMap (TopCat.ofHom (fixedPairEquiv A).toContinuousMap)
        (fixedSpecialization K A y)) := by
  rw [pairSpecialization_apply]
  refine (congrArg (pairEvaluation K (fixed A) (fixedSet_smul X)) (PairCohomology.map_delta
    (borelPairMap (CircleEuler.fixedInclusion X) (fixedInclusion_mem A)) y)).trans ?_
  refine (pairEvaluation_delta K (fixed A) (fixedSet_smul X) _).trans ?_
  refine congrArg (underlyingDelta K (fixed A)) ?_
  rw [fixedSpecialization_apply]
  refine Eq.trans ?_ (trivialEvaluation_natural K (fixedPairEquiv A)
    (fun g a ↦ Subtype.ext (fixedSet_smul X g a)) (fixedSet_smul A) _)
  refine congrArg (trivialEvaluation K _) (Eq.trans ?_ (cohomologyRingMap_comp (K := K) _ _ y))
  exact congrArg (fun φ ↦ cohomologyRingMap (K := K) φ y)
    (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

/-- **Naturality.** The homomorphism `Θ` is natural for equivariant maps of pairs. -/
theorem pairSpecialization_natural {Y : Type} [TopologicalSpace Y] [MulAction Circle Y]
    [ContinuousSMul Circle Y] {B : SubMulAction Circle Y} (f : EquivariantMap Circle X Y)
    (h : ∀ x ∈ A, f x ∈ B) (y : PairCohomology.Total K (CircleRelative.borel B)) :
    pairSpecialization K A (PairCohomology.map (borelPairMap f h) y) =
      PairCohomology.map (underlyingPairMap (A := fixed A) (B := fixed B) (fixedEquivariant f)
        fun x hx ↦ h x.1 hx) (pairSpecialization K B y) := by
  let h' : ∀ x ∈ fixed A, fixedEquivariant f x ∈ fixed B := fun x hx ↦ h x.1 hx
  have e : borelPairMap (CircleEuler.fixedInclusion X) (fixedInclusion_mem A) ≫ borelPairMap f h =
      borelPairMap (fixedEquivariant f) h' ≫
        borelPairMap (CircleEuler.fixedInclusion Y) (fixedInclusion_mem B) :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)
  have e' : borelPairMap (fixedEquivariant f) h' ≫ projectionPair (fixed B) (fixedSet_smul Y) =
      projectionPair (fixed A) (fixedSet_smul X) ≫ underlyingPairMap (fixedEquivariant f) h' :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)
  rw [pairSpecialization_apply, ← PairCohomology.map_comp, e, PairCohomology.map_comp]
  exact specialize_natural (bijective_powerSum_pair K (fixed B) (fixedSet_smul Y))
    (bijective_powerSum_pair K (fixed A) (fixedSet_smul X))
    (PairCohomology.map (borelPairMap (fixedEquivariant f) h')).toAddMonoidHom
    (PairCohomology.map (underlyingPairMap (fixedEquivariant f) h')).toAddMonoidHom
    (borelPairMap_smul (fixedEquivariant f) h' (chern K))
    (fun m ↦ (PairCohomology.map_comp _ _ m).symm.trans
      ((congrArg (fun φ ↦ PairCohomology.map φ m) e').trans (PairCohomology.map_comp _ _ m))) _

end Fixed

/-! ### The tensor product -/

section Tensor

variable {K : Type} [CommRing K]

/-- **Specialization of modules as a tensor product.** Let `M` be a module over `H^*(BG; K)`, and
let `Θ : M → C` be a surjective `K`-linear map with kernel `(c - 1) M`. Then
`M ⊗_{H^*(BG; K)} K_η ≅ C` through `x ⊗ 1 ↦ Θ(x)`. -/
theorem exists_tensorEtaEquiv {M C : Type} [AddCommGroup M] [Module (BaseRing K) M] [Module K M]
    [SMulCommClass (BaseRing K) K M] [AddCommGroup C] [Module K C] (Θ : M →ₗ[K] C)
    (hK : ∀ (k : K) (x : M), algebraMap K (BaseRing K) k • x = k • x)
    (hsurj : Function.Surjective Θ) (hker : ∀ x, Θ x = 0 ↔ ∃ z, x = (chern K - 1) • z) :
    ∃ e : (M ⊗[BaseRing K] EtaModule K) ≃ₗ[K] C, ∀ x, e (x ⊗ₜ 1) = Θ x := by
  have hc (x : M) : Θ (chern K • x) = Θ x := by
    rw [← sub_eq_zero, ← map_sub]
    exact (hker _).2 ⟨x, by rw [sub_smul, one_smul]⟩
  have hη (r : BaseRing K) (x : M) : Θ (r • x) = circleEta K r • Θ x := by
    obtain ⟨P, rfl⟩ := (circleRingEquiv K).surjective r
    induction P using Polynomial.induction_on generalizing x with
    | C a =>
      rw [← Polynomial.algebraMap_eq, AlgEquiv.commutes, AlgHom.commutes, hK, map_smul]
      rfl
    | add P Q hP hQ => rw [map_add, add_smul, map_add, hP, hQ, map_add, add_smul]
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul (circleRingEquiv K), mul_smul, h, circleRingEquiv_X, hc,
        map_mul (circleEta K), circleEta_chern, mul_one]
  have h₁ (r : BaseRing K) : r • (1 : EtaModule K) = circleEta K r := by
    rw [Algebra.smul_def, mul_one]
    rfl
  let : Module (BaseRing K) C := Module.compHom C (circleEta K).toRingHom
  have hsmul (r : BaseRing K) (y : C) : r • y = circleEta K r • y := rfl
  let φ : M →ₗ[BaseRing K] EtaModule K →ₗ[BaseRing K] C := LinearMap.mk₂ (BaseRing K)
    (fun x k ↦ etaValue K k • Θ x)
    (fun x y k ↦ by rw [map_add, smul_add])
    (fun r x k ↦ by rw [hη, hsmul, smul_comm])
    (fun x k l ↦ by rw [map_add, add_smul])
    (fun r x k ↦ by rw [hsmul, etaValue_smul, mul_smul])
  let F : (M ⊗[BaseRing K] EtaModule K) →ₗ[K] C :=
    { toFun := TensorProduct.lift φ
      map_add' := map_add _
      map_smul' := fun k z ↦ by
        induction z using TensorProduct.inductionOn with
        | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
        | tmul x l =>
          change etaValue K l • Θ (k • x) = k • etaValue K l • Θ x
          rw [map_smul, smul_comm] }
  have hF (x : M) : F (x ⊗ₜ 1) = Θ x := one_smul K _
  refine ⟨LinearEquiv.ofBijective F ⟨(injective_iff_map_eq_zero F).2 fun z hz ↦ ?_, fun y ↦ ?_⟩,
    hF⟩
  · have hz' : ∃ x : M, z = x ⊗ₜ 1 := by
      clear hz
      induction z using TensorProduct.inductionOn with
      | add x y hx hy =>
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact ⟨a + b, (TensorProduct.add_tmul _ _ _).symm⟩
      | tmul x k =>
        let r : BaseRing K := algebraMap K (BaseRing K) k
        refine ⟨r • x, ?_⟩
        rw [TensorProduct.smul_tmul, h₁]
        exact congrArg (x ⊗ₜ[BaseRing K] ·) ((circleEta K).commutes k).symm
    obtain ⟨x, rfl⟩ := hz'
    obtain ⟨w, rfl⟩ := (hker x).1 ((hF x).symm.trans hz)
    rw [sub_smul, one_smul, TensorProduct.sub_tmul, TensorProduct.smul_tmul, h₁, circleEta_chern]
    exact sub_self _
  · obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨x ⊗ₜ 1, hF x⟩

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  {A : SubMulAction Circle X}

/-- **Specialization for pairs as a tensor product.** If the localization theorem holds for the
fixed point sets of `X` and of `A`, there is an isomorphism
`H^*_G(X, A; K) ⊗_{H^*(BG; K)} K_η ≅ H^*(X^G, A^G; K)` that maps `x ⊗ 1` to `Θ(x)`. -/
theorem exists_tensorPairEquiv (hX : IsCircleLocalIso K (fixedSetSubMulAction Circle X))
    (hA : IsCircleLocalIso K (fixedSetSubMulAction Circle A)) :
    ∃ e : (PairCohomology.Total K (CircleRelative.borel A) ⊗[BaseRing K] EtaModule K) ≃ₗ[K]
        PairCohomology.Total K (underlying (fixed A)),
      ∀ x, e (x ⊗ₜ 1) = pairSpecialization K A x := by
  obtain ⟨hsurj, hker⟩ := pairSpecialization_of_localIso hX hA
  refine exists_tensorEtaEquiv (pairSpecialization K A) (fun k x ↦ ?_) hsurj hker
  have h : pairScalar K A (algebraMap K (BaseRing K) k) =
      algebraMap K (CohomologyRing K (CircleRelative.borel A).fst) k :=
    (cohomologyRingMap (K := K) (TopCat.ofHom (baseProj X))).commutes k
  rw [baseModule_smul_def, h, algebraMap_smul]

end Tensor

/-! ### The hypotheses -/

section Hypotheses

variable {X Y : Type} [TopologicalSpace X] [MulAction Circle X] [TopologicalSpace Y]
  [MulAction Circle Y]

/-- A space with an equivariant map to a space of finite subgroup type has finite subgroup type. -/
theorem isFiniteSubgroupType_of_map (f : EquivariantMap Circle X Y)
    (h : IsFiniteSubgroupType Y) : IsFiniteSubgroupType X := by
  obtain ⟨r, U, H, ho, hcov, hH, hf⟩ := h
  refine ⟨r, fun j ↦
    { carrier := f ⁻¹' (U j : Set Y)
      smul_mem' := fun g x hx ↦ by
        change f (g • x) ∈ U j
        rw [show f (g • x) = g • f x from f.map_smul' g x]
        exact (U j).smul_mem g hx },
    H, fun j ↦ (ho j).preimage f.continuous_toFun, fun x ↦ hcov (f x), hH, fun j ↦ ?_⟩
  obtain ⟨φ⟩ := hf j
  exact ⟨φ.comp
    { toFun := fun x ↦ ⟨f x.1, x.2⟩
      continuous_toFun := (f.continuous_toFun.comp continuous_subtype_val).subtype_mk _
      map_smul' := fun g x ↦ Subtype.ext (f.map_smul' g x.1) }⟩

variable [ContinuousSMul Circle X] {A : SubMulAction Circle X}

/-- **The hypotheses for pairs.** Let the fixed point sets of `X` and of `A` be taut for Borel
cohomology, and let the complement of `X^G` in `X` have finite subgroup type. Then the localization
theorem holds for the fixed point sets of `X` and of `A`. -/
theorem isCircleLocalIso_pair [T2Space X] {K : Type} [Field K] [CharZero K]
    (hX : IsCircleTaut K (fixedSetSubMulAction Circle X))
    (hA : IsCircleTaut K (fixedSetSubMulAction Circle A))
    (hfin : IsFiniteSubgroupType (subMulActionCompl (fixedSetSubMulAction Circle X))) :
    IsCircleLocalIso K (fixedSetSubMulAction Circle X) ∧
      IsCircleLocalIso K (fixedSetSubMulAction Circle A) := by
  refine ⟨isCircleLocalIso_fixedSet hX hfin, isCircleLocalIso_fixedSet hA ?_⟩
  exact isFiniteSubgroupType_of_map
    { toFun := fun a : subMulActionCompl (fixedSetSubMulAction Circle A) ↦
        (⟨a.1.1, fun h ↦ a.2 fun g ↦ Subtype.ext (h g)⟩ :
          subMulActionCompl (fixedSetSubMulAction Circle X))
      continuous_toFun := by fun_prop
      map_smul' := fun _ _ ↦ rfl } hfin

end Hypotheses

/-! ### Complexes -/

section Complex

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  {A : SubMulAction Circle X}

omit [TopologicalSpace X] [ContinuousSMul Circle X] in
/-- An invariant subspace has no more isotropy groups than the space. -/
theorem finite_range_stabilizer_subspace
    (h : (Set.range (stabilizer Circle : X → Subgroup Circle)).Finite) :
    (Set.range (stabilizer Circle : A → Subgroup Circle)).Finite := by
  refine h.subset ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨a, (SubMulAction.stabilizer_of_subMul a).symm⟩

/-- **The hypotheses for pairs of** `S¹`**-complexes.** Let `X` and `A ⊆ X` be `S¹`-complexes of
bounded dimension and let `X` have finitely many isotropy groups. Then the localization theorem
holds for the fixed point sets of `X` and of `A`, for coefficients in a field of characteristic
zero. -/
theorem isCircleLocalIso_pair_of_complex (K : Type) [Field K] [CharZero K]
    (L : GCWComplex Circle (Set.univ : Set X)) {d : ℕ} (hd : L.skeletonLT d = Set.univ)
    (M : GCWComplex Circle (Set.univ : Set A)) {e : ℕ} (he : M.skeletonLT e = Set.univ)
    (hfin : (Set.range (stabilizer Circle : X → Subgroup Circle)).Finite) :
    IsCircleLocalIso K (fixedSetSubMulAction Circle X) ∧
      IsCircleLocalIso K (fixedSetSubMulAction Circle A) :=
  ⟨isCircleLocalIso_of_complex L K hd hfin,
    isCircleLocalIso_of_complex M K he (finite_range_stabilizer_subspace hfin)⟩

end Complex

end TopComb.CirclePairs
