module

public import TopComb.ChernClasses.ThomPair

/-!
# The relative class of the projective completion

Let `E` be a complex vector bundle of rank `r` over an arbitrary space `X`, `K` a commutative ring
and `U ⊆ P(E ⊕ ℂ)` the complement of the section `[0 : 1]`. The class `θ = C_E(x)` in
`H^{2r}(P(E ⊕ ℂ); K)` vanishes on `U`, which is deformed into `P(E)`.

* `HasRank.injective_forget_completionPair`: `H*(P(E ⊕ ℂ), U) → H*(P(E ⊕ ℂ))` is injective;
* `HasRank.completionClass`: the relative class over `θ`;
* `HasRank.bijective_smul_completionClass`: every class of `H*(P(E ⊕ ℂ), U; K)` is uniquely of the
  form `π^*a ⌣ w`, where `w` is the relative class and `a ∈ H*(X; K)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology Module Set TauCeti Polynomial
open scoped ComplexInnerProductSpace

namespace TopComb

section Pairs

open PairCohomology

variable {K : Type} [CommRing K] {P Q : TopPair.{0}} {Y : TopCat.{0}}

/-- If the restriction to the subspace is surjective, the relative cohomology injects. -/
theorem injective_forget_of_surjective
    (h : Function.Surjective (cohomologyRingMap (K := K) P.map)) :
    Function.Injective (PairCohomology.forget K P) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := (PairCohomology.exact_delta x).1 hx
  exact (PairCohomology.exact_restrict y).2 (h y)

/-- A class that vanishes on the subspace comes from a relative class. -/
theorem exists_forget_of_map_eq_zero {z : CohomologyRing K P.fst}
    (hz : cohomologyRingMap P.map z = 0) : ∃ y, PairCohomology.forget K P y = z :=
  (PairCohomology.exact_forget z).1 hz

/-- The product `g^*a ⌣ w` of a class of `Y` with a relative class, for a map `g` to `Y`. -/
def baseAct (g : P.fst ⟶ Y) (a : CohomologyRing K Y) : Total K P →+ Total K P :=
  DistribSMul.toAddMonoidHom _ (cohomologyRingMap g a)

theorem baseAct_apply (g : P.fst ⟶ Y) (a : CohomologyRing K Y) (w : Total K P) :
    baseAct g a w = cohomologyRingMap g a • w := rfl

theorem forget_baseAct (g : P.fst ⟶ Y) (a : CohomologyRing K Y) (w : Total K P) :
    PairCohomology.forget K P (baseAct g a w) =
      cohomologyRingMap g a * PairCohomology.forget K P w := PairCohomology.forget_smul _ _

theorem map_baseAct (f : Q ⟶ P) (g : P.fst ⟶ Y) (a : CohomologyRing K Y) (w : Total K P) :
    PairCohomology.map f (baseAct g a w) =
      baseAct (TopPair.Hom.fst f ≫ g) a (PairCohomology.map f w) := by
  rw [baseAct_apply, PairCohomology.map_smul_along, baseAct_apply, cohomologyRingMap_comp]

theorem add_baseAct (g : P.fst ⟶ Y) (a b : CohomologyRing K Y) (w : Total K P) :
    baseAct g (a + b) w = baseAct g a w + baseAct g b w := by
  rw [baseAct_apply, map_add, add_smul]
  rfl

theorem mul_baseAct (g : P.fst ⟶ Y) (a b : CohomologyRing K Y) (w : Total K P) :
    baseAct g (a * b) w = baseAct g a (baseAct g b w) := by
  rw [baseAct_apply, map_mul, mul_smul]
  rfl

end Pairs

namespace ComplexProjectionBundle

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {E : ComplexProjectionBundle X V} {r : ℕ} (hr : E.HasRank r)
  (K : Type) [CommRing K]

theorem hasRank_plus (hr : E.HasRank r) : E.plus.HasRank (r + 1) :=
  hr.sum (fun x ↦ (hasRank_trivial (X := X) (V := ℂ) x).trans (finrank_self ℂ))

variable (E) in
/-- The projection of `P(E ⊕ ℂ)` onto the base, on the pair `(P(E ⊕ ℂ), U)`. -/
def completionBase : E.completionPair.fst ⟶ TopCat.of X := TopCat.ofHom E.plus.toBase

variable (E) in
/-- The map `H*(P(E ⊕ ℂ), U; K) → H*(P(E ⊕ ℂ); K)`. -/
def completionForget : PairCohomology.Total K E.completionPair →ₗ[K]
    CohomologyRing K (TopCat.of E.plus.Projective) := PairCohomology.forget K E.completionPair

variable (E) in
/-- The restriction `H*(P(E ⊕ ℂ); K) → H*(U; K)`. -/
def completionRestrict : CohomologyRing K (TopCat.of E.plus.Projective) →ₐ[K]
    CohomologyRing K (TopCat.of E.apexCompl) := cohomologyRingMap E.completionPair.map

omit [FiniteDimensional ℂ V] in
/-- The restriction of the cohomology of `P(E ⊕ ℂ)` to `P(E)`. -/
theorem infinityMap_completionRestrict (z : CohomologyRing K (TopCat.of E.plus.Projective)) :
    cohomologyRingMap (TopCat.ofHom E.infinityMap) (E.completionRestrict K z) =
      cohomologyRingMap (TopCat.ofHom E.inlMap.projMap) z :=
  (cohomologyRingMap_comp (TopCat.ofHom E.infinityMap) E.completionPair.map z).symm

omit [FiniteDimensional ℂ V] in
theorem completionForget_of (n : ℕ) (w : PairCohomology.Group K E.completionPair n) :
    E.completionForget K (PairCohomology.of n w) =
      cohomologyOf n (PairLocalization.forget (ModuleCat.of K K) E.completionPair n w) :=
  PairCohomology.forget_of n w

omit [FiniteDimensional ℂ V] in
theorem completionForget_baseAct (a : CohomologyRing K (TopCat.of X))
    (w : PairCohomology.Total K E.completionPair) :
    E.completionForget K (baseAct E.completionBase a w) =
      cohomologyRingMap (TopCat.ofHom E.plus.toBase) a * E.completionForget K w :=
  forget_baseAct E.completionBase a w

omit [FiniteDimensional ℂ V] in
theorem completionRestrict_forget (y : PairCohomology.Total K E.completionPair) :
    E.completionRestrict K (E.completionForget K y) = 0 :=
  (PairCohomology.exact_forget _).2 ⟨y, rfl⟩

omit [FiniteDimensional ℂ V] in
theorem cohomologyRingMap_infinityMap_injective : Function.Injective
    (cohomologyRingMap (K := K) (TopCat.ofHom E.infinityMap)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ cohomologyRing_ext fun n ↦ ?_
  refine E.injective_infinityMap K n (((cohomologyRingMap_apply _ x n).symm.trans
    (congrArg (fun y : CohomologyRing K _ ↦ y n) hx)).trans (map_zero _).symm)

/-- The restriction of a sum `∑ π^*(a i) xⁱ` to `P(E)`. -/
theorem restrict_sum {n : ℕ} (a : Fin n → CohomologyRing K (TopCat.of X)) :
    cohomologyRingMap (TopCat.ofHom E.inlMap.projMap)
      (∑ i, cohomologyRingMap (TopCat.ofHom E.plus.toBase) (a i) *
        cohomologyOf 2 (E.plus.taut K) ^ i.1) =
    ∑ i, cohomologyRingMap (TopCat.ofHom E.toBase) (a i) * cohomologyOf 2 (E.taut K) ^ i.1 := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, cohomologyRingMap_of, FiberMap.cohomologyMap_projMap,
    ← cohomologyRingMap_comp]
  exact congrArg (fun f ↦ cohomologyRingMap (TopCat.ofHom f) (a i) *
    cohomologyOf 2 (E.taut K) ^ i.1) E.inlMap.toBase_projMap

include hr in
/-- The cohomology of `P(E ⊕ ℂ)` maps onto the cohomology of `U`. -/
theorem HasRank.surjective_restrict : Function.Surjective
    (E.completionRestrict K) := by
  intro y
  obtain ⟨a, ha⟩ := (hr.bijective_sum_taut K).2 (cohomologyRingMap (TopCat.ofHom E.infinityMap) y)
  refine ⟨∑ i, cohomologyRingMap (TopCat.ofHom E.plus.toBase) (a i) *
    cohomologyOf 2 (E.plus.taut K) ^ i.1, cohomologyRingMap_infinityMap_injective K ?_⟩
  rw [infinityMap_completionRestrict]
  exact (restrict_sum K a).trans ha

include hr in
/-- **The map `H*(P(E ⊕ ℂ), U) → H*(P(E ⊕ ℂ))` is injective.** -/
theorem HasRank.injective_forget_completionPair :
    Function.Injective (E.completionForget K) :=
  injective_forget_of_surjective (P := E.completionPair) (hr.surjective_restrict K)

omit [FiniteDimensional ℂ V] in
/-- A class of `P(E ⊕ ℂ)` comes from a relative class if its restriction to `P(E)` vanishes. -/
theorem exists_forget_eq {z : CohomologyRing K (TopCat.of E.plus.Projective)}
    (hz : cohomologyRingMap (TopCat.ofHom E.inlMap.projMap) z = 0) :
    ∃ y, E.completionForget K y = z := by
  have h : E.completionRestrict K z = 0 := cohomologyRingMap_infinityMap_injective K
    ((infinityMap_completionRestrict K z).trans (hz.trans (map_zero _).symm))
  exact exists_forget_of_map_eq_zero (P := E.completionPair) h

/-! ### The class `C_E(x)` on the completion -/

/-- The class `θ = C_E(x)` in the cohomology of `P(E ⊕ ℂ)`. -/
def HasRank.completionTheta : EvenCohomology K (TopCat.of E.plus.Projective) :=
  (hr.chernPoly K).eval₂ (E.plus.evenBase K) (E.plus.evenTaut K)

theorem HasRank.completionTheta_eq : hr.completionTheta K =
    ∑ i ∈ Finset.range (r + 1), E.plus.evenBase K (hr.evenChern K i) *
      E.plus.evenTaut K ^ (r - i) := by
  rw [completionTheta, chernPoly_eq, eval₂_finsetSum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [eval₂_mul, eval₂_C, eval₂_X_pow]

/-- The class `θ` is homogeneous of degree `2r`. -/
theorem HasRank.completionTheta_homogeneous : cohomologyOf (2 * r)
    ((hr.completionTheta K).val (2 * r)) = (hr.completionTheta K).val := by
  refine (eq_cohomologyOf fun m hm ↦ ?_).symm
  rw [completionTheta_eq, map_sum, DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [map_mul, map_pow]
  change (cohomologyRingMap (TopCat.ofHom E.plus.toBase) (cohomologyOf (2 * i)
    (hr.chernClass K i)) * cohomologyOf 2 (E.plus.taut K) ^ (r - i) : CohomologyRing K _) m = 0
  rw [← cohomologyOf_degreePow, cohomologyRingMap_of, cohomologyOf_mul (n := 2 * r) (by omega),
    cohomologyOf_apply_of_ne hm]

/-- The class `θ` in terms of the coefficients of the Chern polynomial. -/
theorem HasRank.val_completionTheta : (hr.completionTheta K).val =
    ∑ i : Fin (r + 1), cohomologyRingMap (TopCat.ofHom E.plus.toBase)
      ((hr.chernPoly K).coeff i).val * cohomologyOf 2 (E.plus.taut K) ^ i.1 :=
  val_eval₂_evenTaut (E := E.plus) K
    ((hr.isMonicOfRank_chernPoly K).degree_le.trans_lt (Nat.cast_lt.2 (Nat.lt_succ_self r)))

/-- **The class `θ` vanishes on `P(E)`.** -/
theorem HasRank.restrict_completionTheta :
    evenMap (TopCat.ofHom E.inlMap.projMap) (hr.completionTheta K) = 0 := by
  rw [← hr.eval_chernPoly K, completionTheta]
  refine (hom_eval₂ _ _ (evenMap (TopCat.ofHom E.inlMap.projMap)).toRingHom _).trans ?_
  refine congrArg₂ (fun f x ↦ eval₂ f x (hr.chernPoly K)) (RingHom.ext fun a ↦ ?_)
    (E.inlMap.evenMap_evenTaut K)
  refine (E.inlMap.evenMap_evenBase K a).trans (congrArg (E.evenBase K) (evenMap_id a))

theorem HasRank.exists_completionClass : ∃ w : PairCohomology.Group K E.completionPair (2 * r),
    E.completionForget K (PairCohomology.of (2 * r) w) =
      (hr.completionTheta K).val := by
  obtain ⟨y, hy⟩ := exists_forget_eq K (congrArg EvenCohomology.val (hr.restrict_completionTheta K))
  refine ⟨y (2 * r), ?_⟩
  refine (completionForget_of K _ _).trans (Eq.trans (congrArg _ ?_)
    (hr.completionTheta_homogeneous K))
  exact (PairCohomology.forget_apply y (2 * r)).symm.trans
    (congrArg (fun z : CohomologyRing K _ ↦ z (2 * r)) hy)

/-- **The relative class** `w ∈ H^{2r}(P(E ⊕ ℂ), U; K)` over `C_E(x)`. -/
def HasRank.completionClass : PairCohomology.Group K E.completionPair (2 * r) :=
  (hr.exists_completionClass K).choose

theorem HasRank.forget_completionClass :
    E.completionForget K (PairCohomology.of (2 * r) (hr.completionClass K)) =
      (hr.completionTheta K).val := (hr.exists_completionClass K).choose_spec

/-- The product of `θ` with a class of the base. -/
theorem HasRank.mul_completionTheta (a : CohomologyRing K (TopCat.of X)) :
    cohomologyRingMap (TopCat.ofHom E.plus.toBase) a * (hr.completionTheta K).val =
      ∑ i : Fin (r + 1), cohomologyRingMap (TopCat.ofHom E.plus.toBase)
        (a * ((hr.chernPoly K).coeff i).val) * cohomologyOf 2 (E.plus.taut K) ^ i.1 := by
  rw [val_completionTheta, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, mul_assoc]

/-- **The relative cohomology of the completion is free of rank one** over the cohomology of the
base, with the generator `w`. -/
theorem HasRank.bijective_smul_completionClass : Function.Bijective
    fun a : CohomologyRing K (TopCat.of X) ↦
      baseAct E.completionBase a (PairCohomology.of (2 * r) (hr.completionClass K)) := by
  have hf (a : CohomologyRing K (TopCat.of X)) : E.completionForget K
      (baseAct E.completionBase a (PairCohomology.of (2 * r) (hr.completionClass K))) =
        ∑ i : Fin (r + 1), cohomologyRingMap (TopCat.ofHom E.plus.toBase)
          (a * ((hr.chernPoly K).coeff i).val) * cohomologyOf 2 (E.plus.taut K) ^ i.1 :=
    (completionForget_baseAct K _ _).trans ((congrArg _ (hr.forget_completionClass K)).trans
      (hr.mul_completionTheta K a))
  have hcoef : ((hr.chernPoly K).coeff r).val = 1 := by
    rw [(hr.isMonicOfRank_chernPoly K).coeff_self, map_one]
  have hP := (hasRank_plus hr).bijective_sum_taut K
  constructor
  · intro a b hab
    have h := hP.1 ((hf a).symm.trans ((congrArg _ hab).trans (hf b)))
    have h' := congrFun h (Fin.last r)
    simpa only [Fin.val_last, hcoef, mul_one] using h'
  · intro y
    obtain ⟨b, hb⟩ := hP.2 (E.completionForget K y)
    refine ⟨b (Fin.last r), hr.injective_forget_completionPair K ((hf _).trans (Eq.trans ?_ hb))⟩
    have h0 : cohomologyRingMap (TopCat.ofHom E.inlMap.projMap)
        (E.completionForget K y) = 0 := by
      rw [← infinityMap_completionRestrict, completionRestrict_forget, map_zero]
    have h1 : cohomologyRingMap (TopCat.ofHom E.inlMap.projMap)
        (cohomologyRingMap (TopCat.ofHom E.plus.toBase) (b (Fin.last r)) *
          (hr.completionTheta K).val) = 0 := by
      rw [map_mul]
      refine (congrArg _ (congrArg EvenCohomology.val (hr.restrict_completionTheta K))).trans ?_
      rw [map_zero, mul_zero]
    rw [← hb] at h0
    rw [mul_completionTheta] at h1
    have h0' := (restrict_sum K b).symm.trans h0
    have h1' := (restrict_sum K _).symm.trans h1
    rw [Fin.sum_univ_castSucc] at h0' h1'
    have h2 := (hr.bijective_sum_taut K).1 (a₁ := fun i ↦ b i.castSucc)
      (a₂ := fun i ↦ b (Fin.last r) * ((hr.chernPoly K).coeff i).val) (by
        refine add_right_cancel (h0'.trans (h1'.symm.trans (congrArg _ ?_)))
        rw [Fin.val_last, hcoef, mul_one])
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun a ↦ cohomologyRingMap _ a * _) ?_
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · rw [Fin.val_last, hcoef, mul_one]
    · exact (congrFun h2 i).symm

end ComplexProjectionBundle

end TopComb
