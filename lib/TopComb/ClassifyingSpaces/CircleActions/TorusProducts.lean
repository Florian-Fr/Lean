module

public import TopComb.ClassifyingSpaces.Circle.TorusRing
public import Mathlib.RingTheory.PolynomialAlgebra

/-!
# The cohomology of products with the classifying space of a torus

For every space `F` and every commutative ring `K` the cross product is an isomorphism of
`K`-algebras `H^*(F; K) ⊗ H^*(BT; K) ≅ H^*(BT × F; K)`, `T = (S¹)ᵏ`. No finiteness condition on `F`
is needed, since `BT` can be replaced by a product of copies of `BS¹`. See T. tom Dieck,
*Transformation Groups*, de Gruyter 1987, III.2.

* `TopComb.HasTensorCohomology`: the cross product with `Y` is an isomorphism;
* `TopComb.HasTensorCohomology.circle_prod`: the property passes from `Y` to `BS¹ × Y`;
* `TopComb.hasTensorCohomology_torus`: the classifying space of a torus.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology TauCeti DirectSum TensorProduct

namespace TopComb

variable (K : Type) [CommRing K] (F Y : Type) [TopologicalSpace F] [TopologicalSpace Y]

/-- The pullback `H^*(F) → H^*(Y × F)` along the projection. -/
abbrev sndPull : CohomologyRing K (TopCat.of F) →ₐ[K] CohomologyRing K (TopCat.of (Y × F)) :=
  cohomologyRingMap (TopCat.ofHom (ContinuousMap.snd : C(Y × F, F)))

/-- The pullback `H^*(Y) → H^*(Y × F)` along the projection. -/
abbrev fstPull : CohomologyRing K (TopCat.of Y) →ₐ[K] CohomologyRing K (TopCat.of (Y × F)) :=
  cohomologyRingMap (TopCat.ofHom (ContinuousMap.fst : C(Y × F, Y)))

/-- **The cross product with** `Y` **is an isomorphism** `H^*(F; K) ⊗ H^*(Y; K) ≅ H^*(Y × F; K)` of
`K`-algebras. -/
def HasTensorCohomology : Prop :=
  ∃ e : (CohomologyRing K (TopCat.of F) ⊗[K] CohomologyRing K (TopCat.of Y)) ≃ₐ[K]
      CohomologyRing K (TopCat.of (Y × F)),
    (∀ x, e (x ⊗ₜ 1) = sndPull K F Y x) ∧ ∀ y, e (1 ⊗ₜ y) = fstPull K F Y y

variable {K F Y}

/-- Pullbacks along the sides of a commutative square agree. -/
theorem cohomologyRingMap_square {W X Y Z : TopCat.{0}} (f : W ⟶ X) (g : X ⟶ Z) (f' : W ⟶ Y)
    (g' : Y ⟶ Z) (h : f ≫ g = f' ≫ g') (z : CohomologyRing K Z) :
    cohomologyRingMap f (cohomologyRingMap g z) =
      cohomologyRingMap f' (cohomologyRingMap g' z) := by
  rw [← cohomologyRingMap_comp, ← cohomologyRingMap_comp, h]

/-- A contractible space has the product property. -/
theorem hasTensorCohomology_of_contractible [ContractibleSpace Y] : HasTensorCohomology K F Y := by
  let a : ContinuousMap.HomotopyEquiv (Y × F) F := (Homeomorph.prodComm Y F).toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.prodContractible F Y)
  have ha : (ContinuousMap.snd : C(Y × F, F)) = a.toFun := by
    ext x
    exact (ContinuousMap.congr_fun (ContinuousMap.HomotopyEquiv.prodContractible_toFun
      (X := F) (Y := Y)) (x.2, x.1)).symm
  have hb (n : ℕ) : Function.Bijective
      (cohomologyMap (K := K) (TopCat.ofHom (ContinuousMap.snd : C(Y × F, F))) n) := by
    rw [ha]
    exact (homotopyPullback a (ModuleCat.of K K) n).bijective
  refine ⟨(Algebra.TensorProduct.congr AlgEquiv.refl
    (contractibleRingEquiv K (TopCat.of Y)).symm).trans
      ((Algebra.TensorProduct.rid K K _).trans (cohomologyRingEquiv _ hb)), fun x ↦ ?_, fun y ↦ ?_⟩
  · simp [Algebra.TensorProduct.congr_apply]
  · obtain ⟨r, rfl⟩ := (contractibleRingEquiv K (TopCat.of Y)).surjective y
    have hr : contractibleRingEquiv K (TopCat.of Y) r = algebraMap K _ r := rfl
    have h : fstPull K F Y (algebraMap K _ r) = algebraMap K _ r := (fstPull K F Y).commutes r
    simp [Algebra.TensorProduct.congr_apply, Algebra.smul_def, hr, h]

/-- The product property is invariant under homotopy equivalence. -/
theorem HasTensorCohomology.of_homotopyEquiv (h : HasTensorCohomology K F Y) {Z : Type}
    [TopologicalSpace Z] (a : ContinuousMap.HomotopyEquiv Z Y) : HasTensorCohomology K F Z := by
  obtain ⟨e, h₁, h₂⟩ := h
  let b : ContinuousMap.HomotopyEquiv (Z × F) (Y × F) :=
    a.prodCongr (ContinuousMap.HomotopyEquiv.refl F)
  let ea := cohomologyRingEquiv (K := K) (TopCat.ofHom a.toFun)
    fun n ↦ (homotopyPullback a (ModuleCat.of K K) n).bijective
  let eb := cohomologyRingEquiv (K := K) (TopCat.ofHom b.toFun)
    fun n ↦ (homotopyPullback b (ModuleCat.of K K) n).bijective
  let c := Algebra.TensorProduct.congr
    (AlgEquiv.refl (R := K) (A₁ := CohomologyRing K (TopCat.of F))) ea.symm
  refine ⟨c.trans (e.trans eb), fun x ↦ ?_, fun y ↦ ?_⟩
  · have h : c (x ⊗ₜ[K] 1) = x ⊗ₜ 1 :=
      congrArg (x ⊗ₜ[K] ·) (map_one ea.symm)
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, h, h₁]
    exact (cohomologyRingMap_comp _ _ x).symm
  · obtain ⟨y, rfl⟩ := ea.surjective y
    have h : c ((1 : CohomologyRing K (TopCat.of F)) ⊗ₜ[K] ea y) = 1 ⊗ₜ y :=
      congrArg ((1 : CohomologyRing K (TopCat.of F)) ⊗ₜ[K] ·) (ea.symm_apply_apply y)
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, h, h₂]
    exact cohomologyRingMap_square (TopCat.ofHom b.toFun) (TopCat.ofHom ContinuousMap.fst)
      (TopCat.ofHom ContinuousMap.fst) (TopCat.ofHom a.toFun) rfl y

/-- An isomorphism `A ⊗ B ≅ C` of `K`-algebras extends to an isomorphism `A ⊗ B[T] ≅ C[T]`. -/
theorem exists_tensorPolynomialEquiv {A B C : Type} [Ring A] [Ring B] [Ring C] [Algebra K A]
    [Algebra K B] [Algebra K C] (e : (A ⊗[K] B) ≃ₐ[K] C) :
    ∃ E : (A ⊗[K] Polynomial B) ≃ₐ[K] Polynomial C,
      (∀ x, E (x ⊗ₜ 1) = Polynomial.C (e (x ⊗ₜ 1))) ∧
        (∀ b, E (1 ⊗ₜ Polynomial.C b) = Polynomial.C (e (1 ⊗ₜ b))) ∧
          E (1 ⊗ₜ Polynomial.X) = Polynomial.X := by
  have hC (R : Type) [Ring R] [Algebra K R] (r : R) :
      polyEquivTensor K R (Polynomial.C r) = r ⊗ₜ 1 := by
    rw [polyEquivTensor_apply, Polynomial.eval₂_C]
    rfl
  have hX (R : Type) [Ring R] [Algebra K R] :
      polyEquivTensor K R Polynomial.X = 1 ⊗ₜ Polynomial.X := by
    rw [polyEquivTensor_apply, Polynomial.eval₂_X]
  let e₁ : (A ⊗[K] Polynomial B) ≃ₐ[K] A ⊗[K] (B ⊗[K] Polynomial K) :=
    Algebra.TensorProduct.congr AlgEquiv.refl (polyEquivTensor K B)
  let e₂ : (A ⊗[K] (B ⊗[K] Polynomial K)) ≃ₐ[K] (A ⊗[K] B) ⊗[K] Polynomial K :=
    (Algebra.TensorProduct.assoc K K K A B (Polynomial K)).symm
  let e₃ : ((A ⊗[K] B) ⊗[K] Polynomial K) ≃ₐ[K] C ⊗[K] Polynomial K :=
    Algebra.TensorProduct.congr e AlgEquiv.refl
  have key (x : A) (P : Polynomial B) (b : B) (t : Polynomial K) (Q : Polynomial C)
      (hP : polyEquivTensor K B P = b ⊗ₜ t) (hQ : polyEquivTensor K C Q = e (x ⊗ₜ b) ⊗ₜ t) :
      (e₁.trans (e₂.trans (e₃.trans (polyEquivTensor K C).symm))) (x ⊗ₜ P) = Q := by
    have h : e₁ (x ⊗ₜ P) = x ⊗ₜ (b ⊗ₜ t) := congrArg (x ⊗ₜ[K] ·) hP
    rw [AlgEquiv.trans_apply, h, AlgEquiv.trans_apply, AlgEquiv.trans_apply]
    exact (AlgEquiv.symm_apply_eq _).2 hQ.symm
  refine ⟨_, fun x ↦ key x _ 1 1 _ ?_ (hC C _), fun b ↦ key 1 _ b 1 _ (hC B b) (hC C _),
    key 1 _ 1 Polynomial.X _ (hX B) ?_⟩
  · exact (map_one _).trans Algebra.TensorProduct.one_def
  · rw [hX C, ← Algebra.TensorProduct.one_def, map_one]

/-- An isomorphism on `A ⊗ B[T]` that is known on generators, transported to `A ⊗ D` along an
isomorphism `B[T] ≅ D`. -/
theorem transport_tensorPolynomial {A B D R : Type} [Ring A] [Ring B] [Ring D] [Ring R]
    [Algebra K A] [Algebra K B] [Algebra K D] [Algebra K R]
    (E : (A ⊗[K] Polynomial B) ≃ₐ[K] R) (p : Polynomial B ≃ₐ[K] D) (α : A →ₐ[K] R)
    (β : D →ₐ[K] R) (h₁ : ∀ x, E (x ⊗ₜ 1) = α x)
    (h₂ : ∀ b, E (1 ⊗ₜ Polynomial.C b) = β (p (Polynomial.C b)))
    (h₃ : E (1 ⊗ₜ Polynomial.X) = β (p Polynomial.X)) :
    ∃ e : (A ⊗[K] D) ≃ₐ[K] R, (∀ x, e (x ⊗ₜ 1) = α x) ∧ ∀ y, e (1 ⊗ₜ y) = β y := by
  let c : (A ⊗[K] D) ≃ₐ[K] A ⊗[K] Polynomial B := Algebra.TensorProduct.congr AlgEquiv.refl p.symm
  refine ⟨c.trans E, fun x ↦ ?_, fun y ↦ ?_⟩
  · have hc : c (x ⊗ₜ[K] 1) = x ⊗ₜ 1 := congrArg (x ⊗ₜ[K] ·) (map_one p.symm)
    rw [AlgEquiv.trans_apply, hc, h₁]
  · obtain ⟨P, rfl⟩ := p.surjective y
    have hc : c (1 ⊗ₜ[K] p P) = 1 ⊗ₜ P := congrArg (1 ⊗ₜ[K] ·) (p.symm_apply_apply P)
    rw [AlgEquiv.trans_apply, hc]
    induction P using Polynomial.induction_on with
    | C b => exact h₂ b
    | add P Q hP hQ =>
      rw [TensorProduct.tmul_add, map_add, map_add, map_add,
        hP (congrArg (1 ⊗ₜ[K] ·) (p.symm_apply_apply P)),
        hQ (congrArg (1 ⊗ₜ[K] ·) (p.symm_apply_apply Q))]
    | monomial n b hb =>
      have hm : (1 : A) ⊗ₜ[K] (Polynomial.C b * Polynomial.X ^ n * Polynomial.X) =
          (1 ⊗ₜ (Polynomial.C b * Polynomial.X ^ n)) * (1 ⊗ₜ Polynomial.X) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [pow_succ, ← mul_assoc, hm, map_mul, map_mul, map_mul, h₃,
        hb (congrArg (1 ⊗ₜ[K] ·) (p.symm_apply_apply _))]

/-- **Products with** `BS¹`: the product property passes from `Y` to `BS¹ × Y`. -/
theorem HasTensorCohomology.circle_prod (h : HasTensorCohomology K F Y) :
    HasTensorCohomology K F (MilnorJoin.Base Circle × Y) := by
  obtain ⟨e, h₁, h₂⟩ := h
  obtain ⟨E, hE₁, hEC, hEX⟩ := exists_tensorPolynomialEquiv e
  let a : C((MilnorJoin.Base Circle × Y) × F, MilnorJoin.Base Circle × (Y × F)) :=
    Homeomorph.prodAssoc (MilnorJoin.Base Circle) Y F
  obtain ⟨ea, hea⟩ : ∃ ea : CohomologyRing K (TopCat.of (MilnorJoin.Base Circle × (Y × F))) ≃ₐ[K]
      CohomologyRing K (TopCat.of ((MilnorJoin.Base Circle × Y) × F)),
      ∀ z, ea z = cohomologyRingMap (TopCat.ofHom a) z :=
    ⟨cohomologyRingEquiv (TopCat.ofHom a) (bijective_cohomologyMap_homeomorph K
      (Homeomorph.prodAssoc (MilnorJoin.Base Circle) Y F)), fun _ ↦ rfl⟩
  obtain ⟨p, hpC, hpX⟩ : ∃ p : Polynomial (CohomologyRing K (TopCat.of Y)) ≃ₐ[K]
      CohomologyRing K (TopCat.of (MilnorJoin.Base Circle × Y)),
      (∀ y, p (Polynomial.C y) = sndPull K Y (MilnorJoin.Base Circle) y) ∧
        p Polynomial.X = fstPull K Y (MilnorJoin.Base Circle) (cohomologyOf 2 (circleChern K)) :=
    ⟨circleProductRingEquiv K, circleProductRingEquiv_C K,
      (circleProductRingEquiv_X K).trans (cohomologyRingMap_of _ _ _).symm⟩
  obtain ⟨q, hqC, hqX⟩ : ∃ q : Polynomial (CohomologyRing K (TopCat.of (Y × F))) ≃ₐ[K]
      CohomologyRing K (TopCat.of (MilnorJoin.Base Circle × (Y × F))),
      (∀ y, q (Polynomial.C y) = sndPull K (Y × F) (MilnorJoin.Base Circle) y) ∧
        q Polynomial.X =
          fstPull K (Y × F) (MilnorJoin.Base Circle) (cohomologyOf 2 (circleChern K)) :=
    ⟨circleProductRingEquiv K, circleProductRingEquiv_C K,
      (circleProductRingEquiv_X K).trans (cohomologyRingMap_of _ _ _).symm⟩
  have s₁ (x : CohomologyRing K (TopCat.of F)) :
      ea (q (Polynomial.C (e (x ⊗ₜ 1)))) = sndPull K F (MilnorJoin.Base Circle × Y) x := by
    rw [hqC, h₁, hea, ← cohomologyRingMap_comp, ← cohomologyRingMap_comp]
    rfl
  have s₂ (b : CohomologyRing K (TopCat.of Y)) : ea (q (Polynomial.C (e (1 ⊗ₜ b)))) =
      fstPull K F (MilnorJoin.Base Circle × Y) (p (Polynomial.C b)) := by
    rw [hqC, h₂, hea, hpC, ← cohomologyRingMap_comp, ← cohomologyRingMap_comp,
      ← cohomologyRingMap_comp]
    rfl
  have s₃ : ea (q Polynomial.X) =
      fstPull K F (MilnorJoin.Base Circle × Y) (p Polynomial.X) := by
    rw [hqX, hea, hpX, ← cohomologyRingMap_comp, ← cohomologyRingMap_comp]
    rfl
  exact transport_tensorPolynomial (E.trans (q.trans ea)) p _ _ (fun x ↦ (congrArg (ea ∘ q)
    (hE₁ x)).trans (s₁ x)) (fun b ↦ (congrArg (ea ∘ q) (hEC b)).trans (s₂ b))
      ((congrArg (ea ∘ q) hEX).trans s₃)

/-- **The product property of the classifying space of a torus**: the cross product
`H^*(F; K) ⊗ H^*(BT; K) → H^*(BT × F; K)` is an isomorphism for every space `F`. -/
theorem hasTensorCohomology_torus (k : ℕ) :
    HasTensorCohomology K F (MilnorJoin.Base (Fin k → Circle)) := by
  have h : HasTensorCohomology K F (Fin k → MilnorJoin.Base Circle) := by
    induction k with
    | zero => exact hasTensorCohomology_of_contractible
    | succ k ih =>
      exact ih.circle_prod.of_homotopyEquiv (finSuccHomeomorph _ k).toHomotopyEquiv
  exact h.of_homotopyEquiv (torusClassifyingEquiv k)

end TopComb
