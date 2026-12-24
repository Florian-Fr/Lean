module

public import TopComb.Cech.CupConnecting
public import TopComb.Cech.Bockstein
public import TopComb.Algebra.BorelProjectiveGenerator

/-!
# The Čech cohomology ring and cohomology projective spaces

For a space `X` and a commutative ring `R` the direct sum `Ȟ^*(X; R) = ⨁ₙ Ȟⁿ(X; R)` of the Čech
cohomology groups is an associative graded `R`-algebra under the cup product.

* `TopComb.Cech.CohomologyGroup R X n`: the group `Ȟⁿ(X; R)`;
* `TopComb.Cech.CohomologyRing R X`: the graded ring `Ȟ^*(X; R)`;
* `TopComb.Cech.cohomologyRingMap`: the algebra map of a continuous map;
* `TopComb.Cech.IsCohomologyProjectiveSpace R X h n`: the graded ring `Ȟ^*(X; R)` is isomorphic to
  `R[a]/(aʰ⁺¹)` with `deg a = n`. For `R = ℤ_p` this is `X ∼_p Pʰ(n)`, for `R = ℤ` it is
  `X ∼_ℤ Pʰ(n)` in G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
  Press, 1972), pp. 378 and 393.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum Set

universe u v

namespace TopComb.Cech

section Ring

variable (R : Type v) [CommRing R] (X : Type u) [TopologicalSpace X]

/-- The Čech cohomology group `Ȟⁿ(X; R)`. -/
abbrev CohomologyGroup (n : ℕ) : Type (max u v) :=
  cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{v, u} R) n

variable {R X}

/-- The cup product `Ȟᵖ(X; R) × Ȟ^q(X; R) → Ȟⁿ(X; R)`, `p + q = n`. -/
abbrev ringCup {p q n : ℕ} (h : p + q = n) :
    CohomologyGroup R X p →ₗ[R] CohomologyGroup R X q →ₗ[R] CohomologyGroup R X n :=
  cup (Smith.smulPairing R (Smith.fieldCoeff.{v, u} R)) (empty_subset _) h

/-- The cup product on `Ȟ^*(X; R)` is associative. -/
theorem ringCup_assoc {p q r m m' n : ℕ} (h₁₂ : p + q = m) (h : m + r = n)
    (h₂₃ : q + r = m') (h' : p + m' = n) (a : CohomologyGroup R X p) (b : CohomologyGroup R X q)
    (c : CohomologyGroup R X r) :
    ringCup h (ringCup h₁₂ a b) c = ringCup h' a (ringCup h₂₃ b c) :=
  cup_assoc _ _ _ _ _ _ _ _ (fun a b c => by
    apply ULift.ext
    exact mul_assoc _ _ _) _ _ _ _ _ _ _

/-- The class `1` is a left unit for the cup product. -/
theorem ringCup_one_left {q : ℕ} (h : 0 + q = q) (b : CohomologyGroup R X q) :
    ringCup h (one PUnit.{1} X R) b = b :=
  one_cup b

/-- The class `1` is a right unit for the cup product. -/
theorem ringCup_one_right {p : ℕ} (h : p + 0 = p) (a : CohomologyGroup R X p) :
    ringCup h a (one PUnit.{1} X R) = a :=
  cup_one a

/-- Cup products in equal degrees agree in the graded monoid. -/
theorem gradedMk_ringCup {p q n : ℕ} (h : p + q = n) (a : CohomologyGroup R X p)
    (b : CohomologyGroup R X q) :
    GradedMonoid.mk (A := CohomologyGroup R X) (p + q) (ringCup rfl a b) =
      GradedMonoid.mk n (ringCup h a b) := by
  subst h
  rfl

/-- The unit of the graded ring. -/
instance gOne : GradedMonoid.GOne (CohomologyGroup R X) := ⟨one PUnit.{1} X R⟩

/-- The product of the graded ring is the cup product. -/
instance gMul : GradedMonoid.GMul (CohomologyGroup R X) := ⟨fun a b => ringCup rfl a b⟩

/-- The cup product gives a graded monoid. -/
instance gMonoid : GradedMonoid.GMonoid (CohomologyGroup R X) where
  one_mul a := (gradedMk_ringCup (zero_add _) _ _).trans (congrArg _ (ringCup_one_left _ _))
  mul_one a := (gradedMk_ringCup (add_zero _) _ _).trans (congrArg _ (ringCup_one_right _ _))
  mul_assoc a b c := (gradedMk_ringCup (add_assoc _ _ _) _ _).trans
    (congrArg _ (ringCup_assoc rfl _ rfl rfl _ _ _))

/-- The cohomology groups form a graded ring. -/
instance gRing : GRing (CohomologyGroup R X) where
  mul_zero a := map_zero _
  zero_mul b := by
    change ringCup rfl 0 b = 0
    rw [map_zero, LinearMap.zero_apply]
  mul_add a b c := map_add _ _ _
  add_mul a b c := by
    change ringCup rfl (a + b) c = ringCup rfl a c + ringCup rfl b c
    rw [map_add, LinearMap.add_apply]
  natCast n := n • one PUnit.{1} X R
  natCast_zero := zero_smul _ _
  natCast_succ n := succ_nsmul _ _
  intCast n := n • one PUnit.{1} X R
  intCast_ofNat n := natCast_zsmul _ _
  intCast_negSucc_ofNat n := negSucc_zsmul _ _

/-- The structure map `R → Ȟ⁰(X; R)`, `r ↦ r · 1`. -/
def ringUnit : R →+ CohomologyGroup R X 0 where
  toFun r := r • one PUnit.{1} X R
  map_zero' := zero_smul _ _
  map_add' _ _ := add_smul _ _ _

/-- The product with the class `r · 1` from the left is multiplication by `r`. -/
theorem ringCup_unit_left (r : R) {q : ℕ} (h : 0 + q = q) (b : CohomologyGroup R X q) :
    ringCup h (ringUnit r) b = r • b := by
  change ringCup h (r • one PUnit.{1} X R) b = r • b
  rw [map_smul, LinearMap.smul_apply, ringCup_one_left]

/-- The product with the class `r · 1` from the right is multiplication by `r`. -/
theorem ringCup_unit_right (r : R) {q : ℕ} (h : q + 0 = q) (b : CohomologyGroup R X q) :
    ringCup h b (ringUnit r) = r • b := by
  change ringCup h b (r • one PUnit.{1} X R) = r • b
  rw [map_smul, ringCup_one_right]

/-- The cohomology groups form a graded algebra over the coefficient ring. -/
instance gAlgebra : GAlgebra R (CohomologyGroup R X) where
  toFun := ringUnit
  map_one := one_smul _ _
  map_mul r s := by
    refine Eq.trans ?_ (gradedMk_ringCup (zero_add 0) _ _).symm
    refine congrArg _ (Eq.trans ?_ (ringCup_unit_left r _ _).symm)
    exact mul_smul r s (one PUnit.{1} X R)
  commutes r x := by
    refine (gradedMk_ringCup (zero_add _) _ _).trans
      (Eq.trans ?_ (gradedMk_ringCup (add_zero _) _ _).symm)
    exact congrArg _ ((ringCup_unit_left r _ _).trans (ringCup_unit_right r _ _).symm)
  smul_def r x := by
    refine Eq.trans ?_ (gradedMk_ringCup (zero_add _) _ _).symm
    exact congrArg (GradedMonoid.mk _) (ringCup_unit_left r _ _).symm

variable (R X) in
/-- **The Čech cohomology ring** `Ȟ^*(X; R) = ⨁ₙ Ȟⁿ(X; R)` with the cup product. -/
abbrev CohomologyRing : Type (max u v) := ⨁ n, CohomologyGroup R X n

/-- The product of two homogeneous classes is their cup product. -/
theorem of_mul_of_eq {p q n : ℕ} (h : p + q = n) (a : CohomologyGroup R X p)
    (b : CohomologyGroup R X q) :
    (DirectSum.of (CohomologyGroup R X) p a * DirectSum.of (CohomologyGroup R X) q b :
      CohomologyRing R X) = DirectSum.of (CohomologyGroup R X) n (ringCup h a b) := by
  subst h
  exact DirectSum.of_mul_of a b

/-- The unit of the cohomology ring is the class `1` of degree `0`. -/
theorem of_one : DirectSum.of (CohomologyGroup R X) 0 (one PUnit.{1} X R) = 1 := rfl

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The map `f^* : Ȟⁿ(Y; R) → Ȟⁿ(X; R)` of a continuous map `f : X → Y`. -/
abbrev groupMap {f : X → Y} (hf : Continuous f) (n : ℕ) :
    CohomologyGroup R Y n →ₗ[R] CohomologyGroup R X n :=
  (cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) n hf (fun _ _ => rfl) (empty_subset _)).hom

/-- The homomorphism `f^*` of a map `f` preserves cup products. -/
theorem groupMap_cup {f : X → Y} (hf : Continuous f) {p q n : ℕ} (h : p + q = n)
    (a : CohomologyGroup R Y p) (b : CohomologyGroup R Y q) :
    groupMap hf n (ringCup h a b) = ringCup h (groupMap hf p a) (groupMap hf q b) :=
  cohomologyMap_cup hf _ _ _ _ _ _ _ h a b

/-- The homomorphism `f^*` of a map `f` preserves the class `1`. -/
theorem groupMap_one {f : X → Y} (hf : Continuous f) :
    groupMap hf 0 (one PUnit.{1} Y R) = one PUnit.{1} X R := by
  let 𝒰 : GCovering PUnit.{1} Y := Classical.arbitrary _
  have hp := GCovering.isProjectionAlong_comapProjection hf (fun (_ : PUnit.{1}) (_ : X) => rfl) 𝒰
  rw [← toCohomology_unitClass 𝒰]
  refine (toCohomology_cohomologyMap_apply hf (fun _ _ => rfl) hp (empty_subset _) _).trans ?_
  exact (congrArg _ (Smith.cohomologyMap_unitClass _ _ _ _)).trans (toCohomology_unitClass _)

/-- Functoriality: `(g ∘ f)^* = f^* ∘ g^*`. -/
theorem groupMap_comp {f : X → Y} (hf : Continuous f) {g : Y → Z} (hg : Continuous g)
    (hgf : Continuous (g ∘ f)) {n : ℕ} (x : CohomologyGroup R Z n) :
    groupMap hgf n x = groupMap hf n (groupMap hg n x) := by
  have h := cohomologyMap_comp (k := .rel) (M := Smith.fieldCoeff.{v, u} R) (n := n)
    (G := PUnit.{1})
    (A := (∅ : Set X)) (B := (∅ : Set Y)) (C := (∅ : Set Z)) hf (fun _ _ => rfl) hg
    (fun _ _ => rfl) hgf (fun _ _ => rfl) (empty_subset _) (empty_subset _) (empty_subset _)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x

/-- The identity map induces the identity. -/
theorem groupMap_id (h : Continuous (id : X → X)) {n : ℕ} (x : CohomologyGroup R X n) :
    groupMap h n x = x := by
  have h := cohomologyMap_id (G := PUnit.{1}) (X := X) (k := .rel) (A := ∅)
    (M := Smith.fieldCoeff.{v, u} R) (n := n) h
    (fun _ _ => rfl) (empty_subset _)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x

/-- The map of a continuous map on classes of degree `n`, with values in the cohomology ring. -/
def cohomologyRingMapAux {f : X → Y} (hf : Continuous f) (n : ℕ) :
    CohomologyGroup R Y n →ₗ[R] CohomologyRing R X :=
  DirectSum.lof R ℕ (CohomologyGroup R X) n ∘ₗ groupMap hf n

/-- **The ring map of a continuous map** `f^* : Ȟ^*(Y; R) → Ȟ^*(X; R)`. -/
def cohomologyRingMap {f : X → Y} (hf : Continuous f) :
    CohomologyRing R Y →ₐ[R] CohomologyRing R X :=
  DirectSum.toAlgebra R (CohomologyGroup R Y) (cohomologyRingMapAux hf)
    (congrArg (DirectSum.of (CohomologyGroup R X) 0) (groupMap_one hf))
    fun {p q} a b => (congrArg (DirectSum.of (CohomologyGroup R X) (p + q))
      (groupMap_cup hf rfl a b)).trans (of_mul_of_eq rfl _ _).symm

/-- The ring homomorphism `f^*` on a class of degree `n`. -/
theorem cohomologyRingMap_of {f : X → Y} (hf : Continuous f) (n : ℕ)
    (a : CohomologyGroup R Y n) :
    cohomologyRingMap hf (DirectSum.of (CohomologyGroup R Y) n a) =
      DirectSum.of (CohomologyGroup R X) n (groupMap hf n a) :=
  DirectSum.toModule_lof R n a

/-- The components of the image under the ring map. -/
theorem cohomologyRingMap_apply {f : X → Y} (hf : Continuous f) (x : CohomologyRing R Y) (n : ℕ) :
    cohomologyRingMap hf x n = groupMap hf n (x n) := by
  classical
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | of m a =>
    rw [cohomologyRingMap_of]
    by_cases h : n = m
    · subst h
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h, DirectSum.of_eq_of_ne _ _ _ h, map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hx, hy]

/-- Functoriality of the ring homomorphisms: `(g ∘ f)^* = f^* ∘ g^*`. -/
theorem cohomologyRingMap_comp {f : X → Y} (hf : Continuous f) {g : Y → Z} (hg : Continuous g)
    (hgf : Continuous (g ∘ f)) (x : CohomologyRing R Z) :
    cohomologyRingMap hgf x = cohomologyRingMap hf (cohomologyRingMap hg x) :=
  DFinsupp.ext fun n => by
    rw [cohomologyRingMap_apply, cohomologyRingMap_apply, cohomologyRingMap_apply,
      groupMap_comp hf hg hgf]

/-- If `f^*` is onto in every degree, it is onto on the cohomology rings. -/
theorem surjective_cohomologyRingMap {f : X → Y} (hf : Continuous f)
    (h : ∀ n, Function.Surjective (groupMap (R := R) hf n)) :
    Function.Surjective (cohomologyRingMap (R := R) hf) := fun y => by
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of n a =>
    obtain ⟨b, rfl⟩ := h n a
    exact ⟨_, cohomologyRingMap_of hf n b⟩
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩

end Ring

section Projective

/-- **Cohomology projective spaces** (Bredon, *Introduction to Compact Transformation Groups*,
pp. 378 and 393): the Čech cohomology ring of `X` with coefficients in `R` is, as a graded ring,
`R[a]/(aʰ⁺¹)` with `deg a = n`. That is, there are `a ∈ Ȟⁿ(X; R)` and an isomorphism of
`R`-algebras `R[a]/(aʰ⁺¹) ≅ Ȟ^*(X; R)` that takes the generator to `a`. For `R = ℤ_p` this is
`X ∼_p Pʰ(n)` and for `R = ℤ` it is `X ∼_ℤ Pʰ(n)`. -/
def IsCohomologyProjectiveSpace (R : Type v) [CommRing R] (X : Type u) [TopologicalSpace X]
    (h n : ℕ) : Prop :=
  IsTruncatedPolynomial R (CohomologyGroup R X) h n

end Projective

end TopComb.Cech
