module

public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Prod
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import Mathlib.Algebra.DirectSum.Algebra

/-!
# The singular cohomology ring

For a space `X` and a commutative ring `K`, the direct sum `H^*(X; K) = ⨁ₙ Hⁿ(X; K)` of the singular
cohomology groups is an associative graded `K`-algebra under the cup product.

* `TopComb.CohomologyGroup K X n`: the group `Hⁿ(X; K)`;
* `TopComb.cohomologyCup`: the cup product `Hᵖ × H^q → Hⁿ`, `p + q = n`;
* `TopComb.CohomologyRing K X`: the graded ring `H^*(X; K)`, a `K`-algebra;
* `TopComb.cohomologyRingMap`: the algebra map of a continuous map, with functoriality, and
  `TopComb.cohomologyRingEquiv` for a map that is bijective on cohomology;
* `TopComb.commute_of_even`: classes of even degree are central;
* `TopComb.of_mul_of_comm`: graded commutativity.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory DirectSum TauCeti

universe w

namespace TopComb

variable (K : Type w) [CommRing K]

/-- The singular cohomology group `Hⁿ(X; K)`. -/
abbrev CohomologyGroup (X : TopCat.{w}) (n : ℕ) : Type w :=
  X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n

variable {K} {X Y Z : TopCat.{w}}

/-- The cup product `Hᵖ(X; K) × H^q(X; K) → Hⁿ(X; K)`, `p + q = n`. -/
def cohomologyCup {p q n : ℕ} (h : p + q = n) :
    CohomologyGroup K X p →ₗ[K] CohomologyGroup K X q →ₗ[K] CohomologyGroup K X n :=
  X.singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (λ_ (𝟙_ (ModuleCat.{w} K))).hom p q n h

/-- The unit class in `H⁰(X; K)`. -/
def cohomologyOne : CohomologyGroup K X 0 := X.singularCohomologyZeroOne (k := K)

/-- The map of a continuous map in degree `n`. -/
abbrev cohomologyMap (f : X ⟶ Y) (n : ℕ) : CohomologyGroup K Y n →ₗ[K] CohomologyGroup K X n :=
  (TopCat.singularCohomologyMap f n).hom

/-- The cup product is associative. -/
theorem cohomologyCup_assoc {p q r m m' n : ℕ} (h₁₂ : p + q = m) (h : m + r = n)
    (h₂₃ : q + r = m') (h' : p + m' = n) (a : CohomologyGroup K X p) (b : CohomologyGroup K X q)
    (c : CohomologyGroup K X r) :
    cohomologyCup h (cohomologyCup h₁₂ a b) c = cohomologyCup h' a (cohomologyCup h₂₃ b c) :=
  X.singularCup_assoc_unit K h₁₂ h h₂₃ h' a b c

/-- The unit class is a left unit. -/
theorem cohomologyCup_one_left {q : ℕ} (h : 0 + q = q) (b : CohomologyGroup K X q) :
    cohomologyCup h cohomologyOne b = b :=
  X.singularCup_singularCohomologyZeroOne_left h b

/-- The unit class is a right unit. -/
theorem cohomologyCup_one_right {p : ℕ} (h : p + 0 = p) (a : CohomologyGroup K X p) :
    cohomologyCup h a cohomologyOne = a :=
  X.singularCup_singularCohomologyZeroOne_right h a

/-- The cup product is graded commutative. -/
theorem cohomologyCup_comm {p q n : ℕ} (h : p + q = n) (h' : q + p = n) (a : CohomologyGroup K X p)
    (b : CohomologyGroup K X q) :
    cohomologyCup h' b a = ((-1 : ℤ) ^ (p * q)) • cohomologyCup h a b :=
  TopCat.singularCup_gradedComm_tensorUnit X K (IsCommMonObj.mul_comm (𝟙_ (ModuleCat.{w} K))) h a b

/-- Pullbacks preserve cup products. -/
theorem cohomologyMap_cup (f : X ⟶ Y) {p q n : ℕ} (h : p + q = n) (a : CohomologyGroup K Y p)
    (b : CohomologyGroup K Y q) :
    cohomologyMap f n (cohomologyCup h a b) =
      cohomologyCup h (cohomologyMap f p a) (cohomologyMap f q b) :=
  (TopCat.singularCup_naturality f K _ _ p q n h a b).symm

/-- Pullbacks preserve the unit class. -/
theorem cohomologyMap_one (f : X ⟶ Y) :
    cohomologyMap f 0 (cohomologyOne (K := K)) = cohomologyOne :=
  singularCohomologyMap_singularCohomologyZeroOne f

/-- Cup products in equal degrees agree in the graded monoid. -/
theorem gradedMk_cohomologyCup {p q n : ℕ} (h : p + q = n) (a : CohomologyGroup K X p)
    (b : CohomologyGroup K X q) :
    GradedMonoid.mk (A := CohomologyGroup K X) (p + q) (cohomologyCup rfl a b) =
      GradedMonoid.mk n (cohomologyCup h a b) := by
  subst h
  rfl

/-- The unit of the graded ring. -/
instance gOne : GradedMonoid.GOne (CohomologyGroup K X) := ⟨cohomologyOne⟩

/-- The product of the graded ring is the cup product. -/
instance gMul : GradedMonoid.GMul (CohomologyGroup K X) := ⟨fun a b ↦ cohomologyCup rfl a b⟩

/-- The cup product gives a graded monoid. -/
instance gMonoid : GradedMonoid.GMonoid (CohomologyGroup K X) where
  one_mul a := (gradedMk_cohomologyCup (zero_add _) _ _).trans
    (congrArg _ (cohomologyCup_one_left _ _))
  mul_one a := (gradedMk_cohomologyCup (add_zero _) _ _).trans
    (congrArg _ (cohomologyCup_one_right _ _))
  mul_assoc a b c := (gradedMk_cohomologyCup (add_assoc _ _ _) _ _).trans
    (congrArg _ (cohomologyCup_assoc rfl _ rfl rfl _ _ _))

/-- The cohomology groups form a graded ring. -/
instance gRing : GRing (CohomologyGroup K X) where
  mul_zero a := map_zero _
  zero_mul b := by
    change cohomologyCup rfl 0 b = 0
    rw [map_zero, LinearMap.zero_apply]
  mul_add a b c := map_add _ _ _
  add_mul a b c := by
    change cohomologyCup rfl (a + b) c = cohomologyCup rfl a c + cohomologyCup rfl b c
    rw [map_add, LinearMap.add_apply]
  natCast n := n • cohomologyOne
  natCast_zero := zero_smul _ _
  natCast_succ n := succ_nsmul _ _
  intCast n := n • cohomologyOne
  intCast_ofNat n := natCast_zsmul _ _
  intCast_negSucc_ofNat n := negSucc_zsmul _ _

/-- The structure map `K → H⁰(X; K)`, `r ↦ r · 1`. -/
def cohomologyUnit : K →+ CohomologyGroup K X 0 where
  toFun r := r • cohomologyOne
  map_zero' := zero_smul _ _
  map_add' _ _ := add_smul _ _ _

/-- The product with `r · 1` from the left is multiplication by `r`. -/
theorem cohomologyCup_unit_left (r : K) {q : ℕ} (h : 0 + q = q) (b : CohomologyGroup K X q) :
    cohomologyCup h (cohomologyUnit r) b = r • b := by
  change cohomologyCup h (r • cohomologyOne) b = r • b
  rw [map_smul, LinearMap.smul_apply, cohomologyCup_one_left]

/-- The product with `r · 1` from the right is multiplication by `r`. -/
theorem cohomologyCup_unit_right (r : K) {q : ℕ} (h : q + 0 = q) (b : CohomologyGroup K X q) :
    cohomologyCup h b (cohomologyUnit r) = r • b := by
  change cohomologyCup h b (r • cohomologyOne) = r • b
  rw [map_smul, cohomologyCup_one_right]

/-- The cohomology groups form a graded algebra over the coefficient ring. -/
instance gAlgebra : GAlgebra K (CohomologyGroup K X) where
  toFun := cohomologyUnit
  map_one := one_smul _ _
  map_mul r s := by
    refine Eq.trans ?_ (gradedMk_cohomologyCup (zero_add 0) _ _).symm
    refine congrArg _ (Eq.trans ?_ (cohomologyCup_unit_left r _ _).symm)
    exact mul_smul r s cohomologyOne
  commutes r x := by
    refine (gradedMk_cohomologyCup (zero_add _) _ _).trans
      (Eq.trans ?_ (gradedMk_cohomologyCup (add_zero _) _ _).symm)
    exact congrArg _ ((cohomologyCup_unit_left r _ _).trans (cohomologyCup_unit_right r _ _).symm)
  smul_def r x := by
    refine Eq.trans ?_ (gradedMk_cohomologyCup (zero_add _) _ _).symm
    exact congrArg (GradedMonoid.mk _) (cohomologyCup_unit_left r _ _).symm

variable (K X) in
/-- **The singular cohomology ring** `H^*(X; K) = ⨁ₙ Hⁿ(X; K)` with the cup product. -/
abbrev CohomologyRing : Type w := ⨁ n, CohomologyGroup K X n

/-- The class of degree `n` as an element of the cohomology ring. -/
abbrev cohomologyOf (n : ℕ) : CohomologyGroup K X n →ₗ[K] CohomologyRing K X :=
  DirectSum.lof K ℕ (CohomologyGroup K X) n

/-- The product of two homogeneous classes is their cup product. -/
theorem cohomologyOf_mul {p q n : ℕ} (h : p + q = n) (a : CohomologyGroup K X p)
    (b : CohomologyGroup K X q) :
    cohomologyOf p a * cohomologyOf q b = cohomologyOf n (cohomologyCup h a b) := by
  subst h
  exact DirectSum.of_mul_of a b

/-- The unit class gives the unit of the cohomology ring. -/
theorem cohomologyOf_one : cohomologyOf 0 (cohomologyOne (K := K) (X := X)) = 1 := rfl

/-- The cohomology ring is graded commutative. -/
theorem of_mul_of_comm {p q : ℕ} (a : CohomologyGroup K X p) (b : CohomologyGroup K X q) :
    cohomologyOf q b * cohomologyOf p a =
      ((-1 : ℤ) ^ (p * q)) • (cohomologyOf p a * cohomologyOf q b) := by
  rw [cohomologyOf_mul (n := p + q) (add_comm _ _), cohomologyOf_mul rfl,
    cohomologyCup_comm rfl, map_zsmul]

/-- Classes of even degree are central in the cohomology ring. -/
theorem commute_of_even {p : ℕ} (hp : Even p) (a : CohomologyGroup K X p)
    (x : CohomologyRing K X) : Commute x (cohomologyOf p a) := by
  induction x using DirectSum.induction_on with
  | zero => exact Commute.zero_left _
  | of q b =>
    change cohomologyOf q b * cohomologyOf p a = cohomologyOf p a * cohomologyOf q b
    rw [of_mul_of_comm, (hp.mul_right q).neg_one_pow, one_smul]
  | add x y hx hy => exact hx.add_left hy

/-- The map of a continuous map on classes of degree `n`, with values in the cohomology ring. -/
def cohomologyRingMapAux (f : X ⟶ Y) (n : ℕ) : CohomologyGroup K Y n →ₗ[K] CohomologyRing K X :=
  cohomologyOf n ∘ₗ cohomologyMap f n

/-- The degreewise pullback preserves the unit. -/
theorem cohomologyRingMapAux_one (f : X ⟶ Y) :
    cohomologyRingMapAux f 0 (cohomologyOne (K := K)) = 1 := by
  rw [cohomologyRingMapAux, LinearMap.comp_apply, cohomologyMap_one, cohomologyOf_one]

/-- The degreewise pullback preserves products. -/
theorem cohomologyRingMapAux_mul (f : X ⟶ Y) {p q : ℕ} (a : CohomologyGroup K Y p)
    (b : CohomologyGroup K Y q) :
    cohomologyRingMapAux f (p + q) (cohomologyCup rfl a b) =
      cohomologyRingMapAux f p a * cohomologyRingMapAux f q b :=
  (congrArg (cohomologyOf (p + q)) (cohomologyMap_cup f rfl a b)).trans
    (cohomologyOf_mul rfl _ _).symm

/-- **The ring map of a continuous map** `f^* : H^*(Y; K) → H^*(X; K)`. -/
def cohomologyRingMap (f : X ⟶ Y) : CohomologyRing K Y →ₐ[K] CohomologyRing K X :=
  DirectSum.toAlgebra K (CohomologyGroup K Y) (cohomologyRingMapAux f)
    (cohomologyRingMapAux_one f) (cohomologyRingMapAux_mul f)

/-- The ring map on a homogeneous class. -/
@[simp] theorem cohomologyRingMap_of (f : X ⟶ Y) (n : ℕ) (a : CohomologyGroup K Y n) :
    cohomologyRingMap f (cohomologyOf n a) = cohomologyOf n (cohomologyMap f n a) :=
  DirectSum.toModule_lof K n a

/-- The components of the image under the ring map. -/
@[simp] theorem cohomologyRingMap_apply (f : X ⟶ Y) (x : CohomologyRing K Y) (n : ℕ) :
    cohomologyRingMap f x n = cohomologyMap f n (x n) := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | of m a =>
    change cohomologyRingMap f (cohomologyOf m a) n = _
    rw [cohomologyRingMap_of]
    by_cases h : m = n
    · subst h
      exact (DirectSum.of_eq_same _ _).trans (congrArg _ (DirectSum.of_eq_same _ _).symm)
    · refine (DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)).trans ?_
      rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add]

/-- Pullbacks are functorial. -/
theorem cohomologyMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (a : CohomologyGroup K Z n) :
    cohomologyMap (f ≫ g) n a = cohomologyMap f n (cohomologyMap g n a) :=
  ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp f g n) a

/-- The pullback along the identity is the identity. -/
theorem cohomologyMap_id (n : ℕ) (a : CohomologyGroup K X n) :
    cohomologyMap (𝟙 X) n a = a :=
  ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id X n) a

/-- The ring map of a composition. -/
theorem cohomologyRingMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : CohomologyRing K Z) :
    cohomologyRingMap (f ≫ g) x = cohomologyRingMap f (cohomologyRingMap g x) :=
  DFinsupp.ext fun n ↦ by
    change cohomologyRingMap (f ≫ g) x n = cohomologyRingMap f (cohomologyRingMap g x) n
    rw [cohomologyRingMap_apply, cohomologyRingMap_apply, cohomologyRingMap_apply,
      cohomologyMap_comp]

/-- The ring map of the identity. -/
@[simp] theorem cohomologyRingMap_id (x : CohomologyRing K X) : cohomologyRingMap (𝟙 X) x = x :=
  DFinsupp.ext fun _ ↦ (cohomologyRingMap_apply _ _ _).trans (cohomologyMap_id _ _)

/-- A map that is bijective on every cohomology group is bijective on cohomology rings. -/
theorem bijective_cohomologyRingMap (f : X ⟶ Y)
    (hf : ∀ n, Function.Bijective (cohomologyMap (K := K) f n)) :
    Function.Bijective (cohomologyRingMap (K := K) f) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ DFinsupp.ext fun n ↦ (hf n).1 ?_
    have := (cohomologyRingMap_apply f x n).symm.trans
      (congrArg (fun y : CohomologyRing K X ↦ y n) hx)
    exact this.trans (map_zero _).symm
  · intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | of n b =>
      obtain ⟨a, rfl⟩ := (hf n).2 b
      exact ⟨cohomologyOf n a, cohomologyRingMap_of f n a⟩
    | add y z hy hz =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨b, rfl⟩ := hz
      exact ⟨a + b, map_add _ _ _⟩

/-- The isomorphism of cohomology rings given by a map that is bijective on cohomology. -/
def cohomologyRingEquiv (f : X ⟶ Y)
    (hf : ∀ n, Function.Bijective (cohomologyMap (K := K) f n)) :
    CohomologyRing K Y ≃ₐ[K] CohomologyRing K X :=
  AlgEquiv.ofBijective (cohomologyRingMap f) (bijective_cohomologyRingMap f hf)

/-- The isomorphism of cohomology rings is the pullback. -/
@[simp] theorem cohomologyRingEquiv_apply (f : X ⟶ Y)
    (hf : ∀ n, Function.Bijective (cohomologyMap (K := K) f n)) (x : CohomologyRing K Y) :
    cohomologyRingEquiv f hf x = cohomologyRingMap f x := rfl

end TopComb
