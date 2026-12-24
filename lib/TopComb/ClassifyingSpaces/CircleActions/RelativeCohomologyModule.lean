module

public import TopComb.ClassifyingSpaces.Circle.CohomologyRing
public import TopComb.ClassifyingSpaces.CircleActions.SpecializationModules
public import TopComb.Cohomology.PairLocalization
public import Mathlib.Algebra.Module.GradedModule

/-!
# The total cohomology of a pair as a module over the cohomology ring

For a pair `P = (X, A)` of spaces and a commutative ring `K` the total relative cohomology
`H^*(X, A; K) = ⨁ₙ Hⁿ(X, A; K)` is a module over the cohomology ring `H^*(X; K)` with the cup
product. The long exact sequence of the pair becomes an exact triangle.

* `TopComb.PairCohomology.Total`: the total relative cohomology with its module structure;
* `TopComb.PairCohomology.forget`, `TopComb.PairCohomology.delta`: the maps
  `H^*(X, A) → H^*(X)` and `H^*(A) → H^*(X, A)`, and `TopComb.PairCohomology.exact_forget`,
  `TopComb.PairCohomology.exact_restrict`, `TopComb.PairCohomology.exact_delta`;
* `TopComb.PairCohomology.map`: the maps induced by maps of pairs;
* `TopComb.PairCohomology.smul_delta_of_even`: the connecting map is linear for classes of even
  degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti DirectSum MonoidalCategory

namespace TopComb.PairCohomology

/-- The relative singular cohomology group `Hⁿ(X, A; K)`. -/
abbrev Group (K : Type) [CommRing K] (P : TopPair.{0}) (n : ℕ) : Type :=
  P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n

/-- The total relative cohomology `H^*(X, A; K) = ⨁ₙ Hⁿ(X, A; K)`. -/
abbrev Total (K : Type) [CommRing K] (P : TopPair.{0}) : Type :=
  ⨁ n, Group K P n

variable {K : Type} [CommRing K] {P Q R : TopPair.{0}}

/-- A relative class of degree `n` as an element of the total relative cohomology. -/
abbrev of (n : ℕ) : Group K P n →ₗ[K] Total K P :=
  DirectSum.lof K ℕ (Group K P) n

/-- The cup product `Hᵖ(X; K) × H^q(X, A; K) → Hⁿ(X, A; K)`, `p + q = n`. -/
def cup {p q n : ℕ} (h : p + q = n) :
    CohomologyGroup K P.fst p →ₗ[K] Group K P q →ₗ[K] Group K P n :=
  P.singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv (λ_ (𝟙_ (ModuleCat.{0} K))).hom p q n h

/-- The relative cup product is associative. -/
theorem cup_assoc {p q r m m' n : ℕ} (h₁₂ : p + q = m) (h : m + r = n) (h₂₃ : q + r = m')
    (h' : p + m' = n) (a : CohomologyGroup K P.fst p) (b : CohomologyGroup K P.fst q)
    (c : Group K P r) : cup h (cohomologyCup h₁₂ a b) c = cup h' a (cup h₂₃ b c) :=
  P.singularCup_assoc K (by monoidal) (by monoidal) h₁₂ h h₂₃ h' a b c

/-- The unit class acts as the identity on relative classes. -/
theorem cup_one {q : ℕ} (h : 0 + q = q) (b : Group K P q) : cup h cohomologyOne b = b := by
  rw [cohomologyOne, TopCat.singularCohomologyZeroOne_def]
  exact P.singularCup_constSingularCocycle_left K (M := 𝟙_ (ModuleCat.{0} K)) (η := 𝟙 _)
    (by monoidal) (by monoidal) h b

/-- Relative cup products in equal degrees agree in the graded module. -/
theorem gradedMk_cup {p q n : ℕ} (h : p + q = n) (a : CohomologyGroup K P.fst p)
    (b : Group K P q) :
    GradedMonoid.mk (A := Group K P) (p + q) (cup rfl a b) = GradedMonoid.mk n (cup h a b) := by
  subst h
  rfl

/-- The relative cohomology groups form a graded module over the graded cohomology ring. -/
instance gmodule : Gmodule (CohomologyGroup K P.fst) (Group K P) where
  smul a b := cup rfl a b
  one_smul b := (gradedMk_cup (zero_add _) _ _).trans
    (congrArg (GradedMonoid.mk _) (cup_one _ _))
  mul_smul a b c := (gradedMk_cup (add_assoc _ _ _) _ _).trans
    (congrArg (GradedMonoid.mk _) (cup_assoc rfl _ rfl rfl _ _ _))
  smul_add a b c := map_add _ _ _
  smul_zero a := map_zero _
  add_smul a b c := by
    change cup rfl (a + b) c = cup rfl a c + cup rfl b c
    rw [map_add, LinearMap.add_apply]
  zero_smul b := by
    change cup rfl 0 b = 0
    rw [map_zero, LinearMap.zero_apply]

/-- The action of a homogeneous class on a homogeneous relative class is the cup product. -/
theorem cohomologyOf_smul_of {p q n : ℕ} (h : p + q = n) (a : CohomologyGroup K P.fst p)
    (b : Group K P q) : cohomologyOf p a • of q b = of n (cup h a b) := by
  subst h
  exact Gmodule.of_smul_of _ _ a b

/-- The actions of the coefficient ring and of the cohomology ring are compatible. -/
instance scalarTower : IsScalarTower K (CohomologyRing K P.fst) (Total K P) :=
  ⟨fun k a x ↦ by
    induction x using DirectSum.induction_on with
    | zero => rw [smul_zero, smul_zero, smul_zero]
    | add x y hx hy => rw [smul_add, hx, hy, smul_add, smul_add]
    | of q b =>
      change (k • a) • of q b = k • (a • of q b)
      induction a using DirectSum.induction_on with
      | zero => rw [smul_zero, zero_smul, smul_zero]
      | add x y hx hy => rw [smul_add, add_smul, hx, hy, add_smul, smul_add]
      | of p a =>
        change (k • cohomologyOf p a) • of q b = k • (cohomologyOf p a • of q b)
        rw [← map_smul (cohomologyOf p) k a, cohomologyOf_smul_of rfl, cohomologyOf_smul_of rfl,
          map_smul, LinearMap.smul_apply, map_smul]⟩

/-- The actions of the cohomology ring and of the coefficient ring commute. -/
instance smulCommClass : SMulCommClass (CohomologyRing K P.fst) K (Total K P) :=
  ⟨fun a k x ↦ by
    rw [← smul_one_smul (CohomologyRing K P.fst) k x, ← mul_smul, mul_smul_one, smul_assoc]⟩

/-! ### The exact triangle -/

section Triangle

variable (K P)

/-- The map `H^*(X, A; K) → H^*(X; K)`. -/
def forget : Total K P →ₗ[K] CohomologyRing K P.fst :=
  DirectSum.toModule K ℕ _ fun n ↦
    cohomologyOf n ∘ₗ PairLocalization.forget (ModuleCat.of K K) P n

/-- The connecting map `H^*(A; K) → H^*(X, A; K)`, which raises degrees by one. -/
def delta : CohomologyRing K P.snd →ₗ[K] Total K P :=
  DirectSum.toModule K ℕ _ fun n ↦
    of (n + 1) ∘ₗ PairLocalization.delta (ModuleCat.of K K) P n

variable {K P}

/-- The map `H^*(X, A; K) → H^*(X; K)` on a homogeneous class. -/
@[simp] theorem forget_of (n : ℕ) (x : Group K P n) :
    forget K P (of n x) = cohomologyOf n (PairLocalization.forget (ModuleCat.of K K) P n x) :=
  DirectSum.toModule_lof K n x

/-- The connecting map on a homogeneous class. -/
@[simp] theorem delta_of (n : ℕ) (x : CohomologyGroup K P.snd n) :
    delta K P (cohomologyOf n x) =
      of (n + 1) (PairLocalization.delta (ModuleCat.of K K) P n x) :=
  DirectSum.toModule_lof K n x

/-- Two additive maps on a direct sum over `ℕ` that agree on homogeneous elements are equal; the
elementwise form. -/
theorem directSum_ext_apply {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)]
    {N : Type} [AddCommGroup N] (f g : (⨁ n, M n) →+ N)
    (h : ∀ n (x : M n), f (DirectSum.lof K ℕ M n x) = g (DirectSum.lof K ℕ M n x)) (x : ⨁ n, M n) :
    f x = g x := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of n x => exact h n x
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The components of the image in absolute cohomology. -/
theorem forget_apply (x : Total K P) (n : ℕ) :
    forget K P x n = PairLocalization.forget (ModuleCat.of K K) P n (x n) := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | of m a =>
    change forget K P (of m a) n = _
    rw [forget_of]
    by_cases h : m = n
    · subst h
      exact (DirectSum.of_eq_same _ _).trans (congrArg _ (DirectSum.of_eq_same _ _).symm)
    · refine (DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)).trans ?_
      rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add]

/-- The components of the image under the connecting map. -/
theorem delta_apply_succ (x : CohomologyRing K P.snd) (n : ℕ) :
    delta K P x (n + 1) = PairLocalization.delta (ModuleCat.of K K) P n (x n) := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | of m a =>
    change delta K P (cohomologyOf m a) (n + 1) = _
    rw [delta_of]
    by_cases h : m = n
    · subst h
      exact (DirectSum.of_eq_same _ _).trans (congrArg _ (DirectSum.of_eq_same _ _).symm)
    · refine (DirectSum.of_eq_of_ne _ _ _ fun he ↦ h (Nat.succ_injective he).symm).trans ?_
      rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add]

/-- An element of a direct sum lies in the range of a homomorphism if its homogeneous parts do. -/
theorem mem_range_of_components {M : Type} [AddCommGroup M] {N : ℕ → Type}
    [∀ n, AddCommGroup (N n)] (f : M →+ ⨁ n, N n) (y : ⨁ n, N n)
    (h : ∀ n, DirectSum.of N n (y n) ∈ f.range) : y ∈ f.range := by
  classical
  rw [← DirectSum.sum_support_of y]
  exact sum_mem fun n _ ↦ h n

/-- Exactness of `H^*(X, A) → H^*(X) → H^*(A)`. -/
theorem exact_forget :
    Function.Exact (forget K P) (cohomologyRingMap (K := K) P.map) := by
  intro x
  constructor
  · intro hx
    refine mem_range_of_components (forget K P).toAddMonoidHom x fun n ↦ ?_
    have h : cohomologyMap P.map n (x n) = 0 := by
      rw [← cohomologyRingMap_apply, hx, DirectSum.zero_apply]
    obtain ⟨y, hy⟩ := PairLocalization.lift_forget h
    exact ⟨of n y, (forget_of n y).trans (congrArg _ hy)⟩
  · rintro ⟨y, rfl⟩
    refine DFinsupp.ext fun n ↦ ?_
    refine (cohomologyRingMap_apply _ _ _).trans ?_
    rw [forget_apply]
    exact PairLocalization.restrict_forget _

/-- Exactness of `H^*(X) → H^*(A) → H^*(X, A)`. -/
theorem exact_restrict :
    Function.Exact (cohomologyRingMap (K := K) P.map) (delta K P) := by
  intro x
  constructor
  · intro hx
    refine mem_range_of_components (cohomologyRingMap (K := K) P.map).toRingHom.toAddMonoidHom x
      fun n ↦ ?_
    have h : PairLocalization.delta (ModuleCat.of K K) P n (x n) = 0 := by
      rw [← delta_apply_succ, hx, DirectSum.zero_apply]
    obtain ⟨y, hy⟩ := PairLocalization.lift_restrict h
    exact ⟨cohomologyOf n y, (cohomologyRingMap_of _ n y).trans (congrArg _ hy)⟩
  · rintro ⟨y, rfl⟩
    refine directSum_ext_apply (K := K) ((delta K P).toAddMonoidHom.comp
      (cohomologyRingMap (K := K) P.map).toRingHom.toAddMonoidHom) 0 (fun n z ↦ ?_) y
    change delta K P (cohomologyRingMap P.map (cohomologyOf n z)) = 0
    rw [cohomologyRingMap_of, delta_of]
    exact (congrArg _ (PairLocalization.delta_restrict z)).trans (map_zero _)

/-- Exactness of `H^*(A) → H^*(X, A) → H^*(X)`. -/
theorem exact_delta : Function.Exact (delta K P) (forget K P) := by
  intro x
  constructor
  · intro hx
    refine mem_range_of_components (delta K P).toAddMonoidHom x fun n ↦ ?_
    have h : PairLocalization.forget (ModuleCat.of K K) P n (x n) = 0 := by
      rw [← forget_apply, hx, DirectSum.zero_apply]
    cases n with
    | zero =>
      rw [PairLocalization.forget_zero_inj h, map_zero]
      exact zero_mem _
    | succ n =>
      obtain ⟨y, hy⟩ := PairLocalization.lift_delta h
      exact ⟨cohomologyOf n y, (delta_of n y).trans (congrArg _ hy)⟩
  · rintro ⟨y, rfl⟩
    refine directSum_ext_apply (K := K) ((forget K P).toAddMonoidHom.comp
      (delta K P).toAddMonoidHom) 0 (fun n z ↦ ?_) y
    change forget K P (delta K P (cohomologyOf n z)) = 0
    rw [delta_of, forget_of]
    have h₀ {S : ShortComplex (ModuleCat.{0} K)} (_ : S.Exact) : S.f ≫ S.g = 0 := S.zero
    exact (congrArg _ (ConcreteCategory.congr_hom (h₀ (P.singularCohomology_exact_relative
      (ModuleCat.of K K) K (ModuleCat.of K K) n _ rfl)) z)).trans (map_zero _)

/-- The map `H^*(X, A) → H^*(X)` is linear over `H^*(X)`. -/
theorem forget_smul (a : CohomologyRing K P.fst) (x : Total K P) :
    forget K P (a • x) = a * forget K P x := by
  induction x using DirectSum.induction_on with
  | zero => rw [smul_zero, map_zero, mul_zero]
  | add x y hx hy => rw [smul_add, map_add, map_add, mul_add, hx, hy]
  | of q b =>
    change forget K P (a • of q b) = a * forget K P (of q b)
    induction a using DirectSum.induction_on with
    | zero => rw [zero_smul, map_zero, zero_mul]
    | add x y hx hy => rw [add_smul, map_add, add_mul, hx, hy]
    | of p a =>
      change forget K P (cohomologyOf p a • _) = cohomologyOf p a * _
      rw [cohomologyOf_smul_of rfl, forget_of, forget_of, cohomologyOf_mul rfl]
      exact congrArg _ (TopPair.singularCohomologyπ_singularCup K P _ _ _ _ _ rfl _ _)

/-- **The connecting map is linear for classes of even degree**: `a • δ(y) = δ(a|_A · y)`. -/
theorem smul_delta_of_even {p : ℕ} (hp : Even p) (a : CohomologyGroup K P.fst p)
    (y : CohomologyRing K P.snd) : cohomologyOf p a • delta K P y =
      delta K P (cohomologyRingMap P.map (cohomologyOf p a) * y) := by
  refine directSum_ext_apply (K := K)
    (((DistribSMul.toAddMonoidHom _ (cohomologyOf p a))).comp (delta K P).toAddMonoidHom)
    ((delta K P).toAddMonoidHom.comp
      (AddMonoidHom.mulLeft (cohomologyRingMap P.map (cohomologyOf p a)))) (fun q b ↦ ?_) y
  change cohomologyOf p a • delta K P (cohomologyOf q b) =
    delta K P (cohomologyRingMap P.map (cohomologyOf p a) * cohomologyOf q b)
  rw [delta_of, cohomologyRingMap_of, cohomologyOf_mul rfl, delta_of,
    cohomologyOf_smul_of (q := q + 1) (n := p + q + 1) rfl]
  refine congrArg _ ?_
  have he := TopPair.singularCohomologyδ_singularCup K P (λ_ (𝟙_ (ModuleCat.{0} K))).inv
    (λ_ (𝟙_ (ModuleCat.{0} K))).hom rfl rfl rfl rfl a b
  rw [hp.neg_one_pow, one_smul] at he
  exact he.symm

/-- For a pair over a space `B` without cohomology in odd degrees the connecting map is linear over
`H^*(B; K)`. -/
theorem smul_delta_of_odd_eq_zero {B : TopCat.{0}} (p : P.fst ⟶ B)
    (hB : ∀ n, Odd n → Subsingleton (CohomologyGroup K B n)) (r : CohomologyRing K B)
    (y : CohomologyRing K P.snd) : cohomologyRingMap p r • delta K P y =
      delta K P (cohomologyRingMap (P.map ≫ p) r * y) := by
  refine directSum_ext_apply (K := K)
    (((AddMonoidHom.flip (smulAddHom (CohomologyRing K P.fst) (Total K P))) (delta K P y)).comp
      (cohomologyRingMap (K := K) p).toRingHom.toAddMonoidHom)
    ((delta K P).toAddMonoidHom.comp ((AddMonoidHom.mulRight y).comp
      (cohomologyRingMap (K := K) (P.map ≫ p)).toRingHom.toAddMonoidHom)) (fun n a ↦ ?_) r
  change cohomologyRingMap p (cohomologyOf n a) • delta K P y =
    delta K P (cohomologyRingMap (P.map ≫ p) (cohomologyOf n a) * y)
  rcases Nat.even_or_odd n with hn | hn
  · rw [cohomologyRingMap_comp, cohomologyRingMap_of]
    exact smul_delta_of_even hn _ y
  · have := hB n hn
    rw [Subsingleton.elim a 0, map_zero, map_zero, map_zero, zero_smul, zero_mul, map_zero]

end Triangle

/-! ### Maps of pairs -/

section Maps

/-- The map `f^* : H^*(X, A; K) → H^*(Y, B; K)` of a map of pairs `f : (Y, B) → (X, A)`. -/
def map (f : Q ⟶ P) : Total K P →ₗ[K] Total K Q :=
  DirectSum.toModule K ℕ _ fun n ↦ of n ∘ₗ PairLocalization.rel (ModuleCat.of K K) f n

/-- The map of a map of pairs on a homogeneous class. -/
@[simp] theorem map_of (f : Q ⟶ P) (n : ℕ) (x : Group K P n) :
    map f (of n x) = of n (PairLocalization.rel (ModuleCat.of K K) f n x) :=
  DirectSum.toModule_lof K n x

/-- The maps of pairs are functorial. -/
theorem map_comp (g : R ⟶ Q) (f : Q ⟶ P) (x : Total K P) :
    map (g ≫ f) x = map g (map f x) := by
  refine directSum_ext_apply (K := K) (map (g ≫ f)).toAddMonoidHom
    ((map g).toAddMonoidHom.comp (map f).toAddMonoidHom) (fun n z ↦ ?_) x
  change map (g ≫ f) (of n z) = map g (map f (of n z))
  rw [map_of, map_of, map_of]
  exact congrArg _ (ConcreteCategory.congr_hom
    (TopPair.singularCohomologyMap_comp g f n) z)

/-- Compatibility of the maps of pairs with `H^*(X, A) → H^*(X)`. -/
theorem forget_map (f : Q ⟶ P) (x : Total K P) :
    forget K Q (map f x) = cohomologyRingMap (TopPair.Hom.fst f) (forget K P x) := by
  refine directSum_ext_apply (K := K)
    ((forget K Q).toAddMonoidHom.comp (map f).toAddMonoidHom)
    ((cohomologyRingMap (K := K) (TopPair.Hom.fst f)).toRingHom.toAddMonoidHom.comp
      (forget K P).toAddMonoidHom) (fun n z ↦ ?_) x
  change forget K Q (map f (of n z)) =
    cohomologyRingMap (TopPair.Hom.fst f) (forget K P (of n z))
  rw [map_of, forget_of, forget_of, cohomologyRingMap_of]
  exact congrArg _ (PairLocalization.pull_forget f z).symm

/-- Compatibility of the maps of pairs with the connecting maps. -/
theorem map_delta (f : Q ⟶ P) (x : CohomologyRing K P.snd) :
    map f (delta K P x) = delta K Q (cohomologyRingMap (TopPair.Hom.snd f) x) := by
  refine directSum_ext_apply (K := K)
    ((map f).toAddMonoidHom.comp (delta K P).toAddMonoidHom)
    ((delta K Q).toAddMonoidHom.comp
      (cohomologyRingMap (K := K) (TopPair.Hom.snd f)).toRingHom.toAddMonoidHom) (fun n z ↦ ?_) x
  change map f (delta K P (cohomologyOf n z)) =
    delta K Q (cohomologyRingMap (TopPair.Hom.snd f) (cohomologyOf n z))
  rw [cohomologyRingMap_of, delta_of, delta_of, map_of]
  exact congrArg _ (PairLocalization.rel_delta f z)

/-- The maps of pairs are linear along the maps of the ambient spaces. -/
theorem map_smul_along (f : Q ⟶ P) (a : CohomologyRing K P.fst) (x : Total K P) :
    map f (a • x) = cohomologyRingMap (TopPair.Hom.fst f) a • map f x := by
  induction x using DirectSum.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | of q b =>
    change map f (a • of q b) = _ • map f (of q b)
    induction a using DirectSum.induction_on with
    | zero => rw [zero_smul, map_zero, map_zero, zero_smul]
    | add x y hx hy => rw [add_smul, map_add, map_add, add_smul, hx, hy]
    | of p a =>
      change map f (cohomologyOf p a • _) = cohomologyRingMap _ (cohomologyOf p a) • _
      rw [cohomologyOf_smul_of rfl, map_of, map_of, cohomologyRingMap_of,
        cohomologyOf_smul_of rfl]
      exact congrArg _ (TopPair.singularCup_naturality K f _ _ _ _ _ rfl a b).symm

/-- For maps of pairs over a space `B` the induced maps are linear over `H^*(B; K)`. -/
theorem map_smul_over {B : TopCat.{0}} (f : Q ⟶ P) (p : P.fst ⟶ B) (q : Q.fst ⟶ B)
    (h : TopPair.Hom.fst f ≫ p = q) (r : CohomologyRing K B) (x : Total K P) :
    map f (cohomologyRingMap p r • x) = cohomologyRingMap q r • map f x := by
  rw [map_smul_along, ← cohomologyRingMap_comp, h]

end Maps

end TopComb.PairCohomology
