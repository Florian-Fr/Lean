module

public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
public import TopComb.MomentAngleRing.OpenCover

/-!
# The ring of singular cochains

For a space `X` and a commutative ring `R`, the singular cochains of `X` with values in `R` form a
graded `R`-algebra under the cup product, with a differential that satisfies the Leibniz rule. The
cup product commutes up to sign and up to the homotopy given by the cup-one product.

## Main definitions and statements

* `TopComb.MomentAngleTor.Coch R X n`: the cochains of degree `n`.
* `TopComb.MomentAngleTor.CochRing R X`: the graded ring of cochains.
* `TopComb.MomentAngleTor.cochD`, `TopComb.MomentAngleTor.cochEps`: the differential and the sign of
  the degree; `TopComb.MomentAngleTor.cochD_mul`: the Leibniz rule.
* `TopComb.MomentAngleTor.cupOne`, `TopComb.MomentAngleTor.cochCup_comm`: the cup-one product.
* `TopComb.MomentAngleTor.cochClass`: the cohomology class of a cocycle.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex TauCeti

namespace TopComb.MomentAngleTor

variable (R : Type) [CommRing R]

/-! ### Cochains in one degree -/

/-- The singular cochains of degree `n` with values in `R`. -/
abbrev Coch (X : TopCat.{0}) (n : ℕ) : Type :=
  ((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{0} R))).X n ⟶ 𝟙_ (ModuleCat.{0} R)

variable {R} {X Y Z : TopCat.{0}}

/-- The differential of cochains of degree `n`. -/
def cochDeg (n : ℕ) : Coch R X n →ₗ[R] Coch R X (n + 1) :=
  Linear.leftComp R _ (((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{0} R))).d (n + 1) n)

theorem cochDeg_apply (n : ℕ) (a : Coch R X n) : cochDeg n a =
    ((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{0} R))).d (n + 1) n ≫ a := rfl

theorem cochDeg_cochDeg (n : ℕ) (a : Coch R X n) : cochDeg (n + 1) (cochDeg n a) = 0 := by
  rw [cochDeg_apply, cochDeg_apply, ← Category.assoc, HomologicalComplex.d_comp_d,
    Limits.zero_comp]

/-- The cup product of cochains. -/
def cochCup {p q n : ℕ} (h : p + q = n) : Coch R X p →ₗ[R] Coch R X q →ₗ[R] Coch R X n :=
  ChainComplex.cupCochain R (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} R))).inv)
    (λ_ (𝟙_ (ModuleCat.{0} R))).hom p q n h

/-- The constant cochain of degree `0` with the value `1`. -/
def cochOne : Coch R X 0 := (TopCat.toSSet.obj X).constCochain (𝟙 (𝟙_ (ModuleCat.{0} R)))

theorem cochCup_apply {p q n : ℕ} (h : p + q = n) (a : Coch R X p) (b : Coch R X q) :
    cochCup h a b = (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} R))).inv).f n ≫
      ChainComplex.tensorCochain (λ_ (𝟙_ (ModuleCat.{0} R))).hom a b n :=
  ChainComplex.cupCochain_apply _ _ p q n h a b

theorem cochCup_assoc {p q r m m' n : ℕ} (h₁₂ : p + q = m) (h : m + r = n)
    (h₂₃ : q + r = m') (h' : p + m' = n) (a : Coch R X p) (b : Coch R X q) (c : Coch R X r) :
    cochCup h (cochCup h₁₂ a b) c = cochCup h' a (cochCup h₂₃ b c) :=
  TopCat.cupCochain_alexanderWhitneyDiagonal_assoc X (by monoidal) (by monoidal) h₁₂ h h₂₃ h' a b c

theorem cochCup_one_left {q : ℕ} (h : 0 + q = q) (b : Coch R X q) : cochCup h cochOne b = b :=
  TopCat.cupCochain_constCochain_left X (η := 𝟙 _) (by simp) (by simp) h b

theorem cochCup_one_right {p : ℕ} (h : p + 0 = p) (a : Coch R X p) : cochCup h a cochOne = a :=
  TopCat.cupCochain_constCochain_right X (η := 𝟙 _) (by simp [unitors_inv_equal])
    (by simp [unitors_equal]) h a

theorem cochDeg_cup {p q n : ℕ} (h : p + q = n) (a : Coch R X p) (b : Coch R X q) :
    cochDeg n (cochCup h a b) = cochCup (by omega) (cochDeg p a) b +
      ((-1 : ℤ) ^ p) • cochCup (by omega) a (cochDeg q b) :=
  ChainComplex.d_comp_cupCochain _ _ p q n h a b

/-- The pullback of cochains along a continuous map. -/
def cochPull (f : X ⟶ Y) (n : ℕ) : Coch R Y n →ₗ[R] Coch R X n :=
  Linear.leftComp R _ ((SSet.chainComplexMap (TopCat.toSSet.map f) (𝟙_ (ModuleCat.{0} R))).f n)

theorem cochPull_apply (f : X ⟶ Y) (n : ℕ) (a : Coch R Y n) : cochPull f n a =
    (SSet.chainComplexMap (TopCat.toSSet.map f) (𝟙_ (ModuleCat.{0} R))).f n ≫ a := rfl

theorem cochPull_cochDeg (f : X ⟶ Y) (n : ℕ) (a : Coch R Y n) :
    cochPull f (n + 1) (cochDeg n a) = cochDeg n (cochPull f n a) :=
  (SSet.chainComplexMap (TopCat.toSSet.map f) (𝟙_ (ModuleCat.{0} R))).comm_assoc _ _ a

theorem cochPull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (a : Coch R Z n) :
    cochPull (f ≫ g) n a = cochPull f n (cochPull g n a) := by
  simp only [cochPull_apply, SSet.chainComplexMap_f_comp_assoc, ← Functor.map_comp]

theorem cochPull_cup (f : X ⟶ Y) {p q n : ℕ} (h : p + q = n) (a : Coch R Y p) (b : Coch R Y q) :
    cochPull f n (cochCup h a b) = cochCup h (cochPull f p a) (cochPull f q b) :=
  (ChainComplex.cupCochain_naturality _ _ _ _ _ _ (TopCat.alexanderWhitneyDiagonal_naturality f _)
    p q n h a b).symm

theorem cochPull_one (f : X ⟶ Y) : cochPull f 0 (cochOne (R := R)) = cochOne := by
  rw [cochPull_apply]
  refine SSet.chainComplex_hom_ext fun σ => ?_
  rw [SSet.ι_chainComplexMap_f_assoc, cochOne, cochOne, SSet.ιChainComplex_constCochain,
    SSet.ιChainComplex_constCochain]

/-! ### The cup-one product -/

/-- **The cup-one product** of cochains of the degrees `p` and `q`, as a cochain of degree `n`. The
degree in which it is not zero is `n = p + q - 1`. -/
def cupOne (n : ℕ) {p q : ℕ} (a : Coch R X p) (b : Coch R X q) : Coch R X n :=
  (X.alexanderWhitneyDiagonalKoszulBraidingHomotopy (λ_ (𝟙_ (ModuleCat.{0} R))).inv).hom
    n (n + 1) ≫ ChainComplex.tensorCochain (λ_ (𝟙_ (ModuleCat.{0} R))).hom a b (n + 1)

theorem cupOne_add_left (n : ℕ) {p q : ℕ} (a a' : Coch R X p) (b : Coch R X q) :
    cupOne n (a + a') b = cupOne n a b + cupOne n a' b := by
  simp only [cupOne, ChainComplex.tensorCochain_add_left, Preadditive.comp_add]

theorem cupOne_add_right (n : ℕ) {p q : ℕ} (a : Coch R X p) (b b' : Coch R X q) :
    cupOne n a (b + b') = cupOne n a b + cupOne n a b' := by
  simp only [cupOne, ChainComplex.tensorCochain_add_right, Preadditive.comp_add]

theorem cupOne_zero_left (n : ℕ) {p q : ℕ} (b : Coch R X q) :
    cupOne n (0 : Coch R X p) b = 0 := by
  have h := cupOne_add_left n (0 : Coch R X p) 0 b
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem cupOne_zero_right (n : ℕ) {p q : ℕ} (a : Coch R X p) :
    cupOne n a (0 : Coch R X q) = 0 := by
  have h := cupOne_add_right n a (0 : Coch R X q) 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem cochPull_cupOne (f : X ⟶ Y) (n : ℕ) {p q : ℕ} (a : Coch R Y p) (b : Coch R Y q) :
    cochPull f n (cupOne n a b) = cupOne n (cochPull f p a) (cochPull f q b) := by
  rw [cochPull_apply, cupOne, cupOne, ← Category.assoc,
    TopCat.alexanderWhitneyDiagonalKoszulBraidingHomotopy_hom_naturality, Category.assoc]
  congr 1
  exact ChainComplex.tensorHom_f_comp_tensorCochain ..

/-- **The cup product commutes up to sign and homotopy.** -/
theorem cochCup_comm {p q n : ℕ} (h : p + q = n + 1) (a : Coch R X p) (b : Coch R X q) :
    ((-1 : ℤ) ^ (q * p)) • cochCup ((add_comm q p).trans h) b a =
      cochDeg n (cupOne n a b) + (cupOne (n + 1) (cochDeg p a) b +
        ((-1 : ℤ) ^ p) • cupOne (n + 1) a (cochDeg q b)) + cochCup h a b := by
  have e := congrArg (fun k => k ≫ ChainComplex.tensorCochain
    (λ_ (𝟙_ (ModuleCat.{0} R))).hom a b (n + 1))
      ((X.alexanderWhitneyDiagonalKoszulBraidingHomotopy
        (λ_ (𝟙_ (ModuleCat.{0} R))).inv).comm (n + 1))
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) from rfl)] at e
  have hu : (λ_ (𝟙_ (ModuleCat.{0} R))).inv ≫ (β_ (𝟙_ (ModuleCat.{0} R)) (𝟙_ _)).hom =
      (λ_ (𝟙_ (ModuleCat.{0} R))).inv := by
    rw [braiding_tensorUnit_left, Iso.inv_hom_id_assoc, unitors_inv_equal]
  have hμ : (β_ (𝟙_ (ModuleCat.{0} R)) (𝟙_ (ModuleCat.{0} R))).hom ≫
      (λ_ (𝟙_ (ModuleCat.{0} R))).hom = (λ_ (𝟙_ (ModuleCat.{0} R))).hom := by
    simp [unitors_inv_equal]
  simp only [HomologicalComplex.comp_f, Preadditive.add_comp, Category.assoc,
    NatChainComplex.koszulBraidingHom_f_comp_tensorCochain, hμ, hu, Preadditive.comp_zsmul,
    ChainComplex.d_comp_tensorCochain, Preadditive.comp_add] at e
  rw [cochCup_apply, cochCup_apply]
  exact e

/-! ### The graded ring of cochains -/

theorem gradedMk_cochCup {p q n : ℕ} (h : p + q = n) (a : Coch R X p) (b : Coch R X q) :
    GradedMonoid.mk (A := Coch R X) (p + q) (cochCup rfl a b) =
      GradedMonoid.mk n (cochCup h a b) := by
  subst h
  rfl

instance cochGOne : GradedMonoid.GOne (Coch R X) := ⟨cochOne⟩

instance cochGMul : GradedMonoid.GMul (Coch R X) := ⟨fun a b => cochCup rfl a b⟩

instance cochGMonoid : GradedMonoid.GMonoid (Coch R X) where
  one_mul a := (gradedMk_cochCup (zero_add _) _ _).trans (congrArg _ (cochCup_one_left _ _))
  mul_one a := (gradedMk_cochCup (add_zero _) _ _).trans (congrArg _ (cochCup_one_right _ _))
  mul_assoc a b c := (gradedMk_cochCup (add_assoc _ _ _) _ _).trans
    (congrArg _ (cochCup_assoc rfl _ rfl rfl _ _ _))

/-- The cochains form a graded ring. -/
instance cochGRing : DirectSum.GRing (Coch R X) where
  mul_zero a := map_zero _
  zero_mul b := by
    change cochCup rfl 0 b = 0
    rw [map_zero, LinearMap.zero_apply]
  mul_add a b c := map_add _ _ _
  add_mul a b c := by
    change cochCup rfl (a + b) c = cochCup rfl a c + cochCup rfl b c
    rw [map_add, LinearMap.add_apply]
  natCast n := n • cochOne
  natCast_zero := zero_smul _ _
  natCast_succ n := succ_nsmul _ _
  intCast n := n • cochOne
  intCast_ofNat n := natCast_zsmul _ _
  intCast_negSucc_ofNat n := negSucc_zsmul _ _

/-- The multiples of the unit cochain. -/
def cochUnit : R →+ Coch R X 0 where
  toFun r := r • cochOne
  map_zero' := zero_smul _ _
  map_add' _ _ := add_smul _ _ _

theorem cochCup_unit_left (r : R) {q : ℕ} (h : 0 + q = q) (b : Coch R X q) :
    cochCup h (cochUnit r) b = r • b := by
  change cochCup h (r • cochOne) b = r • b
  rw [map_smul, LinearMap.smul_apply, cochCup_one_left]

theorem cochCup_unit_right (r : R) {q : ℕ} (h : q + 0 = q) (b : Coch R X q) :
    cochCup h b (cochUnit r) = r • b := by
  change cochCup h b (r • cochOne) = r • b
  rw [map_smul, cochCup_one_right]

/-- The cochains form a graded algebra. -/
instance cochGAlgebra : DirectSum.GAlgebra R (Coch R X) where
  toFun := cochUnit
  map_one := one_smul _ _
  map_mul r s := by
    refine Eq.trans ?_ (gradedMk_cochCup (zero_add 0) _ _).symm
    refine congrArg _ (Eq.trans ?_ (cochCup_unit_left r _ _).symm)
    exact mul_smul r s cochOne
  commutes r x := by
    refine (gradedMk_cochCup (zero_add _) _ _).trans
      (Eq.trans ?_ (gradedMk_cochCup (add_zero _) _ _).symm)
    exact congrArg _ ((cochCup_unit_left r _ _).trans (cochCup_unit_right r _ _).symm)
  smul_def r x := by
    refine Eq.trans ?_ (gradedMk_cochCup (zero_add _) _ _).symm
    exact congrArg (GradedMonoid.mk _) (cochCup_unit_left r _ _).symm

open DirectSum

variable (R X) in
/-- **The ring of singular cochains** with the cup product. -/
abbrev CochRing : Type := ⨁ n, Coch R X n

/-- A cochain of degree `n` as an element of the ring. -/
abbrev cochOf (n : ℕ) : Coch R X n →ₗ[R] CochRing R X := DirectSum.lof R ℕ (Coch R X) n

theorem cochOf_mul {p q n : ℕ} (h : p + q = n) (a : Coch R X p) (b : Coch R X q) :
    cochOf p a * cochOf q b = cochOf n (cochCup h a b) := by
  subst h
  exact DirectSum.of_mul_of a b

/-- The differential of the ring of cochains. -/
def cochD : CochRing R X →ₗ[R] CochRing R X :=
  DirectSum.toModule R ℕ _ fun n => cochOf (n + 1) ∘ₗ cochDeg n

@[simp] theorem cochD_of (n : ℕ) (a : Coch R X n) :
    cochD (cochOf n a) = cochOf (n + 1) (cochDeg n a) := DirectSum.toModule_lof R n a

theorem cochD_cochD (a : CochRing R X) : cochD (cochD a) = 0 := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of n a =>
    change cochD (cochD (cochOf n a)) = 0
    rw [cochD_of, cochD_of, cochDeg_cochDeg, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

theorem cochD_apply_succ (a : CochRing R X) (n : ℕ) : cochD a (n + 1) = cochDeg n (a n) := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | of m a =>
    change cochD (cochOf m a) (n + 1) = cochDeg n (cochOf m a n)
    rw [cochD_of]
    by_cases h : m = n
    · subst h
      exact (DirectSum.of_eq_same _ _).trans (congrArg _ (DirectSum.of_eq_same _ _).symm)
    · refine (DirectSum.of_eq_of_ne _ _ _ (fun h' => h (Nat.succ_injective h').symm)).trans ?_
      exact (map_zero (cochDeg n)).symm.trans
        (congrArg _ (DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)).symm)
  | add a b ha hb => rw [map_add, DirectSum.add_apply, ha, hb, DirectSum.add_apply, map_add]

theorem cochD_apply_zero (a : CochRing R X) : cochD a 0 = 0 := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply]
  | of m a =>
    change cochD (cochOf m a) 0 = 0
    rw [cochD_of]
    exact DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero m).symm
  | add a b ha hb => rw [map_add, DirectSum.add_apply, ha, hb, add_zero]

/-- The sign of the degree, as an automorphism of the ring of cochains. -/
def cochEps : CochRing R X →ₐ[R] CochRing R X :=
  DirectSum.toAlgebra R (Coch R X) (fun n => ((-1 : ℤ) ^ n) • cochOf n)
    (by
      change ((-1 : ℤ) ^ 0) • cochOf 0 (cochOne (R := R) (X := X)) = 1
      rw [pow_zero, one_smul]
      rfl)
    (fun {p q} a b => by
      change ((-1 : ℤ) ^ (p + q)) • cochOf (p + q) (cochCup rfl a b) =
        (((-1 : ℤ) ^ p) • cochOf p a) * (((-1 : ℤ) ^ q) • cochOf q b)
      rw [smul_mul_smul_comm, cochOf_mul rfl, pow_add])

theorem cochEps_of (n : ℕ) (a : Coch R X n) :
    cochEps (cochOf n a) = ((-1 : ℤ) ^ n) • cochOf n a := by
  unfold cochEps
  exact DirectSum.toAddMonoid_of (fun n => ((((-1 : ℤ) ^ n) • cochOf n :
    Coch R X n →ₗ[R] CochRing R X)).toAddMonoidHom) n a

/-- **The Leibniz rule.** -/
theorem cochD_mul (a b : CochRing R X) : cochD (a * b) = cochD a * b + cochEps a * cochD b := by
  induction a using DirectSum.induction_on with
  | zero => simp only [zero_mul, map_zero, add_zero]
  | add a a' h h' =>
    rw [add_mul, map_add, h, h', map_add, map_add, add_mul, add_mul]
    abel
  | of p a =>
    induction b using DirectSum.induction_on with
    | zero => simp only [mul_zero, map_zero, add_zero]
    | add b b' h h' =>
      rw [mul_add, map_add, h, h', map_add, mul_add, mul_add]
      abel
    | of q b =>
      change cochD (cochOf p a * cochOf q b) = cochD (cochOf p a) * cochOf q b +
        cochEps (cochOf p a) * cochD (cochOf q b)
      rw [cochOf_mul rfl, cochD_of, cochD_of, cochD_of, cochEps_of, cochDeg_cup, map_add,
        map_zsmul, smul_mul_assoc, cochOf_mul (n := p + q + 1) (by omega),
        cochOf_mul (n := p + q + 1) (by omega)]

/-- The pullback as a ring map. -/
def cochMap (f : X ⟶ Y) : CochRing R Y →ₐ[R] CochRing R X :=
  DirectSum.toAlgebra R (Coch R Y) (fun n => cochOf n ∘ₗ cochPull f n)
    (congrArg (cochOf 0) (cochPull_one f))
    (fun {p q} a b => (congrArg (cochOf (p + q)) (cochPull_cup f rfl a b)).trans
      (cochOf_mul rfl _ _).symm)

theorem cochMap_of (f : X ⟶ Y) (n : ℕ) (a : Coch R Y n) :
    cochMap f (cochOf n a) = cochOf n (cochPull f n a) := by
  unfold cochMap
  exact DirectSum.toAddMonoid_of (fun n => ((cochOf n ∘ₗ cochPull f n :
    Coch R Y n →ₗ[R] CochRing R X)).toAddMonoidHom) n a

theorem cochMap_apply (f : X ⟶ Y) (a : CochRing R Y) (n : ℕ) :
    cochMap f a n = cochPull f n (a n) := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | of m a =>
    change cochMap f (cochOf m a) n = cochPull f n (cochOf m a n)
    rw [cochMap_of]
    by_cases h : m = n
    · subst h
      exact (DirectSum.of_eq_same _ _).trans (congrArg _ (DirectSum.of_eq_same _ _).symm)
    · refine (DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)).trans ?_
      exact (map_zero (cochPull f n)).symm.trans
        (congrArg _ (DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)).symm)
  | add a b ha hb => rw [map_add, DirectSum.add_apply, ha, hb, DirectSum.add_apply, map_add]

theorem cochMap_cochD (f : X ⟶ Y) (a : CochRing R Y) :
    cochMap f (cochD a) = cochD (cochMap f a) := by
  induction a using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of n a =>
    change cochMap f (cochD (cochOf n a)) = cochD (cochMap f (cochOf n a))
    rw [cochD_of, cochMap_of, cochMap_of, cochD_of, cochPull_cochDeg]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem cochMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (a : CochRing R Z) :
    cochMap (f ≫ g) a = cochMap f (cochMap g a) :=
  DFinsupp.ext fun n => by
    change cochMap (f ≫ g) a n = cochMap f (cochMap g a) n
    rw [cochMap_apply, cochMap_apply, cochMap_apply, cochPull_comp]

/-! ### Cohomology classes -/

/-- The cohomology class of a cocycle. -/
def cochClass {n : ℕ} (z : Coch R X n) (hz : cochDeg n z = 0) : CohomologyGroup R X n :=
  (X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ n
    ((X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).moduleCatCyclesMk
      z (n + 1) (by simp) hz)

theorem exists_cochClass_eq {n : ℕ} (y : CohomologyGroup R X n) :
    ∃ (z : Coch R X n) (hz : cochDeg n z = 0), cochClass z hz = y := by
  obtain ⟨c, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ n y
  refine ⟨(X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).iCycles n c,
    show _ from ChainComplex.d_comp_linearYonedaObj_iCycles
      (X := (TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)) (Y := ModuleCat.of R R) n (n + 1)
        c, ?_⟩
  unfold cochClass
  congr 1
  apply (X.singularCochainComplex (ModuleCat.of R R) R
    (ModuleCat.of R R)).moduleCat_iCycles_injective n
  exact iCycles_moduleCatCyclesMk ..

theorem cochClass_eq_zero_iff_succ {n : ℕ} (z : Coch R X (n + 1)) (hz : cochDeg (n + 1) z = 0) :
    cochClass z hz = 0 ↔ ∃ c, cochDeg n c = z := by
  unfold cochClass
  rw [(X.singularCochainComplex (ModuleCat.of R R) R
    (ModuleCat.of R R)).moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev_nat_succ n)]
  apply exists_congr
  intro v
  rw [← ((X.singularCochainComplex (ModuleCat.of R R) R
    (ModuleCat.of R R)).moduleCat_iCycles_injective (n + 1)).eq_iff,
    moduleCat_iCycles_toCycles_apply]
  erw [iCycles_moduleCatCyclesMk]
  rfl

theorem cochClass_add {n : ℕ} (a b : Coch R X n) (ha : cochDeg n a = 0) (hb : cochDeg n b = 0) :
    cochClass (a + b) (by rw [map_add, ha, hb, add_zero]) = cochClass a ha + cochClass b hb := by
  unfold cochClass
  rw [← map_add]
  congr 1
  apply (X.singularCochainComplex (ModuleCat.of R R) R
    (ModuleCat.of R R)).moduleCat_iCycles_injective n
  rw [map_add]
  erw [iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk]
  rfl

theorem cochClass_smul {n : ℕ} (r : R) (a : Coch R X n) (ha : cochDeg n a = 0) :
    cochClass (r • a) (by rw [map_smul, ha, smul_zero]) = r • cochClass a ha := by
  unfold cochClass
  rw [← map_smul]
  congr 1
  apply (X.singularCochainComplex (ModuleCat.of R R) R
    (ModuleCat.of R R)).moduleCat_iCycles_injective n
  rw [map_smul]
  erw [iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk]
  rfl

theorem cochClass_cup {p q n : ℕ} (h : p + q = n) (a : Coch R X p) (b : Coch R X q)
    (ha : cochDeg p a = 0) (hb : cochDeg q b = 0) :
    cochClass (cochCup h a b) (by
      rw [cochDeg_cup, ha, hb, map_zero, map_zero, LinearMap.zero_apply, smul_zero, add_zero]) =
      cohomologyCup h (cochClass a ha) (cochClass b hb) := by
  unfold cochClass cohomologyCup
  erw [TopCat.singularCup_homologyπ]
  congr 1
  apply (X.singularCochainComplex (ModuleCat.of R R) R
    (ModuleCat.of R R)).moduleCat_iCycles_injective n
  erw [ChainComplex.iCycles_cupCycles]
  erw [iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk]
  rfl

theorem cohomologyMap_cochClass (f : X ⟶ Y) {n : ℕ} (z : Coch R Y n) (hz : cochDeg n z = 0) :
    cohomologyMap f n (cochClass z hz) = cochClass (cochPull f n z) (by
      rw [← cochPull_cochDeg, hz, map_zero]) := by
  change TopCat.singularCohomologyMap f n (cochClass z hz) = _
  rw [cochClass, TopCat.singularCohomologyMap,
    ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply]
  unfold cochClass
  congr 1
  apply (X.singularCochainComplex (ModuleCat.of R R) R
    (ModuleCat.of R R)).moduleCat_iCycles_injective n
  rw [ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply]
  erw [iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk]
  rfl

end TopComb.MomentAngleTor
