module

public import TopComb.KTheory.EquivariantProducts.InternalProducts
public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Algebra.Module.GradedModule

/-!
# The graded ring of equivariant K-theory

Let `G` be a finite group and `X` a compact Hausdorff `G`-space. The internal products make
`K_G^*(X) = ⨁_{m ∈ ℤ} K_G^m(X)` a graded ring, an algebra over `R(G)` and over the Burnside ring
`A(G)`. It is graded commutative (`TopComb.gradedK_comm`), pullbacks are homomorphisms of graded
algebras (`TopComb.gradedKMap`), and the subring in degree zero is the ring `K_G(X)`
(`TopComb.gradedKZeroHom`). For a closed `G`-subspace `A` the group
`K_G^*(X, A) = ⨁_m K_G^m(X, A)` is a graded module over `K_G^*(X)` (`TopComb.gradedKModule`).

The groups `K_G^m(X, A)` are those of `TopComb.integralK`; the name `TopComb.GradedK P m` is
introduced for the family of types in order to have the graded structures as instances.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV.10, p. 291, and G. Segal,
*Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §3.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti DirectSum

universe u

namespace TopComb

open BurnsideRing PointedGSpace GTopPair

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The group `K_G^m(X, A)`, as a type depending on `m ∈ ℤ`. -/
def GradedK (P : GTopPair G) (m : ℤ) : Type (max 1 u) := integralK m P

section Instances

variable (P : GTopPair G) (m : ℤ)

instance : AddCommGroup (GradedK P m) := inferInstanceAs (AddCommGroup (integralK m P))

instance : Module (repRing ℂ G) (GradedK P m) :=
  inferInstanceAs (Module (repRing ℂ G) (integralK m P))

instance [Finite G] : Module (BurnsideRing G) (GradedK P m) :=
  inferInstanceAs (Module (BurnsideRing G) (integralK m P))

instance [Finite G] : IsScalarTower (BurnsideRing G) (repRing ℂ G) (GradedK P m) :=
  inferInstanceAs (IsScalarTower (BurnsideRing G) (repRing ℂ G) (integralK m P))

/-- The identity `K_G^m(X, A) → K_G^m(X, A)`, from `TopComb.integralK` to `TopComb.GradedK`. -/
def toGradedK : integralK m P ≃ₗ[repRing ℂ G] GradedK P m := LinearEquiv.refl _ _

end Instances

/-- The homomorphism `K_G^m(X', A') → K_G^m(X, A)` induced by a map of pairs. -/
def gradedKMapDeg (m : ℤ) {P Q : GTopPair G} (f : P ⟶ Q) :
    GradedK Q m →ₗ[repRing ℂ G] GradedK P m := integralKMap m f

variable [Finite G]

/-! ### The graded ring -/

section Ring

/-- Elements of `K_G^m(X, A)` and `K_G^{m'}(X, A)` with `m = m'` agree if their images in the
periodic sum agree. -/
theorem gradedK_mk_eq {P : GTopPair G} (hP : IsCompactT2 P.quotSpace) {m m' : ℤ} (h : m = m')
    (x : GradedK P m) (y : GradedK P m')
    (hxy : periodicIncl hP m.natAbs x = periodicIncl hP m'.natAbs y) :
    GradedMonoid.mk m x = GradedMonoid.mk m' y := by
  subst h
  exact congrArg _ (periodicIncl_injective hP _ hxy)

variable (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [CompactSpace X]
  [T2Space X]

/-- The product `K_G^m(X) × K_G^n(X) → K_G^{m+n}(X)`. -/
def gradedKMul (m n : ℤ) : GradedK (ofSpace X : GTopPair G) m →ₗ[repRing ℂ G]
    GradedK (ofSpace X : GTopPair G) n →ₗ[repRing ℂ G] GradedK (ofSpace X : GTopPair G) (m + n) :=
  integralKCup (P := ofSpace X) rfl isClosed_empty

variable (G) in
/-- The unit `1 ∈ K_G^0(X)`. -/
def gradedKOne : GradedK (ofSpace X : GTopPair G) 0 := integralKOne G X

variable {X}

theorem periodicIncl_gradedKMul {m n : ℤ} (x : GradedK (ofSpace X : GTopPair G) m)
    (y : GradedK (ofSpace X : GTopPair G) n) :
    periodicIncl (isCompactT2_quotSpace_ofSpace X) (m + n).natAbs (gradedKMul X m n x y) =
      periodicCup (P := ofSpace X) isClosed_empty
        (periodicIncl (isCompactT2_quotSpace_ofSpace X) m.natAbs x)
        (periodicIncl (isCompactT2_quotSpace_ofSpace X) n.natAbs y) :=
  periodicIncl_integralKCup (P := ofSpace X) rfl isClosed_empty x y

theorem gradedKOne_mul {m : ℤ} (x : GradedK (ofSpace X : GTopPair G) m) :
    GradedMonoid.mk (0 + m) (gradedKMul X 0 m (gradedKOne G X) x) = GradedMonoid.mk m x :=
  gradedK_mk_eq (isCompactT2_quotSpace_ofSpace X) (zero_add m) _ _
    ((periodicIncl_gradedKMul _ _).trans (periodicCup_one (P := ofSpace X) isClosed_empty _))

theorem gradedKMul_one {m : ℤ} (x : GradedK (ofSpace X : GTopPair G) m) :
    GradedMonoid.mk (m + 0) (gradedKMul X m 0 x (gradedKOne G X)) = GradedMonoid.mk m x := by
  refine gradedK_mk_eq (isCompactT2_quotSpace_ofSpace X) (add_zero m) _ _ ?_
  refine (periodicIncl_gradedKMul _ _).trans ?_
  refine (periodicIncl_integralKCup (P := ofSpace X) (add_zero m) isClosed_empty x
    (integralKOne G X)).symm.trans ?_
  exact congrArg _ (integralKCup_one (add_zero m) x)

theorem gradedKMul_assoc {m n p : ℤ} (x : GradedK (ofSpace X : GTopPair G) m)
    (y : GradedK (ofSpace X : GTopPair G) n) (z : GradedK (ofSpace X : GTopPair G) p) :
    GradedMonoid.mk (m + n + p) (gradedKMul X (m + n) p (gradedKMul X m n x y) z) =
      GradedMonoid.mk (m + (n + p)) (gradedKMul X m (n + p) x (gradedKMul X n p y z)) := by
  refine gradedK_mk_eq (isCompactT2_quotSpace_ofSpace X) (add_assoc m n p) _ _ ?_
  refine (periodicIncl_gradedKMul _ _).trans (Eq.trans ?_ (periodicIncl_gradedKMul _ _).symm)
  refine (congrArg (fun w ↦ periodicCup (P := ofSpace X) isClosed_empty w _)
    (periodicIncl_gradedKMul x y)).trans ?_
  refine (periodicCup_assoc (P := ofSpace X) isClosed_empty _ _ _).trans ?_
  exact congrArg (periodicCup (P := ofSpace X) isClosed_empty _) (periodicIncl_gradedKMul y z).symm

instance : GradedMonoid.GOne (GradedK (ofSpace X : GTopPair G)) := ⟨gradedKOne G X⟩

instance : GradedMonoid.GMul (GradedK (ofSpace X : GTopPair G)) :=
  ⟨fun {m n} x y ↦ gradedKMul X m n x y⟩

instance : GradedMonoid.GMonoid (GradedK (ofSpace X : GTopPair G)) where
  one_mul x := gradedKOne_mul x.2
  mul_one x := gradedKMul_one x.2
  mul_assoc x y z := gradedKMul_assoc x.2 y.2 z.2

/-- **`K_G^*(X)` is a graded ring.** -/
instance : DirectSum.GRing (GradedK (ofSpace X : GTopPair G)) where
  mul_zero x := map_zero (gradedKMul X _ _ x)
  zero_mul y := LinearMap.map_zero₂ (gradedKMul X _ _) y
  mul_add x := map_add (gradedKMul X _ _ x)
  add_mul x x' y := LinearMap.map_add₂ (gradedKMul X _ _) x x' y
  natCast n := n • gradedKOne G X
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ n
  intCast n := n • gradedKOne G X
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul _ n

/-- The product of homogeneous elements. -/
theorem gradedK_of_mul_of {m n : ℤ} (x : GradedK (ofSpace X : GTopPair G) m)
    (y : GradedK (ofSpace X : GTopPair G) n) :
    of (GradedK (ofSpace X : GTopPair G)) m x * of _ n y = of _ (m + n) (gradedKMul X m n x y) :=
  of_mul_of x y

omit [Finite G] [CompactSpace X] [T2Space X] in
theorem gradedK_one_def : (1 : ⨁ m, GradedK (ofSpace X : GTopPair G) m) =
    of _ 0 (gradedKOne G X) := rfl

/-- The product of homogeneous elements is the internal product of `TopComb.integralKCup`, for any
name of the degree of the product. -/
theorem gradedK_of_mul_of_eq {m n k : ℤ} (h : m + n = k)
    (x : integralK m (ofSpace X : GTopPair G)) (y : integralK n (ofSpace X : GTopPair G)) :
    of (GradedK (ofSpace X : GTopPair G)) m x * of _ n y =
      of _ k (integralKCup (P := ofSpace X) h isClosed_empty x y) := by
  subst h
  exact of_mul_of _ _

/-- **`K_G^*(X)` is an algebra over `R(G)`.** -/
instance : DirectSum.GAlgebra (repRing ℂ G) (GradedK (ofSpace X : GTopPair G)) where
  toFun := (LinearMap.toSpanSingleton (repRing ℂ G) _ (gradedKOne G X)).toAddMonoidHom
  map_one := one_smul (repRing ℂ G) (gradedKOne G X)
  map_mul r s := by
    refine (gradedKOne_mul ((r * s) • gradedKOne G X)).symm.trans ?_
    refine congrArg (GradedMonoid.mk (0 + 0)) ?_
    refine (map_smul (gradedKMul X 0 0 (gradedKOne G X)) (r * s) _).trans ?_
    refine (mul_smul r s _).trans ?_
    refine (congrArg (r • ·) (map_smul (gradedKMul X 0 0 (gradedKOne G X)) s _).symm).trans ?_
    exact (LinearMap.map_smul₂ (gradedKMul X 0 0) r _ _).symm
  commutes r x := by
    have h1 : GradedMonoid.mk (0 + x.1) (gradedKMul X 0 x.1 (r • gradedKOne G X) x.2) =
        GradedMonoid.mk x.1 (r • x.2) := by
      rw [LinearMap.map_smul₂, ← map_smul]
      exact gradedKOne_mul _
    have h2 : GradedMonoid.mk (x.1 + 0) (gradedKMul X x.1 0 x.2 (r • gradedKOne G X)) =
        GradedMonoid.mk x.1 (r • x.2) := by
      rw [map_smul, ← LinearMap.map_smul₂]
      exact gradedKMul_one _
    exact h1.trans h2.symm
  smul_def r x := by
    have h1 : GradedMonoid.mk (0 + x.1) (gradedKMul X 0 x.1 (r • gradedKOne G X) x.2) =
        GradedMonoid.mk x.1 (r • x.2) := by
      rw [LinearMap.map_smul₂, ← map_smul]
      exact gradedKOne_mul _
    exact h1.symm

theorem burnside_smul_gradedK {P : GTopPair G} {m : ℤ} (a : BurnsideRing G) (x : GradedK P m) :
    a • x = linearization ℂ G a • x := rfl

/-- **`K_G^*(X)` is an algebra over the Burnside ring `A(G)`.** -/
instance : DirectSum.GAlgebra (BurnsideRing G) (GradedK (ofSpace X : GTopPair G)) where
  toFun := (GAlgebra.toFun (A := GradedK (ofSpace X : GTopPair G))).comp
    (linearization ℂ G).toAddMonoidHom
  map_one := (congrArg _ (map_one (linearization ℂ G))).trans GAlgebra.map_one
  map_mul r s := (congrArg (fun a ↦ GradedMonoid.mk 0 (GAlgebra.toFun
    (A := GradedK (ofSpace X : GTopPair G)) a)) (map_mul (linearization ℂ G) r s)).trans
      (GAlgebra.map_mul _ _)
  commutes r := GAlgebra.commutes (linearization ℂ G r)
  smul_def r := GAlgebra.smul_def (linearization ℂ G r)

instance : IsScalarTower (BurnsideRing G) (repRing ℂ G)
    (⨁ m, GradedK (ofSpace X : GTopPair G) m) := inferInstance

/-- **Graded commutativity**: `y · x = (-1)^{mn} x · y` for `x ∈ K_G^m(X)`, `y ∈ K_G^n(X)`. -/
theorem gradedK_comm {m n : ℤ} (x : GradedK (ofSpace X : GTopPair G) m)
    (y : GradedK (ofSpace X : GTopPair G) n) :
    of (GradedK (ofSpace X : GTopPair G)) n y * of _ m x =
      ((m * n).negOnePow : ℤ) • (of (GradedK (ofSpace X : GTopPair G)) m x * of _ n y) := by
  refine (gradedK_of_mul_of_eq (add_comm n m) y x).trans ?_
  refine (congrArg _ (integralKCup_comm rfl (add_comm n m) x y)).trans ?_
  refine (map_zsmul (of (GradedK (ofSpace X : GTopPair G)) (m + n)) _ _).trans ?_
  exact congrArg _ (gradedK_of_mul_of_eq rfl x y).symm

/-! ### Pullbacks -/

variable {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [CompactSpace Y]
  [T2Space Y]

/-- The pullback `K_G^m(Y) → K_G^m(X) → K_G^*(X)`. -/
def gradedKMapOf (f : EquivariantMap G X Y) (m : ℤ) : GradedK (ofSpace Y : GTopPair G) m →ₗ[
    repRing ℂ G] ⨁ m, GradedK (ofSpace X : GTopPair G) m :=
  lof (repRing ℂ G) ℤ (GradedK (ofSpace X : GTopPair G)) m ∘ₗ gradedKMapDeg m (ofMap f)

omit [Finite G] [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
theorem gradedKMapOf_one (f : EquivariantMap G X Y) :
    gradedKMapOf f 0 (gradedKOne G Y) = (1 : ⨁ m, GradedK (ofSpace X : GTopPair G) m) :=
  congrArg (of (GradedK (ofSpace X : GTopPair G)) 0) (integralKMap_integralKOne f)

theorem gradedKMapOf_mul (f : EquivariantMap G X Y) {m n : ℤ}
    (x : GradedK (ofSpace Y : GTopPair G) m) (y : GradedK (ofSpace Y : GTopPair G) n) :
    gradedKMapOf f (m + n) (gradedKMul Y m n x y) = gradedKMapOf f m x * gradedKMapOf f n y :=
  (congrArg (of (GradedK (ofSpace X : GTopPair G)) (m + n)) (integralKMap_integralKCup
    (P := ofSpace X) rfl isClosed_empty (P' := ofSpace Y) isClosed_empty (ofMap f) x y)).trans
      (of_mul_of _ _).symm

/-- **Pullbacks are homomorphisms of graded algebras** `K_G^*(Y) → K_G^*(X)`. -/
def gradedKMap (f : EquivariantMap G X Y) :
    (⨁ m, GradedK (ofSpace Y : GTopPair G) m) →ₐ[repRing ℂ G]
      ⨁ m, GradedK (ofSpace X : GTopPair G) m :=
  DirectSum.toAlgebra _ _ (gradedKMapOf f) (gradedKMapOf_one f) (gradedKMapOf_mul f)

theorem gradedKMap_of (f : EquivariantMap G X Y) (m : ℤ) (y : GradedK (ofSpace Y : GTopPair G) m) :
    gradedKMap f (of _ m y) = of _ m (gradedKMapDeg m (ofMap f) y) :=
  DirectSum.toSemiring_of (fun m ↦ (gradedKMapOf f m).toAddMonoidHom) (gradedKMapOf_one f)
    (gradedKMapOf_mul f) m y

theorem gradedKMap_id : gradedKMap (.id G X) =
    AlgHom.id (repRing ℂ G) (⨁ m, GradedK (ofSpace X : GTopPair G) m) :=
  DirectSum.algHom_ext _ _ fun m y ↦ (gradedKMap_of _ m y).trans
    (congrArg (of _ m) (LinearMap.congr_fun (integralKMap_id m (ofSpace X : GTopPair G)) y))

theorem gradedKMap_comp {Z : Type u} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    [CompactSpace Z] [T2Space Z] (f : EquivariantMap G X Y) (g : EquivariantMap G Y Z) :
    gradedKMap (g.comp f) = (gradedKMap f).comp (gradedKMap g) :=
  DirectSum.algHom_ext _ _ fun m z ↦ (gradedKMap_of _ m z).trans (((congrArg (of _ m)
    (LinearMap.congr_fun (integralKMap_comp m (ofMap f) (ofMap g)) z)).trans
      (gradedKMap_of f m _).symm).trans (congrArg (gradedKMap f) (gradedKMap_of g m z)).symm)

/-- **The subring of degree zero**: the homomorphism of algebras `K_G(X) → K_G^*(X)`, which is an
isomorphism onto the summand `K_G^0(X)`. -/
def gradedKZeroHom : ContinuousK G X →ₐ[repRing ℂ G] ⨁ m, GradedK (ofSpace X : GTopPair G) m :=
  AlgHom.ofLinearMap (lof (repRing ℂ G) ℤ (GradedK (ofSpace X : GTopPair G)) 0 ∘ₗ
      (degreeZeroEquiv X).symm.toLinearMap) rfl fun a b ↦ by
    refine Eq.trans ?_ (gradedK_of_mul_of_eq (add_zero 0) ((degreeZeroEquiv X).symm a)
      ((degreeZeroEquiv X).symm b)).symm
    refine congrArg (of (GradedK (ofSpace X : GTopPair G)) 0) ((degreeZeroEquiv X).injective ?_)
    refine ((degreeZeroEquiv X).apply_symm_apply _).trans ?_
    refine Eq.trans ?_ (degreeZeroEquiv_cup (add_zero 0) _ _).symm
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem gradedKZeroHom_apply (a : ContinuousK G X) :
    gradedKZeroHom a = of (GradedK (ofSpace X : GTopPair G)) 0 ((degreeZeroEquiv X).symm a) := rfl

theorem gradedKZeroHom_injective :
    Function.Injective (gradedKZeroHom (G := G) (X := X)) :=
  (of_injective _).comp (degreeZeroEquiv X).symm.injective

theorem range_gradedKZeroHom :
    LinearMap.range (gradedKZeroHom (G := G) (X := X)).toLinearMap =
      LinearMap.range (lof (repRing ℂ G) ℤ (GradedK (ofSpace X : GTopPair G)) 0) :=
  Submodule.ext fun z ↦ ((degreeZeroEquiv X).symm.surjective.exists
    (p := fun y ↦ of (GradedK (ofSpace X : GTopPair G)) 0 y = z)).symm

end Ring

/-! ### The graded module of a pair -/

section Module

variable (P : GTopPair G) [CompactSpace P.carrier] [T2Space P.carrier]
  (hP : IsClosed (P.sub : Set P.carrier))

/-- **`K_G^*(X, A)` is a graded module over the graded ring `K_G^*(X)`.** -/
@[implicit_reducible]
def gradedKModule : DirectSum.Gmodule (GradedK (ofSpace P.carrier : GTopPair G)) (GradedK P) where
  smul {m n} x y := integralKCup (rfl : m + n = m + n) hP x y
  one_smul y := gradedK_mk_eq (isCompactT2_quotSpace P hP) (zero_add y.1) _ _
    ((periodicIncl_integralKCup rfl hP _ _).trans (periodicCup_one hP _))
  mul_smul x y z := gradedK_mk_eq (isCompactT2_quotSpace P hP) (add_assoc x.1 y.1 z.1) _ _ (by
    refine (periodicIncl_integralKCup rfl hP _ _).trans ?_
    refine (congrArg (fun w ↦ periodicCup hP w _) (periodicIncl_gradedKMul x.2 y.2)).trans ?_
    refine (periodicCup_assoc hP _ _ _).trans ?_
    refine Eq.trans ?_ (periodicIncl_integralKCup rfl hP _ _).symm
    exact congrArg (periodicCup hP _) (periodicIncl_integralKCup rfl hP y.2 z.2).symm)
  smul_add x := map_add (integralKCup rfl hP x)
  smul_zero x := map_zero (integralKCup rfl hP x)
  add_smul x x' y := LinearMap.map_add₂ (integralKCup rfl hP) x x' y
  zero_smul y := LinearMap.map_zero₂ (integralKCup rfl hP) y

/-- The module structure of `K_G^*(X, A)` on homogeneous elements. -/
theorem gradedKModule_of_smul_of {m n : ℤ} (x : GradedK (ofSpace P.carrier : GTopPair G) m)
    (y : GradedK P n) :
    letI := gradedKModule P hP
    of (GradedK (ofSpace P.carrier : GTopPair G)) m x • of (GradedK P) n y =
      of (GradedK P) (m + n) (integralKCup rfl hP x y) :=
  letI := gradedKModule P hP
  DirectSum.Gmodule.of_smul_of _ _ x y

end Module

end TopComb
