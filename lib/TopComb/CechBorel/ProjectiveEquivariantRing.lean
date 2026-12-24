module

public import TopComb.CechBorel.ProjectiveCohomologyRing
public import TopComb.CechBorel.Lifts
public import TopComb.CechBorel.CupCommutative

/-!
# The Čech–Borel cohomology ring

For a group `G` of order `p` acting on a space `X` the direct sum
`Ȟ_G^*(X; ℤ_p) = ⨁ₙ Ȟⁿ_G(X; ℤ_p)` is an associative graded `ℤ_p`-algebra under the cup product.

* `TopComb.CechBorel.BorelRing p G X`: the graded ring `Ȟ_G^*(X; ℤ_p)`;
* `TopComb.CechBorel.borelRingMap`: the algebra map of an equivariant map;
* `TopComb.CechBorel.fibreRingMap`: the restriction to the fibre `Ȟ_G^*(X; ℤ_p) → Ȟ^*(X; ℤ_p)`;
* `TopComb.CechBorel.baseRingMap`: for a trivial action, the map
  `Ȟ^*(X; ℤ_p) → Ȟ_G^*(X; ℤ_p)` along `X × BG → X`.

These rings are used for Chapter VII of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972).
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum TopComb.Smith

universe u

namespace TopComb.CechBorel

section Ring

variable (p : ℕ) [Fact p.Prime] (G : Type) [Group G] (X : Type u) [TopologicalSpace X]
  [MulAction G X]

/-- The Čech–Borel cohomology group `Ȟⁿ_G(X; ℤ_p)`. -/
abbrev BorelGroup (n : ℕ) : Type u := HG p G (∅ : Set X) n

variable {p G X}

/-- The cup product `Ȟᵃ_G(X; ℤ_p) × Ȟᵇ_G(X; ℤ_p) → Ȟⁿ_G(X; ℤ_p)`, `a + b = n`. -/
abbrev borelCup {a b n : ℕ} (h : a + b = n) :
    BorelGroup p G X a →ₗ[ZMod p] BorelGroup p G X b →ₗ[ZMod p] BorelGroup p G X n :=
  cup (scalarPairing (trivialCoeff G (Fp.{u} p))) Set.univ (Set.empty_subset _) h

/-- The class `1 ∈ Ȟ⁰_G(X; ℤ_p)`. -/
def borelOne : BorelGroup p G X 0 := unitClass Set.univ (ULift.up 1) fun _ => rfl

/-- The cup product on `Ȟ_G^*(X; ℤ_p)` is associative. -/
theorem borelCup_assoc {a b c m m' n : ℕ} (h₁₂ : a + b = m) (h : m + c = n)
    (h₂₃ : b + c = m') (h' : a + m' = n) (x : BorelGroup p G X a) (y : BorelGroup p G X b)
    (z : BorelGroup p G X c) :
    borelCup h (borelCup h₁₂ x y) z = borelCup h' x (borelCup h₂₃ y z) :=
  cup_assoc _ _ _ _ (fun (a b c : Fp.{u} p) => mul_smul a.down b.down c)
    _ _ _ _ _ _ _ _ _ _ _

/-- The class `1` is a left unit for the cup product. -/
theorem borelCup_one_left {b : ℕ} (h : 0 + b = b) (x : BorelGroup p G X b) :
    borelCup h borelOne x = x :=
  one_cup _ _ _ (fun a => one_smul _ a) _ _

/-- The class `1` is a right unit for the cup product. -/
theorem borelCup_one_right {a : ℕ} (h : a + 0 = a) (x : BorelGroup p G X a) :
    borelCup h x borelOne = x :=
  cup_one _ _ _ (fun a : Fp.{u} p => ULift.down_injective (mul_one a.down)) _ _

/-- Cup products in equal degrees agree in the graded monoid. -/
theorem gradedMk_borelCup {a b n : ℕ} (h : a + b = n) (x : BorelGroup p G X a)
    (y : BorelGroup p G X b) :
    GradedMonoid.mk (A := BorelGroup p G X) (a + b) (borelCup rfl x y) =
      GradedMonoid.mk n (borelCup h x y) := by
  subst h
  rfl

/-- The unit of the graded ring. -/
instance borelGOne : GradedMonoid.GOne (BorelGroup p G X) := ⟨borelOne⟩

/-- The product of the graded ring is the cup product. -/
instance borelGMul : GradedMonoid.GMul (BorelGroup p G X) := ⟨fun a b => borelCup rfl a b⟩

/-- The cup product gives a graded monoid. -/
instance borelGMonoid : GradedMonoid.GMonoid (BorelGroup p G X) where
  one_mul a := (gradedMk_borelCup (zero_add _) _ _).trans (congrArg _ (borelCup_one_left _ _))
  mul_one a := (gradedMk_borelCup (add_zero _) _ _).trans (congrArg _ (borelCup_one_right _ _))
  mul_assoc a b c := (gradedMk_borelCup (add_assoc _ _ _) _ _).trans
    (congrArg _ (borelCup_assoc rfl _ rfl rfl _ _ _))

/-- The cohomology groups form a graded ring. -/
instance borelGRing : GRing (BorelGroup p G X) where
  mul_zero a := map_zero _
  zero_mul b := by
    change borelCup rfl 0 b = 0
    rw [map_zero, LinearMap.zero_apply]
  mul_add a b c := map_add _ _ _
  add_mul a b c := by
    change borelCup rfl (a + b) c = borelCup rfl a c + borelCup rfl b c
    rw [map_add, LinearMap.add_apply]
  natCast n := n • borelOne
  natCast_zero := zero_smul _ _
  natCast_succ n := succ_nsmul _ _
  intCast n := n • borelOne
  intCast_ofNat n := natCast_zsmul _ _
  intCast_negSucc_ofNat n := negSucc_zsmul _ _

/-- The structure map `ℤ_p → Ȟ⁰_G(X; ℤ_p)`, `r ↦ r · 1`. -/
def borelUnit : ZMod p →+ BorelGroup p G X 0 where
  toFun r := r • borelOne
  map_zero' := zero_smul _ _
  map_add' _ _ := add_smul _ _ _

/-- The product with the class `r · 1` from the left is multiplication by `r`. -/
theorem borelCup_unit_left (r : ZMod p) {b : ℕ} (h : 0 + b = b) (x : BorelGroup p G X b) :
    borelCup h (borelUnit r) x = r • x := by
  change borelCup h (r • borelOne) x = r • x
  rw [map_smul, LinearMap.smul_apply, borelCup_one_left]

/-- The product with the class `r · 1` from the right is multiplication by `r`. -/
theorem borelCup_unit_right (r : ZMod p) {b : ℕ} (h : b + 0 = b) (x : BorelGroup p G X b) :
    borelCup h x (borelUnit r) = r • x := by
  change borelCup h x (r • borelOne) = r • x
  rw [map_smul, borelCup_one_right]

/-- The cohomology groups form a graded algebra over `ℤ_p`. -/
instance borelGAlgebra : GAlgebra (ZMod p) (BorelGroup p G X) where
  toFun := borelUnit
  map_one := one_smul _ _
  map_mul r s := by
    refine Eq.trans ?_ (gradedMk_borelCup (zero_add 0) _ _).symm
    refine congrArg _ (Eq.trans ?_ (borelCup_unit_left r _ _).symm)
    exact mul_smul r s borelOne
  commutes r x := by
    refine (gradedMk_borelCup (zero_add _) _ _).trans
      (Eq.trans ?_ (gradedMk_borelCup (add_zero _) _ _).symm)
    exact congrArg _ ((borelCup_unit_left r _ _).trans (borelCup_unit_right r _ _).symm)
  smul_def r x := by
    refine Eq.trans ?_ (gradedMk_borelCup (zero_add _) _ _).symm
    exact congrArg (GradedMonoid.mk _) (borelCup_unit_left r _ _).symm

variable (p G X) in
/-- **The Čech–Borel cohomology ring** `Ȟ_G^*(X; ℤ_p) = ⨁ₙ Ȟⁿ_G(X; ℤ_p)` with the cup product. -/
abbrev BorelRing : Type u := ⨁ n, BorelGroup p G X n

/-- The product of two homogeneous classes is their cup product. -/
theorem borelOf_mul_of_eq {a b n : ℕ} (h : a + b = n) (x : BorelGroup p G X a)
    (y : BorelGroup p G X b) :
    (DirectSum.of (BorelGroup p G X) a x * DirectSum.of (BorelGroup p G X) b y :
      BorelRing p G X) = DirectSum.of (BorelGroup p G X) n (borelCup h x y) := by
  subst h
  exact DirectSum.of_mul_of x y

/-- The unit of the ring `Ȟ_G^*(X; ℤ_p)` is the class `1` of degree `0`. -/
theorem borelOf_one : DirectSum.of (BorelGroup p G X) 0 borelOne = 1 := rfl

/-- **Graded commutativity** of homogeneous classes if one of the degrees is even or `p = 2`. -/
theorem borelOf_mul_comm {a b : ℕ} (h : p = 2 ∨ Even a ∨ Even b) (x : BorelGroup p G X a)
    (y : BorelGroup p G X b) :
    (DirectSum.of (BorelGroup p G X) a x * DirectSum.of (BorelGroup p G X) b y :
      BorelRing p G X) = DirectSum.of (BorelGroup p G X) b y * DirectSum.of _ a x := by
  have e : ((-1 : ZMod p) ^ (a * b)) = 1 := by
    rcases h with rfl | h
    · have : (-1 : ZMod 2) = 1 := CharTwo.neg_eq 1
      rw [this, one_pow]
    · exact (Nat.even_mul.2 h).neg_one_pow
  rw [borelOf_mul_of_eq rfl, borelOf_mul_of_eq (add_comm b a)]
  refine congrArg _ ((cup_comm (scalarPairing (trivialCoeff G (Fp.{u} p)))
    (scalarPairing (trivialCoeff G (Fp.{u} p)))
    (fun a b : Fp.{u} p => ULift.down_injective (mul_comm b.down a.down)) _ (Set.empty_subset _)
    rfl (add_comm b a) x y).trans ?_)
  rw [e, one_smul]

variable {Y : Type u} [TopologicalSpace Y] [MulAction G Y]

/-- The map `f^* : Ȟⁿ_G(Y; ℤ_p) → Ȟⁿ_G(X; ℤ_p)` of an equivariant map `f : X → Y`. -/
abbrev borelGroupMap {f : X → Y} (hf : Continuous f) (hfe : ∀ (g : G) x, f (g • x) = g • f x)
    (n : ℕ) : BorelGroup p G Y n →ₗ[ZMod p] BorelGroup p G X n :=
  (cohomologyInMap (MonoidHom.id G) hf hfe (Set.subset_univ _) (Set.empty_subset _)
    (CoeffHom.id (trivialCoeff G (Fp.{u} p))) n).hom

/-- The homomorphism `f^*` of an equivariant map `f` preserves cup products. -/
theorem borelGroupMap_cup {f : X → Y} (hf : Continuous f)
    (hfe : ∀ (g : G) x, f (g • x) = g • f x) {a b n : ℕ} (h : a + b = n)
    (x : BorelGroup p G Y a) (y : BorelGroup p G Y b) :
    borelGroupMap hf hfe n (borelCup h x y) =
      borelCup h (borelGroupMap hf hfe a x) (borelGroupMap hf hfe b y) :=
  cohomologyInMap_cup hf hfe _ _ _ _ _ _ _ _ _ _ _ (fun _ _ => rfl) h x y

/-- The homomorphism `f^*` of an equivariant map `f` preserves the class `1`. -/
theorem borelGroupMap_one {f : X → Y} (hf : Continuous f)
    (hfe : ∀ (g : G) x, f (g • x) = g • f x) :
    borelGroupMap (p := p) hf hfe 0 borelOne = borelOne :=
  cohomologyInMap_unitClass hf hfe _ _ _ _ _ _

/-- The map of an equivariant map on classes of degree `n`, with values in the cohomology ring. -/
def borelRingMapAux {f : X → Y} (hf : Continuous f) (hfe : ∀ (g : G) x, f (g • x) = g • f x)
    (n : ℕ) : BorelGroup p G Y n →ₗ[ZMod p] BorelRing p G X :=
  DirectSum.lof (ZMod p) ℕ (BorelGroup p G X) n ∘ₗ borelGroupMap hf hfe n

/-- **The ring map of an equivariant map** `f^* : Ȟ_G^*(Y; ℤ_p) → Ȟ_G^*(X; ℤ_p)`. -/
def borelRingMap {f : X → Y} (hf : Continuous f) (hfe : ∀ (g : G) x, f (g • x) = g • f x) :
    BorelRing p G Y →ₐ[ZMod p] BorelRing p G X :=
  DirectSum.toAlgebra (ZMod p) (BorelGroup p G Y) (borelRingMapAux hf hfe)
    (congrArg (DirectSum.of (BorelGroup p G X) 0) (borelGroupMap_one hf hfe))
    fun {a b} x y => (congrArg (DirectSum.of (BorelGroup p G X) (a + b))
      (borelGroupMap_cup hf hfe rfl x y)).trans (borelOf_mul_of_eq rfl _ _).symm

/-- The ring homomorphism `f^*` of an equivariant map on a class of degree `n`. -/
theorem borelRingMap_of {f : X → Y} (hf : Continuous f) (hfe : ∀ (g : G) x, f (g • x) = g • f x)
    (n : ℕ) (x : BorelGroup p G Y n) :
    borelRingMap hf hfe (DirectSum.of (BorelGroup p G Y) n x) =
      DirectSum.of (BorelGroup p G X) n (borelGroupMap hf hfe n x) :=
  DirectSum.toModule_lof (ZMod p) n x

omit [Fact p.Prime] in
/-- The comparison of the Čech–Borel cohomology for the trivial group with Čech cohomology is
multiplicative. -/
theorem trivialGroupIso_ringCup {a b n : ℕ} (h : a + b = n)
    (x : cohomology (G := PUnit.{1}) (∅ : Set X) (trivialCoeff PUnit.{1} (Fp.{u} p)) a)
    (y : cohomology (G := PUnit.{1}) (∅ : Set X) (trivialCoeff PUnit.{1} (Fp.{u} p)) b) :
    (trivialGroupIso (∅ : Set X) (Fp.{u} p) n).hom.hom
      (cup (scalarPairing (trivialCoeff PUnit.{1} (Fp.{u} p))) Set.univ
        (Set.empty_subset (∅ ∪ ∅)) h x y) =
      Cech.ringCup h ((trivialGroupIso (∅ : Set X) (Fp.{u} p) a).hom.hom x)
        ((trivialGroupIso (∅ : Set X) (Fp.{u} p) b).hom.hom y) :=
  trivialGroupIso_cup _ _ h x y

omit [Fact p.Prime] in
/-- The comparison of Čech–Borel cohomology for the trivial group with Čech cohomology, after its
inverse, is the identity. -/
theorem trivialGroupIso_hom_inv {n : ℕ} (x : Cech.CohomologyGroup (ZMod p) X n) :
    (trivialGroupIso (∅ : Set X) (Fp.{u} p) n).hom.hom
      ((trivialGroupIso (∅ : Set X) (Fp.{u} p) n).inv.hom x) = x :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (trivialGroupIso (∅ : Set X) (Fp.{u} p) n).inv_hom_id) x

omit [Fact p.Prime] in
/-- The inverse of the comparison for the trivial group, after the comparison, is the identity. -/
theorem trivialGroupIso_inv_hom {n : ℕ}
    (x : cohomology (G := PUnit.{1}) (∅ : Set X) (trivialCoeff PUnit.{1} (Fp.{u} p)) n) :
    (trivialGroupIso (∅ : Set X) (Fp.{u} p) n).inv.hom
      ((trivialGroupIso (∅ : Set X) (Fp.{u} p) n).hom.hom x) = x :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (trivialGroupIso (∅ : Set X) (Fp.{u} p) n).hom_inv_id) x

/-- The unit of the Čech–Borel cohomology for the trivial group. -/
theorem trivialGroupIso_one : (trivialGroupIso (∅ : Set X) (Fp.{u} p) 0).hom.hom
    (unitClass Set.univ (ULift.up 1) fun _ => rfl) = Cech.one PUnit.{1} X (ZMod p) := by
  have h := trivialGroupIso_ringCup (p := p) (X := X) (zero_add 0)
    (unitClass Set.univ (ULift.up 1) fun _ => rfl)
    ((trivialGroupIso (∅ : Set X) (Fp.{u} p) 0).inv.hom (Cech.one PUnit.{1} X (ZMod p)))
  rw [trivialGroupIso_hom_inv, Cech.ringCup_one_right] at h
  refine h.symm.trans ?_
  refine (congrArg _ (one_cup _ _ _ (fun a => one_smul _ a) _ _)).trans ?_
  exact trivialGroupIso_hom_inv _

/-- The restriction to the fibre is multiplicative. -/
theorem toCech_borelCup {a b n : ℕ} (h : a + b = n) (x : BorelGroup p G X a)
    (y : BorelGroup p G X b) :
    (toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom (borelCup h x y) =
      Cech.ringCup h ((toCech (G := G) (∅ : Set X) (Fp.{u} p) a).hom x)
        ((toCech (G := G) (∅ : Set X) (Fp.{u} p) b).hom y) := by
  refine (congrArg (trivialGroupIso (∅ : Set X) (Fp.{u} p) n).hom.hom
    (cohomologyInMap_cup (α := (1 : PUnit.{1} →* G)) continuous_id
      (fun _ x => (one_smul G x).symm :
        ∀ (g : PUnit.{1}) (x : X), id (g • x) = (1 : PUnit.{1} →* G) g • id x)
      (scalarPairing (trivialCoeff PUnit.{1} (Fp.{u} p))) _
      (Set.empty_subset (∅ ∪ ∅)) _ _ subset_rfl subset_rfl _ (CoeffHom.ofTrivial _ LinearMap.id)
      (CoeffHom.ofTrivial _ LinearMap.id) _ (fun _ _ => rfl) h x y)).trans ?_
  exact trivialGroupIso_ringCup h _ _

/-- The restriction to the fibre preserves the class `1`. -/
theorem toCech_borelOne :
    (toCech (G := G) (∅ : Set X) (Fp.{u} p) 0).hom borelOne = Cech.one PUnit.{1} X (ZMod p) := by
  refine Eq.trans ?_ (trivialGroupIso_one (p := p) (X := X))
  refine congrArg (trivialGroupIso (∅ : Set X) (Fp.{u} p) 0).hom.hom ?_
  exact cohomologyInMap_unitClass (α := (1 : PUnit.{1} →* G)) continuous_id
    (fun _ x => (one_smul G x).symm :
      ∀ (g : PUnit.{1}) (x : X), id (g • x) = (1 : PUnit.{1} →* G) g • id x)
    subset_rfl subset_rfl
    (CoeffHom.ofTrivial (1 : PUnit.{1} →* G) (LinearMap.id : Fp.{u} p →ₗ[ZMod p] Fp.{u} p))
    (ULift.up 1) (fun _ => rfl) fun _ => rfl

/-- The restriction to the fibre on classes of degree `n`, with values in the cohomology ring. -/
def fibreRingMapAux (n : ℕ) : BorelGroup p G X n →ₗ[ZMod p] Cech.CohomologyRing (ZMod p) X :=
  DirectSum.lof (ZMod p) ℕ (Cech.CohomologyGroup (ZMod p) X) n ∘ₗ
    (toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom

variable (p G X) in
/-- **The restriction to the fibre** `Ȟ_G^*(X; ℤ_p) → Ȟ^*(X; ℤ_p)` as a map of rings. -/
def fibreRingMap : BorelRing p G X →ₐ[ZMod p] Cech.CohomologyRing (ZMod p) X :=
  DirectSum.toAlgebra (ZMod p) (BorelGroup p G X) fibreRingMapAux
    (congrArg (DirectSum.of (Cech.CohomologyGroup (ZMod p) X) 0) toCech_borelOne)
    fun {a b} x y => (congrArg (DirectSum.of (Cech.CohomologyGroup (ZMod p) X) (a + b))
      (toCech_borelCup rfl x y)).trans (Cech.of_mul_of_eq rfl _ _).symm

/-- The restriction to the fibre, as a ring homomorphism, on a class of degree `n`. -/
theorem fibreRingMap_of (n : ℕ) (x : BorelGroup p G X n) :
    fibreRingMap p G X (DirectSum.of (BorelGroup p G X) n x) =
      DirectSum.of (Cech.CohomologyGroup (ZMod p) X) n
        ((toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom x) :=
  DirectSum.toModule_lof (ZMod p) n x

section Trivial

variable (hX : ∀ (g : G) (x : X), g • x = x)

/-- The map along the projection of a space with trivial action is multiplicative. -/
theorem fromBase_ringCup {a b n : ℕ} (h : a + b = n) (x : Cech.CohomologyGroup (ZMod p) X a)
    (y : Cech.CohomologyGroup (ZMod p) X b) :
    (fromBase (G := G) p (∅ : Set X) hX n).hom (Cech.ringCup h x y) =
      borelCup h ((fromBase (G := G) p (∅ : Set X) hX a).hom x)
        ((fromBase (G := G) p (∅ : Set X) hX b).hom y) := by
  have e : (trivialGroupIso (∅ : Set X) (Fp.{u} p) n).inv.hom (Cech.ringCup h x y) =
      cup (scalarPairing (trivialCoeff PUnit.{1} (Fp.{u} p))) Set.univ
        (Set.empty_subset (∅ ∪ ∅)) h ((trivialGroupIso (∅ : Set X) (Fp.{u} p) a).inv.hom x)
          ((trivialGroupIso (∅ : Set X) (Fp.{u} p) b).inv.hom y) := by
    rw [← trivialGroupIso_inv_hom (n := n) (cup _ _ _ _ _ _), trivialGroupIso_ringCup,
      trivialGroupIso_hom_inv, trivialGroupIso_hom_inv]
  refine (congrArg _ e).trans ?_
  exact cohomologyInMap_cup (α := (1 : G →* PUnit.{1})) continuous_id
    (fun g x => hX g x : ∀ (g : G) (x : X), id (g • x) = (1 : G →* PUnit.{1}) g • id x)
    (scalarPairing (trivialCoeff G (Fp.{u} p))) _ _ (Set.empty_subset (∅ ∪ ∅)) subset_rfl
    subset_rfl subset_rfl subset_rfl (CoeffHom.ofTrivial _ LinearMap.id)
    (CoeffHom.ofTrivial _ LinearMap.id) (CoeffHom.ofTrivial _ LinearMap.id) (fun _ _ => rfl) h _ _

/-- The pullback `Ȟ^*(X; ℤ_p) → Ȟ_G^*(X; ℤ_p)` for the trivial action preserves the class `1`. -/
theorem fromBase_one : (fromBase (G := G) p (∅ : Set X) hX 0).hom
    (Cech.one PUnit.{1} X (ZMod p)) = borelOne := by
  have e : (trivialGroupIso (∅ : Set X) (Fp.{u} p) 0).inv.hom (Cech.one PUnit.{1} X (ZMod p)) =
      unitClass Set.univ (ULift.up 1) fun _ => rfl := by
    rw [← trivialGroupIso_one, trivialGroupIso_inv_hom]
  refine (congrArg _ e).trans ?_
  exact cohomologyInMap_unitClass (α := (1 : G →* PUnit.{1})) continuous_id
    (fun g x => hX g x : ∀ (g : G) (x : X), id (g • x) = (1 : G →* PUnit.{1}) g • id x)
    subset_rfl subset_rfl (CoeffHom.ofTrivial _ LinearMap.id) _ (fun _ => rfl) fun _ => rfl

/-- The map along the projection of a space with trivial action on classes of degree `n`, with
values in the cohomology ring. -/
def baseRingMapAux (n : ℕ) : Cech.CohomologyGroup (ZMod p) X n →ₗ[ZMod p] BorelRing p G X :=
  DirectSum.lof (ZMod p) ℕ (BorelGroup p G X) n ∘ₗ (fromBase p (∅ : Set X) hX n).hom

/-- **The ring map of the projection** `Ȟ^*(X; ℤ_p) → Ȟ_G^*(X; ℤ_p)` for a trivial action. -/
def baseRingMap : Cech.CohomologyRing (ZMod p) X →ₐ[ZMod p] BorelRing p G X :=
  DirectSum.toAlgebra (ZMod p) (Cech.CohomologyGroup (ZMod p) X) (baseRingMapAux hX)
    (congrArg (DirectSum.of (BorelGroup p G X) 0) (fromBase_one hX))
    fun {a b} x y => (congrArg (DirectSum.of (BorelGroup p G X) (a + b))
      (fromBase_ringCup hX rfl x y)).trans (borelOf_mul_of_eq rfl _ _).symm

/-- The pullback for the trivial action, as a ring homomorphism, on a class of degree `n`. -/
theorem baseRingMap_of (n : ℕ) (x : Cech.CohomologyGroup (ZMod p) X n) :
    baseRingMap (G := G) hX (DirectSum.of (Cech.CohomologyGroup (ZMod p) X) n x) =
      DirectSum.of (BorelGroup p G X) n ((fromBase p (∅ : Set X) hX n).hom x) :=
  DirectSum.toModule_lof (ZMod p) n x

end Trivial

end Ring

end TopComb.CechBorel
