module

public import TopComb.Cohomology.BorelEulerClass
public import TopComb.Cohomology.BorelEulerUniversal
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Connecting
public import TauCeti.Topology.Homotopy.MappingCylinder

/-!
# The relative Thom and Euler classes on the fiberwise cone

Take the mapping cylinder of `X_G → BG` relative to its free end `X_G`. This is the fiberwise
cone pair. Its connecting map identifies reduced Borel cohomology with the relative group
one degree higher when a fixed point exists. We use the signed suspension `(-1)ⁿ δ` so that
it commutes with the action of base classes on the left.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology

namespace TopComb.BorelEuler

open BorelCyclicDegrees
open Volovikov.Periodicity (Cg Fp BG)
open CyclicCohomologyRing (Coh)

variable (p : ℕ) [Fact p.Prime] (X : Type) [TopologicalSpace X] [MulAction (Cg p) X]

/-- Cone each fiber of the Borel projection to the corresponding point of `BG`. -/
def conePair : TopPair :=
  TopPair.of (A := Base p X) (X := TopCat.of (MappingCylinder (borelBaseProj (Cg p) X)))
    (TopCat.ofHom (MappingCylinder.incl (borelBaseProj (Cg p) X)))
    MappingCylinder.isClosedEmbedding_incl.isEmbedding

/-- Relative cohomology of the fiberwise cone pair. -/
abbrev Rel (i : ℕ) := (conePair p X).singularCohomology (Fp p) (ZMod p) (Fp p) i

/-- Pull back a class from `BG` onto the mapping cylinder. -/
def coneBase (i : ℕ) : Coh p i →ₗ[ZMod p] H p (conePair p X).fst i :=
  (TopCat.singularCohomologyMap (R := Fp p) (k := ZMod p) (M := Fp p)
    (TopCat.ofHom (MappingCylinder.proj (borelBaseProj (Cg p) X))) i).hom

lemma coneBase_bijective (i : ℕ) : Function.Bijective (coneBase p X i) := by
  let π := borelBaseProj (Cg p) X
  have : IsIso (TopCat.singularCohomologyMap (R := Fp p) (k := ZMod p) (M := Fp p)
      (TopCat.ofHom (MappingCylinder.proj π)) i) := by
    rw [← MappingCylinder.homotopyEquiv_toFun]
    exact (MappingCylinder.homotopyEquiv π).isIso_singularCohomologyMap _ _ _ _
  exact ConcreteCategory.bijective_of_isIso _

lemma coneBase_restrict (i : ℕ) (u : Coh p i) :
    TopCat.singularCohomologyMap (conePair p X).map i (coneBase p X i u) = baseClass p X i u := by
  let π := borelBaseProj (Cg p) X
  have he : (conePair p X).map ≫ TopCat.ofHom (MappingCylinder.proj π) = projB p X :=
    congrArg TopCat.ofHom MappingCylinder.proj_comp_incl
  change TopCat.singularCohomologyMap (conePair p X).map i
    (TopCat.singularCohomologyMap (TopCat.ofHom (MappingCylinder.proj π)) i u) = _
  erw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, he]
  rfl

/-- The connecting map. -/
def delta (i : ℕ) : H p (Base p X) i →ₗ[ZMod p] Rel p X (i + 1) :=
  ((conePair p X).singularCohomologyδ (Fp p) (ZMod p) (Fp p) i (i + 1) rfl).hom

lemma ker_delta (i : ℕ) : LinearMap.ker (delta p X i) = LinearMap.range (baseClass p X i) := by
  ext x
  constructor
  · intro hx
    have h := (conePair p X).singularCohomology_exact_subspace (Fp p) (ZMod p) (Fp p) i (i + 1) rfl
    rw [ShortComplex.moduleCat_exact_iff] at h
    obtain ⟨z, hz⟩ := h x hx
    obtain ⟨u, rfl⟩ := (coneBase_bijective p X i).2 z
    exact ⟨u, (coneBase_restrict p X i u).symm.trans hz⟩
  · rintro ⟨u, rfl⟩
    rw [LinearMap.mem_ker, ← coneBase_restrict]
    exact ConcreteCategory.congr_hom
      ((conePair p X).singularCohomologyMap_comp_singularCohomologyδ
        (Fp p) (ZMod p) (Fp p) i (i + 1) rfl) (coneBase p X i u)

lemma delta_surjective (h : (MulAction.fixedPoints (Cg p) X).Nonempty) (i : ℕ) :
    Function.Surjective (delta p X i) := by
  intro y
  have he := (conePair p X).singularCohomology_exact_relative (Fp p) (ZMod p) (Fp p) i (i + 1) rfl
  rw [ShortComplex.moduleCat_exact_iff] at he
  apply he y
  let z := (conePair p X).singularCohomologyπ (Fp p) (ZMod p) (Fp p) (i + 1) y
  change z = 0
  obtain ⟨u, hu⟩ := (coneBase_bijective p X (i + 1)).2 z
  have hi : Function.Injective (baseClass p X (i + 1)) :=
    borelBaseCohomologyPullback_injective h _
  have hu' : u = 0 := by
    apply hi
    rw [map_zero, ← coneBase_restrict, hu]
    exact ConcreteCategory.congr_hom
      ((conePair p X).singularCohomologyπ_comp_singularCohomologyMap
        (Fp p) (ZMod p) (Fp p) (i + 1)) y
  rw [← hu, hu', map_zero]

/-- Suspension of a reduced Borel class to the relative cohomology of the cone pair. -/
def suspend (i : ℕ) : ReducedBorel p X i →ₗ[ZMod p] Rel p X (i + 1) :=
  ((-1 : ℤ) ^ i) • (LinearMap.range (baseClass p X i)).liftQ (delta p X i) (ker_delta p X i).ge

lemma suspend_apply (i : ℕ) (z : H p (Base p X) i) :
    suspend p X i (reduceB p X i z) = ((-1 : ℤ) ^ i) • delta p X i z := by
  rw [suspend, LinearMap.smul_apply, reduceB, Submodule.mkQ_apply, Submodule.liftQ_apply]

lemma sign_cancel {A : Type} [AddCommGroup A] (i : ℕ) (x : A) :
    ((-1 : ℤ) ^ i) • ((-1 : ℤ) ^ i) • x = x := by
  rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_zsmul]

theorem suspend_bijective (h : (MulAction.fixedPoints (Cg p) X).Nonempty) (i : ℕ) :
    Function.Bijective (suspend p X i) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨y, rfl⟩ := (LinearMap.range (baseClass p X i)).mkQ_surjective x
    rw [suspend_apply] at hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← ker_delta, LinearMap.mem_ker]
    exact (sign_cancel i _).symm.trans (by rw [hx, smul_zero])
  · intro y
    obtain ⟨u, hu⟩ := delta_surjective p X h i (((-1 : ℤ) ^ i) • y)
    exact ⟨reduceB p X i u, by rw [suspend_apply, hu, sign_cancel]⟩

/-- Cup product of a class from `BG` with a relative class of the cone pair. -/
def coneCup {a b c : ℕ} (h : a + b = c) (u : Coh p a) :
    Rel p X b →ₗ[ZMod p] Rel p X c :=
  (conePair p X).singularCup (ZMod p) (λ_ (Fp p)).inv (λ_ (Fp p)).hom a b c h (coneBase p X a u)

lemma delta_action {a b c : ℕ} (h : a + b = c) (u : Coh p a) (x : H p (Base p X) b) :
    delta p X c (action p X u b c h x) =
      ((-1 : ℤ) ^ a) • coneCup p X (show a + (b + 1) = c + 1 by omega) u (delta p X b x) := by
  have e := TopPair.singularCohomologyδ_singularCup (ZMod p) (conePair p X)
    (λ_ (Fp p)).inv (λ_ (Fp p)).hom h rfl rfl (by omega) (coneBase p X a u) x
  rw [coneBase_restrict] at e
  exact e

lemma suspend_action {a b c : ℕ} (h : a + b = c) (u : Coh p a) (x : H p (Base p X) b) :
    suspend p X c (reduceB p X c (action p X u b c h x)) =
      coneCup p X (show a + (b + 1) = c + 1 by omega) u (suspend p X b (reduceB p X b x)) := by
  rw [suspend_apply, suspend_apply, delta_action, map_zsmul]
  subst c
  rw [pow_add, mul_comm ((-1 : ℤ) ^ a), mul_smul, sign_cancel]

variable {X} {Y : Type} [TopologicalSpace Y] [MulAction (Cg p) Y]

/-- Extend an equivariant map along each cone coordinate. -/
def cylinderMap (f : EquivariantMap (Cg p) X Y) :
    C(MappingCylinder (borelBaseProj (Cg p) X), MappingCylinder (borelBaseProj (Cg p) Y)) :=
  MappingCylinder.lift (f := borelBaseProj (Cg p) X)
    ((MappingCylinder.mkCyl (borelBaseProj (Cg p) Y)).comp
      ⟨fun v => (v.1, borelMap f v.2), continuous_fst.prodMk
        ((borelMap f).continuous.comp continuous_snd)⟩)
    (MappingCylinder.mkBase (borelBaseProj (Cg p) Y)) (by
      intro x
      rw [ContinuousMap.comp_apply]
      change MappingCylinder.mkCyl _ (1, borelMap f x) = _
      rw [MappingCylinder.mkCyl_one]
      exact congrArg _ (DFunLike.congr_fun (borelBaseProj_comp_borelMap f) x))

lemma cylinderMap_incl (f : EquivariantMap (Cg p) X Y) (x : borelSpace (Cg p) X) :
    MappingCylinder.incl (borelBaseProj (Cg p) Y) (borelMap f x) =
      cylinderMap p f (MappingCylinder.incl (borelBaseProj (Cg p) X) x) := by
  rw [cylinderMap, MappingCylinder.incl_apply, MappingCylinder.incl_apply,
    MappingCylinder.lift_mkCyl]
  rfl

/-- Map of the cone pairs induced by an equivariant map. -/
def coneMap (f : EquivariantMap (Cg p) X Y) : conePair p X ⟶ conePair p Y :=
  TopPair.ofHom (TopCat.ofHom (cylinderMap p f)) (TopCat.ofHom (borelMap f))
    (TopCat.ext (cylinderMap_incl p f))

lemma coneMap_snd (f : EquivariantMap (Cg p) X Y) :
    TopPair.Hom.snd (coneMap p f) = TopCat.ofHom (borelMap f) := rfl

/-- Pull back relative classes along the map of cone pairs. -/
def conePull (f : EquivariantMap (Cg p) X Y) (i : ℕ) : Rel p Y i →ₗ[ZMod p] Rel p X i :=
  (TopPair.singularCohomologyMap (R := Fp p) (M := Fp p) (k := ZMod p) (coneMap p f) i).hom

lemma conePull_suspend (f : EquivariantMap (Cg p) X Y) (i : ℕ) (x : ReducedBorel p Y i) :
    conePull p f (i + 1) (suspend p Y i x) = suspend p X i (reducedBorelPull p f i x) := by
  obtain ⟨x, rfl⟩ := (LinearMap.range (baseClass p Y i)).mkQ_surjective x
  rw [suspend_apply, reducedBorelPull_apply, suspend_apply, map_zsmul]
  have e := TopPair.singularCohomologyδ_naturality (R := Fp p) (M := Fp p) (k := ZMod p)
    (coneMap p f) i (i + 1) rfl
  rw [coneMap_snd] at e
  exact congrArg (((-1 : ℤ) ^ i) • ·) (ConcreteCategory.congr_hom e x)

/-- The signed suspension of an orientation of a trivial-action space. -/
def trivialThom (hX : ∀ (g : Cg p) (x : X), g • x = x) (i : ℕ)
    (x : Reduced p X i) : Rel p X (i + 1) :=
  suspend p X i (external p hX (zero_add i) (BG p).singularCohomologyZeroOne x)

lemma suspend_external (hX : ∀ (g : Cg p) (x : X), g • x = x)
    {a b c : ℕ} (h : a + b = c) (u : Coh p a) (y : Reduced p X b) :
    suspend p X c (external p hX h u y) =
      coneCup p X (show a + (b + 1) = c + 1 by omega) u (trivialThom p hX b y) := by
  obtain ⟨z, rfl⟩ := (constants p X b).mkQ_surjective y
  rw [trivialThom, external_apply, external_apply, action_one, LinearMap.id_apply, suspend_action]

variable {p} {n r : ℕ}
  [ContinuousConstSMul (Cg p) X] [T2Space X]

/-- The relative Thom isomorphism on orientations of the sphere. -/
def relativeThom (hX : SphereAction p X n r) :
    Reduced p X n ≃ₗ[ZMod p] Rel p X (n + 1) :=
  let x := hX.fixed.nonempty.some
  hX.thom.trans (LinearEquiv.ofBijective (suspend p X n)
    (suspend_bijective p X ⟨x.val, x.property⟩ n))

/-- **tom Dieck III.(4.25)** in relative cohomology. On restriction to the fixed pair,
the Thom class is the cup product of the Euler class with its fixed sphere counterpart. -/
theorem relativeThom_restrict (hX : SphereAction p X n r) (x : Reduced p X n)
    {y : Reduced p (Fixed p X) r} (hy : y ≠ 0) :
    conePull p (inclusion p X) (n + 1) (relativeThom hX x) =
      coneCup p (Fixed p X) (show n - r + (r + 1) = n + 1 by have := hX.le; omega)
        (euler hX x hy) (trivialThom p (fixed_trivial p X) r y) := by
  change conePull p (inclusion p X) (n + 1) (suspend p X n (hX.thom x)) = _
  rw [conePull_suspend, euler_spec hX x hy, suspend_external]

theorem relativeThom_degree [ContinuousConstSMul (Cg p) Y] [T2Space Y] {r' : ℕ}
    (hX : SphereAction p X n r) (hY : SphereAction p Y n r')
    {x : Reduced p X n} (hx : x ≠ 0) (y : Reduced p Y n) (f : EquivariantMap (Cg p) X Y) :
    conePull p f (n + 1) (relativeThom hY y) = degree p hX.sphere hx y f • relativeThom hX x := by
  change conePull p f (n + 1) (suspend p Y n (hY.thom y)) =
    _ • suspend p X n (hX.thom x)
  rw [conePull_suspend, thom_natural hX hY, degree_spec p hX.sphere hx y f, map_smul, map_smul]

omit [T2Space X] in
/-- For the empty fixed sphere the Euler class admits a lift to relative cohomology. -/
theorem freeEuler_relative (hX : IsSphere p X n) (x : Reduced p X n) :
    ∃ z : Rel p X (n + 1), (conePair p X).singularCohomologyπ (Fp p) (ZMod p) (Fp p)
      (n + 1) z = coneBase p X (n + 1) (freeEuler hX x) := by
  have he := (conePair p X).singularCohomology_exact_space (Fp p) (ZMod p) (Fp p) (n + 1)
  rw [ShortComplex.moduleCat_exact_iff] at he
  exact he _ ((coneBase_restrict p X _ _).trans (baseClass_freeEuler hX x))

end TopComb.BorelEuler
