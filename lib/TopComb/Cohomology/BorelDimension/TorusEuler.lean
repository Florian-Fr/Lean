module

public import TopComb.Cohomology.BorelDimension.JoinThom
public import TopComb.Cohomology.BorelDimension.SphereGysin
public import TopComb.ClassifyingSpaces.CircleActions.TorusFixedPoints
public import TopComb.ClassifyingSpaces.CircleActions.RelativeCohomologyModule

/-!
# Relative Euler classes for torus actions

Let `T = (S¹)ⁿ` and let `K` be a field. For a `T`-space `X` with cone `CX` the group `H^*_T(CX, X;
K)` is a module over the domain `H^*(BT; K)`. If `(CX, X)` has the cohomology of a disk and its
boundary of dimension `d`, for instance if `X` is a cohomology sphere of dimension `d - 1` or empty
with `d = 0`, then the module is free on a Thom class of degree `d`. For an equivariant map `f : Y →
X` of such spaces the relative Euler class `e` is defined by `f^* t_X = e t_Y`. If an element
`s ∈ H^*(BT; K)` annihilates the kernel and the cokernel of `H^*_T(X) → H^*_T(Y)`, then `e` divides
`s²`.

* `TopComb.TorusEuler.Rel`: the module `H^*_T(CX, X; K)`;
* `TopComb.TorusEuler.relMap`: the map induced by an equivariant map;
* `TopComb.TorusEuler.exists_relMap_eq`: the localization argument;
* `TopComb.TorusEuler.IsThom`, `TopComb.TorusEuler.exists_isThom`: Thom classes;
* `TopComb.TorusEuler.IsEuler`, `TopComb.TorusEuler.IsEuler.dvd`: relative Euler classes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set TopCat Topology TauCeti MulAction DirectSum

namespace TopComb.TorusEuler

open BorelDimension TorusBorel

variable {K : Type} [Field K] {n : ℕ} {X Y Z : Type} [TopologicalSpace X]
    [MulAction (Fin n → Circle) X]
  [ContinuousSMul (Fin n → Circle) X] [TopologicalSpace Y] [MulAction (Fin n → Circle) Y]
  [ContinuousSMul (Fin n → Circle) Y] [TopologicalSpace Z] [MulAction (Fin n → Circle) Z]
  [ContinuousSMul (Fin n → Circle) Z]

local notation "T" => Fin n → Circle

/-! ### The module of the cone pair -/

variable (n X) in
/-- The pair `((CX)_T, X_T)`. -/
abbrev conePair : TopPair := JoinBorel.pair (coneBase T X)

variable (n X) in
/-- The section of `(CX)_T → BT` given by the apex. -/
def apexSection : C(MilnorJoin.Base T, JoinBorel.Space T (BorelDimension.Cone X)) :=
  MilnorJoin.onOrbits ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (coneApex T X)))
    fun g _ ↦ Prod.ext rfl (coneApex_mem T X g).symm

variable (n X) in
theorem proj_comp_apexSection :
    ofHom (apexSection n X) ≫ JoinBorel.projHom T (BorelDimension.Cone X) = 𝟙 _ :=
  TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl

/-- The group `H^*_T(CX, X; K)`. -/
abbrev Rel (K : Type) [Field K] (n : ℕ) (X : Type) [TopologicalSpace X]
    [MulAction (Fin n → Circle) X]
    [ContinuousSMul (Fin n → Circle) X] : Type :=
  PairCohomology.Total K (conePair n X)

variable (K n X) in
/-- The homomorphism `H^*(BT; K) → H^*_T(CX; K)`. -/
def scalar : BaseRing K n →+* CohomologyRing K (conePair n X).fst :=
  (cohomologyRingMap (K := K) (JoinBorel.projHom T (BorelDimension.Cone X))).toRingHom

/-- The `H^*(BT; K)`-module `H^*_T(CX, X; K)`. -/
instance relModule : Module (BaseRing K n) (Rel K n X) := Module.compHom _ (scalar K n X)

theorem rel_smul_def (r : BaseRing K n) (x : Rel K n X) : r • x = scalar K n X r • x := rfl

theorem apexSection_scalar (r : BaseRing K n) :
    cohomologyRingMap (ofHom (apexSection n X)) (scalar K n X r) = r := by
  refine (cohomologyRingMap_comp _ (JoinBorel.projHom T (BorelDimension.Cone X)) r).symm.trans ?_
  rw [proj_comp_apexSection, cohomologyRingMap_id]

theorem scalar_apexSection (x : CohomologyRing K (of (JoinBorel.Space T (BorelDimension.Cone X)))) :
    scalar K n X (cohomologyRingMap (ofHom (apexSection n X)) x) = x := by
  let c := EquivariantMap.constOfFixed T (BorelDimension.Cone X) (coneApex T X) (coneApex_mem T X)
  have h : JoinBorel.projHom T (BorelDimension.Cone X) ≫ ofHom (apexSection n X) =
      ofHom (JoinBorel.induced c) :=
    TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl
  refine (cohomologyRingMap_comp _ _ x).symm.trans (DFinsupp.ext fun m ↦ ?_)
  rw [h]
  refine (cohomologyRingMap_apply _ _ _).trans ?_
  exact (LinearMap.congr_fun (JoinBorel.pull_eq_of_homotopic (K := K)
      (equivariantHomotopic_coneApex T X) m)
    (x m)).trans (JoinBorel.pull_id _)

variable (K n X) in
/-- The image of a class of `(CX, X)` in `H^*_T(CX; K) = H^*(BT; K)`. -/
def toBase : Rel K n X →ₗ[BaseRing K n] BaseRing K n where
  toFun x := cohomologyRingMap (ofHom (apexSection n X)) (PairCohomology.forget K (conePair n X) x)
  map_add' x y := (congrArg _ (map_add (PairCohomology.forget K (conePair n X)) x y)).trans
    (map_add (cohomologyRingMap (ofHom (apexSection n X))) _ _)
  map_smul' r x := by
    rw [rel_smul_def, PairCohomology.forget_smul]
    exact (map_mul _ _ _).trans (congrArg (· * _) (apexSection_scalar r))

theorem scalar_toBase (x : Rel K n X) :
    scalar K n X (toBase K n X x) = PairCohomology.forget K (conePair n X) x :=
  scalar_apexSection _

/-! ### The connecting map -/

omit [ContinuousSMul (Fin n → Circle) X] in
theorem joinLeftIncl_comp_fst : (joinLeftIncl T X PUnit.{1}).comp (joinLeftFst T X PUnit.{1}) =
    EquivariantMap.id T (coneBase T X) :=
  EquivariantMap.ext fun z ↦ ConcreteCategory.congr_hom (coneBaseIso T X).hom_inv_id z

omit [ContinuousSMul (Fin n → Circle) X] in
theorem joinLeftFst_comp_incl : (joinLeftFst T X PUnit.{1}).comp (joinLeftIncl T X PUnit.{1}) =
    EquivariantMap.id T X := EquivariantMap.ext fun _ ↦ rfl

variable (K) in
/-- The pullback `H^*(X_T; K) → H^*(Y_T; K)` of an equivariant map as a homomorphism of rings. -/
abbrev pullRing (f : EquivariantMap T Y X) : BorelRing K n X →ₐ[K] BorelRing K n Y :=
  cohomologyRingMap (ofHom (JoinBorel.induced f))

omit [ContinuousSMul (Fin n → Circle) X] [ContinuousSMul (Fin n → Circle) Y]
  [ContinuousSMul (Fin n → Circle) Z] in
theorem pullRing_comp (g : EquivariantMap T Y Z) (f : EquivariantMap T X Y) (z : BorelRing K n Z) :
    pullRing K (g.comp f) z = pullRing K f (pullRing K g z) := by
  refine Eq.trans ?_ (cohomologyRingMap_comp (ofHom (JoinBorel.induced f))
    (ofHom (JoinBorel.induced g)) z)
  exact congrArg (fun h : C(_, _) ↦ cohomologyRingMap (ofHom h) z) (JoinBorel.induced_comp g f)

omit [ContinuousSMul (Fin n → Circle) X] in
theorem pullRing_id (z : BorelRing K n X) : pullRing K (EquivariantMap.id T X) z = z := by
  refine Eq.trans ?_ (cohomologyRingMap_id z)
  exact congrArg (fun h : C(_, _) ↦ cohomologyRingMap (ofHom h) z) JoinBorel.induced_id

omit [ContinuousSMul (Fin n → Circle) X] [ContinuousSMul (Fin n → Circle) Y] in
theorem pullRing_baseMap (f : EquivariantMap T Y X) (r : BaseRing K n) :
    pullRing K f (baseMap K n X r) = baseMap K n Y r := by
  refine (cohomologyRingMap_comp _ _ r).symm.trans ?_
  exact congrArg (fun h : C(_, _) ↦ cohomologyRingMap (ofHom h) r) (JoinBorel.proj_comp_induced f)

omit [ContinuousSMul (Fin n → Circle) X] [ContinuousSMul (Fin n → Circle) Y] in
theorem pullRing_smul (f : EquivariantMap T Y X) (r : BaseRing K n) (x : BorelRing K n X) :
    pullRing K f (r • x) = r • pullRing K f x := by
  rw [baseAlgebra_smul_def, baseAlgebra_smul_def, map_mul, pullRing_baseMap]

omit [ContinuousSMul (Fin n → Circle) X] in
theorem pullRing_fst_incl (y : BorelRing K n (coneBase T X)) :
    pullRing K (joinLeftFst T X PUnit.{1}) (pullRing K (joinLeftIncl T X PUnit.{1}) y) = y := by
  rw [← pullRing_comp, joinLeftIncl_comp_fst, pullRing_id]

omit [ContinuousSMul (Fin n → Circle) X] in
theorem pullRing_incl_fst (x : BorelRing K n X) :
    pullRing K (joinLeftIncl T X PUnit.{1}) (pullRing K (joinLeftFst T X PUnit.{1}) x) = x := by
  rw [← pullRing_comp, joinLeftFst_comp_incl, pullRing_id]

variable (K n X) in
/-- The connecting map `H^*(X_T; K) → H^*_T(CX, X; K)`. -/
def connect : BorelRing K n X →ₗ[BaseRing K n] Rel K n X where
  toFun x := PairCohomology.delta K (conePair n X) (pullRing K (joinLeftFst T X PUnit.{1}) x)
  map_add' x y := (congrArg _ (map_add (pullRing K (joinLeftFst T X PUnit.{1})) x y)).trans
    (map_add (PairCohomology.delta K (conePair n X)) _ _)
  map_smul' r x := by
    have h := PairCohomology.smul_delta_of_odd_eq_zero (K := K) (P := conePair n X)
      (JoinBorel.projHom T (BorelDimension.Cone X))
        (fun _ hn ↦ subsingleton_cohomology_torus_of_odd K _ hn) r
        (pullRing K (joinLeftFst T X PUnit.{1}) x)
    refine Eq.trans ?_ h.symm
    rw [pullRing_smul]
    refine congrArg (fun z ↦ PairCohomology.delta K (conePair n X) (z * _)) ?_
    exact congrArg (fun h : C(_, _) ↦ cohomologyRingMap (ofHom h) r)
      (JoinBorel.proj_comp_induced (Volovikov.subMulActionIncl (coneBase T X))).symm

theorem toBase_eq_zero_iff {w : Rel K n X} : toBase K n X w = 0 ↔ ∃ z, connect K n X z = w := by
  have h1 : toBase K n X w = 0 ↔ PairCohomology.forget K (conePair n X) w = 0 := by
    rw [← scalar_toBase]
    exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ by
      rw [← apexSection_scalar (X := X) (toBase K n X w), h]
      exact map_zero (cohomologyRingMap (ofHom (apexSection n X)))⟩
  refine h1.trans ((PairCohomology.exact_delta (P := conePair n X) w).trans ⟨?_, ?_⟩)
  · rintro ⟨y, rfl⟩
    refine ⟨pullRing K (joinLeftIncl T X PUnit.{1}) y, ?_⟩
    exact congrArg (PairCohomology.delta K (conePair n X)) (pullRing_fst_incl y)
  · rintro ⟨z, rfl⟩
    exact ⟨_, rfl⟩

theorem restrict_scalar (r : BaseRing K n) :
    cohomologyRingMap (conePair n X).map (scalar K n X r) =
      pullRing K (joinLeftFst T X PUnit.{1}) (baseMap K n X r) := by
  refine ((cohomologyRingMap_comp _ _ r).symm.trans ?_).trans (cohomologyRingMap_comp _ _ r)
  exact congrArg (fun h ↦ cohomologyRingMap h r)
    (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

/-- The kernel of the connecting map is the image of `H^*(BT; K)`. -/
theorem connect_eq_zero_iff {z : BorelRing K n X} :
    connect K n X z = 0 ↔ ∃ r, baseMap K n X r = z := by
  have h1 : connect K n X z = 0 ↔ ∃ c, cohomologyRingMap (conePair n X).map c =
      pullRing K (joinLeftFst T X PUnit.{1}) z :=
    PairCohomology.exact_restrict (K := K) (P := conePair n X)
      (pullRing K (joinLeftFst T X PUnit.{1}) z)
  rw [h1]
  constructor
  · rintro ⟨c, hc⟩
    let r : BaseRing K n := cohomologyRingMap (ofHom (apexSection n X)) c
    have h0 : scalar K n X r = c := scalar_apexSection c
    have h : pullRing K (joinLeftFst T X PUnit.{1}) (baseMap K n X r) =
        pullRing K (joinLeftFst T X PUnit.{1}) z :=
      (restrict_scalar r).symm.trans ((congrArg _ h0).trans hc)
    refine ⟨r, ?_⟩
    rw [← pullRing_incl_fst (baseMap K n X r), h, pullRing_incl_fst]
  · rintro ⟨r, rfl⟩
    exact ⟨scalar K n X r, restrict_scalar r⟩

theorem baseMap_eq_zero_iff {r : BaseRing K n} : baseMap K n X r = 0 ↔ ∃ w, toBase K n X w = r := by
  have h1 : baseMap K n X r = 0 ↔ cohomologyRingMap (conePair n X).map (scalar K n X r) = 0 := by
    rw [restrict_scalar]
    refine ⟨fun h ↦ (congrArg _ h).trans (map_zero _), fun h ↦ ?_⟩
    exact (pullRing_incl_fst _).symm.trans ((congrArg _ h).trans (map_zero _))
  refine h1.trans ((PairCohomology.exact_forget (P := conePair n X) _).trans
    (exists_congr fun w ↦ ⟨fun h ↦ ?_, ?_⟩))
  · exact (congrArg (cohomologyRingMap (ofHom (apexSection n X))) h).trans (apexSection_scalar r)
  · rintro rfl
    exact (scalar_toBase w).symm

/-! ### Equivariant maps -/

/-- The map of the pairs `((CY)_T, Y_T) → ((CX)_T, X_T)` of an equivariant map `Y → X`. -/
def conePairMap (f : EquivariantMap T Y X) : conePair n Y ⟶ conePair n X :=
  TopPair.ofHom (X := conePair n Y) (Y := conePair n X) (ofHom (JoinBorel.induced (coneMap f)))
    (ofHom (JoinBorel.induced (coneBaseMap f)))
    (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

theorem conePairMap_proj (f : EquivariantMap T Y X) : TopPair.Hom.fst (conePairMap f) ≫
    JoinBorel.projHom T (BorelDimension.Cone X) = JoinBorel.projHom T (BorelDimension.Cone Y) :=
  TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl

variable (K) in
/-- The map `f^* : H^*_T(CX, X; K) → H^*_T(CY, Y; K)`. -/
def relMap (f : EquivariantMap T Y X) : Rel K n X →ₗ[BaseRing K n] Rel K n Y where
  toFun := PairCohomology.map (conePairMap f)
  map_add' := map_add _
  map_smul' r x := PairCohomology.map_smul_over (conePairMap f) _ _ (conePairMap_proj f) r x

theorem relMap_comp (g : EquivariantMap T Y Z) (f : EquivariantMap T X Y) (w : Rel K n Z) :
    relMap K (g.comp f) w = relMap K f (relMap K g w) := by
  refine Eq.trans ?_ (PairCohomology.map_comp (conePairMap f) (conePairMap g) w)
  refine congrArg (fun h ↦ PairCohomology.map h w)
      (TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ ?_))
  induction z using Quotient.inductionOn
  rfl

theorem toBase_relMap (f : EquivariantMap T Y X) (w : Rel K n X) :
    toBase K n Y (relMap K f w) = toBase K n X w := by
  have h : PairCohomology.forget K (conePair n Y) (relMap K f w) =
      scalar K n Y (toBase K n X w) := by
    refine (PairCohomology.forget_map (conePairMap f) w).trans ?_
    rw [← scalar_toBase]
    refine (cohomologyRingMap_comp _ _ _).symm.trans ?_
    exact congrArg (fun h ↦ cohomologyRingMap h (toBase K n X w)) (conePairMap_proj f)
  exact (congrArg (cohomologyRingMap (ofHom (apexSection n Y))) h).trans (apexSection_scalar _)

theorem relMap_connect (f : EquivariantMap T Y X) (z : BorelRing K n X) :
    relMap K f (connect K n X z) = connect K n Y (pullRing K f z) := by
  refine (PairCohomology.map_delta (conePairMap f) _).trans ?_
  refine congrArg (PairCohomology.delta K (conePair n Y)) ?_
  refine (pullRing_comp (joinLeftFst T X PUnit.{1}) (coneBaseMap f) z).symm.trans ?_
  exact pullRing_comp f (joinLeftFst T Y PUnit.{1}) z

/-- The element `s ∈ H^*(BT; K)` annihilates the kernel and the cokernel of `H^*(X_T) → H^*(Y_T)`.
-/
def Annihilates (s : BaseRing K n) (f : EquivariantMap T Y X) : Prop :=
  (∀ x, pullRing K f x = 0 → s • x = 0) ∧ ∀ y, ∃ x, pullRing K f x = s • y

/-- **Localization of the cone pair.** If `s` annihilates the kernel and the cokernel of
`H^*(X_T) → H^*(Y_T)`, then `s²` annihilates the cokernel of `H^*_T(CX, X) → H^*_T(CY, Y)`. -/
theorem exists_relMap_eq {s : BaseRing K n} {f : EquivariantMap T Y X} (h : Annihilates s f)
    (w : Rel K n Y) : ∃ v, relMap K f v = (s * s) • w := by
  have h1 : pullRing K f (baseMap K n X (toBase K n Y w)) = 0 := by
    rw [pullRing_baseMap, baseMap_eq_zero_iff]
    exact ⟨w, rfl⟩
  have h2 : baseMap K n X (s * toBase K n Y w) = 0 := by
    rw [map_mul]
    exact h.1 _ h1
  obtain ⟨v, hv⟩ := baseMap_eq_zero_iff.1 h2
  obtain ⟨z, hz⟩ := toBase_eq_zero_iff.1 (show toBase K n Y (relMap K f v - s • w) = 0 by
    rw [map_sub, toBase_relMap, hv, map_smul, smul_eq_mul, sub_self])
  obtain ⟨x, hx⟩ := h.2 z
  refine ⟨s • v - connect K n X x, ?_⟩
  rw [map_sub, map_smul, relMap_connect, hx, map_smul, hz, smul_sub, sub_sub_cancel, mul_smul]

/-- If `s` annihilates the kernel and the cokernel of `H^*(X_T) → H^*(Y_T)`, then `s` annihilates
the kernel of `H^*_T(CX, X) → H^*_T(CY, Y)`. -/
theorem smul_eq_zero_of_relMap {s : BaseRing K n} {f : EquivariantMap T Y X} (h : Annihilates s f)
    {w : Rel K n X} (hw : relMap K f w = 0) : s • w = 0 := by
  obtain ⟨z, rfl⟩ := toBase_eq_zero_iff.1 (show toBase K n X w = 0 by
    rw [← toBase_relMap f, hw, map_zero])
  rw [relMap_connect, connect_eq_zero_iff] at hw
  obtain ⟨r, hr⟩ := hw
  have h1 := h.1 (z - baseMap K n X r) (by rw [map_sub, pullRing_baseMap, hr, sub_self])
  rw [← map_smul, connect_eq_zero_iff]
  refine ⟨s * r, ?_⟩
  rw [smul_sub, sub_eq_zero] at h1
  rw [map_mul, h1]
  rfl

/-! ### Thom classes and Euler classes -/

/-- The class `t` of degree `d` is a basis of the `H^*(BT; K)`-module `H^*_T(CX, X; K)`. -/
def IsThom (d : ℕ) (t : PairCohomology.Group K (conePair n X) d) : Prop :=
  Function.Bijective fun r : BaseRing K n ↦ r • (PairCohomology.of d t : Rel K n X)

theorem cohomologyOf_smul {p d m : ℕ} (h : p + d = m)
    (a : CohomologyGroup K (of (MilnorJoin.Base T)) p)
    (t : PairCohomology.Group K (conePair n X) d) :
    (cohomologyOf p a • (PairCohomology.of d t : Rel K n X) : Rel K n X) =
      PairCohomology.of m ((conePair n X).pullbackCup (ModuleCat.of K K)
        (JoinBorel.projHom T (BorelDimension.Cone X)) d p m h t a) := by
  rw [rel_smul_def]
  have h1 : scalar K n X (cohomologyOf p a) =
      cohomologyOf p (cohomologyMap (JoinBorel.projHom T (BorelDimension.Cone X)) p a) :=
        cohomologyRingMap_of _ _ _
  refine (congrArg (· • (PairCohomology.of d t : Rel K n X)) h1).trans ?_
  refine (PairCohomology.cohomologyOf_smul_of h _ t).trans ?_
  exact congrArg _ (BorelDimension.pullbackCup_eq _ h t a).symm

/-- A Thom class in the sense of the groups in the single degrees is a basis of the module. -/
theorem isThom_of_isThomClass {d : ℕ} {t : PairCohomology.Group K (conePair n X) d}
    (ht : JoinBorel.IsThomClass (coneBase T X) t) : IsThom d t := by
  let φ : BaseRing K n →+ Rel K n X :=
    (AddMonoidHom.flip (smulAddHom (BaseRing K n) (Rel K n X))) (PairCohomology.of d t)
  have hφ (r : BaseRing K n) : φ r = r • (PairCohomology.of d t : Rel K n X) := rfl
  have hc (r : BaseRing K n) (p : ℕ) : φ r (p + d) = (conePair n X).pullbackCup (ModuleCat.of K K)
      (JoinBorel.projHom T (BorelDimension.Cone X)) d p (p + d) rfl t (r p) := by
    refine PairCohomology.directSum_ext_apply (K := K)
      ((DirectSum.component K ℕ _ (p + d)).toAddMonoidHom.comp φ)
      (((conePair n X).pullbackCup (ModuleCat.of K K)
        (JoinBorel.projHom T (BorelDimension.Cone X)) d p (p + d) rfl
        t).toAddMonoidHom.comp (DirectSum.component K ℕ _ p).toAddMonoidHom) (fun q a ↦ ?_) r
    change (cohomologyOf q a • (PairCohomology.of d t : Rel K n X) : Rel K n X) (p + d) =
      (conePair n X).pullbackCup (ModuleCat.of K K)
        (JoinBorel.projHom T (BorelDimension.Cone X)) d p (p + d) rfl t
        (cohomologyOf q a p)
    rw [cohomologyOf_smul (rfl : q + d = q + d)]
    by_cases h : q = p
    · subst h
      rw [DirectSum.lof_apply, DirectSum.lof_apply]
    · refine (DirectSum.of_eq_of_ne _ _ _ fun h' ↦ h (by omega)).trans ?_
      rw [show cohomologyOf q a p = 0 from DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero]
  constructor
  · refine (injective_iff_map_eq_zero φ).2 fun r hr ↦ DFinsupp.ext fun p ↦ ?_
    refine (ht.bijective p (p + d) rfl).1 ?_
    rw [← hc, hr]
    exact (map_zero _).symm
  · refine fun w ↦ PairCohomology.mem_range_of_components φ w fun m ↦ ?_
    rcases lt_or_ge m d with hm | hm
    · have := ht.vanish m hm
      rw [Subsingleton.elim (w m) 0, map_zero]
      exact zero_mem _
    · obtain ⟨p, hp⟩ : ∃ p, p + d = m := ⟨m - d, by omega⟩
      obtain ⟨a, ha⟩ := (ht.bijective p m hp).2 (w m)
      exact ⟨cohomologyOf p a, (cohomologyOf_smul hp a t).trans (congrArg _ ha)⟩

/-- **The Thom isomorphism** for a cone pair with the cohomology of a disk and its boundary. -/
theorem exists_isThomClass {d : ℕ}
    {u : (conePairTop T X).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) d}
    (hu : IsGenerator (k := K) u) :
    ∃ t : PairCohomology.Group K (conePair n X) d, JoinBorel.IsThomClass (coneBase T X) t := by
  obtain ⟨t, -, ht⟩ := JoinBorel.exists_thomClass (coneBase T X) hu
  exact ⟨t, ht⟩

/-- The class `e` is the **relative Euler class** of `f : Y → X` for the classes `u` of `(CY, Y)`
and `t` of `(CX, X)`: `f^* t = e u`. -/
def IsEuler (f : EquivariantMap T Y X) {r d : ℕ} (u : PairCohomology.Group K (conePair n Y) r)
    (t : PairCohomology.Group K (conePair n X) d) (e : BaseRing K n) : Prop :=
  relMap K f (PairCohomology.of d t) = e • (PairCohomology.of r u : Rel K n Y)

/-- If `s` annihilates the kernel and the cokernel of `H^*(X_T) → H^*(Y_T)`, then the relative Euler
class divides `s²`. -/
theorem IsEuler.dvd {f : EquivariantMap T Y X} {r d : ℕ}
    {u : PairCohomology.Group K (conePair n Y) r} {t : PairCohomology.Group K (conePair n X) d}
    (hu : IsThom r u) (ht : IsThom d t) {e : BaseRing K n} (he : IsEuler f u t e)
    {s : BaseRing K n} (hs : Annihilates s f) : ∃ a, s * s = a * e := by
  obtain ⟨v, hv⟩ := exists_relMap_eq hs (PairCohomology.of r u : Rel K n Y)
  obtain ⟨a, rfl⟩ := ht.2 v
  refine ⟨a, hu.1 ?_⟩
  change (s * s) • _ = (a * e) • _
  rw [← hv, mul_smul, ← he]
  exact (relMap K f).map_smul a _

/-- **Relative Euler classes are multiplicative.** -/
theorem IsEuler.comp {f : EquivariantMap T Z X} {g : EquivariantMap T Y Z} {r q d : ℕ}
    {u : PairCohomology.Group K (conePair n Y) r} (hu : IsThom r u)
    {v : PairCohomology.Group K (conePair n Z) q} {t : PairCohomology.Group K (conePair n X) d}
    {a b c : BaseRing K n} (hf : IsEuler f v t a) (hg : IsEuler g u v b)
    (hc : IsEuler (f.comp g) u t c) : c = a * b := by
  refine hu.1 ?_
  change c • _ = (a * b) • _
  rw [← hc, relMap_comp, hf, map_smul, hg, mul_smul]

/-- The relative Euler class exists, and it is homogeneous. -/
theorem exists_isEuler (f : EquivariantMap T Y X) {r d : ℕ}
    {u : PairCohomology.Group K (conePair n Y) r} (hu : JoinBorel.IsThomClass (coneBase T Y) u)
    (t : PairCohomology.Group K (conePair n X) d) {q : ℕ} (h : q + r = d) :
    ∃ c : CohomologyGroup K (of (MilnorJoin.Base T)) q, IsEuler f u t (cohomologyOf q c) := by
  obtain ⟨c, hc⟩ := (hu.bijective q d h).2
    (PairLocalization.rel (ModuleCat.of K K) (conePairMap f) d t)
  refine ⟨c, ?_⟩
  rw [IsEuler, cohomologyOf_smul h, hc]
  exact PairCohomology.map_of _ _ _

/-- If a nonzero element of the domain `H^*(BT; K)` annihilates the kernel and the cokernel of
`H^*(X_T) → H^*(Y_T)`, then the degrees of the Thom classes satisfy `r ≤ d`. -/
theorem le_of_annihilates {f : EquivariantMap T Y X} {r d : ℕ}
    {u : PairCohomology.Group K (conePair n Y) r} (hu : JoinBorel.IsThomClass (coneBase T Y) u)
    {t : PairCohomology.Group K (conePair n X) d} (ht : IsThom d t) {s : BaseRing K n}
    (hs : Annihilates s f) (hs0 : s * s ≠ 0) : r ≤ d := by
  by_contra! h
  have := hu.vanish d h
  have h0 : IsEuler f u t 0 := by
    rw [IsEuler, zero_smul]
    refine (PairCohomology.map_of _ _ _).trans ?_
    exact (congrArg (PairCohomology.of d) (Subsingleton.elim _ 0)).trans (map_zero _)
  obtain ⟨a, ha⟩ := h0.dvd (isThom_of_isThomClass hu) ht hs
  exact hs0 (ha.trans (mul_zero a))

end TopComb.TorusEuler
