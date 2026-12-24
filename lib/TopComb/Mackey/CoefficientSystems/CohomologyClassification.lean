module

public import TopComb.Mackey.CoefficientSystems.CohomologyTransformation

/-!
# Homomorphisms of coefficient systems and transformations of ordinary cohomology theories

For a finite group `G` and an additive ordinary equivariant cohomology theory `E` the contravariant
functor `S ↦ E^0(S)` on the transitive `G`-sets is the coefficient system of `E`.

* `CoefficientCohom.transformation_eq_unit`, `CoefficientCohom.bijective_unit`: the transformation
  `E → H^*(-; M)` of a homomorphism `f` of coefficient systems is `f` on the transitive `G`-sets;
* `CoefficientCohom.classify`: every homomorphism from the coefficient system of `E` to the
  coefficient system of an additive ordinary theory `E'` is induced by a transformation `E → E'` on
  the finite relative `G`-complexes, which is an isomorphism if the homomorphism is one
  (`CoefficientCohom.bijective_classify`);
* `EquivariantCohomologyTheory.Transformation.eq_of_finite`: two transformations `E → E'` which
  agree on the homogeneous spaces agree on the finite relative `G`-complexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction Opposite HomologicalComplex

namespace TopComb

universe u w w' w₀

variable {G : Type u} [Group G]

open GSpacePair FinGSet SimplexFamily EquivariantCohomologyTheory CoefficientSystem
open EquivariantHomologyTheory (homogeneousOrbit IsFiniteRelComplex orbitDiscrete)

namespace CoefficientSystem

variable (M : (OrbitSets G)ᵒᵖ ⥤ ModuleCat.{max u w'} ℤ)

theorem exactAt_cochains_discrete (P : GSpacePair G) [DiscreteTopology P.carrier] (n : ℕ) :
    ((cochains.{u, w'} M).obj (op P)).ExactAt (n + 1) := by
  let L : ((Action FintypeCat.{u} G)ᵒᵖ ⥤ ModuleCat.{u} ℤ)ᵒᵖ ⥤ ModuleCat.{max (u + 1) w'} ℤ :=
    (((Functor.whiskeringLeft _ _ _).obj (orbitInclusion G).op) ⋙ orbitLift.{u, w'}).op ⋙
      (linearYoneda ℤ _).obj M
  refine exactAt_of_isIso _ (i := n) (j := n + 1) (k := n + 2) rfl rfl ?_
  by_cases hn : Even n
  · right
    have := isIso_bredonSystem_d P (n := n + 1) (by simpa [Nat.even_add_one] using hn)
    exact Functor.map_isIso L (((bredonSystem G).obj P).d _ _).op
  · left
    have := isIso_bredonSystem_d P hn
    exact Functor.map_isIso L (((bredonSystem G).obj P).d _ _).op

/-- The cohomology theory with coefficients in `M` is ordinary. -/
theorem isOrdinary_cohomologyTheory [Finite G] : (cohomologyTheory.{u, w'} M).IsOrdinary
  | Int.ofNat 0, _, hq => absurd rfl hq
  | Int.ofNat (n + 1), H, _ => ModuleCat.subsingleton_of_isZero
      (exactAt_cochains_discrete M (discrete (G ⧸ H)) n).isZero_homology
  | Int.negSucc _, _, _ => subsingleton_punit

end CoefficientSystem

namespace CoefficientCohom

variable {E : EquivariantCohomologyTheory.{u, w} G}
  {M : (OrbitSets G)ᵒᵖ ⥤ ModuleCat.{max u w'} ℤ} (f : CoefficientCohom E M)

variable (M) in
/-- The cochain of the discrete space `S` with the values `α^* m`. -/
def unitCochain (S : OrbitSets G) (m : M.obj (op S)) :
    ((cochains.{u, w'} M).obj (op (discrete S.obj.V))).X 0 :=
  cochainMk (fun _ α => M.map (CoefficientHom.valueMap α).op m)
    (fun _ _ h => (notMem_empty _ (h (orbitBase _) (Classical.arbitrary _))).elim) fun g α => by
      rw [CoefficientHom.valueMap_comp, op_comp, M.map_comp]
      rfl

theorem val_unitCochain (S : OrbitSets G) (m : M.obj (op S)) {T : OrbitSets G}
    (α : T.obj.V →[G] (discrete S.obj.V : GSpacePair G).Simplex 0) :
    val T α (unitCochain M S m) = M.map (CoefficientHom.valueMap α).op m :=
  val_cochainMk _ _ _ T α

theorem d_unitCochain (S : OrbitSets G) (m : M.obj (op S)) :
    ((cochains.{u, w'} M).obj (op (discrete S.obj.V))).d 0 1 (unitCochain M S m) = 0 := by
  refine val_ext fun T α => ?_
  have h : ∀ i, val T (((discrete S.obj.V).face 0 i).comp α) (unitCochain M S m) =
      M.map (CoefficientHom.valueMap α).op m := fun i => by
    refine (val_unitCochain S m _).trans (congrArg (fun φ : T ⟶ S => M.map φ.op m) ?_)
    refine CoefficientHom.valueMap_eq _ _ fun t => ?_
    exact (discrete S.obj.V).simplex_eq_const 1 (α t) _ _
  rw [val_d, Fin.sum_univ_two, h, h, map_zero]
  simp

variable (M) in
/-- The cycle of the discrete space `S` with the values `α^* m`. -/
def unitCycle (S : OrbitSets G) (m : M.obj (op S)) :
    ((cochains.{u, w'} M).obj (op (discrete S.obj.V))).cycles 0 :=
  ((cochains.{u, w'} M).obj (op (discrete S.obj.V))).moduleCatCyclesMk (unitCochain M S m) 1
    (by simp) (d_unitCochain S m)

theorem iCycles_unitCycle (S : OrbitSets G) (m : M.obj (op S)) :
    ((cochains.{u, w'} M).obj (op (discrete S.obj.V))).iCycles 0 (unitCycle M S m) =
      unitCochain M S m :=
  iCycles_moduleCatCyclesMk _ _ _ _ _ _

variable [Finite G]

variable (M) in
/-- The homomorphism `M(S) → H^0(S; M)`. -/
def unit (S : OrbitSets G) :
    M.obj (op S) →+ ((cohomologyTheory.{u, w'} M).h 0).obj (op (discrete S.obj.V)) :=
  (((cochains.{u, w'} M).obj (op (discrete S.obj.V))).homologyπ 0).hom.toAddMonoidHom.comp
    (AddMonoidHom.mk' (unitCycle M S) fun x y =>
      ((cochains.{u, w'} M).obj (op (discrete S.obj.V))).moduleCat_iCycles_injective 0 (by
        rw [map_add, iCycles_unitCycle, iCycles_unitCycle, iCycles_unitCycle]
        exact val_ext fun T α => by
          rw [map_add, val_unitCochain, val_unitCochain, val_unitCochain, map_add]))

/-- **The coefficients of the theory with coefficients in `M`**: `M(S) ≅ H^0(S; M)`. -/
theorem bijective_unit (S : OrbitSets G) : Function.Bijective (unit M S) := by
  have h0 : ∀ m : M.obj (op S), val S ((discrete S.obj.V).constSimplex 0) (unitCochain M S m) =
      m := fun m => by
    refine (val_unitCochain S m _).trans ?_
    refine (congrArg (fun φ : S ⟶ S => M.map φ.op m)
      (CoefficientHom.valueMap_eq _ (𝟙 S) fun _ => rfl)).trans ?_
    exact ConcreteCategory.congr_hom (M.map_id (op S)) m
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun m hm => ?_
    obtain ⟨y, hy⟩ := (((cochains.{u, w'} M).obj
      (op (discrete S.obj.V))).moduleCat_homologyπ_eq_zero_iff (m := 0) (by simp) _).1 hm
    have h1 := congrArg (((cochains.{u, w'} M).obj (op (discrete S.obj.V))).iCycles 0) hy
    rw [moduleCat_iCycles_toCycles_apply,
      ((cochains.{u, w'} M).obj (op (discrete S.obj.V))).shape 0 0 (by simp)] at h1
    rw [← h0 m]
    refine (congrArg (val S _) (h1.trans (iCycles_unitCycle S m)).symm).trans ?_
    exact map_zero (val S ((discrete S.obj.V).constSimplex 0))
  · intro x
    obtain ⟨z, rfl⟩ :=
      ((cochains.{u, w'} M).obj (op (discrete S.obj.V))).moduleCat_homologyπ_surjective 0 x
    let m := val S ((discrete S.obj.V).constSimplex 0)
      (((cochains.{u, w'} M).obj (op (discrete S.obj.V))).iCycles 0 z)
    refine ⟨m, congrArg (((cochains.{u, w'} M).obj (op (discrete S.obj.V))).homologyπ 0)
      (((cochains.{u, w'} M).obj (op (discrete S.obj.V))).moduleCat_iCycles_injective 0 ?_)⟩
    refine (iCycles_unitCycle S m).trans (val_ext fun T α => ?_)
    refine (val_unitCochain S m α).trans ((val_comp (CoefficientHom.valueMap α) _ _).symm.trans ?_)
    exact congrArg (fun β => val T β _)
      (MulActionHom.ext fun t => (discrete S.obj.V).constSimplex_simplexValue 0 (α t))

variable (hE : E.IsOrdinary) (hA : E.IsAdditive)

/-- **The transformation is the given homomorphism on the transitive `G`-sets.** -/
theorem transformation_eq_unit (S : OrbitSets G) (x : (E.h 0).obj (op (discrete S.obj.V))) :
    (f.transformation hE hA).app 0 (discrete S.obj.V) x = unit M S (f.app S x) := by
  let P : GSpacePair G := discrete S.obj.V
  let W := all G P.carrier
  let κ : W.simplexSet (ofSub P) 0 ⟶ P :=
    ⟨⟨fun σ => P.simplexValue 0 σ.1, continuous_of_discreteTopology⟩, fun _ _ => rfl,
      fun {_} h => (ofSub_empty rfl h).elim⟩
  have hc : E.IsRepresented (P := P) 0 x (E.pull 0 κ x) := by
    refine Eq.trans ?_ (E.pull_id _ _).symm
    refine E.ev_ext 0 fun χ => ?_
    obtain ⟨χ, rfl⟩ := (E.characterDual.cellClass 0 W (ofSub P) 0).surjective χ
    refine Eq.trans ?_ (E.ev_cellClass 0 W (ofSub P) 0 χ (E.pull 0 κ x)).symm
    refine (E.ev_push 0 _ _ _).symm.trans (Eq.trans ?_ (E.ev_push 0 _ _ _))
    refine congrArg (E.ev 0 x) ?_
    refine (E.characterDual.push_push 0 _ (evalMap P W 1) _).trans
      ((E.characterDual.push_push 0 _ _ _).trans ?_)
    refine congrArg (fun φ => E.characterDual.push 0 φ χ) (hom_ext fun σ => ?_)
    exact congrArg σ.1 (Subsingleton.elim _ _)
  refine f.homologyHom_eq hE hA hc ((iCycles_unitCycle S (f.app S x)).trans ?_).symm
  refine val_ext fun T α => ?_
  rw [val_unitCochain, val_cochain, cochainValue, ← f.naturality, pull_pull]
  rfl

end CoefficientCohom

/-! ### The coefficient system of a theory and the classification -/

namespace EquivariantCohomologyTheory

/-- **The coefficient system** `S ↦ E^0(S)` of an equivariant cohomology theory, a contravariant
functor on the category of the transitive finite `G`-sets. -/
def coefficientSystem (E : EquivariantCohomologyTheory.{u, w} G) :
    (OrbitSets G)ᵒᵖ ⥤ ModuleCat.{w} ℤ :=
  (orbitInclusion G ⋙ discreteFunctor G).op ⋙ E.h 0

/-- The identity of the coefficient system of `E`. -/
def coefficientId (E : EquivariantCohomologyTheory.{u, w} G) :
    CoefficientCohom E E.coefficientSystem where
  app _ := AddMonoidHom.id _
  naturality _ _ := rfl

variable {E : EquivariantCohomologyTheory.{u, w} G}

/-- The homomorphism of coefficient systems given by a transformation of cohomology theories. -/
def Transformation.onCoefficients {E' : EquivariantCohomologyTheory.{u, w'} G}
    (φ : Transformation E E') : CoefficientCohom E E'.coefficientSystem where
  app S := φ.app 0 (discrete S.obj.V)
  naturality f x := φ.naturality 0 (discreteMap (BurnsideCat.toHom f.hom)) x

variable [Finite G]

/-- **The transformation `E → H^*(-; M)` is an isomorphism on the finite relative `G`-complexes** if
the homomorphisms `E^0(G/H) → M(G/H)` are isomorphisms (tom Dieck, p. 161). -/
theorem _root_.TopComb.CoefficientCohom.bijective_transformation_of_finite
    {M : (OrbitSets G)ᵒᵖ ⥤ ModuleCat.{max u w'} ℤ} (f : CoefficientCohom E M)
    (hE : E.IsOrdinary) (hA : E.IsAdditive)
    (hf : ∀ H : Subgroup G, Function.Bijective (f.app (homogeneousOrbit H)))
    [TopologicalSpace G] [DiscreteTopology G] {P : GSpacePair G} (hP : IsFiniteRelComplex P)
    (q : ℤ) : Function.Bijective ((f.transformation hE hA).app q P) := by
  obtain ⟨X, _, _, _, C, D, K, _, ⟨e⟩⟩ := hP
  refine ((f.transformation hE hA).bijective_iff_of_pull q e.hom ?_ ?_).1
    ((f.transformation hE hA).bijective_of_finite_ordinary K hE (isOrdinary_cohomologyTheory M)
      (fun H => ?_) q)
  · exact E.excisiveMaps.of_iso e q
  · exact (cohomologyTheory M).excisiveMaps.of_iso e q
  · have h2 : (f.transformation hE hA).app 0 (discrete (homogeneousOrbit H).obj.V) =
        (CoefficientCohom.unit M (homogeneousOrbit H)).comp (f.app (homogeneousOrbit H)) :=
      AddMonoidHom.ext (f.transformation_eq_unit hE hA _)
    exact h2 ▸ (CoefficientCohom.bijective_unit _).comp (hf H)

/-- **A natural transformation of cohomology theories on a class of pairs**: homomorphisms
`E^q(X, A) → E'^q(X, A)` for the pairs of the class, natural for the `G`-maps between them and
compatible with the connecting homomorphisms. -/
structure TransformationOn (E : EquivariantCohomologyTheory.{u, w} G)
    (E' : EquivariantCohomologyTheory.{u, w'} G) (p : GSpacePair G → Prop) where
  /-- The homomorphisms `E^q(X, A) → E'^q(X, A)`. -/
  app : ∀ (q : ℤ) (P : GSpacePair G), p P → (E.h q).obj (op P) →+ (E'.h q).obj (op P)
  naturality : ∀ (q : ℤ) {P Q : GSpacePair G} (hP : p P) (hQ : p Q) (f : P ⟶ Q)
    (x : (E.h q).obj (op Q)), app q P hP (E.pull q f x) = E'.pull q f (app q Q hQ x)
  app_δ : ∀ (q : ℤ) (P : GSpacePair G) (hP : p P) (hA : p ((absSub G).obj P))
    (x : (E.h q).obj (op ((absSub G).obj P))),
      app (q + 1) P hP (E.cobd q P x) = E'.cobd q P (app q ((absSub G).obj P) hA x)

omit [Finite G] in
/-- **The transformation `φ'⁻¹ ∘ φ`** on a class of pairs on which the values of `φ'` are
isomorphisms. -/
def TransformationOn.ofZigzag {E' : EquivariantCohomologyTheory.{u, w'} G}
    {B : EquivariantCohomologyTheory.{u, w₀} G} (φ : Transformation E B)
    (φ' : Transformation E' B) (p : GSpacePair G → Prop)
    (h : ∀ P, p P → ∀ q, Function.Bijective (φ'.app q P)) : TransformationOn E E' p where
  app q P hP := (AddEquiv.ofBijective (φ'.app q P) (h P hP q)).symm.toAddMonoidHom.comp (φ.app q P)
  naturality q P Q hP hQ f x := by
    refine (AddEquiv.symm_apply_eq (AddEquiv.ofBijective (φ'.app q P) (h P hP q))).2
      ((φ.naturality q f x).trans ?_)
    refine Eq.trans ?_ (φ'.naturality q f _).symm
    exact congrArg (B.pull q f)
      ((AddEquiv.ofBijective (φ'.app q Q) (h Q hQ q)).apply_symm_apply (φ.app q Q x)).symm
  app_δ q P hP hA x := by
    refine (AddEquiv.symm_apply_eq (AddEquiv.ofBijective (φ'.app (q + 1) P) (h P hP (q + 1)))).2
      ((φ.app_δ q P x).trans ?_)
    refine Eq.trans ?_ (φ'.app_δ q P _).symm
    exact congrArg (B.cobd q P)
      ((AddEquiv.ofBijective (φ'.app q _) (h _ hA q)).apply_symm_apply (φ.app q _ x)).symm

omit [Finite G] in
theorem TransformationOn.ofZigzag_app_eq {E' : EquivariantCohomologyTheory.{u, w'} G}
    {B : EquivariantCohomologyTheory.{u, w₀} G} (φ : Transformation E B)
    (φ' : Transformation E' B) (p : GSpacePair G → Prop)
    (h : ∀ P, p P → ∀ q, Function.Bijective (φ'.app q P)) {q : ℤ} {P : GSpacePair G} (hP : p P)
    {x : (E.h q).obj (op P)} {y : (E'.h q).obj (op P)} (hxy : φ.app q P x = φ'.app q P y) :
    (ofZigzag φ φ' p h).app q P hP x = y :=
  (AddEquiv.symm_apply_eq (AddEquiv.ofBijective (φ'.app q P) (h P hP q))).2 hxy

omit [Finite G] in
theorem TransformationOn.bijective_ofZigzag {E' : EquivariantCohomologyTheory.{u, w'} G}
    {B : EquivariantCohomologyTheory.{u, w₀} G} (φ : Transformation E B)
    (φ' : Transformation E' B) (p : GSpacePair G → Prop)
    (h : ∀ P, p P → ∀ q, Function.Bijective (φ'.app q P)) {q : ℤ} {P : GSpacePair G} (hP : p P)
    (hφ : Function.Bijective (φ.app q P)) :
    Function.Bijective ((ofZigzag φ φ' p h).app q P hP) :=
  (AddEquiv.ofBijective (φ'.app q P) (h P hP q)).symm.bijective.comp hφ

section Classification

variable {E' : EquivariantCohomologyTheory.{u, max u w'} G} (hE : E.IsOrdinary)
  (hA : E.IsAdditive) (hE' : E'.IsOrdinary) (hA' : E'.IsAdditive)
  [TopologicalSpace G] [DiscreteTopology G] (f : CoefficientCohom E E'.coefficientSystem)

/-- **The natural transformation of a homomorphism of coefficient systems** (tom Dieck, p. 161), for
cohomology: let `E` and `E'` be additive ordinary equivariant cohomology theories. A natural
transformation `E^0(G/H) → E'^0(G/H)` on the transitive `G`-sets extends to a natural
transformation `E → E'` on the finite relative `G`-complexes, compatible with the connecting
homomorphisms. -/
def _root_.TopComb.CoefficientCohom.classify : TransformationOn E E' IsFiniteRelComplex :=
  .ofZigzag (CoefficientCohom.transformation.{u, w, w'} f hE hA)
    (CoefficientCohom.transformation.{u, max u w', w'} E'.coefficientId hE' hA') _
    fun _ hP => CoefficientCohom.bijective_transformation_of_finite.{u, max u w', w'}
      E'.coefficientId hE' hA' (fun _ => Function.bijective_id) hP

/-- The transformation of a homomorphism `f` of coefficient systems is `f` on the homogeneous
spaces. -/
theorem _root_.TopComb.CoefficientCohom.classify_discrete (S : OrbitSets G)
    (hP : IsFiniteRelComplex (discrete S.obj.V)) (x : (E.h 0).obj (op (discrete S.obj.V))) :
    (CoefficientCohom.classify.{u, w, w'} hE hA hE' hA' f).app 0 (discrete S.obj.V) hP x =
      f.app S x := by
  refine TransformationOn.ofZigzag_app_eq _ _ _ _ hP ?_
  refine (CoefficientCohom.transformation_eq_unit.{u, w, w'} f hE hA S x).trans ?_
  exact (CoefficientCohom.transformation_eq_unit.{u, max u w', w'}
    E'.coefficientId hE' hA' S (f.app S x)).symm

/-- **An isomorphism of the coefficient systems induces an isomorphism of the theories** on the
finite relative `G`-complexes. -/
theorem _root_.TopComb.CoefficientCohom.bijective_classify
    (hf : ∀ H : Subgroup G, Function.Bijective (f.app (homogeneousOrbit H))) (q : ℤ)
    {P : GSpacePair G} (hP : IsFiniteRelComplex P) : Function.Bijective
      ((CoefficientCohom.classify.{u, w, w'} hE hA hE' hA' f).app q P hP) :=
  TransformationOn.bijective_ofZigzag _ _ _ _ hP
    (CoefficientCohom.bijective_transformation_of_finite.{u, w, w'} f hE hA hf hP q)

end Classification

/-! ### Uniqueness -/

section Uniqueness

variable {E' : EquivariantCohomologyTheory.{u, w'} G}

omit [Finite G] in
/-- The transformation of the character duals. -/
def Transformation.characterDual (φ : Transformation E E') :
    EquivariantHomologyTheory.Transformation E'.characterDual E.characterDual where
  app q P := characterMap (φ.app q P)
  naturality q _ _ f χ := AddMonoidHom.ext fun x =>
    (congrArg (show CharacterModule _ from χ) (φ.naturality q f x)).symm
  app_δ q P χ := AddMonoidHom.ext fun x =>
    (congrArg (show CharacterModule _ from χ) (φ.app_δ q P x)).symm

omit [Finite G] in
theorem Transformation.app_cellClass (φ : Transformation E E') {X : Type u} [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (W V : SimplexFamily G X) (q : ℤ) (n : ℕ)
    (c : (E.h q).obj (op (W.simplexSet V n))) :
    φ.app _ _ (E.cellClass q W V n c) = E'.cellClass q W V n (φ.app q _ c) :=
  E'.ev_ext _ fun χ => by
    obtain ⟨χ, rfl⟩ := (E'.characterDual.cellClass q W V n).surjective χ
    refine Eq.trans ?_ (E'.ev_cellClass q W V n χ _).symm
    refine Eq.trans ?_ (E.ev_cellClass q W V n (φ.characterDual.app q _ χ) c)
    exact congrArg (E.ev _ (E.cellClass q W V n c)) (φ.characterDual.app_cellClass W V q n χ)

omit [Finite G] in
theorem IsRepresented.app {P : GSpacePair G} {n : ℕ} {x : (E.h (simplexDegree 0 n)).obj (op P)}
    {c} (hc : E.IsRepresented n x c) (φ : Transformation E E') :
    E'.IsRepresented n (φ.app _ _ x) (φ.app 0 _ c) := by
  refine (φ.naturality _ _ x).symm.trans ((congrArg (φ.app _ _) hc).trans ?_)
  refine (φ.naturality _ _ _).trans (congrArg (E'.pull _ _) ?_)
  exact φ.app_cellClass _ _ 0 n c

variable (hE : E.IsOrdinary) (hA : E.IsAdditive) (hE' : E'.IsOrdinary) (hA' : E'.IsAdditive)

omit [Finite G] in
/-- The composite of a transformation with a homomorphism from the coefficient system of `E'`. -/
def _root_.TopComb.CoefficientCohom.precomp {M : (OrbitSets G)ᵒᵖ ⥤ ModuleCat.{w₀} ℤ}
    (f : CoefficientCohom E' M) (φ : Transformation E E') : CoefficientCohom E M where
  app S := (f.app S).comp (φ.app 0 (discrete S.obj.V))
  naturality g x := (congrArg (f.app _)
    (φ.naturality 0 (discreteMap (BurnsideCat.toHom g.hom)) x)).trans (f.naturality g _)

/-- The transformations induced by homomorphisms of coefficient systems are compatible with
transformations of additive ordinary theories. -/
theorem _root_.TopComb.CoefficientCohom.transformation_precomp
    {M : (OrbitSets G)ᵒᵖ ⥤ ModuleCat.{max u w₀} ℤ} (f : CoefficientCohom E' M)
    (φ : Transformation E E') (q : ℤ) (P : GSpacePair G) (x : (E.h q).obj (op P)) :
    ((f.precomp φ).transformation hE hA).app q P x =
      (f.transformation hE' hA').app q P (φ.app q P x) := by
  cases q with
  | negSucc n => rfl
  | ofNat n =>
    have h2 : ∀ {q q' : ℤ} (h : q = q') (y : (E.h q).obj (op P)),
        E'.degreeCast h P (φ.app q P y) = φ.app q' P (E.degreeCast h P y) := by
      rintro q _ rfl y
      rfl
    refine Eq.trans ?_ (congrArg (f.homologyHom hE' hA' P n)
      (h2 (CoefficientHom.simplexDegree_zero n).symm x)).symm
    change (f.precomp φ).homologyHom hE hA P n (E.degreeCast _ P x) = _
    generalize E.degreeCast (CoefficientHom.simplexDegree_zero n).symm P x = y
    obtain ⟨c, hc⟩ := exists_isRepresented hE hA n y
    rw [(f.precomp φ).homologyHom_eq hE hA hc ((f.precomp φ).iCycles_cycle hc).symm]
    refine (f.homologyHom_eq hE' hA' (hc.app φ) ?_).symm
    rw [CoefficientCohom.iCycles_cycle]
    refine val_ext fun S α => ?_
    rw [CoefficientCohom.val_cochain, CoefficientCohom.val_cochain]
    exact congrArg (f.app S) (φ.naturality 0 _ c).symm

end Uniqueness

/-- **Uniqueness of transformations** (tom Dieck, p. 161), for cohomology: two transformations of
additive ordinary equivariant cohomology theories which agree on the homogeneous spaces in degree
`0` agree on the finite relative `G`-complexes. -/
theorem Transformation.eq_of_finite [TopologicalSpace G] [DiscreteTopology G]
    {E' : EquivariantCohomologyTheory.{u, max u w'} G} (hE : E.IsOrdinary) (hA : E.IsAdditive)
    (hE' : E'.IsOrdinary) (hA' : E'.IsAdditive) (φ φ' : Transformation E E')
    (h : ∀ (H : Subgroup G) x, φ.app 0 (discrete (G ⧸ H)) x = φ'.app 0 (discrete (G ⧸ H)) x)
    {P : GSpacePair G} (hP : IsFiniteRelComplex P) (q : ℤ) (x : (E.h q).obj (op P)) :
    φ.app q P x = φ'.app q P x := by
  refine (CoefficientCohom.bijective_transformation_of_finite.{u, max u w', w'}
    E'.coefficientId hE' hA' (fun _ => Function.bijective_id) hP q).1 ?_
  have h1 : E'.coefficientId.precomp φ = E'.coefficientId.precomp φ' := by
    have h2 : (E'.coefficientId.precomp φ).app = (E'.coefficientId.precomp φ').app := by
      refine funext fun S => AddMonoidHom.ext fun m => ?_
      change φ.app 0 _ m = φ'.app 0 _ m
      refine (E'.excisiveMaps.of_iso (orbitDiscrete S) 0).1 ?_
      exact (φ.naturality 0 _ m).symm.trans ((h _ _).trans (φ'.naturality 0 _ m))
    cases h3 : E'.coefficientId.precomp φ
    cases h4 : E'.coefficientId.precomp φ'
    rw [h3, h4] at h2
    congr
  rw [← CoefficientCohom.transformation_precomp hE hA hE' hA',
    ← CoefficientCohom.transformation_precomp hE hA hE' hA', h1]

end EquivariantCohomologyTheory

end TopComb
