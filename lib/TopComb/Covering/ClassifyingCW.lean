module

public import PaperLib.Topology.Circle.Bruschlinsky
public import TopComb.Covering.UniversalDiscrete
public import TopComb.TransformationGroups.BundleExercises.FreeBaseEquivalence
public import TopComb.TransformationGroups.LashofComplex

/-!
# Classification of principal bundles of discrete groups

Let `Γ` be a discrete group with the universal bundle `EΓ → BΓ`, where `EΓ` is the join of countably
many copies of `Γ` with the weak topology. For a space `X`, the pullback of the universal bundle
along a map `f : X → BΓ` is a principal `Γ`-bundle over `X`.

* `TopComb.universalPullbackProj f`: the projection of this pullback;
* `TopComb.bundlesIso_universalPullback_iff`: the pullbacks along `f` and `g` are isomorphic over
  `X` if and only if `f` and `g` are homotopic; there is no condition on `X`;
* `TopComb.HasEquivariantCharts.exists_bundlesIso_universalPullback`: if `X` is a paracompact
  Hausdorff space, for example a CW complex, then each principal `Γ`-bundle over `X` is isomorphic
  to such a pullback;
* `TopComb.pullbackClass`, `TopComb.bijective_pullbackClass`: the resulting bijection from the set
  `[X, BΓ]` of homotopy classes to the set of isomorphism classes of numerable principal
  `Γ`-bundles, and `TopComb.pullbackClass_compLeft`: it is natural in `X`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti Function CategoryTheory Topology.RelCWComplex

namespace TopComb

open MilnorJoin

/-! ### The map of the base spaces given by an equivariant map -/

section Classifying

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {E X : Type*}
  [TopologicalSpace E] [TopologicalSpace X] [MulAction Γ E] {p : E → X}

/-- An equivariant map to the universal space is constant on the fibres modulo the action. -/
theorem HasEquivariantCharts.classifyingSpaceProj_eq (h : HasEquivariantCharts Γ p)
    (w : EquivariantMap Γ E (universalGSpace Γ)) {e e' : E} (he : p e = p e') :
    classifyingSpaceProj Γ (w e) = classifyingSpaceProj Γ (w e') := by
  obtain ⟨g, rfl⟩ := h.exists_smul_eq he
  rw [w.map_smul, classifyingSpaceProj_smul]

/-- The **classifying map** `X → BΓ` of a principal `Γ`-bundle `p : E → X` which is induced by an
equivariant map `w : E → EΓ`. -/
def HasEquivariantCharts.classifyingMap (h : HasEquivariantCharts Γ p)
    (w : EquivariantMap Γ E (universalGSpace Γ)) : C(X, classifyingSpace Γ) :=
  IsQuotientMap.lift (f := ⟨p, h.continuous_proj⟩) h.isOpenQuotientMap.isQuotientMap
    ⟨fun e ↦ classifyingSpaceProj Γ (w e), (continuous_classifyingSpaceProj Γ).comp w.continuous⟩
    fun _ _ he ↦ h.classifyingSpaceProj_eq w he

/-- The classifying map is covered by the equivariant map. -/
@[simp]
theorem HasEquivariantCharts.classifyingMap_proj (h : HasEquivariantCharts Γ p)
    (w : EquivariantMap Γ E (universalGSpace Γ)) (e : E) :
    h.classifyingMap w (p e) = classifyingSpaceProj Γ (w e) :=
  ContinuousMap.congr_fun (IsQuotientMap.lift_comp (f := ⟨p, h.continuous_proj⟩)
    h.isOpenQuotientMap.isQuotientMap ⟨fun e ↦ classifyingSpaceProj Γ (w e),
      (continuous_classifyingSpaceProj Γ).comp w.continuous⟩
      fun _ _ he ↦ h.classifyingSpaceProj_eq w he) e

/-- A map of the base spaces which is covered by an equivariant map is its classifying map. -/
theorem HasEquivariantCharts.eq_classifyingMap (h : HasEquivariantCharts Γ p)
    (w : EquivariantMap Γ E (universalGSpace Γ)) (f : C(X, classifyingSpace Γ))
    (hf : ∀ e, f (p e) = classifyingSpaceProj Γ (w e)) : f = h.classifyingMap w := by
  ext x
  obtain ⟨e, rfl⟩ := h.surjective x
  rw [hf, h.classifyingMap_proj]

/-- **Uniqueness of the classifying map.** The classifying maps of two equivariant maps from the
total space of a principal bundle to the universal space are homotopic. -/
theorem HasEquivariantCharts.homotopic_classifyingMap (h : HasEquivariantCharts Γ p)
    (w w' : EquivariantMap Γ E (universalGSpace Γ)) :
    (h.classifyingMap w).Homotopic (h.classifyingMap w') := by
  obtain ⟨F⟩ := equivariantHomotopic_universalGSpace w w'
  let P : C(unitInterval × E, classifyingSpace Γ) :=
    ⟨fun z ↦ classifyingSpaceProj Γ (F z), (continuous_classifyingSpaceProj Γ).comp F.continuous⟩
  let q : C(unitInterval × E, unitInterval × X) :=
    ⟨Prod.map id p, continuous_id.prodMap h.continuous_proj⟩
  have hq : IsQuotientMap q :=
    (IsOpenQuotientMap.id.prodMap h.isOpenQuotientMap).isQuotientMap
  have hP : FactorsThrough P q := by
    rintro ⟨t, e⟩ ⟨t', e'⟩ he
    obtain ⟨rfl, he⟩ := Prod.ext_iff.1 he
    obtain ⟨g, rfl⟩ := h.exists_smul_eq he
    change classifyingSpaceProj Γ (F (t, e)) = classifyingSpaceProj Γ (F (t, g • e))
    rw [F.map_smul, classifyingSpaceProj_smul]
  have hK (t : unitInterval) (e : E) : hq.lift P hP (t, p e) = classifyingSpaceProj Γ (F (t, e)) :=
    ContinuousMap.congr_fun (hq.lift_comp P hP) (t, e)
  refine ⟨⟨hq.lift P hP, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · obtain ⟨e, rfl⟩ := h.surjective x
    exact (hK 0 e).trans (by rw [F.apply_zero, h.classifyingMap_proj])
  · obtain ⟨e, rfl⟩ := h.surjective x
    exact (hK 1 e).trans (by rw [F.apply_one, h.classifyingMap_proj])

end Classifying

/-! ### Pullbacks of the universal bundle -/

section Pullback

variable {Γ : Type} [Group Γ] {X : Type*} [TopologicalSpace X]

/-- The total space of the pullback of the universal bundle `EΓ → BΓ` along `f : X → BΓ`: the pairs
`(x, e)` with `f x = [e]`. -/
abbrev UniversalPullback (f : C(X, classifyingSpace Γ)) : Type _ :=
  InducedBundle (classifyingSpaceProj Γ) f

/-- The action of `Γ` on the pullback of the universal bundle. -/
instance (f : C(X, classifyingSpace Γ)) : MulAction Γ (UniversalPullback f) :=
  InducedBundle.mulAction fun g e ↦ classifyingSpaceProj_smul g e

/-- The projection of the pullback of the universal bundle along `f : X → BΓ` to `X`. -/
def universalPullbackProj (f : C(X, classifyingSpace Γ)) : UniversalPullback f → X :=
  InducedBundle.proj

/-- The equivariant map from the pullback of the universal bundle to the universal space. -/
def universalPullbackMap (f : C(X, classifyingSpace Γ)) :
    EquivariantMap Γ (UniversalPullback f) (universalGSpace Γ) where
  toFun := InducedBundle.toTotal
  continuous_toFun := InducedBundle.continuous_toTotal
  map_smul' _ _ := rfl

variable [TopologicalSpace Γ] [DiscreteTopology Γ]

variable (Γ) in
/-- The universal bundle `EΓ → BΓ` is a principal `Γ`-bundle. -/
theorem hasEquivariantCharts_classifyingSpaceProj :
    HasEquivariantCharts Γ (classifyingSpaceProj Γ) :=
  (isQuotientCoveringMap_classifyingSpaceProj Γ).hasEquivariantCharts

/-- The pullback of the universal bundle is a principal `Γ`-bundle. -/
theorem hasEquivariantCharts_universalPullback (f : C(X, classifyingSpace Γ)) :
    HasEquivariantCharts Γ (universalPullbackProj f) :=
  (hasEquivariantCharts_classifyingSpaceProj Γ).inducedBundle f.continuous

/-- The classifying map of the pullback of the universal bundle along `f` is `f`. -/
theorem classifyingMap_universalPullback (f : C(X, classifyingSpace Γ)) :
    (hasEquivariantCharts_universalPullback f).classifyingMap (universalPullbackMap f) = f :=
  ((hasEquivariantCharts_universalPullback f).eq_classifyingMap (universalPullbackMap f) f
    fun z ↦ z.2).symm

/-- The pullback of the universal bundle is numerable. -/
theorem isNumerablePrincipal_universalPullback (f : C(X, classifyingSpace Γ)) :
    IsNumerablePrincipal Γ (UniversalPullback f) :=
  isNumerablePrincipal_iff_nonempty_map.2 ⟨universalPullbackMap f⟩

/-- A principal `Γ`-bundle with an equivariant map to the universal space is isomorphic to the
pullback of the universal bundle along the classifying map. -/
theorem HasEquivariantCharts.bundlesIso_classifyingMap {E : Type*} [TopologicalSpace E]
    [MulAction Γ E] {p : E → X} (h : HasEquivariantCharts Γ p)
    (w : EquivariantMap Γ E (universalGSpace Γ)) :
    BundlesIso Γ p (universalPullbackProj (h.classifyingMap w)) :=
  (hasEquivariantCharts_classifyingSpaceProj Γ).bundlesIso_inducedBundle h _ w fun e ↦
    (h.classifyingMap_proj w e).symm

/-- **Surjectivity of the classification.** Each principal bundle of the discrete group `Γ` over a
paracompact Hausdorff space `X` is isomorphic over `X` to the pullback of the universal bundle along
a map `X → BΓ`. -/
theorem HasEquivariantCharts.exists_bundlesIso_universalPullback [T2Space X] [ParacompactSpace X]
    {E : Type*} [TopologicalSpace E] [MulAction Γ E] {p : E → X} (h : HasEquivariantCharts Γ p) :
    ∃ f : C(X, classifyingSpace Γ), BundlesIso Γ p (universalPullbackProj f) := by
  obtain ⟨w⟩ := isNumerablePrincipal_iff_nonempty_map.1 (Dold.isNumerablePrincipal_of_paracompact h)
  exact ⟨_, h.bundlesIso_classifyingMap w⟩

/-- **Injectivity of the classification.** The pullbacks of the universal bundle of the discrete
group `Γ` along two maps `f, g : X → BΓ` are isomorphic over `X` if and only if `f` and `g` are
homotopic. There is no condition on the space `X`. -/
theorem bundlesIso_universalPullback_iff {f g : C(X, classifyingSpace Γ)} :
    BundlesIso Γ (universalPullbackProj f) (universalPullbackProj g) ↔ f.Homotopic g := by
  constructor
  · rintro ⟨e, he, heG⟩
    have h := hasEquivariantCharts_universalPullback f
    let w : EquivariantMap Γ (UniversalPullback f) (universalGSpace Γ) :=
      (universalPullbackMap g).comp ⟨⟨e, e.continuous⟩, heG⟩
    have hw : g = h.classifyingMap w := h.eq_classifyingMap w g fun z ↦ by
      rw [← he z]
      exact (e z).2
    have hf := h.homotopic_classifyingMap (universalPullbackMap f) w
    rwa [classifyingMap_universalPullback, ← hw] at hf
  · exact fun H ↦
      (hasEquivariantCharts_classifyingSpaceProj Γ).bundlesIso_of_homotopic_of_discrete H

end Pullback

/-! ### The bijection -/

namespace NumerablePrincipalBundle

universe uG u v

variable {G : Type uG} [Group G] [TopologicalSpace G] {C : Type v} [TopologicalSpace C]

/-- Two numerable principal bundles are isomorphic in the category of bundles over `C` if and only
if there is an equivariant homeomorphism of the total spaces over `C`. -/
theorem nonempty_iso_iff {D D' : NumerablePrincipalBundle.{uG, u, v} G C} :
    Nonempty (D ≅ D') ↔ BundlesIso G D.proj D'.proj := by
  constructor
  · rintro ⟨e⟩
    exact ⟨{ toFun := e.hom.toMap
             invFun := e.inv.toMap
             left_inv x := by rw [← comp_toMap, e.hom_inv_id, id_toMap]
             right_inv x := by rw [← comp_toMap, e.inv_hom_id, id_toMap]
             continuous_toFun := e.hom.toMap.continuous
             continuous_invFun := e.inv.toMap.continuous }, e.hom.proj_eq, e.hom.map_smul⟩
  · rintro ⟨e, he, heG⟩
    exact ⟨isoOfHomeomorph e heG he⟩

/-- A principal bundle of a topological group over a paracompact Hausdorff space, as a numerable
principal bundle. -/
def ofCharts [IsTopologicalGroup G] [T2Space C] [ParacompactSpace C] {E : Type u}
    [TopologicalSpace E] [MulAction G E] {p : E → C} (h : HasEquivariantCharts G p) :
    NumerablePrincipalBundle.{uG, u, v} G C :=
  have := h.continuousSMul
  { Total := E
    proj := p
    charts := h
    numerable := Dold.isNumerablePrincipal_of_paracompact h }

/-- The pullback of a numerable principal bundle along a map of the base spaces. -/
def pullback [IsTopologicalGroup G] {C' : Type v} [TopologicalSpace C']
    (D : NumerablePrincipalBundle.{uG, v, v} G C) (φ : C(C', C)) :
    NumerablePrincipalBundle.{uG, v, v} G C' :=
  letI : MulAction G (InducedBundle D.proj φ) := InducedBundle.mulAction D.charts.proj_smul
  have h : HasEquivariantCharts G (InducedBundle.proj : InducedBundle D.proj φ → C') :=
    D.charts.inducedBundle φ.continuous
  have := h.continuousSMul
  { Total := InducedBundle D.proj φ
    proj := InducedBundle.proj
    charts := h
    numerable := D.numerable.comap ⟨InducedBundle.toTotal, InducedBundle.continuous_toTotal⟩
      fun _ _ ↦ rfl }

end NumerablePrincipalBundle

section Bijection

variable (Γ : Type) [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]

/-- The set of isomorphism classes of numerable principal `Γ`-bundles over the space `X`. -/
abbrev PrincipalBundleClasses (X : Type) [TopologicalSpace X] : Type 1 :=
  Quotient (isIsomorphicSetoid (NumerablePrincipalBundle.{0, 0, 0} Γ X))

variable {Γ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The pullback of the universal bundle as a numerable principal bundle. -/
def universalPullback (f : C(X, classifyingSpace Γ)) : NumerablePrincipalBundle.{0, 0, 0} Γ X :=
  have := (hasEquivariantCharts_universalPullback f).continuousSMul
  { Total := UniversalPullback f
    proj := universalPullbackProj f
    charts := hasEquivariantCharts_universalPullback f
    numerable := isNumerablePrincipal_universalPullback f }

/-- The isomorphism class of a numerable principal bundle. -/
def PrincipalBundleClasses.mk (D : NumerablePrincipalBundle.{0, 0, 0} Γ X) :
    PrincipalBundleClasses Γ X :=
  Quotient.mk (isIsomorphicSetoid _) D

omit [DiscreteTopology Γ] in
/-- Two bundles have the same class if and only if they are isomorphic over `X`. -/
theorem PrincipalBundleClasses.mk_eq_mk_iff {D D' : NumerablePrincipalBundle.{0, 0, 0} Γ X} :
    mk D = mk D' ↔ BundlesIso Γ D.proj D'.proj :=
  (Quotient.eq (r := isIsomorphicSetoid _)).trans NumerablePrincipalBundle.nonempty_iso_iff

/-- The map on isomorphism classes of bundles given by the pullback along `φ : Y → X`. -/
def PrincipalBundleClasses.pullback (φ : C(Y, X)) :
    PrincipalBundleClasses Γ X → PrincipalBundleClasses Γ Y :=
  Quotient.lift (s := isIsomorphicSetoid _) (fun D ↦ mk (D.pullback φ)) fun D D' h ↦ by
    obtain ⟨e, he, heG⟩ := NumerablePrincipalBundle.nonempty_iso_iff.1 h
    refine mk_eq_mk_iff.2 (D'.charts.bundlesIso_inducedBundle (D.pullback φ).charts φ
      ⟨⟨fun z ↦ e z.1.2, by fun_prop⟩, fun g z ↦ heG g z.1.2⟩ fun z ↦ ?_)
    exact (he _).trans z.2.symm

/-- The pullback of the class of a bundle. -/
theorem PrincipalBundleClasses.pullback_mk (φ : C(Y, X))
    (D : NumerablePrincipalBundle.{0, 0, 0} Γ X) : (mk D).pullback φ = mk (D.pullback φ) := rfl

variable (Γ X) in
/-- The map `[X, BΓ] → {principal Γ-bundles over X} / ≅` from the set of homotopy classes of maps to
the classifying space which takes the class of `f` to the class of the pullback of the universal
bundle along `f`. -/
def pullbackClass : ContinuousMap.Homotopic.Quotient X (classifyingSpace Γ) →
    PrincipalBundleClasses Γ X :=
  Quotient.lift (s := ContinuousMap.Homotopic.setoid _ _)
    (fun f ↦ .mk (universalPullback f)) fun _ _ h ↦
      PrincipalBundleClasses.mk_eq_mk_iff.2 (bundlesIso_universalPullback_iff.2 h)

/-- The value of the classification map on the class of a map. -/
@[simp]
theorem pullbackClass_mk (f : C(X, classifyingSpace Γ)) :
    pullbackClass Γ X (.mk f) = .mk (universalPullback f) := rfl

variable (Γ X) in
/-- **Classification of principal bundles of a discrete group.** For every discrete group `Γ` and
every space `X`, the map which takes the homotopy class of `f : X → BΓ` to the isomorphism class of
the pullback of the universal bundle along `f` is a bijection from `[X, BΓ]` to the set of
isomorphism classes of numerable principal `Γ`-bundles over `X`. -/
theorem bijective_pullbackClass : Bijective (pullbackClass Γ X) := by
  refine ⟨fun a b h ↦ ?_, fun a ↦ ?_⟩
  · induction a with | h f => ?_
    induction b with | h g => ?_
    exact ContinuousMap.Homotopic.Quotient.sound <|
      bundlesIso_universalPullback_iff.1 (PrincipalBundleClasses.mk_eq_mk_iff.1 h)
  · obtain ⟨D, rfl⟩ := Quotient.exists_rep a
    obtain ⟨w⟩ := isNumerablePrincipal_iff_nonempty_map.1 D.numerable
    exact ⟨.mk (D.charts.classifyingMap w), (PrincipalBundleClasses.mk_eq_mk_iff.2
      (D.charts.bundlesIso_classifyingMap w)).symm⟩

/-- **Naturality of the classification.** For a map `φ : Y → X`, the bundle over `Y` given by the
class of `f ∘ φ` is the pullback along `φ` of the bundle over `X` given by the class of `f`. -/
theorem pullbackClass_compLeft (φ : C(Y, X))
    (a : ContinuousMap.Homotopic.Quotient X (classifyingSpace Γ)) :
    pullbackClass Γ Y (a.compLeft φ) = (pullbackClass Γ X a).pullback φ := by
  induction a with | h f => ?_
  refine PrincipalBundleClasses.mk_eq_mk_iff.2 (.symm ?_)
  exact (hasEquivariantCharts_classifyingSpaceProj Γ).bundlesIso_inducedBundle
    ((universalPullback f).pullback φ).charts (f.comp φ)
    ((universalPullbackMap f).comp ⟨⟨fun z ↦ z.1.2, by fun_prop⟩, fun _ _ ↦ rfl⟩) fun z ↦ by
      change classifyingSpaceProj Γ z.1.2.1.2 = f (φ z.1.1)
      rw [show φ z.1.1 = z.1.2.1.1 from z.2]
      exact z.1.2.2.symm

end Bijection

/-! ### CW complexes -/

open scoped Pointwise in
/-- A CW complex is a paracompact space. -/
theorem paracompactSpace_of_cwComplex {X : Type*} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] : ParacompactSpace X := by
  let : MulAction Unit X := { smul _ x := x, one_smul _ := rfl, mul_smul _ _ _ := rfl }
  have : ContinuousSMul Unit X := ⟨continuous_snd⟩
  have h : IsCellularAction Unit (univ : Set X) :=
    ⟨fun _ _ i ↦ ⟨i, image_id _⟩, fun _ _ _ _ _ _ ↦ rfl⟩
  exact Lashof.paracompact_of_complex h.toGCWComplex

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]

/-- **Classification over CW complexes.** Let `X` be a CW complex and let `Γ` be a discrete group.
Each principal `Γ`-bundle `p : E → X` is isomorphic over `X` to the pullback of the universal bundle
along a map `f : X → BΓ`, and `f` is unique up to homotopy. -/
theorem HasEquivariantCharts.exists_universalPullback_of_cwComplex {X : Type*} [TopologicalSpace X]
    [T2Space X] [CWComplex (univ : Set X)] {E : Type*} [TopologicalSpace E] [MulAction Γ E]
    {p : E → X} (h : HasEquivariantCharts Γ p) :
    ∃ f : C(X, classifyingSpace Γ), BundlesIso Γ p (universalPullbackProj f) ∧
      ∀ g : C(X, classifyingSpace Γ), BundlesIso Γ p (universalPullbackProj g) → f.Homotopic g := by
  have := paracompactSpace_of_cwComplex (X := X)
  obtain ⟨f, hf⟩ := h.exists_bundlesIso_universalPullback
  exact ⟨f, hf, fun g hg ↦ bundlesIso_universalPullback_iff.1 (hf.symm.trans hg)⟩

end TopComb
