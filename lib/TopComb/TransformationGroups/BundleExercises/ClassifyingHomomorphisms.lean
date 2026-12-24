module

public import TopComb.TransformationGroups.BundleExercises.PrincipalClassifyingMaps
public import TopComb.TransformationGroups.BundleExercises.BorelComparisonInverse
public import TopComb.TransformationGroups.AbelianBundleAlpha

/-!
# The homomorphism `B : Hom(H, A) → [BH, BA]`

Let `A` be an abelian compact Lie group. The group structure of `[Y, BA]` is given by the product of
principal `A`-bundles. For a topological group `H` the map `ρ ↦ [Bρ]` is a homomorphism
`Hom(H, A) → [BH, BA]`: by (8.20) of Chapter I of T. tom Dieck, *Transformation Groups* (de Gruyter,
1987), applied to a point, it corresponds to the homomorphism which sends `ρ` to the class of the
`(H, A)`-bundle `A → pt` with the action given by `ρ`. This is used in (8.22), Exercise 14.

* `ClassifiesBorel.bundleClass_eq`: the class of the Borel construction of a bundle is the pullback
  of the universal class along a classifying map of the Borel construction;
* `AbelianBundle.homData`, `AbelianBundle.homBundle`: the `(H, A)`-bundle `A → pt` of `ρ`;
* `AbelianBundle.pullOrdinary_classifyingMap`: the class of the bundle classified by `Bρ`;
* `AbelianBundle.classifyingHom`: the homomorphism `B : Hom(H, A) → [BH, BA]`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function TauCeti Filter

namespace TopComb

open TwistedBundle MilnorJoin AbelianBundle

/-- The class of `EG ×_G E → EG ×_G X` is the pullback of the universal class along each classifying
map of this bundle. -/
theorem ClassifiesBorel.bundleClass_eq {G A X E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace E] [MulAction A E]
    [MulAction G E] {p : E → X} {h : IsTwistedBundle (1 : G →* MulAut A) p}
    {v : C(BorelComparison.P G X, Base A)} (hv : ClassifiesBorel h v) :
    letI := borelAction h
    bundleClass (borelBundle h) = pullOrdinary A v (ordinaryUniversal A) := by
  let := borelAction h
  obtain ⟨U, hU, hUv⟩ := hv
  refine bundleClass_eq_pull (borelBundle h) (milnorBundle A)
    (⟨v, fun _ _ => rfl⟩ : EquivariantMap Unit _ _) U ?_ ?_ fun _ _ => rfl
  · rintro ⟨z⟩
    exact hUv z.1 z.2
  · rintro a ⟨z⟩
    exact hU a z.1 z.2

namespace AbelianBundle

variable {H A : Type*} [Group H] [TopologicalSpace H] [CommGroup A] [TopologicalSpace A]
  [IsTopologicalGroup A]

/-- The coordinate description of the `(H, A)`-bundle `A → pt` given by a homomorphism
`ρ : H → A`. It depends on `ρ` by a homomorphism. -/
def homData : (H →ₜ* A) →* Data H Unit A where
  toFun ρ := ⟨(fun z => (ρ z.1)⁻¹, fun _ _ => 1), by
    refine ⟨fun g h x => ?_, fun x => Eventually.of_forall fun y => continuousAt_const,
      fun z => ?_⟩
    · change (ρ (g * h))⁻¹ = (ρ g)⁻¹ * (ρ h)⁻¹
      rw [map_mul, mul_inv]
    · change ContinuousAt (fun q : H × Unit => 1 * (ρ q.1)⁻¹ / 1) z
      exact ((continuous_const.mul ((map_continuous ρ).comp continuous_fst).inv).div'
        continuous_const).continuousAt⟩
  map_one' := Subtype.ext (Prod.ext (funext fun _ => inv_one) rfl)
  map_mul' ρ σ := Subtype.ext (Prod.ext (funext fun z => mul_inv (ρ z.1) (σ z.1))
    (funext fun _ => funext fun _ => (one_mul (1 : A)).symm))

/-- The action `h a = ρ(h)⁻¹ a` of `H` on `A` given by a homomorphism `ρ : H → A`. -/
abbrev homAction (ρ : H →ₜ* A) : MulAction H A where
  smul h a := (ρ h)⁻¹ * a
  one_smul a := by
    change (ρ 1)⁻¹ * a = a
    rw [map_one, inv_one, one_mul]
  mul_smul g h a := by
    change (ρ (g * h))⁻¹ * a = (ρ g)⁻¹ * ((ρ h)⁻¹ * a)
    rw [map_mul, mul_inv, mul_assoc]

/-- The map `A → pt` is a principal `A`-bundle. -/
theorem hasEquivariantCharts_unit (A : Type*) [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] : HasEquivariantCharts A (fun _ : A => ()) := by
  have h := hasEquivariantCharts_of_local_maps A (X := A) fun x =>
    ⟨univ, isOpen_univ, mem_univ x, fun _ _ _ => mem_univ _,
      ⟨Subtype.val, continuous_subtype_val⟩, fun _ _ _ => rfl⟩
  have hq : IsOpenQuotientMap (fun _ : A => ()) :=
    ⟨fun _ => ⟨1, rfl⟩, continuous_const, fun _ _ => isOpen_discrete _⟩
  exact h.congrBase (orbitHomeomorphOfIsQuotientMap hq.isQuotientMap (fun _ _ => rfl)
    fun x y _ => ⟨y * x⁻¹, inv_mul_cancel_right y x⟩) fun _ => rfl

/-- The `(H, A)`-bundle `A → pt` with the action `h a = ρ(h)⁻¹ a`. -/
theorem homBundle (ρ : H →ₜ* A) :
    letI := homAction ρ
    IsTwistedBundle (1 : H →* MulAut A) (fun _ : A => ()) := by
  let := homAction ρ
  exact {
    continuous_aut := continuous_trivialTwist H A
    principal := hasEquivariantCharts_unit A
    continuous_fiber := inferInstance
    continuous_total :=
      ⟨((map_continuous ρ).comp continuous_fst).inv.mul continuous_snd⟩
    continuous_base := ⟨continuous_const⟩
    proj_smul := fun _ _ => rfl
    twist := fun h a x => mul_left_comm (ρ h)⁻¹ a x }

/-- The class of the bundle `A → pt` of `ρ` is given by the coordinate description `homData ρ`. -/
theorem bundleClass_homBundle (ρ : H →ₜ* A) :
    letI := homAction ρ
    bundleClass (homBundle ρ) = classOf (homData ρ) := by
  let := homAction ρ
  refine Presents.bundleClass_eq (s := fun _ => 1) ⟨fun _ => rfl, fun _ _ => rfl, fun _ => ?_⟩
    (homBundle ρ)
  exact Eventually.of_forall fun _ => continuousAt_const

/-- The map `BH → EH ×_H pt`, `H x ↦ [x, pt]`. -/
def baseToBorel (H : Type*) [Group H] [TopologicalSpace H] : C(Base H, Borel H Unit) :=
  onOrbits ⟨fun x => (x, ()), by fun_prop⟩ fun _ _ => rfl

variable [IsTopologicalGroup H]

/-- The class of the principal bundle classified by `Bρ : BH → BA` depends on `ρ` by a homomorphism:
it is the image under (8.20) of the class of the `(H, A)`-bundle `A → pt` of `ρ`. -/
theorem pullOrdinary_classifyingMap (ρ : H →ₜ* A) :
    pullOrdinary A (classifyingMap ρ) (ordinaryUniversal A) =
      pullOrdinary A (baseToBorel H) (alpha H Unit A (classOf (homData ρ))) := by
  let := homAction ρ
  have : ContinuousSMul H Unit := ⟨continuous_const⟩
  let r : C(Borel H Unit, Base H) := onOrbits ContinuousMap.fst fun _ _ => rfl
  let L : C(MilnorJoin H × A, MilnorJoin A) :=
    ⟨fun z => z.2 • mapHom ρ z.1, continuous_snd.smul ((mapHom ρ).continuous.comp continuous_fst)⟩
  have hL (h : H) (z : MilnorJoin H × A) : L (h • z) = L z := by
    change ((ρ h)⁻¹ * z.2) • mapHom ρ (h • z.1) = z.2 • mapHom ρ z.1
    rw [mapHom_smul, smul_smul, mul_right_comm, inv_mul_cancel, one_mul]
  have hv : ClassifiesBorel (homBundle ρ) ((classifyingMap ρ).comp r) := by
    refine ⟨⟨Quotient.lift L (by rintro _ z ⟨h, rfl⟩; exact hL h z), L.continuous.quotient_lift _⟩,
      fun a x b => mul_smul a b (mapHom ρ x), fun x a => ?_⟩
    exact Quotient.sound (mem_orbit (mapHom ρ x) a)
  rw [← bundleClass_homBundle, alpha_bundleClass, hv.bundleClass_eq]
  unfold pullOrdinary
  rw [← pull_comp]
  refine congrArg (fun f => pull A f (ordinaryUniversal A)) (EquivariantMap.ext ?_)
  rintro ⟨x⟩
  rfl

variable [CompactSpace A] (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)

/-- **The homomorphism `B : Hom(H, A) → [BH, BA]`**, `ρ ↦ [Bρ]` (tom Dieck, *Transformation Groups*,
(8.22), Exercise 14), for an abelian compact Lie group `A` and any topological group `H`. The set
`[BH, BA]` has the group structure given by the product of principal `A`-bundles. -/
def classifyingHom : letI := ordinaryGroup (Base H) hA
    (H →ₜ* A) →* BorelComparison.Classes (Base H) (Base A) :=
  letI := ordinaryGroup (Base H) hA
  MonoidHom.mk' (fun ρ => BorelComparison.Classes.mk (classifyingMap ρ)) fun ρ σ => by
    apply (ordinaryEquiv (Base H) hA).injective
    refine Eq.trans (Subtype.ext ?_) ((ordinaryEquiv (Base H) hA).mulEquiv.map_mul _ _).symm
    change pullOrdinary A (classifyingMap (ρ * σ)) (ordinaryUniversal A) =
      pullOrdinary A (classifyingMap ρ) (ordinaryUniversal A) *
        pullOrdinary A (classifyingMap σ) (ordinaryUniversal A)
    simp only [pullOrdinary_classifyingMap, map_mul]

/-- The value of the homomorphism `B` at `ρ` is the class of `Bρ`. -/
@[simp]
theorem classifyingHom_apply (ρ : H →ₜ* A) :
    letI := ordinaryGroup (Base H) hA
    classifyingHom hA ρ = BorelComparison.Classes.mk (classifyingMap ρ) := rfl

/-- Composition with a map `f : Y → Z` is a homomorphism `[Z, BA] → [Y, BA]`. -/
theorem classes_mul_comp {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (c d : BorelComparison.Classes Z (Base A)) (f : C(Y, Z)) :
    letI := ordinaryGroup Y hA
    letI := ordinaryGroup Z hA
    (c * d).comp (.mk f) = c.comp (.mk f) * d.comp (.mk f) := by
  let := ordinaryGroup Y hA
  let := ordinaryGroup Z hA
  have key (c : BorelComparison.Classes Z (Base A)) :
      (ordinaryEquiv Y hA (c.comp (.mk f))).val = pullOrdinary A f (ordinaryEquiv Z hA c).val := by
    induction c using BorelComparison.Classes.ind with
    | _ g =>
      exact pull_comp (⟨f, fun _ _ => rfl⟩ : EquivariantMap Unit Y Z)
        (⟨g, fun _ _ => rfl⟩ : EquivariantMap Unit Z (Base A)) _
  have hZ (c d : BorelComparison.Classes Z (Base A)) :
      ordinaryEquiv Z hA (c * d) = ordinaryEquiv Z hA c * ordinaryEquiv Z hA d :=
    (ordinaryEquiv Z hA).mulEquiv.map_mul c d
  have hY (c d : BorelComparison.Classes Y (Base A)) :
      ordinaryEquiv Y hA (c * d) = ordinaryEquiv Y hA c * ordinaryEquiv Y hA d :=
    (ordinaryEquiv Y hA).mulEquiv.map_mul c d
  apply (ordinaryEquiv Y hA).injective
  apply Subtype.ext
  rw [hY, key, hZ]
  change pullOrdinary A f (_ * _) = _ * _
  rw [map_mul, key, key]

end AbelianBundle

end TopComb
