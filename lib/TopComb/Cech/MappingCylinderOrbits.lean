module

public import TopComb.Cech.MappingCylinderSequence
public import TopComb.Cech.Acyclic

/-!
# Fixed sets and orbit spaces of mapping cylinders

Bredon, *Introduction to Compact Transformation Groups*, proof of Corollary III.7.14
(pp. 146–147). For an equivariant map `f : X → Y` the mapping cylinder `M_f` is a `G`-space
(`TopComb.MappingCylinder.instMulAction`) and its deformation onto `Y`, sliding `[s, x]` to
`[max s t, x]` (`TopComb.MappingCylinder.slide`), is equivariant. Hence

* for every subgroup `P`, the fixed set `(M_f)^P` deformation retracts onto `Y^P` and contains
  `X^P` as the closed subspace `(M_f)^P ∩ X`;
* the orbit space `M_f/G` deformation retracts onto the image of `Y`, identified with `Y/G`, and
  contains `X/G` as the closed subspace `π(X)`
  (`TopComb.MappingCylinder.isClosedEmbedding_orbitIncl`).

So the exact sequence of the book holds for `((M_f)^P, X^P)` and for `(M_f/G, X/G)`:
`Ȟⁱ((M_f)^P, X^P) = 0` for `i ≤ n` if and only if `(f^P)^*` is an isomorphism for `i < n` and a
monomorphism for `i = n` (`TopComb.Cech.subsingleton_cohomology_fixedPoints_mappingCylinder_iff`),
and the same for `M_f/G` and `(f/G)^*`, `G` finite
(`TopComb.Cech.subsingleton_cohomology_orbits_mappingCylinder_iff`).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology TauCeti TauCeti.MappingCylinder MulAction unitInterval

universe u v w

namespace TopComb

namespace Cech

variable {G : Type*} [Group G] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y]

variable (P : Subgroup G) in
/-- **The map of fixed sets** `f^P : X^P → Y^P` of an equivariant map `f`. -/
def fixedPointsMap (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    C(fixedPoints P X, fixedPoints P Y) where
  toFun x := ⟨f x, fun g => (hf g x).symm.trans (congrArg f (x.2 g))⟩
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _

@[simp]
theorem coe_fixedPointsMap (P : Subgroup G) (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (x : fixedPoints P X) : (fixedPointsMap P f hf x : Y) = f x :=
  rfl

end Cech

namespace MappingCylinder

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

section Slide

variable (f : C(X, Y))

/-- The deformation of the mapping cylinder at time `t`: `[s, x] ↦ [max s t, x]`, fixing the
base. -/
def slideMap (t : I) : C(MappingCylinder f, MappingCylinder f) :=
  lift ((mkCyl f).comp ⟨fun q : I × X => (max q.1 t, q.2),
      (continuous_fst.max continuous_const).prodMk continuous_snd⟩) (mkBase f) fun x => by
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, max_eq_left le_one', mkCyl_one]

theorem slideMap_mkCyl (t : I) (q : I × X) :
    slideMap f t (mkCyl f q) = mkCyl f (max q.1 t, q.2) :=
  lift_mkCyl _ _

theorem slideMap_mkBase (t : I) (y : Y) : slideMap f t (mkBase f y) = mkBase f y :=
  lift_mkBase _ _

/-- **The deformation of the mapping cylinder onto its base**, sliding `[s, x]` to
`[max s t, x]` at time `t` and fixing the base. -/
def slide : (ContinuousMap.id (MappingCylinder f)).Homotopy ((mkBase f).comp (proj f)) where
  toFun p := slideMap f p.1 p.2
  continuous_toFun := by
    rw [continuous_prod_iff]
    refine ⟨?_, ?_⟩
    · simp only [slideMap_mkCyl]
      exact (mkCyl f).continuous.comp ((((continuous_fst.comp continuous_snd).max
        continuous_fst)).prodMk (continuous_snd.comp continuous_snd))
    · simp only [slideMap_mkBase]
      exact (mkBase f).continuous.comp continuous_snd
  map_zero_left m := by
    induction m using ind with
    | cyl q => rw [slideMap_mkCyl, max_eq_left nonneg', ContinuousMap.id_apply]
    | base y => rw [slideMap_mkBase, ContinuousMap.id_apply]
  map_one_left m := by
    induction m using ind with
    | cyl q =>
      rw [slideMap_mkCyl, max_eq_right le_one', mkCyl_one, ContinuousMap.comp_apply, proj_mkCyl]
    | base y => rw [slideMap_mkBase, ContinuousMap.comp_apply, proj_mkBase]

theorem slide_apply (t : I) (m : MappingCylinder f) : slide f (t, m) = slideMap f t m :=
  rfl

end Slide

section Equivariant

variable {G : Type*} [Group G] [MulAction G X] [MulAction G Y] [ContinuousConstSMul G X]
  [ContinuousConstSMul G Y] (φ : EquivariantMap G X Y)

/-- **The deformation of the mapping cylinder of an equivariant map is equivariant.** -/
theorem slide_smul (t : I) (g : G) (m : MappingCylinder φ.toContinuousMap) :
    slide φ.toContinuousMap (t, g • m) = g • slide φ.toContinuousMap (t, m) := by
  rw [slide_apply, slide_apply]
  induction m using ind with
  | cyl q =>
    obtain ⟨s, x⟩ := q
    rw [smul_mkCyl, slideMap_mkCyl, slideMap_mkCyl, smul_mkCyl]
  | base y => rw [smul_mkBase, slideMap_mkBase, slideMap_mkBase, smul_mkBase]

theorem slide_symm_smul (t : I) (g : G) (m : MappingCylinder φ.toContinuousMap) :
    (slide φ.toContinuousMap).symm (t, g • m) = g • (slide φ.toContinuousMap).symm (t, m) := by
  rw [ContinuousMap.Homotopy.symm_apply, ContinuousMap.Homotopy.symm_apply, slide_smul]

/-! ### Fixed sets -/

section Fixed

variable (P : Subgroup G)

/-- The bottom face `X^P → (M_f)^P`. -/
abbrev fixedIncl : C(fixedPoints P X, fixedPoints P (MappingCylinder φ.toContinuousMap)) :=
  Cech.fixedPointsMap P (incl φ.toContinuousMap) incl_smul

/-- The base `Y^P → (M_f)^P`. -/
abbrev fixedBase : C(fixedPoints P Y, fixedPoints P (MappingCylinder φ.toContinuousMap)) :=
  Cech.fixedPointsMap P (mkBase φ.toContinuousMap) mkBase_smul

/-- The projection `(M_f)^P → Y^P`. -/
abbrev fixedProj : C(fixedPoints P (MappingCylinder φ.toContinuousMap), fixedPoints P Y) :=
  Cech.fixedPointsMap P (proj φ.toContinuousMap) proj_smul

/-- **The fixed set `(M_f)^P` deformation retracts onto `Y^P`.** -/
def fixedSlide :
    ((fixedBase φ P).comp (fixedProj φ P)).Homotopy
      (ContinuousMap.id (fixedPoints P (MappingCylinder φ.toContinuousMap))) where
  toFun p := ⟨(slide φ.toContinuousMap).symm (p.1, p.2), fun g => by
    have h := slide_symm_smul φ p.1 (g : G) (p.2 : MappingCylinder φ.toContinuousMap)
    rw [show (g : G) • (p.2 : MappingCylinder φ.toContinuousMap) = p.2 from p.2.2 g] at h
    exact h.symm⟩
  continuous_toFun := ((slide φ.toContinuousMap).symm.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left z := Subtype.ext ((slide φ.toContinuousMap).symm.apply_zero (z : _))
  map_one_left z := Subtype.ext ((slide φ.toContinuousMap).symm.apply_one (z : _))

theorem range_fixedIncl :
    range (fixedIncl φ P) = Subtype.val ⁻¹' range (incl φ.toContinuousMap) := by
  ext z
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, hx⟩
    refine ⟨⟨x, fun g => (isClosedEmbedding_incl (f := φ.toContinuousMap)).injective
      (show incl φ.toContinuousMap ((g : G) • x) = incl φ.toContinuousMap x by
        rw [incl_smul, hx]
        exact z.2 g)⟩, Subtype.ext hx⟩

variable [T2Space X] [T2Space Y]

theorem isClosedEmbedding_fixedIncl : IsClosedEmbedding (fixedIncl φ P) := by
  have hM : IsClosedEmbedding (Subtype.val :
      fixedPoints P (MappingCylinder φ.toContinuousMap) → MappingCylinder φ.toContinuousMap) :=
    (isClosed_fixedPoints_of_continuousConstSMul (M := P)).isClosedEmbedding_subtypeVal
  have hX : IsClosedEmbedding (Subtype.val : fixedPoints P X → X) :=
    (isClosed_fixedPoints_of_continuousConstSMul (M := P)).isClosedEmbedding_subtypeVal
  exact (IsClosedEmbedding.of_comp_iff hM).1 (isClosedEmbedding_incl.comp hX)

end Fixed

/-! ### Orbit spaces -/

section Orbits

/-- The bottom face `X/G → M_f/G`. -/
abbrev orbitIncl :
    orbitRel.Quotient G X → orbitRel.Quotient G (MappingCylinder φ.toContinuousMap) :=
  Cech.GCovering.orbitMap G (incl φ.toContinuousMap) incl_smul

/-- The base `Y/G → M_f/G`. -/
abbrev orbitBase :
    C(orbitRel.Quotient G Y, orbitRel.Quotient G (MappingCylinder φ.toContinuousMap)) :=
  ⟨Cech.GCovering.orbitMap G (mkBase φ.toContinuousMap) mkBase_smul,
    Cech.GCovering.continuous_orbitMap (mkBase φ.toContinuousMap).continuous mkBase_smul⟩

/-- The projection `M_f/G → Y/G`. -/
abbrev orbitProj :
    C(orbitRel.Quotient G (MappingCylinder φ.toContinuousMap), orbitRel.Quotient G Y) :=
  ⟨Cech.GCovering.orbitMap G (proj φ.toContinuousMap) proj_smul,
    Cech.GCovering.continuous_orbitMap (proj φ.toContinuousMap).continuous proj_smul⟩

/-- The descended deformation `I × M_f/G → M_f/G`. -/
def orbitSlideMap (p : I × orbitRel.Quotient G (MappingCylinder φ.toContinuousMap)) :
    orbitRel.Quotient G (MappingCylinder φ.toContinuousMap) :=
  Quotient.liftOn p.2 (fun m => Quotient.mk _ ((slide φ.toContinuousMap).symm (p.1, m)))
    fun a b ⟨g, hg⟩ => Quotient.sound ⟨g, by
      change g • _ = _
      rw [← slide_symm_smul, ← hg]⟩

theorem orbitSlideMap_mk (t : I) (m : MappingCylinder φ.toContinuousMap) :
    orbitSlideMap φ (t, Quotient.mk _ m) =
      Quotient.mk _ ((slide φ.toContinuousMap).symm (t, m)) :=
  rfl

/-- **The orbit space `M_f/G` deformation retracts onto the image of `Y`.** -/
def orbitSlide :
    ((orbitBase φ).comp (orbitProj φ)).Homotopy
      (ContinuousMap.id (orbitRel.Quotient G (MappingCylinder φ.toContinuousMap))) where
  toFun := orbitSlideMap φ
  continuous_toFun := by
    have h := IsOpenQuotientMap.prodMap (IsOpenQuotientMap.id (X := I))
      (isOpenQuotientMap_quotientMk (Γ := G) (T := MappingCylinder φ.toContinuousMap))
    refine h.continuous_comp_iff.1 ?_
    exact continuous_quot_mk.comp (slide φ.toContinuousMap).symm.continuous
  map_zero_left z := by
    induction z using Quotient.inductionOn with
    | h m => exact congrArg (Quotient.mk _) ((slide φ.toContinuousMap).symm.apply_zero m)
  map_one_left z := by
    induction z using Quotient.inductionOn with
    | h m => exact congrArg (Quotient.mk _) ((slide φ.toContinuousMap).symm.apply_one m)

theorem orbitProj_orbitBase (y : orbitRel.Quotient G Y) : orbitProj φ (orbitBase φ y) = y := by
  induction y using Quotient.inductionOn with
  | h y => exact congrArg (Quotient.mk _) (proj_mkBase y)

theorem orbitProj_orbitIncl (x : orbitRel.Quotient G X) :
    orbitProj φ (orbitIncl φ x) = Cech.GCovering.orbitMap G φ.toContinuousMap φ.map_smul' x := by
  induction x using Quotient.inductionOn with
  | h x => exact congrArg (Quotient.mk _) (by rw [incl_apply, proj_mkCyl])

theorem range_orbitIncl :
    range (orbitIncl φ) = Quotient.mk _ '' range (incl φ.toContinuousMap) := by
  ext z
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    induction x using Quotient.inductionOn with
    | h x => exact ⟨_, ⟨x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨Quotient.mk _ x, rfl⟩

theorem preimage_image_orbitIncl (C : Set (orbitRel.Quotient G X)) :
    Quotient.mk _ ⁻¹' (orbitIncl φ '' C) =
      incl φ.toContinuousMap '' (Quotient.mk (orbitRel G X) ⁻¹' C) := by
  ext m
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc, hcm⟩
    induction c using Quotient.inductionOn with
    | h x =>
      obtain ⟨g, hg⟩ := Quotient.exact hcm.symm
      have hgx : Quotient.mk (orbitRel G X) (g • x) = Quotient.mk _ x := Quotient.sound ⟨g, rfl⟩
      refine ⟨g • x, ?_, ?_⟩
      · change Quotient.mk _ (g • x) ∈ C
        rwa [hgx]
      · rw [incl_smul]
        exact hg
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, rfl⟩

/-- **The orbit space `X/G` is a closed subspace of `M_f/G`.** -/
theorem isClosedEmbedding_orbitIncl : IsClosedEmbedding (orbitIncl φ) := by
  refine .of_continuous_injective_isClosedMap
    (Cech.GCovering.continuous_orbitMap (incl φ.toContinuousMap).continuous incl_smul) ?_ ?_
  · intro a b hab
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h x' =>
        obtain ⟨g, hg⟩ := Quotient.exact hab
        refine Quotient.sound ⟨g, (isClosedEmbedding_incl (f := φ.toContinuousMap)).injective ?_⟩
        change incl φ.toContinuousMap (g • x') = _
        rw [incl_smul]
        exact hg
  · intro C hC
    rw [← isOpen_compl_iff, ← (isOpenQuotientMap_quotientMk (Γ := G)
      (T := MappingCylinder φ.toContinuousMap)).isQuotientMap.isOpen_preimage,
      preimage_compl, isOpen_compl_iff, preimage_image_orbitIncl]
    exact isClosedEmbedding_incl.isClosedMap _ (hC.preimage continuous_quot_mk)

end Orbits

end Equivariant

end MappingCylinder

namespace Cech

open MappingCylinder

variable {G : Type v} [Group G] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y] [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
  [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y]
  {R : Type w} [CommRing R]

/-- **The exact sequence of `((M_f)^P, X^P)`**: for an equivariant map `f : X → Y` of
paracompact Hausdorff `G`-spaces and a subgroup `P`, `Ȟⁱ((M_f)^P, X^P; M) = 0` for all `i ≤ n`
if and only if `(f^P)^* : Ȟⁱ(Y^P; M) → Ȟⁱ(X^P; M)` is an isomorphism for `i < n` and a
monomorphism for `i = n`. Bredon, *Introduction to Compact Transformation Groups*, proof of
Corollary III.7.14 (p. 147). -/
theorem subsingleton_cohomology_fixedPoints_mappingCylinder_iff (φ : EquivariantMap G X Y)
    (P : Subgroup G) (M : ModuleCat.{max u w} R) (n : ℕ) :
    (∀ i ≤ n, Subsingleton (cohomology PUnit.{1}
      ↥(fixedPoints P (MappingCylinder φ.toContinuousMap))
      (Subtype.val ⁻¹' range (incl φ.toContinuousMap)) M i)) ↔
      (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel M i
        (fixedPointsMap P φ.toContinuousMap φ.map_smul').continuous (fun _ _ => rfl)
        (empty_subset (⇑(fixedPointsMap P φ.toContinuousMap φ.map_smul') ⁻¹' ∅)))) ∧
      Mono (cohomologyMap (G := PUnit.{1}) .rel M n
        (fixedPointsMap P φ.toContinuousMap φ.map_smul').continuous (fun _ _ => rfl)
        (empty_subset (⇑(fixedPointsMap P φ.toContinuousMap φ.map_smul') ⁻¹' ∅))) := by
  have : ParacompactSpace (fixedPoints P (MappingCylinder φ.toContinuousMap)) :=
    (isClosed_fixedPoints_of_continuousConstSMul
      (M := P)).isClosedEmbedding_subtypeVal.paracompactSpace
  rw [← range_fixedIncl φ P]
  exact subsingleton_cohomology_iff_of_retraction.{u, w} M (isClosedEmbedding_fixedIncl φ P)
    (fixedBase φ P) (fixedProj φ P) (fun y => Subtype.ext (proj_mkBase _)) (fixedSlide φ P)
    (fixedPointsMap P φ.toContinuousMap φ.map_smul')
    (fun x => Subtype.ext (by simp [incl_apply, proj_mkCyl])) n

/-- **The exact sequence of `(M_f/G, X/G)`**: for an equivariant map `f : X → Y` of paracompact
Hausdorff `G`-spaces, `G` finite, `Ȟⁱ(M_f/G, X/G; M) = 0` for all `i ≤ n` if and only if
`(f/G)^* : Ȟⁱ(Y/G; M) → Ȟⁱ(X/G; M)` is an isomorphism for `i < n` and a monomorphism for
`i = n`. Bredon, *Introduction to Compact Transformation Groups*, proof of Corollary III.7.14
(p. 147). -/
theorem subsingleton_cohomology_orbits_mappingCylinder_iff [Finite G] (φ : EquivariantMap G X Y)
    (M : ModuleCat.{max u w} R) (n : ℕ) :
    (∀ i ≤ n, Subsingleton (cohomology PUnit.{1}
      (orbitRel.Quotient G (MappingCylinder φ.toContinuousMap))
      (Quotient.mk _ '' range (incl φ.toContinuousMap)) M i)) ↔
      (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel M i
        (GCovering.continuous_orbitMap φ.continuous φ.map_smul') (fun _ _ => rfl)
        (empty_subset (GCovering.orbitMap G φ.toContinuousMap φ.map_smul' ⁻¹' ∅)))) ∧
      Mono (cohomologyMap (G := PUnit.{1}) .rel M n
        (GCovering.continuous_orbitMap φ.continuous φ.map_smul') (fun _ _ => rfl)
        (empty_subset (GCovering.orbitMap G φ.toContinuousMap φ.map_smul' ⁻¹' ∅))) := by
  have := t2Space_orbitRel_quotient_of_finite (G := G) (X := MappingCylinder φ.toContinuousMap)
  have := paracompactSpace_orbitRel_quotient_of_finite (G := G)
    (X := MappingCylinder φ.toContinuousMap)
  rw [← range_orbitIncl φ]
  exact subsingleton_cohomology_iff_of_retraction.{u, w} M (isClosedEmbedding_orbitIncl φ)
    (orbitBase φ) (orbitProj φ) (orbitProj_orbitBase φ) (orbitSlide φ)
    ⟨GCovering.orbitMap G φ.toContinuousMap φ.map_smul',
      GCovering.continuous_orbitMap φ.continuous φ.map_smul'⟩
    (orbitProj_orbitIncl φ) n

end Cech

end TopComb
