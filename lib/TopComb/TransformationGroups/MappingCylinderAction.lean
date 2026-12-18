module

public import TauCeti.Topology.Homotopy.MappingCylinder
public import TopComb.TransformationGroups.Homogeneous

/-!
# The action of a group on the mapping cylinder of an equivariant map

For a `G`-equivariant map `φ : X → Y`, the group `G` acts on the mapping cylinder
`TauCeti.MappingCylinder φ` (the cylinder `I × X` glued to `Y` along `(1, x) ↦ φ x`) by
`g • [t, x] = [t, g x]` on the cylinder and by `g • y = g y` on the base. This is the `G`-space
`M_φ` of Bredon, *Introduction to Compact Transformation Groups*, Section IV.8 (p. 206).

* `TopComb.MappingCylinder.instMulAction`: the action, with `smul_mkCyl`, `smul_mkBase`;
* continuity: `ContinuousConstSMul` for continuous translations of `X` and `Y`, and
  `ContinuousSMul` for a locally compact group acting continuously on `X` and `Y`;
* `incl_smul`, `mkBase_smul`, `proj_smul`: the inclusions of the source (the face `{0} × X`)
  and of the base, and the projection to the base, are equivariant;
* `compactSpace`: the mapping cylinder of a map between compact spaces is compact;
* `TopComb.equivariantHomeomorphOfBijective`: a continuous equivariant bijection from a compact
  space onto a Hausdorff space is an equivariant homeomorphism;
* `TopComb.cosetProjection`: the canonical equivariant map `G ⧸ H → G ⧸ K`, `g H ↦ g K`, for
  `H ≤ K`.
-/

@[expose] public section

open Set unitInterval TauCeti TauCeti.MappingCylinder

namespace TopComb

namespace MappingCylinder

variable {G X Y : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y] [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
  (φ : EquivariantMap G X Y)

/-- The translation by `g` of the mapping cylinder of an equivariant map, as a map. -/
noncomputable def smulMap (g : G) :
    C(TauCeti.MappingCylinder φ.toContinuousMap, TauCeti.MappingCylinder φ.toContinuousMap) :=
  lift ((mkCyl φ.toContinuousMap).comp
      ⟨fun p : I × X => (p.1, g • p.2), by fun_prop⟩)
    ((mkBase φ.toContinuousMap).comp ⟨fun y : Y => g • y, by fun_prop⟩)
    fun x => by
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, mkCyl_one]
      rw [φ.map_smul']

/-- **The action of `G` on the mapping cylinder of an equivariant map**: `g • [t, x] = [t, g x]`
and `g • y = g y` on the base. -/
noncomputable instance instSMul : SMul G (TauCeti.MappingCylinder φ.toContinuousMap) :=
  ⟨fun g m => smulMap φ g m⟩

variable {φ}

@[simp]
theorem smul_mkCyl (g : G) (t : I) (x : X) :
    g • mkCyl φ.toContinuousMap (t, x) = mkCyl φ.toContinuousMap (t, g • x) :=
  lift_mkCyl _ _

@[simp]
theorem smul_mkBase (g : G) (y : Y) :
    g • mkBase φ.toContinuousMap y = mkBase φ.toContinuousMap (g • y) :=
  lift_mkBase _ _

noncomputable instance instMulAction : MulAction G (TauCeti.MappingCylinder φ.toContinuousMap)
    where
  one_smul m := by
    induction m using ind with
    | cyl q => rw [smul_mkCyl, one_smul]
    | base y => rw [smul_mkBase, one_smul]
  mul_smul g g' m := by
    induction m using ind with
    | cyl q => rw [smul_mkCyl, smul_mkCyl, smul_mkCyl, mul_smul]
    | base y => rw [smul_mkBase, smul_mkBase, smul_mkBase, mul_smul]

instance instContinuousConstSMul :
    ContinuousConstSMul G (TauCeti.MappingCylinder φ.toContinuousMap) :=
  ⟨fun g => (smulMap φ g).continuous⟩

/-- For a locally compact group acting continuously on `X` and `Y`, the action on the mapping
cylinder is continuous. -/
instance instContinuousSMul [TopologicalSpace G] [LocallyCompactSpace G] [ContinuousSMul G X]
    [ContinuousSMul G Y] : ContinuousSMul G (TauCeti.MappingCylinder φ.toContinuousMap) := by
  refine ⟨(TauCeti.MappingCylinder.continuous_prod_iff (Z := G)
    (g := fun p : G × TauCeti.MappingCylinder φ.toContinuousMap => p.1 • p.2)).2 ⟨?_, ?_⟩⟩
  · have h : (fun q : G × (I × X) => q.1 • mkCyl φ.toContinuousMap q.2) =
        fun q => mkCyl φ.toContinuousMap (q.2.1, q.1 • q.2.2) := by
      funext q
      rw [← q.2.eta, smul_mkCyl]
    rw [h]
    exact (mkCyl φ.toContinuousMap).continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.smul (continuous_snd.comp continuous_snd)))
  · have h : (fun q : G × Y => q.1 • mkBase φ.toContinuousMap q.2) =
        fun q => mkBase φ.toContinuousMap (q.1 • q.2) := by
      funext q
      rw [smul_mkBase]
    rw [h]
    exact (mkBase φ.toContinuousMap).continuous.comp (continuous_fst.smul continuous_snd)

/-- The inclusion of the source as the face `{0} × X` is equivariant. -/
theorem incl_smul (g : G) (x : X) :
    incl φ.toContinuousMap (g • x) = g • incl φ.toContinuousMap x := by
  rw [incl_apply, incl_apply, smul_mkCyl]

/-- The inclusion of the base is equivariant. -/
theorem mkBase_smul (g : G) (y : Y) :
    mkBase φ.toContinuousMap (g • y) = g • mkBase φ.toContinuousMap y :=
  (smul_mkBase g y).symm

/-- The projection of the mapping cylinder to the base is equivariant. -/
theorem proj_smul (g : G) (m : TauCeti.MappingCylinder φ.toContinuousMap) :
    proj φ.toContinuousMap (g • m) = g • proj φ.toContinuousMap m := by
  induction m using ind with
  | cyl q => rw [← q.eta, smul_mkCyl, proj_mkCyl, proj_mkCyl]; exact φ.map_smul' g q.2
  | base y => rw [smul_mkBase, proj_mkBase, proj_mkBase]

end MappingCylinder

/-- The mapping cylinder of a map between compact spaces is compact. -/
theorem MappingCylinder.compactSpace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] (f : C(X, Y)) :
    CompactSpace (TauCeti.MappingCylinder f) := by
  refine ⟨?_⟩
  have h : Function.Surjective (Sum.elim (⇑(mkCyl f)) (⇑(mkBase f))) :=
    isQuotientMap_sumElim_mkCyl_mkBase.surjective
  rw [← h.range_eq]
  exact isCompact_range isQuotientMap_sumElim_mkCyl_mkBase.continuous

/-- A continuous equivariant bijection from a compact space onto a Hausdorff space, as an
equivariant homeomorphism. -/
noncomputable def equivariantHomeomorphOfBijective {G X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space Y] [SMul G X] [SMul G Y] (f : C(X, Y))
    (hf : Function.Bijective f) (hfG : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    EquivariantHomeomorph G X Y where
  toHomeomorph := IsHomeomorph.homeomorph f
    (isHomeomorph_iff_continuous_bijective.2 ⟨f.continuous, hf⟩)
  map_smul' := hfG

@[simp]
theorem equivariantHomeomorphOfBijective_apply {G X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space Y] [SMul G X] [SMul G Y] (f : C(X, Y))
    (hf : Function.Bijective f) (hfG : ∀ (g : G) (x : X), f (g • x) = g • f x) (x : X) :
    equivariantHomeomorphOfBijective f hf hfG x = f x :=
  rfl

section Coset

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The canonical equivariant map `G ⧸ H → G ⧸ K`, `g H ↦ g K`, for `H ≤ K`. -/
def cosetProjection {H K : Subgroup G} (hHK : H ≤ K) : EquivariantMap G (G ⧸ H) (G ⧸ K) where
  toFun := Subgroup.quotientMapOfLE hHK
  continuous_toFun := (QuotientGroup.isQuotientMap_mk H).continuous_iff.2
    QuotientGroup.continuous_mk
  map_smul' g q := by
    induction q using QuotientGroup.induction_on with
    | H g' => rfl

omit [IsTopologicalGroup G] in
@[simp]
theorem cosetProjection_mk {H K : Subgroup G} (hHK : H ≤ K) (g : G) :
    cosetProjection hHK (g : G ⧸ H) = (g : G ⧸ K) :=
  rfl

omit [IsTopologicalGroup G] in
/-- Every point of the mapping cylinder of `G ⧸ H → G ⧸ K` is the class of a point `(t, g H)` of
the cylinder. -/
theorem exists_mkCyl_eq {H K : Subgroup G} (hHK : H ≤ K)
    (m : TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap) :
    ∃ (t : I) (g : G), mkCyl (cosetProjection hHK).toContinuousMap (t, (g : G ⧸ H)) = m := by
  induction m using ind with
  | cyl q =>
    obtain ⟨t, q⟩ := q
    induction q using QuotientGroup.induction_on with
    | H g => exact ⟨t, g, rfl⟩
  | base q =>
    induction q using QuotientGroup.induction_on with
    | H g => exact ⟨1, g, by rw [mkCyl_one]; rfl⟩

end Coset

end TopComb
