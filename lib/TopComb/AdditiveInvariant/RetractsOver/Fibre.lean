module

public import TopComb.AdditiveInvariant.Over.FiberOrbit
public import TopComb.AdditiveInvariant.Over.Counting
public import TopComb.EquivariantRetracts.Characterization
public import TopComb.EulerCharacteristic.OrbitStratum

@[expose] public section

/-!
# The spaces `Z(f, α)/Aut(α)` for equivariant retracts `Z`

Let `f : Z → X` be a `G`-map from a compact `G`-ENR to a `G`-space, for a compact Lie group `G`, and
`α : G/H → X` an object of the component category `π₀(G, X)`. We consider the spaces
`Z(f, α) = Z^H ∩ f⁻¹(X^H_α)` of T. tom Dieck, *Transformation Groups*, p. 232.

* `IsENR.locallyPathConnectedSpace`: Euclidean neighbourhood retracts are locally path connected.
* `isLocallyConstant_fixedPointComponent`: the path component of `f(z)` in `X^H` is a locally
  constant function of `z ∈ Z^H`. So `Z(f, α)` is open and closed in `Z^H` (`isClopen_fiber`),
  although path
  components of `X^H` need not be open or closed.
* `IsGENR.isGENR_fiber`: `Z(f, α)` is a compact `N_α H`-ENR.
* `IsGENR.isENR_fiberOrbit`: `Z(f, α)/Aut(α)` is a compact ENR, so that its Euler characteristic is
  defined.
-/

noncomputable section

open Set Topology CategoryTheory MulAction

universe u

namespace TopComb

/-- **Euclidean neighbourhood retracts are locally path connected.** -/
theorem IsENR.locallyPathConnectedSpace {X : Type*} [TopologicalSpace X] (h : IsENR X) :
    LocallyPathConnectedSpace X := by
  refine locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.2 fun x U hU hxU => ?_
  obtain ⟨W, hW, hWU, H, hH, hHU, hH₀, hH₁, -⟩ := h.exists_contraction (hU.mem_nhds hxU)
  refine Filter.mem_of_superset hW fun w hw => ?_
  refine JoinedIn.symm ⟨⟨⟨fun t => H (w, t), ?_⟩, hH₀ w hw, hH₁ w hw⟩, fun t => hHU w hw t⟩
  exact hH.comp_continuous (by fun_prop) fun t => ⟨hw, mem_univ t⟩

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : GSpaceCat.{u} G}

omit [IsTopologicalGroup G] in
/-- A `G`-map sends `Z^H` to `X^H`. -/
theorem GSpaceCat.Hom.map_mem_fixedSet {Z : GSpaceCat.{u} G} (f : Z ⟶ X) {H : Subgroup G} {z : Z}
    (hz : z ∈ fixedSet H Z) : f.toFun z ∈ fixedSet H X := fun h hh => by
  rw [← f.map_smul, hz h hh]

/-- **The object of a fixed point**: a point `z ∈ Z^H` and a `G`-map `f : Z → X` define the object
`G/H → X`, `gH ↦ g f(z)`, of the component category. -/
def fixedPointComponent {Z : GSpaceCat.{u} G} (f : Z ⟶ X) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (z : fixedSubMulAction H Z) : OrbitComponent G X :=
  .ofPoint H hH (f.map_mem_fixedSet z.2)

/-- The object defined by `z ∈ Z^H` is `α` if and only if `f(z)` belongs to `X^H_α`. -/
theorem fixedPointComponent_eq_iff {Z : GSpaceCat.{u} G} (f : Z ⟶ X) (α : OrbitComponent G X)
    (z : fixedSubMulAction α.sub Z) :
    fixedPointComponent f α.isClosed_sub z = α ↔ (z : Z) ∈ α.fiber f := by
  constructor
  · intro h
    refine ⟨z.2, ?_⟩
    have := OrbitComponent.mem_component_ofPoint α.isClosed_sub (f.map_mem_fixedSet z.2)
    rwa [show OrbitComponent.ofPoint α.sub α.isClosed_sub (f.map_mem_fixedSet z.2) = α from h]
      at this
  · exact fun h => (OrbitComponent.eq_ofPoint h.2).symm

variable {Z : GSpaceCat.{u} G} [CompactSpace Z]

omit [CompactSpace Z] in
/-- **The path component of `f(z)` in `X^H` is locally constant** on `Z^H`, for a `G`-ENR `Z`. -/
theorem isLocallyConstant_fixedPointComponent (hZ : IsGENR G Z) (f : Z ⟶ X) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) : IsLocallyConstant (fixedPointComponent f hH) := by
  have := (hZ.fixedPoints H).isENR.locallyPathConnectedSpace
  refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun z => ?_
  filter_upwards [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.1 this z univ isOpen_univ
    (mem_univ z)] with w hw
  obtain ⟨γ⟩ : Joined z w := hw.joined
  have h : JoinedIn (fixedSet H X) (f.toFun z) (f.toFun w) :=
    ⟨(γ.map continuous_subtype_val).map f.toFun.continuous, fun t =>
      f.map_mem_fixedSet (γ t).2⟩
  have hw' : f.toFun w ∈ (OrbitComponent.ofPoint H hH (f.map_mem_fixedSet z.2)).component := by
    rw [OrbitComponent.component_ofPoint]
    exact h
  exact (OrbitComponent.eq_ofPoint hw').symm

omit [CompactSpace Z] in
/-- **`Z(f, α)` is open and closed in `Z^H`**, for a `G`-ENR `Z` and an object `α : G/H → X`. -/
theorem isClopen_fiber (hZ : IsGENR G Z) (f : Z ⟶ X) (α : OrbitComponent G X) :
    IsClopen {z : fixedSubMulAction α.sub Z | (z : Z) ∈ α.fiber f} := by
  have h := (isLocallyConstant_fixedPointComponent hZ f α.isClosed_sub).isClopen_fiber α
  simpa only [fixedPointComponent_eq_iff] using h

omit [CompactSpace Z] in
/-- `Z(f, α)` is closed in `Z`. -/
theorem isClosed_fiber (hZ : IsGENR G Z) (f : Z ⟶ X) (α : OrbitComponent G X) :
    IsClosed (α.fiber f : Set Z) := by
  have := hZ.isENR.metrizableSpace
  have h := (isClosed_fixedSubMulAction (H := α.sub) (X := Z)).isClosedMap_subtype_val _
    (isClopen_fiber hZ f α).1
  convert h using 1
  ext z
  exact ⟨fun hz => ⟨⟨z, hz.1⟩, hz, rfl⟩, by rintro ⟨z, hz, rfl⟩; exact hz⟩

/-- `Z(f, α)` is compact, for a compact `G`-ENR `Z`. -/
theorem compactSpace_fiber (hZ : IsGENR G Z) (f : Z ⟶ X) (α : OrbitComponent G X) :
    CompactSpace (α.fiber f) :=
  isCompact_iff_compactSpace.1 (isClosed_fiber hZ f α).isCompact

omit [CompactSpace Z] in
/-- The group `N_α H` is closed in `G`, if `Z(f, α)` is not empty for some `G`-ENR `Z`. -/
theorem isClosed_stabilizer_of_nonempty_fiber (hZ : IsGENR G Z) (f : Z ⟶ X)
    {α : OrbitComponent G X} (h : Nonempty (α.fiber f)) : IsClosed (α.stabilizer : Set G) := by
  obtain ⟨z⟩ := h
  have : (α.stabilizer : Set G) = (Subgroup.normalizer (α.sub : Set G) : Set G) ∩
      (fun n => n • (z : Z)) ⁻¹' (α.fiber f : Set Z) := by
    ext n
    refine ⟨fun hn => ⟨hn.1, (α.fiber f).smul_mem ⟨n, hn⟩ z.2⟩, fun hn => ?_⟩
    refine OrbitComponent.mem_stabilizer_of_mem hn.1 z.2.2 ?_
    have := hn.2.2
    rwa [f.map_smul] at this
  rw [this]
  exact (Subgroup.isClosed_normalizer α.isClosed_sub).inter
    ((isClosed_fiber hZ f α).preimage (continuous_id.smul continuous_const))

variable [CompactSpace G]

omit [CompactSpace Z] in
/-- **`Z(f, α)` is an `N_α H`-ENR** for a `G`-ENR `Z`. -/
theorem IsGENR.isGENR_fiber (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hZ : IsGENR G Z)
    (f : Z ⟶ X) (α : OrbitComponent G X) : IsGENR α.stabilizer (α.fiber f) := by
  rcases isEmpty_or_nonempty (α.fiber f) with h | h
  · exact Or.inl h
  have hc := isClosed_stabilizer_of_nonempty_fiber hZ f h
  have : CompactSpace α.stabilizer := isCompact_iff_compactSpace.1 hc.isCompact
  have hL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hc
  let φ : α.stabilizer →* Subgroup.normalizer (α.sub : Set G) :=
    Subgroup.inclusion fun _ hn => hn.1
  let _ : MulAction α.stabilizer (fixedSubMulAction α.sub Z) := MulAction.compHom _ φ
  have h₁ : IsGENR α.stabilizer (fixedSubMulAction α.sub Z) :=
    (hZ.fixedPoints α.sub).of_monoidHom φ (continuous_subtype_val.subtype_mk _) fun _ _ => rfl
  let S : SubMulAction α.stabilizer (fixedSubMulAction α.sub Z) :=
    { carrier := {z | (z : Z) ∈ α.fiber f}
      smul_mem' := fun n _ hz => (α.fiber f).smul_mem n hz }
  refine (h₁.of_isOpen hL S (isClopen_fiber hZ f α).2).of_homeomorph
    { toFun := fun z => ⟨z.1.1, z.2⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ } fun _ _ => rfl

/-- **`Z(f, α)/Aut(α)` is a compact ENR** for a compact `G`-ENR `Z`. -/
theorem IsGENR.isENR_fiberOrbit (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hZ : IsGENR G Z) (f : Z ⟶ X) (α : OrbitComponent G X) :
    IsENR (FiberOrbit α f) ∧ CompactSpace (FiberOrbit α f) := by
  have := compactSpace_fiber hZ f α
  refine ⟨?_, inferInstance⟩
  rcases isEmpty_or_nonempty (α.fiber f) with h | h
  · exact Or.inl ⟨fun q => h.false (FiberOrbit.mk_surjective q).choose⟩
  have hc := isClosed_stabilizer_of_nonempty_fiber hZ f h
  have : CompactSpace α.stabilizer := isCompact_iff_compactSpace.1 hc.isCompact
  exact (hZ.isGENR_fiber hG f α).isENR_orbitSpace
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hc)

/-! ### Invariant subspaces -/

/-- The part of `Z(f, α)` in a `G`-subspace `A` of `Z`. -/
def fiberIn (α : OrbitComponent G X) (f : Z ⟶ X) (A : SubMulAction G Z) :
    SubMulAction α.stabilizer (α.fiber f) where
  carrier := {z | (z : Z) ∈ A}
  smul_mem' n _ hz := A.smul_mem (n : G) hz

omit [CompactSpace Z] in
/-- The part of `Z(f, α)` in a `G`-subspace which is a `G`-ENR is an `N_α H`-ENR. -/
theorem IsGENR.isGENR_fiberIn (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (f : Z ⟶ X)
    (α : OrbitComponent G X) {A : SubMulAction G Z} (hA : IsGENR G A) :
    IsGENR α.stabilizer (fiberIn α f A) := by
  have hA' : IsGENR G (GSpaceCat.ofSub A) := hA
  refine (hA'.isGENR_fiber hG (GSpaceCat.subIncl A ≫ f) α).of_homeomorph
    { toFun := fun z => ⟨⟨z.1.1, fun k hk => congrArg Subtype.val (z.2.1 k hk), z.2.2⟩, z.1.2⟩
      invFun := fun z => ⟨⟨z.1.1, z.2⟩, fun k hk => Subtype.ext (z.1.2.1 k hk), z.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
    fun _ _ => rfl

end TopComb
