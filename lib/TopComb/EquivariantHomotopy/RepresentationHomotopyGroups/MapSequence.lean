module

public import TauCeti.AlgebraicTopology.Homotopy.Relative.Exact
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Group
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.MappingCylinder

/-!
# The homotopy groups of a map and their exact sequence

For a map `h : B → Y` and `b ∈ B` the homotopy sets `π_q(h, b)`, `q ≥ 1`, are defined as the
relative homotopy sets of the pair which consists of the mapping cylinder of `h` and the copy of
`B` in it (`TopComb.MapHomotopyGroup`). They are groups for `q ≥ 2`, abelian for `q ≥ 3`, and there
is an exact sequence

`… → π_q(B, b) → π_q(Y, h b) → π_q(h, b) → π_{q-1}(B, b) → π_{q-1}(Y, h b)`,

see T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.2, p. 105.

As in `TauCeti.RelHomotopyGroup`, a set `N` with `n` elements indexes the coordinates, so
`TopComb.MapHomotopyGroup N h b` is `π_{n+1}(h, b)`, and `Option N` has `n + 1` elements.
-/

@[expose] public section

noncomputable section

open Set TauCeti

universe u v w

namespace TopComb

variable {B : Type u} {Y : Type v} [TopologicalSpace B] [TopologicalSpace Y] (N : Type w)
  (h : C(B, Y)) (b : B)

/-- The mapping cylinder of `h : B → Y` together with the copy of `B` in it, with the base point
which corresponds to `b`. -/
def cylinderPair : BasedTopPair.{max u v} :=
  ⟨TopPair.ofSubset (X := TopCat.of (MappingCylinder h)) (range (MappingCylinder.incl h)),
    ⟨MappingCylinder.incl h b, mem_range_self b⟩⟩

/-- **The homotopy set `π_{n+1}(h, b)` of a map** `h : B → Y` (T. tom Dieck, *Transformation
Groups*, II.2, p. 105), where `N` has `n` elements. -/
def MapHomotopyGroup : Type _ := RelHomotopyGroup N (cylinderPair h b)

namespace MapHomotopyGroup

instance : Inhabited (MapHomotopyGroup N h b) :=
  inferInstanceAs (Inhabited (RelHomotopyGroup N (cylinderPair h b)))

/-- `π_q(h, b)` is a group for `q ≥ 2`. -/
instance [DecidableEq N] [Nonempty N] : Group (MapHomotopyGroup N h b) :=
  inferInstanceAs (Group (RelHomotopyGroup N (cylinderPair h b)))

/-- `π_q(h, b)` is an abelian group for `q ≥ 3`. -/
instance [DecidableEq N] [Nontrivial N] : CommGroup (MapHomotopyGroup N h b) :=
  inferInstanceAs (CommGroup (RelHomotopyGroup N (cylinderPair h b)))

variable {N h b}

/-- The neutral element of `π_q(h, b)` is the distinguished point. -/
theorem one_eq_default [DecidableEq N] [Nonempty N] : (1 : MapHomotopyGroup N h b) = default :=
  RelHomotopyGroup.one_eq_default

/-- The map of `B` onto its copy in the mapping cylinder. -/
def sourceCopy (h : C(B, Y)) : C(B, range (MappingCylinder.incl h)) :=
  ⟨MappingCylinder.inclHomeomorph h, (MappingCylinder.inclHomeomorph h).continuous⟩

/-- The inverse of `TopComb.MapHomotopyGroup.sourceCopy`. -/
def sourceCopyInv (h : C(B, Y)) : C(range (MappingCylinder.incl h), B) :=
  ⟨(MappingCylinder.inclHomeomorph h).symm, (MappingCylinder.inclHomeomorph h).symm.continuous⟩

theorem sourceCopy_apply (x : B) :
    sourceCopy h x = ⟨MappingCylinder.incl h x, mem_range_self x⟩ :=
  Subtype.ext (MappingCylinder.inclHomeomorph_apply_coe x)

theorem sourceCopyInv_comp_sourceCopy :
    (sourceCopyInv h).comp (sourceCopy h) = ContinuousMap.id B :=
  ContinuousMap.ext fun x ↦ (MappingCylinder.inclHomeomorph h).symm_apply_apply x

theorem sourceCopy_comp_sourceCopyInv :
    (sourceCopy h).comp (sourceCopyInv h) = ContinuousMap.id _ :=
  ContinuousMap.ext fun x ↦ (MappingCylinder.inclHomeomorph h).apply_symm_apply x

theorem sourceCopyInv_apply (x : B) :
    sourceCopyInv h ⟨MappingCylinder.incl h x, mem_range_self x⟩ = x := by
  rw [← sourceCopy_apply]
  exact DFunLike.congr_fun sourceCopyInv_comp_sourceCopy x

theorem proj_incl (x : B) : MappingCylinder.proj h (MappingCylinder.incl h x) = h x := by
  rw [MappingCylinder.incl_apply, MappingCylinder.proj_mkCyl]

/-- The map from the homotopy groups of `B` to those of its copy in the mapping cylinder. -/
def sourceMap : HomotopyGroup N B b →
    HomotopyGroup N (cylinderPair h b).pair.snd (cylinderPair h b).basepoint :=
  HomotopyGroup.map (Y := range (MappingCylinder.incl h)) (sourceCopy h) (sourceCopy_apply b)

theorem bijective_sourceMap : Function.Bijective (sourceMap (N := N) (h := h) (b := b)) :=
  Function.bijective_iff_has_inverse.2
    ⟨HomotopyGroup.map (X := range (MappingCylinder.incl h)) (sourceCopyInv h)
      (sourceCopyInv_apply b),
      HomotopyGroup.map_map_of_comp_eq_id _ _ _ _ sourceCopyInv_comp_sourceCopy,
      HomotopyGroup.map_map_of_comp_eq_id (X := range (MappingCylinder.incl h)) _ _ _ _
        sourceCopy_comp_sourceCopyInv⟩

/-- The map from the homotopy groups of the mapping cylinder to those of `Y`. -/
def targetMap : HomotopyGroup N (cylinderPair h b).pair.fst
    ((cylinderPair h b).pair.map (cylinderPair h b).basepoint) → HomotopyGroup N Y (h b) :=
  HomotopyGroup.map (X := MappingCylinder h) (x := MappingCylinder.incl h b)
    (MappingCylinder.proj h) (proj_incl b)

theorem bijective_targetMap [Finite N] :
    Function.Bijective (targetMap (N := N) (h := h) (b := b)) :=
  (HomotopyGroup.bijective_map_congr (X := MappingCylinder h) (x := MappingCylinder.incl h b)
    (MappingCylinder.homotopyEquiv_toFun (f := h)) rfl
    (proj_incl b)).1
    ((MappingCylinder.homotopyEquiv h).isWeakHomotopyEquivalence.map_bijective N
      (MappingCylinder.incl h b))

/-- On homotopy groups `h` is the composition of the inclusion of `B` in the mapping cylinder and
the projection to `Y`. -/
theorem targetMap_map_sourceMap (a : HomotopyGroup N B b) :
    targetMap (HomotopyGroup.map (cylinderPair h b).pair.map.hom rfl (sourceMap a)) =
      HomotopyGroup.map h rfl a := by
  induction a using Quotient.inductionOn with | h γ => ?_
  refine congrArg (Quotient.mk (GenLoop.Homotopic.setoid N (h b))) (GenLoop.ext _ _ fun t ↦ ?_)
  refine Eq.trans ?_ ((proj_incl (γ t)).trans (GenLoop.map_apply h rfl γ t).symm)
  refine (GenLoop.map_apply (X := MappingCylinder h) (MappingCylinder.proj h) (proj_incl b) _
    t).trans (congrArg (MappingCylinder.proj h) ?_)
  refine (GenLoop.map_apply (X := range (MappingCylinder.incl h)) _ _ _ t).trans ?_
  refine (congrArg (Subtype.val : range (MappingCylinder.incl h) → MappingCylinder h)
    (GenLoop.map_apply (sourceCopy h) (sourceCopy_apply b) γ t)).trans ?_
  exact congrArg Subtype.val (sourceCopy_apply (γ t))

/-- The map `π_{n+1}(Y, h b) → π_{n+1}(h, b)`. -/
def ofTarget [Finite N] (a : HomotopyGroup (Option N) Y (h b)) : MapHomotopyGroup N h b :=
  RelHomotopyGroup.ofHomotopyGroup ((Equiv.ofBijective _ bijective_targetMap).symm a)

/-- The map `π_{n+1}(h, b) → π_n(B, b)`. -/
def toSource (a : MapHomotopyGroup N h b) : HomotopyGroup N B b :=
  (Equiv.ofBijective _ bijective_sourceMap).symm (RelHomotopyGroup.boundary a)

theorem ofTarget_targetMap [Finite N] (a : HomotopyGroup (Option N) (cylinderPair h b).pair.fst
    ((cylinderPair h b).pair.map (cylinderPair h b).basepoint)) :
    ofTarget (targetMap a) = (RelHomotopyGroup.ofHomotopyGroup a : MapHomotopyGroup N h b) :=
  congrArg RelHomotopyGroup.ofHomotopyGroup
    ((Equiv.ofBijective _ bijective_targetMap).symm_apply_apply a)

@[simp]
theorem sourceMap_toSource (a : MapHomotopyGroup N h b) :
    sourceMap (toSource a) = RelHomotopyGroup.boundary a :=
  (Equiv.ofBijective _ bijective_sourceMap).apply_symm_apply _

theorem sourceMap_const : sourceMap (⟦GenLoop.const⟧ : HomotopyGroup N B b) =
    (⟦GenLoop.const⟧ : HomotopyGroup N (cylinderPair h b).pair.snd (cylinderPair h b).basepoint) :=
  congrArg (Quotient.mk (GenLoop.Homotopic.setoid N (cylinderPair h b).basepoint))
    (GenLoop.ext _ _ fun t ↦ (GenLoop.map_apply (sourceCopy h) (sourceCopy_apply b) _ t).trans
      (sourceCopy_apply b))

theorem targetMap_const : targetMap (⟦GenLoop.const⟧ : HomotopyGroup N (cylinderPair h b).pair.fst
    ((cylinderPair h b).pair.map (cylinderPair h b).basepoint)) =
      (⟦GenLoop.const⟧ : HomotopyGroup N Y (h b)) :=
  congrArg (Quotient.mk (GenLoop.Homotopic.setoid N (h b)))
    (GenLoop.ext _ _ fun t ↦ (GenLoop.map_apply (X := MappingCylinder h) (MappingCylinder.proj h)
      (proj_incl b) _ t).trans (proj_incl b))

/-- **Exactness at `π_{n+1}(Y, h b)`**: an element comes from `π_{n+1}(B, b)` if and only if it
becomes trivial in `π_{n+1}(h, b)`. -/
theorem mem_range_map_iff [Finite N] {a : HomotopyGroup (Option N) Y (h b)} :
    a ∈ range (HomotopyGroup.map (x := b) h rfl) ↔
      ofTarget a = (default : MapHomotopyGroup N h b) := by
  obtain ⟨z, rfl⟩ := bijective_targetMap.surjective a
  rw [ofTarget_targetMap]
  refine Iff.trans ?_ RelHomotopyGroup.mem_range_homotopyGroupMap_iff
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨sourceMap c, bijective_targetMap.injective ((targetMap_map_sourceMap c).trans hc)⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨d, rfl⟩ := bijective_sourceMap.surjective c
    exact ⟨d, (targetMap_map_sourceMap d).symm⟩

/-- **Exactness at `π_{n+1}(h, b)`**: an element comes from `π_{n+1}(Y, h b)` if and only if its
image in `π_n(B, b)` is trivial. -/
theorem mem_range_ofTarget_iff [Finite N] {a : MapHomotopyGroup N h b} :
    a ∈ range (ofTarget (N := N) (h := h) (b := b)) ↔ toSource a = ⟦GenLoop.const⟧ := by
  refine Iff.trans ?_ ((RelHomotopyGroup.mem_range_ofHomotopyGroup_iff
    (X := cylinderPair h b) (a := a)).trans ?_)
  · constructor
    · rintro ⟨c, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨targetMap c, ofTarget_targetMap c⟩
  · exact (Iff.of_eq (congrArg₂ Eq (sourceMap_toSource a) sourceMap_const)).symm.trans
      bijective_sourceMap.injective.eq_iff

/-- **Exactness at `π_n(B, b)`**: an element comes from `π_{n+1}(h, b)` if and only if its image
in `π_n(Y, h b)` is trivial. -/
theorem mem_range_toSource_iff [Finite N] {a : HomotopyGroup N B b} :
    a ∈ range (toSource (N := N) (h := h) (b := b)) ↔
      HomotopyGroup.map h rfl a = (⟦GenLoop.const⟧ : HomotopyGroup N Y (h b)) := by
  have h1 : a ∈ range (toSource (N := N) (h := h) (b := b)) ↔
      sourceMap a ∈ range (RelHomotopyGroup.boundary (N := N) (X := cylinderPair h b)) := by
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, (sourceMap_toSource c).symm⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, bijective_sourceMap.injective ((sourceMap_toSource c).trans hc)⟩
  refine h1.trans (RelHomotopyGroup.mem_range_boundary_iff.trans
    (bijective_targetMap.injective.eq_iff.symm.trans ?_))
  exact Iff.of_eq (congrArg₂ Eq (targetMap_map_sourceMap a) targetMap_const)

variable [DecidableEq N] [Nonempty N]

theorem sourceMap_mul (a a' : HomotopyGroup N B b) :
    sourceMap (h := h) (a * a') = sourceMap a * sourceMap a' :=
  HomotopyGroup.map_mul (Y := range (MappingCylinder.incl h)) (sourceCopy h) (sourceCopy_apply b)
    a a'

omit [DecidableEq N] in
theorem targetMap_mul {M : Type w} [DecidableEq M] [Nonempty M]
    (a a' : HomotopyGroup M (cylinderPair h b).pair.fst
      ((cylinderPair h b).pair.map (cylinderPair h b).basepoint)) :
    targetMap (a * a') = targetMap a * targetMap a' :=
  HomotopyGroup.map_mul (X := MappingCylinder h) (x := MappingCylinder.incl h b)
    (MappingCylinder.proj h) (proj_incl b) a a'

/-- `π_q(Y, h b) → π_q(h, b)` is a homomorphism for `q ≥ 2`. -/
def ofTargetHom [Finite N] : HomotopyGroup (Option N) Y (h b) →* MapHomotopyGroup N h b :=
  MonoidHom.mk' ofTarget fun a a' ↦ by
    obtain ⟨z, rfl⟩ := bijective_targetMap.surjective a
    obtain ⟨z', rfl⟩ := bijective_targetMap.surjective a'
    rw [← targetMap_mul, ofTarget_targetMap, ofTarget_targetMap, ofTarget_targetMap]
    exact RelHomotopyGroup.ofHomotopyGroup_mul z z'

@[simp]
theorem ofTargetHom_apply [Finite N] (a : HomotopyGroup (Option N) Y (h b)) :
    ofTargetHom a = (ofTarget a : MapHomotopyGroup N h b) := rfl

/-- `π_q(h, b) → π_{q-1}(B, b)` is a homomorphism for `q ≥ 2`. -/
def toSourceHom : MapHomotopyGroup N h b →* HomotopyGroup N B b :=
  MonoidHom.mk' toSource fun a a' ↦ by
    refine (bijective_sourceMap (h := h) (b := b)).injective ?_
    rw [sourceMap_mul (h := h) (b := b), sourceMap_toSource, sourceMap_toSource,
      sourceMap_toSource]
    exact RelHomotopyGroup.boundary_mul a a'

@[simp]
theorem toSourceHom_apply (a : MapHomotopyGroup N h b) : toSourceHom a = toSource a := rfl

end MapHomotopyGroup

end TopComb
