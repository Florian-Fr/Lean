module

public import TopComb.EquivariantHomotopy.StableSplitting.ConeModel
public import TopComb.EquivariantHomotopy.StableSplitting.WeylSplitting
public import TopComb.TransformationGroups.SigmaSpaceAdjunction

/-!
# Fixed points of suspensions and mapping cones

Let `f : X → Y` be a pointed `G`-map of Hausdorff spaces, with mapping cone `C(f)`.

* `TopComb.MappingCone.t2Space`: the mapping cone is a Hausdorff space.
* `TopComb.FixedModel.coneModel`: if `X₀` and `Y₀` are models of the fixed point spaces of `X` and
  `Y`, and `f₀ : X₀ → Y₀` is the restriction of `f`, then `C(f₀)` is a model of the fixed point
  space of `C(f)`.
* `TopComb.FixedModel.toFixed`: a model `Y₀` of the fixed points of a subgroup `H` is homeomorphic
  to the space `Y^H`, as a space with an action of `NH/H`.

These statements are used to compare the exact sequences of the theories `ω_nᴳ(X)` and
`ω_nᵂ(EW⁺ ∧ X^H)` of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 153.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint

namespace TopComb

/-! ### The mapping cone of a map of Hausdorff spaces -/

namespace MappingCone

variable {G : Type*} [Group G] {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} (hx₀ : ∀ g : G, g • x₀ = x₀)
  (f : PointedEquivariantMap G X Y x₀ y₀)

/-- Each point of `C(f)` is a point of `Y` or a point `[x, t]` with `x ≠ *` and `0 < t < 1`. -/
theorem cone_or_incl (z : MappingCone hx₀ f) :
    (∃ x t, x ≠ x₀ ∧ t ≠ 0 ∧ t ≠ 1 ∧ cone hx₀ f x t = z) ∨ ∃ y, (incl hx₀ f).1 y = z := by
  rcases AdjunctionSpace.inl_or_inr_compl z with ⟨⟨x, t⟩, h, rfl⟩ | ⟨y, rfl⟩
  · exact .inl ⟨x, t, fun h' ↦ h (.inl h'), fun h' ↦ h (.inr (.inl h')),
      fun h' ↦ h (.inr (.inr h')), rfl⟩
  · exact .inr ⟨y, rfl⟩

/-- A subset of `C(f)` given by a predicate on `X × [0, 1]` and a predicate on `Y` is open if both
predicates define open sets. -/
theorem isOpen_lift {p : X → I → Prop} {q : Y → Prop} (h0 : ∀ x, p x 0 = q y₀)
    (hx : ∀ t, p x₀ t = q y₀) (h1 : ∀ x, p x 1 = q (f.1 x))
    (hp : IsOpen {z : X × I | p z.1 z.2}) (hq : IsOpen {y | q y}) :
    IsOpen {z | lift hx₀ f p q h0 hx h1 z} :=
  AdjunctionSpace.isOpen_iff.2 ⟨hp, hq⟩

/-- Two points of `Y` which are different have disjoint neighbourhoods in `C(f)`. -/
theorem exists_disjoint_incl [T2Space Y] {y y' : Y} (h : y ≠ y') (hy : y ≠ y₀) :
    ∃ O O' : Set (MappingCone hx₀ f), IsOpen O ∧ IsOpen O' ∧ (incl hx₀ f).1 y ∈ O ∧
      (incl hx₀ f).1 y' ∈ O' ∧ Disjoint O O' := by
  obtain ⟨U, U', hU, hU', hyU, hyU', hd⟩ := t2_separation h
  let V := U \ {y₀}
  have hV : IsOpen V := hU.sdiff isClosed_singleton
  have hyV : y ∈ V := ⟨hyU, hy⟩
  have hf : Continuous fun z : X × I ↦ f.1 z.1 := f.1.continuous.comp continuous_fst
  have ht : IsOpen {t : I | (1 / 2 : ℝ) < t} := isOpen_lt continuous_const continuous_subtype_val
  have ht' : IsOpen {t : I | (t : ℝ) < 1 / 2} := isOpen_lt continuous_subtype_val continuous_const
  have h1 : (1 / 2 : ℝ) < ((1 : I) : ℝ) := by norm_num
  have h0 : ¬ (1 / 2 : ℝ) < ((0 : I) : ℝ) := by norm_num
  have h1' : ¬ ((1 : I) : ℝ) < 1 / 2 := by norm_num
  have h0' : ((0 : I) : ℝ) < 1 / 2 := by norm_num
  -- the open set of a neighbourhood which does not contain the base point
  have hB (B : Set Y) (hB : IsOpen B) (hb : y₀ ∉ B) :
      IsOpen {z | lift hx₀ f (fun x t ↦ (1 / 2 : ℝ) < t ∧ f.1 x ∈ B) (· ∈ B)
        (fun x ↦ propext ⟨fun h ↦ absurd h.1 h0, fun h ↦ absurd h hb⟩)
          (fun t ↦ propext ⟨fun h ↦ f.2 ▸ h.2, fun h ↦ absurd h hb⟩)
            (fun x ↦ propext ⟨fun h ↦ h.2, fun h ↦ ⟨h1, h⟩⟩) z} :=
    isOpen_lift hx₀ f _ _ _ ((ht.preimage continuous_snd).inter (hB.preimage hf)) hB
  have hdV : ∀ z, z ∈ V → z ∈ U' → False := fun z hz hz' ↦ disjoint_left.1 hd hz.1 hz'
  by_cases hb : y₀ ∈ U'
  · refine ⟨_, _, hB V hV fun h ↦ h.2 rfl, isOpen_lift hx₀ f
      (p := fun x t ↦ (t : ℝ) < 1 / 2 ∨ f.1 x ∈ U') (q := (· ∈ U'))
        (fun x ↦ propext ⟨fun _ ↦ hb, fun _ ↦ .inl h0'⟩)
          (fun t ↦ propext ⟨fun _ ↦ hb, fun h ↦ .inr (f.2.symm ▸ h)⟩)
            (fun x ↦ propext ⟨fun h ↦ h.resolve_left h1', .inr⟩)
              ((ht'.preimage continuous_snd).union (hU'.preimage hf)) hU', hyV, hyU',
                disjoint_left.2 fun z ↦ ?_⟩
    induction z using MappingCone.induction with
    | hcone x t => exact fun h h' ↦ h'.elim (fun h' ↦ lt_asymm h.1 h') (hdV _ h.2)
    | hincl y => exact hdV y
  · refine ⟨_, _, hB V hV fun h ↦ h.2 rfl, hB U' hU' hb, hyV, hyU', disjoint_left.2 fun z ↦ ?_⟩
    induction z using MappingCone.induction with
    | hcone x t => exact fun h h' ↦ hdV _ h.2 h'.2
    | hincl y => exact hdV y

/-- **The mapping cone of a pointed `G`-map of Hausdorff spaces is a Hausdorff space.** -/
theorem t2Space [T2Space X] [T2Space Y] : T2Space (MappingCone hx₀ f) := by
  have : T2Space (RepSuspension G (TrivialRep G 1) hx₀) := Smash.t2Space _ _
  refine ⟨fun z w hzw ↦ ?_⟩
  by_cases h : (coneCollapse hx₀ f).1 z = (coneCollapse hx₀ f).1 w
  swap
  · exact separated_by_continuous (coneCollapse hx₀ f).1.continuous h
  have hne {x t} (hx : x ≠ x₀) (h0 : t ≠ 0) (h1 : t ≠ 1) :
      (lineCoord G t, x) ∉ wedgeSubMulAction (G := G) onePoint_smul_infty hx₀ := fun h' ↦
    h'.elim (fun h' ↦ (lineCoord_eq_infty_iff.1 h').elim h0 h1) hx
  rcases cone_or_incl hx₀ f z with ⟨x, t, hx, h0, h1, rfl⟩ | ⟨y, rfl⟩
  · rcases cone_or_incl hx₀ f w with ⟨x', t', hx', h0', h1', rfl⟩ | ⟨y', rfl⟩
    · have h2 := (Collapse.mk_eq_mk_iff (hne hx h0 h1)).1 h
      obtain rfl : x = x' := congrArg Prod.snd h2
      rcases (isCollapse_lineCoord (G := G)).eq_of_map_eq t t' (congrArg Prod.fst h2) with
        rfl | ⟨h3, -⟩
      · exact absurd rfl hzw
      · exact absurd (lineCoord_eq_infty_iff.1 ((isCollapse_lineCoord (G := G)).map_eq t h3))
          (not_or.2 ⟨h0, h1⟩)
    · exact absurd (Collapse.mk_eq_pt_iff.1 h) (hne hx h0 h1)
  · rcases cone_or_incl hx₀ f w with ⟨x', t', hx', h0', h1', rfl⟩ | ⟨y', rfl⟩
    · exact absurd (Collapse.mk_eq_pt_iff.1 h.symm) (hne hx' h0' h1')
    · have hy : y ≠ y' := fun h ↦ hzw (congrArg (incl hx₀ f).1 h)
      by_cases h1 : y = y₀
      · obtain ⟨O, O', hO, hO', h2, h3, h4⟩ := exists_disjoint_incl hx₀ f hy.symm
          fun h2 ↦ hy (h1.trans h2.symm)
        exact ⟨O', O, hO', hO, h3, h2, h4.symm⟩
      · exact exists_disjoint_incl hx₀ f hy h1

theorem compactSpace [CompactSpace X] [CompactSpace Y] : CompactSpace (MappingCone hx₀ f) :=
  have : CompactSpace (ConeCylinder X) := inferInstanceAs (CompactSpace (X × I))
  inferInstanceAs (CompactSpace (AdjunctionSpace _ (ConeCylinder.glue f)))

end MappingCone

/-! ### Models of the fixed points -/

namespace FixedModel

variable {G W : Type*} [Group G] [Group W] {N : Subgroup G} {φ : N →* W} {X₀ X Y₀ Y : Type*}
  [TopologicalSpace X₀] [MulAction W X₀] [TopologicalSpace X] [MulAction G X] {x₀' : X₀} {x₀ : X}
  [TopologicalSpace Y₀] [MulAction W Y₀] [TopologicalSpace Y] [MulAction G Y] {y₀' : Y₀} {y₀ : Y}

section Cone

variable (i : FixedModel φ x₀' x₀) (j : FixedModel φ y₀' y₀) (hx₀' : ∀ w : W, w • x₀' = x₀')
  (hx₀ : ∀ g : G, g • x₀ = x₀) (f : PointedEquivariantMap G X Y x₀ y₀)
  (f₀ : PointedEquivariantMap W X₀ Y₀ x₀' y₀') (hf : ∀ x, j.toMap (f₀.1 x) = f.1 (i.toMap x))

include hf in
theorem glue_toMap (a : ConeCylinder.ends x₀') :
    MappingCone.cone hx₀ f (i.toMap (a.1 : X₀ × I).1) (a.1 : X₀ × I).2 =
      (MappingCone.incl hx₀ f).1 (j.toMap (ConeCylinder.glue f₀ a)) := by
  obtain ⟨⟨x, t⟩, h⟩ := a
  by_cases ht : t = 1
  · subst ht
    refine (MappingCone.cone_one hx₀ f (i.toMap x)).trans (congrArg (MappingCone.incl hx₀ f).1 ?_)
    exact (hf x).symm.trans (congrArg j.toMap (ite_eq_left rfl).symm)
  · have h1 : ConeCylinder.glue f₀ ⟨(x, t), h⟩ = y₀' := ite_eq_right ht
    rw [h1, j.map_base]
    rcases h with h | h | h
    · obtain rfl : x = x₀' := h
      exact (congrArg (MappingCone.cone hx₀ f · t) i.map_base).trans (MappingCone.cone_pt hx₀ f t)
    · obtain rfl : t = 0 := h
      exact MappingCone.cone_zero hx₀ f _
    · exact absurd h ht

/-- The map `C(f₀) → C(f)` of mapping cones which is given by models of the fixed points. -/
def coneMap : C(MappingCone hx₀' f₀, MappingCone hx₀ f) :=
  AdjunctionSpace.desc
    ⟨fun p : X₀ × I ↦ MappingCone.cone hx₀ f (i.toMap p.1) p.2, (MappingCone.continuous_cone hx₀
      f).comp ((i.toMap.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    ((MappingCone.incl hx₀ f).1.toContinuousMap.comp j.toMap) (glue_toMap i j hx₀ f f₀ hf)

theorem coneMap_cone (x : X₀) (t : I) : coneMap i j hx₀' hx₀ f f₀ hf
    (MappingCone.cone hx₀' f₀ x t) = MappingCone.cone hx₀ f (i.toMap x) t := rfl

theorem coneMap_incl (y : Y₀) : coneMap i j hx₀' hx₀ f f₀ hf ((MappingCone.incl hx₀' f₀).1 y) =
    (MappingCone.incl hx₀ f).1 (j.toMap y) := rfl

theorem mem_ends_iff (x : X₀) (t : I) :
    ((i.toMap x, t) : ConeCylinder X) ∈ ConeCylinder.ends x₀ ↔
      ((x, t) : ConeCylinder X₀) ∈ ConeCylinder.ends x₀' :=
  or_congr i.eq_base_iff .rfl

theorem injective_coneMap : Function.Injective (coneMap i j hx₀' hx₀ f f₀ hf) := by
  refine AdjunctionSpace.injective_desc _ _ _
    (AdjunctionSpace.inr_injective.comp j.injective) (fun p hp q _ h ↦ ?_) fun p hp y h ↦ ?_
  · have h1 := (AdjunctionSpace.inl_eq_inl_iff fun h ↦ hp ((mem_ends_iff i p.1 p.2).1 h)).1 h
    have h2 : p.2 = q.2 := congrArg (Prod.snd (α := X) (β := I)) h1
    exact Prod.ext (α := X₀) (β := I) (i.injective (congrArg (Prod.fst (α := X) (β := I)) h1)) h2
  · exact AdjunctionSpace.inl_ne_inr (fun h ↦ hp ((mem_ends_iff i p.1 p.2).1 h)) _ h

theorem isClosedMap_coneMap : IsClosedMap (coneMap i j hx₀' hx₀ f f₀ hf) := by
  intro F hF
  let P : Set (X₀ × I) := {p | MappingCone.cone hx₀' f₀ p.1 p.2 ∈ F}
  let Q : Set Y₀ := {y | (MappingCone.incl hx₀' f₀).1 y ∈ F}
  have hP : IsClosed P := hF.preimage (MappingCone.continuous_cone hx₀' f₀)
  have hQ : IsClosed (j.toMap '' Q) := j.isClosedEmbedding.isClosedMap _
    (hF.preimage (MappingCone.incl hx₀' f₀).1.continuous)
  have h1 (y : Y) : (MappingCone.incl hx₀ f).1 y ∈ coneMap i j hx₀' hx₀ f f₀ hf '' F ↔
      y ∈ j.toMap '' Q := by
    refine ⟨?_, fun ⟨y', hy', h⟩ ↦ ⟨_, hy', congrArg (MappingCone.incl hx₀ f).1 h⟩⟩
    rintro ⟨z, hz, h⟩
    rcases MappingCone.cone_or_incl hx₀' f₀ z with ⟨x, t, hx, h0, h1, rfl⟩ | ⟨y', rfl⟩
    · have h2 : ((i.toMap x, t) : ConeCylinder X) ∉ ConeCylinder.ends x₀ := fun h' ↦
        ((mem_ends_iff i x t).1 h').elim hx (Or.rec h0 h1)
      exact absurd h (AdjunctionSpace.inl_ne_inr h2 y)
    · exact ⟨y', hz, AdjunctionSpace.inr_injective h⟩
  have hE : IsClosed (ConeCylinder.ends x₀) := ConeCylinder.isClosed_ends i.isClosed_base
  have h2 : IsClosed (Subtype.val '' (ConeCylinder.glue f ⁻¹' (j.toMap '' Q))) :=
    hE.isClosedEmbedding_subtypeVal.isClosedMap _
      (hQ.preimage (ConeCylinder.continuous_glue i.isClosed_base f))
  refine AdjunctionSpace.isClosed_iff.2 ⟨?_, ?_⟩
  · have h3 : IsClosed ((Prod.map i.toMap id '' P : Set (X × I)) ∪
        (Subtype.val '' (ConeCylinder.glue f ⁻¹' (j.toMap '' Q)) : Set (ConeCylinder X))) :=
      ((i.isClosedEmbedding.prodMap (.id (X := I))).isClosedMap _ hP).union h2
    refine (congrArg (IsClosed (X := X × I)) (Set.ext fun p ↦ ?_)).mpr h3
    constructor
    · intro hp
      by_cases h : p ∈ ConeCylinder.ends x₀
      · refine .inr ⟨⟨p, h⟩, (h1 _).1 ?_, rfl⟩
        exact (MappingCone.cone_eq_of_mem hx₀ f h) ▸ hp
      · obtain ⟨z, hz, h3⟩ := hp
        induction z using MappingCone.induction with
        | hcone x t => exact .inl ⟨(x, t), hz, ((AdjunctionSpace.inl_eq_inl_iff h).1 h3.symm).symm⟩
        | hincl y => exact absurd h3.symm (AdjunctionSpace.inl_ne_inr h _)
    · rintro (⟨q, hq, rfl⟩ | ⟨⟨q, hq'⟩, hq, rfl⟩)
      · exact ⟨_, hq, rfl⟩
      · exact (congrArg (· ∈ coneMap i j hx₀' hx₀ f f₀ hf '' F)
          (MappingCone.cone_eq_of_mem hx₀ f hq')).mpr ((h1 _).2 hq)
  · convert hQ using 1
    exact Set.ext h1

/-- **The mapping cone of a map of models** is a model of the fixed points of the mapping cone. -/
def coneModel : FixedModel φ (MappingCone.base hx₀' f₀) (MappingCone.base hx₀ f) where
  toMap := coneMap i j hx₀' hx₀ f f₀ hf
  map_base := congrArg (MappingCone.incl hx₀ f).1 j.map_base
  isClosedEmbedding := .of_continuous_injective_isClosedMap (ContinuousMap.continuous _)
    (injective_coneMap i j hx₀' hx₀ f f₀ hf) (isClosedMap_coneMap i j hx₀' hx₀ f f₀ hf)
  map_smul k z := by
    induction z using MappingCone.induction with
    | hcone x t => exact congrArg (MappingCone.cone hx₀ f · t) (i.map_smul k x)
    | hincl y => exact congrArg (MappingCone.incl hx₀ f).1 (j.map_smul k y)
  exists_eq z hz := by
    rcases MappingCone.fixed_cases (J := {g | ∃ k : N, φ k = 1 ∧ (k : G) = g})
        (by rintro _ ⟨k, hk, rfl⟩; exact hz k hk) with ⟨x, t, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨x', rfl⟩ := i.exists_eq x fun k hk ↦ hx k ⟨k, hk, rfl⟩
      exact ⟨MappingCone.cone hx₀' f₀ x' t, rfl⟩
    · obtain ⟨y', rfl⟩ := j.exists_eq y fun k hk ↦ hy k ⟨k, hk, rfl⟩
      exact ⟨(MappingCone.incl hx₀' f₀).1 y', rfl⟩
  isClosed_base := by
    have h := (MappingCone.isClosedEmbedding_incl hx₀ f i.isClosed_base).isClosedMap _
      j.isClosed_base
    rwa [image_singleton, (MappingCone.incl hx₀ f).2] at h

end Cone

section Fixed

variable {H : Subgroup G} {Z₀ : Type*} [TopologicalSpace Z₀] [MulAction (NormalizerQuotient H) Z₀]
  {z₀ : Z₀} (i : FixedModel (weylProj H) z₀ y₀) (hy₀ : ∀ g : G, g • y₀ = y₀)

/-- **The homeomorphism of a model onto the fixed point space** `Y^H`, as a pointed map of spaces
with an action of `NH/H`. -/
def toFixed : PointedEquivariantMap (NormalizerQuotient H) Z₀ (MulAction.fixedPoints H Y) z₀
    (fixedBase H hy₀) :=
  ⟨⟨⟨fun y ↦ ⟨i.toMap y, fun k ↦ i.smul_toMap (k := ⟨k, Subgroup.le_normalizer k.2⟩)
      (weylProj_eq_one_iff.2 k.2) y⟩, i.toMap.continuous.subtype_mk _⟩, fun w y ↦ by
    obtain ⟨n, rfl⟩ := weylProj_surjective H w
    exact Subtype.ext (i.map_smul n y)⟩, Subtype.ext i.map_base⟩

theorem isHomeomorph_toFixed : IsHomeomorph (i.toFixed hy₀).1 := by
  have h1 : IsEmbedding (i.toFixed hy₀).1 :=
    .of_comp (i.toFixed hy₀).1.continuous continuous_subtype_val i.isClosedEmbedding.isEmbedding
  refine (isHomeomorph_iff_isEmbedding_surjective).2 ⟨h1, fun y ↦ ?_⟩
  obtain ⟨y', h⟩ := i.exists_eq y.1 fun k hk ↦ y.2 ⟨k, weylProj_eq_one_iff.1 hk⟩
  exact ⟨y', Subtype.ext h⟩

end Fixed

end FixedModel

end TopComb
