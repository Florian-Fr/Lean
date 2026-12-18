module

public import TopComb.Cech.MappingCylinderOrbits

/-!
# The mapping cylinder of an orbit map

Bredon, *Introduction to Compact Transformation Groups*, Section III.10 (p. 160): for a group `G`
acting on `X`, let `π : X → X* = X/G` be the orbit map and `M_π` its mapping cylinder
(`TopComb.Cech.OrbitCyl`), the cylinder `[0, 1] × X` glued to `X*` along `(1, x) ↦ π x`, with `X`
as the face `{0} × X` (`TopComb.Cech.orbitCylBottom`). The book regards the fixed set `X^G` as a
subspace of `X*` and lets `F` be `X^G × [0, 1]` embedded in `M_π` as the mapping cylinder of the
restriction of `π` to `X^G` (`TopComb.Cech.orbitCylFixed`); `X' = X ∪ F`
(`TopComb.Cech.orbitCylAug`). For `S ⊆ X` the part of `M_π` over `S` is the mapping cylinder of
`π` restricted to `S` (`TopComb.Cech.orbitCylOver`); for an invariant `S` it is the preimage of
`π(S)` under the projection `M_π → X*` (`TopComb.Cech.orbitCylOver_eq_preimage`), so it is
closed when `S` is closed and `X` is Hausdorff.

* `TopComb.MappingCylinder.isClosedEmbedding_mkCyl_comp`: a closed subset `C` of the cylinder on
  whose top face the gluing map `f` is injective and saturated embeds into `M_f` as a closed
  subspace, for a quotient map `f`; `TopComb.MappingCylinder.isClosedMap_proj`: the projection
  `M_f → Y` is closed when `f` is.
* `TopComb.Cech.orbitCylFixedHomeomorph`: `F ≅ [0, 1] × X^G`, and
  `TopComb.Cech.orbitCylAugHomeomorph`: `X'` is homeomorphic to the subspace
  `{0} × X ∪ [0, 1] × X^G` of `[0, 1] × X`, which deformation retracts onto `{0} × X`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction unitInterval TauCeti TauCeti.MappingCylinder Pointwise

universe u

namespace TopComb

namespace MappingCylinder

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}

/-- **The cylinder part of an image in the mapping cylinder**: for `C ⊆ [0, 1] × X` such that
`f⁻¹(f x) = {x}` whenever `(1, x) ∈ C`, the preimage of `mkCyl(C)` in the cylinder is `C`. -/
theorem mkCyl_preimage_image {C : Set (I × X)}
    (htop : ∀ x, ((1 : I), x) ∈ C → ∀ x', f x' = f x → x' = x) :
    mkCyl f ⁻¹' (mkCyl f '' C) = C := by
  ext ⟨t, x⟩
  refine ⟨?_, fun h => ⟨_, h, rfl⟩⟩
  rintro ⟨⟨s, y⟩, hy, he⟩
  rcases mkCyl_eq_mkCyl_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hfe⟩
  · exact hy
  · rwa [htop y hy x hfe.symm]

/-- **The base part of an image in the mapping cylinder**: the preimage of `mkCyl(C)` in the base
is the image under `f` of the top face of `C`. -/
theorem mkBase_preimage_image (C : Set (I × X)) :
    mkBase f ⁻¹' (mkCyl f '' C) = f '' {x | ((1 : I), x) ∈ C} := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨s, x⟩, hx, he⟩
    obtain ⟨rfl, rfl⟩ := mkCyl_eq_mkBase_iff.1 he
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, mkCyl_one x⟩

/-- **Closed parts of the cylinder are closed in the mapping cylinder**: for a quotient map `f` and
a closed `C ⊆ [0, 1] × X` such that `f⁻¹(f x) = {x}` whenever `(1, x) ∈ C`, the image of `C` in
`M_f` is closed. -/
theorem isClosed_mkCyl_image (hf : IsQuotientMap f) {C : Set (I × X)} (hC : IsClosed C)
    (htop : ∀ x, ((1 : I), x) ∈ C → ∀ x', f x' = f x → x' = x) :
    IsClosed (mkCyl f '' C) := by
  refine isClosed_of_preimages ?_ ?_
  · rwa [mkCyl_preimage_image htop]
  · rw [mkBase_preimage_image, ← hf.isClosed_preimage]
    have : f ⁻¹' (f '' {x | ((1 : I), x) ∈ C}) = {x | ((1 : I), x) ∈ C} := by
      refine Subset.antisymm (fun x' ⟨x, hx, he⟩ => ?_) (subset_preimage_image _ _)
      rw [htop x hx x' he.symm]
      exact hx
    rw [this]
    exact hC.preimage (continuous_const.prodMk continuous_id)

/-- **Closed embeddings into the cylinder give closed embeddings into the mapping cylinder**: for
a quotient map `f` and a closed embedding `e : Z → [0, 1] × X` such that `f⁻¹(f x) = {x}` whenever
`(1, x)` is in the range of `e`, the composite `Z → M_f` is a closed embedding. -/
theorem isClosedEmbedding_mkCyl_comp {Z : Type*} [TopologicalSpace Z] (hf : IsQuotientMap f)
    {e : Z → I × X} (he : IsClosedEmbedding e)
    (htop : ∀ z, (e z).1 = 1 → ∀ x', f x' = f (e z).2 → x' = (e z).2) :
    IsClosedEmbedding (mkCyl f ∘ e) := by
  have htop' : ∀ D ⊆ range e, ∀ x, ((1 : I), x) ∈ D → ∀ x', f x' = f x → x' = x := by
    intro D hD x hx x' hx'
    obtain ⟨z, hz⟩ := hD hx
    have h := htop z (by rw [hz]) x' (by rw [hz]; exact hx')
    rwa [hz] at h
  refine .of_continuous_injective_isClosedMap ((mkCyl f).continuous.comp he.continuous) ?_ ?_
  · intro z z' h
    refine he.injective ?_
    obtain ⟨⟨s, x⟩, hs⟩ : ∃ p, e z = p := ⟨_, rfl⟩
    obtain ⟨⟨s', x'⟩, hs'⟩ : ∃ p, e z' = p := ⟨_, rfl⟩
    have h' : mkCyl f (s, x) = mkCyl f (s', x') := by
      rw [← hs, ← hs']
      exact h
    rw [hs, hs']
    rcases mkCyl_eq_mkCyl_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hfe⟩
    · rfl
    · rw [htop' (range e) subset_rfl x ⟨z, hs⟩ x' hfe.symm]
  · intro D hD
    rw [image_comp]
    exact isClosed_mkCyl_image hf (he.isClosedMap _ hD)
      (htop' _ (image_subset_range _ _))

/-- **The projection of a mapping cylinder is closed** when `f` is: the image of a closed set is
the union of the image under `f` of its projection to `X`, closed since `[0, 1]` is compact, and
of its trace on the base. -/
theorem isClosedMap_proj (hf : IsClosedMap f) : IsClosedMap (proj f) := by
  intro C hC
  have e : proj f '' C = f '' (Prod.snd '' (mkCyl f ⁻¹' C)) ∪ mkBase f ⁻¹' C := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨m, hm, rfl⟩
      induction m using ind with
      | cyl q => exact Or.inl ⟨q.2, ⟨q, hm, rfl⟩, (proj_mkCyl q).symm⟩
      | base z =>
        right
        rw [mem_preimage, proj_mkBase]
        exact hm
    · rintro (⟨x, ⟨q, hq, rfl⟩, rfl⟩ | hy)
      · exact ⟨_, hq, proj_mkCyl q⟩
      · exact ⟨_, hy, proj_mkBase y⟩
  rw [e]
  exact (hf _ (isClosedMap_snd_of_compactSpace _ (hC.preimage (mkCyl f).continuous))).union
    (hC.preimage (mkBase f).continuous)

end MappingCylinder

namespace Cech

open TopComb.MappingCylinder

section Spaces

variable (G : Type*) [Group G] (X : Type u) [TopologicalSpace X] [MulAction G X]

/-- **The orbit map** `π : X → X/G`. -/
def orbitMk : C(X, orbitRel.Quotient G X) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

/-- **The mapping cylinder `M_π` of the orbit map** (Bredon, p. 160). -/
abbrev OrbitCyl : Type u :=
  MappingCylinder (orbitMk G X)

/-- **The part of `M_π` over `S ⊆ X`**: the mapping cylinder of the restriction of `π` to `S`,
the image of `[0, 1] × S`. -/
def orbitCylOver (S : Set X) : Set (OrbitCyl G X) :=
  mkCyl (orbitMk G X) '' (univ ×ˢ S)

/-- **The set `F`** (Bredon, p. 160): `X^G × [0, 1]` embedded in `M_π` as the mapping cylinder of
the restriction of `π` to `X^G`. -/
def orbitCylFixed : Set (OrbitCyl G X) :=
  orbitCylOver G X (fixedPoints G X)

/-- **The face `X = {0} × X` of `M_π`.** -/
def orbitCylBottom : Set (OrbitCyl G X) :=
  range (incl (orbitMk G X))

/-- **The set `X' = X ∪ F`** of `M_π` (Bredon, p. 160). -/
def orbitCylAug : Set (OrbitCyl G X) :=
  orbitCylBottom G X ∪ orbitCylFixed G X

variable {G X}

@[simp]
theorem orbitMk_apply (x : X) : orbitMk G X x = Quotient.mk _ x :=
  rfl

theorem isQuotientMap_orbitMk : IsQuotientMap (orbitMk G X) :=
  isQuotientMap_quotient_mk'

/-- Points with the same orbit as a point of an invariant set lie in the set. -/
theorem mem_of_orbitMk_eq {S : Set X} (hS : ∀ g : G, g • S ⊆ S) {x x' : X}
    (h : orbitMk G X x' = orbitMk G X x) (hx : x ∈ S) : x' ∈ S := by
  obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact h))
  exact hS g (smul_mem_smul_set hx)

/-- The orbit of a fixed point is the point itself. -/
theorem eq_of_orbitMk_eq_of_mem_fixedPoints {x x' : X} (hx : x ∈ fixedPoints G X)
    (h : orbitMk G X x' = orbitMk G X x) : x' = x := by
  obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact h))
  exact hx g

omit [TopologicalSpace X] in
/-- The fixed point set is invariant. -/
theorem smul_fixedPoints_subset (g : G) : g • fixedPoints G X ⊆ fixedPoints G X := by
  rintro y ⟨x, hx, hy⟩
  obtain rfl : x = y := (hx g).symm.trans hy
  exact hx

/-- An invariant set is the preimage of its image under `π`. -/
theorem orbitMk_preimage_image {S : Set X} (hS : ∀ g : G, g • S ⊆ S) :
    orbitMk G X ⁻¹' (orbitMk G X '' S) = S :=
  Subset.antisymm (fun _ ⟨_, hx, he⟩ => mem_of_orbitMk_eq hS he.symm hx)
    (subset_preimage_image _ _)

/-- The image under `π` of a closed invariant set is closed. -/
theorem isClosed_orbitMk_image {S : Set X} (hS : ∀ g : G, g • S ⊆ S) (hSc : IsClosed S) :
    IsClosed (orbitMk G X '' S) := by
  rw [← isQuotientMap_orbitMk.isClosed_preimage, orbitMk_preimage_image hS]
  exact hSc

theorem mkCyl_mem_orbitCylOver {S : Set X} (hS : ∀ g : G, g • S ⊆ S) {t : I} {x : X} :
    mkCyl (orbitMk G X) (t, x) ∈ orbitCylOver G X S ↔ x ∈ S := by
  refine ⟨?_, fun hx => ⟨_, ⟨mem_univ t, hx⟩, rfl⟩⟩
  rintro ⟨⟨s, y⟩, ⟨-, hy⟩, he⟩
  rcases mkCyl_eq_mkCyl_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hfe⟩
  · exact hy
  · exact mem_of_orbitMk_eq hS hfe.symm hy

theorem mkBase_mem_orbitCylOver {S : Set X} {y : orbitRel.Quotient G X} :
    mkBase (orbitMk G X) y ∈ orbitCylOver G X S ↔ y ∈ orbitMk G X '' S := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨s, x⟩, ⟨-, hx⟩, he⟩
    obtain ⟨-, rfl⟩ := mkCyl_eq_mkBase_iff.1 he
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨mem_univ _, hx⟩, mkCyl_one x⟩

/-- **The part of `M_π` over an invariant set `S` is the preimage of `π(S)`** under the projection
`M_π → X*`. -/
theorem orbitCylOver_eq_preimage {S : Set X} (hS : ∀ g : G, g • S ⊆ S) :
    orbitCylOver G X S = proj (orbitMk G X) ⁻¹' (orbitMk G X '' S) := by
  ext m
  induction m using ind with
  | cyl q =>
    obtain ⟨t, x⟩ := q
    rw [mkCyl_mem_orbitCylOver hS, mem_preimage, proj_mkCyl, ← mem_preimage,
      orbitMk_preimage_image hS]
  | base y => rw [mkBase_mem_orbitCylOver, mem_preimage, proj_mkBase]

theorem orbitCylOver_union (S S' : Set X) :
    orbitCylOver G X (S ∪ S') = orbitCylOver G X S ∪ orbitCylOver G X S' := by
  rw [orbitCylOver, orbitCylOver, orbitCylOver, prod_union, image_union]

@[simp]
theorem orbitCylOver_empty : orbitCylOver G X ∅ = ∅ := by
  rw [orbitCylOver, prod_empty, image_empty]

theorem orbitCylOver_mono {S S' : Set X} (h : S ⊆ S') : orbitCylOver G X S ⊆ orbitCylOver G X S' :=
  image_mono (prod_mono subset_rfl h)

theorem orbitCylFixed_subset_orbitCylAug : orbitCylFixed G X ⊆ orbitCylAug G X :=
  subset_union_right

theorem orbitCylBottom_subset_orbitCylAug : orbitCylBottom G X ⊆ orbitCylAug G X :=
  subset_union_left

theorem incl_mem_orbitCylAug (x : X) : incl (orbitMk G X) x ∈ orbitCylAug G X :=
  orbitCylBottom_subset_orbitCylAug (mem_range_self x)

/-- **The face `X` meets the part over an invariant `S` in `S`.** -/
theorem incl_mem_orbitCylOver {S : Set X} (hS : ∀ g : G, g • S ⊆ S) {x : X} :
    incl (orbitMk G X) x ∈ orbitCylOver G X S ↔ x ∈ S := by
  rw [incl_apply, mkCyl_mem_orbitCylOver hS]

theorem proj_comp_incl_orbitMk : ⇑(proj (orbitMk G X)) ∘ ⇑(incl (orbitMk G X)) = orbitMk G X :=
  funext fun x => by rw [Function.comp_apply, incl_apply, proj_mkCyl]

/-- **The sub-cylinder `{0} × X ∪ [0, 1] × X^G`** of `[0, 1] × X`, homeomorphic to `X'`. -/
def augCyl (G : Type*) [Group G] (X : Type u) [MulAction G X] : Set (I × X) :=
  {p | p.1 = 0} ∪ univ ×ˢ fixedPoints G X

omit [TopologicalSpace X] in
theorem mem_augCyl_mul {p : I × X} (hp : p ∈ augCyl G X) (s : I) :
    ((⟨s.1 * p.1.1, mul_mem s.2 p.1.2⟩ : I), p.2) ∈ augCyl G X := by
  rcases hp with hp | ⟨-, hp⟩
  · left
    have h0 : p.1.1 = 0 := congrArg Subtype.val (show p.1 = 0 from hp)
    exact Subtype.ext (show s.1 * p.1.1 = 0 by rw [h0, mul_zero])
  · exact Or.inr ⟨mem_univ _, hp⟩

theorem mkCyl_image_augCyl : mkCyl (orbitMk G X) '' augCyl G X = orbitCylAug G X := by
  rw [augCyl, image_union]
  refine congrArg (fun s : Set (OrbitCyl G X) => s ∪ _) ?_
  ext m
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨t, x⟩, ht, rfl⟩
    exact ⟨x, by rw [incl_apply, show t = 0 from ht]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(0, x), rfl, (incl_apply x).symm⟩

/-- **The part of `M_π` over a closed invariant set is closed.** -/
theorem isClosed_orbitCylOver {S : Set X} (hS : ∀ g : G, g • S ⊆ S) (hSc : IsClosed S) :
    IsClosed (orbitCylOver G X S) := by
  rw [orbitCylOver_eq_preimage hS]
  exact (isClosed_orbitMk_image hS hSc).preimage (proj _).continuous

/-- **The face `X` is closed in `M_π`.** -/
theorem isClosed_orbitCylBottom : IsClosed (orbitCylBottom G X) :=
  isClosed_range_incl

theorem range_fixedCyl :
    range (fun p : I × fixedPoints G X => mkCyl (orbitMk G X) (p.1, p.2.1)) =
      orbitCylFixed G X := by
  ext m
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨t, x⟩, rfl⟩
    exact ⟨(t, x.1), ⟨mem_univ _, x.2⟩, rfl⟩
  · rintro ⟨⟨t, x⟩, ⟨-, hx⟩, rfl⟩
    exact ⟨(t, ⟨x, hx⟩), rfl⟩

theorem range_augCyl :
    range (fun p : augCyl G X => mkCyl (orbitMk G X) p.1) = orbitCylAug G X := by
  rw [← mkCyl_image_augCyl, ← image_univ, ← image_image (mkCyl (orbitMk G X)) Subtype.val univ,
    image_univ, Subtype.range_coe]

variable [ContinuousConstSMul G X] [T2Space X]

theorem isClosed_augCyl : IsClosed (augCyl G X) :=
  (isClosed_eq continuous_fst continuous_const).union
    (isClosed_univ.prod isClosed_fixedPoints_of_continuousConstSMul)

/-- **`F` is closed in `M_π`.** -/
theorem isClosed_orbitCylFixed : IsClosed (orbitCylFixed G X) :=
  isClosed_orbitCylOver smul_fixedPoints_subset isClosed_fixedPoints_of_continuousConstSMul

/-- **`X'` is closed in `M_π`.** -/
theorem isClosed_orbitCylAug : IsClosed (orbitCylAug G X) :=
  isClosed_orbitCylBottom.union isClosed_orbitCylFixed

/-- The map `(t, x) ↦ [t, x]` from `[0, 1] × X^G` to `M_π` is a closed embedding. -/
theorem isClosedEmbedding_fixedCyl :
    IsClosedEmbedding fun p : I × fixedPoints G X => mkCyl (orbitMk G X) (p.1, p.2.1) := by
  refine isClosedEmbedding_mkCyl_comp (e := fun p : I × fixedPoints G X => (p.1, p.2.1))
    isQuotientMap_orbitMk ?_ fun p _ x' h => eq_of_orbitMk_eq_of_mem_fixedPoints p.2.2 h
  exact IsClosedEmbedding.id.prodMap
    isClosed_fixedPoints_of_continuousConstSMul.isClosedEmbedding_subtypeVal

/-- **`F ≅ [0, 1] × X^G`** (Bredon, p. 160): the map `(t, x) ↦ [t, x]` is a homeomorphism of
`[0, 1] × X^G` onto `F`. -/
def orbitCylFixedHomeomorph : I × fixedPoints G X ≃ₜ orbitCylFixed G X :=
  isClosedEmbedding_fixedCyl.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr range_fixedCyl)

@[simp]
theorem coe_orbitCylFixedHomeomorph (p : I × fixedPoints G X) :
    (orbitCylFixedHomeomorph p : OrbitCyl G X) = mkCyl (orbitMk G X) (p.1, p.2.1) :=
  rfl

/-- The map `(t, x) ↦ [t, x]` from `{0} × X ∪ [0, 1] × X^G` to `M_π` is a closed embedding. -/
theorem isClosedEmbedding_augCyl :
    IsClosedEmbedding fun p : augCyl G X => mkCyl (orbitMk G X) p.1 := by
  refine isClosedEmbedding_mkCyl_comp (e := Subtype.val) isQuotientMap_orbitMk
    isClosed_augCyl.isClosedEmbedding_subtypeVal fun p hp x' h => ?_
  rcases p.2 with h0 | ⟨-, hfix⟩
  · exact absurd (hp.symm.trans h0) one_ne_zero
  · exact eq_of_orbitMk_eq_of_mem_fixedPoints hfix h

/-- **`X'` is homeomorphic to `{0} × X ∪ [0, 1] × X^G ⊆ [0, 1] × X`**, by `(t, x) ↦ [t, x]`. -/
def orbitCylAugHomeomorph : augCyl G X ≃ₜ orbitCylAug G X :=
  isClosedEmbedding_augCyl.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr range_augCyl)

@[simp]
theorem coe_orbitCylAugHomeomorph (p : augCyl G X) :
    (orbitCylAugHomeomorph p : OrbitCyl G X) = mkCyl (orbitMk G X) p.1 :=
  rfl

end Spaces

end Cech

end TopComb
