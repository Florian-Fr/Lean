module

public import TopComb.TransformationGroups.Pullback
public import TopComb.TransformationGroups.OnePointAction
public import TopComb.TransformationGroups.OrbitTypeSets
public import TopComb.TransformationGroups.OrbitSpace

/-!
# `G`-spaces over a space with an orbit structure

Section V.10 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972). Let `X` be a space with an orbit structure `σ : X → 𝒪_G`. A **`G`-space over `X`** is a
`G`-space `W` with a homeomorphism `W/G ≅ X` carrying the orbit structure of `W` to `σ`
(`TopComb.SpaceOver σ W`; Bredon, p. 249); two of them are **equivalent over `X`** when an
equivalence of `G`-spaces commutes with the projections to `X` (`TopComb.SpaceOver.Equivalent`).

* `TopComb.nonFixed G W`: the complement `W - W^G` of the fixed point set, an invariant subspace.
* `TopComb.SpaceOver.delete`: if `W` is a `G`-space over `X`, then `W - W^G` is a `G`-space over
  `X - F`, `F = σ⁻¹(G/G)`.
* `TopComb.SpaceOver.equivalent_iff_delete`: for compact `G`, two `G`-spaces over `X` are
  equivalent over `X` exactly when their deletions are equivalent over `X - F`. An equivalence
  off the fixed sets extends by the identification of the fixed sets with `F`; it is continuous
  by Lemma II.7.2 (`TopComb.continuous_of_fixedPoints`).
* `TopComb.SpaceOver.exists_delete_equivalent`: for compact `G`, `X` locally compact Hausdorff and
  `F` closed, every `G`-space `Y` over `X - F` is the deletion of a `G`-space over `X`, namely
  the pull-back of `Y⁺` along the map `X → Y⁺/G = (X - F)⁺` collapsing `F` to `∞`.

Together these are Proposition V.10.1 (Bredon, p. 282).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Filter OnePoint

namespace TopComb

/-! ### The fixed point set and orbit types -/

section Fixed

variable {G : Type*} [Group G]

/-- **The orbit type `G/G`**: `OrbitType.mk H = OrbitType.mk G` only for `H = G`. -/
theorem orbitType_mk_eq_top_iff {H : Subgroup G} : OrbitType.mk H = OrbitType.mk ⊤ ↔ H = ⊤ := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 h
  refine eq_top_iff.2 fun g _ => ?_
  have hg : (MulAut.conj a).toMonoidHom g ∈ H.map (MulAut.conj a).toMonoidHom := by
    rw [ha]
    exact Subgroup.mem_top _
  obtain ⟨g', hg', he⟩ := Subgroup.mem_map.1 hg
  rwa [(MulAut.conj a).injective he] at hg'

variable {W : Type*} [MulAction G W]

/-- **A point is fixed exactly when its orbit type is `G/G`.** -/
theorem mem_fixedPoints_iff_orbitTypeOf {w : W} :
    w ∈ fixedPoints G W ↔ orbitTypeOf G w = OrbitType.mk ⊤ := by
  rw [orbitTypeOf, orbitType_mk_eq_top_iff, eq_top_iff]
  exact ⟨fun h g _ => h g, fun h g => h (Subgroup.mem_top g)⟩

variable (G W) in
/-- **The complement `W - W^G` of the fixed point set**, an invariant subspace. -/
def nonFixed : SubMulAction G W where
  carrier := {w | orbitTypeOf G w ≠ OrbitType.mk ⊤}
  smul_mem' g w hw := by
    change orbitTypeOf G (g • w) ≠ _
    rwa [orbitTypeOf_smul]

theorem mem_nonFixed {w : W} : w ∈ nonFixed G W ↔ orbitTypeOf G w ≠ OrbitType.mk ⊤ :=
  Iff.rfl

theorem coe_nonFixed : (nonFixed G W : Set W) = (fixedPoints G W)ᶜ := by
  ext w
  exact not_congr mem_fixedPoints_iff_orbitTypeOf.symm

theorem orbitTypeOf_nonFixed (w : nonFixed G W) : orbitTypeOf G w = orbitTypeOf G (w : W) := by
  rw [orbitTypeOf, orbitTypeOf, SubMulAction.stabilizer_of_subMul]

instance [TopologicalSpace G] [TopologicalSpace W] [ContinuousSMul G W] :
    ContinuousSMul G (nonFixed G W) :=
  ⟨(continuous_smul.comp (continuous_fst.prodMk (continuous_subtype_val.comp
    continuous_snd))).subtype_mk _⟩

end Fixed

/-! ### `G`-spaces over `X` -/

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X]

/-- **A `G`-space over `X`** (Bredon, *Introduction to Compact Transformation Groups*, p. 249):
for an orbit structure `σ : X → 𝒪_G`, a homeomorphism `W/G ≅ X` carrying the orbit structure of
the `G`-space `W` to `σ`. -/
structure SpaceOver (σ : X → OrbitType G) (W : Type*) [TopologicalSpace W] [MulAction G W] where
  /-- The homeomorphism `W/G ≅ X`. -/
  homeo : orbitRel.Quotient G W ≃ₜ X
  /-- The orbit structure is preserved. -/
  orbitStructure_homeo : ∀ q, σ (homeo q) = orbitStructure G q

namespace SpaceOver

variable {σ : X → OrbitType G} {W W' : Type*} [TopologicalSpace W] [MulAction G W]
  [TopologicalSpace W'] [MulAction G W']

/-- The projection `W → X`. -/
def proj (s : SpaceOver σ W) (w : W) : X := s.homeo (Quotient.mk _ w)

theorem continuous_proj (s : SpaceOver σ W) : Continuous s.proj :=
  s.homeo.continuous.comp continuous_quotient_mk'

theorem proj_smul (s : SpaceOver σ W) (g : G) (w : W) : s.proj (g • w) = s.proj w := by
  rw [proj, proj, quotient_mk_orbitRel_smul]

theorem orbitTypeOf_eq (s : SpaceOver σ W) (w : W) : orbitTypeOf G w = σ (s.proj w) :=
  (s.orbitStructure_homeo (Quotient.mk _ w)).symm

/-- **Equivalence over `X`**: an equivalence of `G`-spaces commuting with the projections. -/
def Equivalent (s : SpaceOver σ W) (s' : SpaceOver σ W') : Prop :=
  ∃ θ : EquivariantHomeomorph G W W', ∀ w, s'.proj (θ w) = s.proj w

theorem Equivalent.symm {s : SpaceOver σ W} {s' : SpaceOver σ W'} (h : s.Equivalent s') :
    s'.Equivalent s := by
  obtain ⟨θ, hθ⟩ := h
  exact ⟨θ.symm, fun w => by rw [← hθ (θ.symm w), θ.apply_symm_apply]⟩

/-- Fixed points over the same point of `X` are equal. -/
theorem eq_of_proj_eq (s : SpaceOver σ W) {w₁ w₂ : W} (h₁ : w₁ ∈ fixedPoints G W)
    (h : s.proj w₁ = s.proj w₂) : w₁ = w₂ := by
  obtain ⟨g, hg⟩ :=
    mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact (s.homeo.injective h.symm)))
  rw [← hg, h₁ g]

/-! ### Deletion of the fixed point set -/

/-- The part `X - F` of `X` off the points `F` of type `G/G`. -/
abbrev Regular (σ : X → OrbitType G) : Type _ := {x // σ x ≠ OrbitType.mk ⊤}

/-- The orbit structure of `X - F`. -/
abbrev regularStructure (σ : X → OrbitType G) : Regular σ → OrbitType G := fun x => σ x

omit [TopologicalSpace W] in
theorem range_orbitSpaceMap_nonFixed :
    range (orbitSpaceMap ((↑) : nonFixed G W → W) fun g s => SubMulAction.val_smul g s) =
      {q | orbitStructure G q ≠ OrbitType.mk ⊤} := by
  ext q
  obtain ⟨w, rfl⟩ := Quotient.mk_surjective q
  constructor
  · rintro ⟨q', hq'⟩
    obtain ⟨v, rfl⟩ := Quotient.mk_surjective q'
    rw [orbitSpaceMap_mk] at hq'
    rw [← hq']
    exact v.2
  · intro hw
    exact ⟨Quotient.mk _ ⟨w, hw⟩, rfl⟩

/-! ### Extension over the fixed point set -/

section Extend

variable (s : SpaceOver σ W) (s' : SpaceOver σ W') (θ : nonFixed G W → nonFixed G W')

open Classical in
/-- The extension of a map `W - W^G → W' - W'^G` over `X - F` to `W → W'`, sending a fixed point
to the fixed point over the same point of `F`. -/
def extendFixed (w : W) : W' :=
  if hw : orbitTypeOf G w = OrbitType.mk ⊤ then (s'.homeo.symm (s.proj w)).out
  else (θ ⟨w, hw⟩ : W')

variable {s s' θ}

theorem extendFixed_of_fixed {w : W} (hw : orbitTypeOf G w = OrbitType.mk ⊤) :
    extendFixed s s' θ w = (s'.homeo.symm (s.proj w)).out := by
  unfold extendFixed
  split_ifs
  rfl

theorem extendFixed_of_nonFixed {w : W} (hw : orbitTypeOf G w ≠ OrbitType.mk ⊤) :
    extendFixed s s' θ w = θ ⟨w, hw⟩ := by
  unfold extendFixed
  split_ifs with h
  · exact absurd h hw
  · rfl

variable (hθ : ∀ w, s'.proj (θ w) = s.proj w)
include hθ

theorem proj_extendFixed (w : W) : s'.proj (extendFixed s s' θ w) = s.proj w := by
  by_cases hw : orbitTypeOf G w = OrbitType.mk ⊤
  · rw [extendFixed_of_fixed hw, proj, Quotient.out_eq, Homeomorph.apply_symm_apply]
  · rw [extendFixed_of_nonFixed hw]
    exact hθ ⟨w, hw⟩

theorem orbitTypeOf_extendFixed (w : W) :
    orbitTypeOf G (extendFixed s s' θ w) = orbitTypeOf G w := by
  rw [s'.orbitTypeOf_eq, proj_extendFixed hθ, s.orbitTypeOf_eq]

omit hθ in
theorem extendFixed_smul (hθs : ∀ (g : G) w, θ (g • w) = g • θ w) (g : G) (w : W) :
    extendFixed s s' θ (g • w) = g • extendFixed s s' θ w := by
  by_cases hw : orbitTypeOf G w = OrbitType.mk ⊤
  · have hgw : orbitTypeOf G (g • w) = OrbitType.mk ⊤ := by rwa [orbitTypeOf_smul]
    rw [extendFixed_of_fixed hw, extendFixed_of_fixed hgw, s.proj_smul]
    have : (s'.homeo.symm (s.proj w)).out ∈ fixedPoints G W' := by
      rw [mem_fixedPoints_iff_orbitTypeOf, ← orbitStructure_mk, Quotient.out_eq,
        ← s'.orbitStructure_homeo, Homeomorph.apply_symm_apply, ← s.orbitTypeOf_eq, hw]
    exact (this g).symm
  · have hgw : orbitTypeOf G (g • w) ≠ OrbitType.mk ⊤ := by rwa [orbitTypeOf_smul]
    rw [extendFixed_of_nonFixed hw, extendFixed_of_nonFixed hgw]
    exact congrArg Subtype.val (hθs g ⟨w, hw⟩)

theorem continuous_extendFixed [TopologicalSpace G] [CompactSpace G] [ContinuousConstSMul G W]
    [ContinuousSMul G W'] [T2Space W] (hc : Continuous θ) :
    Continuous (extendFixed s s' θ) := by
  refine continuous_of_fixedPoints (ψ := s'.homeo.symm ∘ s.homeo) ?_
    (s'.homeo.symm.continuous.comp s.homeo.continuous) (fun w => ?_) (fun w hw => ?_)
  · rw [← coe_nonFixed, continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp hc using 1
    funext w
    exact extendFixed_of_nonFixed w.2
  · change _ = s'.homeo.symm (s.proj w)
    rw [← proj_extendFixed hθ w, proj, Homeomorph.symm_apply_apply]
  · rw [mem_fixedPoints_iff_orbitTypeOf] at hw ⊢
    rw [orbitTypeOf_extendFixed hθ, hw]

end Extend

theorem extendFixed_extendFixed {s : SpaceOver σ W} {s' : SpaceOver σ W'}
    {θ : nonFixed G W → nonFixed G W'} {θ' : nonFixed G W' → nonFixed G W}
    (hθ : ∀ w, s'.proj (θ w) = s.proj w) (hθ' : ∀ w, s.proj (θ' w) = s'.proj w)
    (hinv : ∀ w, θ' (θ w) = w) (w : W) :
    extendFixed s' s θ' (extendFixed s s' θ w) = w := by
  by_cases hw : orbitTypeOf G w = OrbitType.mk ⊤
  · refine (s.eq_of_proj_eq (mem_fixedPoints_iff_orbitTypeOf.2 hw) ?_).symm
    rw [proj_extendFixed hθ', proj_extendFixed hθ]
  · rw [extendFixed_of_nonFixed hw, extendFixed_of_nonFixed (θ ⟨w, hw⟩).2]
    exact congrArg Subtype.val (hinv ⟨w, hw⟩)

variable [TopologicalSpace G] [ContinuousSMul G W] [ContinuousSMul G W']

/-- **Deletion of the fixed point set** (Bredon, p. 283): if `W` is a `G`-space over `X`, then
`W - W^G` is a `G`-space over `X - F`. -/
def delete (s : SpaceOver σ W) : SpaceOver (regularStructure σ) (nonFixed G W) where
  homeo := (isEmbedding_orbitSpaceMap_subtype (nonFixed G W)).toHomeomorph.trans
    ((Homeomorph.setCongr range_orbitSpaceMap_nonFixed).trans
      (s.homeo.subtype fun q => by
        change orbitStructure G q ≠ _ ↔ σ (s.homeo q) ≠ _
        rw [s.orbitStructure_homeo]))
  orbitStructure_homeo q := by
    obtain ⟨w, rfl⟩ := Quotient.mk_surjective q
    change σ (s.homeo (Quotient.mk _ (w : W))) = orbitTypeOf G w
    rw [s.orbitStructure_homeo, orbitStructure_mk, orbitTypeOf_nonFixed]

theorem coe_delete_proj (s : SpaceOver σ W) (w : nonFixed G W) :
    (s.delete.proj w : X) = s.proj w :=
  rfl

/-- **Deletion respects equivalence.** -/
theorem Equivalent.delete {s : SpaceOver σ W} {s' : SpaceOver σ W'} (h : s.Equivalent s') :
    s.delete.Equivalent s'.delete := by
  obtain ⟨θ, hθ⟩ := h
  have hθt : ∀ w, orbitTypeOf G (θ w) = orbitTypeOf G w := fun w => by
    rw [s'.orbitTypeOf_eq, hθ, s.orbitTypeOf_eq]
  refine ⟨⟨θ.toHomeomorph.subtype fun w => ?_, fun g w => Subtype.ext (θ.map_smul g w)⟩,
    fun w => Subtype.ext (hθ w)⟩
  change orbitTypeOf G w ≠ _ ↔ orbitTypeOf G (θ w) ≠ _
  rw [hθt]

/-- **Equivalence off the fixed sets extends** (Bredon, p. 283): for compact `G`, two `G`-spaces
over `X` are equivalent over `X` exactly when their deletions `W - W^G`, `W' - W'^G` are
equivalent over `X - F`. -/
theorem equivalent_iff_delete [CompactSpace G] [T2Space W] [T2Space W'] (s : SpaceOver σ W)
    (s' : SpaceOver σ W') : s.Equivalent s' ↔ s.delete.Equivalent s'.delete := by
  refine ⟨Equivalent.delete, fun ⟨θ, hθ⟩ => ?_⟩
  have h₁ : ∀ w, s'.proj (θ w) = s.proj w := fun w => congrArg Subtype.val (hθ w)
  have h₂ : ∀ w, s.proj (θ.symm w) = s'.proj w := fun w => by
    rw [← h₁ (θ.symm w), θ.apply_symm_apply]
  refine ⟨⟨⟨⟨extendFixed s s' θ, extendFixed s' s θ.symm,
      extendFixed_extendFixed h₁ h₂ θ.symm_apply_apply,
      extendFixed_extendFixed h₂ h₁ θ.apply_symm_apply⟩,
    continuous_extendFixed h₁ θ.continuous, continuous_extendFixed h₂ θ.symm.continuous⟩,
    extendFixed_smul θ.map_smul⟩, proj_extendFixed h₁⟩

/-! ### Existence: the pull-back of `Y⁺` -/

section Existence

variable {Y : Type*} [TopologicalSpace Y] [MulAction G Y]

/-- The map `Y/G → Y⁺/G` induced by the inclusion. -/
def onePointOrbitMap : orbitRel.Quotient G Y → orbitRel.Quotient G (OnePoint Y) :=
  orbitSpaceMap ((↑) : Y → OnePoint Y) fun g y => (onePoint_smul_coe g y).symm

variable (t : SpaceOver (regularStructure σ) Y)

open Classical in
/-- **The map `X → (X - F)⁺ = Y⁺/G`** collapsing `F` to the point at infinity. -/
def collapseMap (x : X) : orbitRel.Quotient G (OnePoint Y) :=
  if hx : σ x = OrbitType.mk ⊤ then Quotient.mk _ ∞ else onePointOrbitMap (t.homeo.symm ⟨x, hx⟩)

omit [TopologicalSpace G] [ContinuousSMul G W] [ContinuousSMul G W'] in
theorem collapseMap_of_mem {x : X} (hx : σ x = OrbitType.mk ⊤) :
    collapseMap t x = Quotient.mk _ ∞ := by
  unfold collapseMap
  split_ifs
  rfl

omit [TopologicalSpace G] [ContinuousSMul G W] [ContinuousSMul G W'] in
theorem collapseMap_of_not_mem {x : X} (hx : σ x ≠ OrbitType.mk ⊤) :
    collapseMap t x = onePointOrbitMap (t.homeo.symm ⟨x, hx⟩) := by
  unfold collapseMap
  split_ifs with h
  · exact absurd h hx
  · rfl

omit [TopologicalSpace G] [ContinuousSMul G W] [ContinuousSMul G W'] in
theorem collapseMap_proj (y : Y) :
    collapseMap t (t.proj y : X) = Quotient.mk _ (y : OnePoint Y) := by
  rw [collapseMap_of_not_mem t (t.proj y).2]
  change onePointOrbitMap (t.homeo.symm (t.proj y)) = _
  rw [proj, Homeomorph.symm_apply_apply]
  rfl

omit [ContinuousSMul G W] [ContinuousSMul G W'] in
/-- **The collapsing map is continuous** for closed `F` and Hausdorff `X`: near a point of `F`,
the complement of the image in `X` of a compact set of `Y` is mapped near `∞`. -/
theorem continuous_collapseMap [ContinuousSMul G Y] [T2Space X]
    (hF : IsClosed {x | σ x = OrbitType.mk ⊤}) : Continuous (collapseMap t) := by
  have hU : IsOpen {x | σ x ≠ OrbitType.mk ⊤} := hF.isOpen_compl
  have hon : ContinuousOn (collapseMap t) {x | σ x ≠ OrbitType.mk ⊤} := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert (continuous_orbitSpaceMap continuous_coe _).comp t.homeo.symm.continuous using 1
    funext x
    exact collapseMap_of_not_mem t x.2
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : σ x = OrbitType.mk ⊤
  · intro N hN
    rw [collapseMap_of_mem t hx] at hN
    have hP : Quotient.mk (orbitRel G (OnePoint Y)) ⁻¹' N ∈ 𝓝 (∞ : OnePoint Y) :=
      continuous_quotient_mk'.continuousAt.preimage_mem_nhds hN
    obtain ⟨K, ⟨-, hKc⟩, hKP⟩ := hasBasis_nhds_infty.mem_iff.1 hP
    set K' : Set X := Subtype.val '' (t.proj '' K)
    have hK'c : IsCompact K' := (hKc.image t.continuous_proj).image continuous_subtype_val
    have hxK' : x ∉ K' := by
      rintro ⟨x', -, rfl⟩
      exact x'.2 hx
    refine Filter.mem_map.2
      (Filter.mem_of_superset (hK'c.isClosed.isOpen_compl.mem_nhds hxK') fun x' hx' => ?_)
    by_cases hx'F : σ x' = OrbitType.mk ⊤
    · change collapseMap t x' ∈ N
      rw [collapseMap_of_mem t hx'F]
      exact hKP (Or.inr rfl)
    · obtain ⟨y, hy⟩ := Quotient.mk_surjective (t.homeo.symm ⟨x', hx'F⟩)
      have hyK : y ∉ K := fun hyK => hx' ⟨t.proj y, ⟨y, hyK, rfl⟩, by
        change (t.homeo (Quotient.mk _ y) : X) = x'
        rw [hy, Homeomorph.apply_symm_apply]⟩
      change collapseMap t x' ∈ N
      rw [collapseMap_of_not_mem t hx'F, ← hy]
      exact hKP (Or.inl ⟨y, hyK, rfl⟩)
  · exact hon.continuousAt (hU.mem_nhds hx)

omit [TopologicalSpace G] [ContinuousSMul G W] [ContinuousSMul G W'] in
theorem orbitStructure_collapseMap (x : X) : orbitStructure G (collapseMap t x) = σ x := by
  by_cases hx : σ x = OrbitType.mk ⊤
  · rw [collapseMap_of_mem t hx, orbitStructure_mk, orbitTypeOf, stabilizer_onePoint_infty, hx]
  · rw [collapseMap_of_not_mem t hx]
    obtain ⟨y, hy⟩ := Quotient.mk_surjective (t.homeo.symm ⟨x, hx⟩)
    rw [← hy]
    change orbitTypeOf G (y : OnePoint Y) = σ x
    rw [orbitTypeOf_onePoint_coe, t.orbitTypeOf_eq]
    change σ (t.homeo (Quotient.mk _ y) : X) = σ x
    rw [hy, Homeomorph.apply_symm_apply]

end Existence


/-- **Proposition V.10.1, existence** (Bredon, *Introduction to Compact Transformation Groups*,
Proposition V.10.1, p. 282): let `G` be compact, `X` locally compact Hausdorff with an orbit
structure `σ` whose set `F` of points of type `G/G` is closed. Then every Hausdorff `G`-space `Y`
over `X - F` is equivalent over `X - F` to the deletion `W - W^G` of a Hausdorff `G`-space `W`
over `X`: the pull-back of `Y⁺` along `X → (X - F)⁺ = Y⁺/G`. -/
theorem exists_delete_equivalent.{u} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {X : Type u} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] {σ : X → OrbitType G}
    (hF : IsClosed {x | σ x = OrbitType.mk ⊤}) {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] [T2Space Y] (t : SpaceOver (regularStructure σ) Y) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : MulAction G W)
      (_ : ContinuousSMul G W) (_ : T2Space W) (s : SpaceOver σ W), t.Equivalent s.delete := by
  have : LocallyCompactSpace (Regular σ) := hF.isOpen_compl.locallyCompactSpace
  have : LocallyCompactSpace (orbitRel.Quotient G Y) :=
    t.homeo.isOpenEmbedding.locallyCompactSpace
  have : LocallyCompactSpace Y := (locallyCompactSpace_iff_orbitRel_quotient (G := G)).2 this
  let h : C(X, orbitRel.Quotient G (OnePoint Y)) := ⟨collapseMap t, continuous_collapseMap t hF⟩
  let s : SpaceOver σ (Pullback h) := ⟨Pullback.orbitHomeomorph h, fun q => by
    rw [Pullback.orbitStructure_eq q]
    exact (orbitStructure_collapseMap t _).symm⟩
  refine ⟨Pullback h, inferInstance, inferInstance, inferInstance, inferInstance, s, ?_⟩
  have hb : ∀ y : Y, h (t.proj y : X) = Quotient.mk _ (y : OnePoint Y) := collapseMap_proj t
  have hnf : ∀ y : Y, Pullback.mk (h := h) (t.proj y : X) (y : OnePoint Y) (hb y) ∈
      nonFixed G (Pullback h) := fun y => by
    rw [mem_nonFixed, orbitTypeOf, Pullback.stabilizer_eq, Pullback.snd_mk, ← orbitTypeOf,
      orbitTypeOf_onePoint_coe, t.orbitTypeOf_eq]
    exact (t.proj y).2
  let φ : EquivariantMap G Y (nonFixed G (Pullback h)) :=
    ⟨⟨fun y => ⟨Pullback.mk (t.proj y : X) (y : OnePoint Y) (hb y), hnf y⟩,
      (((continuous_subtype_val.comp t.continuous_proj).prodMk continuous_coe).subtype_mk
        _).subtype_mk _⟩,
      fun g y => Subtype.ext (Pullback.ext (by
        change (t.proj (g • y) : X) = (t.proj y : X)
        rw [t.proj_smul]) rfl)⟩
  have hstab : ∀ y, stabilizer G (φ y) ≤ stabilizer G y := fun y => by
    rw [SubMulAction.stabilizer_of_subMul, Pullback.stabilizer_eq]
    change stabilizer G (y : OnePoint Y) ≤ _
    rw [stabilizer_onePoint_coe]
  have hq : orbitSpaceMap φ φ.map_smul = s.delete.homeo.symm ∘ t.homeo := by
    funext q
    induction q using Quotient.inductionOn with
    | h y =>
      apply s.delete.homeo.injective
      rw [Function.comp_apply, Homeomorph.apply_symm_apply]
      exact Subtype.ext rfl
  obtain ⟨e, he⟩ := exists_equivariantHomeomorph_of_stabilizer_le φ hstab
    (hq ▸ s.delete.homeo.symm.bijective.comp t.homeo.bijective)
    (hq ▸ s.delete.homeo.symm.isOpenMap.comp t.homeo.isOpenMap)
  exact ⟨e, fun y => by rw [he]; exact Subtype.ext rfl⟩

end SpaceOver

end TopComb
