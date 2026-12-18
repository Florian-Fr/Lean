module

public import TopComb.TransformationGroups.OrbitTypeSets

/-!
# Equivariant embeddings detected on orbit spaces

Chapter I, Exercise 10 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), in the form used in the proof of Theorem II.10.1 (p. 111): for a compact
group `G`, an injective equivariant map of Hausdorff `G`-spaces whose induced map of orbit spaces
is an embedding is an embedding.

* `subMulActionRange f hf`: the image of an equivariant map, an invariant subspace;
* `isEmbedding_of_isEmbedding_orbitSpaceMap`: the embedding criterion. The corestriction
  `X → f(X)` induces a homeomorphism `X/G → f(X)/G` (an embedding by
  `isEmbedding_orbitSpaceMap_subtype`, and onto), so it is open by Exercise I.10
  (`isOpenMap_of_isOpenMap_orbitSpaceMap`), hence a homeomorphism;
* `isEmbedding_of_comp_eq_comp_orbitRel_mk`: the form used in the proof of Theorem II.10.1, where
  `f/G` is an embedding because a component of `f` factors through an embedding of `X/G`.
-/

@[expose] public section

open Set Topology MulAction

namespace TopComb

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- The image of an equivariant map `f : X → Y`, as an invariant subspace of `Y`. -/
def subMulActionRange (f : X → Y) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    SubMulAction G Y where
  carrier := range f
  smul_mem' g _ := by
    rintro ⟨x, rfl⟩
    exact ⟨g • x, hf g x⟩

@[simp]
theorem coe_subMulActionRange (f : X → Y) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    (subMulActionRange f hf : Set Y) = range f :=
  rfl

variable [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y] [ContinuousSMul G X]
  [ContinuousSMul G Y]

/-- **Equivariant embeddings detected on orbit spaces** (Bredon, *Introduction to Compact
Transformation Groups*, Chapter I, Exercise 10 (p. 68), as used in the proof of Theorem II.10.1
(p. 111)). For a compact group `G`, an injective continuous equivariant map `f : X → Y` to a
Hausdorff `G`-space whose induced map `X/G → Y/G` is an embedding is an embedding. -/
theorem isEmbedding_of_isEmbedding_orbitSpaceMap [CompactSpace G] [T2Space Y] {f : X → Y}
    (hc : Continuous f) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (hinj : Function.Injective f) (he : IsEmbedding (orbitSpaceMap f hf)) : IsEmbedding f := by
  set R := subMulActionRange f hf
  let f' : X → R := fun x => ⟨f x, x, rfl⟩
  have hf' : ∀ (g : G) (x : X), f' (g • x) = g • f' x := fun g x => Subtype.ext (hf g x)
  have hc' : Continuous f' := hc.subtype_mk _
  have hbij : Function.Bijective f' :=
    ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  -- The induced map `X/G → R/G` is an embedding and onto, hence open.
  have hcomp : orbitSpaceMap ((↑) : R → Y) (fun g s => SubMulAction.val_smul g s) ∘
      orbitSpaceMap f' hf' = orbitSpaceMap f hf := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => rfl
  have he' : IsEmbedding (orbitSpaceMap f' hf') := by
    rw [← IsEmbedding.of_comp_iff (isEmbedding_orbitSpaceMap_subtype R), hcomp]
    exact he
  have hsurj : Function.Surjective (orbitSpaceMap f' hf') := fun q => by
    induction q using Quotient.inductionOn with
    | h r =>
      obtain ⟨x, rfl⟩ := hbij.2 r
      exact ⟨Quotient.mk _ x, rfl⟩
  have ho : IsOpenMap (orbitSpaceMap f' hf') :=
    (he'.toHomeomorphOfSurjective hsurj).isOpenMap
  have hstab : ∀ x, stabilizer G (f' x) ≤ stabilizer G x := fun x g hg => by
    rw [mem_stabilizer_iff] at hg ⊢
    exact hbij.1 (by rw [hf', hg])
  have hof : IsOpenMap f' := isOpenMap_of_isOpenMap_orbitSpaceMap hc' hf' hstab ho
  exact IsEmbedding.subtypeVal.comp
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hc' hbij.1 hof).isEmbedding

/-- **Embeddings with an embedded orbit space component** (the last step of the proof of
Theorem II.10.1 of Bredon, *Introduction to Compact Transformation Groups* (p. 111)). For a
compact group `G`, an injective continuous equivariant map `f : X → Y` to a Hausdorff `G`-space is
an embedding when, for a continuous invariant map `φ : Y → Z`, the composite `φ ∘ f` is
`f₁ ∘ π` for an embedding `f₁ : X/G → Z`: then `f/G` is an embedding. -/
theorem isEmbedding_of_comp_eq_comp_orbitRel_mk [CompactSpace G] [T2Space Y] {f : X → Y}
    (hc : Continuous f) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (hinj : Function.Injective f) {Z : Type*} [TopologicalSpace Z] {φ : Y → Z}
    (hφ : Continuous φ) (hφG : ∀ (g : G) (y : Y), φ (g • y) = φ y)
    {f₁ : orbitRel.Quotient G X → Z} (hf₁ : IsEmbedding f₁)
    (hcomp : ∀ x, φ (f x) = f₁ (Quotient.mk _ x)) : IsEmbedding f := by
  let φ' : orbitRel.Quotient G Y → Z := Quotient.lift φ fun a b hab => by
    obtain ⟨g, rfl⟩ := orbitRel_apply.1 hab
    exact hφG g b
  have hφ' : Continuous φ' := continuous_quot_lift _ hφ
  have he : φ' ∘ orbitSpaceMap f hf = f₁ := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => exact hcomp x
  refine isEmbedding_of_isEmbedding_orbitSpaceMap hc hf hinj
    (IsEmbedding.of_comp (continuous_orbitSpaceMap hc hf) hφ' ?_)
  rw [he]
  exact hf₁

end TopComb
