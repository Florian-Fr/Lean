module

public import TopComb.Cech.Sequence
public import TopComb.Cech.LimitLemma

@[expose] public section

/-!
# `K(𝒰|A)` and `K̄(𝒰|A)` give the same Čech groups

Bredon, *Introduction to Compact Transformation Groups*, p. 139: by Lemmas III.6.3 and III.6.4,
for a paracompact space `X` the inclusions of pairs `(K(𝒰|A), K(𝒰|B)) → (K̄(𝒰|A), K̄(𝒰|B))`
induce isomorphisms in the limit over the coverings of `X`. Here `G` is a finite group acting on a
paracompact Hausdorff space by homeomorphisms, the limit is over the `G`-coverings, and `A`, `B`
are arbitrary subsets. For each `G`-covering `𝒰`, a star refinement `𝒱` with a star projection
`p : 𝒱 → 𝒰` gives the approximate inverse: `p` maps `K̄(𝒱|A)` into `K(𝒰|A)` (Lemma III.6.3).

* `Cech.cohomologyDiagramFullToRel`, `Cech.isIso_colimMap_cohomologyDiagramFullToRel`,
  `Cech.cohomologyFullIsoRel`: for the pairs `(K(𝒰), K(𝒰|A)) → (K(𝒰), K̄(𝒰|A))`,
  `Ȟⁿ(X, A)` built on `K̄` is `Ȟⁿ(X, A)` built on `K`.
* `Cech.cohomologyInDiagramFullToRel`, `Cech.isIso_colimMap_cohomologyInDiagramFullToRel`,
  `Cech.cohomologyInFullIsoRel`: the same for the pairs `(K(𝒰|A), K(𝒰|B)) → (K̄(𝒰|A), K̄(𝒰|B))`
  and `Ȟⁿ_X(A, B)`.

The results apply to open coverings, `G = PUnit` (`Cech.continuousConstSMul_punit`).
-/

noncomputable section

open Set CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb.Cech

universe u v

open GCovering

/-- The trivial group acts on every space by homeomorphisms, so that the results for finite
groups apply to open coverings (`G`-coverings for `G = PUnit`). -/
instance continuousConstSMul_punit {X : Type*} [TopologicalSpace X] :
    ContinuousConstSMul PUnit.{1} X :=
  ⟨fun _ => continuous_id⟩

section Maps

variable (G : Type*) {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  {R : Type v} [CommRing R]

/-- The maps `Hⁿ(K(𝒰), K̄(𝒰|A)) → Hⁿ(K(𝒰), K(𝒰|A))` of the inclusions of pairs, natural
in `𝒰`. -/
def cohomologyDiagramFullToRel (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomologyDiagram G X .full A M n ⟶ cohomologyDiagram G X .rel A M n where
  app 𝒰 := Smith.cohomologyMap (Smith.tripleProjection R (𝒰.nerveRel_le_nerveFull A)) M n
  naturality 𝒰 𝒱 h := by
    have hp : IsProjectionAlong id 𝒱 𝒰 _ := (leOfHom h).isProjection_projection
    have hc := (Smith.tripleShortComplexMap R (f := hp.simplicialMap)
      (fun _ hs => hp.image_mem_subnerve (k := .rel) (subset_rfl : A ⊆ A) hs)
      (fun _ hs => hp.image_mem_subnerve (k := .full) (subset_rfl : A ⊆ A) hs)
      (𝒱.nerveRel_le_nerveFull A) (𝒰.nerveRel_le_nerveFull A)).comm₂₃
    exact Smith.cohomologyMap_comm hc.symm M n

/-- The maps `Hⁿ(K̄(𝒰|A), K̄(𝒰|B)) → Hⁿ(K(𝒰|A), K(𝒰|B))` of the inclusions of pairs, natural
in `𝒰`. -/
def cohomologyInDiagramFullToRel {A B : Set X} (hBA : B ⊆ A) (M : ModuleCat.{max u v} R)
    (n : ℕ) : cohomologyInDiagram G X .full hBA M n ⟶ cohomologyInDiagram G X .rel hBA M n where
  app 𝒰 := Smith.cohomologyMap (Smith.tripleChainMap R
    (f := SimplicialMap.id 𝒰.nerve.toPreAbstractSimplicialComplex)
    (fun _ hs => Smith.image_id_mem (𝒰.nerveRel_le_nerveFull B) hs)
    (fun _ hs => Smith.image_id_mem (𝒰.nerveRel_le_nerveFull A) hs)
    (𝒰.subnerve_mono (k := .rel) hBA) (𝒰.subnerve_mono (k := .full) hBA)) M n
  naturality 𝒰 𝒱 h := by
    have hp : IsProjectionAlong id 𝒱 𝒰 _ := (leOfHom h).isProjection_projection
    have hB : ∀ ⦃s⦄, s ∈ 𝒱.nerveRel B → s.image hp.simplicialMap ∈ 𝒰.nerveFull B :=
      fun _ hs => hp.image_mem_subnerve (k := .full) subset_rfl (𝒱.nerveRel_le_nerveFull B hs)
    have hA : ∀ ⦃s⦄, s ∈ 𝒱.nerveRel A → s.image hp.simplicialMap ∈ 𝒰.nerveFull A :=
      fun _ hs => hp.image_mem_subnerve (k := .full) subset_rfl (𝒱.nerveRel_le_nerveFull A hs)
    exact Smith.cohomologyMap_comm ((Smith.tripleChainMap_comp_eq (h := hp.simplicialMap)
      (hh := hB) (hh' := hA)
        (hgf := fun v => congrArg hp.simplicialMap (SimplicialMap.id_apply v)) ..).trans
        (Smith.tripleChainMap_comp_eq (h := hp.simplicialMap) (hh := hB) (hh' := hA)
          (hgf := fun _ => SimplicialMap.id_apply _) ..).symm) M n

end Maps

section Iso

variable (G : Type*) {X : Type u} [Group G] [Finite G] [MulAction G X] [TopologicalSpace X]
  [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X] {R : Type v} [CommRing R]

/-- **`K` and `K̄` give the same limit, for pairs** (Bredon, p. 139, from Lemmas III.6.3 and
III.6.4): for `G` finite and `X` paracompact Hausdorff, the inclusions
`(K(𝒰), K(𝒰|A)) → (K(𝒰), K̄(𝒰|A))` induce an isomorphism
`lim→ Hⁿ(K(𝒰), K̄(𝒰|A); M) → lim→ Hⁿ(K(𝒰), K(𝒰|A); M)`, for every subset `A`. -/
theorem isIso_colimMap_cohomologyDiagramFullToRel (A : Set X) (M : ModuleCat.{max u v} R)
    (n : ℕ) :
    IsIso (colimMap (cohomologyDiagramFullToRel G A M n)) := by
  refine isIso_colimMap_of_approx _ fun 𝒰 => ?_
  obtain ⟨𝒱, p, -, -, hstar, hp, -⟩ := exists_isStarRefinement 𝒰
  have hpp : IsProjectionAlong id 𝒱 𝒰 p := hp.isProjection
  refine ⟨𝒱, hstar.1, Smith.cohomologyMap (Smith.relChainComplexMap R hpp.simplicialMap
    fun _ hs => hp.image_mem_nerveRel hs) M n, ?_, ?_⟩
  · rw [cohomologyDiagram_map _ hpp]
    exact (Smith.cohomologyMap_comp M _ _ n).symm.trans (congrArg (Smith.cohomologyMap · M n)
      (Smith.relChainComplexMap_comp_eq (hgf := fun _ => SimplicialMap.id_apply _) ..))
  · rw [cohomologyDiagram_map _ hpp]
    exact (Smith.cohomologyMap_comp M _ _ n).symm.trans (congrArg (Smith.cohomologyMap · M n)
      (Smith.relChainComplexMap_comp_eq
        (hgf := fun v => congrArg hpp.simplicialMap (SimplicialMap.id_apply v)) ..))

/-- **`Ȟⁿ(X, A)` built on `K̄(𝒰|A)` is `Ȟⁿ(X, A)` built on `K(𝒰|A)`** (Bredon, p. 139), for
`G` finite and `X` paracompact Hausdorff. -/
def cohomologyFullIsoRel (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomology G X A M n .full ≅ cohomology G X A M n .rel :=
  @asIso _ _ _ _ (colimMap (cohomologyDiagramFullToRel G A M n))
    (isIso_colimMap_cohomologyDiagramFullToRel G A M n)

/-- The isomorphism `Cech.cohomologyFullIsoRel` on the cohomology of the nerve of `𝒰`. -/
@[reassoc (attr := simp)]
theorem toCohomology_cohomologyFullIsoRel_hom (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ)
    (𝒰 : GCovering G X) :
    toCohomology .full A M n 𝒰 ≫ (cohomologyFullIsoRel G A M n).hom =
      Smith.cohomologyMap (Smith.tripleProjection R (𝒰.nerveRel_le_nerveFull A)) M n ≫
        toCohomology .rel A M n 𝒰 :=
  ι_colimMap _ _

variable {A B : Set X} (hBA : B ⊆ A) (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **`K` and `K̄` give the same limit, for pairs of subsets** (Bredon, p. 139, from Lemmas III.6.3
and III.6.4): for `G` finite and `X` paracompact Hausdorff, the inclusions
`(K(𝒰|A), K(𝒰|B)) → (K̄(𝒰|A), K̄(𝒰|B))` induce an isomorphism
`lim→ Hⁿ(K̄(𝒰|A), K̄(𝒰|B); M) → lim→ Hⁿ(K(𝒰|A), K(𝒰|B); M)`, for all subsets `B ⊆ A`. -/
theorem isIso_colimMap_cohomologyInDiagramFullToRel :
    IsIso (colimMap (cohomologyInDiagramFullToRel G hBA M n)) := by
  refine isIso_colimMap_of_approx _ fun 𝒰 => ?_
  obtain ⟨𝒱, p, -, -, hstar, hp, -⟩ := exists_isStarRefinement 𝒰
  have hpp : IsProjectionAlong id 𝒱 𝒰 p := hp.isProjection
  refine ⟨𝒱, hstar.1, Smith.cohomologyMap (Smith.tripleChainMap R (f := hpp.simplicialMap)
    (fun _ hs => hp.image_mem_nerveRel hs) (fun _ hs => hp.image_mem_nerveRel hs)
    (𝒱.subnerve_mono (k := .full) hBA) (𝒰.subnerve_mono (k := .rel) hBA)) M n, ?_, ?_⟩
  · rw [cohomologyInDiagram_map _ hpp]
    exact (Smith.cohomologyMap_comp M _ _ n).symm.trans (congrArg (Smith.cohomologyMap · M n)
      (Smith.tripleChainMap_comp_eq (hgf := fun _ => SimplicialMap.id_apply _) ..))
  · rw [cohomologyInDiagram_map _ hpp]
    exact (Smith.cohomologyMap_comp M _ _ n).symm.trans (congrArg (Smith.cohomologyMap · M n)
      (Smith.tripleChainMap_comp_eq
        (hgf := fun v => congrArg hpp.simplicialMap (SimplicialMap.id_apply v)) ..))

/-- **`Ȟⁿ_X(A, B)` built on `K̄` is `Ȟⁿ_X(A, B)` built on `K`** (Bredon, p. 139), for `G` finite
and `X` paracompact Hausdorff. -/
def cohomologyInFullIsoRel : cohomologyIn G X hBA M n .full ≅ cohomologyIn G X hBA M n .rel :=
  @asIso _ _ _ _ (colimMap (cohomologyInDiagramFullToRel G hBA M n))
    (isIso_colimMap_cohomologyInDiagramFullToRel G hBA M n)

/-- The isomorphism `Cech.cohomologyInFullIsoRel` on the cohomology of the nerve of `𝒰`. -/
@[reassoc (attr := simp)]
theorem toCohomologyIn_cohomologyInFullIsoRel_hom (𝒰 : GCovering G X) :
    toCohomologyIn .full hBA M n 𝒰 ≫ (cohomologyInFullIsoRel G hBA M n).hom =
      (cohomologyInDiagramFullToRel G hBA M n).app 𝒰 ≫ toCohomologyIn .rel hBA M n 𝒰 :=
  ι_colimMap _ _

end Iso

end TopComb.Cech
