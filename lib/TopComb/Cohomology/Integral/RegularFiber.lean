module

public import TopComb.Cohomology.Integral.Monomials
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
public import TopComb.Cohomology.Generated

public section

/-!
# Top homology and maps with a regular fiber

A map with one regular preimage induces an integral top-homology
isomorphism between compact connected manifolds of the same dimension
when the source has nonzero top homology.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/RegularFiberHomology.lean`.
-/

noncomputable section
namespace TopComb.Geometry.RegularFiber
open CategoryTheory Topology Set TauCeti Postnikov
attribute [local instance 1500] ModuleCat.instLinear
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]

abbrev Homol (X : Type) [TopologicalSpace X] (k : ℕ) :=
  (TopCat.toSSet.obj (_root_.TopCat.of X)).homology integers k

abbrev induced (f : C(X,Y)) (k : ℕ) :=
  SSet.homologyMap (TopCat.toSSet.map (_root_.TopCat.ofHom f)) integers k

private theorem local_iso (f : C(X,Y)) {x : X} (hf : f ⁻¹' {f x}={x}) {U : Set X}
    (hU : IsOpen U) (hx : x ∈ U) (hu : IsOpenEmbedding (U.domRestrict f)) (k : ℕ) :
    IsIso (localHomologyMap integers f hf.subset k) := by
  let j := ContinuousMap.subtypeVal U
  let x' : U := ⟨x,hx⟩
  have hj : j ⁻¹' {x} = {x'} := by ext u; change u.val=x'.val ↔ u=x'; exact Subtype.val_inj
  have hfj : (f.comp j) ⁻¹' {f x} = {x'} := by change j ⁻¹' (f ⁻¹' {f x}) = _; rw [hf,hj]
  have hjiso : IsIso (localHomologyMap integers j hj.subset k) :=
    isIso_localHomologyMap _ _ hU.isOpenEmbedding_subtypeVal hj isClosed_singleton
      (Set.singleton_subset_iff.mpr ⟨x',rfl⟩) _
  have hcomp : IsIso (localHomologyMap integers j hj.subset k ≫ localHomologyMap integers f hf.subset k) := by
    rw [localHomologyMap_comp]
    exact isIso_localHomologyMap _ _ hu hfj isClosed_singleton (Set.singleton_subset_iff.mpr ⟨x',rfl⟩) _
  exact IsIso.of_isIso_comp_left (localHomologyMap integers j hj.subset k) _

omit [T2Space X] [T2Space Y] in
/-- The naturality square between absolute homology and local homology. -/
private theorem natural (f : C(X,Y)) {x : X} (hf : f ⁻¹' {f x}={x}) (k : ℕ) (v : Homol X k) :
    singularHomologyToLocalHomology integers (f x) k (induced f k v) =
      localHomologyMap integers f hf.subset k (singularHomologyToLocalHomology integers x k v) := by
  rw [singularHomologyToLocalHomology_eq_singularHomologyπ,singularHomologyToLocalHomology_eq_singularHomologyπ,
    localHomologyMap_def]
  let F := TopPair.ofSubsetMap (X := _root_.TopCat.of X) (Y := _root_.TopCat.of Y)
    (B := ({x} : Set X)ᶜ) (B' := ({f x} : Set Y)ᶜ) (_root_.TopCat.ofHom f)
    ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 hf.subset))
  have H := TopPair.singularHomologyπ_naturality F integers k
  rw [show TopPair.Hom.fst F = _root_.TopCat.ofHom f from TopPair.ofSubsetMap_fst ..] at H
  exact ConcreteCategory.congr_hom H v

/-- A one-point fiber in a neighborhood on which the map is an open
embedding gives an isomorphism on top integral homology. -/
theorem top_bijective {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace E X] [ChartedSpace F Y]
    [CompactSpace X] [CompactSpace Y] [ConnectedSpace X] [ConnectedSpace Y]
    {k : ℕ} (hE : Module.finrank ℝ E=k) (hF : Module.finrank ℝ F=k) (f : C(X,Y)) {x : X}
    (hf : f ⁻¹' {f x}={x}) {U : Set X} (hU : IsOpen U) (hx : x ∈ U) (hu : IsOpenEmbedding (U.domRestrict f))
    {v : Homol X k} (hv : v ≠ 0) : Function.Bijective (induced f k) := by
  have hi := local_iso f hf hU hx hu k
  let g := localHomologyMap integers f hf.subset k
  have hg : Function.Bijective g := ConcreteCategory.bijective_of_isIso g
  have src := singularHomologyToLocalHomology_bijective_of_ne_zero integers (LinearEquiv.refl ℤ ℤ) hE x hv
  have tgt := singularHomologyToLocalHomology_injective integers hF (f x)
  constructor
  · intro u w he
    apply src.injective
    apply hg.injective
    exact (natural f hf k u).symm.trans ((congrArg _ he).trans (natural f hf k w))
  · intro w
    obtain ⟨u,hu'⟩ := hg.surjective (singularHomologyToLocalHomology integers (f x) k w)
    obtain ⟨z,hz⟩ := src.surjective u
    exact ⟨z,tgt ((natural f hf k z).trans (hz ▸ hu'))⟩

end TopComb.Geometry.RegularFiber
