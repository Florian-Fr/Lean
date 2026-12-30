module

public import TopComb.Manifold.OpenSubset
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Contractible
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Convex.PathConnected

/-!
# Thin spaces

A space `X` is `d`-thin over a field `K` if the singular homology with coefficients in `K` of every
open subset of `X` vanishes in the degrees `d` and above. A real normed space of dimension `d ≥ 1`
is `d`-thin over every field, and so is every Hausdorff space that is locally homeomorphic to such a
space and has no compact connected component.

## Main results

* `TopComb.ShatterHelly.IsThin`: the definition.
* `TopComb.ShatterHelly.IsThin.subtype`: open subsets of `d`-thin spaces are `d`-thin.
* `TopComb.ShatterHelly.isThin_of_chartedSpace`: manifolds without boundary and without compact
  components.
* `TopComb.ShatterHelly.isThin_normedSpace`: real normed spaces of dimension `d ≥ 1`.
-/

@[expose] public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module TopologicalSpace

universe u

namespace TopComb.ShatterHelly

/-- The singular homology of a space in degree `q` with coefficients in a field. It is the ordinary,
that is, unreduced homology. -/
abbrev fieldHomology (K : Type u) [Field K] (X : Type u) [TopologicalSpace X] (q : ℕ) :
    ModuleCat.{u} K :=
  ((singularHomologyFunctor (ModuleCat.{u} K) q).obj (ModuleCat.of K K)).obj (TopCat.of X)

/-- The Betti number of a space in degree `q` over a field, which is zero by convention if the
homology has infinite dimension. -/
abbrev betti (K : Type u) [Field K] (X : Type u) [TopologicalSpace X] (q : ℕ) : ℕ :=
  finrank K (fieldHomology K X q)

/-- A space is **`d`-thin** over the field `K` if the singular homology over `K` of all its open
subsets is zero in the degrees `d` and above. -/
def IsThin (K : Type u) [Field K] (d : ℕ) (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (U : Opens X) (q : ℕ), d ≤ q → IsZero (fieldHomology K U q)

variable {K : Type u} [Field K] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homeomorphic spaces have isomorphic homology. -/
def fieldHomologyIsoOfHomeomorph (e : X ≃ₜ Y) (q : ℕ) :
    fieldHomology K X q ≅ fieldHomology K Y q :=
  ((singularHomologyFunctor (ModuleCat.{u} K) q).obj (ModuleCat.of K K)).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) e)

/-- Thinness passes along open embeddings. -/
theorem IsThin.of_isOpenEmbedding {d : ℕ} (h : IsThin K d Y) {f : X → Y}
    (hf : Topology.IsOpenEmbedding f) : IsThin K d X := by
  intro U q hq
  let V : Opens Y := ⟨f '' U, hf.isOpenMap _ U.isOpen⟩
  let e : U ≃ₜ V := hf.toIsEmbedding.homeomorphImage (U : Set X)
  exact (h V q hq).of_iso (fieldHomologyIsoOfHomeomorph e q)

/-- Open subsets of `d`-thin spaces are `d`-thin. -/
theorem IsThin.subtype {d : ℕ} (h : IsThin K d X) {U : Set X} (hU : IsOpen U) : IsThin K d U :=
  h.of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal

/-- The whole space of a `d`-thin space has no homology in the degrees `d` and above. -/
theorem IsThin.isZero {d : ℕ} (h : IsThin K d X) {q : ℕ} (hq : d ≤ q) :
    IsZero (fieldHomology K X q) :=
  (h ⊤ q hq).of_iso (fieldHomologyIsoOfHomeomorph (Homeomorph.Set.univ X).symm q)

/-- Thinness is monotone in the number `d`. -/
theorem IsThin.mono {d e : ℕ} (h : IsThin K d X) (hde : d ≤ e) : IsThin K e X :=
  fun U q hq => h U q (hde.trans hq)

/-- If a connected component of an open subset is compact, then it is a connected component of
the space. -/
theorem isCompact_connectedComponent_of_opens [T2Space X] [LocallyConnectedSpace X] {U : Set X}
    (hU : IsOpen U) (x : U) (hC : IsCompact (connectedComponent x)) :
    ((↑) '' connectedComponent x : Set X) = connectedComponent (x : X) := by
  have : LocallyConnectedSpace U := hU.locallyConnectedSpace
  have hopen : IsOpen ((↑) '' connectedComponent x : Set X) :=
    hU.isOpenMap_subtype_val _ isOpen_connectedComponent
  have hclosed : IsClosed ((↑) '' connectedComponent x : Set X) :=
    (hC.image continuous_subtype_val).isClosed
  refine Set.Subset.antisymm ?_ ?_
  · exact (isPreconnected_connectedComponent.image _
      continuous_subtype_val.continuousOn).subset_connectedComponent
      ⟨x, mem_connectedComponent, rfl⟩
  · exact IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ ⟨x, mem_connectedComponent, rfl⟩

/-- **Manifolds without compact components are thin.** A Hausdorff space that is modelled on a real
normed space of dimension `d` and has no compact connected component is `d`-thin over every
field. -/
theorem isThin_of_chartedSpace (K : Type u) [Field K] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X] [T2Space X] {d : ℕ}
    (hd : finrank ℝ E = d) (h : ∀ x : X, ¬ IsCompact (connectedComponent x)) : IsThin K d X := by
  intro U q hq
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace E X
  refine TauCeti.isZero_singularHomology_of_forall_not_isCompact_connectedComponent (E := E)
    (M := U) (ModuleCat.of K K) hd (fun x hx => h x ?_) hq
  rw [← isCompact_connectedComponent_of_opens U.isOpen x hx]
  exact hx.image continuous_subtype_val

/-- **Real normed spaces of dimension `d ≥ 1` are `d`-thin** over every field. -/
theorem isThin_normedSpace (K : Type u) [Field K] (E : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ} (hd : finrank ℝ E = d) (hd0 : 0 < d) :
    IsThin K d E := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (hd ▸ hd0)
  have : PreconnectedSpace E := ⟨Convex.isPreconnected (convex_univ (𝕜 := ℝ))⟩
  refine isThin_of_chartedSpace K (E := E) hd fun x hx => ?_
  rw [PreconnectedSpace.connectedComponent_eq_univ] at hx
  have : NoncompactSpace E := NormedSpace.noncompactSpace ℝ E
  exact noncompact_univ E hx

end TopComb.ShatterHelly
