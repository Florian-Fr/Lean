module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TopComb.Hom.Neighborhood
public import TopComb.Index.Invariants
public import TopComb.Index.LovaszComplex

/-!
# The common-neighbour map of the neighbourhood complex

For a finite graph, possibly with loops, given by a symmetric relation `r`, let `N(A)` be the set of
common neighbours of a set `A` of vertices. On the faces of the neighbourhood complex `N(G)`
(`TopComb.relNeighborhoodPre r`) this map reverses inclusion, so it induces a simplicial map `Δ(N)`
from the barycentric subdivision `Bd N(G)` to itself (`TopComb.commonNeighborsMap`).

* `commonNeighborsMap_comp_comp`: `Δ(N)³ = Δ(N)`, so `Δ(N)` is an involution on its image. The image
  in the realization is `commonNeighborsImage r`, with the action of `ℤˣ` in which `-1` acts by
  `Δ(N)`.
* `isFreeAction_commonNeighborsImage_iff`: this action is free if and only if the graph has no
  loops.

For simple graphs the image of `Δ(N)` is the Lovász complex of `TopComb.Index.LovaszComplex`, where
the case of a graph without loops is treated.

## References

* L. Lovász, *Kneser's conjecture, chromatic number, and homotopy*, J. Combin. Theory Ser. A 25
  (1978), 319–324.
* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 17.3.2, pp. 302–303.
-/

@[expose] public section

noncomputable section

open Finset AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex.SimplicialMap

namespace TopComb

variable {V : Type*} [Fintype V] (r : V → V → Prop)

/-- The set `N(A)` of the common neighbours of `A` for a relation `r` on a finite set. -/
def commonNeighbors [DecidableRel r] (A : Finset V) : Finset V :=
  univ.filter fun w => ∀ a ∈ A, r a w

section Decidable

variable [DecidableRel r] {r}

/-- A vertex is in `N(A)` if and only if it is a neighbour of every element of `A`. -/
@[simp] theorem mem_commonNeighbors {A : Finset V} {w : V} :
    w ∈ commonNeighbors r A ↔ ∀ a ∈ A, r a w := by simp [commonNeighbors]

/-- The map `N` reverses inclusion. -/
theorem commonNeighbors_anti {A B : Finset V} (h : A ⊆ B) :
    commonNeighbors r B ⊆ commonNeighbors r A :=
  fun _ hw => mem_commonNeighbors.2 fun a ha => mem_commonNeighbors.1 hw a (h ha)

variable [Std.Symm r]

/-- `A ⊆ N(N(A))`. -/
theorem subset_commonNeighbors_commonNeighbors (A : Finset V) :
    A ⊆ commonNeighbors r (commonNeighbors r A) :=
  fun a ha => mem_commonNeighbors.2 fun _ hw =>
    Std.Symm.symm _ _ (mem_commonNeighbors.1 hw a ha)

/-- `N(N(N(A))) = N(A)`. -/
theorem commonNeighbors_commonNeighbors_commonNeighbors (A : Finset V) :
    commonNeighbors r (commonNeighbors r (commonNeighbors r A)) = commonNeighbors r A :=
  Subset.antisymm (commonNeighbors_anti (subset_commonNeighbors_commonNeighbors A))
    (subset_commonNeighbors_commonNeighbors _)

/-- If `A` is a simplex of the neighbourhood complex, then so is `N(A)`. -/
theorem commonNeighbors_mem {A : Finset V} (hA : A ∈ relNeighborhoodPre r) :
    commonNeighbors r A ∈ relNeighborhoodPre r := by
  obtain ⟨⟨a, ha⟩, w, hw⟩ := hA
  exact ⟨⟨w, mem_commonNeighbors.2 hw⟩, a, fun b hb =>
    Std.Symm.symm _ _ (mem_commonNeighbors.1 hb a ha)⟩

variable (r)

/-- The map `N` on the faces of the neighbourhood complex. -/
def commonNeighborsFace (A : Face (relNeighborhoodPre r)) : Face (relNeighborhoodPre r) :=
  ⟨commonNeighbors r A.1, commonNeighbors_mem A.2⟩

/-- The set of vertices of the face `N(A)`. -/
@[simp] theorem coe_commonNeighborsFace (A : Face (relNeighborhoodPre r)) :
    (commonNeighborsFace r A).1 = commonNeighbors r A.1 := rfl

/-- The map `N` reverses the inclusion of faces. -/
theorem commonNeighborsFace_antitone : Antitone (commonNeighborsFace r) :=
  fun _ _ h => commonNeighbors_anti h

/-- `N³ = N` on the faces. -/
theorem commonNeighborsFace_cube (A : Face (relNeighborhoodPre r)) :
    commonNeighborsFace r (commonNeighborsFace r (commonNeighborsFace r A)) =
      commonNeighborsFace r A :=
  Subtype.ext (commonNeighbors_commonNeighbors_commonNeighbors A.1)

variable [DecidableEq V]

/-- The barycentric subdivision `Bd N(G)` of the neighbourhood complex: the order complex of its
faces. -/
abbrev neighborhoodSubdivision : AbstractSimplicialComplex (Face (relNeighborhoodPre r)) :=
  TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision (relNeighborhoodPre r)

/-- The simplicial map `Δ(N) : Bd N(G) → Bd N(G)` induced by `N`. -/
def commonNeighborsMap :
    SimplicialMap (neighborhoodSubdivision r).toPreAbstractSimplicialComplex
      (neighborhoodSubdivision r).toPreAbstractSimplicialComplex where
  toFun := commonNeighborsFace r
  map_face' _ hs :=
    Lovasz.image_mem_orderComplex_of_antitone (commonNeighborsFace_antitone r) hs

/-- The map `Δ(N)` is `N` on the vertices of `Bd N(G)`. -/
@[simp] theorem commonNeighborsMap_apply (A : Face (relNeighborhoodPre r)) :
    commonNeighborsMap r A = commonNeighborsFace r A := rfl

/-- `Δ(N)³ = Δ(N)`. -/
theorem commonNeighborsMap_comp_comp :
    (commonNeighborsMap r).comp ((commonNeighborsMap r).comp (commonNeighborsMap r)) =
      commonNeighborsMap r :=
  DFunLike.ext _ _ fun A => by
    rw [SimplicialMap.comp_apply, SimplicialMap.comp_apply]
    exact commonNeighborsFace_cube r A

/-- `Δ(N)³ = Δ(N)` for the continuous map of realizations. -/
theorem realizationMap_commonNeighborsMap_cube
    (x : (neighborhoodSubdivision r).Realization) :
    (commonNeighborsMap r).realizationMap ((commonNeighborsMap r).realizationMap
      ((commonNeighborsMap r).realizationMap x)) = (commonNeighborsMap r).realizationMap x := by
  have h := congrArg (fun f => f.realizationMap x) (commonNeighborsMap_comp_comp r)
  simpa only [SimplicialMap.realizationMap_comp, ContinuousMap.comp_apply] using h

/-- The image of `Δ(N)` in the realization of `Bd N(G)`. -/
def commonNeighborsImage : Set (neighborhoodSubdivision r).Realization :=
  Set.range (commonNeighborsMap r).realizationMap

/-- The map `Δ(N)` restricted to its image. -/
def commonNeighborsInvolution (x : commonNeighborsImage r) : commonNeighborsImage r :=
  ⟨(commonNeighborsMap r).realizationMap x.1, x.1, rfl⟩

/-- The map `Δ(N)` is an involution on its image. -/
theorem commonNeighborsInvolution_involutive :
    Function.Involutive (commonNeighborsInvolution r) := by
  rintro ⟨_, x, rfl⟩
  exact Subtype.ext (realizationMap_commonNeighborsMap_cube r x)

/-- The action of `ℤ₂` on the image of `Δ(N)`, in which `-1` acts by `Δ(N)`. -/
instance : MulAction ℤˣ (commonNeighborsImage r) :=
  Z2.ofInvolution _ (commonNeighborsInvolution_involutive r)

/-- The element `-1` acts on the image of `Δ(N)` by `Δ(N)`. -/
theorem coe_neg_one_smul_commonNeighborsImage (x : commonNeighborsImage r) :
    (((-1 : ℤˣ) • x : commonNeighborsImage r) : (neighborhoodSubdivision r).Realization) =
      (commonNeighborsMap r).realizationMap x.1 :=
  congrArg Subtype.val (Z2.ofInvolution_neg_one_smul (commonNeighborsInvolution_involutive r) x)

instance : ContinuousConstSMul ℤˣ (commonNeighborsImage r) :=
  Z2.continuousConstSMul_ofInvolution _
    (((commonNeighborsMap r).realizationMap.continuous.comp continuous_subtype_val).subtype_mk _)

variable {r}

/-- If `Δ(N)` has a fixed point, then the graph has a loop: the smallest set `A` of the chain that
carries the point satisfies `A ⊆ N(A)`. -/
theorem exists_loop_of_realizationMap_eq {x : (neighborhoodSubdivision r).Realization}
    (hx : (commonNeighborsMap r).realizationMap x = x) : ∃ v, r v v := by
  have hs := support_mem _ x
  obtain ⟨hne, -⟩ := mem_orderComplex_iff.1 hs
  -- `N` maps the chain onto itself
  have hsub : x.1.support ⊆ x.1.support.image (commonNeighborsFace r) := by
    have h1 : (Finsupp.mapDomain (commonNeighborsMap r) x.1).support = x.1.support := by
      rw [← SimplicialMap.realizationMap_val, hx]
    have h2 := Finsupp.mapDomain_support (f := commonNeighborsMap r) (s := x.1)
    rw [h1] at h2
    exact h2
  have himg := eq_of_subset_of_card_le hsub card_image_le
  obtain ⟨A, hA, hmin⟩ := x.1.support.exists_minimal hne
  have hNA : commonNeighborsFace r A ∈ x.1.support := by
    rw [himg]
    exact mem_image_of_mem _ hA
  have hle : A ≤ commonNeighborsFace r A :=
    (le_or_le_of_mem_orderComplex hs hA hNA).elim id fun h => hmin hNA h
  obtain ⟨a, ha⟩ := A.2.1
  exact ⟨a, mem_commonNeighbors.1 (hle ha) a ha⟩

/-- If `v` has a loop, then `N(N(v)) ⊆ N(v)` are exchanged by `N`, and `Δ(N)` fixes the midpoint of
the corresponding edge of the subdivision. -/
theorem exists_realizationMap_eq_of_loop {v : V} (hv : r v v) :
    ∃ x : (neighborhoodSubdivision r).Realization,
      (commonNeighborsMap r).realizationMap x = x := by
  let S : Face (relNeighborhoodPre r) := ⟨{v}, singleton_mem_relNeighborhoodPre.2 ⟨v, hv⟩⟩
  let B := commonNeighborsFace r S
  let A := commonNeighborsFace r B
  have hvB : S ≤ B := fun a ha => by
    rw [mem_singleton.1 ha]
    exact mem_commonNeighbors.2 fun b hb => by rwa [mem_singleton.1 hb]
  have hAB : A ≤ B := commonNeighborsFace_antitone r hvB
  have hA : commonNeighborsFace r A = B := commonNeighborsFace_cube r S
  have hface : {A, B} ∈ neighborhoodSubdivision r := (pair_mem_orderComplex_iff A B).2 (Or.inl hAB)
  have hmem : (1 / 2 : ℝ) • Finsupp.single A (1 : ℝ) + (1 / 2 : ℝ) • Finsupp.single B (1 : ℝ) ∈
      convexHull ℝ ((({A, B} : Finset (Face (relNeighborhoodPre r))).image
        fun v => Finsupp.single v (1 : ℝ) :
          Finset (Face (relNeighborhoodPre r) →₀ ℝ)) : Set (Face (relNeighborhoodPre r) →₀ ℝ)) :=
    convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨faceInclusion _ ⟨{A, B}, hface⟩ ⟨_, by convert hmem⟩, Subtype.ext ?_⟩
  rw [SimplicialMap.realizationMap_val, faceInclusion_val, Finsupp.mapDomain_add,
    Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single, commonNeighborsMap_apply, commonNeighborsMap_apply, hA, add_comm]

/-- **The action of `ℤ₂` on the image of `Δ(N)` is free if and only if the graph has no loops.** -/
theorem isFreeAction_commonNeighborsImage_iff :
    IsFreeAction ℤˣ (commonNeighborsImage r) ↔ ∀ v, ¬ r v v := by
  constructor
  · intro h v hv
    obtain ⟨x, hx⟩ := exists_realizationMap_eq_of_loop hv
    have h1 := h (g := -1) (x := ⟨x, x, hx⟩)
      (Subtype.ext ((coe_neg_one_smul_commonNeighborsImage r _).trans hx))
    exact absurd h1 (by decide)
  · intro h g x hg
    rcases Int.units_eq_one_or g with rfl | rfl
    · rfl
    · obtain ⟨v, hv⟩ := exists_loop_of_realizationMap_eq (r := r)
        ((coe_neg_one_smul_commonNeighborsImage r x).symm.trans (congrArg Subtype.val hg))
      exact (h v hv).elim

end Decidable

end TopComb
