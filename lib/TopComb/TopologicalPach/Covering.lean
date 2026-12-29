module

public import TopComb.Cohomology.Singular
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
public import TauCeti.AlgebraicTopology.UniversalCover.Compact
public import TauCeti.Geometry.Manifold.Instances.Comap
public import TauCeti.Topology.SeparatedMap

/-! # Vanishing the top pullback through noncompact coverings

Ordinary top cohomology of a connected noncompact manifold vanishes over every field. A map
from a simply connected locally path-connected space into a manifold with infinite fundamental
group lifts to its noncompact universal cover. Thus its pullback on top cohomology is zero,
although the target itself can be closed. -/

@[expose] public section
noncomputable section

open AlgebraicTopology CategoryTheory Module TauCeti TopologicalSpace
open TopComb.Postnikov (H pull pull_comp)

namespace TopComb.TopologicalPach

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Ordinary top cohomology of a connected noncompact manifold vanishes over a field. -/
theorem subsingleton_H_top_noncompact {k : Type} [Field k] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [T2Space Y] [ChartedSpace E Y] [PreconnectedSpace Y] [NoncompactSpace Y]
    {d : ℕ} (hd : finrank ℝ E = d) : Subsingleton (H Y (ModuleCat.of k k) d) := by
  have hh := TauCeti.isZero_singularHomology_of_noncompactSpace
    (M := Y) (E := E) (ModuleCat.of k k) hd le_rfl
  have hs := ModuleCat.subsingleton_of_isZero hh
  exact ((TopCat.of Y).singularCohomologyDualEquiv (k := k) d).toEquiv.subsingleton

/-- Lifting a continuous map through a surjective covering, from a simply connected locally
path-connected space. -/
theorem exists_cover_lift [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {Z : Type} [TopologicalSpace Z] {p : Z → Y} (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) (f : C(X,Y)) :
    ∃ g : C(X,Z), (⟨p, hp.continuous⟩ : C(Z,Y)).comp g = f := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨z, hz⟩ := hsurj (f x)
  obtain ⟨g, ⟨-, hg⟩, -⟩ := hp.existsUnique_continuousMap_lifts f x z hz
  exact ⟨g, ContinuousMap.ext (congrFun hg)⟩

/-- A map into a manifold whose universal cover is noncompact has zero top pullback, provided
its domain is simply connected and locally path connected. -/
theorem pull_eq_zero_of_noncompact_cover [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {Z : Type} [TopologicalSpace Z] {p : Z → Y} (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) [PreconnectedSpace Z] [NoncompactSpace Z]
    {k : Type} [Field k] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [T2Space Y] [ChartedSpace E Y] {d : ℕ}
    (hd : finrank ℝ E = d) (f : C(X,Y)) (u : H Y (ModuleCat.of k k) d) :
    pull f (ModuleCat.of k k) d u = 0 := by
  let : T2Space Z := hp.t2Space
  let : ChartedSpace E Z := hp.isLocalHomeomorph.chartedSpaceComap
  have hZ := subsingleton_H_top_noncompact (Y := Z) (k := k) hd
  obtain ⟨g, rfl⟩ := exists_cover_lift hp hsurj f
  rw [pull_comp, Subsingleton.elim (pull (⟨p,hp.continuous⟩ : C(Z,Y)) (ModuleCat.of k k) d u) 0,
    map_zero]

/-- In particular, an infinite fundamental group forces the top pullback to vanish for all
maps from a simply connected locally path-connected domain. The universal cover is equipped
with the pulled-back manifold charts, so the noncompact-manifold theorem applies there. -/
theorem pull_eq_zero_of_infinite_fundamentalGroup [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace Y]
    [SemilocallySimplyConnectedSpace Y] [PathConnectedSpace Y]
    {k : Type} [Field k] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [T2Space Y] [ChartedSpace E Y] {d : ℕ}
    (hd : finrank ℝ E = d) (y : Y) [Infinite (FundamentalGroup Y y)]
    (f : C(X,Y)) (u : H Y (ModuleCat.of k k) d) :
    pull f (ModuleCat.of k k) d u = 0 := by
  let : NoncompactSpace (UniversalCover y) := not_compactSpace_iff.1 (fun h => by
    let : CompactSpace (UniversalCover y) := h
    let := UniversalCover.finite_fundamentalGroup_of_compactSpace y
    exact not_finite (FundamentalGroup Y y))
  exact pull_eq_zero_of_noncompact_cover (UniversalCover.isCoveringMap y)
    UniversalCover.proj_surjective hd f u

end TopComb.TopologicalPach
