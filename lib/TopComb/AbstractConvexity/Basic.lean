module

public import Mathlib.Data.Fintype.EquivFin
public import PaperLib.Analysis.AbstractConvexity.ClosureSpace

/-!
# Convexity spaces

A *convexity space* is a set `X` with a family of subsets, the *convex sets*, that contains `∅` and
`X` and is closed under intersections. In this library it is a
`C : Convex.ClosureSpace X` (vendored from `PaperLib`), and a set `A` is convex if `A ∈ C.sets`.
The *hull* of a set is `C.hull S`. No closure under unions of chains is assumed. This module
contains general lemmas for finite families of points and of convex sets, and the convexity that a
map induces on its domain.

* `TopComb.AbstractConvexity.image_hull_subset`: a convex set that contains the points `x i`,
  `i ∈ S`, contains their hull.
* `TopComb.AbstractConvexity.biInter_mem`: intersections of subfamilies of convex sets are convex.
* `TopComb.AbstractConvexity.comap`: the convexity on `Y` whose convex sets are the preimages of the
  convex sets under a map `f : Y → X`. For an inclusion these are the traces of the convex sets, for
  example the convex lattice sets for `ℤ^d ⊆ ℝ^d`.
* `TopComb.AbstractConvexity.hull_comap`: the hull of `S` for the induced convexity is the preimage
  of the hull of `f '' S`.

## References

* M. L. J. van de Vel, *Theory of convex structures*, North-Holland, 1993.
-/

@[expose] public section

namespace TopComb.AbstractConvexity

variable {X Y ι : Type*} (C : Convex.ClosureSpace X)

/-- A convex set that contains the points `x i`, `i ∈ S`, contains their hull. -/
theorem image_hull_subset {x : ι → X} {S : Set ι} {A : Set X} (hA : A ∈ C.sets)
    (h : ∀ i ∈ S, x i ∈ A) : C.hull (x '' S) ⊆ A :=
  C.hull_min (Set.image_subset_iff.2 h) hA

/-- The intersection of a subfamily of a family of convex sets is convex. -/
theorem biInter_mem {U : ι → Set X} {s : Set ι} (hU : ∀ i ∈ s, U i ∈ C.sets) :
    (⋂ i ∈ s, U i) ∈ C.sets :=
  C.iInter_mem fun i => C.iInter_mem (hU i)

/-- The convexity on `Y` induced by a map `f : Y → X`: the convex sets are the preimages of the
convex sets of `X`. If `f` is the inclusion of a subset, these are the traces on the subset. -/
def comap (f : Y → X) : Convex.ClosureSpace Y where
  sets := (f ⁻¹' ·) '' C.sets
  empty_mem := ⟨∅, C.empty_mem, Set.preimage_empty⟩
  univ_mem := ⟨Set.univ, C.univ_mem, Set.preimage_univ⟩
  sInter_mem D hD := by
    refine ⟨⋂₀ {A ∈ C.sets | f ⁻¹' A ∈ D}, C.sInter_mem fun A hA => hA.1, ?_⟩
    ext y
    simp only [Set.mem_preimage, Set.mem_sInter]
    refine ⟨fun h B hB => ?_, fun h A hA => h _ hA.2⟩
    obtain ⟨A, hA, rfl⟩ := hD hB
    exact h A ⟨hA, hB⟩

variable {C}

/-- The convex sets of the induced convexity are the preimages of convex sets. -/
theorem mem_sets_comap {f : Y → X} {B : Set Y} :
    B ∈ (comap C f).sets ↔ ∃ A ∈ C.sets, f ⁻¹' A = B := Iff.rfl

/-- Preimages of convex sets are convex for the induced convexity. -/
theorem preimage_mem_comap {f : Y → X} {A : Set X} (hA : A ∈ C.sets) :
    f ⁻¹' A ∈ (comap C f).sets := ⟨A, hA, rfl⟩

variable (C) in
/-- The hull for the induced convexity is the preimage of the hull of the image. -/
theorem hull_comap (f : Y → X) (S : Set Y) : (comap C f).hull S = f ⁻¹' C.hull (f '' S) := by
  refine ((comap C f).hull_min (fun y hy => C.subset_hull _ (Set.mem_image_of_mem f hy))
    (preimage_mem_comap (C.hull_mem _))).antisymm fun y hy => ?_
  obtain ⟨A, hA, hAS⟩ := (comap C f).hull_mem S
  rw [← hAS]
  refine C.hull_min (Set.image_subset_iff.2 ?_) hA hy
  exact ((comap C f).subset_hull S).trans_eq hAS.symm

end TopComb.AbstractConvexity
