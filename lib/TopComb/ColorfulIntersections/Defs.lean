module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic

/-!
# Tverberg partitions of families of sets and the colorful intersection property

* `HasTverbergPartition C k`: the family `C` of sets has a Tverberg partition into `k` parts, that
  is a partition into `k` nonempty parts for which the convex hulls of the unions of the parts have
  a common point.
* `ColorfulIntersectionProperty C`: families `C i` of sets have the colorful intersection property
  if every choice of one set from each family has a common point.

The definitions are those of the introduction of arXiv:2403.14909 (M. G. Dobbins, A. F. Holmsen,
D. Lee, *Colorful intersections and Tverberg partitions*). A family is a map from an index set, so
its members may repeat.
-/

@[expose] public section

open Function Set

namespace TopComb.ColorfulIntersections

variable {ι κ E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The family `C` of sets has a Tverberg partition into `k` parts: a map `φ` onto `Fin k`, whose
fibers are the parts, such that the convex hulls of the unions of the parts have a common point. -/
def HasTverbergPartition (C : ι → Set E) (k : ℕ) : Prop :=
  ∃ φ : ι → Fin k, Surjective φ ∧ (⋂ j, convexHull ℝ (⋃ (v) (_ : φ v = j), C v)).Nonempty

/-- The families `C i` of sets have the colorful intersection property: every choice of one set from
each family has a common point. -/
def ColorfulIntersectionProperty (C : κ → ι → Set E) : Prop :=
  ∀ a : κ → ι, (⋂ i, C i (a i)).Nonempty

/-- The parts of a partition for which the convex hulls of the unions of the parts have a common
point are not empty. -/
theorem hasTverbergPartition_of_nonempty {C : ι → Set E} {k : ℕ} (φ : ι → Fin k)
    (h : (⋂ j, convexHull ℝ (⋃ (v) (_ : φ v = j), C v)).Nonempty) : HasTverbergPartition C k := by
  refine ⟨φ, fun j => ?_, h⟩
  obtain ⟨y, hy⟩ := h
  obtain ⟨x, hx⟩ := convexHull_nonempty_iff.1 ⟨y, mem_iInter.1 hy j⟩
  obtain ⟨v, hv, -⟩ := mem_iUnion₂.1 hx
  exact ⟨v, hv⟩

/-- A Tverberg partition of a family is one of every family of larger sets. -/
theorem HasTverbergPartition.mono {C D : ι → Set E} {k : ℕ} (h : HasTverbergPartition C k)
    (hCD : ∀ v, C v ⊆ D v) : HasTverbergPartition D k := by
  obtain ⟨φ, hφ, y, hy⟩ := h
  exact ⟨φ, hφ, y, mem_iInter.2 fun j =>
    convexHull_mono (iUnion₂_mono fun v _ => hCD v) (mem_iInter.1 hy j)⟩

/-- The image of a Tverberg partition under an affine map is a Tverberg partition. -/
theorem HasTverbergPartition.image {C : ι → Set E} {k : ℕ} (h : HasTverbergPartition C k)
    (f : E →ᵃ[ℝ] F) : HasTverbergPartition (fun v => f '' C v) k := by
  obtain ⟨φ, hφ, y, hy⟩ := h
  refine ⟨φ, hφ, f y, mem_iInter.2 fun j => ?_⟩
  have h := mem_image_of_mem f (mem_iInter.1 hy j)
  rwa [f.image_convexHull, image_iUnion₂] at h

/-- A family with a nonempty member has the partition into one part. -/
theorem hasTverbergPartition_one {C : ι → Set E} {v : ι} (h : (C v).Nonempty) :
    HasTverbergPartition C 1 := by
  obtain ⟨y, hy⟩ := h
  exact hasTverbergPartition_of_nonempty (fun _ => 0) ⟨y, mem_iInter.2 fun j =>
    subset_convexHull ℝ _ (mem_iUnion₂.2 ⟨v, Subsingleton.elim _ _, hy⟩)⟩

omit [AddCommGroup E] [Module ℝ E] in
/-- Families of sets with the colorful intersection property consist of nonempty sets. -/
theorem ColorfulIntersectionProperty.nonempty {C : κ → ι → Set E}
    (h : ColorfulIntersectionProperty C) (i : κ) (v : ι) : (C i v).Nonempty := by
  obtain ⟨y, hy⟩ := h fun _ => v
  exact ⟨y, mem_iInter.1 hy i⟩

omit [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] in
/-- The colorful intersection property passes to the images under a map. -/
theorem ColorfulIntersectionProperty.image {C : κ → ι → Set E}
    (h : ColorfulIntersectionProperty C) (f : E → F) :
    ColorfulIntersectionProperty fun i v => f '' C i v := fun a => by
  obtain ⟨y, hy⟩ := h a
  exact ⟨f y, mem_iInter.2 fun i => mem_image_of_mem f (mem_iInter.1 hy i)⟩

end TopComb.ColorfulIntersections
