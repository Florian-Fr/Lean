module

public import TopComb.AbstractConvexity.Euclidean
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.LocallyConvex.Separation

/-! # Convexity induced by a Euclidean embedding

The setting of arXiv:1002.0948. A subset `M` uses its inclusion map.
For mixed spaces, the map is the product of the real and integer
coordinate embeddings.
-/

@[expose] public section
noncomputable section
namespace TopComb.MixedHelly

open Finset AbstractConvexity

/-- Real coordinate space. -/
abbrev R (n : ℕ) := Fin n → ℝ

variable {X E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The trace of ordinary convexity. -/
abbrev geom (f : X → E) :=
  comap (Convex.ConvexStructure.ofModule E).toClosureSpace f

/-- Helly number, taking the value infinity if no finite bound exists. -/
abbrev helly (f : X → E) := hellyNumber (geom f)

/-- Radon number for two disjoint parts. -/
abbrev radon (f : X → E) := (geom f).radonNumber 2

/-- Intersection of a finite family. -/
def common (F : Finset (Set X)) := {x | ∀ A ∈ F, x ∈ A}

theorem common_eq (F : Finset (Set X)) : common F = ⋂₀ (F : Set (Set X)) := rfl

variable {f : X → E} {A : Set X} {F : Finset (Set X)} {h : ℕ}

theorem mem_hull {y : X} : y ∈ (geom f).hull A ↔ f y ∈ convexHull ℝ (f '' A) := by
  rw [geom,hull_comap,Convex.ConvexStructure.ofModule_hull]
  rfl

theorem hull_closed (ha : A ∈ (geom f).sets) {y : X}
    (hy : f y ∈ convexHull ℝ (f '' A)) : y ∈ A :=
  (geom f).hull_min Set.Subset.rfl ha (mem_hull.mpr hy)

theorem trace_mem {B : Set E} (hb : Convex ℝ B) : f ⁻¹' B ∈ (geom f).sets :=
  preimage_mem_comap hb

theorem helly_use {ι : Type*} {s : Finset ι} {U : ι → Set X}
    (hh : HellyBound (geom f) h) (hu : ∀ i ∈ s, U i ∈ (geom f).sets)
    (hsub : ∀ t ⊆ s, #t ≤ h → ∃ x, ∀ i ∈ t, x ∈ U i) :
    ∃ x, ∀ i ∈ s, x ∈ U i := by
  have he (t : Finset ι) :
      (⋂ i ∈ t, U i).Nonempty ↔ ∃ x, ∀ i ∈ t, x ∈ U i := by simp [Set.Nonempty]
  exact (he s).mp (hh.biInter_nonempty hu fun t ht hc => (he t).mpr (hsub t ht hc))

theorem split {S B C : Set X} (hs : B ⊆ S) (ht : C ⊆ S) (hd : Disjoint B C)
    {y : X} (hb : f y ∈ convexHull ℝ (f '' B)) (hc : f y ∈ convexHull ℝ (f '' C)) :
    (geom f).HasRadonPartition 2 S := by
  apply (geom f).hasRadonPartition_two_iff S |>.mpr
  refine ⟨B,S \ B,Set.union_sdiff_cancel hs,Set.disjoint_sdiff_right, y,
    mem_hull.mpr hb,mem_hull.mpr (convexHull_mono ?_ hc)⟩
  exact Set.image_mono (fun _ hx => ⟨ht hx,Set.disjoint_right.mp hd hx⟩)

theorem small_support [FiniteDimensional ℝ E] {p : E} (hp : p ∈ convexHull ℝ (f '' A)) :
    ∃ T : Finset X, ↑T ⊆ A ∧ #T ≤ Module.finrank ℝ E + 1 ∧
      p ∈ convexHull ℝ (f '' (T : Set X)) := by
  classical
  rw [convexHull_eq_union] at hp
  simp only [Set.mem_iUnion,exists_prop] at hp
  obtain ⟨T,ht,hi,hp⟩ := hp
  obtain ⟨U,hu,hinj,he⟩ := exists_subset_injOn_image_eq_of_surjOn T
    (s := A) (f := f) (fun _ hy => ht hy)
  have hc := hi.card_le_finrank_succ
  rw [Fintype.card_coe] at hc
  refine ⟨U,hu,?_,?_⟩
  · rw [← he,card_image_of_injOn hinj] at hc
    exact hc.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  rwa [← coe_image,he]

end TopComb.MixedHelly
