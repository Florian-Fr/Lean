module

public import TopComb.MatroidBorsuk.Distance
public import TopComb.MatroidGeometry.PolytopeDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TopComb.Polytope.Image
import TopComb.MetricEmbeddings.EuclideanPointSets

/-! # Indicator vectors, dimension, and equidistant families of bases -/

@[expose] public section

namespace TopComb.MatroidBorsuk

open Set Matroid TopComb.MatroidGeometry Convex
open scoped Classical symmDiff

variable {α : Type*} [Fintype α] {M : Matroid α}

/-- The number of elements minus the number of components, plus one.
Coordinates outside the ground set contribute one to both counts. -/
noncomputable def budget (M : Matroid α) : ℕ :=
  Fintype.card α - Nat.card (Quotient (componentSetoid M)) + 1

/-- The Borsuk property of a finite matroid. -/
def HasProperty (M : Matroid α) : Prop := number M ≤ budget M

/-- The indicator vector of a basis, with the Euclidean metric. -/
noncomputable def point (A : Bases M) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 (setVec A.val)

/-- The Euclidean matroid polytope. -/
noncomputable def polytope (M : Matroid α) : Set (EuclideanSpace ℝ α) :=
  convexHull ℝ (range (point (M := M)))

theorem point_dist_sq (A B : Bases M) :
    dist (point A) (point B) ^ 2 = (distance A B : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq]
  have h (i) : dist (point A i) (point B i) ^ 2 =
      if i ∈ A.val ∆ B.val then (1 : ℝ) else 0 := by
    change dist (setVec A.val i) (setVec B.val i) ^ 2 = _
    by_cases ha : i ∈ A.val <;> by_cases hb : i ∈ B.val <;>
      simp [ha,hb,setVec,Set.symmDiff_def,Real.dist_eq]
  simp_rw [h]
  rw [Finset.sum_boole, distance, Set.ncard_eq_toFinset_card']
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]

theorem budget_eq (M : Matroid α) : budget M = affineDim (polytope M) + 1 := by
  let f : (α → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ α := (WithLp.linearEquiv 2 ℝ _).symm
  have he : polytope M = f.toLinearMap.toAffineMap '' matroidPolytope M := by
    rw [matroidPolytope, familyPolytope, AffineMap.image_convexHull, image_image, polytope]
    congr 1
    ext z
    exact ⟨fun ⟨A,hA⟩ => ⟨A.val,A.property,hA⟩,fun ⟨A,hA,hz⟩ => ⟨⟨A,hA⟩,hz⟩⟩
  rw [he, TopComb.Polytope.affineDim_image_of_injective _ f.injective, budget]
  have := affineDim_matroidPolytope M
  omega

theorem size_equidistant {ι : Type*} [Finite ι] (f : ι → Bases M)
    (h : ∀ i j, i ≠ j → distance (f i) (f j) = 2) : Nat.card ι ≤ budget M := by
  let _ := Fintype.ofFinite ι
  have ha : AffineIndependent ℝ (point ∘ f) := by
    refine TopComb.MetricEmbeddings.affineIndependent_of_dist_eq
      (c := Real.sqrt 2) (by positivity) fun i j hij => ?_
    apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
    simp [point_dist_sq,h i j hij]
  have hs : range (point ∘ f) ⊆ polytope M :=
    range_comp_subset_range _ _ |>.trans (subset_convexHull ℝ _)
  rw [Nat.card_eq_fintype_card, budget_eq, affineDim_def]
  exact ha.card_le_finrank_succ.trans (Nat.succ_le_succ
    (Submodule.finrank_mono (vectorSpan_mono ℝ hs)))

end TopComb.MatroidBorsuk
