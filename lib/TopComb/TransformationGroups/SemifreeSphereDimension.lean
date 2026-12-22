module

public import TopComb.TransformationGroups.SemifreeSphere
public import PaperLib.Topology.Dimension.NobelingPontryagin
public import PaperLib.Topology.Dimension.LocalDimension

/-!
# A finite-dimensional semifree example

The arms form a finite closed cover, and each arm times the given space is
a product with a compact interval. The covering dimension increases by at
most one.
-/

@[expose] public section

noncomputable section

namespace TopComb.SemifreeSphere

open Topology TopologicalSpace
open scoped Classical unitInterval

variable {G : Type} (Y : Type) [TopologicalSpace Y]

/-- The closed cylinder corresponding to the index `g`. -/
def arm (g : G) : C(Y × I, Space G Y) :=
  ⟨fun p => scale G Y p.2 (endPoint G g, p.1),
    (continuous_scale G Y).comp (continuous_snd.prodMk
      (continuous_const.prodMk continuous_fst))⟩

theorem arm_apply (g : G) (x : Y × I) (i : G) :
    (arm Y g x).1.val i = if i = g then x.2 else 0 := by
  change x.2 * (if i = g then (1 : I) else 0) = _
  split <;> simp

theorem arm_injective (g : G) : Function.Injective (arm Y g) := by
  intro x y h
  refine Prod.ext (congrArg (fun z : Space G Y => z.2) h) ?_
  have he := congrArg (fun z : Space G Y => z.1.val g) h
  simpa only [arm_apply, ↓reduceIte] using he

theorem arm_cover [Nonempty G] : (⋃ g : G, Set.range (arm Y g)) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨g, hg⟩ : ∃ g, ∀ i, i ≠ g → x.1.val i = 0 := by
    by_cases h : ∃ i, x.1.val i ≠ 0
    · obtain ⟨g, hg⟩ := h
      exact ⟨g, fun i hi => (x.1.property i g hi).resolve_right hg⟩
    push Not at h
    exact ⟨Classical.arbitrary _, fun i _ => h i⟩
  refine Set.mem_iUnion.mpr ⟨g, (x.2, x.1.val g), Prod.ext ?_ rfl⟩
  refine Subtype.ext (funext fun i => ?_)
  rw [arm_apply]
  split
  · subst i
    rfl
  exact (hg _ ‹_›).symm

/-- The covering dimension of the space is bounded by the covering
dimension of the fixed subspace plus one. -/
theorem dimension [CompactSpace Y] [T2Space Y] [Finite G] [Nonempty G]
    {n : ℕ} (hY : HasCoveringDimLE Y n) : HasCoveringDimLE (Space G Y) (n + 1) := by
  have he (g : G) : IsClosedEmbedding (arm Y g) :=
    (arm Y g).continuous.isClosedEmbedding (arm_injective Y g)
  exact (locallyFinite_of_finite _).hasCoveringDimLE_of_isClosed_cover
    (fun g => (he g).isClosed_range) (arm_cover Y)
    (fun g => ((he g).isEmbedding.toHomeomorph.hasCoveringDimLE _).mp
      (hY.prod_Icc_of_paracompact 0 1))

theorem sphere_T2 (n : ℕ) : T2Space (TopCat.sphere.{0} n) :=
  inferInstanceAs (T2Space (ULift.{0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))

theorem sphere_compact (n : ℕ) : CompactSpace (TopCat.sphere.{0} n) :=
  inferInstanceAs (CompactSpace (TopCat.diskBoundary.{0} (n + 1)))

attribute [local instance] sphere_T2 sphere_compact

/-- In particular, the example on an `n`-sphere has covering dimension at
most `n+1` for every nonempty finite index set. -/
theorem sphere_dimension (G : Type) [Finite G] [Nonempty G] (n : ℕ) :
    HasCoveringDimLE (Space G (TopCat.sphere.{0} n)) (n + 1) := by
  apply dimension
  exact (Homeomorph.ulift.hasCoveringDimLE n).mpr (hasCoveringDimLE_sphere n)

end TopComb.SemifreeSphere
