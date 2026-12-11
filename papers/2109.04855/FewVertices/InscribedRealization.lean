module

public import FewVertices.Defs
public import FewVertices.SupportingSlice
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Strict.Extreme

/-! # Realizations as subcomplexes of inscribed polytopes -/

@[expose] public section
noncomputable section
namespace FewVertices
open Set TopComb Metric

/-- A full-dimensional inscribed polytope containing the labeled complex on its boundary. Each
simplex is affinely independent and is cut out by a strict supporting functional on the finite
vertex set. The vertices of the complex may form a subset of the polytope vertices. -/
structure InscribedRealization {N : ℕ} (K : Cx N) (r : ℕ) where
  vertices : Finset (Point r)
  position : Fin (N+1) → Point r
  sphere_mem : ∀ v ∈ vertices, ‖v‖ = 1
  full : affineSpan ℝ (vertices : Set (Point r)) = ⊤
  labels : MapsTo position {v | {v} ∈ K.faces} vertices
  injective : InjOn position {v | {v} ∈ K.faces}
  independent : ∀ s ∈ K.faces, AffineIndependent ℝ (fun v : s => position v)
  supports : ∀ s ∈ K.faces, ∃ f : Point r →ₗ[ℝ] ℝ,
    (∀ v ∈ s, f (position v) = 1) ∧
    (∀ z ∈ vertices, z ∉ position '' (s : Set (Fin (N+1))) → f z < 1) ∧ ∃ z ∈ vertices, f z < 1

namespace InscribedRealization
variable {N r : ℕ} {K : Cx N} (P : InscribedRealization K r)

/-- The whole hull lies in the supporting halfspace, and the simplex equals its hyperplane
section. The strict inequality at a polytope vertex makes it a proper section. -/
theorem face_eq_slice (s : Finset (Fin (N+1))) (hs : s ∈ K.faces) :
    ∃ f : Point r →ₗ[ℝ] ℝ, convexHull ℝ (P.position '' (s : Set (Fin (N+1)))) =
      convexHull ℝ (P.vertices : Set (Point r)) ∩ {z | f z = 1} ∧
      (∀ z ∈ convexHull ℝ (P.vertices : Set (Point r)), f z ≤ 1) ∧ ∃ z ∈ P.vertices, f z < 1 := by
  classical
  obtain ⟨f, hon, hoff, hlt⟩ := P.supports s hs
  have includes : s.image P.position ⊆ P.vertices := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    exact P.labels (K.down_closed s hs {v} (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty _))
  have h1 : ∀ z ∈ s.image P.position, f z = 1 := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    exact hon v hv
  have hstrict : ∀ z ∈ P.vertices, z ∉ s.image P.position → f z < 1 := by
    simpa only [← Finset.mem_coe, Finset.coe_image] using hoff
  refine ⟨f, ?_, convexHull_le_of_forall_le f (fun z hz => ?_), hlt⟩
  · simpa only [Finset.coe_image] using convexHull_eq_supportingSlice includes f h1 hstrict
  · by_cases ht : z ∈ s.image P.position
    · exact (h1 _ ht).le
    · exact (hstrict _ hz ht).le

/-- Each simplex is an exposed face in Mathlib's convex-set sense. -/
theorem isExposed_face (s : Finset (Fin (N+1))) (hs : s ∈ K.faces) :
    IsExposed ℝ (convexHull ℝ (P.vertices : Set (Point r)))
      (convexHull ℝ (P.position '' (s : Set (Fin (N+1))))) := by
  obtain ⟨f, hslice, hle, _⟩ := P.face_eq_slice s hs
  rintro ⟨a, ha⟩
  obtain ⟨hamem, hfa⟩ := hslice ▸ ha
  refine ⟨f.toContinuousLinearMap, ?_⟩
  rw [hslice]
  ext z
  change (_ ∧ f z = 1) ↔ (_ ∧ ∀ y ∈ _, f y ≤ f z)
  refine ⟨fun h => ⟨h.1, fun y hy => (hle y hy).trans_eq h.2.symm⟩, fun h => ⟨h.1, ?_⟩⟩
  exact le_antisymm (hle _ h.1) (hfa ▸ (h.2 a hamem))

/-- Every listed generator is an extreme point of the polytope. -/
theorem vertex_extreme {v : Point r} (hv : v ∈ P.vertices) :
    v ∈ (convexHull ℝ (P.vertices : Set (Point r))).extremePoints ℝ := by
  have hunit : (P.vertices : Set (Point r)) ⊆ sphere 0 1 :=
    fun z hz => mem_sphere_zero_iff_norm.mpr (P.sphere_mem z hz)
  have hsub := convexHull_min (hunit.trans sphere_subset_closedBall) (convex_closedBall (0 : Point r) 1)
  exact inter_extremePoints_subset_extremePoints_of_subset hsub
    ⟨subset_convexHull ℝ _ hv, StrictConvexSpace.sphere_subset_extremePoints_closedBall 0 1 (hunit hv)⟩

/-- The chosen finite generating set consists of precisely the polytope's extreme points. -/
theorem extremePoints_eq_vertices : (convexHull ℝ (P.vertices : Set (Point r))).extremePoints ℝ =
    (P.vertices : Set (Point r)) :=
  Set.Subset.antisymm extremePoints_convexHull_subset (fun _ hv => P.vertex_extreme hv)

/-- The affine dimension of the polytope is its claimed ambient dimension. -/
theorem finrank_direction : Module.finrank ℝ (affineSpan ℝ (P.vertices : Set (Point r))).direction = r := by
  rw [P.full, AffineSubspace.direction_top, finrank_top]
  exact finrank_euclideanSpace_fin

/-- Restriction preserves the ambient inscribed polytope. -/
def mono {L : Cx N} (P : InscribedRealization L r) (hKL : K.faces ⊆ L.faces) : InscribedRealization K r where
  vertices := P.vertices
  position := P.position
  sphere_mem := P.sphere_mem
  full := P.full
  labels := P.labels.mono_left fun _ hv => hKL hv
  injective := P.injective.mono fun _ hv => hKL hv
  independent := fun s hs => P.independent s (hKL hs)
  supports := fun s hs => P.supports s (hKL hs)

end InscribedRealization
end FewVertices
