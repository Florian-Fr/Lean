module

public import TopComb.DiscreteCohomology.Basic
public import TopComb.RipsOperations.Product
public import TopComb.ProductObstruction.Diagonal

/-! # Cohomology at the initial discrete scale -/

@[expose] public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex TopComb.Persistence TopComb.OperationStability
open TopComb.RipsOperations TopComb.DiscreteCohomology
open scoped Classical TensorProduct

namespace TopComb.ProductObstruction

variable {I X k : Type} [MetricSpace X] [Field k]

/-- In a discrete space the total cohomology is naturally the space of
all functions, including those with infinite support. -/
def functions (k : Type) [Field k] (Z : TopCat) [DiscreteTopology Z] :
    All k Z ≃ₗ[k] (Z → k) := by
  let c := DirectSum.component k ℕ (fun j => H k j Z) 0
  refine (LinearEquiv.ofBijective c ⟨?_, ?_⟩).trans (zeroEquiv k Z)
  · intro x y he
    apply DirectSum.ext_component k
    intro n
    rcases n with _ | n
    · exact he
    · exact (positive k Z (Nat.succ_pos n)).elim _ _
  · intro z
    refine ⟨DirectSum.lof k _ _ 0 z, ?_⟩
    exact DirectSum.of_eq_same (ι := ℕ) (β := fun j => H k j Z) 0 z

/-- Labelled metric space with discrete strict Rips complex at radius one. -/
structure Sites (I X : Type) [MetricSpace X] where
  /-- Indexing of the sites. -/
  label : I ≃ X
  sep : ∀ x y : X, dist x y < 1 → x = y

/-- Realized Rips space at a radius. -/
abbrev VR (X : Type) [MetricSpace X] (r : ℝ) := (openRips X).obj r

/-- Image at the given radius. -/
abbrev Img (P : TotalOperation k) (X : Type) [MetricSpace X] (r : ℝ) :=
  LinearMap.range (P.app (VR X r))

namespace Sites

variable (s : Sites I X)

include s in
theorem bottom : onVertices (strictRips X 1) = ⊥ := by
  apply le_antisymm _ bot_le
  intro σ hσ
  have h := mem_onVertices.mp hσ
  obtain ⟨x, hx⟩ := ((onVertices (strictRips X 1)).isRelLowerSet_faces hσ).1
  refine ⟨x, ?_⟩
  ext y
  rw [Finset.mem_singleton]
  exact ⟨fun hy => Subtype.ext (s.sep _ _ (h.2 _ (Finset.mem_image_of_mem _ hy)
    _ (Finset.mem_image_of_mem _ hx))), fun he => he.symm ▸ hx⟩

include s in
theorem discrete : DiscreteTopology (VR X 1) := by
  change DiscreteTopology (Realization (onVertices (strictRips X 1)))
  rw [s.bottom]
  infer_instance

include s in
theorem onto : Function.Surjective (vertex (onVertices (strictRips X 1))) := by
  rw [s.bottom]
  exact vertex_bot_surjective

/-- Vertex labels for the realized Rips complex at radius one. -/
def vertices : I ≃ VR X 1 :=
  let h (x : X) : x ∈ vertexSet (strictRips X 1) :=
    ⟨Finset.singleton_nonempty _, by simp⟩
  let e : X ≃ vertexSet (strictRips X 1) :=
    ⟨fun x => ⟨x, h x⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  (s.label.trans e).trans (Equiv.ofBijective (vertex (onVertices (strictRips X 1)))
    ⟨vertex_injective _, s.onto⟩)

/-- Natural coordinates on the image in the discrete first level. -/
def coordinates (P : TotalOperation k) : Img P X 1 ≃ₗ[k] (I → k) := by
  letI := s.discrete
  exact ((P.toImage _).symm.trans (functions k _)).trans (LinearEquiv.funCongrLeft k k s.vertices)

theorem coordinate_pull (P : TotalOperation k) (g : VR X 1 ⟶ VR X 1) (x : Img P X 1)
    (i j : I) (h : g (s.vertices i) = s.vertices j) :
    s.coordinates P (P.imageMap g x) i = s.coordinates P x j := by
  let _ := s.discrete
  change zeroEquiv k _ (((P.toImage _).symm (P.imageMap g x)) 0) (s.vertices i) =
    zeroEquiv k _ (((P.toImage _).symm x) 0) (s.vertices j)
  rw [P.fromImage_imageMap]
  exact (zeroEquiv_pull k g _ _).trans (congrArg (zeroEquiv k _ ((P.toImage _).symm x 0)) h)

end Sites

end TopComb.ProductObstruction
