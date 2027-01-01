module

public import TopComb.ProductObstruction.Initial

/-! # Projections at scales where the components are simplices -/

@[expose] public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex TopComb.Persistence TopComb.OperationStability
open TopComb.RipsOperations TopComb.DiscreteCohomology
open scoped Classical TensorProduct

namespace TopComb.ProductObstruction

variable {I X k : Type} [MetricSpace X] [Field k]

namespace Sites

/-- A level with simplex components collapsed to chosen representatives. -/
structure Stage (s : Sites I X) (r : ℝ) (c : I → I) : Prop where
  le : 1 ≤ r
  idem : ∀ i, c (c i) = c i
  spec : ∀ i j, dist (s.label i) (s.label j) < r ↔ c i = c j

variable {s : Sites I X} {r : ℝ} {c : I → I}

/-- Representative in the original metric space. -/
def rep (s : Sites I X) (c : I → I) (x : X) := s.label (c (s.label.symm x))

namespace Stage

variable (h : Stage s r c)
include h

theorem close (x y : X) : dist x y < r ↔ s.rep c x = s.rep c y := by
  simpa [rep] using h.spec (s.label.symm x) (s.label.symm y)

theorem idempotent (x : X) : s.rep c (s.rep c x) = s.rep c x := by
  simp [rep, h.idem]

theorem maps (σ) (hσ : σ ∈ strictRips X r) :
    Finset.image (s.rep c) σ ∈ strictRips X 1 := by
  refine ⟨hσ.1.image _, ?_⟩
  intro x hx y hy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  rw [(h.close u v).mp (hσ.2 u hu v hv), dist_self]
  exact zero_lt_one

theorem maps' (σ) (hσ : σ ∈ strictRips X r) :
    Finset.image (s.rep c) σ ∈ strictRips X r :=
  monotone_strictRips X h.le (h.maps _ hσ)

theorem contiguous (σ) (hσ : σ ∈ strictRips X r) :
    Finset.image (s.rep c) σ ∪ Finset.image id σ ∈ strictRips X r := by
  rw [Finset.image_id]
  refine ⟨hσ.1.mono Finset.subset_union_right, ?_⟩
  intro x hx y hy
  have aux (z) (hz : z ∈ σ.image (s.rep c) ∪ σ) : ∃ i ∈ σ, s.rep c z = s.rep c i := by
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨u, hu, h.idempotent _⟩
    exact ⟨z, hz, rfl⟩
  obtain ⟨i, hi, ei⟩ := aux x hx
  obtain ⟨j, hj, ej⟩ := aux y hy
  rw [h.close, ei, ej, ← h.close]
  exact hσ.2 i hi j hj

end Stage

/-- The map of realizations taking each component to its representative. -/
def back (h : Stage s r c) : VR X r ⟶ VR X 1 := realizationHom (s.rep c) h.maps

/-- The forward inclusion of Rips complexes. -/
abbrev inc (X : Type) [MetricSpace X] {r : ℝ} (hr : 1 ≤ r) : VR X 1 ⟶ VR X r :=
  (openRips X).map (homOfLE hr)

theorem back_inc_homotopy (h : Stage s r c) :
    ContinuousMap.Homotopic (back h ≫ inc X h.le).hom (𝟙 (VR X r) : VR X r ⟶ VR X r).hom := by
  let hi := image_id_mem_of_le (strictRips X) (monotone_strictRips X) (le_refl r)
  let hj := image_id_mem_of_le (strictRips X) (monotone_strictRips X) h.le
  have he : back h ≫ inc X h.le = realizationHom (s.rep c) h.maps' :=
    realizationHom_comp h.maps hj h.maps' rfl
  have hc : PreAbstractSimplicialComplex.AreContiguous (onVerticesMap (s.rep c) h.maps')
      (onVerticesMap id hi) := by
    intro σ hσ
    rw [mem_onVertices] at hσ ⊢
    have ht := h.contiguous _ hσ
    rw [Finset.image_image, Finset.image_image] at ht
    rw [Finset.image_union, Finset.image_image, Finset.image_image]
    exact ht
  rw [he]
  have eq : 𝟙 (VR X r) = realizationHom id hi := (realizationHom_id hi).symm
  rw [eq]
  exact ⟨hc.realizationHomotopy⟩

theorem inc_back_vertex (h : Stage s r c) (i : I) :
    (inc X h.le ≫ back h) (s.vertices i) = s.vertices (c i) := by
  let hj := image_id_mem_of_le (strictRips X) (monotone_strictRips X) h.le
  have hf : ∀ σ ∈ strictRips X 1, σ.image (s.rep c) ∈ strictRips X 1 :=
    fun _ hσ => h.maps _ (monotone_strictRips X h.le hσ)
  have he : inc X h.le ≫ back h = realizationHom (s.rep c) hf :=
    realizationHom_comp hj h.maps hf rfl
  rw [he]
  let v (j : I) : vertexSet (strictRips X 1) :=
    ⟨s.label j, ⟨Finset.singleton_nonempty _, by simp⟩⟩
  change (onVerticesMap (s.rep c) hf).realizationMap (vertex _ (v i)) = vertex _ (v (c i))
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex]
  exact congrArg (vertex _) (Subtype.ext (by simp [rep, v]))

end Sites

end TopComb.ProductObstruction
