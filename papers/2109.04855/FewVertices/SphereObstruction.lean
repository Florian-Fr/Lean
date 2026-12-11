module

public import FewVertices.Characterization

@[expose] public section

/-! # Nonembedding of a sphere in Euclidean space of the same dimension -/

noncomputable section
namespace FewVertices

open TopComb Finset

/-- For covering blocks, the entire forbidden-pair complex is a sphere. -/
def twoBlocksSphereHomeomorph {d : ℕ} {A B : Finset (Fin (d+3))}
    (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B) (hc : A ∪ B = univ) :
    (sigmaF ({A,B} : Set _)).space ≃ₜ Metric.sphere (0 : Point (d+1)) 1 := by
  rw [← range_twoBlocks]
  apply blockSphereHomeomorph ![A,B] (twoBlocks_nonempty hA hB) (twoBlocks_disjoint hd)
  intro v
  have hv : v ∈ A ∪ B := hc ▸ mem_univ v
  rcases mem_union.mp hv with h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩

theorem not_embeds_euclid_of_homeomorph_sphere {N d : ℕ} {K : Cx N}
    (s : K.space ≃ₜ Metric.sphere (0 : Point (d+1)) 1) : ¬ EmbedsIn K d := by
  classical
  rintro ⟨f,hfc,hfi⟩
  let B := sigmaF ({Finset.univ} : Set (Finset (Fin (d+2))))
  let e : B.space ≃ₜ K.space := (boundarySphereHomeomorph d).trans s.symm
  let g : B.space → Point d := fun x => f (e x)
  have hgc : Continuous g := hfc.domRestrict.comp e.continuous
  have hgi : Function.Injective g :=
    fun _ _ h => e.injective (Subtype.ext (hfi (e _).2 (e _).2 h))
  let G (x : Fin (d+2) → ℝ) := if hx : x ∈ B.space then g ⟨x,hx⟩ else 0
  apply not_embeds_boundary_euclid d
  refine ⟨G, continuousOn_iff_continuous_domRestrict.mpr ?_, ?_⟩
  · simpa [G, Set.domRestrict_def] using hgc
  · intro x hx y hy h
    change x ∈ B.space at hx
    change y ∈ B.space at hy
    have hg : g ⟨x,hx⟩ = g ⟨y,hy⟩ := by simpa [G,hx,hy] using h
    exact congrArg Subtype.val (hgi hg)

end FewVertices
