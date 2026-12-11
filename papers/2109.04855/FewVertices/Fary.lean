module

public import FewVertices.SphereObstruction
public import FewVertices.LeftoverVertex
public import FewVertices.Schlegel
public import FewVertices.Stereographic

@[expose] public section

/-! # Euclidean Fáry theorem on three extra vertices -/

noncomputable section

namespace FewVertices

open TopComb Finset

/-- **Theorem 4, Euclidean part.** An embedding into Euclidean d-space of a
complex on d+3 labels implies an affine embedding into the same space. -/
theorem thm4_euclid {d : ℕ} (K : Cx (d+2)) : EmbedsIn K d ↔ EmbedsLinearly K d := by
  classical
  refine ⟨?_, EmbedsLinearly.embedsIn⟩
  intro h
  have hs := h.embedsInSphere
  rw [← sigmaF_nonfaces K] at hs
  have hn := (thm1 _).mp hs
  obtain ⟨A,hA,B,hB,hd⟩ : ∃ A ∈ nonfaces K, ∃ B ∈ nonfaces K, Disjoint A B := by
    simpa [Set.Intersecting] using hn
  have hsub : K.faces ⊆ (sigmaF ({A,B} : Set _)).faces := by
    rw [← sigmaF_nonfaces K]
    apply sigmaF_antitone
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact hA
    · exact hB
  by_cases hc : A ∪ B = univ
  · have hp : K ≠ sigmaF ({A,B} : Set _) := by
      rintro rfl
      exact not_embeds_euclid_of_homeomorph_sphere
        (twoBlocksSphereHomeomorph hA.1 hB.1 hd hc) h
    exact embedsLinearly_of_proper_twoBlocks K hd hc hsub hp
  · have hleft : ∃ v, v ∉ A ∪ B := by
      by_contra! ha
      exact hc (eq_univ_of_forall ha)
    obtain ⟨r,hr⟩ := hleft
    simp only [mem_union, not_or] at hr
    exact embedsLinearly_of_leftover K hd hA.1 hB.1 hA.2 hB.2 hr.1 hr.2

end FewVertices
