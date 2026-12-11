module

public import FewVertices.Obstruction
public import FewVertices.BlockSphere
public import FewVertices.Matching
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! # The sphere embedding criterion and the matching-number bound -/

noncomputable section

namespace FewVertices

open TopComb Finset

variable {d N : ℕ}

/-- The two forbidden blocks listed as a family indexed by `Fin 2`. -/
theorem range_twoBlocks {α : Type*} (a b : α) :
    Set.range (![a,b] : Fin 2 → α) = ({a,b} : Set α) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

theorem twoBlocks_nonempty {α : Type*} {A B : Finset α} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∀ i : Fin 2, ((![A,B] : Fin 2 → Finset α) i).Nonempty := by
  intro i
  fin_cases i
  · exact hA
  · exact hB

theorem twoBlocks_disjoint {α : Type*} {A B : Finset α} (h : Disjoint A B) :
    Pairwise (fun i j : Fin 2 => Disjoint (![A,B] i) (![A,B] j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h
  · exact h.symm
  · exact (hij rfl).elim

/-- If a complex is contained in the forbidden-pair model, it inherits its geodesic embedding. -/
theorem embedsGeodesically_of_twoBlocks (K : Cx (d+2)) {A B : Finset (Fin (d+3))}
    (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B)
    (hs : K.faces ⊆ (sigmaF ({A,B} : Set _)).faces) : EmbedsGeodesically K d := by
  have h := embeds_blocks_of_le (D := d) ![A,B] (twoBlocks_nonempty hA hB) (twoBlocks_disjoint hd) (by omega)
  rw [range_twoBlocks] at h
  exact h.mono hs

/-- The matching-number bound in Lemma 8, including an empty realization. -/
theorem lemma8 {F : Set (Finset (Fin (N+1)))} :
    EmbedsGeodesically (sigmaF F) (N+1-matchingNumber F-1) := by
  by_cases he : ∅ ∈ F
  · exact EmbedsGeodesically.of_space_empty (sigmaF_space_empty he) _
  · obtain ⟨S,hne,hdisj,hS⟩ := exists_matchingBlocks F he
    exact (embeds_blocks S hne hdisj).mono (sigmaF_antitone hS)

/-- Failure of intersection supplies either the empty forbidden set or two
disjoint nonempty forbidden sets. -/
theorem geodesic_of_not_intersecting {F : Set (Finset (Fin (d+3)))} (hF : ¬ F.Intersecting) :
    EmbedsGeodesically (sigmaF F) d := by
  classical
  by_cases he : ∅ ∈ F
  · exact EmbedsGeodesically.of_space_empty (sigmaF_space_empty he) d
  · obtain ⟨A,hA,B,hB,hd⟩ : ∃ A ∈ F, ∃ B ∈ F, Disjoint A B := by
      simpa [Set.Intersecting] using hF
    have hnA : A.Nonempty := nonempty_iff_ne_empty.mpr fun h => he (h ▸ hA)
    have hnB : B.Nonempty := nonempty_iff_ne_empty.mpr fun h => he (h ▸ hB)
    apply embedsGeodesically_of_twoBlocks _ hnA hnB hd
    apply sigmaF_antitone
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact hA
    · exact hB

/-- **Theorem 1.** The forbidden-face complex on `d+3` labels embeds into the
d-sphere precisely when the forbidden family is non-intersecting. -/
theorem thm1 (F : Set (Finset (Fin (d+3)))) :
    EmbedsInSphere (sigmaF F) d ↔ ¬ F.Intersecting :=
  ⟨fun h hF => not_embeds_of_intersecting hF h,
    fun h => (geodesic_of_not_intersecting h).embedsInSphere⟩

/-- **Theorem 4, spherical part.** A topological embedding on `d+3` labels
can be realized with geodesically convex faces. -/
theorem thm4_sphere (K : Cx (d+2)) : EmbedsInSphere K d ↔ EmbedsGeodesically K d := by
  constructor
  · intro h
    rw [← sigmaF_nonfaces K] at h ⊢
    exact geodesic_of_not_intersecting ((thm1 _).mp h)
  · exact EmbedsGeodesically.embedsInSphere

end FewVertices
