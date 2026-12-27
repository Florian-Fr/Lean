module

public import TopComb.Polytopes.FaceLattice

/-!
# Lecture 2: the face lattice

G. M. Ziegler, *Lectures on Polytopes*, Section 2.2, pp. 55–58.

`TopComb.Polytopes.FaceLattice P` is the set of all faces of `P`, with `∅` and `P`, ordered by
inclusion. `TopComb.Polytopes.faceRank F` is `dim F + 1` for a nonempty face `F`, and the rank of
the empty face is `0`.
-/

public section

open Set Convex TopComb.Polytopes

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- **Theorem 2.7(i)** (p. 57). The faces of a polytope form a finite lattice, in which the meet of
two faces is their intersection. It is graded by the rank `dim F + 1`: the rank is strictly
increasing, and it increases by one from a face to a face that covers it. The empty face has the
rank `0`, and a nonempty polytope has the rank `dim P + 1` in its face lattice. -/
theorem theorem_2_7_i (hP : IsPolytope P) :
    Finite (FaceLattice P) ∧
      (∀ F G : FaceLattice P, ∃ H : FaceLattice P, H.1 = F.1 ∩ G.1 ∧ IsGLB {F, G} H) ∧
      (∀ F G : FaceLattice P, ∃ H, IsLUB {F, G} H) ∧
      (∀ F G : FaceLattice P, F < G → faceRank F.1 < faceRank G.1) ∧
      (∀ F G : FaceLattice P, F ⋖ G → faceRank G.1 = faceRank F.1 + 1) ∧
      faceRank (∅ : Set E) = 0 ∧ ∀ F : Set E, F.Nonempty → faceRank F = affineDim F + 1 := by
  have : Fact (IsPolytope P) := ⟨hP⟩
  exact ⟨inferInstance, fun F G => ⟨F ⊓ G, rfl, isGLB_pair⟩, fun F G => ⟨F ⊔ G, isLUB_pair⟩,
    fun _ _ h => faceRank_lt hP h, fun _ _ h => faceRank_covBy hP h, faceRank_empty,
    fun _ h => faceRank_of_nonempty h⟩

/-- **Theorem 2.7(ii)** (p. 57). Every interval `[G, F]` of the face lattice of a polytope is the
face lattice of a polytope `Q` of dimension `r(F) - r(G) - 1`, that is, `r(G) + r(Q) = r(F)`. -/
theorem theorem_2_7_ii (hP : IsPolytope P) {G F : FaceLattice P} (hGF : G ≤ F) :
    ∃ (n : ℕ) (Q : Set (EuclideanSpace ℝ (Fin n))), IsPolytope Q ∧
      faceRank G.1 + faceRank Q = faceRank F.1 ∧ Nonempty (Icc G F ≃o FaceLattice Q) :=
  exists_interval hP hGF

/-- **Theorem 2.7(iii)** (p. 57), the diamond property. Every interval of length two in the face
lattice of a polytope has four elements: there are exactly two faces strictly between its ends. -/
theorem theorem_2_7_iii (hP : IsPolytope P) {G F : FaceLattice P} (hGF : G ≤ F)
    (hr : faceRank F.1 = faceRank G.1 + 2) :
    (Icc G F).ncard = 4 ∧ (Ioo G F).ncard = 2 := by
  have : Fact (IsPolytope P) := ⟨hP⟩
  have h4 : (Icc G F).ncard = 4 := isThinPoset_faceLattice G F hGF hr
  refine ⟨h4, ?_⟩
  have hne : G ≠ F := fun h => by rw [h] at hr; omega
  have h : Icc G F = insert G (insert F (Ioo G F)) := by
    rw [← insert_left_Ioc hGF, ← insert_right_Ioo (lt_of_le_of_ne hGF hne)]
  rw [h, ncard_insert_of_notMem (by simp [hne]) (toFinite _),
    ncard_insert_of_notMem (by simp) (toFinite _)] at h4
  omega

private instance {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] :
    Subsingleton (FaceLattice (∅ : Set E')) :=
  ⟨fun F G => Subtype.ext ((subset_empty_iff.1 F.2.subset).trans
    (subset_empty_iff.1 G.2.subset).symm)⟩

private theorem affineDim_empty_eq_zero {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] :
    affineDim (∅ : Set E') = 0 := by
  rw [affineDim_def, vectorSpan_empty, finrank_bot]

/-- **Theorem 2.7(iv)** (p. 57). The opposite of the face lattice of a polytope is the face lattice
of a polytope of the same dimension. (The face lattice of the empty polytope has one element and is
its own opposite.) -/
theorem theorem_2_7_iv (hP : IsPolytope P) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin (affineDim P))), IsPolytope Q ∧ affineDim Q = affineDim P ∧
      Nonempty ((FaceLattice P)ᵒᵈ ≃o FaceLattice Q) := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, isPolytope_empty, affineDim_empty_eq_zero.trans affineDim_empty_eq_zero.symm,
      ⟨⟨⟨fun _ => ⊥, fun _ => OrderDual.toDual ⊥, fun _ => Subsingleton.elim _ _,
        fun _ => Subsingleton.elim _ _⟩, fun {F G} =>
          iff_of_true le_rfl (Subsingleton.elim F G).le⟩⟩⟩
  obtain ⟨Q, hQ, -, hd, ⟨e⟩⟩ := exists_dual hP hne
  exact ⟨Q, hQ, hd, ⟨e.dual.trans (OrderIso.dualDual _).symm⟩⟩

end LecturesOnPolytopes
