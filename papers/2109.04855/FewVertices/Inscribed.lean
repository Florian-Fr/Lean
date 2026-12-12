module

public import FewVertices.InscribedActive
public import FewVertices.InscribedRelabel
public import FewVertices.InscribedEmbedding

/-! # The inscribed polytope in Lemma 8

A nontrivial block gives a positive linear dependence among normalized labels, so their hull
already has the full required affine dimension. When all blocks are singletons, the surviving
labels span a simplex; realize it as a facet of an inscribed simplex one dimension larger. -/

@[expose] public section
noncomputable section
namespace FewVertices
open Set Function TopComb

variable {N ν : ℕ}

/-- With a nonempty matching and no singleton block, every original vertex labels a distinct
vertex of the inscribed polytope, and every polytope vertex has one of those labels. -/
theorem exists_inscribed_all_labels (S : Fin ν → Finset (Fin (N+1))) (hν : 0 < ν)
    (hcard : ∀ i, 1 < (S i).card) (hd : Pairwise (Disjoint on S)) :
    ∃ P : InscribedRealization (sigmaF (Set.range S)) (N+1-ν),
      (P.vertices : Set (Point (N+1-ν))) = Set.range P.position ∧ Function.Injective P.position := by
  have hne (i : Fin ν) : (S i).Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt (hcard i))
  obtain ⟨P, heq⟩ := exists_inscribed_active_blocks S hne hd ⟨⟨0, hν⟩, hcard _⟩
  have hall : {v | {v} ∈ (sigmaF (Set.range S)).faces} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    apply (singleton_mem_sigma_blocks S).2
    intro i hi
    have hle := Finset.card_le_card hi
    simp at hle
    exact (not_lt_of_ge hle) (hcard i)
  exact ⟨P, by rw [heq, hall, Set.image_univ], injOn_univ.mp (hall ▸ P.injective)⟩


/-- The boundary of an r-simplex has an inscribed realization with exactly r+1 vertices. -/
theorem exists_inscribed_simplexBoundary {r : ℕ} (hr : 0 < r) :
    ∃ P : InscribedRealization (sigmaF ({Finset.univ} : Set (Finset (Fin (r+1))))) r,
      P.vertices.card = r+1 := by
  classical
  let B : Fin 1 → Finset (Fin (r+1)) := fun _ => Finset.univ
  have hcard : ∀ j, 1 < (B j).card := fun _ => by simpa [B] using hr
  have hdB : Pairwise (Disjoint on B) := fun i j hij => (hij (Subsingleton.elim i j)).elim
  have he : Set.range B = ({Finset.univ} : Set (Finset (Fin (r+1)))) := Set.range_const
  have hQ : ∃ P : InscribedRealization (sigmaF ({Finset.univ} : Set (Finset (Fin (r+1))))) r,
      (P.vertices : Set (Point r)) = Set.range P.position ∧ Function.Injective P.position := by
    rw [← he]
    exact exists_inscribed_all_labels B (by decide) hcard hdB
  obtain ⟨P,hv,hi⟩ := hQ
  have hp : P.vertices = Finset.univ.image P.position := Finset.coe_injective (by simpa using hv)
  exact ⟨P, by rw [hp, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]⟩

theorem nonempty_inscribed_simplexBoundary {r : ℕ} (hr : 0 < r) :
    Nonempty (InscribedRealization (sigmaF ({Finset.univ} : Set (Finset (Fin (r+1))))) r) := by
  obtain ⟨P, _⟩ := exists_inscribed_simplexBoundary hr
  exact ⟨P⟩

/-- The matching complex is a subcomplex of the boundary of a full-dimensional inscribed
polytope. If at least one block has two or more vertices, the polytope has exactly the surviving
labels as its vertices. The all-singleton case includes the empty matching. -/
theorem exists_inscribed_blocks (S : Fin ν → Finset (Fin (N+1))) (hne : ∀ i, (S i).Nonempty)
    (hd : Pairwise (Disjoint on S)) (hr : 0 < N+1-ν) :
    ∃ P : InscribedRealization (sigmaF (Set.range S)) (N+1-ν),
      (∃ i, 1 < (S i).card) →
        (P.vertices : Set (Point (N+1-ν))) = P.position '' {v | {v} ∈ (sigmaF (Set.range S)).faces} := by
  classical
  by_cases hlarge : ∃ i, 1 < (S i).card
  · obtain ⟨P, heq⟩ := exists_inscribed_active_blocks S hne hd hlarge
    exact ⟨P, fun _ => heq⟩
  · obtain ⟨boundary⟩ := nonempty_inscribed_simplexBoundary hr
    obtain ⟨e⟩ := embedding_labels_of_no_large S hne hd hlarge
    exact ⟨boundary.of_simplexBoundary e, fun h => (hlarge h).elim⟩

end FewVertices
