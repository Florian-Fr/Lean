module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Witness complexes

Let `A` (data points) and `B` (landmark points) be subsets of a metric space.

* `TopComb.Witnesses B w τ`: the point `w` witnesses the set `τ` of landmark points, that is, every
  point of `τ` is closer to `w` than every point of `B ∖ τ`.
* `TopComb.witnessComplex A B`: **the witness complex** of the finite sets of landmark points all of
  whose nonempty subsets have a witness in `A`.
* `TopComb.existsUnique_witnesses_card_eq`: if the distances from `w` to the points of a finite set
  `B` are different, then `w` witnesses exactly one set with `k` elements for each `k ≤ |B|`, the
  set of the `k` closest points. These sets form a path in the lattice of the subsets of `B`
  (`TopComb.Witnesses.subset_or_subset`).
* `TopComb.isGreatest_witnessComplex`: **the witness complex is the largest complex all of whose
  simplices lie on these paths.**

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Definition 9.14, p. 136.
* V. de Silva, G. Carlsson, *Topological estimation using witness complexes*, Eurographics Symposium
  on Point-Based Graphics, 2004.
-/

@[expose] public section

namespace TopComb

variable {M : Type*} [PseudoMetricSpace M]

/-- The point `w` **witnesses** the set `τ` among the landmark points `B`: every point of `τ` is
closer to `w` than every point of `B ∖ τ`. -/
def Witnesses (B : Set M) (w : M) (τ : Finset M) : Prop :=
  ∀ y ∈ τ, ∀ z ∈ B, z ∉ τ → dist w y < dist w z

/-- **The witness complex** with the data points `A` and the landmark points `B`: its simplices are
the nonempty finite subsets `σ` of `B` such that every nonempty subset of `σ` has a witness in
`A`. -/
def witnessComplex (A B : Set M) : PreAbstractSimplicialComplex M where
  faces := {σ | σ.Nonempty ∧ (σ : Set M) ⊆ B ∧ ∀ τ ⊆ σ, τ.Nonempty → ∃ w ∈ A, Witnesses B w τ}
  isRelLowerSet_faces := fun _ hσ => ⟨hσ.1, fun _ hτσ hτ =>
    ⟨hτ, (Finset.coe_subset.2 hτσ).trans hσ.2.1, fun ρ hρ => hσ.2.2 ρ (hρ.trans hτσ)⟩⟩

variable {A B : Set M}

theorem mem_witnessComplex {σ : Finset M} : σ ∈ witnessComplex A B ↔
    σ.Nonempty ∧ (σ : Set M) ⊆ B ∧ ∀ τ ⊆ σ, τ.Nonempty → ∃ w ∈ A, Witnesses B w τ := Iff.rfl

/-- The condition for the empty subset says only that there is a data point, so it can be added in
the description of the nonempty simplices. -/
theorem mem_witnessComplex_iff_forall_subset {σ : Finset M} : σ ∈ witnessComplex A B ↔
    σ.Nonempty ∧ (σ : Set M) ⊆ B ∧ ∀ τ ⊆ σ, ∃ w ∈ A, Witnesses B w τ := by
  refine ⟨fun h => ⟨h.1, h.2.1, fun τ hτ => ?_⟩, fun h => ⟨h.1, h.2.1, fun τ hτ _ => h.2.2 τ hτ⟩⟩
  rcases τ.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨w, hw, -⟩ := h.2.2 σ Finset.Subset.rfl h.1
    exact ⟨w, hw, fun y hy => absurd hy (Finset.notMem_empty y)⟩
  · exact h.2.2 τ hτ hne

/-- A landmark point is a vertex of the witness complex if and only if it is the closest landmark
point of some data point. -/
theorem singleton_mem_witnessComplex {b : M} : {b} ∈ witnessComplex A B ↔
    b ∈ B ∧ ∃ w ∈ A, ∀ z ∈ B, z ≠ b → dist w b < dist w z := by
  rw [mem_witnessComplex, and_iff_right (Finset.singleton_nonempty b), Finset.coe_singleton,
    Set.singleton_subset_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun ⟨w, hw, h⟩ τ hτ hne => ?_⟩
  · obtain ⟨w, hw, h⟩ := h {b} Finset.Subset.rfl (Finset.singleton_nonempty b)
    exact ⟨w, hw, fun z hz hzb => h b (Finset.mem_singleton_self b) z hz
      (by rwa [Finset.mem_singleton])⟩
  · obtain rfl := (Finset.subset_singleton_iff.1 hτ).resolve_left hne.ne_empty
    refine ⟨w, hw, fun y hy z hz hzb => ?_⟩
    rw [Finset.mem_singleton.1 hy]
    exact h z hz (by rwa [Finset.mem_singleton] at hzb)

/-- The witness complex increases with the set of the data points. -/
theorem witnessComplex_mono {A' : Set M} (h : A ⊆ A') : witnessComplex A B ≤ witnessComplex A' B :=
  fun _ hσ => ⟨hσ.1, hσ.2.1, fun τ hτ hne => (hσ.2.2 τ hτ hne).imp fun _ hw => ⟨h hw.1, hw.2⟩⟩

/-! ### The paths of the data points -/

/-- The sets that are witnessed by one point form a chain. -/
theorem Witnesses.subset_or_subset {w : M} {σ τ : Finset M} (hσ : Witnesses B w σ)
    (hτ : Witnesses B w τ) (hσB : (σ : Set M) ⊆ B) (hτB : (τ : Set M) ⊆ B) : σ ⊆ τ ∨ τ ⊆ σ := by
  by_contra! h
  obtain ⟨⟨y, hy, hy'⟩, z, hz, hz'⟩ := And.imp Finset.not_subset.1 Finset.not_subset.1 h
  exact lt_asymm (hσ y hy z (hτB hz) hz') (hτ z hz y (hσB hy) hy')

/-- **The path of a data point.** If the distances from `w` to the points of the finite set `B` are
different, then for every `k ≤ |B|` the point `w` witnesses exactly one subset of `B` with `k`
elements, the set of the `k` closest points. -/
theorem existsUnique_witnesses_card_eq {B : Finset M} {w : M}
    (hw : Set.InjOn (dist w) (B : Set M)) {k : ℕ} (hk : k ≤ B.card) :
    ∃! τ : Finset M, τ ⊆ B ∧ τ.card = k ∧ Witnesses (B : Set M) w τ := by
  classical
  have hex : ∀ k ≤ B.card, ∃ τ : Finset M, τ ⊆ B ∧ τ.card = k ∧ Witnesses (B : Set M) w τ := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨∅, Finset.empty_subset _, rfl, fun y hy =>
        absurd hy (Finset.notMem_empty y)⟩
    | succ k ih =>
      intro hk
      obtain ⟨τ, hτB, hτ, hw'⟩ := ih (by omega)
      have hne : (B \ τ).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hτB]
        omega
      obtain ⟨x, hx, hmin⟩ := (B \ τ).exists_min_image (dist w) hne
      obtain ⟨hxB, hxτ⟩ := Finset.mem_sdiff.1 hx
      refine ⟨insert x τ, Finset.insert_subset hxB hτB, by
        rw [Finset.card_insert_of_notMem hxτ, hτ], fun y hy z hz hzτ => ?_⟩
      rw [Finset.mem_insert, not_or] at hzτ
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact lt_of_le_of_ne (hmin z (Finset.mem_sdiff.2 ⟨hz, hzτ.2⟩)) fun h =>
          hzτ.1 (hw (Finset.mem_coe.2 hxB) hz h).symm
      · exact hw' y hy z hz hzτ.2
  obtain ⟨τ, hτB, hτ, h⟩ := hex k hk
  refine ⟨τ, ⟨hτB, hτ, h⟩, fun σ ⟨hσB, hσ, h'⟩ => ?_⟩
  rcases h'.subset_or_subset h (Finset.coe_subset.2 hσB) (Finset.coe_subset.2 hτB) with hs | hs
  · exact Finset.eq_of_subset_of_card_le hs (by omega)
  · exact (Finset.eq_of_subset_of_card_le hs (by omega)).symm

/-- **The witness complex is the largest simplicial complex whose simplices all lie on the paths of
the data points**, that is, are subsets of `B` witnessed by data points. -/
theorem isGreatest_witnessComplex (A B : Set M) :
    IsGreatest {K : PreAbstractSimplicialComplex M |
      ∀ σ ∈ K, (σ : Set M) ⊆ B ∧ ∃ w ∈ A, Witnesses B w σ} (witnessComplex A B) := by
  refine ⟨fun σ hσ => ⟨hσ.2.1, hσ.2.2 σ Finset.Subset.rfl hσ.1⟩, fun K hK σ hσ => ?_⟩
  have h := K.isRelLowerSet_faces hσ
  exact ⟨h.1, (hK σ hσ).1, fun τ hτ hne => (hK τ (h.2 hτ hne)).2⟩

end TopComb
