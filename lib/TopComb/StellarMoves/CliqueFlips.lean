module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import TopComb.StellarMoves.EdgeSubdivisions

/-!
# Subdivisions of edges in clique complexes

The subdivision of an edge `pq` of a clique complex is the clique complex of the graph in which the
edge `pq` is replaced by a vertex that is joined to `p`, `q` and their common neighbours. If a graph
`G'` arises from `G` by the exchange of `pq` for an edge `rs`, and the pairs `pq` and `rs` have the
same common neighbours outside of `{p, q, r, s}` and span a cycle of length four, then these two
subdivisions agree. Hence the clique complexes of `G` and `G'` are connected through flag complexes.

* `TopComb.StellarMoves.stellarSubdivision_supportedCliqueComplex`
* `TopComb.StellarMoves.stellarSubdivision_supportedCliqueComplex_eq`
* `TopComb.StellarMoves.edgeConnected_of_exchange`

## References

* F. H. Lutz, E. Nevo, *Stellar theory for flag complexes*, arXiv:1302.5197.
-/

@[expose] public section

open PreAbstractSimplicialComplex SimpleGraph

namespace TopComb.StellarMoves

variable {α : Type*} [DecidableEq α] {G G' : SimpleGraph α} {S : Set α} {p q r s v : α}

/-- **Subdivision of an edge of a clique complex.** The subdivision of the edge `pq` by a vertex `v`
gives the clique complex of the graph without the edge `pq` in which `v` is joined to `p`, `q` and
their common neighbours. -/
theorem stellarSubdivision_supportedCliqueComplex (hp : p ∈ S) (hq : q ∈ S) (hpq : G.Adj p q)
    (hv : v ∉ S)
    (h1 : ∀ u ∈ S, ∀ w ∈ S, G'.Adj u w ↔ G.Adj u w ∧ ¬ (u = p ∧ w = q) ∧ ¬ (u = q ∧ w = p))
    (h2 : ∀ u ∈ S, G'.Adj v u ↔ (u = p ∨ G.Adj u p) ∧ (u = q ∨ G.Adj u q)) :
    stellarSubdivision (G.supportedCliqueComplex S) {p, q} v =
      G'.supportedCliqueComplex (insert v S) := by
  have hvp : v ≠ p := fun h => hv (h ▸ hp)
  have hvq : v ≠ q := fun h => hv (h ▸ hq)
  have hne := hpq.ne
  ext τ
  change τ ∈ stellarSubdivision _ _ _ ↔ τ ∈ G'.supportedCliqueComplex (insert v S)
  rw [mem_stellarSubdivision_iff, mem_supportedCliqueComplex_iff]
  by_cases hvτ : v ∈ τ
  · obtain ⟨ρ, hvρ, rfl⟩ : ∃ ρ, v ∉ ρ ∧ insert v ρ = τ :=
      ⟨τ.erase v, Finset.notMem_erase _ _, Finset.insert_erase hvτ⟩
    simp only [Finset.mem_insert_self, not_true_eq_false, false_and, true_and, false_or,
      Finset.erase_insert hvρ, mem_supportedCliqueComplex_iff, Finset.insert_nonempty]
    constructor
    · rintro ⟨hns, -, hS, hcl⟩
      have hρS : ∀ u ∈ ρ, u ∈ S := fun u hu => hS (by simp [hu])
      refine ⟨by
        intro u hu
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hu) with rfl | hu
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (hρS u hu), ?_⟩
      rw [Finset.coe_insert, isClique_insert]
      constructor
      · intro u hu w hw huw
        refine (h1 u (hρS u hu) w (hρS w hw)).2 ⟨hcl (by simp [Finset.mem_coe.1 hu])
          (by simp [Finset.mem_coe.1 hw]) huw, ?_, ?_⟩
        · rintro ⟨rfl, rfl⟩
          exact hns (by simpa [Finset.insert_subset_iff] using And.intro hu hw)
        · rintro ⟨rfl, rfl⟩
          exact hns (by simpa [Finset.insert_subset_iff] using And.intro hw hu)
      · intro u hu _
        have hu' : u ∈ ((ρ ∪ {p, q} : Finset α) : Set α) := by simp [Finset.mem_coe.1 hu]
        refine (h2 u (hρS u hu)).2 ⟨?_, ?_⟩
        · by_cases h : u = p
          · exact .inl h
          · exact .inr (hcl hu' (by simp) h)
        · by_cases h : u = q
          · exact .inl h
          · exact .inr (hcl hu' (by simp) h)
    · rintro ⟨hS, hcl⟩
      have hρS : ∀ u ∈ ρ, u ∈ S := fun u hu =>
        (hS (by simp [hu])).resolve_left fun h => hvρ (h ▸ hu)
      rw [Finset.coe_insert, isClique_insert] at hcl
      have hN : ∀ u ∈ ρ, (u = p ∨ G.Adj u p) ∧ (u = q ∨ G.Adj u q) := fun u hu =>
        (h2 u (hρS u hu)).1 (hcl.2 u hu fun h => hvρ (h ▸ hu))
      refine ⟨fun h => ?_, by simp, ?_, ?_⟩
      · have hp' := h (Finset.mem_insert_self _ _)
        have hq' := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
        exact ((h1 p hp q hq).1 (hcl.1 hp' hq' hne)).2.1 ⟨rfl, rfl⟩
      · intro u hu
        simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_union,
          Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe] at hu
        rcases hu with hu | rfl | rfl
        exacts [hρS u hu, hp, hq]
      · intro u hu w hw huw
        simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_union,
          Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe] at hu hw
        rcases hu with hu | rfl | rfl <;> rcases hw with hw | rfl | rfl
        · exact ((h1 u (hρS u hu) w (hρS w hw)).1 (hcl.1 hu hw huw)).1
        · exact (hN u hu).1.resolve_left huw
        · exact (hN u hu).2.resolve_left huw
        · exact ((hN w hw).1.resolve_left huw.symm).symm
        · exact absurd rfl huw
        · exact hpq
        · exact ((hN w hw).2.resolve_left huw.symm).symm
        · exact hpq.symm
        · exact absurd rfl huw
  · simp only [hvτ, not_false_eq_true, true_and, false_and, or_false,
      mem_supportedCliqueComplex_iff]
    constructor
    · rintro ⟨⟨hne', hS, hcl⟩, hns⟩
      refine ⟨hne', hS.trans (Set.subset_insert _ _), fun u hu w hw huw =>
        (h1 u (hS hu) w (hS hw)).2 ⟨hcl hu hw huw, ?_, ?_⟩⟩
      · rintro ⟨rfl, rfl⟩
        exact hns (by simpa [Finset.insert_subset_iff] using And.intro hu hw)
      · rintro ⟨rfl, rfl⟩
        exact hns (by simpa [Finset.insert_subset_iff] using And.intro hw hu)
    · rintro ⟨hne', hS, hcl⟩
      have hS' : (τ : Set α) ⊆ S := fun u hu =>
        (hS hu).resolve_left fun h => hvτ (h ▸ Finset.mem_coe.1 hu)
      refine ⟨⟨hne', hS', fun u hu w hw huw => ((h1 u (hS' hu) w (hS' hw)).1 (hcl hu hw huw)).1⟩,
        fun h => ?_⟩
      have hp' := h (Finset.mem_insert_self _ _)
      have hq' := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
      exact ((h1 p hp q hq).1 (hcl hp' hq' hne)).2.1 ⟨rfl, rfl⟩

/-- **The exchange of two edges.** If the graph `G'` arises from `G` by the replacement of the edge
`pq` by an edge `rs`, and the common neighbours agree, then the subdivision of `pq` in the clique
complex of `G` is the subdivision of `rs` in the clique complex of `G'`. -/
theorem stellarSubdivision_supportedCliqueComplex_eq (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (hs : s ∈ S) (hpq : G.Adj p q) (hrs : G'.Adj r s) (hv : v ∉ S)
    (h1 : ∀ u ∈ S, ∀ w ∈ S, (G.Adj u w ∧ ¬ (u = p ∧ w = q) ∧ ¬ (u = q ∧ w = p)) ↔
      (G'.Adj u w ∧ ¬ (u = r ∧ w = s) ∧ ¬ (u = s ∧ w = r)))
    (h2 : ∀ u ∈ S, ((u = p ∨ G.Adj u p) ∧ (u = q ∨ G.Adj u q)) ↔
      ((u = r ∨ G'.Adj u r) ∧ (u = s ∨ G'.Adj u s))) :
    stellarSubdivision (G.supportedCliqueComplex S) {p, q} v =
      stellarSubdivision (G'.supportedCliqueComplex S) {r, s} v := by
  let N (u : α) : Prop := (u = p ∨ G.Adj u p) ∧ (u = q ∨ G.Adj u q)
  let H : SimpleGraph α :=
    { Adj := fun u w => u ≠ w ∧ ((u = v ∧ N w) ∨ (w = v ∧ N u) ∨
        (u ≠ v ∧ w ≠ v ∧ G.Adj u w ∧ ¬ (u = p ∧ w = q) ∧ ¬ (u = q ∧ w = p)))
      symm := ⟨fun u w h => ⟨h.1.symm, by
        rcases h.2 with h | h | ⟨h1, h2, h3, h4, h5⟩
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr ⟨h2, h1, h3.symm, fun h => h5 h.symm, fun h => h4 h.symm⟩)⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have e1 : ∀ u ∈ S, ∀ w ∈ S, H.Adj u w ↔
      G.Adj u w ∧ ¬ (u = p ∧ w = q) ∧ ¬ (u = q ∧ w = p) := by
    intro u hu w hw
    have huv : u ≠ v := fun h => hv (h ▸ hu)
    have hwv : w ≠ v := fun h => hv (h ▸ hw)
    simp only [H, huv, hwv, false_and, false_or, true_and, ne_eq, not_false_eq_true]
    exact and_iff_right_of_imp fun h => h.1.ne
  have e2 : ∀ u ∈ S, H.Adj v u ↔ N u := by
    intro u hu
    have huv : u ≠ v := fun h => hv (h ▸ hu)
    simp [H, huv, huv.symm]
  rw [stellarSubdivision_supportedCliqueComplex hp hq hpq hv e1 e2,
    stellarSubdivision_supportedCliqueComplex hr hs hrs hv
      (fun u hu w hw => (e1 u hu w hw).trans (h1 u hu w hw))
      fun u hu => (e2 u hu).trans (h2 u hu)]

omit [DecidableEq α] in
theorem isFlag_supportedCliqueComplex (G : SimpleGraph α) (S : Set α) :
    (G.supportedCliqueComplex S).IsFlag := by
  classical
  rw [isFlag_iff]
  intro σ hσ h
  refine mem_supportedCliqueComplex_iff.2 ⟨hσ, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · exact (h (Finset.singleton_nonempty x) (Finset.singleton_subset_iff.2 hx) (by simp)).2.1
      (by simp)
  · exact (h (Finset.insert_nonempty x {y}) (Finset.insert_subset hx
      (Finset.singleton_subset_iff.2 hy)) Finset.card_le_two).2.2 (by simp) (by simp) hxy

omit [DecidableEq α] in
theorem finite_faces_supportedCliqueComplex (hS : S.Finite) :
    (G.supportedCliqueComplex S).faces.Finite := by
  refine (hS.toFinset.powerset.finite_toSet).subset fun σ hσ => ?_
  exact Finset.mem_coe.2 (Finset.mem_powerset.2 fun x hx => hS.mem_toFinset.2 (hσ.2.1 hx))

theorem pair_mem_supportedCliqueComplex (hp : p ∈ S) (hq : q ∈ S) (hpq : G.Adj p q) :
    ({p, q} : Finset α) ∈ G.supportedCliqueComplex S := by
  refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    exacts [hp, hq]
  · rw [Finset.coe_insert, Finset.coe_singleton, isClique_pair]
    exact fun _ => hpq

omit [DecidableEq α] in
theorem singleton_notMem_supportedCliqueComplex (hv : v ∉ S) :
    ({v} : Finset α) ∉ G.supportedCliqueComplex S := fun h => hv (h.2.1 (by simp))

/-- The subdivision of the edge `pq` as a sequence of flag complexes. -/
theorem edgeConnected_of_insert {b : Prop} (hp : p ∈ S) (hq : q ∈ S) (hpq : G.Adj p q)
    (hv : v ∉ S)
    (h1 : ∀ u ∈ S, ∀ w ∈ S, G'.Adj u w ↔ G.Adj u w ∧ ¬ (u = p ∧ w = q) ∧ ¬ (u = q ∧ w = p))
    (h2 : ∀ u ∈ S, G'.Adj v u ↔ (u = p ∨ G.Adj u p) ∧ (u = q ∨ G.Adj u q)) :
    EdgeConnected b (G.supportedCliqueComplex S) (G'.supportedCliqueComplex (insert v S)) :=
  .of_isEdgeSubdivision ⟨p, q, v, hpq.ne, pair_mem_supportedCliqueComplex hp hq hpq,
    singleton_notMem_supportedCliqueComplex hv,
    (stellarSubdivision_supportedCliqueComplex hp hq hpq hv h1 h2).symm⟩
    fun _ => isFlag_supportedCliqueComplex _ _

/-- The exchange of two edges as a sequence of three flag complexes. -/
theorem edgeConnected_of_exchange {b : Prop} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (hs : s ∈ S) (hpq : G.Adj p q) (hrs : G'.Adj r s) (hv : v ∉ S)
    (h1 : ∀ u ∈ S, ∀ w ∈ S, (G.Adj u w ∧ ¬ (u = p ∧ w = q) ∧ ¬ (u = q ∧ w = p)) ↔
      (G'.Adj u w ∧ ¬ (u = r ∧ w = s) ∧ ¬ (u = s ∧ w = r)))
    (h2 : ∀ u ∈ S, ((u = p ∨ G.Adj u p) ∧ (u = q ∨ G.Adj u q)) ↔
      ((u = r ∨ G'.Adj u r) ∧ (u = s ∨ G'.Adj u s))) :
    EdgeConnected b (G.supportedCliqueComplex S) (G'.supportedCliqueComplex S) := by
  have e := stellarSubdivision_supportedCliqueComplex_eq hp hq hr hs hpq hrs hv h1 h2
  have h3 : EdgeConnected b (G.supportedCliqueComplex S) _ :=
    .of_isEdgeSubdivision ⟨p, q, v, hpq.ne, pair_mem_supportedCliqueComplex hp hq hpq,
      singleton_notMem_supportedCliqueComplex hv, rfl⟩ fun _ => isFlag_supportedCliqueComplex _ _
  have h4 : EdgeConnected b (G'.supportedCliqueComplex S) _ :=
    .of_isEdgeSubdivision ⟨r, s, v, hrs.ne, pair_mem_supportedCliqueComplex hr hs hrs,
      singleton_notMem_supportedCliqueComplex hv, rfl⟩ fun _ => isFlag_supportedCliqueComplex _ _
  exact h3.trans (e ▸ h4.symm)

end TopComb.StellarMoves
