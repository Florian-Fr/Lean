module

public import BeyondPrimePowers.Birch.Drawing

@[expose] public section

/-!
# Local neighborhoods of an embedded-triangle drawing

One can omit the center vertex of a ball around a drawn vertex. At other centers the edges
meeting a sufficiently small ball form a matching.
-/

namespace BeyondPrimePowers.Birch

open Finset Set
open scoped unitInterval

variable {N : ℕ}

/-- The other surviving endpoints of edges through a region. -/
noncomputable def Drawing.regionNeighbors (D : Drawing N) (U : Set ℂ)
    (omitted : Finset (Fin (N + 1))) (i : Fin (N + 1)) : Finset (Fin (N + 1)) := by
  classical
  exact Finset.univ.filter (fun j => j ∉ omitted ∧ j ≠ i ∧ ∃ s : I, D.edge i j s ∈ U)

/-- The geometric data needed to compare labels within one neighborhood. -/
structure Drawing.LocalRegion (D : Drawing N) (U : Set ℂ) where
  omitted : Finset (Fin (N + 1))
  card_omitted : omitted.card ≤ 1
  vertex_outside : ∀ i ∉ omitted, D.vertex i ∉ U
  card_neighbors : ∀ i ∉ omitted,
    (D.regionNeighbors U omitted i).card ≤ 1 - omitted.card

/-- Every viewpoint has a ball with at most one exceptional pair per index, or one omitted
vertex and no exceptional pairs. -/
theorem Drawing.exists_localRegion_ball (D : Drawing N) (hN : 3 ≤ N + 1) (z : ℂ) :
    ∃ r : ℝ, 0 < r ∧ Nonempty (D.LocalRegion (Metric.ball z r)) := by
  classical
  let B := {i : Fin (N + 1) // D.vertex i ≠ z}
  let E := {ij : Fin (N + 1) × Fin (N + 1) // z ∉ range (D.edge ij.1 ij.2)}
  let K := (⋃ i : B, {D.vertex i.val}) ∪ ⋃ ij : E, range (D.edge ij.val.1 ij.val.2)
  have hclosed : IsClosed K := by
    exact (isClosed_iUnion_of_finite (fun _ => isClosed_singleton)).union
      (isClosed_iUnion_of_finite (fun ij => isCompact_range (D.edge ij.val.1 ij.val.2).continuous
        |>.isClosed))
  have hz : z ∈ Kᶜ := by
    intro h
    rcases h with h | h
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact i.prop (mem_singleton_iff.mp hi).symm
    · obtain ⟨ij, hij⟩ := mem_iUnion.mp h
      exact ij.prop hij
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl z hz
  have hv (i : Fin (N + 1)) (h : D.vertex i ≠ z) : D.vertex i ∉ Metric.ball z r :=
    fun hin => hball hin (Set.mem_union_left _ (mem_iUnion.mpr ⟨⟨i,h⟩,rfl⟩))
  have he (i j : Fin (N + 1)) (h : ∃ s : I, D.edge i j s ∈ Metric.ball z r) :
      z ∈ range (D.edge i j) := by
    by_contra hn
    obtain ⟨s,hs⟩ := h
    exact hball hs (Set.mem_union_right _ (mem_iUnion.mpr ⟨⟨(i,j),hn⟩,mem_range_self s⟩))
  refine ⟨r,hr,?_⟩
  by_cases hvertex : ∃ v, D.vertex v = z
  · obtain ⟨v,hvz⟩ := hvertex
    refine ⟨⟨{v},by simp,fun i hi => hv i ?_,?_⟩⟩
    · exact fun hh => hi (Finset.mem_singleton.mpr (D.vertex_injective hN (hh.trans hvz.symm)))
    · intro i hi
      have hiv : i ≠ v := fun hh => hi (Finset.mem_singleton.mpr hh)
      have hEmpty : (Finset.univ.filter (fun j => j ∉ ({v} : Finset _) ∧ j ≠ i ∧
          ∃ s : I, D.edge i j s ∈ Metric.ball z r)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨_, hjv, hji, hm⟩ := mem_filter.mp hj
        exact D.vertex_notMem_range_edge hiv.symm hji.symm
          (fun h => hjv (Finset.mem_singleton.mpr h)) (hvz.symm ▸ he i j hm)
      unfold Drawing.regionNeighbors
      rw [hEmpty]
      simp
  · have hvz : ∀ i, D.vertex i ≠ z := fun i hh => hvertex ⟨i,hh⟩
    refine ⟨⟨∅,by simp,fun i _ => hv i (hvz i),?_⟩⟩
    intro i _
    unfold Drawing.regionNeighbors
    apply Finset.card_le_one.mpr
    intro j hj k hk
    obtain ⟨_,_,hji,hmj⟩ := mem_filter.mp hj
    obtain ⟨_,_,hki,hmk⟩ := mem_filter.mp hk
    by_contra hjk
    obtain ⟨s,hs⟩ := he i j hmj
    obtain ⟨t,ht⟩ := he i k hmk
    have hMeet : D.edge j i (unitInterval.symm s) = D.edge i k t := by
      rw [← D.edge_symm i j, Path.symm_apply, Function.comp_apply, unitInterval.symm_symm]
      exact hs.trans ht.symm
    have ht0 := (D.edge_meet_of_adjacent hji hki.symm (Ne.symm hjk) hMeet).2
    exact hvz i (by simpa [ht0] using ht)

end BeyondPrimePowers.Birch
