module

public import TopComb.CliquePersistence.Neighborhood

/-!
# Spectral testing after exposing a common neighborhood

The edges in the induced graph on any fixed subset of the complement are independent
of the event that this subset is exactly the common neighborhood. Summing over the
possible outcomes incurs no loss in a uniform failure probability.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology SimpleGraph
open scoped Classical

namespace TopComb.CliquePersistence
open RandomGraph

namespace Dense

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Agreement on a set of pairs implies agreement of adjacency on those pairs. -/
theorem adj_on {G H : SimpleGraph V} {D : Finset (Sym2 V)}
    (h : G.edgeSet ∩ (D : Set (Sym2 V)) = H.edgeSet ∩ (D : Set (Sym2 V)))
    {v a : V} (he : s(v, a) ∈ D) : G.Adj v a ↔ H.Adj v a := by
  simpa [he] using Set.ext_iff.mp h s(v, a)

/-- Factorization for a test on the graph induced on the proposed common neighborhood. -/
theorem pool_indep (p : unitInterval) (A S : Finset V) (hS : S ⊆ Aᶜ)
    (E : Set (SimpleGraph (S : Set V))) :
    (G(V, p)).real ({G | pool A G = S} ∩ {G | G.induce (S : Set V) ∈ E}) =
      (G(V, p)).real {G | pool A G = S} *
        (G(V, p)).real {G | G.induce (S : Set V) ∈ E} := by
  let touches (e : Sym2 V) := ∃ a ∈ A, a ∈ e
  let D (b : Bool) := univ.filter fun e : Sym2 V =>
    ¬ e.IsDiag ∧ (touches e ↔ b = true)
  have hd : Pairwise fun b c => Disjoint (D b) (D c) := by
    intro b c hbc
    refine Finset.disjoint_left.mpr fun e hb hc => ?_
    have h := (mem_filter.mp hb).2.2.symm.trans (mem_filter.mp hc).2.2
    exact hbc (Bool.eq_iff_iff.mpr h)
  have hnd : ∀ b, ∀ e ∈ D b, ¬ e.IsDiag := fun _ _ h => (mem_filter.mp h).2.1
  let F : Bool → Set (SimpleGraph V)
    | true => {G | pool A G = S}
    | false => {G | G.induce (S : Set V) ∈ E}
  have hF : ∀ b G H, G.edgeSet ∩ (D b : Set (Sym2 V)) = H.edgeSet ∩ (D b : Set (Sym2 V)) →
      G ∈ F b → H ∈ F b := by
    intro b G H he hG
    cases b
    · have h : G.induce (S : Set V) = H.induce (S : Set V) := by
        ext u v
        by_cases h : u = v
        · subst v
          simp
        apply adj_on he (v := (u : V)) (a := (v : V))
        have hu := mem_compl.mp (hS u.property)
        have hv := mem_compl.mp (hS v.property)
        have hn : (u : V) ≠ v := fun e => h (Subtype.ext e)
        simp [D, touches, hn]
        exact fun x hx => ⟨fun h => hu (h ▸ hx), fun h => hv (h ▸ hx)⟩
      change G.induce (S : Set V) ∈ E at hG
      rw [h] at hG
      exact hG
    · have h : pool A G = pool A H := by
        ext v
        rw [mem_pool, mem_pool]
        refine and_congr_right fun hv => forall_congr' fun a => forall_congr' fun ha => ?_
        apply adj_on he
        have hn : v ≠ a := by rintro rfl; contradiction
        have ht : touches s(v, a) := ⟨a, ha, by simp⟩
        simp [D, ht, hn]
      exact h.symm.trans hG
  have hi : (⋂ b, F b) = F true ∩ F false := by
    ext G
    simp [and_comm]
  have hh := real_iInter_inhomogeneousRandomMeasure (fun _ => p) hd hnd F hF
  rw [Fintype.prod_bool, hi, inhomogeneousRandomMeasure_const_eq_binomialRandom] at hh
  exact hh

/-- A bound uniform over all sufficiently large sizes survives conditioning. -/
theorem pool_gap_le (p : unitInterval) (A : Finset V) (t μ q : ℝ) (hq : 0 ≤ q)
    (hgap : ∀ m : ℕ, m ≤ Fintype.card V → t < m →
      (G(Fin m, p)).real {H | ¬ Spectral.HasGap H μ} ≤ q) :
    (G(V, p)).real {G | t < #(pool A G) ∧
        ¬ Spectral.HasGap (G.induce (pool A G : Set V)) μ} ≤ q := by
  let C := (Aᶜ).powerset.filter fun S => t < #S
  let P (S : Finset V) := {G : SimpleGraph V | pool A G = S}
  let B (S : Finset V) := {G : SimpleGraph V | ¬ Spectral.HasGap (G.induce (S : Set V)) μ}
  have hd : (C : Set (Finset V)).PairwiseDisjoint P := by
    intro S _ T _ hST
    exact Set.disjoint_left.mpr fun G (hG : pool A G = S) hH => hST (hG.symm.trans hH)
  refine le_trans (b := (G(V, p)).real (⋃ S ∈ C, P S ∩ B S))
    (measureReal_mono ?_ (measure_ne_top _ _)) ?_
  · rintro G ⟨ht, hg⟩
    have hs : pool A G ∈ C :=
      mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), ht⟩
    exact Set.mem_biUnion hs ⟨rfl, hg⟩
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ S ∈ C, (G(V, p)).real (P S) * q := by
      refine sum_le_sum fun S hS => ?_
      obtain ⟨hs, ht⟩ := mem_filter.mp hS
      rw [show (G(V, p)).real (P S ∩ B S) =
          (G(V, p)).real (P S) * (G(V, p)).real (B S) from
        pool_indep p A S (mem_powerset.mp hs) {H | ¬ Spectral.HasGap H μ}]
      exact mul_le_mul_of_nonneg_left ((binomialRandom_real_not_hasGap_induce_le p S μ).trans
        (hgap _ (card_le_univ S) ht)) measureReal_nonneg
    _ ≤ q := by
      rw [← sum_mul, ← measureReal_biUnion_finset hd (fun _ _ => (Set.toFinite _).measurableSet)]
      exact mul_le_of_le_one_left hq measureReal_le_one

end Dense
end TopComb.CliquePersistence
