module

public import TopologicalFLM.Cells

@[expose] public section

/-!
# Reduction of Theorem 2 to the paired simplex estimate

The signed incidence matrix has one row per actual facet and one column
per actual vertex. The analytic input in `topologicalFLM_of_simplexEstimate`
is discharged by the simplex estimate in Main.
-/

noncomputable section
open Set Topology
namespace TopologicalFLM.CW
open TopComb TopComb.CW
variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)]
  [T2Space X] [RelCWComplex.Finite (univ : Set X)]

instance : Fintype (Facet X) := Fintype.ofFinite _
instance : Fintype (Vertex X) := Fintype.ofFinite _

/-- The source of Theorem 2 maps equivariantly into a matrix region with
the original facet and vertex counts. This geometric reduction is unconditional. -/
theorem signed_carrier [Nonempty X] (h : StrongRegular X)
    (τ : C(X, X)) (hi : Function.Involutive τ) (hf : ∀ x, τ x ≠ x) (hperm : PermutesCells τ) :
    Nontrivial (Facet X) ∧ Nontrivial (Vertex X) ∧
      ∃ A : PairedMatrix (Facet X) (Vertex X), ∃ u : C(X, A.region 1),
        ∀ x, u (τ x) = A.swap 1 (u x) := by
  classical
  have := compact (X := X)
  obtain ⟨r, hr, hr'⟩ := facet_perm hi hperm
  obtain ⟨s, hs, hs'⟩ := h.vertex_perm hi hperm
  let x := Classical.arbitrary X
  obtain ⟨i, hxi⟩ := facet_cover x
  obtain ⟨v, _⟩ := h.has_vertex i.property.1
  have hri : r i ≠ i := by
    intro e
    have ht : x ∈ (r i).val := by rw [e]; exact hxi
    rw [hr'] at ht
    exact h.no_pair hi hf hperm i.property.1 hxi ht
  have hsv : s v ≠ v := fun e => hf (point v) ((hs' v).symm.trans (congrArg point e))
  refine ⟨⟨r i, i, hri⟩, ⟨s v, v, hsv⟩, ?_⟩
  let k (i : Facet X) (v : Vertex X) : ℝ := if point v ∈ i.val then 1 else 0
  have hk (i : Facet X) (v : Vertex X) : k (r i) v = k i (s v) := by
    simp only [k, hr', hs', mem_preimage]
  let A : PairedMatrix (Facet X) (Vertex X) :=
    { B := fun i j => k i j - k i (s j)
      r := r
      s := s
      rr := hr
      ss := hs
      neg_row := by intro i j; rw [hk, hk, hs j, neg_sub]
      neg_col := by intro i j; rw [hs j, neg_sub]
      bound := by intro i j; dsimp [k]; split_ifs <;> norm_num }
  refine ⟨A, exists_carrier A τ hi (fun i => i.val) (fun i => (compact_facet i).isClosed)
    facet_cover ?_ ?_⟩
  · intro i y hy
    change τ y ∈ (r i).val
    rw [hr', mem_preimage, hi y]
    exact hy
  · intro y
    obtain ⟨w, hw⟩ := h.common_vertex y
    refine ⟨w, fun j hj => ?_⟩
    have hv := hw j hj
    have hn := h.no_pair hi hf hperm j.property.1 hv
    simp [A, k, hs', hv, hn]

/-- Theorem 2 with the analytic estimate as an explicit hypothesis. -/
theorem topologicalFLM_of_simplexEstimate [Nonempty X] (h : StrongRegular X)
    (τ : C(X, X)) (hi : Function.Involutive τ) (hf : ∀ x, τ x ≠ x) (hperm : PermutesCells τ)
    (analytic : SimplexEstimate (Facet X) (Vertex X)) :
    IndexLE τ ⌊4 * Real.log (Nat.card (Vertex X)) * Real.log (Nat.card (Facet X))⌋₊ := by
  obtain ⟨hr, hs, A, u, hu⟩ := signed_carrier h τ hi hf hperm
  have hi' := analytic hr hs A 1 zero_lt_one le_rfl
  simpa [targetDim, Nat.card_eq_fintype_card] using hi'.pullback u hu

end TopologicalFLM.CW
