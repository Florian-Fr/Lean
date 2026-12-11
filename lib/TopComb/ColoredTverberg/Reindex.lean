module

public import TopComb.ColoredTverberg.CycleDefs
public import TopComb.ColoredTverberg.Facets

@[expose] public section

/-!
# Reindexing the BMZ coboundary evaluation

The insertion/deletion equivalence turns the sum over boundary incidences of top cells into
a sum over codimension-one cells, their missing vertex, and permissible receiving rows.
-/

noncomputable section

open Finset
open scoped Classical

namespace TopComb

private theorem sum_subtype_eq_sum_ite {α : Type*} [Fintype α] (p : α → Prop)
    [Fintype {x // p x}] (f : α → ℤ) :
    (∑ x : {x // p x}, f x.val) = ∑ x, if p x then f x else 0 := by
  rw [← Finset.sum_subtype (univ.filter p) (by simp) f]
  exact Finset.sum_filter _ _

/-- The cellular coboundary evaluated on the BMZ cycle, grouped by its facets. -/
theorem bmzEval_cobdry_reindex {r d : ℕ} (hr : 2 ≤ r)
    (c : Cochain r ((r - 1) * (d + 1))) :
    bmzEval r d (cobdry (bmzCx r d) (fun _ => (r - 1) * (d + 1)) c) =
      ∑ τ, ∑ u,
        if IsBMZCodimOne r d τ ∧ cellVerts τ = univ.erase u then
          (∑ j, if insert u (τ j) ∈ (bmzCx r d).faces then
            bmzSign r d (insertAt τ j u) * incid (insertAt τ j u) j u else 0) * c τ
        else 0 := by
  let F : ((Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) ×
      Fin r × Fin ((r - 1) * (d + 1) + 1)) → ℤ := fun p =>
    bmzSign r d p.1 * incid p.1 p.2.1 p.2.2 * c (delFacet p.1 p.2.1 p.2.2)
  let G : ((Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) ×
      Fin r × Fin ((r - 1) * (d + 1) + 1)) → ℤ := fun p =>
    bmzSign r d (insertAt p.1 p.2.1 p.2.2) *
      incid (insertAt p.1 p.2.1 p.2.2) p.2.1 p.2.2 * c p.1
  have hreindex :
      (∑ μ, ∑ j, ∑ u,
        if IsBMZTop r d μ ∧ u ∈ μ j ∧ 2 ≤ (μ j).card then
          bmzSign r d μ * incid μ j u * c (delFacet μ j u) else 0) =
      ∑ τ, ∑ j, ∑ u,
        if IsBMZCodimOne r d τ ∧ cellVerts τ = univ.erase u ∧
            insert u (τ j) ∈ (bmzCx r d).faces then
          bmzSign r d (insertAt τ j u) * incid (insertAt τ j u) j u * c τ else 0 := by
    have he : (∑ p : BMZFacet r d, F p.val) = ∑ q : BMZCoface r d, G q.val := by
      refine Fintype.sum_equiv (bmzFacetEquiv hr) _ _ ?_
      intro p
      dsimp only [F, G, bmzFacetEquiv, Equiv.coe_fn_mk]
      rw [insertAt_delFacet p.2.2.1]
    rw [sum_subtype_eq_sum_ite, sum_subtype_eq_sum_ite] at he
    simpa only [Fintype.sum_prod_type, F, G] using he
  calc
    bmzEval r d (cobdry (bmzCx r d) (fun _ => (r - 1) * (d + 1)) c) =
        ∑ μ, ∑ j, ∑ u,
          if IsBMZTop r d μ ∧ u ∈ μ j ∧ 2 ≤ (μ j).card then
            bmzSign r d μ * incid μ j u * c (delFacet μ j u) else 0 := by
      rw [bmzEval, bmzTopCells, sum_filter]
      apply sum_congr rfl
      intro μ _
      by_cases ht : IsBMZTop r d μ
      · rw [ite_eq_left ht, cobdry, ite_eq_left ht.1]
        simp only [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [← Fintype.sum_ite_mem (μ j)]
        apply sum_congr rfl
        intro u _
        by_cases hu : u ∈ μ j <;> by_cases hj : 2 ≤ (μ j).card <;>
          simp [ht, hu, hj, mul_assoc]
      · simp [ht]
    _ = ∑ τ, ∑ j, ∑ u,
        if IsBMZCodimOne r d τ ∧ cellVerts τ = univ.erase u ∧
            insert u (τ j) ∈ (bmzCx r d).faces then
          bmzSign r d (insertAt τ j u) * incid (insertAt τ j u) j u * c τ else 0 := hreindex
    _ = _ := by
      apply sum_congr rfl
      intro τ _
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      by_cases h : IsBMZCodimOne r d τ ∧ cellVerts τ = univ.erase u
      · simp [h.1, h.2, sum_mul, ite_mul]
      · simp [← and_assoc, h]

end TopComb
