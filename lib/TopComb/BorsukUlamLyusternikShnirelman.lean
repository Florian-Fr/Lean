module

public import TopComb.BorsukUlam
public import Mathlib.Topology.ShrinkingLemma

/-!
# The Lyusternik–Shnirel'man forms of the Borsuk–Ulam theorem

The covering forms (LS-c) and (LS-o) of Theorem 2.1.1 of J. Matoušek, *Using the Borsuk–Ulam
Theorem* (Universitext, 2003): if `n + 1` closed sets, or `n + 1` open sets, cover `Sⁿ`, one of
them contains a pair of antipodal points. As in the book, (LS-c) follows from (BU1a) applied to
the distances to the first `n` sets, and (LS-o) from (LS-c) by shrinking an open cover to a
closed one.
-/

@[expose] public section

noncomputable section

open Metric Set TopComb.Examples

namespace TopComb.BorsukUlam

/-- **Lyusternik–Shnirel'man, closed covers (LS-c)**: if `n + 1` closed sets cover `Sⁿ`, one of
them contains a pair of antipodal points. -/
theorem exists_antipodal_mem_of_closed_cover {n : ℕ} (F : Fin (n + 1) → Set (Sphere n))
    (hF : ∀ i, IsClosed (F i)) (hcov : ⋃ i, F i = univ) : ∃ i x, x ∈ F i ∧ -x ∈ F i := by
  let f : Sphere n → Fin n → ℝ := fun x i => infDist x (F i.castSucc)
  have hf : Continuous f := continuous_pi fun i => continuous_infDist_pt _
  obtain ⟨x, hx⟩ := exists_antipodal_eq le_rfl hf
  have key : ∀ (i : Fin n) (y : Sphere n), f y = f (-y) → y ∈ F i.castSucc →
      -y ∈ F i.castSucc := by
    intro i y hy hmem
    have h0 : infDist (-y) (F i.castSucc) = 0 := by
      have := congrFun hy i
      simp only [f] at this
      rw [← this]
      exact infDist_zero_of_mem hmem
    exact ((hF _).mem_iff_infDist_zero ⟨y, hmem⟩).mpr h0
  by_cases h : ∃ i : Fin n, x ∈ F i.castSucc
  · obtain ⟨i, hi⟩ := h
    exact ⟨i.castSucc, x, hi, key i x hx hi⟩
  · push Not at h
    have hlast : ∀ y : Sphere n, (∀ i : Fin n, y ∉ F i.castSucc) → y ∈ F (Fin.last n) := by
      intro y hy
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov ▸ mem_univ y)
      rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
      · exact (hy k hj).elim
      · exact hj
    refine ⟨Fin.last n, x, hlast x h, hlast (-x) fun i hi => h i ?_⟩
    have := key i (-x) (by rw [neg_neg]; exact hx.symm) hi
    rwa [neg_neg] at this

/-- **Lyusternik–Shnirel'man, open covers (LS-o)**: if `n + 1` open sets cover `Sⁿ`, one of them
contains a pair of antipodal points. -/
theorem exists_antipodal_mem_of_open_cover {n : ℕ} (U : Fin (n + 1) → Set (Sphere n))
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) : ∃ i x, x ∈ U i ∧ -x ∈ U i := by
  obtain ⟨V, hV, -, hVU⟩ := exists_subset_iUnion_closure_subset isClosed_univ hU
    (fun _ _ => toFinite _) hcov.ge
  obtain ⟨i, x, hx, hx'⟩ := exists_antipodal_mem_of_closed_cover (fun i => closure (V i))
    (fun _ => isClosed_closure)
    (eq_univ_of_univ_subset (hV.trans (iUnion_mono fun _ => subset_closure)))
  exact ⟨i, x, hVU i hx, hVU i hx'⟩

end TopComb.BorsukUlam
