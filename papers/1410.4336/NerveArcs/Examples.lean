module

public import NerveArcs.MetricModels

/-!
# The concrete examples

The opposite semicircles in Example 3.3 of arXiv:1410.4336 intersect at two points.
Example 8.3 has nine maximal tetrahedra and three maximal triangles. The numerical
face counts below use kernel reduction of an explicit finite predicate.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex
open TopComb.Nerve TopComb.Nerve.Circular
open scoped Fin.NatCast

namespace NerveArcs

/-- The two opposite arcs in Example 3.3 of arXiv:1410.4336 have exactly two common points. -/
theorem example_3_3_intersection :
    evenArc 6 3 0 ∩ evenArc 6 3 3 =
      {0, ((1 / 2 : ℝ) : UnitAddCircle)} := by
  have h0 : evenArc 6 3 0 = (fun t : ℝ => (t : UnitAddCircle)) '' Set.Icc 0 (1 / 2) := by
    norm_num [evenArc]
  have h3 : evenArc 6 3 3 = (fun t : ℝ => (t : UnitAddCircle)) '' Set.Icc (1 / 2) 1 := by
    norm_num [evenArc]
  rw [h0, h3]
  ext x
  constructor
  · rintro ⟨⟨a, ha, hax⟩, ⟨b, hb, hbx⟩⟩
    by_cases hb1 : b = 1
    · subst hb1
      have hx : x = 0 := by simpa only [AddCircle.coe_period] using hbx.symm
      simp [hx]
    · have hblt : b < 1 := by
        rcases hb.2.lt_or_eq with h | h
        · exact h
        · exact (hb1 h).elim
      have hab : a = b :=
        (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
          ⟨ha.1, by linarith [ha.2]⟩ ⟨by linarith [hb.1], by simpa using hblt⟩).mp
            (hax.trans hbx.symm)
      have ha' : a = 1 / 2 := by linarith [ha.2, hb.1]
      have hx : x = ((1 / 2 : ℝ) : UnitAddCircle) := ha' ▸ hax.symm
      simp [hx]
  · intro hx
    rcases (Set.mem_insert_iff.mp hx) with hx | hx
    · subst hx
      exact ⟨⟨0, by norm_num, by simp⟩, ⟨1, by norm_num, by simp⟩⟩
    · have hx' : x = ((1 / 2 : ℝ) : UnitAddCircle) := Set.mem_singleton_iff.mp hx
      subst hx'
      exact ⟨⟨1 / 2, by norm_num, rfl⟩, ⟨1 / 2, by norm_num, rfl⟩⟩

/-- A finite, decidable list of maximal faces of the circular clique model. -/
def maximalCliqueFaces (n k : ℕ) [NeZero n] : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun σ =>
    σ.Nonempty ∧
    (∀ i ∈ σ, ∀ j ∈ σ, (j - i).val ≤ k ∨ (i - j).val ≤ k) ∧
    ∀ x : Fin n, (∀ i ∈ σ, (x - i).val ≤ k ∨ (i - x).val ≤ k) → x ∈ σ

theorem mem_maximalCliqueFaces {n k : ℕ} [NeZero n] {σ : Finset (Fin n)} :
    σ ∈ maximalCliqueFaces n k ↔ Maximal (fun τ => τ ∈ cliquePre n k) σ := by
  simp only [maximalCliqueFaces, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, hcl, hmax⟩
    refine ⟨mem_cliqueComplex.mpr ⟨hne, hcl⟩, fun τ hτ hστ x hx => ?_⟩
    exact hmax x fun i hi => (mem_cliqueComplex.mp hτ).2 i (hστ hi) x hx
  · rintro ⟨hσ, hmax⟩
    obtain ⟨hne, hcl⟩ := mem_cliqueComplex.mp hσ
    refine ⟨hne, hcl, fun x hx => ?_⟩
    apply hmax (y := insert x σ) ?_ (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
    refine mem_cliqueComplex.mpr ⟨Finset.insert_nonempty _ _, fun i hi j hj => ?_⟩
    by_cases hix : i = x
    · subst i
      by_cases hjx : j = x
      · subst j
        simp
      · exact (hx j ((Finset.mem_insert.mp hj).resolve_left hjx)).symm
    · have hiσ := (Finset.mem_insert.mp hi).resolve_left hix
      by_cases hjx : j = x
      · subst j
        exact hx i hiσ
      · exact hcl i hiσ j ((Finset.mem_insert.mp hj).resolve_left hjx)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- Example 8.3 of arXiv:1410.4336 has nine maximal 3-simplices. -/
theorem example_8_3_tetrahedra :
    ((maximalCliqueFaces 9 3).filter fun σ => σ.card = 4).card = 9 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- Example 8.3 of arXiv:1410.4336 has three maximal 2-simplices. -/
theorem example_8_3_triangles :
    ((maximalCliqueFaces 9 3).filter fun σ => σ.card = 3).card = 3 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- The twelve maximal simplices listed in Example 8.3 exhaust the maximal faces. -/
theorem example_8_3_maximal_faces : (maximalCliqueFaces 9 3).card = 12 := by
  decide

/-- A finite, decidable list of maximal faces of the circular nerve model. -/
def maximalNerveFaces (n k : ℕ) [NeZero n] : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun σ =>
    (σ.Nonempty ∧ ∃ i : Fin n, σ ⊆ cyclicInterval n i k) ∧
    ∀ τ : Finset (Fin n),
      (τ.Nonempty ∧ ∃ i : Fin n, τ ⊆ cyclicInterval n i k) → σ ⊆ τ → τ ⊆ σ

theorem mem_maximalNerveFaces {n k : ℕ} [NeZero n] {σ : Finset (Fin n)} :
    σ ∈ maximalNerveFaces n k ↔ Maximal (fun τ => τ ∈ nervePre n k) σ := by
  have hmem (τ : Finset (Fin n)) :
      τ ∈ nervePre n k ↔ τ.Nonempty ∧ ∃ i : Fin n, τ ⊆ cyclicInterval n i k := by
    rw [nervePre_eq, mem_generated]
    simp only [Set.mem_range, exists_exists_eq_and]
  simp only [maximalNerveFaces, Finset.mem_filter, Finset.mem_univ, true_and]
  simp_rw [← hmem]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- Example 3.3 of arXiv:1410.4336 has exactly six maximal faces, all 3-simplices. -/
theorem example_3_3_maximal_faces :
    (maximalNerveFaces 6 3).card = 6 ∧
      ∀ σ ∈ maximalNerveFaces 6 3, σ.card = 4 := by
  decide

end NerveArcs
