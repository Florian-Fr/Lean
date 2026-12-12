module

public import TopComb.Loops.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic.Abel

/-!
# Limits of non-collinear parallelograms

The parallelogram convention in Theorem 2.4 of arXiv:1806.02484 allows four distinct collinear
vertices. In dimension at least two, every such parallelogram is a limit of non-collinear
parallelograms with four distinct vertices. The approximating vertices lie in the ambient space.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace TopComb.Loops

private theorem parallelogram_of_off_diagonal {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A C u : E} (hAC : A ≠ C) (hu : u ∉ ℝ ∙ (C - A)) :
    IsParallelogram A (A + u) C (C - u) ∧
      ¬ Collinear ℝ ({A, A + u, C - u} : Set E) := by
  have hncol : ¬ Collinear ℝ ({A, A + u, C - u} : Set E) := by
    intro hcol
    have hC : C ∈ affineSpan ℝ ({A, A + u, C - u} : Set E) := by
      have hx := (affineSpan ℝ ({A, A + u, C - u} : Set E)).smul_vsub_vadd_mem 1
        (subset_affineSpan ℝ _ (show A + u ∈ ({A, A + u, C - u} : Set E) by simp))
        (subset_affineSpan ℝ _ (show A ∈ ({A, A + u, C - u} : Set E) by simp))
        (subset_affineSpan ℝ _ (show C - u ∈ ({A, A + u, C - u} : Set E) by simp))
      convert hx using 1
      simp only [one_smul, vsub_eq_sub, vadd_eq_add]
      abel
    have hcol' := (collinear_insert_iff_of_mem_affineSpan hC).mpr hcol
    have hline : A + u ∈ line[ℝ, A, C] :=
      hcol'.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAC
    apply hu
    rw [Submodule.mem_span_singleton]
    exact (vadd_left_mem_affineSpan_pair (k := ℝ) (p₁ := A) (p₂ := C) (v := u)).mp
      (by simpa [vadd_eq_add, add_comm] using hline)
  have hAB := ne₁₂_of_not_collinear hncol
  have hAD := ne₁₃_of_not_collinear hncol
  have hBD := ne₂₃_of_not_collinear hncol
  have hBC : A + u ≠ C := by
    intro h
    apply hAD
    rw [← h]
    abel
  have hCD : C ≠ C - u := by
    intro h
    apply hAB
    have hu0 : u = 0 := by
      exact (sub_eq_self.mp h.symm)
    rw [hu0, add_zero]
  refine ⟨⟨by abel, ?_⟩, hncol⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/--
The parallelogram convention in Theorem 2.4 of arXiv:1806.02484: every parallelogram with four
distinct vertices is an ambient limit of non-collinear parallelograms with four distinct vertices
when the real vector space has dimension at least two.
-/
theorem IsParallelogram.tendsto_of_nondegenerate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A B C D : E} (h : IsParallelogram A B C D) (hd : 2 ≤ Module.finrank ℝ E) :
    ∃ q : ℕ → Fin 4 → E,
      (∀ n, IsParallelogram (q n 0) (q n 1) (q n 2) (q n 3) ∧
        ¬ Collinear ℝ ({q n 0, q n 1, q n 3} : Set E)) ∧
      Tendsto q atTop (𝓝 ![A, B, C, D]) := by
  have hAC : A ≠ C := by
    simpa using h.2.ne (by decide : (0 : Fin 4) ≠ 2)
  let S : Submodule ℝ E := ℝ ∙ (C - A)
  have hS : S ≠ ⊤ := by
    intro htop
    have hrank : Module.finrank ℝ S = 1 := finrank_span_singleton (sub_ne_zero.mpr hAC.symm)
    rw [htop, finrank_top] at hrank
    rw [hrank] at hd
    exact Nat.not_succ_le_self 1 hd
  have hdense : Dense (S : Set E)ᶜ := by
    apply interior_eq_empty_iff_dense_compl.mp
    exact Set.not_nonempty_iff_eq_empty.mp fun hi =>
      hS (S.eq_top_of_nonempty_interior' hi)
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hdense (B - A))
  refine ⟨fun n => ![A, A + u n, C, C - u n], ?_, ?_⟩
  · intro n
    exact parallelogram_of_off_diagonal hAC (hu n)
  · apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact tendsto_const_nhds
    · change Tendsto (fun n => A + u n) atTop (𝓝 B)
      have hB : A + (B - A) = B := by abel
      simpa only [hB] using (tendsto_const_nhds (x := A)).add hlim
    · exact tendsto_const_nhds
    · have hD : C - (B - A) = D := by
        apply add_left_cancel (a := B)
        calc
          B + (C - (B - A)) = A + C := by abel
          _ = B + D := h.1
      change Tendsto (fun n => C - u n) atTop (𝓝 D)
      simpa only [hD] using (tendsto_const_nhds (x := C)).sub hlim

end TopComb.Loops
