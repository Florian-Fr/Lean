module

public import TopComb.TernaryGraphs.Polygon

/-! # Reduced homology of paths in the two nonvanishing residue classes -/

@[expose] public section

namespace TopComb.TernaryGraphs
open Finset SetChain Leray

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V} {x : ℕ → V} {n : ℕ}

theorem path_link (hn : 2 ≤ n) (h : Polygon G x n False) :
    vertexLink (indep G (vertices x n)) (x 1) =
      indep G (vertices (fun i => x (3+i)) (n - 3)) := by
  apply indep_link (mem_vertices.mpr ⟨1, hn, rfl⟩)
  intro w
  rw [mem_tail, mem_vertices]
  constructor
  · rintro ⟨i, hi, hu, rfl⟩
    have hi' : i < n := by omega
    rw [Ne, h.inj hi' hn, h.adj hn hn hi']
    exact ⟨⟨i, hi', rfl⟩, by omega, by omega⟩
  · rintro ⟨⟨i, hi, rfl⟩, he, ha⟩
    rw [Ne, h.inj hi hn] at he
    rw [h.adj hn hn hi] at ha
    exact ⟨i, by omega, by omega, rfl⟩

variable [Fintype V] (K : Type*) [Field K]

/-- Removing the second vertex isolates the first. -/
theorem path_delete (hn : 2 ≤ n) (h : Polygon G x n False) :
    Tag K (vertexDeletion (indep G (vertices x n)) (x 1)) (-1) := by
  rw [indep_delete]
  have hp : x 0 ∈ (vertices x n).erase (x 1) :=
    mem_erase.mpr ⟨(h 0 1 (by decide) hn).1, mem_vertices.mpr ⟨0, by omega, rfl⟩⟩
  have hc (w) (hw : w ∈ (vertices x n).erase (x 1)) : ¬G.Adj (x 0) w := by
    obtain ⟨he, hm⟩ := mem_erase.mp hw
    obtain ⟨i, hi, rfl⟩ := mem_vertices.mp hm
    rw [Ne, h.inj hi hn] at he
    rw [h.adj hn (show 0 < n by omega) hi]
    grind
  exact tag_vanishing (lower_indep _ _) (acyc_of_cone K (cone_indep hp hc))

/-- For `n = 3k` and `n = 3k + 2`, an induced path on `n` vertices carries one
reduced homology class, in face cardinality `⌊(n + 1)/3⌋`. -/
theorem path_homology (h : Polygon G x n False) (hn : n % 3 ≠ 1) :
    Tag K (indep G (vertices x n)) ((n + 1) / 3 : ℕ) ∧
      weight (indep G (vertices x n)) = (-1 : ℤ) ^ ((n + 1) / 3) := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n
      have he := empty_indep (K := K) (G := G)
      have hv : vertices x 0 = ∅ := by simp [vertices]
      rw [hv]
      refine ⟨he, ?_⟩
      classical
      have hm : indep G ∅ = {∅} := by
        ext s
        change (s ⊆ ∅ ∧ G.IsIndepSet s) ↔ s = ∅
        simp [SimpleGraph.isIndepSet_iff]
        rintro rfl
        simp
      rw [hm]
      simp [weight, sum_filter]
    have hn' : 2 ≤ n := by omega
    have ht : Polygon G (fun i => x (3+i)) (n-3) False := by
      by_cases hl : 3 ≤ n
      · exact h.tail (by decide) (by omega)
      · intro i j _ hj
        omega
    obtain ⟨hl, hw⟩ := ih (n-3) (by omega) ht (by omega)
    rw [← path_link hn' h] at hl hw
    have hd := path_delete K hn' h
    rw [show (n+1)/3 = (n-3+1)/3 + 1 by omega, Nat.cast_add, Nat.cast_one]
    refine ⟨tag_del_star (lower_indep _ _) hl (by omega) hd, ?_⟩
    rw [weight_split _ (x 1), hd.star.mpr rfl, hw, pow_succ]
    ring

end TopComb.TernaryGraphs
