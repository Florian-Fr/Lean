module

public import TopComb.Tverberg.Constraints.Partition
public import TopComb.Tverberg.Tverberg
public import TopComb.Prescribable.Exact

@[expose] public section

/-!
# Tverberg partitions and simultaneous constraints

The reusable forms of Theorem 3.1 and Lemma 3.2 of *Tverberg plus constraints*.
The existing prime-power topological Tverberg theorem is extended along a face
inclusion, and the constraint lemma applies it to a pair of continuous maps.
-/

noncomputable section

open Finset

namespace TopComb

variable {r N d : ℕ}

/-- Topological Tverberg at its sharp vertex threshold, expressed as
prescribability with the trivial dimension bounds. -/
theorem topPrescribableAt_tverberg_threshold (hpp : IsPrimePow r) (d : ℕ) :
    TopPrescribableAt r d ((r - 1) * (d + 1)) (fun _ => (r - 1) * (d + 1)) :=
  fun f hf => by
    obtain ⟨σ, hne, hdisj, hm⟩ := topological_tverberg' hpp rfl f hf
    exact ⟨σ, ⟨fun i => ⟨hne i, (card_le_univ _).trans (by simp)⟩, hdisj⟩, hm⟩

/-- The topological Tverberg theorem for any simplex at least as large as
the sharp threshold. -/
theorem exists_tvPartition (hpp : IsPrimePow r)
    (hN : (r - 1) * (d + 1) ≤ N)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ := by
  obtain ⟨σ, ⟨hne, hdisj⟩, hm⟩ :=
    (topPrescribableAt_tverberg_threshold hpp d).mono hN f hf
  exact ⟨σ, fun i => (hne i).1, hdisj, hm⟩

/-- Simultaneously equalize a continuous map and `c` continuous constraints.
Each constraint costs `r - 1` additional vertices. -/
theorem exists_tvPartition_constraints (hpp : IsPrimePow r) {c : ℕ}
    (hN : (r - 1) * (d + 1 + c) ≤ N)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (g : (Fin (N + 1) → ℝ) → Fin c → ℝ)
    (hf : ContinuousOn f (Simplex N)) (hg : ContinuousOn g (Simplex N)) :
    ∃ (σ : Fin r → Finset (Fin (N + 1))) (x : Fin r → Fin (N + 1) → ℝ),
      (∀ i, (σ i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧
      (∀ i, x i ∈ face (σ i)) ∧ (∀ i j, f (x i) = f (x j)) ∧
      (∀ i j, g (x i) = g (x j)) := by
  let F : (Fin (N + 1) → ℝ) → Fin (d + c) → ℝ := fun x => Fin.append (f x) (g x)
  have hF : ContinuousOn F (Simplex N) := continuousOn_pi.2 fun j => by
    induction j using Fin.addCases with
    | left j =>
      simp only [F, Fin.append_left]
      exact (continuous_apply j).comp_continuousOn hf
    | right j =>
      simp only [F, Fin.append_right]
      exact (continuous_apply j).comp_continuousOn hg
  obtain ⟨σ, hne, hdisj, y, hy⟩ := exists_tvPartition hpp (d := d + c)
    (by rw [show d + c + 1 = d + 1 + c by ring]; exact hN) F hF
  simp only [Set.mem_image] at hy
  choose x hx hxy using hy
  refine ⟨σ, x, hne, hdisj, hx, fun i j => funext fun k => ?_,
    fun i j => funext fun k => ?_⟩
  · have hi := congrFun (hxy i) (Fin.castAdd c k)
    have hj := congrFun (hxy j) (Fin.castAdd c k)
    simp only [F, Fin.append_left] at hi hj
    rw [hi, hj]
  · have hi := congrFun (hxy i) (Fin.natAdd d k)
    have hj := congrFun (hxy j) (Fin.natAdd d k)
    simp only [F, Fin.append_right] at hi hj
    rw [hi, hj]

end TopComb
