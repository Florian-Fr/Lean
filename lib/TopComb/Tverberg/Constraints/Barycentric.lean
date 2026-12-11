module

public import TopComb.Tverberg.Constraints.Basic
public import TopComb.Tverberg.Constraints.AffineBarycentric

@[expose] public section

/-!
# Topological Tverberg with equal barycentric coordinates

Apply the constraint lemma to all but one color mass. The total mass recovers
the last coordinate. The common support reduction then produces rainbow faces.
-/

noncomputable section

open Finset Set

namespace TopComb

/-- Topological Tverberg with equal barycentric coordinates, in the general
constraint-dimension form. Color classes may have at most `r` vertices. -/
theorem exists_equal_barycentric {r d c N : ℕ} (hpp : IsPrimePow r)
    (hN : (r - 1) * (d + 1 + c) ≤ N)
    (col : Fin (N + 1) → Fin (c + 1))
    (hcol : ∀ k, (Finset.univ.filter (fun v => col v = k)).card ≤ r)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ (σ : Fin r → Finset (Fin (N + 1))) (x : Fin r → Fin (N + 1) → ℝ),
      (∀ i, (σ i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧
      (∀ i, Set.InjOn col (σ i : Set _)) ∧ (∀ i, x i ∈ face (σ i)) ∧
      (∀ i j, f (x i) = f (x j)) ∧
      (∀ i j k, colorMass col (x i) k = colorMass col (x j) k) := by
  let g : (Fin (N + 1) → ℝ) → Fin c → ℝ := fun x k => colorMass col x k.succ
  have hg : ContinuousOn g (Simplex N) := by
    apply continuousOn_pi.mpr
    intro k
    exact (continuous_colorMass col k.succ).continuousOn
  obtain ⟨σ, x, _, hd, hx, hfval, hgval⟩ :=
    exists_tvPartition_constraints hpp hN f g hf hg
  have heq := equal_colorMass_of_tail col x (fun i => (hx i).1)
    (fun i j k => congrFun (hgval i j) k)
  obtain ⟨hne, hdisj, hrainbow, hxface⟩ :=
    rainbow_supports_of_constraints col hcol σ x hd hx heq
  exact ⟨fun i => supp (x i), x, hne, hdisj, hrainbow, hxface, hfval, heq⟩

end TopComb
