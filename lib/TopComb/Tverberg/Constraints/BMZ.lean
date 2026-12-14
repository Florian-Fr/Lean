module

public import TopComb.Tverberg.Constraints.Partition

@[expose] public section

/-!
# The explicit optimal colored Tverberg input

`BMZStatement r d` is the conclusion of the Blagojević–Matschke–Ziegler theorem
at fixed multiplicity and target dimension. Its proof for prime `r` is
`TopComb.exists_colored_tverberg_partition` in `TopComb.ColoredTverberg.Main`. The generic
implication below keeps the interface as a hypothesis so it can be reused independently.
-/

noncomputable section

open Finset

namespace TopComb

/-- The precise optimal colored Tverberg input used in Section 9 of
*Tverberg plus constraints*. In its cited theorem `r` is prime. Every color
class has at most `r-1` vertices and the simplex dimension is at least
`(r-1)(d+1)`. Empty color classes are harmless. -/
def BMZStatement (r d : ℕ) : Prop :=
  ∀ (N c : ℕ), (r - 1) * (d + 1) ≤ N →
    ∀ col : Fin (N + 1) → Fin c,
      (∀ t, (univ.filter fun v => col v = t).card ≤ r - 1) →
    ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ,
      ContinuousOn f (Simplex N) →
      ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ ∧
        ∀ i, Set.InjOn col (σ i : Set (Fin (N + 1)))

@[deprecated (since := "2026-12-13")] alias BMZInput := BMZStatement

/-- A conditional colored version of the simultaneous-constraint lemma.
It preserves the rainbow faces supplied by BMZ in the enlarged target. -/
theorem BMZStatement.equal_constraints {r d c N m : ℕ} (h : BMZStatement r (d + c))
    (hN : (r - 1) * (d + 1 + c) ≤ N) (col : Fin (N + 1) → Fin m)
    (hcol : ∀ t, (univ.filter fun v => col v = t).card ≤ r - 1)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (g : (Fin (N + 1) → ℝ) → Fin c → ℝ)
    (hf : ContinuousOn f (Simplex N)) (hg : ContinuousOn g (Simplex N)) :
    ∃ (σ : Fin r → Finset (Fin (N + 1))) (x : Fin r → Fin (N + 1) → ℝ),
      (∀ i, (σ i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧
      (∀ i, x i ∈ face (σ i)) ∧ (∀ i j, f (x i) = f (x j)) ∧
      (∀ i j, g (x i) = g (x j)) ∧
      (∀ i, Set.InjOn col (σ i : Set (Fin (N + 1)))) := by
  let F : (Fin (N + 1) → ℝ) → Fin (d + c) → ℝ := fun x => Fin.append (f x) (g x)
  have hF : ContinuousOn F (Simplex N) := continuousOn_pi.mpr fun j => by
    induction j using Fin.addCases with
    | left j =>
      simp only [F, Fin.append_left]
      exact (continuous_apply j).comp_continuousOn hf
    | right j =>
      simp only [F, Fin.append_right]
      exact (continuous_apply j).comp_continuousOn hg
  obtain ⟨σ, hσ, hrain⟩ := h N m
    (by simpa only [show d + c + 1 = d + 1 + c by omega] using hN) col hcol F hF
  obtain ⟨x, hx, hFx⟩ := hσ.2.2.exists_points
  refine ⟨σ, x, hσ.1, hσ.2.1, hx, fun i j => funext fun k => ?_,
    fun i j => funext fun k => ?_, hrain⟩
  · simpa only [F, Fin.append_left] using congrFun (hFx i j) (Fin.castAdd c k)
  · simpa only [F, Fin.append_right] using congrFun (hFx i j) (Fin.natAdd d k)

@[deprecated (since := "2026-12-13")] alias BMZInput.equal_constraints :=
  BMZStatement.equal_constraints

end TopComb
