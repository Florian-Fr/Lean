module

public import TopComb.Tverberg.Constraints.Basic
public import TopComb.Tverberg.Constraints.Distance

@[expose] public section

/-!
# The constraint method for unavoidable subcomplexes

Equal distances to an unavoidable subcomplex must all vanish. Replacing each
coincidence face by the support of its coincidence point then puts every face
in the complex. Applying topological Tverberg to finitely many distance
coordinates proves Lemma 4.2 and Theorem 4.3 of *Tverberg plus constraints*.
-/

noncomputable section

open Finset

namespace TopComb

variable {r N d c : ℕ}

/-- Theorem 4.3: finitely many unavoidable subcomplexes simultaneously contain
all the faces of a Tverberg partition, at the corresponding vertex threshold. -/
theorem exists_tvPartition_mem_unavoidable (hpp : IsPrimePow r)
    (hN : (r - 1) * (d + 1 + c) ≤ N)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N))
    (K : Fin c → Cx N) (hK : ∀ t, TvUnavoidable r f (K t)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)),
      IsTvPartition f σ ∧ ∀ i t, σ i ∈ (K t).faces := by
  let g : (Fin (N + 1) → ℝ) → Fin c → ℝ :=
    fun x t => Metric.infDist x (K t).space
  have hg : Continuous g := continuous_pi fun t => Metric.continuous_infDist_pt (K t).space
  obtain ⟨σ, x, _, hdisj, hx, heq, hgeq⟩ :=
    exists_tvPartition_constraints hpp hN f g hf hg.continuousOn
  have hr : 0 < r := lt_of_lt_of_le (by decide : 0 < 2) hpp.two_le
  exact ⟨fun i => supp (x i), IsTvPartition.supports hr hdisj hx heq,
    supports_mem_unavoidable_of_equal_infDist hr hdisj hx heq K hK
      (fun i j t => congrFun (hgeq i j) t)⟩

/-- Lemma 4.2: one unavoidable subcomplex contains a full Tverberg partition. -/
theorem exists_tvPartition_mem_unavoidable_one (hpp : IsPrimePow r)
    (hN : (r - 1) * (d + 2) ≤ N)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N))
    (K : Cx N) (hK : TvUnavoidable r f K) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ ∧ ∀ i, σ i ∈ K.faces := by
  obtain ⟨σ, hσ, hmem⟩ := exists_tvPartition_mem_unavoidable (c := 1) hpp
    (by simpa [Nat.add_assoc] using hN) f hf (fun _ => K) (fun _ => hK)
  exact ⟨σ, hσ, fun i => hmem i 0⟩

end TopComb
