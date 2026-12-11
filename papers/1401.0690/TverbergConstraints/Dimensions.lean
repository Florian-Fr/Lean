module

public import TopComb.Tverberg.Constraints.Dimensions

@[expose] public section

/-! # Section 6: full uniform and nonuniform dimension bounds -/

noncomputable section

open Finset TopComb

namespace TverbergConstraints

/-- **Theorem 6.3**, with the paper's sharp bound for every target dimension.
No divisibility condition on `d` is needed. -/
theorem theorem_6_3 {r d k N : ℕ} (hpp : IsPrimePow r)
    (hk : (r - 1) * d ≤ r * k) (hN : (r - 1) * (d + 2) ≤ N) :
    TopPrescribableAt r d N (fun _ => k) :=
  topPrescribableAt_dimension_bound hpp hk hN

/-- **Theorem 6.5.** Nonuniform dimension bounds: the faces of largest
dimension together occupy at most `N-(r-s)+1` vertices. -/
theorem theorem_6_5 {r d N k s : ℕ} (hpp : IsPrimePow r)
    (hN : (r - 1) * (d + 2) ≤ N) (hs : s < r)
    (hbound : N + 1 < r * (k + 1) + s)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ ∧
      (∀ i, (σ i).card ≤ k + 1) ∧
      (univ.filter fun i => (σ i).card = k + 1).card * (k + 1) ≤ N - (r - s) + 1 :=
  exists_tvPartition_nonuniform hpp hN hs hbound f hf

/-- **Theorem 6.6.** The sharpened van Kampen–Flores theorem, with exact
dimensions `ceil(d/2)` and `floor(d/2)`, including odd `d`. The proof also
allows the trivial zero-dimensional case. -/
theorem theorem_6_6 {d : ℕ} (f : (Fin (d + 2 + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex (d + 2))) :
    ∃ σ : Fin 2 → Finset (Fin (d + 2 + 1)),
      (σ 0).card = (d + 1) / 2 + 1 ∧ (σ 1).card = d / 2 + 1 ∧
      Disjoint (σ 0) (σ 1) ∧ ImagesMeet f σ :=
  exists_sharp_radon_faces d f hf

end TverbergConstraints
