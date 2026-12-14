module

public import TopComb.Kneser.Sarkaria
public import TopComb.PLApprox.Unconditional

/-!
# The chromatic number of Kneser hypergraphs

For `r` a prime power, the Kneser hypergraph `KG^r(N + 1, n)` of the `n`-subsets of
`{0, …, N}`, with an edge for every `r` pairwise disjoint sets, has chromatic number at least
`⌊N / (r - 1)⌋ - d` whenever `r (n - 2) < (r - 1) d` and `(r - 1)(d + 1) ≤ N`
(`le_familyChromatic_kneserHypergraph`). For `r = 2` and the least such `d` this is Lovász's
`χ(KG(N + 1, n)) ≥ N + 3 - 2n`; for larger `r` it is a form of the bound
`⌈(N + 1 - r (n - 1)) / (r - 1)⌉` of N. Alon, P. Frankl and L. Lovász (Trans. Amer. Math.
Soc. 298, 1986), sometimes weaker by one.

The proof is Corollary 4.7 of arXiv:1607.01003 (`le_familyChromatic_of_noCoincidence`) applied to
the `(n - 2)`-skeleton of the simplex: its minimal nonfaces are the `n`-subsets, and a map in
general position (`exists_isGP_isStrongGP_approx`) has no `r`-fold coincidence of pairwise disjoint
faces of dimension at most `n - 2` in `ℝ^d` when `r (n - 2) < (r - 1) d`.

From the formalization of arXiv:1607.01003 (`papers/1607.01003`):
`IntersectionPatterns/Kneser.lean`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

variable {r n N d : ℕ}

/-- A general-position map of the `m`-skeleton of `Δ_N` to `ℝ^d` has no `r` pairwise disjoint
faces whose images meet, when `r m < (r - 1) d`. -/
theorem exists_noCoincidence_skeleton {m : ℕ} (hr : 2 ≤ r) (hlt : r * m < (r - 1) * d) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ,
      ContinuousOn f ((Cx.full N).skel m).space ∧
      ∀ σ : Fin r → Finset (Fin (N + 1)),
        (∀ i, σ i ∈ ((Cx.full N).skel m).faces) →
        (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ¬ ImagesMeet f σ := by
  have hmd : m ≤ d := Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left
    (hlt.trans_le (Nat.mul_le_mul_right d (Nat.sub_le r 1))))
  obtain ⟨f, hf, -, -⟩ := exists_isGP_isStrongGP_approx r d (fun _ => m) hr (fun _ => hmd)
    N ((Cx.full N).skel m) (fun _ => 0) continuousOn_const 1 one_pos
  refine ⟨f, hf.continuousOn, fun σ hσ hdj hm => ?_⟩
  have hc : IsPiCell ((Cx.full N).skel m) (fun _ : Fin r => m) σ :=
    ⟨hσ, hdj, 1, fun i => (hσ i).2⟩
  have hsum : (∑ _ : Fin r, m) < (r - 1) * d := by simpa using hlt
  rw [imagesMeet_iff_interPts_nonempty,
    hf.interPts_eq_empty hc (hc.prodDim_le.trans_lt hsum)] at hm
  exact Set.not_nonempty_empty hm

/-- **Kneser hypergraphs are not colorable with few colors**, a form of the Alon–Frankl–Lovász
theorem for `r` a prime power: the `n`-subsets of `{0, …, N}` admit no coloring with
`⌊N / (r - 1)⌋ - d - 1` colors without `r` pairwise disjoint sets of one color, when
`r (n - 2) < (r - 1) d` and `(r - 1)(d + 1) ≤ N`. -/
theorem not_familyColorable_kneserHypergraph (hpp : IsPrimePow r) (hn : 2 ≤ n)
    (hd : r * (n - 2) < (r - 1) * d) (hN : (r - 1) * (d + 1) ≤ N) :
    ¬ FamilyColorable r (N / (r - 1) - d - 1) {σ : Finset (Fin (N + 1)) | #σ = n} := by
  obtain ⟨f, hf, hno⟩ := exists_noCoincidence_skeleton (N := N) hpp.two_le hd
  have h := not_kgColorable_of_noCoincidence hpp hN ((Cx.full N).skel (n - 2)) f hf hno
  simpa only [KGColorable, Cx.minNonfaces_skel, Nat.sub_add_cancel hn] using h

/-- **The chromatic number of Kneser hypergraphs**, a form of the Alon–Frankl–Lovász theorem for
`r` a prime power: `χ(KG^r(N + 1, n)) ≥ ⌊N / (r - 1)⌋ - d` when `r (n - 2) < (r - 1) d` and
`(r - 1)(d + 1) ≤ N`. Corollary 4.7 of arXiv:1607.01003 for the `(n - 2)`-skeleton of the
simplex. -/
theorem le_familyChromatic_kneserHypergraph (hpp : IsPrimePow r) (hn : 2 ≤ n)
    (hd : r * (n - 2) < (r - 1) * d) (hN : (r - 1) * (d + 1) ≤ N) :
    N / (r - 1) - d ≤ familyChromatic r {σ : Finset (Fin (N + 1)) | #σ = n} := by
  obtain ⟨f, hf, hno⟩ := exists_noCoincidence_skeleton (N := N) hpp.two_le hd
  have h := le_familyChromatic_of_noCoincidence hpp hN ((Cx.full N).skel (n - 2)) f hf hno
  simpa only [Cx.minNonfaces_skel, Nat.sub_add_cancel hn] using h

end TopComb
