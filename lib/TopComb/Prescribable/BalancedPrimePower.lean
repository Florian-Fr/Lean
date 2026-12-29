module

public import TopComb.Basic.Average
public import TopComb.Prescribable.TestMap
public import TopComb.Spaces.Constraint
public import TopComb.Spaces.JoinLift
public import TopComb.Volovikov.Ozaydin

@[expose] public section

/-!
# Balanced tuples are Tverberg prescribable for prime powers

Let `r` be a prime power and let `d₁, …, d_r` be a balanced tuple, that is, any two entries differ
by at most one, with `d₁ + ⋯ + d_r ≥ (r - 1) d`. Every continuous map from the simplex of dimension
`(r - 1)(d + 2)` to `ℝ^d` maps some `r` pairwise disjoint faces of dimensions at most `d₁, …, d_r`
to sets with a common point (`topPrescribableAt_of_balanced`). This is the balanced case of the
admissible-prescribable conjecture, a theorem of D. Jojić, S. T. Vrećica and R. T. Živaljević,
*Symmetric multiple chessboard complexes and a new theorem of Tverberg type*, J. Algebraic Combin.
46 (2017), 15–31, arXiv:1502.05290.

The proof is that of Theorem 8.1 of arXiv:2612.02152. A map without such faces gives an equivariant
map of the deleted product to `W_r^{⊕d}` without zeros. Its lift to a subspace of the deleted join
(`exists_srMap_Sigma_of_Pi`) extends to the deleted join, and together with the constraint map
(`exists_constraint_map`), whose zeros lie in this subspace, it contradicts the theorem of Özaydin
and Volovikov (`not_exists_srMap_of_isPrimePow`).
-/

noncomputable section

open Finset

namespace TopComb

variable {r d : ℕ}

/-- For a prime power `r` there is no equivariant map without zeros from the deleted product with
the dimension bounds of the nondecreasing balanced tuple with sum `(r - 1) d` to `W_r^{⊕d}`. -/
theorem not_exists_srMap_PiSet_lower_of_isPrimePow (hpp : IsPrimePow r) (d : ℕ) :
    ¬ ∃ g, IsSrMap tupAct tupAct (PiSet r ((r - 1) * (d + 2)) (lower r ((r - 1) * d)))
      (Wne r d) g := by
  have hr := hpp.two_le
  rintro ⟨g, hg⟩
  obtain ⟨L, hL⟩ := exists_srMap_Sigma_of_Pi (by omega) hg
  obtain ⟨E, hEc, hEW, hEeq, hEL⟩ := exists_equivariant_extension isAct_tupAct continuous_tupAct
    (isClosed_SigmaSet _ _) (fun γ _ hz => tupAct_mem_SigmaSet γ hz)
    (hL.mono subset_rfl fun _ hy => hy.1)
  obtain ⟨Φ, hΦ, hΦ0⟩ := exists_constraint_map (d := d) hr
  refine not_exists_srMap_of_isPrimePow r (d + 1) hpp
    (exists_srMap_SW_iff.2 ⟨fun z => pairW (E z) (Φ z), ?_, ?_, ?_⟩)
  · exact continuous_pairW.comp_continuousOn (hEc.continuousOn.prodMk hΦ.continuousOn)
  · intro z hz
    refine ⟨pairW_mem_W (hEW z) (hΦ.mapsTo hz), fun h0 => ?_⟩
    obtain ⟨hE0, hΦz⟩ := pairW_eq_zero_iff.1 h0
    have hzS := hΦ0 z hz hΦz
    exact (hL.mapsTo hzS).2 ((hEL z hzS).symm.trans hE0)
  · intro π z hz
    change pairW (E (tupAct π z)) (Φ (tupAct π z)) = tupAct π (pairW (E z) (Φ z))
    rw [hEeq, hΦ.equivariant π hz, pairW_tupAct]

/-- **Balanced tuples are Tverberg prescribable for prime powers** (Jojić, Vrećica and Živaljević,
arXiv:1502.05290): if `r` is a prime power, any two entries of `(d₁, …, d_r)` differ by at most one
and `d₁ + ⋯ + d_r ≥ (r - 1) d`, then every continuous map `Δ_{(r - 1)(d + 2)} → ℝ^d` maps some
`r` pairwise disjoint faces of dimensions at most `d₁, …, d_r` to sets with a common point. -/
theorem topPrescribableAt_of_balanced (hpp : IsPrimePow r) {dd : Fin r → ℕ} (hbal : Balanced dd)
    (hsum : (r - 1) * d ≤ ∑ i, dd i) : TopPrescribableAt r d ((r - 1) * (d + 2)) dd := by
  have hr := hpp.two_le
  refine TopPrescribableAt.of_perm (Tuple.sort dd) ?_
  have hmono : Monotone (dd ∘ Tuple.sort dd) := Tuple.monotone_sort dd
  have hge : (r - 1) * d ≤ ∑ i, dhat (dd ∘ Tuple.sort dd) i := by
    rw [sum_dhat_comp_perm, sum_congr rfl fun i _ => dhat_eq_self_of_balanced hbal i]
    exact hsum
  intro f hf
  by_contra hno
  refine not_exists_srMap_PiSet_lower_of_isPrimePow hpp d ⟨testPi f, ?_⟩
  exact (isSrMap_testPi (dd := dd ∘ Tuple.sort dd) hf fun σ hσ hm => hno ⟨σ, hσ, hm⟩).mono
    (PiSet_mono fun i => (lower_le_dhat hmono (by omega) hge i).trans (dhat_le _ i)) subset_rfl

end TopComb
