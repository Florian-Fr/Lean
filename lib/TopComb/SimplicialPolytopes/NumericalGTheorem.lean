module

public import TopComb.GTheorem.Sufficiency
public import TopComb.SimplicialPolytopes.Macaulay

/-!
# The numerical form of the g-theorem for spheres

A sequence `h_0, …, h_n` satisfies McMullen's conditions
(`TopComb.SimplicialPolytopes.McMullenConditions`) if `h_{n-i} = h_i`, `h_0 = 1`, and the numbers
`g_i = h_i - h_{i-1}` satisfy `g_i ≥ 0` and `g_{i+1} ≤ g_i^{<i>}` for the indices up to `n / 2`.

* `TopComb.SimplicialPolytopes.mcMullenConditions_iff`: the conditions in terms of M-sequences.
* `TopComb.SimplicialPolytopes.gTheorem_sphere`: **the g-theorem for simplicial spheres**: the
  conditions characterize the `h`-vectors of simplicial spheres of dimension `n - 1`.

The conditions are those of P. McMullen, *The numbers of faces of simplicial polytopes*, Israel J.
Math. 9 (1971), 559–570. That simplicial spheres satisfy them is a theorem of K. Adiprasito,
*Combinatorial Lefschetz theorems beyond positivity*, arXiv:1812.10454.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.GTheorem

namespace TopComb.SimplicialPolytopes

/-- **McMullen's conditions** for integers `h_0, …, h_n`: the Dehn–Sommerville equations
`h_{n-i} = h_i`, the equation `h_0 = 1`, the inequalities `h_i ≤ h_{i+1}` for `i + 1 ≤ n / 2`, and
`g_{i+1} ≤ g_i^{<i>}` for `g_i = h_i - h_{i-1}`, `1 ≤ i`, `i + 1 ≤ n / 2`. -/
structure McMullenConditions (n : ℕ) (h : ℕ → ℤ) : Prop where
  symm : ∀ i ≤ n, h (n - i) = h i
  zero : h 0 = 1
  le_succ : ∀ i, 2 * (i + 1) ≤ n → h i ≤ h (i + 1)
  sub_le : ∀ i, 2 * (i + 2) ≤ n →
    (h (i + 2) - h (i + 1)).toNat ≤ pseudopower (i + 1) (h (i + 1) - h i).toNat

/-- McMullen's conditions say that the numbers `h_{n-i} = h_i` are symmetric and that `1`,
`h_1 - h_0`, `h_2 - h_1`, … up to the index `n / 2` are the beginning of an M-sequence. -/
theorem mcMullenConditions_iff {n : ℕ} {h : ℕ → ℤ} : McMullenConditions n h ↔
    (∀ i ≤ n, h (n - i) = h i) ∧ h 0 = 1 ∧
      ∃ g : ℕ → ℕ, IsMSequence g ∧ ∀ i, 2 * (i + 1) ≤ n → h (i + 1) - h i = g (i + 1) := by
  constructor
  · intro H
    let g : ℕ → ℕ
      | 0 => 1
      | i + 1 => if 2 * (i + 1) ≤ n then (h (i + 1) - h i).toNat else 0
    refine ⟨H.symm, H.zero, g, isMSequence_iff.mpr ⟨rfl, fun i hi => ?_⟩, fun i hi => ?_⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      change (if 2 * (i + 2) ≤ n then (h (i + 2) - h (i + 1)).toNat else 0) ≤
        pseudopower (i + 1) (if 2 * (i + 1) ≤ n then (h (i + 1) - h i).toNat else 0)
      split_ifs with h1 h2
      · exact H.sub_le i h1
      · omega
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    · change _ = ((if 2 * (i + 1) ≤ n then (h (i + 1) - h i).toNat else 0 : ℕ) : ℤ)
      rw [ite_eq_left hi, Int.toNat_of_nonneg (sub_nonneg.mpr (H.le_succ i hi))]
  · rintro ⟨h1, h2, g, hg, h3⟩
    refine ⟨h1, h2, fun i hi => ?_, fun i hi => ?_⟩
    · have := h3 i hi
      have := Int.natCast_nonneg (g (i + 1))
      omega
    · rw [h3 (i + 1) hi, h3 i (by omega), Int.toNat_natCast, Int.toNat_natCast]
      exact (isMSequence_iff.mp hg).2 (i + 1) (Nat.succ_ne_zero i)

/-- **The g-theorem for simplicial spheres, numerical form** (K. Adiprasito, 2018, and, for the
existence, L. J. Billera and C. W. Lee, 1981). Integers `h_0, …, h_{d+1}` are the
`h`-numbers of a finite simplicial complex whose polyhedron is homeomorphic to the sphere `S^d` if
and only if they satisfy McMullen's conditions: `h_{d+1-i} = h_i`, `h_0 = 1`, `h_i ≤ h_{i+1}`, and
`h_{i+1} - h_i ≤ (h_i - h_{i-1})^{<i>}` in the range `i + 1 ≤ (d + 1) / 2`. -/
theorem gTheorem_sphere {d : ℕ} (h : ℕ → ℤ) :
    (∃ K : PreAbstractSimplicialComplex ℕ, K.faces.Finite ∧
      Nonempty (Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧
      ∀ i ≤ d + 1, K.hNumber (d + 1) i = h i) ↔ McMullenConditions (d + 1) h :=
  (gTheorem h).trans mcMullenConditions_iff.symm

end TopComb.SimplicialPolytopes
