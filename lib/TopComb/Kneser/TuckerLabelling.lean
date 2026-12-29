module

public import TopComb.Kneser.SignedPairLabels
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Topology.BorsukUlam.OctahedralTucker

/-!
# Kneser's conjecture from Tucker's lemma

This is Section 2 of J. Matoušek, *A combinatorial proof of Kneser's conjecture*, Combinatorica 24
(2004), 163–170.

The faces of the octahedral sphere in `ℝⁿ` correspond to the nonzero sign vectors in `{-1, 0, 1}ⁿ`,
and a face lies in another one if the sign vectors `σ`, `τ` satisfy `σ ⪯ τ`, that is, `τ` agrees
with `σ` on the support of `σ` (`SignVec.FaceLE`). The cone with apex `0` over the barycentric
subdivision of the octahedral sphere is an antipodally symmetric triangulation `K` of the octahedral
ball. Its vertices are all sign vectors, and its edges are the pairs `σ ≠ τ` with `σ ⪯ τ`. For this
triangulation Tucker's lemma reads as follows (`TopComb.exists_faceLE_eq_neg`): if the vertices
carry labels from `{±1, …, ±n}` and opposite vertices of the sphere carry opposite labels, then
there is an edge with opposite labels.

Let `c` be a coloring of the `k`-element subsets of an `n`-element set with the `n - 2k + 1` colors
`2k, …, n`. A sign vector `σ` gives the pair of disjoint sets `A = {i | σᵢ = 1}` and
`B = {i | σᵢ = -1}` and has the label `TopComb.pairLabel` of this pair. By Tucker's lemma there is
an edge with opposite labels, and it gives two disjoint `k`-element sets of the same color
(`TopComb.exists_disjoint_eq_of_tucker`).
-/

@[expose] public section

open Finset

namespace TopComb

variable {n k : ℕ}

/-- **Tucker's lemma** for the cone over the barycentric subdivision of the octahedral sphere, the
triangulation in Section 2 of J. Matoušek, *A combinatorial proof of Kneser's conjecture* (2004):
if all sign vectors of length `n ≥ 1` carry labels from `{±1, …, ±n}` and opposite nonzero sign
vectors carry opposite labels, then there are `σ ⪯ τ` with opposite labels. -/
theorem exists_faceLE_eq_neg (hn : 1 ≤ n) (ℓ : (Fin n → SignType) → ℤ)
    (hrange : ∀ σ, ℓ σ ≠ 0 ∧ (ℓ σ).natAbs ≤ n) (hodd : ∀ σ, σ ≠ 0 → ℓ (-σ) = -ℓ σ) :
    ∃ σ τ, SignVec.FaceLE σ τ ∧ ℓ σ = -ℓ τ := by
  by_cases h0 : ∃ σ, σ ≠ 0 ∧ (ℓ σ).natAbs = (ℓ 0).natAbs
  · -- the apex and `σ` or `-σ` have opposite labels
    obtain ⟨σ, hσ, h⟩ := h0
    rcases Int.natAbs_eq_natAbs_iff.1 h with h | h
    · exact ⟨0, -σ, SignVec.faceLE_zero_left _, by rw [hodd σ hσ, h, neg_neg]⟩
    · exact ⟨0, σ, SignVec.faceLE_zero_left _, by rw [h, neg_neg]⟩
  · -- the absolute value of the label of the apex does not occur on the sphere and is left out
    push Not at h0
    let j := (ℓ 0).natAbs
    have hj : 0 < j ∧ j ≤ n := ⟨Int.natAbs_pos.2 (hrange 0).1, (hrange 0).2⟩
    let g (x : ℤ) : ℤ := if x.natAbs < j then x else if 0 < x then x - 1 else x + 1
    have hg (x : ℤ) : g (-x) = -g x := by
      simp only [g, Int.natAbs_neg]
      split_ifs <;> omega
    have hinj (x y : ℤ) (hx : x.natAbs ≠ j) (hy : y.natAbs ≠ j) (h : g x = -g y) : x = -y := by
      simp only [g] at h
      split_ifs at h <;> omega
    obtain ⟨σ, τ, hle, h⟩ := octahedral_tucker_fin hn (fun σ ↦ g (ℓ σ.1))
      (fun σ ↦ (congrArg g (hodd σ.1 σ.2)).trans (hg _))
      (fun σ ↦ by
        have h1 := h0 σ.1 σ.2
        have h2 := hrange σ.1
        simp only [g]
        split_ifs <;> omega)
      (fun σ ↦ by
        have h1 := h0 σ.1 σ.2
        have h2 := hrange σ.1
        simp only [g]
        split_ifs <;> omega)
    exact ⟨σ, τ, hle, hinj _ _ (h0 σ.1 σ.2) (h0 τ.1 τ.2) h⟩

/-- **Kneser's conjecture** (L. Lovász), with the proof from Tucker's lemma in Section 2 of J.
Matoušek, *A combinatorial proof of Kneser's conjecture* (2004): if the `k`-element subsets of an
`n`-element set, `n ≥ 2k ≥ 2`, are colored with `n - 2k + 1` colors, then two disjoint ones have the
same color. -/
theorem exists_disjoint_eq_of_tucker (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (c : {S : Finset (Fin n) // #S = k} → Fin (n - 2 * k + 1)) :
    ∃ S T, Disjoint S.1 T.1 ∧ c S = c T := by
  -- the colors are renamed to `2k, …, n`
  let c' (S : {S : Finset (Fin n) // #S = k}) : ℕ := 2 * k + c S
  have hc (S) : 2 * k ≤ c' S ∧ c' S ≤ n := ⟨Nat.le_add_right _ _, by
    have := (c S).2
    change 2 * k + (c S : ℕ) ≤ n
    omega⟩
  let A (σ : Fin n → SignType) : Finset (Fin n) := {i | σ i = 1}
  let B (σ : Fin n → SignType) : Finset (Fin n) := {i | σ i = -1}
  have hAB (σ) : Disjoint (A σ) (B σ) := disjoint_left.2 fun i hi hi' ↦ by
    have h := (mem_filter.1 hi).2.symm.trans (mem_filter.1 hi').2
    exact absurd h (by decide)
  have hAneg (σ) : A (-σ) = B σ := by
    ext i
    simp [A, B, neg_eq_iff_eq_neg]
  have hBneg (σ) : B (-σ) = A σ := by
    ext i
    simp [A, B]
  have hmono {σ τ} (h : SignVec.FaceLE σ τ) : A σ ⊆ A τ ∧ B σ ⊆ B τ := by
    constructor <;> intro i hi <;> have hi' := (mem_filter.1 hi).2 <;>
      exact mem_filter.2 ⟨mem_univ i, (h i (by rw [hi']; decide)).trans hi'⟩
  obtain ⟨σ, τ, hle, h⟩ := exists_faceLE_eq_neg (by omega) (fun σ ↦ pairLabel c' (A σ) (B σ))
    (fun σ ↦ by
      have h := pairLabel_range hn hc hk (A σ) (B σ)
      exact ⟨h.1, by have := abs_le.1 h.2; omega⟩)
    (fun σ hσ ↦ by
      simp only [hAneg, hBneg]
      refine pairLabel_swap (hAB σ) ?_
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hσ
      refine ⟨i, ?_⟩
      simp only [A, B, mem_union, mem_filter, mem_univ, true_and]
      revert hi
      change σ i ≠ 0 → _
      cases σ i <;> decide)
  obtain ⟨S, T, hST, h⟩ := exists_disjoint_eq_of_pairLabel_eq_neg hk (fun S ↦ (hc S).1)
    (hmono hle).1 (hmono hle).2 (hAB τ) h
  exact ⟨S, T, hST, Fin.ext (Nat.add_left_cancel h)⟩

/-- **Kneser's conjecture**, with the proof from Tucker's lemma in Section 2 of J. Matoušek, *A
combinatorial proof of Kneser's conjecture* (2004): for `n ≥ 2k ≥ 2` the Kneser graph `KG(n, k)` has
no proper coloring with `n - 2k + 1` colors. -/
theorem not_colorable_kneserGraph_of_tucker (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ¬ (SimpleGraph.kneserGraph (Fin n) k).Colorable (n - 2 * k + 1) := fun ⟨C⟩ ↦ by
  obtain ⟨S, T, hST, h⟩ := exists_disjoint_eq_of_tucker hk hn C
  exact C.valid ((SimpleGraph.kneserGraph_adj_iff_disjoint hk S T).2 hST) h

end TopComb
