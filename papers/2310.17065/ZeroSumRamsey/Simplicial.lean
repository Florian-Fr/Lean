module

public import ZeroSumRamsey.Barycenter
public import TopComb.Combinatorics.HallZeroSum
public import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv

/-!
# Theorem 5.6 of arXiv:2310.17065

Every `ℤ/n`-equivariant simplicial map `Δ_{n,2n−1} → Δ_{n−1}` is surjective. A simplicial map
to the full simplex `Δ_{n−1}` is a vertex map `φ : ℤ/n × [2n − 1] → ℤ/n`; it is equivariant if
`φ(i + g, j) = φ(i, j) + g`, and its geometric realization is the linear extension
`vertexLinearExt φ`.

As in the paper, it suffices that some face `{(i, π(i)) | i ∈ ℤ/n}` is mapped onto all vertices,
that is, that the values `a_{π(i)} + i`, `a_j = φ(0, j)`, are pairwise distinct
(`surjOn_vertexLinearExt_of_bijective`). The formal proof combines the EGZ theorem (Mathlib's
`ZMod.erdos_ginzburg_ziv`), which gives `n` columns whose values `a_j` sum to zero, with M. Hall's
theorem (Theorem 1.4, `TopComb.HallZeroSum.exists_equiv_bijective_add`), which makes the values
`a_{π(i)} + i` pairwise distinct: `theorem_5_6`. For `n = p` prime the chessboard form of EGZ
(`exists_bijective_add_of_chessboard`) gives the same directly: `theorem_5_6_prime`.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace ZeroSumRamsey

/-- An equivariant vertex map `Δ_{n,2n−1} → Δ_{n−1}` is surjective as soon as some injection
`π : ℤ/n → [2n − 1]` makes the values `φ(0, π(i)) + i` pairwise distinct: the face
`{(i, π(i))}` is then mapped onto the simplex. -/
theorem surjOn_vertexLinearExt_of_bijective {n : ℕ} [NeZero n]
    (φ : ZMod n × Fin (2 * n - 1) → ZMod n) (heq : ∀ g i j, φ (i + g, j) = φ (i, j) + g)
    {π : ZMod n ↪ Fin (2 * n - 1)} (hπ : Function.Bijective fun i => φ (0, π i) + i) :
    Set.SurjOn (vertexLinearExt φ) (chessboardSpace (ZMod n) (Fin (2 * n - 1)))
      (simplex (ZMod n)) := by
  classical
  intro y hy
  let σ := Equiv.ofBijective _ hπ
  have hφ : ∀ i, φ (i, π i) = σ i := fun i => by
    simpa [σ] using heq i 0 (π i)
  let x : ZMod n × Fin (2 * n - 1) → ℝ := fun v => if v.2 = π v.1 then y (σ v.1) else 0
  have hsum : ∀ {M : Type} [AddCommMonoid M] [Module ℝ M] (F : ZMod n × Fin (2 * n - 1) → M),
      ∑ v, x v • F v = ∑ i, y (σ i) • F (i, π i) := by
    intro M _ _ F
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single (π i)]
    · simp [x]
    · intro j _ hj
      simp [x, hj]
    · simp
  refine ⟨x, mem_chessboardSpace_of (fun v => ?_) ?_ (fun v w hv hw h => ?_)
    (fun v w hv hw h => ?_), ?_⟩
  · simp only [x]
    split_ifs
    · exact hy.1 _
    · exact le_rfl
  · have := hsum (M := ℝ) (fun _ => 1)
    simp only [smul_eq_mul, mul_one] at this
    rw [this, Equiv.sum_comp σ y]
    exact hy.2
  · have h1 : v.2 = π v.1 := by by_contra h'; simp [x, h'] at hv
    have h2 : w.2 = π w.1 := by by_contra h'; simp [x, h'] at hw
    exact Prod.ext h (by rw [h1, h2, h])
  · have h1 : v.2 = π v.1 := by by_contra h'; simp [x, h'] at hv
    have h2 : w.2 = π w.1 := by by_contra h'; simp [x, h'] at hw
    have := π.injective (h1.symm.trans (h.trans h2))
    exact Prod.ext this h
  · rw [vertexLinearExt_eq_sum, hsum (M := ZMod n → ℝ)]
    simp only [hφ]
    rw [Equiv.sum_comp σ (fun c => y c • Pi.single c (1 : ℝ))]
    funext c
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    rw [sum_ite_eq univ c y, ite_eq_left (mem_univ c)]

/-- **Theorem 5.6** of arXiv:2310.17065 for `n = p` prime: every `ℤ/p`-equivariant simplicial
map `Δ_{p,2p−1} → Δ_{p−1}` is surjective. The simplicial map is given by its vertex map
`φ : ℤ/p × [2p − 1] → ℤ/p`, equivariant for the shift of the rows; its geometric realization is
`vertexLinearExt φ` on `chessboardSpace (ZMod p) (Fin (2 * p - 1))`. -/
theorem theorem_5_6_prime {p : ℕ} [Fact p.Prime] (φ : ZMod p × Fin (2 * p - 1) → ZMod p)
    (heq : ∀ g i j, φ (i + g, j) = φ (i, j) + g) :
    Set.SurjOn (vertexLinearExt φ) (chessboardSpace (ZMod p) (Fin (2 * p - 1)))
      (simplex (ZMod p)) := by
  obtain ⟨π, hπ⟩ := exists_bijective_add_of_chessboard (fun j => φ (0, j))
  exact surjOn_vertexLinearExt_of_bijective φ heq hπ

/-- **Theorem 5.6** of arXiv:2310.17065: for `n ≥ 1` (the paper: `n ≥ 2`), every
`ℤ/n`-equivariant simplicial map `Δ_{n,2n−1} → Δ_{n−1}` is surjective. The simplicial map is
given by its vertex map `φ : ℤ/n × [2n − 1] → ℤ/n`, equivariant for the shift of the rows; its
geometric realization is `vertexLinearExt φ` on `chessboardSpace (ZMod n) (Fin (2 * n - 1))`.
The formal proof combines the EGZ theorem, which gives `n` columns `j` whose values
`a_j = φ(0, j)` sum to zero, with M. Hall's theorem (Theorem 1.4), which gives a bijection `π`
from `ℤ/n` to these columns with the values `a_{π(i)} + i` pairwise distinct. -/
theorem theorem_5_6 {n : ℕ} [NeZero n] (φ : ZMod n × Fin (2 * n - 1) → ZMod n)
    (heq : ∀ g i j, φ (i + g, j) = φ (i, j) + g) :
    Set.SurjOn (vertexLinearExt φ) (chessboardSpace (ZMod n) (Fin (2 * n - 1)))
      (simplex (ZMod n)) := by
  classical
  obtain ⟨t, -, ht, hsum⟩ := ZMod.erdos_ginzburg_ziv (s := (univ : Finset (Fin (2 * n - 1))))
    (fun j => φ (0, j)) (by rw [card_univ, Fintype.card_fin])
  obtain ⟨π, hπ⟩ := HallZeroSum.exists_equiv_bijective_add (ι := t) (G := ZMod n)
    (by rw [Fintype.card_coe, ht, ZMod.card]) (fun j => φ (0, j.1))
    (by rw [Finset.sum_coe_sort t (fun j => φ (0, j))]; exact hsum)
  exact surjOn_vertexLinearExt_of_bijective φ heq
    (π := π.toEmbedding.trans (Function.Embedding.subtype _)) hπ

end ZeroSumRamsey

end
