module

public import TopComb.MassPartition.Masses
public import TopComb.MassPartition.OddEquiparting

@[expose] public section

/-!
# Fair division and generalizations of Sperner- and KKM-type results, Section 2: `Δ(j, k)`

Section 2 of M. Asada, F. Frick, V. Pisharody, M. Polevy, D. Stoner, L. H. Tsang, Z. Wellner,
*Fair division and generalizations of Sperner- and KKM-type results*, arXiv:1701.04955, recalls
the hyperplane equipartition problem: `Δ(j, k)` is the least dimension `d` in which any `j` masses
on `ℝ^d` have a common equipartition by `k` affine hyperplanes. The masses, equipartitions and
`Δ(j, k)` are the library's `TopComb.MassPartition.IsMass`, `IsEquipartitionK` and
`massDelta`.

* `ham_sandwich`: the ham sandwich theorem, as recalled in Section 2;
* `massDelta_one_le`: `Δ(j, 1) ≤ j`;
* `avis_ramos`: the lower bound `Δ(j, k) ≥ ⌈j (2^k − 1)/k⌉` of Avis and Ramos;
* **Theorem 2.2** (`theorem_2_2_one`, `theorem_2_2_two`, `theorem_2_2_three`): Ramos's
  conjecture `Δ(j, k) = ⌈j (2^k − 1)/k⌉` holds for `k = 1`, for `k = 2`,
  `j ∈ {2^t − 1, 2^t, 2^t + 1}`, and for `k = 3`, `j ∈ {2, 4}`; the last case is the library's
  `massDelta_two_three` and `massDelta_four_three` (arXiv:1509.02959, Theorem 1.6).
-/

noncomputable section

open MeasureTheory TopComb.MassPartition TopComb.Products

namespace FairDivisionKKM

/-- The ham sandwich theorem, as recalled in Section 2 of arXiv:1701.04955: `d ≥ 1` probability
measures on `ℝ^d` for which every affine hyperplane is null are bisected by one affine hyperplane
`H = {y | ⟪u, y⟫ = a}`: `μᵢ(H⁺) = μᵢ(H⁻)` for all `i`. -/
theorem ham_sandwich {d : ℕ} (hd : 1 ≤ d) (μ : Fin d → Measure (E d))
    [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i (u : E d), u ≠ 0 → ∀ a : ℝ, μ i {y | inner ℝ u y = a} = 0) :
    ∃ (u : E d) (a : ℝ), u ≠ 0 ∧ ∀ i,
      μ i {y | a < inner ℝ u y} = μ i {y | inner ℝ u y < a} := by
  obtain ⟨u, a, h⟩ := massEquipartPropK_ham_sandwich hd μ fun i => ⟨inferInstance, hμ i⟩
  rcases Nat.exists_eq_add_of_le hd with ⟨d', rfl⟩
  refine ⟨u 0, a 0, (h 0).1 0, fun i => ?_⟩
  have hO : ∀ b : ZMod 2, affineOrthant u a (fun _ => b) =
      {y | 0 < walshSign b * (inner ℝ (u 0) y - a 0)} := fun b => by
    ext y
    simp [affineOrthant, Fin.forall_fin_one]
  have := (h i).2 (fun _ => 0) (fun _ => 1)
  rw [hO, hO] at this
  convert this using 2 <;> ext y <;>
    simp [walshSign_zero, walshSign_one]

/-- `Δ(j, 1) ≤ j`, from the ham sandwich theorem (Section 2 of arXiv:1701.04955). -/
theorem massDelta_one_le (j : ℕ) : massDelta j 1 ≤ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact (massDelta_zero 1).le
  · exact Nat.sInf_le (massEquipartPropK_ham_sandwich hj)

/-- The lower bound of Avis and Ramos, `Δ(j, k) ≥ ⌈j (2^k − 1)/k⌉` for `k ≥ 1` (Section 2 of
arXiv:1701.04955). -/
theorem avis_ramos (j : ℕ) {k : ℕ} (hk : 1 ≤ k) : ramosBound j k ≤ massDelta j k :=
  ramosBound_le_massDelta j hk

/-- **Theorem 2.2 of arXiv:1701.04955**, the case `k = 1`: Ramos's conjecture holds,
`Δ(j, 1) = ⌈j (2^1 − 1)/1⌉`. -/
theorem theorem_2_2_one (j : ℕ) : massDelta j 1 = ramosBound j 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [massDelta_zero, ramosBound]
  · rw [massDelta_one hj]
    simp [ramosBound]

/-- **Theorem 2.2 of arXiv:1701.04955**, the case `k = 2`: Ramos's conjecture
`Δ(j, 2) = ⌈j (2^2 − 1)/2⌉` holds for `j ∈ {2^t − 1, 2^t, 2^t + 1}`. -/
theorem theorem_2_2_two {t j : ℕ} (htj : j = 2 ^ t - 1 ∨ j = 2 ^ t ∨ j = 2 ^ t + 1) :
    massDelta j 2 = ramosBound j 2 := by
  rcases htj with rfl | rfl | rfl
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [massDelta_zero, ramosBound]
    · exact massDelta_two_pow_sub_one ht
  · exact massDelta_two_pow t
  · exact massDelta_two_pow_add_one t

/-- **Theorem 2.2 of arXiv:1701.04955**, the case `k = 3`: Ramos's conjecture
`Δ(j, 3) = ⌈j (2^3 − 1)/3⌉` holds for `j ∈ {2, 4}` (Blagojević, Frick, Haase and Ziegler:
`Δ(2, 3) = 5` and `Δ(4, 3) = 10`). -/
theorem theorem_2_2_three {j : ℕ} (hj : j = 2 ∨ j = 4) : massDelta j 3 = ramosBound j 3 := by
  rcases hj with rfl | rfl
  · rw [massDelta_two_three, ramosBound_two_three]
  · rw [massDelta_four_three, ramosBound_four_three]

end FairDivisionKKM
