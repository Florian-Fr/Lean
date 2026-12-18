module

public import GeodesicComplexity.Defs
import Mathlib.Tactic.FinCases

@[expose] public section

/-! # A local obstruction for six costs satisfying one balance equation

For the six squared distances of Section 3.3 of arXiv:2508.19362, the sum over even
orders agrees with the sum over odd orders. Start with a tie of all six costs. Raise the
chosen cost and one of opposite parity by the same small amount. This excludes the
current domain while retaining four tied minima. At each subsequent step a previously
raised cost of the opposite parity can serve as the second coordinate, leaving just one
fewer minimum. Four such exclusions require at least five domains.
-/

noncomputable section

namespace GeodesicComplexity.Octahedron

open Set

private def bump (x : Fin 6 → ℝ) (i j : Fin 6) (t : ℝ) (k : Fin 6) : ℝ :=
  x k + if k = i ∨ k = j then t else 0

private theorem bump_balance {x : Fin 6 → ℝ} (hx : x 0 + x 1 + x 2 = x 3 + x 4 + x 5)
    {i j : Fin 6} (hij : i < 3 ↔ ¬ j < 3) (t : ℝ) :
    bump x i j t 0 + bump x i j t 1 + bump x i j t 2 =
      bump x i j t 3 + bump x i j t 4 + bump x i j t 5 := by
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [bump] <;> linarith

private theorem exists_bump_mem {V : Set (Fin 6 → ℝ)} (hV : IsOpen V)
    {x : Fin 6 → ℝ} (hx : x ∈ V) (i j : Fin 6) :
    ∃ t : ℝ, 0 < t ∧ bump x i j t ∈ V := by
  have hc : Continuous (bump x i j) := by
    apply continuous_pi
    intro k
    unfold bump
    split <;> fun_prop
  have hzero : bump x i j 0 = x := by ext; simp [bump]
  have hmem : (0 : ℝ) ∈ bump x i j ⁻¹' V := by simpa [hzero] using hx
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp (hV.preimage hc) 0 hmem
  refine ⟨r / 2, by linarith, hs ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < r / 2)]
  linarith

private theorem exists_partner {A : Finset (Fin 6)}
    (hA : A.Nonempty → ∀ i : Fin 6, ∃ j ∈ A, i < 3 ↔ ¬j < 3) (i : Fin 6) :
    ∃ (j : Fin 6) (B : Finset (Fin 6)), (i < 3 ↔ ¬j < 3) ∧ A ⊆ B ∧ i ∈ B ∧ j ∈ B ∧
      (A.Nonempty → B.card ≤ A.card + 1) ∧ (¬A.Nonempty → B.card ≤ 2) ∧
      ∀ l : Fin 6, ∃ s ∈ B, l < 3 ↔ ¬s < 3 := by
  obtain ⟨j, hij, hj⟩ : ∃ j : Fin 6, (i < 3 ↔ ¬j < 3) ∧ (A.Nonempty → j ∈ A) := by
    by_cases h : A.Nonempty
    · obtain ⟨j, hj, hij⟩ := hA h i
      exact ⟨j, hij, fun _ => hj⟩
    by_cases h' : i < 3
    · exact ⟨3, by omega, fun h₀ => (h h₀).elim⟩
    · exact ⟨0, by omega, fun h₀ => (h h₀).elim⟩
  refine ⟨j, insert i (insert j A), hij, ?_, by simp, by simp, ?_, ?_, ?_⟩
  · exact (Finset.subset_insert j A).trans (Finset.subset_insert i _)
  · intro ha
    rw [Finset.insert_eq_of_mem (hj ha)]
    apply Finset.card_insert_le
  · intro ha
    rw [Finset.not_nonempty_iff_eq_empty.mp ha]
    exact (Finset.card_insert_le _ _).trans (by simp)
  · intro l
    by_cases hl : l < 3 ↔ ¬i < 3
    · exact ⟨i, by simp, hl⟩
    · exact ⟨j, by simp, by omega⟩

/-- The local choice obstruction at the opposite face centres in Section 3.3 of
arXiv:2508.19362. A cover of a neighbourhood of zero in the hyperplane of balanced
costs, on each member of which some minimizer can be chosen locally constantly,
requires at least five members. -/
theorem five_le_of_balanced_choices {m : ℕ}
    (U : Set (Fin 6 → ℝ)) (hU : IsOpen U) (h0 : 0 ∈ U)
    (E : Fin m → Set (Fin 6 → ℝ))
    (hE : ∀ x ∈ U, x 0 + x 1 + x 2 = x 3 + x 4 + x 5 → ∃ j, x ∈ E j)
    (hmin : ∀ x ∈ U, x 0 + x 1 + x 2 = x 3 + x 4 + x 5 → ∀ j, x ∈ E j →
      ∃ (i : Fin 6) (W : Set (Fin 6 → ℝ)), IsOpen W ∧ x ∈ W ∧
        ∀ y ∈ W, y ∈ U → y 0 + y 1 + y 2 = y 3 + y 4 + y 5 → y ∈ E j → ∀ k, y i ≤ y k) :
    5 ≤ m := by
  classical
  suffices hstep : ∀ k < 5, ∃ (S : Finset (Fin m)) (A : Finset (Fin 6))
      (V : Set (Fin 6 → ℝ)) (x : Fin 6 → ℝ),
      S.card = k ∧ A.card ≤ k + 1 ∧
      (A.Nonempty → ∀ i : Fin 6, ∃ j ∈ A, i < 3 ↔ ¬j < 3) ∧ IsOpen V ∧ V ⊆ U ∧ x ∈ V ∧
      x 0 + x 1 + x 2 = x 3 + x 4 + x 5 ∧
      (∀ j ∈ S, ∀ y ∈ V, y 0 + y 1 + y 2 = y 3 + y 4 + y 5 → y ∉ E j) ∧
      (∀ i, 0 ≤ x i) ∧ (∀ i ∉ A, x i = 0) by
    obtain ⟨S, _, V, x, hS, _, _, _, hVU, hx, heq, hSV, _⟩ := hstep 4 (by decide)
    obtain ⟨j, hj⟩ := hE x (hVU hx) heq
    have hjS : j ∉ S := fun h => hSV j h x hx heq hj
    have hc : (insert j S).card ≤ m := by simpa using Finset.card_le_univ (insert j S)
    rwa [Finset.card_insert_of_notMem hjS, hS] at hc
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨∅, ∅, U, 0, rfl, by simp, by simp, hU, Subset.rfl, h0, rfl,
      by simp, by simp, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨S, A, V, x, hS, hA, hpar, hV, hVU, hx, heq, hSV, hpos, hzero⟩ := ih (by omega)
    obtain ⟨j, hj⟩ := hE x (hVU hx) heq
    have hjS : j ∉ S := fun h => hSV j h x hx heq hj
    obtain ⟨i, W, hW, hxW, hi⟩ := hmin x (hVU hx) heq j hj
    obtain ⟨s, B, his, hAB, hiB, hsB, hB₁, hB₂, hparB⟩ := exists_partner hpar i
    have hB : B.card ≤ k + 1 + 1 := by
      by_cases ha : A.Nonempty
      · exact (hB₁ ha).trans (by omega)
      · exact (hB₂ ha).trans (by omega)
    obtain ⟨l, hl⟩ : ∃ l, l ∉ B := by
      by_contra! hn
      have hc : 6 ≤ B.card := by simpa using Finset.card_le_card (show Finset.univ ⊆ B from
        fun a _ => hn a)
      omega
    obtain ⟨t, ht, hxt⟩ := exists_bump_mem (hV.inter hW) ⟨hx, hxW⟩ i s
    have hz (r : Fin 6) (hr : r ∉ B) : bump x i s t r = 0 := by
      have hri : r ≠ i := by rintro rfl; contradiction
      have hrs : r ≠ s := by rintro rfl; contradiction
      simp [bump, hri, hrs, hzero r (fun h => hr (hAB h))]
    let V' := V ∩ W ∩ {z : Fin 6 → ℝ | z l < z i}
    refine ⟨insert j S, B, V', bump x i s t, by simp [hjS, hS], hB, fun _ => hparB,
      (hV.inter hW).inter (isOpen_lt (continuous_apply _) (continuous_apply _)),
      fun _ hy => hVU hy.1.1, ⟨hxt, ?_⟩, bump_balance heq his t, ?_, ?_, hz⟩
    · change bump x i s t l < bump x i s t i
      rw [hz l hl]
      simpa [bump] using add_pos_of_nonneg_of_pos (hpos i) ht
    · intro j' hj' y hy hybal
      rcases Finset.mem_insert.mp hj' with rfl | hj'
      · exact fun hyj => (not_lt_of_ge (hi y hy.1.2 (hVU hy.1.1) hybal hyj l)) hy.2
      · exact hSV j' hj' y hy.1.1 hybal
    · intro r
      apply add_nonneg (hpos r)
      split <;> linarith

end GeodesicComplexity.Octahedron
