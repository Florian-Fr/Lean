module

public import TopComb.Tverberg.Constraints.Method

@[expose] public section

/-!
# Sharp dimension bounds from unavoidable subcomplexes

The dimension estimates of Section 6 of Blagojević–Frick–Ziegler,
*Tverberg plus constraints*. The uniform theorem uses the smallest allowed
simplex and then extends along a face inclusion. The nonuniform theorem
forces every largest face into a prescribed smaller vertex set.
-/

noncomputable section

open Finset

namespace TopComb

variable {r d N k s : ℕ}

/-- The sharp generalized van Kampen–Flores bound, without a divisibility
assumption on the target dimension. -/
theorem topPrescribableAt_dimension_bound (hpp : IsPrimePow r)
    (hk : (r - 1) * d ≤ r * k) (hN : (r - 1) * (d + 2) ≤ N) :
    TopPrescribableAt r d N (fun _ => k) := by
  classical
  have hr := hpp.two_le
  refine TopPrescribableAt.mono (M := (r - 1) * (d + 2)) ?_ hN
  intro f hf
  have hcard : (univ : Finset (Fin ((r - 1) * (d + 2) + 1))).card <
      (k + 1 + 1) * r := by
    simp only [card_univ, Fintype.card_fin]
    have hsub : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
    nlinarith
  obtain ⟨σ, hσ, hK⟩ := exists_tvPartition_mem_unavoidable_one hpp le_rfl f hf
    (cxAtMost univ (k + 1)) (tvUnavoidable_cxAtMost univ (k + 1) hcard f)
  refine ⟨σ, ⟨fun i => ⟨hσ.1 i, ?_⟩, hσ.2.1⟩, hσ.2.2⟩
  simpa [cxAtMost] using (hK i).2

/-- A collection of disjoint faces contained in `S` occupies at most `|S|`
vertices in total. -/
theorem sum_card_le_of_disjoint_subset {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (σ : ι → Finset α) (S : Finset α)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (σ i) (σ j))
    (hsub : ∀ i ∈ I, σ i ⊆ S) : ∑ i ∈ I, (σ i).card ≤ S.card := by
  rw [← card_biUnion hdisj]
  apply card_le_card
  intro v hv
  obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
  exact hsub i hi hvi

/-- A nonuniform form of the dimension theorem: at most the specified
total number of vertices can occur in the faces of largest dimension. -/
theorem exists_tvPartition_nonuniform (hpp : IsPrimePow r)
    (hN : (r - 1) * (d + 2) ≤ N) (hs : s < r)
    (hbound : N + 1 < r * (k + 1) + s)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ ∧
      (∀ i, (σ i).card ≤ k + 1) ∧
      (univ.filter fun i => (σ i).card = k + 1).card * (k + 1) ≤ N - (r - s) + 1 := by
  classical
  have hr := hpp.two_le
  have hrN : r ≤ N := by
    have hsub : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
    nlinarith
  obtain ⟨R, _, hR⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin (N + 1)))) (n := r - s) (by simp; omega)
  let S : Finset (Fin (N + 1)) := univ \ R
  have hS : S.card = N - (r - s) + 1 := by
    simp only [S, card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR]
    omega
  have hSc : (univ \ S).card ≤ r - s := by
    have : univ \ S = R := by ext v; simp [S]
    rw [this, hR]
  obtain ⟨σ, hσ, hK⟩ := exists_tvPartition_mem_unavoidable_one hpp hN f hf
    (cxNonuniform S k) (tvUnavoidable_cxNonuniform S k s (Nat.le_of_lt hs) hSc hbound f)
  have hdim (i : Fin r) : (σ i).card ≤ k + 1 := by
    rcases (hK i).2 with hi | hi
    · omega
    · exact hi.1
  refine ⟨σ, hσ, hdim, ?_⟩
  let I : Finset (Fin r) := univ.filter fun i => (σ i).card = k + 1
  have hsub : ∀ i ∈ I, σ i ⊆ S := by
    intro i hi
    have hcard := (mem_filter.mp hi).2
    rcases (hK i).2 with hi | hi
    · omega
    · exact hi.2
  calc
    I.card * (k + 1) = ∑ i ∈ I, (σ i).card := by
      exact (sum_const_nat fun i hi => (mem_filter.mp hi).2).symm
    _ ≤ S.card := sum_card_le_of_disjoint_subset I σ S
      (fun i _ j _ hij => hσ.2.1 i j hij) hsub
    _ = N - (r - s) + 1 := hS

/-- Sharpened van Kampen–Flores in every dimension, including odd dimensions:
the two disjoint faces have the two prescribed dimensions exactly. -/
theorem exists_sharp_radon_faces (d : ℕ)
    (f : (Fin (d + 2 + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex (d + 2))) :
    ∃ σ : Fin 2 → Finset (Fin (d + 2 + 1)),
      (σ 0).card = (d + 1) / 2 + 1 ∧ (σ 1).card = d / 2 + 1 ∧
      Disjoint (σ 0) (σ 1) ∧ ImagesMeet f σ := by
  classical
  let dd : Fin 2 → ℕ := ![(d + 1) / 2, d / 2]
  have hp : TopPrescribableAt 2 d (d + 2) dd := by
    intro F hF
    by_cases heven : d % 2 = 0
    · have hk : (2 - 1) * d ≤ 2 * (d / 2) := by omega
      obtain ⟨σ, hσ, hm⟩ := topPrescribableAt_dimension_bound
        Nat.prime_two.isPrimePow hk (by omega) F hF
      refine ⟨σ, ⟨fun i => ⟨(hσ.1 i).1, ?_⟩, hσ.2⟩, hm⟩
      have hdi : d / 2 ≤ dd i := by
        fin_cases i
        · change d / 2 ≤ (d + 1) / 2
          omega
        · exact le_rfl
      exact (hσ.1 i).2.trans (Nat.add_le_add_right hdi 1)
    · have hodd : d % 2 = 1 := by omega
      obtain ⟨σ, hσ, hdim, hcount⟩ := exists_tvPartition_nonuniform
        (r := 2) (k := (d + 1) / 2) (s := 1) Nat.prime_two.isPrimePow
        (by omega) (by omega) (by omega) F hF
      have hsmall : (σ 0).card ≤ d / 2 + 1 ∨ (σ 1).card ≤ d / 2 + 1 := by
        by_contra h
        have h0 : (σ 0).card = (d + 1) / 2 + 1 := by
          have := hdim 0
          omega
        have h1 : (σ 1).card = (d + 1) / 2 + 1 := by
          have := hdim 1
          omega
        have hI : (univ.filter fun i => (σ i).card = (d + 1) / 2 + 1) = univ := by
          apply filter_eq_self.mpr
          intro i _
          fin_cases i
          · exact h0
          · exact h1
        rw [hI, card_univ, Fintype.card_fin] at hcount
        omega
      rcases hsmall with h0 | h1
      · let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
        refine ⟨σ ∘ π, ⟨fun i => ⟨hσ.1 (π i), ?_⟩,
          fun i j hij => hσ.2.1 _ _ (π.injective.ne hij)⟩,
          hσ.2.2.comp_embedding π.toEmbedding⟩
        fin_cases i
        · simpa [π, dd] using hdim 1
        · simpa [π, dd] using h0
      · refine ⟨σ, ⟨fun i => ⟨hσ.1 i, ?_⟩, hσ.2.1⟩, hσ.2.2⟩
        fin_cases i
        · exact hdim 0
        · exact h1
  obtain ⟨σ, ⟨hcard, hdisj⟩, hm⟩ := hp.topPrescribableEqAt (by
    simp only [Fin.sum_univ_two, dd, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega) f hf
  exact ⟨σ, hcard 0, hcard 1, hdisj 0 1 (by decide), hm⟩

end TopComb
