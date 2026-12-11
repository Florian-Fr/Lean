module

public import TopComb.ColoredTverberg.Reduction

@[expose] public section

/-!
# Removing one part after adding a singleton color

BMZ Corollary 2.3 is obtained by adding one vertex of a fresh color, applying the optimal
colored theorem, and retaining all but one part. A continuous extension of the original map
is evaluated on the old coordinates. On every retained part the new coordinate is zero, so
the restricted coincidence points lie in the original simplex.
-/

noncomputable section

open Finset

namespace TopComb

/-- The successor-prime corollary, parametrized only by the standard BMZ core. -/
theorem colored_tverberg_of_succ_prime_of_core {r d N : ℕ}
    (hr : 2 ≤ r) (hcore : ∀ D, 1 ≤ D → BMZCore r D)
    (hN : N + 1 = (r - 1) * (d + 1))
    {ι : Type*} [DecidableEq ι] (col : Fin (N + 1) → ι)
    (hcol : ∀ c, (univ.filter fun v => col v = c).card ≤ r - 1)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Cx.rainbow col).space) :
    ∃ σ : Fin (r - 1) → Finset (Fin (N + 1)),
      (∀ i, σ i ∈ (Cx.rainbow col).faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ := by
  classical
  cases r with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel] at hN hcol ⊢
    obtain ⟨F, hF, hFf⟩ := exists_continuous_extension (Cx.isClosed_space _) hf
    let col' : Fin (N + 2) → Option ι := Fin.cases none (fun v => some (col v))
    have hcol' (c : Option ι) : (univ.filter fun v => col' v = c).card ≤ m + 1 - 1 := by
      cases c with
      | none =>
        have he : (univ.filter fun v => col' v = none) = {0} := by
          ext v
          induction v using Fin.cases with
          | zero => simp [col']
          | succ v => simp [col']
        rw [he, card_singleton]
        omega
      | some c =>
        have he : (univ.filter fun v => col' v = some c) =
            (univ.filter fun v => col v = c).map (Fin.succEmb (N + 1)) := by
          ext v
          induction v using Fin.cases with
          | zero => simp [col']
          | succ v => simp [col']
        rw [he, card_map]
        simpa using hcol c
    let q : (Fin (N + 2) → ℝ) → Fin d → ℝ := fun x => F (fun v => x v.succ)
    have hq : Continuous q := hF.comp (continuous_pi fun v => continuous_apply v.succ)
    obtain ⟨σ, hσ, hdisj, hmeet⟩ := optimal_colored_tverberg_of_core hr hcore
      (by simpa using hN.ge) col' hcol' q hq.continuousOn
    obtain ⟨x, hx, heq⟩ := hmeet.exists_points
    obtain ⟨a, ha⟩ : ∃ a : Fin (m + 1), ∀ i, i ≠ a → (0 : Fin (N + 2)) ∉ σ i := by
      by_cases hnew : ∃ a : Fin (m + 1), (0 : Fin (N + 2)) ∈ σ a
      · obtain ⟨a, ha⟩ := hnew
        exact ⟨a, fun i hia hi => disjoint_left.mp (hdisj i a hia) hi ha⟩
      · exact ⟨0, fun i _ hi => hnew ⟨i, hi⟩⟩
    have hzero (i : Fin m) : x (a.succAbove i) 0 = 0 := by
      by_contra hn
      exact ha (a.succAbove i) (Fin.succAbove_ne a i)
        ((hx (a.succAbove i)).2 (mem_supp.mpr hn))
    let z : Fin m → Fin (N + 1) → ℝ := fun i v => x (a.succAbove i) v.succ
    have hz (i : Fin m) : z i ∈ Simplex N := by
      refine ⟨fun v => (hx (a.succAbove i)).1.1 v.succ, ?_⟩
      have hs := (hx (a.succAbove i)).1.2
      rw [Fin.sum_univ_succ, hzero i, zero_add] at hs
      exact hs
    have hs (i : Fin m) {v : Fin (N + 1)} (hv : v ∈ supp (z i)) :
        v.succ ∈ σ (a.succAbove i) := by
      have h0 := mem_supp.mp hv
      exact (hx (a.succAbove i)).2 (mem_supp.mpr h0)
    have hrain (i : Fin m) : supp (z i) ∈ (Cx.rainbow col).faces := by
      refine ⟨supp_nonempty_of_mem_Simplex (hz i), ?_⟩
      intro v hv w hw hvw
      apply Fin.succ_injective (N + 1)
      apply (hσ (a.succAbove i)).2 (hs i hv) (hs i hw)
      change some (col v) = some (col w)
      exact congrArg some hvw
    refine ⟨fun i => supp (z i), hrain, ?_, ?_⟩
    · intro i j hij
      apply disjoint_left.mpr
      intro v hvi hvj
      exact disjoint_left.mp
        (hdisj (a.succAbove i) (a.succAbove j) (Fin.succAbove_right_injective.ne hij))
        (hs i hvi) (hs j hvj)
    · apply ImagesMeet.of_points (by omega : 0 < m) (fun i => mem_face_supp (hz i))
      intro i j
      have hFi := hFf ((Cx.rainbow col).face_subset_space (hrain i) (mem_face_supp (hz i)))
      have hFj := hFf ((Cx.rainbow col).face_subset_space (hrain j) (mem_face_supp (hz j)))
      rw [← hFi, ← hFj]
      exact heq (a.succAbove i) (a.succAbove j)

end TopComb
