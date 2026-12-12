import TopComb.Kneser.Defect
import IntersectionPatterns.Obstructions

/-!
# Topological defect outside the prime powers

The remarks after Theorems 4.6 and 4.7 of arXiv:1710.09434, using Example 4.11 of
arXiv:1607.01003.
-/

noncomputable section

open TopComb Finset

namespace StableKneser

/-- The remark after Theorem 4.6 of arXiv:1710.09434: for non-prime-power `r ≥ 6`, a
one-colorable family has a topological-defect witness strictly larger than `r - 1`. -/
theorem remark_after_4_6 {r : ℕ} (hr : 6 ≤ r) (hnpp : ¬ IsPrimePow r) :
    ∃ (n : ℕ) (F : Set (Finset (Fin n))),
      ∅ ∉ F ∧ TcdWitness r F r ∧ FamilyColorable r 1 F ∧ (r - 1) * 1 < r := by
  let N := (r - 1) * (r * 2 + 2)
  let K : Cx N := IntersectionPatterns.counterexampleComplex r 2
  let F := K.minNonfaces (Cx.full N)
  obtain ⟨⟨f, hf, hno⟩, hcolor, -⟩ :=
    IntersectionPatterns.example_4_11 hr hnpp (show 2 ≤ 2 by omega)
  have hlift : liftFamily (le_refl (N + 1)) F = F := by
    have he : Fin.castLEEmb (le_refl (N + 1)) = Function.Embedding.refl _ := by
      ext i
      rfl
    simp [liftFamily, he]
  have hcomplex : Cx.ofMissing (liftFamily (le_refl (N + 1)) F) = K := by
    rw [hlift]
    exact Cx.avoid_minNonfaces (Cx.faces_subset_full K)
  refine ⟨N + 1, F, Cx.empty_not_mem_minNonfaces K (Cx.full N), ?_, hcolor, by omega⟩
  refine ⟨N, r * 2, le_rfl, f, ?_, ?_, ?_⟩
  · dsimp [N]
    have hrs : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
    nlinarith
  · simpa only [hcomplex] using hf
  · simpa only [hcomplex] using hno

/-- The universal topological-defect bound in Theorem 4.6 of arXiv:1710.09434 cannot hold
for non-prime-power `r ≥ 6`. -/
theorem remark_after_4_6_not_bound {r : ℕ} (hr : 6 ≤ r) (hnpp : ¬ IsPrimePow r) :
    ¬ ∀ (n w c : ℕ) (F : Set (Finset (Fin n))), ∅ ∉ F → TcdWitness r F w →
      (r - 1) * c < w → ¬ FamilyColorable r c F := by
  intro h
  obtain ⟨n, F, hF, hw, hc, hlt⟩ := remark_after_4_6 hr hnpp
  exact h n r 1 F hF hw hlt hc

/-- The remark after Theorem 4.7 of arXiv:1710.09434: for non-prime-power `r ≥ 6`, the bound of
Theorem 4.7 cannot hold, even for the partition into singletons. -/
theorem remark_after_4_7 {r : ℕ} (hr : 6 ≤ r) (hnpp : ¬ IsPrimePow r) :
    ¬ ∀ (n w c : ℕ) (F : Set (Finset (Fin n))) (col : Fin n → Fin n),
      (∀ a, (univ.filter fun v => col v = a).card ≤ r - 1) → ∅ ∉ F → TcdWitness r F w →
      (r - 1) * c < w → ¬ FamilyColorable r c {σ | σ ∈ F ∧ IsTransversal col σ} := by
  intro h
  obtain ⟨n, F, hF, hw, hc, hlt⟩ := remark_after_4_6 hr hnpp
  refine h n r 1 F id (fun a => ?_) hF hw hlt (hc.mono fun σ hσ => hσ.1)
  simp only [id, Finset.filter_eq', Finset.mem_univ, ite_true, Finset.card_singleton]
  omega

end StableKneser
