module

public import IntersectionPatterns.Obstructions
public import TopComb.Kneser.Sarkaria
public import TopComb.Tverberg.Number

/-!
# Equivariant chromatic bounds

Corollary 4.15 of arXiv:1607.01003 combines the deleted-product criterion of Theorem 4.14
with the generalized Sarkaria theorem. The conclusion holds for every multiplicity `r ≥ 2`;
the ambient dimension is bounded below by the corresponding topological Tverberg number.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace IntersectionPatterns

variable {r d k m N : ℕ}

/-- The non-colorability form of Corollary 4.15 of arXiv:1607.01003. -/
theorem corollary_4_15_not_colorable (hr : 2 ≤ r)
    (hN : tverbergNumber r (d + k) ≤ N) (K : Cx N)
    (hK : ∀ σ ∈ K.faces, #σ ≤ m + 1) (hm : (r + 1) * m + 3 ≤ r * d)
    (hg : ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (TverbergCounterexamples.deletedProduct K) (SW r d) g) :
    ¬ KGColorable r k K (Cx.full N) := by
  have hd : 1 ≤ d := by
    by_contra h
    have hd0 : d = 0 := by omega
    simp [hd0] at hm
  intro hc
  obtain ⟨f, hf, hno⟩ := theorem_4_14 hr hd K hK hm hg
  have hL : TverbergCx r (d + k) (Cx.full N) :=
    tverbergCx_full_iff.mpr (tverbergNumber_le_iff.mp hN)
  obtain ⟨σ, hσ, hdisj, hmeet⟩ :=
    exists_tverberg_of_kgColorable K.faces_subset_full hL hc f hf
  exact hno σ hσ hdisj hmeet

/-- Corollary 4.15 of arXiv:1607.01003, in its chromatic-number form. -/
theorem corollary_4_15 (hr : 2 ≤ r)
    (hN : tverbergNumber r (d + k) ≤ N) (K : Cx N)
    (hK : ∀ σ ∈ K.faces, #σ ≤ m + 1) (hm : (r + 1) * m + 3 ≤ r * d)
    (hg : ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (TverbergCounterexamples.deletedProduct K) (SW r d) g) :
    k + 1 ≤ familyChromatic r (K.minNonfaces (Cx.full N)) := by
  apply Nat.succ_le_of_lt
  apply (lt_familyChromatic_iff hr (Cx.empty_not_mem_minNonfaces K (Cx.full N))).mpr
  exact corollary_4_15_not_colorable hr hN K hK hm hg

end IntersectionPatterns
