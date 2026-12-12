import TopComb.Kneser.StableProduct

/-!
# The prime-factor reduction for stable Kneser hypergraphs

Lemma 3.5 of arXiv:1710.09434, proved by the product argument for restricted families.
-/

noncomputable section

open TopComb

namespace StableKneser

/-- Lemma 3.5 of arXiv:1710.09434 (Alishahi–Hajiabolhassan). -/
theorem lemma_3_5 {p r s k : ℕ} (hp : p.Prime) (hs : 2 ≤ s) (hsr : s ≤ r) (hk : 1 ≤ k)
    (h : ∀ n : ℕ, r*k ≤ n →
      familyChromatic r {σ ∈ kSets n k | IsStable s σ} =
        (n-r*(k-1)+r-2)/(r-1))
    {n : ℕ} (hn : (p*r)*k ≤ n) :
    familyChromatic (p*r) {σ ∈ kSets n k | IsStable s σ} =
      (n-(p*r)*(k-1)+p*r-2)/(p*r-1) := by
  have hr : 2 ≤ r := hs.trans hsr
  have hbound :=
    stableKneserBound_mul hp.two_le hr hk (stableKneserBound_of_familyChromatic hr h)
  exact hbound.familyChromatic (by nlinarith [hp.two_le]) hk hn

end StableKneser
