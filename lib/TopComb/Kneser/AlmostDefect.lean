module

public import TopComb.Kneser.ColorabilityDefect
public import TopComb.Kneser.ColorfulStable

/-!
# Almost stable families and colorability defect

The affine map onto the stretched moment curve gives a topological-defect witness for the
almost stable members of a family, bounded below by the ordinary defect of the whole family.
This is the geometric part of the proofs of Theorems 3.6, 3.10, 4.2 and 4.3 of arXiv:1710.09434.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

/-- The almost stable family has a topological-defect witness at the ordinary defect of `F`
(the stretched-curve construction in the proofs of Theorems 4.2 and 4.3 of arXiv:1710.09434). -/
theorem tcdWitness_almost_colorabilityDefect {r n : ℕ} (hr : 2 ≤ r)
    {F : Set (Finset (Fin n))} (_hF : ∅ ∉ F) :
    TcdWitness r {σ | σ ∈ F ∧ IsAlmostStable σ} (colorabilityDefect r F) := by
  classical
  set w := colorabilityDefect r F with hw
  set m := n - w with hm
  have hwle : w ≤ n := by simpa [w] using colorabilityDefect_le_card r F
  let d := n
  have hd : d = n := rfl
  set t := (r - 1) * (d + 1) - m with ht
  have hmle : m + 1 ≤ (r - 1) * (d + 1) := by
    have h := Nat.mul_le_mul_right (d + 1) (show 1 ≤ r - 1 by omega)
    simp only [one_mul] at h
    omega
  have htpos : 1 ≤ t := by omega
  set N := n + t - 1 with hN
  have hN1 : N + 1 = n + t := by omega
  have hnN : n ≤ N + 1 := by omega
  let e := Fin.castLEEmb hnN
  refine ⟨N, d, hnN, affMap (stretchedPts d (N + 1)), by omega,
    (continuous_affMap _).continuousOn, ?_⟩
  intro σ hσ hdisj hmeet
  obtain ⟨S, hsub, hS⟩ := exists_isColorfulTuple_of_imagesMeet_affMap_stretched
    (by omega) hdisj hmeet
  have hSd : ∀ i j, i ≠ j → Disjoint (S i) (S j) :=
    fun i j hij => (hdisj i j hij).mono (hsub i) (hsub j)
  have hcard := (isTverbergTuple_of_isColorfulTuple (by omega) hS).2
  let A : Fin r → Finset (Fin n) := fun i => (S i).preimage e e.injective.injOn
  have hAa (i : Fin r) : IsAlmostStable (A i) :=
    (hS.isAlmostStable hr i).preimage_castLE hnN
  have hAd : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    apply disjoint_left.mpr
    intro a ha hb
    exact disjoint_left.mp (hSd i j hij) (mem_preimage.mp ha) (mem_preimage.mp hb)
  have hAF : ∀ i, ∀ τ ∈ F, ¬ τ ⊆ A i := by
    intro i τ hτ hsubτ
    apply (hσ i).2 (τ.map e) ⟨τ, ⟨hτ, (hAa i).mono hsubτ⟩, rfl⟩
    intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
    exact hsub i (mem_preimage.mp (hsubτ ha))
  have hlow : ∑ i, (A i).card ≤ m := by
    simpa [m, w] using sum_card_le_card_sub_colorabilityDefect hAd hAF
  have htotal := sum_card_le_sum_preimage_add hnN hSd
  change (∑ i, (S i).card) ≤ (∑ i, (A i).card) + (N + 1 - n) at htotal
  omega

/-- The ordinary defect bounds the chromatic number of the almost stable members for a prime
power `r` (Theorem 4.3 and the construction of Theorem 4.2 of arXiv:1710.09434). -/
theorem not_familyColorable_almost_of_colorabilityDefect_primePow {r n c : ℕ}
    (hpp : IsPrimePow r) {F : Set (Finset (Fin n))} (hF : ∅ ∉ F)
    (hc : (r - 1) * c < colorabilityDefect r F) :
    ¬ FamilyColorable r c {σ | σ ∈ F ∧ IsAlmostStable σ} :=
  not_familyColorable_of_tcdWitness hpp
    (tcdWitness_almost_colorabilityDefect hpp.two_le hF) hc

end TopComb
