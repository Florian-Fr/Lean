module

public import TopComb.Kneser.Product
public import TopComb.Kneser.UniformDefect
public import TopComb.Kneser.AFL

@[expose] public section

/-!
# Product reduction for stable uniform families

The lower bound for `s`-stable `k`-sets at uniformity `q` implies the same bound at
uniformity `p q`. The proof restricts a coloring to subsets in their induced cyclic order
and applies Kříž's product step. This is Lemma 3.5 of arXiv:1710.09434.
-/

noncomputable section

open Finset

namespace TopComb

/-- The sharp numerical lower bound for the `s`-stable `k`-sets at uniformity `r`, for every
ground set. The hypothesis and conclusion of Lemma 3.5 of arXiv:1710.09434 in colorability
form. -/
def StableKneserBound (r s k : ℕ) : Prop :=
  ∀ n c : ℕ, r*k ≤ n → (r-1)*c < n-r*(k-1) →
    ¬ FamilyColorable r c {σ ∈ kSets n k | IsStable s σ}

/-- Kříž's product argument for stable uniform families. The prime-factor reduction of
Lemma 3.5 of arXiv:1710.09434, allowing any multiplier `p ≥ 2`. -/
theorem stableKneserBound_mul {p q s k : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hQ : StableKneserBound q s k) : StableKneserBound (p*q) s k := by
  classical
  intro n c hn hc hcolor
  have hF : ∅ ∉ kSets n k := by
    change (∅ : Finset (Fin n)).card ≠ k
    simp only [card_empty]
    omega
  have hrk : (p*q)*k = (p*q)*(k-1) + p*q := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  obtain ⟨c, hcpos, hc, hcolor⟩ : ∃ c', 1 ≤ c' ∧
      (p*q-1)*c' < n-(p*q)*(k-1) ∧
      FamilyColorable (p*q) c' {σ ∈ kSets n k | IsStable s σ} := by
    by_cases hc0 : c = 0
    · refine ⟨1, le_rfl, ?_, hcolor.mono_colors (by omega)⟩
      have hpq : 1 ≤ p*q := by nlinarith
      simp only [Nat.mul_one]
      omega
    · exact ⟨c, by omega, hc, hcolor⟩
  apply not_familyColorable_mul hp hq hF
    (fun G hG hGc => not_familyColorable_of_colorabilityDefect hp hG hGc) ?_
    (by rwa [colorabilityDefect_kSets (p*q) n hk]) hcolor
  intro E hE hrestricted
  have hrestrict : restrictFamily (kSets n k) E = kSets E.card k := by
    ext σ
    change (σ.map (E.orderEmbOfFin rfl).toEmbedding).card = k ↔ σ.card = k
    rw [card_map]
  have hE' : (q-1)*c < E.card-q*(k-1) := by
    rw [← colorabilityDefect_restrictFamily hF E, hrestrict,
      colorabilityDefect_kSets q E.card hk] at hE
    exact hE
  have hqc : q-1 ≤ (q-1)*c := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (q-1) hcpos
  have hqk : q*k = q*(k-1)+q := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  have hsize : q*k ≤ E.card := by omega
  apply hQ E.card c hsize hE'
  apply (hrestricted.restrict E).mono
  intro σ hσ
  exact ⟨⟨by simpa only [mem_kSets, card_map] using hσ.1,
    hσ.2.map_orderEmbedding (E.orderEmbOfFin rfl)⟩, map_orderEmbOfFin_subset E σ⟩

/-- A chromatic-number equality gives the colorability-form hypothesis of Lemma 3.5
of arXiv:1710.09434. -/
theorem stableKneserBound_of_familyChromatic {r s k : ℕ} (hr : 2 ≤ r)
    (h : ∀ n : ℕ, r*k ≤ n →
      familyChromatic r {σ ∈ kSets n k | IsStable s σ} =
        (n-r*(k-1)+r-2)/(r-1)) : StableKneserBound r s k := by
  intro n c hn hc hcolor
  have hχ := familyChromatic_le hcolor
  rw [h n hn] at hχ
  have hceil := le_mul_ceil_div (a := n-r*(k-1)) (by omega : 0 < r-1)
  have he : n-r*(k-1)+(r-1)-1 = n-r*(k-1)+r-2 := by omega
  rw [he] at hceil
  have hmul := Nat.mul_le_mul_left (r-1) hχ
  omega

/-- The lower-bound predicate and the greedy coloring give the chromatic-number equality
used in Lemma 3.5 of arXiv:1710.09434. -/
theorem StableKneserBound.familyChromatic {r s k : ℕ} (h : StableKneserBound r s k)
    (hr : 2 ≤ r) (hk : 1 ≤ k) {n : ℕ} (hn : r*k ≤ n) :
    familyChromatic r {σ ∈ kSets n k | IsStable s σ} =
      (n-r*(k-1)+r-2)/(r-1) :=
  familyChromatic_eq_of_subset_kSets hr hk hn (fun _ hσ => hσ.1)
    (fun c hc => h n c hn hc)

end TopComb
