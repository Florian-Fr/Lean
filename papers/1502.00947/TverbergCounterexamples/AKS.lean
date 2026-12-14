module

public import AdmissiblePrescribable.If.ToHocolim
public import TverbergCounterexamples.Counterexample
public import TopComb.MW.Main.LMLFinal

@[expose] public section

/-!
# Stronger counterexamples to the topological Tverberg conjecture (Avvakumov–Karasev–Skopenkov)

[AKS] S. Avvakumov, R. Karasev, A. Skopenkov, *Stronger counterexamples to the topological
Tverberg conjecture*, arXiv:1908.08731 (numbering of the arXiv source).

* **[AKS, Thm 1.4]** (`TverbergCounterexamples.aks_almost_embedding`): if `r` is not a prime power, every
  `k`-complex is almost `r`-embeddable in `ℝ^{k + ⌈(k+3)/r⌉}`.
* **[AKS, Thm 1.1]** (`TverbergCounterexamples.aks_stronger_counterexample`): if `r` is not a prime power and
  `N = (d+1)r − r⌈(d+2)/(r+1)⌉ − 2`, there is an almost `r`-embedding `Δ_N → ℝ^d`. For `d` large
  compared with `r` this beats the classical counterexamples `Δ_{(d+1)(r−1)} → ℝ^d`; for example
  `Δ₂₈₀ → ℝ⁵⁴` for `r = 6` (`TverbergCounterexamples.aks_six_fiftyfour`).

## Route [AKS, §2]

Both rest on one statement (`TverbergCounterexamples.exists_noCoincidence_of_range`): if `r` is not a prime power
and `(r+1)k + 3 ≤ rD`, every finite complex has a map to `ℝ^D` mapping no `r` pairwise disjoint
faces of dimension `≤ k` to a common point.
* For `k ≥ 2` it is the deleted-product criterion in the `r`-metastable range (Mabillard–Wagner,
  Skopenkov; 2612.02152's `theorem_4_3` from `MWInput`), applied to the `𝔖_r`-map
  `Π → S(W_r^{⊕D})` that exists for every `r` that is not a prime power
  ([AKS, Thm 2.2] = `AKSStatement`, proved in 2612.02152; `exists_srMap_PiK_SW`).
* For `k ≤ 1` it is general position (`exists_noCoincidence_of_sum_lt`).

Thm 1.4 is the case `D = k + ⌈(k+3)/r⌉`. Thm 1.1 is the case `D = d − 1`,
`k = d − 1 − ⌈(d+2)/(r+1)⌉`, followed by the constraint lemma (`TopComb.constraint_lemma'`;
[AKS, Lemma 2.1]), since `N = (k+2)r − 2`.

## Hypotheses

`MWInput r D` is obtained from `MWPosInput r D` (Skopenkov's theorem for `w > 0`, proved by the
library: `TopComb.mwPosInput`, `TopComb/MW/Main/LMLFinal.lean`) and `Codim2Inputs r D`
(`mwInput_of_codim2Inputs`). C1 at `D` enters explicitly (`…_of_inputs`, `Codim2Inputs r D`) or
through the class `[TverbergCounterexamples.CodimTwoPL D]`, which has an instance for every `D`
(`codimTwoPL`). So the results here are unconditional.

The positive-dimensional case is essential: every instance in which `N(d, r) > (d+1)(r−1)` has
`w = rk − (r−1)(d−1) > 0` (checked numerically for all `r < 60` that are not prime powers and
`d < 600`). So Thm 1.1 genuinely needs `MWPosInput`, not only the `w = 0` theory of 2612.02152.
-/

noncomputable section

open Finset TopComb AdmissiblePrescribable

namespace TverbergCounterexamples
open TopComb AdmissiblePrescribable.MWPos

variable {r : ℕ}

/-- **Almost embeddings in the metastable range** [AKS, proof of Thm 1.4], from
`Codim2Inputs r D` (and `TopComb.mwPosInput r D`): if `r` is not a prime power and `(r+1)k + 3 ≤ rD`, every complex `K` has
a map `|K| → ℝ^D` mapping no `r` pairwise disjoint faces of dimension `≤ k` to a common point. -/
theorem exists_noCoincidence_of_range_of_inputs {D k N : ℕ}
    (h : Results.Codim2Inputs r D) (hr : 2 ≤ r) (hnpp : ¬ IsPrimePow r)
    (hrange : (r + 1) * k + 3 ≤ r * D) (K : Cx N) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin D → ℝ, ContinuousOn f K.space ∧
      NoCoincidence K (fun _ : Fin r => k) f := by
  have h6 := six_le_of_not_isPrimePow hr hnpp
  rcases Nat.lt_or_ge k 2 with hk | hk
  · -- general position
    refine Results.exists_noCoincidence_of_sum_lt (TopComb.exists_isGP_isStrongGP_approx r D) hr
      (fun _ => ?_) ?_ K
    · nlinarith
    · simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      interval_cases k
      · have : 1 ≤ D := by nlinarith
        have : 1 ≤ r - 1 := by omega
        simpa using Nat.mul_pos (by omega : 0 < r - 1) (by omega : 0 < D)
      · have hD : 2 ≤ D := by nlinarith
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        nlinarith
  · -- the deleted-product criterion in the metastable range
    have hD : 3 ≤ D := by nlinarith
    exact (Results.theorem_4_3 (Results.mwInput_of_codim2Inputs h (TopComb.mwPosInput r D)) hr (by omega)
      (dd := fun _ => k) (fun _ => ⟨hk, hrange⟩) K).1
      (Results.exists_srMap_PiK_SW hr hD (Or.inr hnpp)
        (AKS.exists_srMap_offDiag_of_not_isPrimePow r) K)

/-- **Almost embeddings in the metastable range**: as
`TverbergCounterexamples.exists_noCoincidence_of_range_of_inputs`, with C1 at `D` from the class
`CodimTwoPL D`. -/
theorem exists_noCoincidence_of_range {D k N : ℕ} [CodimTwoPL D]
    (hr : 2 ≤ r) (hnpp : ¬ IsPrimePow r) (hrange : (r + 1) * k + 3 ≤ r * D) (K : Cx N) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin D → ℝ, ContinuousOn f K.space ∧
      NoCoincidence K (fun _ : Fin r => k) f :=
  exists_noCoincidence_of_range_of_inputs (CodimTwoPL.codim2Inputs D r) hr hnpp hrange K

/-- `⌈(k+3)/r⌉`, written `(k + 2 + r) / r`, satisfies `r ⌈(k+3)/r⌉ ≥ k + 3`. -/
theorem le_mul_ceil_div {k : ℕ} (hr : 1 ≤ r) : k + 3 ≤ r * ((k + 2 + r) / r) := by
  have h1 := Nat.div_add_mod (k + 2 + r) r
  have h2 := Nat.mod_lt (k + 2 + r) (show 0 < r by omega)
  linarith

/-- **[AKS, Thm 1.4]**, from `Codim2Inputs r D` with
`D = k + ⌈(k+3)/r⌉`: if `r` is not a prime power, every complex `K` has a map `|K| → ℝ^D` mapping
no `r` pairwise disjoint faces of dimension `≤ k` to a common point; for a `k`-complex, an almost
`r`-embedding. -/
theorem aks_almost_embedding_of_inputs {k N : ℕ}
    (h : Results.Codim2Inputs r (k + (k + 2 + r) / r)) (hr : 2 ≤ r) (hnpp : ¬ IsPrimePow r)
    (K : Cx N) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin (k + (k + 2 + r) / r) → ℝ, ContinuousOn f K.space ∧
      NoCoincidence K (fun _ : Fin r => k) f := by
  refine exists_noCoincidence_of_range_of_inputs h hr hnpp ?_ K
  have := le_mul_ceil_div (k := k) (r := r) (by omega)
  rw [mul_add]
  linarith

/-- **[AKS, Thm 1.4]**: if `r` is not a prime power, every `k`-complex is almost `r`-embeddable in
`ℝ^{k + ⌈(k+3)/r⌉}`. -/
theorem aks_almost_embedding {k N : ℕ} [CodimTwoPL (k + (k + 2 + r) / r)]
    (hr : 2 ≤ r) (hnpp : ¬ IsPrimePow r) (K : Cx N) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin (k + (k + 2 + r) / r) → ℝ, ContinuousOn f K.space ∧
      NoCoincidence K (fun _ : Fin r => k) f :=
  aks_almost_embedding_of_inputs (CodimTwoPL.codim2Inputs _ r) hr hnpp K

/-- If `Δ_N` has fewer than `r` vertices, every continuous map on it is an almost
`r`-embedding: there are no `r` pairwise disjoint nonempty faces. -/
theorem isAlmostEmb_of_lt {N d : ℕ} (hN : N + 1 < r) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Simplex N)) : IsAlmostEmb r f := by
  refine ⟨hf, fun σ hne hdisj _ => ?_⟩
  have h1 : ∑ i, #(σ i) ≤ N + 1 := by
    rw [← card_biUnion (fun i _ j _ hij => hdisj i j hij)]
    exact (card_le_univ _).trans (by simp)
  have h2 : ∑ _i : Fin r, 1 ≤ ∑ i, #(σ i) := sum_le_sum fun i _ => (hne i).card_pos
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
  omega

/-- **[AKS, Thm 1.1]**, from `Codim2Inputs r (d−1)`: if `r` is not a
prime power and `N = (d+1)r − r⌈(d+2)/(r+1)⌉ − 2` (with `⌈(d+2)/(r+1)⌉ = (d+2+r)/(r+1)`), there is
an almost `r`-embedding `Δ_N → ℝ^d`. -/
theorem aks_stronger_counterexample_of_inputs {d : ℕ}
    (h : Results.Codim2Inputs r (d - 1)) (hr : 2 ≤ r) (hnpp : ¬ IsPrimePow r) :
    ∃ f : (Fin ((d + 1) * r - r * ((d + 2 + r) / (r + 1)) - 2 + 1) → ℝ) → Fin d → ℝ,
      IsAlmostEmb r f := by
  have h6 := six_le_of_not_isPrimePow hr hnpp
  -- `c = ⌈(d+2)/(r+1)⌉`
  have h1 := Nat.div_add_mod (d + 2 + r) (r + 1)
  have h2 := Nat.mod_lt (d + 2 + r) (show 0 < r + 1 by omega)
  generalize (d + 2 + r) / (r + 1) = c at h1 h2 ⊢
  generalize (d + 2 + r) % (r + 1) = m at h1 h2
  rcases Nat.lt_or_ge d 2 with hd | hd
  · -- `d ≤ 1`: `Δ_N` has fewer than `r` vertices
    have hc : 1 ≤ c := by
      by_contra hc0
      push Not at hc0
      interval_cases c
      omega
    refine ⟨fun _ => 0, isAlmostEmb_of_lt ?_ continuousOn_const⟩
    have : (d + 1) * r ≤ 2 * r := Nat.mul_le_mul_right r (by omega)
    have : r ≤ r * c := Nat.le_mul_of_pos_right r hc
    omega
  · -- `d ≥ 2`: write `d = k + c + 1`
    have hcd : c + 1 ≤ d := by
      by_contra hcd
      push Not at hcd
      nlinarith
    obtain ⟨k, rfl⟩ : ∃ k, d = k + c + 1 := ⟨d - c - 1, by omega⟩
    obtain ⟨f, hf, hno⟩ := exists_noCoincidence_of_range_of_inputs (k := k)
      (by simpa using h) hr hnpp (by nlinarith) (Cx.full ((k + 2) * r - 2))
    rw [TopComb.Cx.full_space] at hf
    have hnot : ¬ TopPrescribableAt r (k + c) ((k + 2) * r - 2) (fun _ => k) := fun hp => by
      obtain ⟨σ, hσ, hm⟩ := hp f hf
      exact hno σ hσ (fun i => (hσ.1 i).1) hm
    refine exists_isAlmostEmb_of_eq ?_ (constraint_lemma' (by omega) rfl hnot)
    rw [show (k + c + 1 + 1) * r = (k + 2) * r + r * c by ring, Nat.add_sub_cancel]

/-- **[AKS, Thm 1.1]**: if `r` is not a prime power and `N = (d+1)r − r⌈(d+2)/(r+1)⌉ − 2`, there
is an almost `r`-embedding `Δ_N → ℝ^d`. -/
theorem aks_stronger_counterexample {d : ℕ} [CodimTwoPL (d - 1)]
    (hr : 2 ≤ r) (hnpp : ¬ IsPrimePow r) :
    ∃ f : (Fin ((d + 1) * r - r * ((d + 2 + r) / (r + 1)) - 2 + 1) → ℝ) → Fin d → ℝ,
      IsAlmostEmb r f :=
  aks_stronger_counterexample_of_inputs (CodimTwoPL.codim2Inputs _ r) hr hnpp

set_option linter.concreteInstances false in
/-- **An almost `6`-embedding `Δ₂₈₀ → ℝ⁵⁴`** [AKS, Remark 1.2 (c)]; the classical counterexamples
give `Δ₂₇₅ → ℝ⁵⁴` at most.
See `TverbergCounterexamples.exists_isAlmostEmb_six_thirteen` for the local instance assumption. -/
theorem aks_six_fiftyfour [CodimTwoPL 53] :
    ∃ f : (Fin 281 → ℝ) → Fin 54 → ℝ, IsAlmostEmb 6 f :=
  aks_stronger_counterexample (d := 54) (by norm_num) not_isPrimePow_six

/-- An almost `r`-embedding of `Δ_N` restricts to one of `Δ_M` for `M ≤ N` (precompose with the
inclusion of the face spanned by the first `M + 1` vertices, `pad`). -/
theorem exists_isAlmostEmb_of_le {M N d : ℕ} (hMN : M ≤ N)
    (h : ∃ F : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsAlmostEmb r F) :
    ∃ G : (Fin (M + 1) → ℝ) → Fin d → ℝ, IsAlmostEmb r G := by
  open ToHocolim in
  obtain ⟨F, hF, hno⟩ := h
  have hmaps : Set.MapsTo (pad (M := M) N) (Simplex M) (Simplex N) := fun x hx =>
    ⟨pad_nonneg hx.1, by rw [sum_pad hMN, hx.2]⟩
  refine ⟨F ∘ pad N, hF.comp continuous_pad.continuousOn hmaps, fun σ hne hdisj ⟨y, hy⟩ => ?_⟩
  refine hno (fun i => (σ i).map (Fin.castLEEmb (by omega))) (fun i => (hne i).map)
    (fun i j hij => (disjoint_map _).2 (hdisj i j hij)) ⟨y, fun i => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hy i
  exact ⟨pad N x, ⟨hmaps hx.1, by rw [supp_pad hMN]; exact map_subset_map.2 hx.2⟩, rfl⟩

/-- **[AKS, Cor 1.3 (a)]**: if `r` is not a prime power, `q ≥ r + 2` and `d = (r+1)q − 1`, there
is an almost `r`-embedding `Δ_{(d+1)(r−1)} → ℝ^{d−1}`: a counterexample to the topological
Tverberg conjecture one dimension lower than the classical ones. -/
theorem aks_cor_a {q : ℕ} [CodimTwoPL ((r + 1) * q - 3)]
    (hr : 2 ≤ r) (hnpp : ¬ IsPrimePow r) (hq : r + 2 ≤ q) :
    ∃ f : (Fin (((r + 1) * q - 1 + 1) * (r - 1) + 1) → ℝ) → Fin ((r + 1) * q - 1 - 1) → ℝ,
      IsAlmostEmb r f := by
  have h6 := six_le_of_not_isPrimePow hr hnpp
  have hd : (r + 1) * q - 1 - 1 - 1 = (r + 1) * q - 3 := by omega
  have : CodimTwoPL ((r + 1) * q - 1 - 1 - 1) := hd ▸ inferInstance
  obtain ⟨f, hf⟩ := aks_stronger_counterexample (d := (r + 1) * q - 1 - 1) (r := r) hr hnpp
  refine exists_isAlmostEmb_of_le ?_ ⟨f, hf⟩
  have hc : ((r + 1) * q - 1 - 1 + 2 + r) / (r + 1) = q := by
    rw [show (r + 1) * q - 1 - 1 + 2 + r = r + (r + 1) * q by
      have : 2 ≤ (r + 1) * q := by nlinarith
      omega]
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  rw [hc]
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [show r' + 1 + 1 = r' + 2 by ring]
  have e1 : (r' + 2) * (q' + 1) - 1 + 1 = (r' + 2) * (q' + 1) := by
    have : 1 ≤ (r' + 2) * (q' + 1) := by nlinarith
    omega
  have e2 : (r' + 2) * (q' + 1) - 1 - 1 + 1 = (r' + 2) * (q' + 1) - 1 := by
    have : 2 ≤ (r' + 2) * (q' + 1) := by nlinarith
    omega
  rw [e1, e2, Nat.add_sub_cancel]
  -- `(r+1) q (r−1) ≤ ((r+1)q − 1) r − r q − 2`, i.e. `q ≥ r + 2`
  have : (r' + 2) * (q' + 1) * r' + (r' + 1) * (q' + 1) + 2 ≤
      ((r' + 2) * (q' + 1) - 1) * (r' + 1) := by
    have h3 : ((r' + 2) * (q' + 1) - 1) * (r' + 1) = (r' + 2) * (q' + 1) * (r' + 1) - (r' + 1) := by
      rw [Nat.sub_mul, one_mul]
    rw [h3]
    have : (r' + 2) * (q' + 1) * r' + (r' + 1) * (q' + 1) + 2 + (r' + 1) ≤
        (r' + 2) * (q' + 1) * (r' + 1) := by nlinarith
    omega
  omega

/-- **[AKS, Cor 1.3 (b)]**: if `r` is not a prime power and `d ≥ (s+2)r²`, there is an almost
`r`-embedding `Δ_{(d+1)(r−1)} → ℝ^{d−s}`: counterexamples to the topological Tverberg conjecture
in arbitrarily low codimension. -/
theorem aks_cor_b {d s : ℕ} [CodimTwoPL (d - s - 1)]
    (hr : 2 ≤ r) (hnpp : ¬ IsPrimePow r) (hd : (s + 2) * r ^ 2 ≤ d) :
    ∃ f : (Fin ((d + 1) * (r - 1) + 1) → ℝ) → Fin (d - s) → ℝ, IsAlmostEmb r f := by
  have h6 := six_le_of_not_isPrimePow hr hnpp
  obtain ⟨f, hf⟩ := aks_stronger_counterexample (d := d - s) (r := r) hr hnpp
  refine exists_isAlmostEmb_of_le ?_ ⟨f, hf⟩
  have hc := Nat.div_mul_le_self (d - s + 2 + r) (r + 1)
  generalize (d - s + 2 + r) / (r + 1) = c at hc ⊢
  have hr2 : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hsd : s ≤ d := le_trans (by nlinarith) hd
  obtain ⟨e, rfl⟩ : ∃ e, d = e + s := ⟨d - s, by omega⟩
  rw [Nat.add_sub_cancel] at hc ⊢
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  -- `(e+s+1) r' + (r'+1) c + 2 ≤ (e+1)(r'+1)`
  have key : (e + s + 1) * r' + (r' + 1) * c + 2 ≤ (e + 1) * (r' + 1) := by
    nlinarith [Nat.mul_le_mul_left (r' + 1) hc]
  have : (e + 1) * (r' + 1) - (r' + 1) * c - 2 + ((r' + 1) * c + 2) = (e + 1) * (r' + 1) := by
    omega
  omega

end TverbergCounterexamples
