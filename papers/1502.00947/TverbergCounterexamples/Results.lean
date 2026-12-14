module

public import TverbergCounterexamples.Defs

@[expose] public section

/-!
# Counterexamples to the topological Tverberg conjecture

The results of F. Frick, *Counterexamples to the topological Tverberg conjecture*, Oberwolfach
Reports 12 (2015), arXiv:1502.00947, numbered as in the paper.

* **Theorem 1** (Mabillard–Wagner, cited; `theorem_1`): for `r ≥ 2`, `k ≥ 3` and a complex `K` of
  dimension `≤ (r−1)k`, there is an `𝔖_r`-map `K^{×r}_{Δ(2)} → S(W_r^{⊕rk})` iff some continuous
  `f : |K| → ℝ^{rk}` maps no `r` pairwise disjoint faces of `K` to sets with a common point.
* **Corollary 3** (`corollary_3`): for `r ≥ 6` not a prime power, `k ≥ 3` and every `N`, some
  continuous `f : Δ_N → ℝ^{rk}` maps no `r` pairwise disjoint faces of dimension `≤ (r−1)k` to sets
  with a common point; also for `k = 2` (`corollary_3_of_two_le`).
* **Theorem 4** (`theorem_4`): for the same `r`, `k`, there is an almost `r`-embedding
  `Δ_{(r−1)(rk+2)} → ℝ^{rk+1}`, so the topological Tverberg conjecture fails for `r` and `rk + 1`.
* **The closing remarks**: the conjecture for `d + 1` implies it for `d` (`remark_1`); for `r` not a
  prime power it fails for every `d ≥ 3r + 1` (`remark_2`); the smallest counterexample of the
  construction is an almost `6`-embedding `Δ₁₀₀ → ℝ¹⁹` (`remark_3`, `remark_3_least`).
* **The topological Tverberg conjecture is false** (`not_topTverbergConjecture`).

Lemma 2 (Özaydin's Sylow reduction) is cited by the paper and not formalized; the proofs here do
not use it.

## Route

The proofs follow the paper. Its cited inputs are proved in the repository: Theorem 1 is the
`TverbergCounterexamples.mw14_deleted_product_criterion` (from Theorem 4.3 of arXiv:2612.02152,
case `∑ dᵢ = (r−1)d`); the existence of the `𝔖_r`-map in the proof of Corollary 3, which the paper
obtains from Özaydin's Lemma 2, comes from [AKS, Thm 2.2]
(`TopComb.AKS.exists_srMap_offDiag_of_not_isPrimePow`, through
`AdmissiblePrescribable.exists_srMap_PiK_SW`). Theorem 4 is the constraint lemma
`TopComb.constraint_lemma'`, whose extra coordinate is `ρ(x) = ∑_{|S| = (r−1)k+2} ∏_{v ∈ S} x_v`
instead of the distance to the `(r−1)k`-skeleton; both vanish on `Δ_N` exactly on that skeleton. The
remarks use Lovász's join step `TopComb.exists_isAlmostEmb_succ`.

## References

* [MW14] I. Mabillard, U. Wagner, *Eliminating Tverberg points, I. An analogue of the Whitney
  trick*, SoCG 2014; full version arXiv:1508.02349.
* [AMSW] S. Avvakumov, I. Mabillard, A. Skopenkov, U. Wagner, *Eliminating higher-multiplicity
  intersections, III. Codimension 2*, arXiv:1511.03501.
* [AKS] S. Avvakumov, R. Karasev, A. Skopenkov, *Stronger counterexamples to the topological
  Tverberg conjecture*, arXiv:1908.08731.
-/

noncomputable section

open Finset TopComb

namespace TverbergCounterexamples

variable {r N : ℕ}

/-! ### Theorem 1 -/

/-- **Theorem 1** (Mabillard–Wagner [MW14, Thm 3], cited). Let `r ≥ 2`, `k ≥ 3`, and let `K` be a
simplicial complex of dimension `≤ (r−1)k`. The following are equivalent:
1. there is an `𝔖_r`-equivariant map `K^{×r}_{Δ(2)} → S(W_r^{⊕rk})`;
2. there is a continuous map `f : K → ℝ^{rk}` such that `f(σ₁) ∩ ⋯ ∩ f(σ_r) = ∅` for any `r`
   pairwise disjoint faces `σ₁, …, σ_r` of `K`. -/
theorem theorem_1 {k : ℕ} (hr : 2 ≤ r) (hk : 3 ≤ k) (K : Cx N)
    (hK : ∀ σ ∈ K.faces, #σ ≤ (r - 1) * k + 1) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin (r * k) → ℝ,
        IsSrMap tupAct tupAct (deletedProduct K) (SW r (r * k)) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin (r * k) → ℝ, ContinuousOn f K.space ∧
        ∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) →
          (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ¬ ImagesMeet f σ := by
  have hrk : (r - 1) * k + k = r * k := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  rw [← PiK_eq_deletedProduct K hK,
    TverbergCounterexamples.mw14_deleted_product_criterion hr (by ring) (by omega) K hK]
  exact exists_congr fun f => and_congr_right fun _ => noCoincidence_iff K hK f

/-! ### Corollary 3 -/

/-- **Corollary 3.** Let `r ≥ 6` be an integer that is not a prime power and `k ≥ 3` an integer.
Then for any `N` there is a continuous map `f : Δ_N → ℝ^{rk}` such that
`f(σ₁) ∩ ⋯ ∩ f(σ_r) = ∅` for any `r` pairwise disjoint faces `σ₁, …, σ_r` of `Δ_N` with
`dim σᵢ ≤ (r−1)k`.

The proof is the paper's: Theorem 1 for the skeleton `K = Δ_N^{((r−1)k)}`, then a continuous
extension to `Δ_N`. -/
theorem corollary_3 {k : ℕ} (hr : 6 ≤ r) (hnpp : ¬ IsPrimePow r) (hk : 3 ≤ k) (N : ℕ) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin (r * k) → ℝ, ContinuousOn f (Simplex N) ∧
      ∀ σ : Fin r → Finset (Fin (N + 1)), DisjFaces (fun _ => (r - 1) * k) σ →
        ¬ ImagesMeet f σ := by
  -- `K` is the `(r−1)k`-skeleton of `Δ_N`
  let K := (Cx.full N).skel ((r - 1) * k)
  have hK : ∀ σ ∈ K.faces, #σ ≤ (r - 1) * k + 1 := fun _ hσ => hσ.2
  -- an `𝔖_r`-map `K^{×r}_{Δ(2)} → S(W_r^{⊕rk})` exists since `r` is not a prime power
  obtain ⟨g, hg⟩ := AdmissiblePrescribable.MWPos.Results.exists_srMap_PiK_SW (d := r * k)
    (dd := fun _ : Fin r => (r - 1) * k) (by omega) (by nlinarith) (Or.inr hnpp)
    (AKS.exists_srMap_offDiag_of_not_isPrimePow r) K
  rw [PiK_eq_deletedProduct K hK] at hg
  -- Theorem 1 gives `f` on `K`; extend it to `Δ_N`
  obtain ⟨f, hf, hno⟩ := (theorem_1 (by omega) hk K hK).1 ⟨g, hg⟩
  obtain ⟨F, hFc, hFf⟩ := exists_continuous_extension K.isClosed_space hf
  have hσK : ∀ σ : Fin r → Finset (Fin (N + 1)), DisjFaces (fun _ => (r - 1) * k) σ →
      ∀ i, σ i ∈ K.faces := fun σ hσ i => ⟨(hσ.1 i).1, (hσ.1 i).2⟩
  refine ⟨F, hFc.continuousOn, fun σ hσ ⟨y, hy⟩ => hno σ (hσK σ hσ) hσ.2 ⟨y, fun i => ?_⟩⟩
  obtain ⟨x, hx, hxy⟩ := hy i
  exact ⟨x, hx, (hFf (K.face_subset_space (hσK σ hσ i) hx)).symm.trans hxy⟩

/-- **Corollary 3 for `k ≥ 2`**, a strengthening: the same holds in codimension `k = 2`
([AMSW, Thm 1.3 (a)]; `TverbergCounterexamples.amsw_almost_embedding`). -/
theorem corollary_3_of_two_le {k : ℕ} (hr : 6 ≤ r) (hnpp : ¬ IsPrimePow r) (hk : 2 ≤ k)
    (N : ℕ) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin (r * k) → ℝ, ContinuousOn f (Simplex N) ∧
      ∀ σ : Fin r → Finset (Fin (N + 1)), DisjFaces (fun _ => (r - 1) * k) σ →
        ¬ ImagesMeet f σ := by
  have h := TverbergCounterexamples.amsw_almost_embedding (r := r) (k := k) (by omega) hnpp hk (Cx.full N)
  rw [Cx.full_space, mul_comm k r, mul_comm k (r - 1)] at h
  obtain ⟨f, hf, hno⟩ := h
  exact ⟨f, hf, fun σ hσ => hno σ hσ fun i => (hσ.1 i).1⟩

/-- Corollary 3 in the library's terms: `((r−1)k, …, (r−1)k)` is not Tverberg prescribable in
`ℝ^{rk}` (`TopComb.TopPrescribable`), for `k ≥ 2`. -/
theorem not_topPrescribable {k : ℕ} (hr : 6 ≤ r) (hnpp : ¬ IsPrimePow r) (hk : 2 ≤ k) :
    ¬ TopPrescribable r (r * k) (fun _ => (r - 1) * k) := by
  rintro ⟨N, hN⟩
  obtain ⟨f, hf, hno⟩ := corollary_3_of_two_le hr hnpp hk N
  obtain ⟨σ, hσ, hm⟩ := hN f hf
  exact hno σ hσ hm

/-! ### Theorem 4 -/

/-- **Theorem 4** (the topological Tverberg conjecture fails). Let `r ≥ 6` be an integer that is
not a prime power, let `k ≥ 3` be an integer, and let `N = (r−1)(rk+2)`. Then there is a
continuous map `F : Δ_N → ℝ^{rk+1}` such that `F(σ₁) ∩ ⋯ ∩ F(σ_r) = ∅` for any `r` pairwise
disjoint faces `σ₁, …, σ_r` of `Δ_N` (an almost `r`-embedding, `TopComb.IsAlmostEmb`). -/
theorem theorem_4 {k : ℕ} (hr : 6 ≤ r) (hnpp : ¬ IsPrimePow r) (hk : 3 ≤ k) :
    ∃ F : (Fin ((r - 1) * (r * k + 2) + 1) → ℝ) → Fin (r * k + 1) → ℝ,
      TopComb.IsAlmostEmb r F := by
  -- the map `f` of Corollary 3 on `Δ_N`
  have hnot : ¬ TopPrescribableAt r (r * k) ((r - 1) * (r * k + 2)) (fun _ => (r - 1) * k) :=
    fun h => by
      obtain ⟨f, hf, hno⟩ := corollary_3 hr hnpp hk ((r - 1) * (r * k + 2))
      obtain ⟨σ, hσ, hm⟩ := h f hf
      exact hno σ hσ hm
  -- add the coordinate that vanishes exactly on the `(r−1)k`-skeleton
  refine TopComb.constraint_lemma' (by omega) ?_ hnot
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel, show (r' * k + 2) * (r' + 1) = r' * ((r' + 1) * k + 2) + 2 by ring,
    Nat.add_sub_cancel]

/-- Theorem 4 as a failure of the conjecture: `TopTverberg r (rk + 1)` is false. -/
theorem theorem_4_not_topTverberg {k : ℕ} (hr : 6 ≤ r) (hnpp : ¬ IsPrimePow r) (hk : 3 ≤ k) :
    ¬ TopTverberg r (r * k + 1) :=
  fun h => topTverberg_iff_not_exists_isAlmostEmb.1 h (theorem_4 hr hnpp hk)

/-! ### The closing remarks -/

/-- **Remark 1.** If the topological Tverberg conjecture holds for `r` pairwise disjoint faces and
dimension `d + 1`, then it also holds for dimension `d` and the same number of faces. -/
theorem remark_1 {d : ℕ} (h : TopTverberg r (d + 1)) : TopTverberg r d := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · intro f _
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, 0, fun i => i.elim0⟩
  rw [topTverberg_iff_not_exists_isAlmostEmb] at h ⊢
  rintro ⟨F, hF⟩
  exact h (TopComb.exists_isAlmostEmb_succ hr (by ring) hF)

/-- **Remark 2.** If `r ≥ 2` is not a prime power, then the topological Tverberg conjecture fails
for every dimension `d ≥ 3r + 1`: there is an almost `r`-embedding `Δ_{(r−1)(d+1)} → ℝ^d`. -/
theorem remark_2 (hr : 2 ≤ r) (hnpp : ¬ IsPrimePow r) {d : ℕ} (hd : 3 * r + 1 ≤ d) :
    ∃ F : (Fin ((r - 1) * (d + 1) + 1) → ℝ) → Fin d → ℝ, TopComb.IsAlmostEmb r F := by
  -- Theorem 4 with `k = 3`, then the join step `d − (3r + 1)` times
  have h4 := theorem_4 (TverbergCounterexamples.six_le_of_not_isPrimePow hr hnpp) hnpp (le_refl 3)
  rw [mul_comm r 3] at h4
  obtain ⟨n, rfl⟩ : ∃ n, d = 3 * r + 1 + n := ⟨d - (3 * r + 1), by omega⟩
  exact TopComb.exists_isAlmostEmb_add (by omega) h4 n

/-- Remark 2 as a failure of the conjecture: `TopTverberg r d` is false for `d ≥ 3r + 1`. -/
theorem remark_2_not_topTverberg (hr : 2 ≤ r) (hnpp : ¬ IsPrimePow r) {d : ℕ}
    (hd : 3 * r + 1 ≤ d) : ¬ TopTverberg r d :=
  fun h => topTverberg_iff_not_exists_isAlmostEmb.1 h (remark_2 hr hnpp hd)

/-- **Remark 3.** A continuous map `Δ₁₀₀ → ℝ¹⁹` such that any six pairwise disjoint faces have
images without a common point. -/
theorem remark_3 : ∃ F : (Fin 101 → ℝ) → Fin 19 → ℝ, TopComb.IsAlmostEmb 6 F :=
  remark_2 (r := 6) (d := 19) (by norm_num) TverbergCounterexamples.not_isPrimePow_six (by norm_num)

/-- **Remark 3**, minimality: `Δ₁₀₀ → ℝ¹⁹` is the smallest counterexample that Remark 2 yields.
For every `r ≥ 2` that is not a prime power and every `d ≥ 3r + 1`, `r ≥ 6`, `d ≥ 19` and
`(r−1)(d+1) ≥ 100`. -/
theorem remark_3_least (hr : 2 ≤ r) (hnpp : ¬ IsPrimePow r) {d : ℕ} (hd : 3 * r + 1 ≤ d) :
    6 ≤ r ∧ 19 ≤ d ∧ 100 ≤ (r - 1) * (d + 1) := by
  have h6 := TverbergCounterexamples.six_le_of_not_isPrimePow hr hnpp
  exact ⟨h6, by omega, (show 100 ≤ 5 * 20 by norm_num).trans
    (Nat.mul_le_mul (by omega) (by omega))⟩

/-! ### The topological Tverberg conjecture -/

/-- **The topological Tverberg conjecture is false** (the paper's title): it fails for `r = 6`
and `d = 19` (Remark 3). -/
theorem not_topTverbergConjecture : ¬ TopComb.TopTverbergConjecture := fun h =>
  topTverberg_iff_not_exists_isAlmostEmb.1 (h 6 19 (by norm_num) (by norm_num)) remark_3

/-- The conjecture holds when `r` is a prime power [the paper's introduction: Bárány–Shlosman–Szűcs
for primes, Özaydin for prime powers; cited]. Proved in the library (`TopComb.topological_tverberg`,
from Volovikov's theorem). -/
theorem topTverberg_of_isPrimePow (hpp : IsPrimePow r) (d : ℕ) : TopTverberg r d :=
  TopComb.topological_tverberg hpp d

end TverbergCounterexamples

end
