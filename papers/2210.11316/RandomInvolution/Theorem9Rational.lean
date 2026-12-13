module

public import RandomInvolution.Theorem17Singular
public import RandomInvolution.RationalHomotopy
public import RandomInvolution.Theorem9

/-!
# Theorem 9 (2)–(3) and Theorem 1 (3) with high probability

For `d ≥ 1`, `0 < α < 1/d` and `G ∼ G(n, n^{-α})`:

* `theorem_9_3`: with overwhelming probability `H_{2d}(|Z̃(G)|; ℚ) = 0` (Theorem 9 (3));
* `wop_rat_homology_vanishing`: with overwhelming probability `H_i(|Z̃(G)|; ℚ) = 0` for
  `d + 1 ≤ i ≤ 2d − 2` (Theorem 17 at every `d' ≤ d − 1`, combined by a union bound);
* `theorem_9_2`: with high probability `π_k(|Z̃(G)|) ⊗ ℚ = 0` for `k ≤ 2d − 2`
  (Theorem 9 (2));
* `theorem_1_3`: with high probability `π_k(|Z(G)|) ⊗ ℚ = 0` for `2 ≤ k ≤ 2d − 2`
  (Theorem 1 (3)).

The proof is the paper's: Theorem 9 (1) and Theorem 17 hold with overwhelming probability, and the
deterministic steps of `RationalHomotopy.lean` (rational Hurewicz theorem) apply.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.RandomGraph TopologicalSpace TauCeti
open scoped Topology

namespace RandomInvolution

variable {α : ℝ} {d : ℕ}

/-- A finite conjunction of properties that hold with overwhelming probability holds with
overwhelming probability. -/
theorem wop_forall_le {p : ℕ → unitInterval} {P : ℕ → ∀ n, SimpleGraph (Fin n) → Prop} (m : ℕ)
    (h : ∀ j ≤ m, WOP p (P j)) : WOP p fun n G => ∀ j ≤ m, P j n G := by
  induction m with
  | zero =>
    exact (h 0 le_rfl).mono fun n G hG j hj => by
      obtain rfl : j = 0 := by omega
      exact hG
  | succ m ih =>
    refine ((ih fun j hj => h j (by omega)).and (h (m + 1) le_rfl)).mono fun n G hG j hj => ?_
    rcases Nat.lt_or_ge j (m + 1) with hj' | hj'
    · exact hG.1 j (by omega)
    · obtain rfl : j = m + 1 := by omega
      exact hG.2

/-- **Theorem 9 (3)** of arXiv:2210.11316: for `d ≥ 1` and `0 < α < 1/d`, with overwhelming
probability `H_{2d}(|Z̃(G)|; ℚ) = 0`, for `G ∼ G(n, n^{-α})`. -/
theorem theorem_9_3 (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / d) :
    WOP (pw α) fun _ G =>
      Subsingleton (((singularChains ℚ).obj (TopCat.of (Ztilde G))).homology (2 * d)) :=
  (theorem_17 hd hα0).1 hα

/-- The rational homology of `|Z̃(G)|` vanishes in degrees `d + 1, …, 2d − 2` with overwhelming
probability, for `d ≥ 1` and `0 < α < 1/d`: Theorem 17 at every `d' ≤ d − 1`. -/
theorem wop_rat_homology_vanishing (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / d) :
    WOP (pw α) fun _ G => ∀ i, d + 1 ≤ i → i ≤ 2 * d - 2 →
      Subsingleton (((singularChains ℚ).obj (TopCat.of (Ztilde G))).homology i) := by
  have hdα := one_le_dα_lt hd hα
  have h := wop_forall_le (p := pw α) (d - 2) fun j hj =>
    theorem_17_of_lt (d := j + 1) (by omega) hα0 (by
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast (show j + 1 ≤ d by omega)
      have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      rw [lt_div_iff₀ hpos]
      nlinarith)
  refine h.mono fun _ G hG i hi1 hi2 => ?_
  obtain ⟨h1, h2⟩ := hG ((i + 1) / 2 - 1) (by omega)
  rcases Nat.even_or_odd i with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [show i = 2 * ((i + 1) / 2 - 1 + 1) by omega]
    exact h1
  · rw [show i = 2 * ((i + 1) / 2 - 1 + 1) - 1 by omega]
    exact h2

/-- **Theorem 9 (2)** of arXiv:2210.11316: for `d ≥ 1` and `0 < α < 1/d`, with high probability
`π_k(|Z̃(G)|) ⊗ ℚ = 0` for `d + 1 ≤ k ≤ 2d − 2`, at every basepoint, for `G ∼ G(n, n^{-α})`.
The degree is written `k + 1`; the statement holds for every `1 ≤ k + 1 ≤ 2d − 2`. -/
theorem theorem_9_2 (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / d) :
    WHP (pw α) fun _ G => ∀ k, k + 1 ≤ 2 * d - 2 → ∀ x : Ztilde G,
      IsAddTorsion (Additive (π_ (k + 1) (Ztilde G) x)) :=
  ((theorem_9_1 hd hα0 hα).and (wop_rat_homology_vanishing hd hα0 hα)).whp.mono
    fun _ G h _ hk x => theorem_9_2_of_isNConnected G hd h.1 h.2 hk x

open scoped Classical in
/-- **Theorem 1 (3)** of arXiv:2210.11316: for `d ≥ 1` and `0 < α < 1/d`, with high probability
`π_k(|Z(G)|) ⊗ ℚ = 0` for `d + 1 ≤ k ≤ 2d − 2`, at every basepoint, for `G ∼ G(n, n^{-α})`.
The degree is written `k + 1`; the statement holds for every `2 ≤ k + 1 ≤ 2d − 2`. -/
theorem theorem_1_3 (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / d) :
    WHP (pw α) fun _ G => ∀ k, 1 ≤ k → k + 1 ≤ 2 * d - 2 → ∀ y : Zpoints G,
      IsAddTorsion (Additive (π_ (k + 1) (Zpoints G) y)) :=
  ((theorem_9_1 hd hα0 hα).and (wop_rat_homology_vanishing hd hα0 hα)).whp.mono
    fun _ G h _ hk1 hk2 y => theorem_1_3_of_isNConnected G hd h.1 h.2 hk1 hk2 y

end RandomInvolution
