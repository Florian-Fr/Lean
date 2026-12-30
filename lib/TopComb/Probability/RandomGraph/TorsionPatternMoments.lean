module

public import TopComb.Probability.RandomGraph.TorsionPatternPairs
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# The second moment of the number of isolated ridge patterns

Let `N` be the number of placements of a ridge pattern with `m` labels in a vertex set with `n`
elements, and let `q` be the probability that a fixed placement is isolated.

* `sum_pow_overlap_le`: for a fixed placement `φ`, the sum of `n^r` over all placements `ψ` that
  have `r` common vertices with `φ` is at most `((m + 1) n)^m`;
* `sum_jointProb_le`: a pairwise bound `ε n^r` for the ratio of the joint probability to `q²`, for
  all pairs with `r > 0` except for `s` exceptional partners of each placement, bounds the second
  moment by `(N q)² (1 + (2 (m + 1))^m ε) + s N q`;
* `sq_mul_le_eventProb_mul`: the second moment inequality for the number of placements that are
  isolated and have a further property of conditional probability at least `π`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace TopComb.LinialMeshulam

open TopComb.RandomGraph

variable {Λ V : Type} [Fintype Λ] [LinearOrder V] [Fintype V] {d : ℕ}

/-- The probability of an event that is given by a property. -/
theorem bernoulliEventProb_setOf {ι : Type*} [Fintype ι] (p : ℝ) (Q : Finset ι → Prop)
    [DecidablePred Q] :
    bernoulliEventProb p {X | Q X} = ∑ X ∈ univ.filter Q, bernoulliSubsetWeight p X := by
  unfold bernoulliEventProb
  refine Finset.sum_congr (Finset.ext fun X => ?_) fun _ _ => rfl
  simp

/-- The number of common vertices of two placements. -/
def overlap (φ ψ : Λ ↪ V) : ℕ := #(univ.filter fun j => ∃ i, φ i = ψ j)

omit [Fintype V] in
theorem overlap_eq_zero_iff (φ ψ : Λ ↪ V) : overlap φ ψ = 0 ↔ ∀ i j, φ i ≠ ψ j := by
  rw [overlap, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  push Not
  exact ⟨fun h i j => h (mem_univ j) i, fun h j _ i => h i j⟩

/-- The sum of `n^r` over all placements with `r` common vertices with a given one is at most
`((m + 1) n)^m`. -/
theorem sum_pow_overlap_le (φ : Λ ↪ V) :
    ∑ ψ : Λ ↪ V, (Fintype.card V : ℝ) ^ overlap φ ψ ≤
      ((Fintype.card Λ + 1) * Fintype.card V : ℝ) ^ Fintype.card Λ := by
  let n : ℝ := Fintype.card V
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let f : V → ℝ := fun v => if ∃ i, φ i = v then n else 1
  have hf (v : V) : 0 ≤ f v := by dsimp only [f]; split_ifs <;> positivity
  have h1 (ψ : Λ ↪ V) : n ^ overlap φ ψ = ∏ j, f (ψ j) := by
    rw [overlap, ← Finset.prod_const, Finset.prod_filter]
  have h2 : ∑ v, f v ≤ (Fintype.card Λ + 1) * n := by
    have h3 (v : V) : f v ≤ (if ∃ i, φ i = v then n else 0) + 1 := by
      dsimp only [f]; split_ifs <;> linarith
    refine (Finset.sum_le_sum fun v _ => h3 v).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, mul_one, Finset.card_univ, add_mul, one_mul]
    have h4 : #(univ.filter fun v => ∃ i, φ i = v) ≤ Fintype.card Λ := by
      have : (univ.filter fun v => ∃ i, φ i = v) = univ.image φ := by ext v; simp
      rw [this]
      exact Finset.card_image_le
    have h5 : (#(univ.filter fun v => ∃ i, φ i = v) : ℝ) ≤ Fintype.card Λ := by exact_mod_cast h4
    gcongr
  calc ∑ ψ : Λ ↪ V, n ^ overlap φ ψ
      = ∑ ψ : Λ ↪ V, ∏ j, f (ψ j) := Finset.sum_congr rfl fun ψ _ => h1 ψ
    _ = ∑ g ∈ univ.map ⟨fun ψ : Λ ↪ V => (ψ : Λ → V), DFunLike.coe_injective⟩, ∏ j, f (g j) := by
        rw [Finset.sum_map]; rfl
    _ ≤ ∑ g : Λ → V, ∏ j, f (g j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun g _ _ => Finset.prod_nonneg fun j _ => hf _
    _ = ∏ _j : Λ, ∑ v, f v := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = (∑ v, f v) ^ Fintype.card Λ := by rw [Finset.prod_const, Finset.card_univ]
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun v _ => hf v) h2 _

omit [LinearOrder V] in
/-- There are at least `(n / 2)^m` placements if `n ≥ 2 m`. -/
theorem pow_card_le_card_embedding (h : 2 * Fintype.card Λ ≤ Fintype.card V) :
    (Fintype.card V : ℝ) ^ Fintype.card Λ ≤
      2 ^ Fintype.card Λ * (Fintype.card (Λ ↪ V) : ℝ) := by
  rw [Fintype.card_embedding_eq]
  have h1 := Nat.pow_sub_le_descFactorial (Fintype.card V) (Fintype.card Λ)
  have h2 : Fintype.card V ≤ 2 * (Fintype.card V + 1 - Fintype.card Λ) := by omega
  have h3 := (Nat.pow_le_pow_left h2 (Fintype.card Λ)).trans
    ((Nat.mul_pow _ _ _).le.trans (Nat.mul_le_mul_left _ h1))
  exact_mod_cast h3

namespace RidgePattern

variable (P : RidgePattern Λ d)

theorem isolationProb_eq_isolationProb (φ ψ : Λ ↪ V) (p : ℝ) :
    P.isolationProb φ p = P.isolationProb ψ p := by
  rw [isolationProb_eq, isolationProb_eq, P.card_forbidden_eq φ ψ]

omit [Fintype Λ] in
theorem isolationProb_nonneg (φ : Λ ↪ V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ P.isolationProb φ p :=
  Finset.sum_nonneg fun X _ => bernoulliSubsetWeight_nonneg hp hp' X

/-- **The second moment of the number of isolated placements.** Suppose that all pairs of placements
with `r > 0` common vertices satisfy the bound `ε n^r` for the ratio of the joint probability to the
product, except for at most `s` partners of each placement. -/
theorem sum_jointProb_le (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p) (hp' : p < 1) {q ε : ℝ} (hε : 0 ≤ ε)
    (hq : ∀ φ : Λ ↪ V, P.isolationProb φ p = q) (hn : 2 * Fintype.card Λ ≤ Fintype.card V)
    (exc : (Λ ↪ V) → (Λ ↪ V) → Prop) (s : ℕ) (hs : ∀ φ, #(univ.filter (exc φ)) ≤ s)
    (hpair : ∀ φ ψ : Λ ↪ V, overlap φ ψ ≠ 0 → ¬ exc φ ψ →
      (p⁻¹) ^ #(P.commonFacets φ ψ) *
        ((1 - p)⁻¹) ^ (#(P.commonRidges φ ψ) * Fintype.card V + #P.ridges ^ 2) ≤
          ε * (Fintype.card V : ℝ) ^ overlap φ ψ) :
    ∑ φ : Λ ↪ V, ∑ ψ : Λ ↪ V, P.jointProb φ ψ p ≤
      ((Fintype.card (Λ ↪ V) : ℝ) * q) ^ 2 *
          (1 + (2 * (Fintype.card Λ + 1) : ℝ) ^ Fintype.card Λ * ε) +
        s * ((Fintype.card (Λ ↪ V) : ℝ) * q) := by
  let N : ℝ := Fintype.card (Λ ↪ V)
  let n : ℝ := Fintype.card V
  let m := Fintype.card Λ
  rcases isEmpty_or_nonempty (Λ ↪ V) with h0 | ⟨⟨φ₀⟩⟩
  · simp
  have hq0 : 0 ≤ q := hq φ₀ ▸ P.isolationProb_nonneg φ₀ hp.le hp'.le
  have hterm (φ ψ : Λ ↪ V) : P.jointProb φ ψ p ≤
      q ^ 2 + (if exc φ ψ then q else 0) + q ^ 2 * (ε * n ^ overlap φ ψ) := by
    have h3 : 0 ≤ q ^ 2 * (ε * n ^ overlap φ ψ) := by positivity
    by_cases h1 : exc φ ψ
    · rw [ite_eq_left h1]
      have h2 := P.jointProb_le_isolationProb φ ψ hp.le hp'.le
      rw [hq] at h2
      nlinarith [sq_nonneg q]
    · rw [ite_eq_right h1, add_zero]
      by_cases h2 : overlap φ ψ = 0
      · rw [P.jointProb_eq_mul φ ψ hd p ((overlap_eq_zero_iff φ ψ).1 h2), hq, hq]
        linarith [sq q]
      · have h4 := P.jointProb_le φ ψ hp hp'
        rw [hq, hq, ← sq] at h4
        have h5 := mul_le_mul_of_nonneg_left (hpair φ ψ h2 h1) (sq_nonneg q)
        linarith [sq_nonneg q]
  have hrow (φ : Λ ↪ V) : ∑ ψ : Λ ↪ V, P.jointProb φ ψ p ≤
      N * q ^ 2 + s * q + q ^ 2 * (ε * ((2 * (m + 1) : ℝ) ^ m * N)) := by
    refine (Finset.sum_le_sum fun ψ _ => hterm φ ψ).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have h1 : (#(univ.filter (exc φ)) : ℝ) ≤ s := by exact_mod_cast hs φ
    have h2 : ∑ ψ : Λ ↪ V, n ^ overlap φ ψ ≤ (2 * (m + 1) : ℝ) ^ m * N := by
      refine (sum_pow_overlap_le φ).trans ?_
      have h3 := pow_card_le_card_embedding (Λ := Λ) (V := V) hn
      calc ((Fintype.card Λ + 1) * Fintype.card V : ℝ) ^ Fintype.card Λ
          = ((m + 1 : ℕ) : ℝ) ^ m * n ^ m := by rw [← mul_pow]; push_cast; rfl
        _ ≤ ((m + 1 : ℕ) : ℝ) ^ m * (2 ^ m * N) := by gcongr
        _ = _ := by rw [mul_pow]; push_cast; ring
    gcongr
  refine (Finset.sum_le_sum fun φ _ => hrow φ).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **The second moment inequality.** Let `G φ` be an event that implies that the placement `φ` is
isolated and that has probability at least `π q`. If the sum of the joint probabilities of isolated
pairs is at most `B`, then some event `G φ` occurs with probability at least `(π N q)² / B`. -/
theorem sq_mul_le_eventProb_mul {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {q π B : ℝ} (hq : 0 ≤ q)
    (hπ : 0 ≤ π) (G : (Λ ↪ V) → Finset (SizeFaces V (d + 1)) → Prop)
    (hG : ∀ φ X, G φ X → X ∈ prescribedPatternSamples (P.present φ) (P.forbidden φ))
    (hprob : ∀ φ, π * q ≤ ∑ X ∈ univ.filter (G φ), bernoulliSubsetWeight p X)
    (hB : ∑ φ : Λ ↪ V, ∑ ψ : Λ ↪ V, P.jointProb φ ψ p ≤ B) :
    π ^ 2 * ((Fintype.card (Λ ↪ V) : ℝ) * q) ^ 2 ≤
      bernoulliEventProb p {X | ∃ φ, G φ X} * B := by
  let w : Finset (SizeFaces V (d + 1)) → ℝ := bernoulliSubsetWeight p
  have hw (X) : 0 ≤ w X := bernoulliSubsetWeight_nonneg hp hp' X
  let c : Finset (SizeFaces V (d + 1)) → ℝ := fun X => ∑ φ : Λ ↪ V, if G φ X then 1 else 0
  have hc (X) : 0 ≤ c X := Finset.sum_nonneg fun φ _ => by split_ifs <;> norm_num
  have h1 := weighted_second_moment_nonzero univ w c (fun X _ => hw X) fun X _ => hc X
  have hfirst : (Fintype.card (Λ ↪ V) : ℝ) * (π * q) ≤ ∑ X, w X * c X := by
    simp only [c, Finset.mul_sum]
    rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun φ _ => (hprob φ).trans (le_of_eq ?_)
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun X _ => by split_ifs <;> simp [w]
  have hsecond : ∑ X, w X * c X ^ 2 ≤ B := by
    refine le_trans ?_ hB
    have hsq (X) : w X * c X ^ 2 = ∑ φ : Λ ↪ V, ∑ ψ : Λ ↪ V,
        w X * ((if G φ X then 1 else 0) * if G ψ X then 1 else 0) := by
      dsimp only [c]
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun φ _ => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl fun X _ => hsq X, Finset.sum_comm]
    refine Finset.sum_le_sum fun φ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ψ _ => ?_
    rw [jointProb, ← Finset.sum_filter_add_sum_filter_not univ (fun X => G φ X ∧ G ψ X)]
    have hz : ∑ X ∈ univ.filter (fun X => ¬ (G φ X ∧ G ψ X)),
        w X * ((if G φ X then 1 else 0) * if G ψ X then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun X hX => ?_
      have := (mem_filter.1 hX).2
      by_cases h2 : G φ X <;> by_cases h3 : G ψ X <;> simp_all
    rw [hz, add_zero]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun X hX => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg (fun X hX => ?_) fun X _ _ => hw X)
    · have := (mem_filter.1 hX).2
      simp [this.1, this.2, w]
    · have := (mem_filter.1 hX).2
      exact Finset.mem_inter.2 ⟨hG φ X this.1, hG ψ X this.2⟩
  have hevent : ∑ X ∈ univ.filter (fun X => 0 < c X), w X =
      bernoulliEventProb p {X | ∃ φ, G φ X} := by
    rw [bernoulliEventProb_setOf]
    refine Finset.sum_congr (Finset.filter_congr fun X _ => ?_) fun _ _ => rfl
    constructor
    · intro h
      by_contra! hn
      exact h.ne' (Finset.sum_eq_zero fun φ _ => ite_eq_right (hn φ))
    · rintro ⟨φ, hφ⟩
      refine Finset.sum_pos' (fun ψ _ => by split_ifs <;> norm_num) ⟨φ, mem_univ _, ?_⟩
      rw [ite_eq_left hφ]
      exact one_pos
  rw [hevent] at h1
  have hnn : 0 ≤ bernoulliEventProb p {X | ∃ φ, G φ X} := bernoulliEventProb_nonneg hp hp' _
  calc π ^ 2 * ((Fintype.card (Λ ↪ V) : ℝ) * q) ^ 2
      = ((Fintype.card (Λ ↪ V) : ℝ) * (π * q)) ^ 2 := by ring
    _ ≤ (∑ X, w X * c X) ^ 2 := pow_le_pow_left₀ (by positivity) hfirst 2
    _ ≤ _ := h1
    _ ≤ _ := mul_le_mul_of_nonneg_left hsecond hnn

end RidgePattern

end TopComb.LinialMeshulam
