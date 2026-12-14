module

public import TopComb.Convex.MomentCurve

/-!
# Radon pairs on the moment curve alternate

Gale's evenness condition in the form for Radon pairs: if the convex hulls of the points of two
disjoint finite sets `A`, `B` of parameters on the moment curve in `ℝ^d` meet, then there are
parameters `t₀ < t₁ < ⋯ < t_{d+1}` alternating between `A` and `B` (all even-indexed ones in one
of the two sets and all odd-indexed ones in the other), whose two classes have meeting convex
hulls (`MomentCurve.exists_strictMono_alternating`). This reads the conclusion of
`MomentCurve.exists_alternating` (Lemma 6.3 of arXiv:1607.01003) along the curve; it is the form
used for Fan's theorem, Theorem 1.1 of arXiv:2509.07247.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.MomentCurve

/-- A predicate on `Fin (n + 1)` that changes its value at every step is determined by its value
at `0` and the parity of the index. -/
theorem iff_even_of_alternating {n : ℕ} {P : Fin (n + 1) → Prop}
    (h : ∀ k : Fin n, (P k.castSucc ↔ ¬ P k.succ)) (k : Fin (n + 1)) :
    P k ↔ (Even (k : ℕ) ↔ P 0) := by
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [Fin.val_succ, Nat.even_add_one]
    rw [Fin.val_castSucc] at ih
    have := h k
    tauto

/-- **Radon pairs on the moment curve alternate** (Gale's evenness condition for Radon pairs). If
`A` and `B` are disjoint finite sets of parameters and the convex hulls of the corresponding points
of the moment curve in `ℝ^d` meet, then there are parameters `t₀ < ⋯ < t_{d+1}` such that either
every `t_k` with `k` even lies in `A` and every `t_k` with `k` odd lies in `B`, or the other way
round; and the parameters `t_k` in `A` and those in `B` have meeting convex hulls on the curve. -/
theorem exists_strictMono_alternating {d : ℕ} {A B : Finset ℝ} (hAB : Disjoint A B)
    (h : (convexHull ℝ (point d '' ↑A) ∩ convexHull ℝ (point d '' ↑B)).Nonempty) :
    ∃ t : Fin (d + 2) → ℝ, StrictMono t ∧
      (((∀ k : Fin (d + 2), Even (k : ℕ) → t k ∈ A) ∧
          ∀ k : Fin (d + 2), ¬ Even (k : ℕ) → t k ∈ B) ∨
        ((∀ k : Fin (d + 2), Even (k : ℕ) → t k ∈ B) ∧
          ∀ k : Fin (d + 2), ¬ Even (k : ℕ) → t k ∈ A)) ∧
      (convexHull ℝ (point d '' (↑A ∩ Set.range t)) ∩
        convexHull ℝ (point d '' (↑B ∩ Set.range t))).Nonempty := by
  classical
  obtain ⟨A', hA'A, B', hB'B, hcard, hmeet, haltA, haltB⟩ := exists_alternating hAB h
  have hdisj : Disjoint A' B' := hAB.mono hA'A hB'B
  set U := A' ∪ B' with hU
  have hUcard : U.card = d + 2 := by
    rw [hU, card_union_of_disjoint hdisj]
    omega
  set t : Fin (d + 2) → ℝ := fun k => U.orderEmbOfFin hUcard k with ht
  have htmono : StrictMono t := (U.orderEmbOfFin hUcard).strictMono
  have htU : ∀ k, t k ∈ U := fun k => U.orderEmbOfFin_mem hUcard k
  have hrange : Set.range t = ↑U := by
    rw [ht]
    exact U.range_orderEmbOfFin hUcard
  -- consecutive parameters lie in different sets
  have hstep : ∀ k : Fin (d + 1), (t k.castSucc ∈ A' ↔ ¬ t k.succ ∈ A') := by
    intro k
    have hlt : t k.castSucc < t k.succ := htmono (Fin.castSucc_lt_succ (i := k))
    have hnone : ∀ s ∈ U, ¬ (t k.castSucc < s ∧ s < t k.succ) := by
      intro s hs ⟨h1, h2⟩
      obtain ⟨j, rfl⟩ : s ∈ Set.range t := hrange ▸ hs
      have h1' := htmono.lt_iff_lt.1 h1
      have h2' := htmono.lt_iff_lt.1 h2
      rw [Fin.lt_def] at h1' h2'
      simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'
      omega
    have hmemA : ∀ k, t k ∉ A' → t k ∈ B' := fun k hk =>
      (mem_union.1 (htU k)).resolve_left hk
    constructor
    · intro h1 h2
      obtain ⟨b, hb, hb1, hb2⟩ := haltA _ h1 _ h2 hlt
      exact hnone b (mem_union_right _ hb) ⟨hb1, hb2⟩
    · intro h2
      by_contra h1
      obtain ⟨a, ha, ha1, ha2⟩ := haltB _ (hmemA _ h1) _ (hmemA _ h2) hlt
      exact hnone a (mem_union_left _ ha) ⟨ha1, ha2⟩
  have hpar := iff_even_of_alternating (P := fun k => t k ∈ A') hstep
  have hnotA : ∀ k, t k ∉ A' → t k ∈ B' := fun k hk => (mem_union.1 (htU k)).resolve_left hk
  have hAset : (↑A ∩ Set.range t : Set ℝ) = ↑A' := by
    rw [hrange]
    ext s
    simp only [Set.mem_inter_iff, mem_coe, hU, coe_union, Set.mem_union]
    constructor
    · rintro ⟨hsA, hs | hs⟩
      · exact hs
      · exact absurd (hB'B hs) (disjoint_left.1 hAB hsA)
    · intro hs
      exact ⟨hA'A hs, Or.inl hs⟩
  have hBset : (↑B ∩ Set.range t : Set ℝ) = ↑B' := by
    rw [hrange]
    ext s
    simp only [Set.mem_inter_iff, mem_coe, hU, coe_union, Set.mem_union]
    constructor
    · rintro ⟨hsB, hs | hs⟩
      · exact absurd (hA'A hs) (disjoint_right.1 hAB hsB)
      · exact hs
    · intro hs
      exact ⟨hB'B hs, Or.inr hs⟩
  refine ⟨t, htmono, ?_, by rw [hAset, hBset]; exact hmeet⟩
  by_cases h0 : t 0 ∈ A'
  · refine Or.inl ⟨fun k hk => hA'A ((hpar k).2 (iff_of_true hk h0)), fun k hk => ?_⟩
    refine hB'B (hnotA k fun hkA => hk ((hpar k).1 hkA |>.2 h0))
  · refine Or.inr ⟨fun k hk => hB'B (hnotA k fun hkA => h0 ((hpar k).1 hkA |>.1 hk)),
      fun k hk => hA'A ((hpar k).2 (iff_of_false hk h0))⟩

end TopComb.MomentCurve
