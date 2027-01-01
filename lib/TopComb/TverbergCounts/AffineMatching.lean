module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TopComb.TverbergCounts.DifferencePartitions

/-!
# The affine matching theorem

Let `r ≥ 3`, `d ≥ 1`, and `n ≥ (d + 1)(r - 1)`. For every affine map `Δ_n → ℝ^d` and every matching
on the vertices of `Δ_n` there is a Tverberg partition into `r` faces that contain all vertices such
that the two vertices of every edge of the matching lie in different faces.

A number `r ≥ 3` is divisible by a prime power `q = p^α ≥ 3`. The theorem is the case `s = 0`,
`k = r / q` of the theorem for Tverberg partitions with difference constraints, with a set `Γ` of
differences that does not contain `0`. Here `Γ` is the set of all nonzero vectors.

* `TopComb.TverbergCounts.closure_ne_zero_sub`: the differences of nonzero vectors generate `𝔽_p^α`
  if `p^α ≥ 3`;
* `TopComb.TverbergCounts.exists_primePow_mul_eq`: a prime power `q ≥ 3` that divides `r`;
* `TopComb.TverbergCounts.exists_tverbergPartition_matching`: **Corollary 1.8 of arXiv:2610.32086**.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Pointwise

namespace TopComb.TverbergCounts

open HellCounting

/-- If `p^α ≥ 3`, the differences of nonzero vectors generate `𝔽_p^α`. -/
theorem closure_ne_zero_sub {p α : ℕ} [Fact p.Prime] (h : 3 ≤ p ^ α) :
    AddSubgroup.closure ({g : Fin α → ZMod p | g ≠ 0} - {g | g ≠ 0}) = ⊤ := by
  refine (AddSubgroup.eq_top_iff' _).2 fun w => AddSubgroup.subset_closure ?_
  obtain ⟨g, hg⟩ : ∃ g, g ∉ ({0, -w} : Finset (Fin α → ZMod p)) := by
    by_contra! hall
    have h1 := (card_le_card fun g _ => hall g : #(univ : Finset (Fin α → ZMod p)) ≤ _).trans
      (card_le_two)
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
    omega
  rw [mem_insert, mem_singleton, not_or] at hg
  refine Set.mem_sub.2 ⟨g + w, fun h0 => hg.2 (eq_neg_of_add_eq_zero_left h0), g, hg.1, ?_⟩
  rw [add_sub_cancel_left]

/-- Every `r ≥ 3` is divisible by a prime power `p^α ≥ 3`. -/
theorem exists_primePow_mul_eq {r : ℕ} (hr : 3 ≤ r) :
    ∃ p α k : ℕ, p.Prime ∧ 1 ≤ α ∧ 1 ≤ k ∧ 3 ≤ p ^ α ∧ r = k * p ^ α := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd r with ⟨l, rfl⟩ | ⟨p, hp, ⟨k, hk⟩, hodd⟩
  · have hl : 2 ≤ l := by
      by_contra! h
      interval_cases l <;> omega
    refine ⟨2, 2, 2 ^ (l - 2), Nat.prime_two, by omega, Nat.one_le_two_pow, by norm_num, ?_⟩
    rw [← pow_add, Nat.sub_add_cancel hl]
  · refine ⟨p, 1, k, hp, le_rfl, ?_, ?_, by rw [pow_one, hk, mul_comm]⟩
    · rcases Nat.eq_zero_or_pos k with rfl | h
      · omega
      · exact h
    · have := hp.two_le
      obtain ⟨m, hm⟩ := hodd
      rw [pow_one]
      omega

/-- **The affine matching theorem, Corollary 1.8 of arXiv:2610.32086.** Let `r ≥ 3`, `d ≥ 1`,
`N = (d + 1)(r - 1)`, `n ≥ N`, and let `a : Δ_n → ℝ^d` be an affine map. For every matching `M` on
the vertices of `Δ_n` there is a Tverberg partition `F_1, …, F_r` of `a` whose faces contain all
vertices of `Δ_n` and in which the two vertices of every edge of `M` lie in different faces. (The
printed statement is for `n = N`, and its proof is for `n ≥ N`.) -/
theorem exists_tverbergPartition_matching {n d r : ℕ} (hr : 3 ≤ r) (hd : 1 ≤ d)
    (hn : (d + 1) * (r - 1) ≤ n) (a : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
    (M : (⊤ : SimpleGraph (Fin (n + 1))).Subgraph) (hM : M.IsMatching) :
    ∃ F : Fin r → Finset (Fin (n + 1)), IsTverbergPartition a F ∧ (∀ v, ∃ i, v ∈ F i) ∧
      ∀ v w, M.Adj v w → ∀ i, ¬(v ∈ F i ∧ w ∈ F i) := by
  classical
  obtain ⟨p, α, k, hp, hα, hk, hq, hrk⟩ := exists_primePow_mul_eq hr
  have : Fact p.Prime := ⟨hp⟩
  have huniq {v w w' : Fin (n + 1)} (h : M.Adj v w) (h' : M.Adj v w') : w = w' :=
    (hM h.fst_mem).unique h h'
  let M' : Finset (Fin (n + 1) × Fin (n + 1)) := {e | e.1 < e.2 ∧ M.Adj e.1 e.2}
  have hM' : IsOrientedMatching M' := by
    refine ⟨fun e he => (mem_filter.1 he).2.1.ne, ?_⟩
    rintro ⟨v₁, w₁⟩ he ⟨v₂, w₂⟩ he' v hv hv'
    obtain ⟨h1, h2⟩ := (mem_filter.1 he).2
    obtain ⟨h1', h2'⟩ := (mem_filter.1 he').2
    simp only at h1 h2 h1' h2' hv hv'
    rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl
    · rw [huniq h2 h2']
    · exact absurd (huniq h2 h2'.symm ▸ h1) h1'.asymm
    · exact absurd (huniq h2.symm h2' ▸ h1) h1'.asymm
    · rw [huniq h2.symm h2'.symm]
  obtain ⟨F, hF, hcov, hdiff⟩ := exists_tverbergPartition_sub_mem (s := 0) (by omega : 2 ≤ r) hd hα
    hk hrk hn a (closure_ne_zero_sub hq) hM'
  let e : Fin r ≃ Label p α k 0 :=
    (Fintype.equivFinOfCardEq (by rw [card_label, hrk, add_zero])).symm
  have hsep {v w : Fin (n + 1)} (h : (v, w) ∈ M') (c : Label p α k 0) :
      ¬(v ∈ F c ∧ w ∈ F c) := by
    rintro ⟨hv, hw⟩
    rcases c with ⟨u, i⟩ | l
    · exact hdiff _ h u i u i hv hw (sub_self u)
    · exact l.elim0
  refine ⟨F ∘ e, ⟨fun i j hij => hF.1 (e.injective.ne hij), ?_⟩, fun v => ?_, fun v w h i => ?_⟩
  · obtain ⟨y, hy⟩ := hF.2
    exact ⟨y, Set.mem_iInter.2 fun i => Set.mem_iInter.1 hy (e i)⟩
  · obtain ⟨c, hc⟩ := hcov v
    exact ⟨e.symm c, by rwa [Function.comp_apply, Equiv.apply_symm_apply]⟩
  · rcases lt_trichotomy v w with hvw | rfl | hvw
    · exact hsep (mem_filter.2 ⟨mem_univ _, hvw, h⟩) (e i)
    · exact absurd rfl h.ne
    · exact fun h' => hsep (mem_filter.2 ⟨mem_univ _, hvw, h.symm⟩) (e i) h'.symm

end TopComb.TverbergCounts
