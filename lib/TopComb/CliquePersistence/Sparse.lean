module

public import TopComb.CliquePersistence.Persistence
public import TopComb.Probability.RandomGraph.SmallSubgraphs

/-!
# Vanishing at all early times

For small edge probabilities the two forbidden dense subgraphs in the proof of
`RandomGraph.whp_hZero_induced` are absent simultaneously in every subgraph. The proof
therefore applies to the entire initial part of the filtration.
-/

@[expose] public section

noncomputable section

namespace TopComb.CliquePersistence

open RandomGraph SetChain Finset Filter

variable {k n : ℕ} {α : ℝ}

private theorem hasDense_mono {G H : SimpleGraph (Fin n)} (h : G ≤ H) {m e : ℕ}
    (hG : HasDense G m e) : HasDense H m e := by
  obtain ⟨T, hT, F, hF, hc, hG⟩ := hG
  exact ⟨T, hT, F, hF, hc, fun x hx => SimpleGraph.edgeSet_mono h (hG x hx)⟩

/-- The sparse vanishing estimate used in Theorem 4.1 of arXiv:2209.05713, simultaneously
for all subgraphs. The argument is the strong clique class criterion of
`RandomGraph.whp_hZero_induced`. -/
theorem whp_sparse_vanishing (K : Type) [Field K] (hk : 1 ≤ k) (ha : 1 < α * k) :
    WHP (pw α) fun _ G => ∀ H ≤ G, HZero K (cliqueFaces H univ) k := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  push_cast at ha
  obtain ⟨N, hN⟩ := exists_nat_gt (((d : ℝ) + 2) / (α * (d + 1) - 1))
  let M := N + d + 2
  have h1 : (M : ℝ) < α * ((d + 1) * N : ℕ) := by
    rw [div_lt_iff₀ (by linarith)] at hN
    unfold M
    push_cast
    nlinarith
  have hE := whp_not_hasDense h1
  have hD : WHP (pw α) fun _ G => ∀ m < M + 1, 1 ≤ m → ¬ HasDense G m ((d + 1) * m) := by
    refine WHP.forall_lt (P := fun m _ G => 1 ≤ m → ¬ HasDense G m ((d + 1) * m))
      (M + 1) fun m _ => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact hE.mono fun _ _ _ h => absurd h (by omega)
    · refine (whp_not_hasDense (m := m) (e := (d + 1) * m) ?_).mono fun _ _ h _ => h
      have : (0 : ℝ) < m := by exact_mod_cast hm
      push_cast
      nlinarith
  refine (hE.and hD).mono fun n G hG H hHG => ?_
  refine hZero_cliqueFaces_of_strongClass K (d := d) (fun σ₀ hσ₀ hc => ?_) univ le_rfl
  let U := univ.filter fun x => ∃ σ, Relation.ReflTransGen (StrongAdj H d) σ₀ σ ∧ x ∈ σ
  have hU : ∀ σ, Relation.ReflTransGen (StrongAdj H d) σ₀ σ → σ ⊆ U :=
    fun σ hσ x hx => mem_filter.mpr ⟨mem_univ _, σ, hσ, hx⟩
  have hU' : ∀ x ∈ U, ∃ σ, Relation.ReflTransGen (StrongAdj H d) σ₀ σ ∧ x ∈ σ :=
    fun _ hx => (mem_filter.mp hx).2
  have hUM : #U < M := by
    by_contra! hle
    have := hasDense_of_strongClass hσ₀ hc hU hU' (M := M) (by omega) hle
    rw [show M - (d + 2) = N by omega] at this
    exact hG.1 (hasDense_mono hHG this)
  refine ⟨U, hU, fun T hTU hTne => ?_⟩
  by_contra! hT
  have hdeg : ∀ v ∈ T, 2 * (d + 1) ≤ #(T.filter (H.Adj v)) := by
    intro v hv
    obtain ⟨W, hW, hadj, hcard⟩ := hT v hv
    have : W ⊆ T.filter (H.Adj v) := fun w hw => mem_filter.mpr ⟨hW hw, hadj w hw⟩
    have := card_le_card this
    omega
  exact hG.2 #T (Nat.lt_succ_of_le ((card_le_card hTU).trans hUM.le)) (card_pos.mpr hTne)
    (hasDense_mono hHG (hasDense_of_le_degree hdeg))

/-- At every time up to the sparse cutoff the homology vanishes, with high probability. -/
theorem highProb_early (K : Type) [Field K] (hk : 1 ≤ k) (ha : 1 < α * k) :
    HighProb fun n ω => ∀ p ≤ pw α n, HZero K (cliqueFaces (graphAt ω p) univ) k :=
  (HighProb.of_whp (whp_sparse_vanishing K hk ha)).mono
    (Eventually.of_forall fun _ ω h _ hp => h _ (graphAt_mono ω hp))

/-- In the absence of homology through time `a`, every birth time is greater than `a`. -/
theorem lt_birth {K : Type} [Field K] {ω : Clock n} {p q a : unitInterval}
    (h : ∀ t ≤ a, HZero K (cliqueFaces (graphAt ω t) univ) k) (hpq : p ≤ q)
    (hz : Persists K k (graphAt ω p) (graphAt ω q)) : a < p :=
  lt_of_not_ge fun hp => hz.not_hZero le_rfl (graphAt_mono ω hpq) (h p hp)

/-- A positive sparse cutoff bounds the set of ratios. -/
theorem bddAbove_ratios {K : Type} [Field K] {ω : Clock n} {a : unitInterval}
    (ha : 0 < (a : ℝ)) (h : ∀ t ≤ a, HZero K (cliqueFaces (graphAt ω t) univ) k) :
    BddAbove (ratios K k ω) := by
  refine ⟨1 / (a : ℝ), ?_⟩
  rintro _ ⟨p, q, _, hpq, hz, rfl⟩
  exact div_le_div₀ zero_le_one q.2.2 ha (lt_birth h hpq hz).le

end TopComb.CliquePersistence
