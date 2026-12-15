module

public import TopComb.Probability.RandomGraph.InducedCopies
public import TopComb.Simplicial.Homology.FlagVanishing
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

/-!
# Dense small subgraphs of `G(n, n^{-α})` and the vanishing of homology of induced subcomplexes

* `HasDense G m e`: some set of `m` vertices spans at least `e` edges of `G`;
  `real_hasDense_le`: in `G(V, p)` its probability is at most `|V|^m C(C(m,2), e) p^e`, and
  `whp_not_hasDense`: for `m < α e` it fails with high probability in `G(n, n^{-α})`;
* `hasDense_of_le_degree`: a set in which every vertex has at least `2k` neighbours spans at least
  `k` edges per vertex; `hasDense_of_strongClass`: if the vertices of the cliques in a class of
  `SetChain.StrongAdj G d` (cliques with at least `d + 2` vertices, related when they share
  `d + 1`) are at least `M ≥ d + 2`, then some `M` of them span `(d + 1)(M − d − 2)` edges;
* `whp_isClique_card_le`: for `α c > 2` with high probability every clique of `G(n, n^{-α})` has at
  most `c` vertices;
* `whp_hZero_induced`: for `α (d + 1) > 1` with high probability every induced subcomplex `X[W]`
  of the clique complex `X` of `G(n, n^{-α})` has `H̃_q(X[W]; ℤ) = 0` for all `q ≥ d + 1`.

`whp_hZero_induced` is a homological form of G. Malen's theorem on the collapsibility of random
clique complexes (arXiv:1903.05055, Theorem 1.1, through its Theorem 3.1 and Lemma 3.6 with
M. Kahle's Lemma 5.1 of arXiv:math/0605478), proved from two first-moment estimates: with high
probability every class of `StrongAdj G d` has fewer than `M` vertices, and every set of at most
`M` vertices has a vertex with at most `2d + 1` neighbours in it; then
`SetChain.hZero_cliqueFaces_of_strongClass` applies. For `W` the whole vertex set it is the
vanishing `H_k(X) = 0`, `k ≥ d + 1`, of M. Kahle's theorem (Theorem 2 (5) of arXiv:2210.11316),
for all `d ≥ 0` and `α > 1/(d + 1)`.
-/

noncomputable section

namespace TopComb.RandomGraph

open MeasureTheory ProbabilityTheory SimpleGraph Finset Filter TopComb.SetChain

variable {V : Type}

/-! ### Dense sets of vertices -/

/-- Some set of `m` vertices spans at least `e` edges of `G`. -/
def HasDense (G : SimpleGraph V) (m e : ℕ) : Prop :=
  ∃ T : Finset V, #T = m ∧ ∃ F ⊆ pairsIn T, #F = e ∧ ∀ x ∈ F, x ∈ G.edgeSet

/-- **First moment.** The probability that some `m` vertices of `G(V, p)` span at least `e` edges
is at most `|V|^m C(C(m, 2), e) p^e`. -/
theorem real_hasDense_le [Fintype V] (p : unitInterval) (m e : ℕ) :
    (G(V, p)).real {G | HasDense G m e} ≤
      (Fintype.card V : ℝ) ^ m * ((m.choose 2).choose e : ℕ) * (p : ℝ) ^ e := by
  classical
  set μ := G(V, p)
  have hsub : {G : SimpleGraph V | HasDense G m e} ⊆
      ⋃ T ∈ powersetCard m (univ : Finset V),
        ⋃ F ∈ powersetCard e (pairsIn T), {G : SimpleGraph V | ∀ x ∈ F, x ∈ G.edgeSet} := by
    rintro G ⟨T, hT, F, hF, hFe, hG⟩
    simp only [Set.mem_iUnion]
    exact ⟨T, mem_powersetCard.2 ⟨subset_univ _, hT⟩, F, mem_powersetCard.2 ⟨hF, hFe⟩, hG⟩
  calc μ.real {G | HasDense G m e}
      ≤ μ.real (⋃ T ∈ powersetCard m (univ : Finset V),
        ⋃ F ∈ powersetCard e (pairsIn T), {G : SimpleGraph V | ∀ x ∈ F, x ∈ G.edgeSet}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ T ∈ powersetCard m (univ : Finset V), μ.real
        (⋃ F ∈ powersetCard e (pairsIn T), {G : SimpleGraph V | ∀ x ∈ F, x ∈ G.edgeSet}) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ T ∈ powersetCard m (univ : Finset V), ∑ F ∈ powersetCard e (pairsIn T),
        μ.real {G : SimpleGraph V | ∀ x ∈ F, x ∈ G.edgeSet} :=
        sum_le_sum fun T _ => measureReal_biUnion_finset_le _ _
    _ = ∑ T ∈ powersetCard m (univ : Finset V), ((m.choose 2).choose e : ℕ) * (p : ℝ) ^ e := by
        refine sum_congr rfl fun T hT => ?_
        rw [sum_congr rfl fun F hF => real_forall_mem_edgeSet p
          (fun x hx => not_isDiag_of_mem_pairsIn ((mem_powersetCard.1 hF).1 hx)),
          sum_congr rfl fun F hF => by rw [(mem_powersetCard.1 hF).2], sum_const,
          card_powersetCard, card_pairsIn, (mem_powersetCard.1 hT).2, nsmul_eq_mul]
    _ ≤ _ := by
        rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.choose_le_pow _ _) (Nat.cast_nonneg _)) (pow_nonneg p.2.1 _)

/-- For `m < α e`, with high probability no `m` vertices of `G(n, n^{-α})` span `e` edges. -/
theorem whp_not_hasDense {m e : ℕ} {α : ℝ} (h : (m : ℝ) < α * e) :
    WHP (pw α) fun _ G => ¬ HasDense G m e := by
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with he | he
    · rw [he, Nat.cast_zero, mul_zero] at h; exact absurd h (not_lt.2 (Nat.cast_nonneg m))
    · exact he
  have hα : 0 < α := by
    have : 0 < α * e := lt_of_le_of_lt (Nat.cast_nonneg m) h
    exact pos_of_mul_pos_left this (Nat.cast_nonneg e)
  set γ := α * e - m with hγdef
  have hγ : 0 < γ := by rw [hγdef]; linarith
  set K : ℝ := (((m.choose 2).choose e : ℕ) : ℝ)
  rw [whp_iff_tendsto_zero]
  simp_rw [not_not]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_natCast_rpow_neg hγ).const_mul K)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (real_hasDense_le (pw α n) m e).trans (le_of_eq ?_)
  rw [Fintype.card_fin, pw_pow hα.le hn e, mul_comm _ K, mul_assoc, ← Real.rpow_natCast,
    ← Real.rpow_add hn0, hγdef]
  congr 2
  ring

/-- Finitely many properties that each hold with high probability hold together with high
probability. -/
theorem WHP.forall_lt {p : ℕ → unitInterval} {P : ℕ → ∀ n, SimpleGraph (Fin n) → Prop} :
    ∀ M : ℕ, (∀ m < M, WHP p (P m)) → WHP p fun n G => ∀ m < M, P m n G := by
  intro M
  induction M with
  | zero =>
    intro _
    have : (fun n => (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | ∀ m < 0, P m n G}) =
        fun _ => 1 := by
      funext n
      rw [show {G : SimpleGraph (Fin n) | ∀ m < 0, P m n G} = Set.univ by
        ext G; simp, probReal_univ]
    unfold WHP; rw [this]; exact tendsto_const_nhds
  | succ M ih =>
    intro h
    refine ((ih fun m hm => h m (by omega)).and (h M (by omega))).mono fun n G hG m hm => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · exact hG.1 m hm
    · exact hG.2

/-- A set in which every vertex has at least `2k` neighbours spans at least `k |T|` edges. -/
theorem hasDense_of_le_degree [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset V} {k : ℕ} (h : ∀ v ∈ T, 2 * k ≤ #(T.filter (G.Adj v))) :
    HasDense G #T (k * #T) := by
  classical
  set A := (T ×ˢ T).filter fun q => G.Adj q.1 q.2
  set B := A.image fun q => s(q.1, q.2)
  have hA : 2 * k * #T ≤ #A := by
    have : #A = ∑ v ∈ T, #(T.filter (G.Adj v)) := by
      rw [card_filter, sum_product]
      exact sum_congr rfl fun v _ => (card_filter _ _).symm
    rw [this, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum h
  have hAB : #A ≤ 2 * #B := by
    refine card_le_mul_card_image A 2 fun b hb => ?_
    obtain ⟨⟨x, y⟩, -, rfl⟩ := mem_image.1 hb
    calc #{q ∈ A | s(q.1, q.2) = s(x, y)} ≤ #({(x, y), (y, x)} : Finset (V × V)) := by
          refine card_le_card fun q hq => ?_
          have := (mem_filter.1 hq).2
          rcases Sym2.eq_iff.1 this with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [Prod.ext_iff, h1, h2]
          · simp [Prod.ext_iff, h1, h2]
      _ ≤ 2 := card_le_two
  have hB : B ⊆ pairsIn T := by
    intro b hb
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hb
    obtain ⟨hqT, hadj⟩ := mem_filter.1 hq
    rw [mem_product] at hqT
    exact mk_mem_pairsIn.2 ⟨hqT.1, hqT.2, hadj.ne⟩
  have hBe : ∀ b ∈ B, b ∈ G.edgeSet := by
    intro b hb
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hb
    exact (mem_filter.1 hq).2
  obtain ⟨F, hFB, hF⟩ := exists_subset_card_eq (s := B) (n := k * #T) (by nlinarith)
  exact ⟨T, rfl, F, hFB.trans hB, hF, fun x hx => hBe x (hFB hx)⟩

/-- **Growth of a strong class.** Let `σ₀` be a clique with at least `d + 2` vertices and `U` the
set of vertices of the cliques reachable from `σ₀` by `StrongAdj G d`. If `|U| ≥ M ≥ d + 2`, then
some `M` vertices span at least `(d + 1)(M − d − 2)` edges: starting from `d + 2` vertices of `σ₀`,
add one vertex of `U` at a time with at least `d + 1` neighbours among those already chosen (the
first clique of a chain from `σ₀` that is not yet covered shares `d + 1` covered vertices with the
clique before it). -/
theorem hasDense_of_strongClass [LinearOrder V] {G : SimpleGraph V} {d M : ℕ}
    {σ₀ : Finset V} (hσ₀ : G.IsClique (σ₀ : Set V)) (hc : d + 2 ≤ #σ₀) {U : Finset V}
    (hU : ∀ σ, Relation.ReflTransGen (StrongAdj G d) σ₀ σ → σ ⊆ U)
    (hU' : ∀ x ∈ U, ∃ σ, Relation.ReflTransGen (StrongAdj G d) σ₀ σ ∧ x ∈ σ)
    (hM : d + 2 ≤ M) (hMU : M ≤ #U) : HasDense G M ((d + 1) * (M - (d + 2))) := by
  classical
  obtain ⟨K₀, hK₀σ, hK₀⟩ := exists_subset_card_eq hc
  have hK₀U : K₀ ⊆ U := hK₀σ.trans (hU σ₀ Relation.ReflTransGen.refl)
  -- a vertex of `U` outside `U'` with `d + 1` neighbours in `U'`
  have hnext : ∀ U' : Finset V, K₀ ⊆ U' → ∀ σ, Relation.ReflTransGen (StrongAdj G d) σ₀ σ →
      σ ⊆ U' ∨ ∃ u ∈ U, u ∉ U' ∧ ∃ N ⊆ U', #N = d + 1 ∧ ∀ w ∈ N, G.Adj u w := by
    intro U' hK₀U' σ hσ
    induction hσ with
    | refl =>
      by_cases hs : σ₀ ⊆ U'
      · exact Or.inl hs
      · obtain ⟨u, hu, huU'⟩ := not_subset.1 hs
        obtain ⟨N, hNK, hN⟩ := exists_subset_card_eq (s := K₀) (n := d + 1) (by omega)
        refine Or.inr ⟨u, hU σ₀ Relation.ReflTransGen.refl hu, huU', N,
          hNK.trans hK₀U', hN, fun w hw => hσ₀ hu (hK₀σ (hNK hw)) ?_⟩
        rintro rfl; exact huU' (hK₀U' (hNK hw))
    | tail hab hbc ih =>
      rcases ih with hb | h
      · rename_i b c
        by_cases hs : c ⊆ U'
        · exact Or.inl hs
        · obtain ⟨u, hu, huU'⟩ := not_subset.1 hs
          obtain ⟨N, hNbc, hN⟩ := exists_subset_card_eq (s := b ∩ c) (n := d + 1) hbc.2.2.2.2
          refine Or.inr ⟨u, hU c (hab.tail hbc) hu, huU', N,
            fun w hw => hb (mem_inter.1 (hNbc hw)).1, hN, fun w hw => hbc.2.1 hu
              (mem_inter.1 (hNbc hw)).2 ?_⟩
          rintro rfl; exact huU' (hb (mem_inter.1 (hNbc hw)).1)
      · exact Or.inr h
  -- grow from `K₀`
  have hgrow : ∀ k, d + 2 ≤ k → k ≤ #U → ∃ U' : Finset V, #U' = k ∧ K₀ ⊆ U' ∧ U' ⊆ U ∧
      ∃ F ⊆ pairsIn U', #F = (d + 1) * (k - (d + 2)) ∧ ∀ x ∈ F, x ∈ G.edgeSet := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      exact ⟨K₀, hK₀, subset_rfl, hK₀U, ∅, empty_subset _, by simp, by simp⟩
    | succ k hk ih =>
      intro hkU
      obtain ⟨U', hU'k, hK₀U', hU'U, F, hF, hFk, hFe⟩ := ih (by omega)
      obtain ⟨x, hxU, hxU'⟩ : ∃ x ∈ U, x ∉ U' := by
        by_contra hne
        push Not at hne
        exact absurd (card_le_card hne) (by omega)
      obtain ⟨σ, hσ, hxσ⟩ := hU' x hxU
      obtain hs | ⟨u, hu, huU', N, hNU', hN, hadj⟩ := hnext U' hK₀U' σ hσ
      · exact absurd (hs hxσ) hxU'
      have hdisj : Disjoint F (N.image fun w => s(u, w)) := by
        refine disjoint_left.2 fun x hxF hxN => ?_
        obtain ⟨w, -, rfl⟩ := mem_image.1 hxN
        exact huU' (mk_mem_pairsIn.1 (hF hxF)).1
      have hinj : #(N.image fun w => s(u, w)) = #N :=
        card_image_of_injOn fun w _ w' _ h => Sym2.congr_right.1 h
      refine ⟨insert u U', by rw [card_insert_of_notMem huU', hU'k],
        hK₀U'.trans (subset_insert _ _), insert_subset hu hU'U, F ∪ N.image fun w => s(u, w),
        union_subset (hF.trans (pairsIn_mono (subset_insert _ _))) fun x hx => ?_, ?_,
        fun x hx => ?_⟩
      · obtain ⟨w, hw, rfl⟩ := mem_image.1 hx
        exact mk_mem_pairsIn.2 ⟨mem_insert_self _ _, mem_insert_of_mem (hNU' hw), (hadj w hw).ne⟩
      · rw [card_union_of_disjoint hdisj, hinj, hFk, hN,
          show k + 1 - (d + 2) = k - (d + 2) + 1 by omega, mul_add, mul_one]
      · rcases mem_union.1 hx with hx | hx
        · exact hFe x hx
        · obtain ⟨w, hw, rfl⟩ := mem_image.1 hx
          exact hadj w hw
  obtain ⟨U', hU'M, -, -, F, hF, hFe, hFE⟩ := hgrow M hM hMU
  exact ⟨U', hU'M, F, hF, hFe, hFE⟩

/-! ### Cliques and induced subcomplexes of `X(n, n^{-α})` -/

/-- **Clique number.** For `α c > 2`, with high probability every clique of `G(n, n^{-α})` has at
most `c` vertices. -/
theorem whp_isClique_card_le {c : ℕ} {α : ℝ} (h : 2 < α * c) :
    WHP (pw α) fun n G => ∀ σ : Finset (Fin n), G.IsClique (σ : Set (Fin n)) → #σ ≤ c := by
  have hlt : ((c + 1 : ℕ) : ℝ) < α * ((c + 1).choose 2 : ℕ) := by
    rw [Nat.cast_choose_two ℝ]
    push_cast
    have h1 : (0 : ℝ) < c + 1 := by positivity
    nlinarith [mul_pos h1 (sub_pos.2 h)]
  refine (whp_not_hasDense hlt).mono fun n G hG σ hσ => ?_
  by_contra hlt'
  obtain ⟨σ', hσ', hcard⟩ := exists_subset_card_eq (s := σ) (n := c + 1) (by omega)
  refine hG ⟨σ', hcard, pairsIn σ', subset_rfl, by rw [card_pairsIn, hcard], fun x hx => ?_⟩
  induction x using Sym2.ind with
  | _ a b =>
    obtain ⟨ha, hb, hab⟩ := mk_mem_pairsIn.1 hx
    exact G.mem_edgeSet.2 (hσ (hσ' ha) (hσ' hb) hab)

/-- **Homology of induced subcomplexes** (a homological form of Malen's theorem). For `d ≥ 0`
and `α (d + 1) > 1`, with high probability every induced subcomplex `X[W]` of the clique complex
of `G(n, n^{-α})` has `H̃_q(X[W]; ℤ) = 0` for all `q ≥ d + 1`. With high probability no `M`
vertices span `(d + 1)(M − d − 2)` edges (so every class of `StrongAdj G d` has fewer than `M`
vertices, `hasDense_of_strongClass`), and no `m ≤ M` vertices span `(d + 1) m` edges (so every
set of at most `M` vertices has a vertex with at most `2d + 1` neighbours in it,
`hasDense_of_le_degree`); then `SetChain.hZero_cliqueFaces_of_strongClass` applies. Compare
G. Malen, arXiv:1903.05055, Theorem 1.1, Theorem 3.1 and Lemma 3.6. -/
theorem whp_hZero_induced {d : ℕ} {α : ℝ} (hα1 : 1 < α * (d + 1)) :
    WHP (pw α) fun n G => ∀ W : Finset (Fin n), ∀ q, d + 1 ≤ q →
      HZero ℤ (cliqueFaces G W) q := by
  classical
  set γ := α * (d + 1) - 1 with hγdef
  have hγ : 0 < γ := by rw [hγdef]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (((d : ℝ) + 2) / γ)
  set M := N + d + 2 with hMdef
  have h1 : (M : ℝ) < α * ((d + 1) * N : ℕ) := by
    rw [div_lt_iff₀ hγ, hγdef] at hN
    rw [hMdef]
    push_cast
    nlinarith
  have hE1 := whp_not_hasDense h1
  have hE2 : WHP (pw α) fun n G => ∀ m < M + 1, 1 ≤ m → ¬ HasDense G m ((d + 1) * m) := by
    refine WHP.forall_lt (P := fun m n G => 1 ≤ m → ¬ HasDense G m ((d + 1) * m)) (M + 1)
      fun m _ => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact hE1.mono fun _ _ _ h => absurd h (by omega)
    · refine (whp_not_hasDense (m := m) (e := (d + 1) * m) ?_).mono fun _ _ h _ => h
      have : (0 : ℝ) < m := by exact_mod_cast hm
      push_cast
      nlinarith
  refine (hE1.and hE2).mono fun n G hG W q hq => ?_
  obtain ⟨hG1, hG2⟩ := hG
  refine hZero_cliqueFaces_of_strongClass ℤ (fun σ₀ hσ₀ hc => ?_) W hq
  set U := univ.filter fun x => ∃ σ, Relation.ReflTransGen (StrongAdj G d) σ₀ σ ∧ x ∈ σ
  have hU : ∀ σ, Relation.ReflTransGen (StrongAdj G d) σ₀ σ → σ ⊆ U :=
    fun σ hσ x hx => mem_filter.2 ⟨mem_univ _, σ, hσ, hx⟩
  have hU' : ∀ x ∈ U, ∃ σ, Relation.ReflTransGen (StrongAdj G d) σ₀ σ ∧ x ∈ σ :=
    fun x hx => (mem_filter.1 hx).2
  have hUM : #U < M := by
    by_contra hle
    push Not at hle
    have := hasDense_of_strongClass hσ₀ hc hU hU' (M := M) (by omega) hle
    rw [show M - (d + 2) = N by omega] at this
    exact hG1 this
  refine ⟨U, hU, fun T hTU hTne => ?_⟩
  by_contra hT
  push Not at hT
  have hdeg : ∀ v ∈ T, 2 * (d + 1) ≤ #(T.filter (G.Adj v)) := by
    intro v hv
    obtain ⟨N', hN'T, hN'adj, hN'⟩ := hT v hv
    have : N' ⊆ T.filter (G.Adj v) := fun w hw => mem_filter.2 ⟨hN'T hw, hN'adj w hw⟩
    have := card_le_card this
    omega
  have hTM : #T ≤ M := (card_le_card hTU).trans hUM.le
  exact hG2 #T (by omega) (card_pos.2 hTne) (hasDense_of_le_degree hdeg)

end TopComb.RandomGraph
