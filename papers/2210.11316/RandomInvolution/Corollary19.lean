module

public import RandomInvolution.TwoParameter
public import RandomInvolution.FaceCount
public import TopComb.Simplicial.Homology.FlagVanishing
public import TopComb.Simplicial.Garland

/-!
# Corollary 19 of arXiv:2210.11316

**Corollary 19.** Let `G ∼ G(n; p₀, p₁)` be a two-parameter random graph with `p₀ n → ∞` and
`p₀ p₁ = ω((log n / n)^{1/d})`. Then with overwhelming probability the flag complex of `G` is
`(d − 1)`-rationally homologically connected.

`corollary_19` proves it in the polynomial regime `n (p₀ p₁)^d ≥ n^c`, `c > 0`, the regime of
`lemma_18`: with probability `1 − n^{-ω(1)}`, `H̃_k(Ḡ; ℚ) = 0` for every `k < d`, where `Ḡ` is
the flag complex of `G` on its random vertex set. The proof is the paper's: Garland's method
(`TopComb.SetChain.garland`) for the faces with at most `d` vertices, whose links are
two-parameter random graphs `G(n − k; p₀ p₁^k, p₁)`.

* `hZero_cliqueFaces_of_links`: the deterministic step. If every clique with at most `d`
  vertices has a common neighbour, and the graph induced on the common neighbours of every
  clique with fewer than `d` vertices has spectral gap at least `1 − ε`, `ε d < 1`, then
  `H̃_k(Ḡ; ℚ) = 0` for `k < d`.
* `real_commonLinkIn_eq`: the law of a common neighbourhood. In `G(n, p)`, the vertices of `T`
  adjacent to all vertices of a set `A` disjoint from `T` form a random subset of `T` that
  contains each vertex independently with probability `p^{|A|}`; `real_mem_commonLinkIn_eq`:
  the graph inside the common neighbourhood is independent of it.
* `real_not_hasGap_commonLinkIn_le`, `real_commonLinkIn_eq_empty_le`: the two failure
  probabilities for one face, bounded as in `lemma_18`.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace RandomInvolution

open MeasureTheory ProbabilityTheory Finset Filter TopComb TopComb.RandomGraph SimpleGraph
  unitInterval

/-- The vertices of `T` adjacent to every vertex of `A`. For `T = W \ A`, with `A` a clique inside
`W`, these are the vertices of the link of `A` in the clique complex of `G` on `W`. -/
def commonLinkIn {V : Type} (G : SimpleGraph V) (A T : Finset V) : Finset V :=
  T.filter fun w => ∀ x ∈ A, G.Adj x w

/-! ### The deterministic step: Garland's method on the flag complex -/

section Deterministic

variable {V : Type} [LinearOrder V] [Fintype V]

/-- **Garland's method on the flag complex `Ḡ[W]`.** If every clique `A` with at most `d`
vertices has a common neighbour in `W \ A`, and the graph induced on the common neighbours in
`W \ A` of every clique with fewer than `d` vertices has spectral gap at least `1 − ε`, where
`0 ≤ ε` and `ε d < 1`, then `H̃_k(Ḡ[W]; ℚ) = 0` for every `k < d`. The hypotheses are asked of
every set `A` with at most `d` vertices; only the cliques inside `W` are used. -/
theorem hZero_cliqueFaces_of_links {G : SimpleGraph V} {W : Finset V} {d : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hεd : ε * d < 1)
    (hne : ∀ A : Finset V, #A ≤ d → (commonLinkIn G A (W \ A)).Nonempty)
    (hgap : ∀ A : Finset V, #A < d →
      Spectral.HasGap (G.induce (commonLinkIn G A (W \ A) : Set V)) (1 - ε)) :
    ∀ k < d, SetChain.HZero ℚ (SetChain.cliqueFaces G W) k := by
  intro k hk
  have h := SetChain.garland (SetChain.cliqueFaces G W) (SetChain.cliqueFaces_down G W) (k + 1)
    (by omega) ?_ ?_
  · simpa using h
  · intro s hs hsc
    obtain ⟨w, hw⟩ := hne s (by omega)
    simp only [commonLinkIn, mem_filter, Finset.mem_sdiff] at hw
    obtain ⟨⟨hwW, hws⟩, hadj⟩ := hw
    refine ⟨insert w s, ⟨insert_subset hwW hs.1, ?_⟩, subset_insert w s, ?_⟩
    · rw [coe_insert, isClique_insert]
      exact ⟨hs.2, fun b hb _ => (hadj b hb).symm⟩
    · rw [card_insert_of_notMem hws, hsc]
  · intro A hA hAc
    have hAcl : G.IsClique (A : Set V) := hA.2
    have hAW : A ⊆ W := hA.1
    refine ⟨1 - ε, ?_, Spectral.hasGap_of_induce _ (commonLinkIn G A (W \ A)) ?_ ?_⟩
    · have hk1 : ((k + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hk
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have h1 : ε * ((k + 1 : ℕ) : ℝ) < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hk1 hε0) hεd
      rw [sub_lt_sub_iff_left, lt_div_iff₀ hpos]
      exact h1
    · intro u v huv
      obtain ⟨-, huA, -, hins⟩ := huv
      have hcl : G.IsClique ((insert u (insert v A) : Finset V) : Set V) := hins.2
      simp only [commonLinkIn, mem_filter, Finset.mem_sdiff]
      refine ⟨⟨hins.1 (mem_insert_self u _), huA⟩, fun x hx => ?_⟩
      exact hcl (by simp [hx]) (by simp) (fun h => huA (h ▸ hx))
    · have heq : (SetChain.linkGraph (SetChain.cliqueFaces G W) A).induce
          (commonLinkIn G A (W \ A) : Set V) = G.induce (commonLinkIn G A (W \ A) : Set V) := by
        ext u v
        show (SetChain.linkGraph (SetChain.cliqueFaces G W) A).Adj u.1 v.1 ↔ G.Adj u.1 v.1
        have hu := u.2
        have hv := v.2
        simp only [commonLinkIn, coe_filter, Set.mem_ofPred_eq, Finset.mem_sdiff] at hu hv
        constructor
        · rintro ⟨huv, -, -, hins⟩
          exact hins.2 (by simp) (by simp) huv
        · intro huv
          refine ⟨G.ne_of_adj huv, hu.1.2, hv.1.2,
            ⟨insert_subset hu.1.1 (insert_subset hv.1.1 hAW), ?_⟩⟩
          rw [coe_insert, coe_insert, isClique_insert, isClique_insert]
          refine ⟨⟨hAcl, fun b hb _ => (hv.2 b hb).symm⟩, fun b hb _ => ?_⟩
          rcases Set.mem_insert_iff.1 hb with rfl | hb
          · exact huv
          · exact (hu.2 b hb).symm
      rw [heq]
      exact hgap A (by omega)

end Deterministic

/-! ### The law of a common neighbourhood -/

section Law

variable {n : ℕ}

theorem commonLinkIn_eq_iff {G : SimpleGraph (Fin n)} {A T N : Finset (Fin n)} (hN : N ⊆ T) :
    commonLinkIn G A T = N ↔ ∀ w ∈ T, (w ∈ N ↔ ∀ x ∈ A, G.Adj x w) := by
  constructor
  · rintro rfl w hw
    simp [commonLinkIn, hw]
  · intro h
    ext w
    simp only [commonLinkIn, mem_filter]
    constructor
    · rintro ⟨hw, hadj⟩
      exact (h w hw).2 hadj
    · intro hw
      exact ⟨hN hw, (h w (hN hw)).1 hw⟩

/-- A vertex `w ∉ A` of `G(n, p)` is adjacent to all vertices of `A` with probability
`p^{|A|}`. -/
theorem real_forall_adj (p : I) {A : Finset (Fin n)} {w : Fin n} (hw : w ∉ A) :
    (G(Fin n, p)).real {G | ∀ x ∈ A, G.Adj x w} = (p : ℝ) ^ #A := by
  have hinj : Set.InjOn (fun x => s(x, w)) (A : Set (Fin n)) := by
    intro x _ y _ h
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact h1
    · exact h1.trans h2
  have hset : {G : SimpleGraph (Fin n) | ∀ x ∈ A, G.Adj x w} =
      {G | ∀ e ∈ A.image (fun x => s(x, w)), e ∈ G.edgeSet} := by
    ext G
    simp
  rw [hset, real_forall_mem_edgeSet p, card_image_of_injOn hinj]
  intro e he
  obtain ⟨x, hx, rfl⟩ := mem_image.1 he
  rw [Sym2.mk_isDiag_iff]
  exact fun h => hw (h ▸ hx)

/-- **The law of a common neighbourhood.** For disjoint `A` and `T`, the vertices of `T` adjacent
to all vertices of `A` form, in `G(n, p)`, a random subset of `T` containing each vertex
independently with probability `r = p^{|A|}`: it equals `N ⊆ T` with probability
`r^{|N|} (1 − r)^{|T| − |N|}`. -/
theorem real_commonLinkIn_eq (p : I) {A T N : Finset (Fin n)} (hAT : Disjoint A T)
    (hN : N ⊆ T) :
    (G(Fin n, p)).real {G | commonLinkIn G A T = N} =
      ((p : ℝ) ^ #A) ^ #N * (1 - (p : ℝ) ^ #A) ^ (#T - #N) := by
  set r := (p : ℝ) ^ #A with hr
  let S : T → Finset (Sym2 (Fin n)) := fun w => A.image fun x => s(x, w.1)
  let E : T → Set (SimpleGraph (Fin n)) := fun w =>
    if w.1 ∈ N then {G | ∀ x ∈ A, G.Adj x w.1} else {G | ∀ x ∈ A, G.Adj x w.1}ᶜ
  have hwA : ∀ w ∈ T, w ∉ A := fun w hw hwA => Finset.disjoint_left.1 hAT hwA hw
  have hdisj : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro e hei hej
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hei
    obtain ⟨y, hy, h⟩ := mem_image.1 hej
    rcases Sym2.eq_iff.1 h with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact hij (Subtype.ext h2.symm)
    · exact hwA i.1 i.2 (h1 ▸ hy)
  have hS : ∀ i, ∀ e ∈ S i, ¬ e.IsDiag := by
    intro i e he
    obtain ⟨x, hx, rfl⟩ := mem_image.1 he
    rw [Sym2.mk_isDiag_iff]
    exact fun h => hwA i.1 i.2 (h ▸ hx)
  have hkey : ∀ i (G G' : SimpleGraph (Fin n)), G.edgeSet ∩ (S i : Set (Sym2 (Fin n))) =
      G'.edgeSet ∩ (S i : Set (Sym2 (Fin n))) →
      ((∀ x ∈ A, G.Adj x i.1) ↔ ∀ x ∈ A, G'.Adj x i.1) := by
    intro i G G' h
    refine forall₂_congr fun x hx => ?_
    have hm : s(x, i.1) ∈ (S i : Set (Sym2 (Fin n))) := mem_coe.2 (mem_image_of_mem _ hx)
    have := congrArg (s(x, i.1) ∈ ·) h
    simpa [hm] using this
  have hE : ∀ i (G G' : SimpleGraph (Fin n)), G.edgeSet ∩ (S i : Set (Sym2 (Fin n))) =
      G'.edgeSet ∩ (S i : Set (Sym2 (Fin n))) → G ∈ E i → G' ∈ E i := by
    intro i G G' h hG
    have := hkey i G G' h
    by_cases hiN : i.1 ∈ N
    · simp only [E, hiN, ↓reduceIte, Set.mem_ofPred_eq] at hG ⊢
      exact this.1 hG
    · simp only [E, hiN, ↓reduceIte, Set.mem_compl_iff, Set.mem_ofPred_eq] at hG ⊢
      exact fun h' => hG (this.2 h')
  have hI := real_iInter_inhomogeneousRandomMeasure (fun _ => p) hdisj hS E hE
  rw [inhomogeneousRandomMeasure_const_eq_binomialRandom] at hI
  have hinter : (⋂ i, E i) = {G | commonLinkIn G A T = N} := by
    ext G
    rw [Set.mem_iInter, Set.mem_ofPred_eq, commonLinkIn_eq_iff hN]
    constructor
    · intro h w hw
      have := h ⟨w, hw⟩
      by_cases hwN : w ∈ N
      · simp only [E, hwN, ↓reduceIte, Set.mem_ofPred_eq] at this
        exact ⟨fun _ => this, fun _ => hwN⟩
      · simp only [E, hwN, ↓reduceIte, Set.mem_compl_iff, Set.mem_ofPred_eq] at this
        exact ⟨fun h => absurd h hwN, fun h => absurd h this⟩
    · intro h i
      by_cases hiN : i.1 ∈ N
      · simp only [E, hiN, ↓reduceIte, Set.mem_ofPred_eq]
        exact (h i.1 i.2).1 hiN
      · simp only [E, hiN, ↓reduceIte, Set.mem_compl_iff, Set.mem_ofPred_eq]
        exact fun h' => hiN ((h i.1 i.2).2 h')
  rw [hinter] at hI
  rw [hI]
  have hEi : ∀ i : T, (G(Fin n, p)).real (E i) = if i.1 ∈ N then r else 1 - r := by
    intro i
    by_cases hiN : i.1 ∈ N
    · simp only [E, hiN, ↓reduceIte]
      exact real_forall_adj p (hwA i.1 i.2)
    · simp only [E, hiN, ↓reduceIte]
      rw [probReal_compl_eq_one_sub (measurableSet_simpleGraph _),
        real_forall_adj p (hwA i.1 i.2)]
  simp_rw [hEi]
  rw [Finset.prod_coe_sort T (fun w => if w ∈ N then r else 1 - r), prod_ite, prod_const,
    prod_const, filter_mem_eq_inter, filter_notMem_eq_sdiff, inter_eq_right.2 hN,
    card_sdiff_of_subset hN]

/-- **The graph inside a common neighbourhood is independent of it.** For disjoint `A`, `T` and
events `E N` that depend only on the pairs inside `N`, the probability that `G(n, p)` lies in
`E (commonLinkIn G A T)` is the average of the probabilities of `E N` over the law of
`commonLinkIn G A T`. -/
theorem real_mem_commonLinkIn_eq (p : I) {A T : Finset (Fin n)} (hAT : Disjoint A T)
    (E : Finset (Fin n) → Set (SimpleGraph (Fin n)))
    (hE : ∀ N (G G' : SimpleGraph (Fin n)), G.edgeSet ∩ (pairsIn N : Set (Sym2 (Fin n))) =
      G'.edgeSet ∩ (pairsIn N : Set (Sym2 (Fin n))) → G ∈ E N → G' ∈ E N) :
    (G(Fin n, p)).real {G | G ∈ E (commonLinkIn G A T)} =
      ∑ N ∈ T.powerset, (G(Fin n, p)).real {G | commonLinkIn G A T = N} *
        (G(Fin n, p)).real (E N) := by
  have hU : {G : SimpleGraph (Fin n) | G ∈ E (commonLinkIn G A T)} =
      ⋃ N ∈ T.powerset, ({G | commonLinkIn G A T = N} ∩ E N) := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, mem_powerset, exists_prop]
    constructor
    · intro h
      refine ⟨_, fun w hw => ?_, rfl, h⟩
      simp only [commonLinkIn, mem_filter] at hw
      exact hw.1
    · rintro ⟨N, -, rfl, h⟩
      exact h
  rw [hU, measureReal_biUnion_finset]
  · refine sum_congr rfl fun N hN => ?_
    have hNT := mem_powerset.1 hN
    rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom]
    let S : Bool → Finset (Sym2 (Fin n)) := fun b => if b then crossPairs A T else pairsIn N
    let F : Bool → Set (SimpleGraph (Fin n)) := fun b =>
      if b then {G | commonLinkIn G A T = N} else E N
    have hdisj : Pairwise fun i j => Disjoint (S i) (S j) := by
      have h0 : Disjoint (crossPairs A T) (pairsIn N) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        induction e using Sym2.ind with
        | _ a b =>
          obtain ⟨ha, hb, -⟩ := mk_mem_pairsIn.1 he2
          rcases mk_mem_crossPairs.1 he1 with ⟨ha', -⟩ | ⟨hb', -⟩
          · exact Finset.disjoint_left.1 hAT ha' (hNT ha)
          · exact Finset.disjoint_left.1 hAT hb' (hNT hb)
      rintro (_ | _) (_ | _) hij
      · exact absurd rfl hij
      · exact h0.symm
      · exact h0
      · exact absurd rfl hij
    have hS : ∀ i, ∀ e ∈ S i, ¬ e.IsDiag := by
      rintro (_ | _) e he
      · exact not_isDiag_of_mem_pairsIn he
      · exact not_isDiag_of_mem_pairsIn (crossPairs_subset_pairsIn hAT he)
    have hF : ∀ i (G G' : SimpleGraph (Fin n)), G.edgeSet ∩ (S i : Set (Sym2 (Fin n))) =
        G'.edgeSet ∩ (S i : Set (Sym2 (Fin n))) → G ∈ F i → G' ∈ F i := by
      rintro (_ | _) G G' h hG
      · exact hE N G G' h hG
      · have hx : ∀ x ∈ A, ∀ w ∈ T, (G.Adj x w ↔ G'.Adj x w) := by
          intro x hx w hw
          have hm : s(x, w) ∈ (crossPairs A T : Set (Sym2 (Fin n))) :=
            mem_coe.2 (mk_mem_crossPairs.2 (Or.inl ⟨hx, hw⟩))
          have h' : G.edgeSet ∩ (crossPairs A T : Set (Sym2 (Fin n))) =
              G'.edgeSet ∩ (crossPairs A T : Set (Sym2 (Fin n))) := h
          have := congrArg (s(x, w) ∈ ·) h'
          simpa [hm] using this
        have hG' : commonLinkIn G' A T = commonLinkIn G A T := by
          ext w
          simp only [commonLinkIn, mem_filter]
          constructor
          · rintro ⟨hw, h'⟩
            exact ⟨hw, fun x hxA => (hx x hxA w hw).2 (h' x hxA)⟩
          · rintro ⟨hw, h'⟩
            exact ⟨hw, fun x hxA => (hx x hxA w hw).1 (h' x hxA)⟩
        show commonLinkIn G' A T = N
        rw [hG']
        exact hG
    have := real_iInter_inhomogeneousRandomMeasure (fun _ => p) hdisj hS F hF
    rw [Fintype.prod_bool] at this
    have hi : (⋂ i, F i) = {G | commonLinkIn G A T = N} ∩ E N := by
      ext G
      simp [F, Set.mem_iInter, Bool.forall_bool, and_comm]
    rw [hi] at this
    simpa [F] using this
  · intro N _ N' _ hNN'
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro G ⟨h1, -⟩ ⟨h2, -⟩
    exact hNN' (h1.symm.trans h2)
  · intro N _
    exact measurableSet_simpleGraph _

end Law

/-! ### Tail bounds -/

/-- **Lower tail of a binomial random subset**: `P(|N| ≤ a) ≤ e^{a − |T| r/2}` for the random
subset `N` of `T` containing each element independently with probability `r`. -/
theorem sum_powerset_mul_ite_le {α : Type*} (T : Finset α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (a : ℝ) :
    ∑ N ∈ T.powerset, r ^ #N * (1 - r) ^ (#T - #N) * (if (#N : ℝ) ≤ a then 1 else 0) ≤
      Real.exp (a - #T * r / 2) := by
  have he : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    have := Real.add_one_le_exp 1
    exact inv_anti₀ (by norm_num) (by linarith)
  have he0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hX0 : 0 ≤ r * Real.exp (-1) + (1 - r) := by nlinarith
  have hXY : r * Real.exp (-1) + (1 - r) ≤ Real.exp (-(r / 2)) := by
    have := Real.add_one_le_exp (-(r / 2))
    nlinarith
  calc ∑ N ∈ T.powerset, r ^ #N * (1 - r) ^ (#T - #N) * (if (#N : ℝ) ≤ a then 1 else 0)
      ≤ ∑ N ∈ T.powerset, Real.exp a * ((r * Real.exp (-1)) ^ #N * (1 - r) ^ (#T - #N)) := by
        refine sum_le_sum fun N _ => ?_
        have h0 : 0 ≤ r ^ #N * (1 - r) ^ (#T - #N) := by
          have : 0 ≤ 1 - r := by linarith
          positivity
        have hind : (if (#N : ℝ) ≤ a then (1 : ℝ) else 0) ≤ Real.exp a * Real.exp (-1) ^ #N := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          split_ifs with h
          · exact Real.one_le_exp (by linarith)
          · exact (Real.exp_pos _).le
        calc r ^ #N * (1 - r) ^ (#T - #N) * (if (#N : ℝ) ≤ a then 1 else 0)
            ≤ r ^ #N * (1 - r) ^ (#T - #N) * (Real.exp a * Real.exp (-1) ^ #N) :=
              mul_le_mul_of_nonneg_left hind h0
          _ = _ := by rw [mul_pow]; ring
    _ = Real.exp a * (r * Real.exp (-1) + (1 - r)) ^ #T := by
        rw [← mul_sum, sum_pow_mul_eq_add_pow]
    _ ≤ Real.exp a * Real.exp (-(r / 2)) ^ #T :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX0 hXY _) (Real.exp_pos _).le
    _ = Real.exp (a - #T * r / 2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf

section Failure

variable {n : ℕ}

/-- **No common neighbour.** For disjoint `A` and `T`, the probability that no vertex of `T` is
adjacent to all of `A` in `G(n, p)` is `(1 − p^{|A|})^{|T|} ≤ e^{−|T| p^{|A|}}`. -/
theorem real_commonLinkIn_eq_empty_le (p : I) {A T : Finset (Fin n)} (hAT : Disjoint A T) :
    (G(Fin n, p)).real {G | commonLinkIn G A T = ∅} ≤ Real.exp (-(#T * (p : ℝ) ^ #A)) := by
  rw [real_commonLinkIn_eq p hAT (empty_subset T), card_empty, pow_zero, one_mul, Nat.sub_zero]
  have hr1 : (p : ℝ) ^ #A ≤ 1 := pow_le_one₀ p.2.1 p.2.2
  calc (1 - (p : ℝ) ^ #A) ^ #T ≤ Real.exp (-((p : ℝ) ^ #A)) ^ #T :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-((p : ℝ) ^ #A))]) _
    _ = _ := by
        rw [← Real.exp_nat_mul]
        ring_nf

/-- **No spectral gap in the link.** For disjoint `A` and `T`: if every graph induced on a set
`N` with more than `a` vertices lacks the spectral gap `μ` with probability at most `B`, then the
graph induced on the common neighbourhood of `A` in `T` lacks it with probability at most
`e^{a − |T| p^{|A|}/2} + B`. -/
theorem real_not_hasGap_commonLinkIn_le (p : I) {A T : Finset (Fin n)} (hAT : Disjoint A T)
    {μ a B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ N : Finset (Fin n), a < #N →
      (G(Fin n, p)).real {G | ¬ Spectral.HasGap (G.induce (N : Set (Fin n))) μ} ≤ B) :
    (G(Fin n, p)).real
        {G | ¬ Spectral.HasGap (G.induce (commonLinkIn G A T : Set (Fin n))) μ} ≤
      Real.exp (a - #T * (p : ℝ) ^ #A / 2) + B := by
  set r := (p : ℝ) ^ #A with hr
  have hr0 : 0 ≤ r := pow_nonneg p.2.1 _
  have hr1 : r ≤ 1 := pow_le_one₀ p.2.1 p.2.2
  have hE : ∀ (N : Finset (Fin n)) (G G' : SimpleGraph (Fin n)),
      G.edgeSet ∩ (pairsIn N : Set (Sym2 (Fin n))) =
      G'.edgeSet ∩ (pairsIn N : Set (Sym2 (Fin n))) →
      G ∈ {G : SimpleGraph (Fin n) | ¬ Spectral.HasGap (G.induce (N : Set (Fin n))) μ} →
      G' ∈ {G : SimpleGraph (Fin n) | ¬ Spectral.HasGap (G.induce (N : Set (Fin n))) μ} := by
    intro N G G' h hG
    have heq : G'.induce (N : Set (Fin n)) = G.induce (N : Set (Fin n)) := by
      ext u v
      show G'.Adj u.1 v.1 ↔ G.Adj u.1 v.1
      by_cases huv : u.1 = v.1
      · simp [huv]
      · have hm : s(u.1, v.1) ∈ (pairsIn N : Set (Sym2 (Fin n))) :=
          mem_coe.2 (mk_mem_pairsIn.2 ⟨u.2, v.2, huv⟩)
        have := congrArg (s(u.1, v.1) ∈ ·) h
        simp only [Set.mem_inter_iff, hm, and_true, eq_iff_iff, mem_edgeSet] at this
        exact this.symm
    show ¬ _
    rw [heq]
    exact hG
  calc (G(Fin n, p)).real
        {G | ¬ Spectral.HasGap (G.induce (commonLinkIn G A T : Set (Fin n))) μ}
      = ∑ N ∈ T.powerset, (G(Fin n, p)).real {G | commonLinkIn G A T = N} *
          (G(Fin n, p)).real {G | ¬ Spectral.HasGap (G.induce (N : Set (Fin n))) μ} :=
        real_mem_commonLinkIn_eq p hAT
          (fun N => {G | ¬ Spectral.HasGap (G.induce (N : Set (Fin n))) μ}) hE
    _ ≤ ∑ N ∈ T.powerset, (r ^ #N * (1 - r) ^ (#T - #N) * (if (#N : ℝ) ≤ a then 1 else 0) +
          r ^ #N * (1 - r) ^ (#T - #N) * B) := by
        refine sum_le_sum fun N hN => ?_
        rw [real_commonLinkIn_eq p hAT (mem_powerset.1 hN)]
        have h0 : 0 ≤ r ^ #N * (1 - r) ^ (#T - #N) := by
          have : 0 ≤ 1 - r := by linarith
          positivity
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ h0
        split_ifs with hNa
        · exact measureReal_le_one.trans (le_add_of_nonneg_right hB0)
        · rw [zero_add]
          exact hB N (not_le.1 hNa)
    _ ≤ Real.exp (a - #T * r / 2) + B := by
        rw [sum_add_distrib, ← sum_mul, sum_pow_mul_eq_add_pow, show r + (1 - r) = 1 by ring,
          one_pow, one_mul]
        linarith [sum_powerset_mul_ite_le T hr0 hr1 a]

/-- **Averaging over the random vertex set.** If `f ≤ 1`, and `f τ ≤ β` whenever more than `L`
vertices are kept, then the average of `f` over the vertex selection of `G(n; p₀, ·)` is at most
`e^{L − n p₀/2} + β`. -/
theorem sum_keepWeight_mul_le (p₀ : I) (f : (Fin n → Bool) → ℝ) (hf1 : ∀ τ, f τ ≤ 1) {L β : ℝ}
    (hβ0 : 0 ≤ β) (hβ : ∀ τ, L < #(kept τ) → f τ ≤ β) :
    ∑ τ : Fin n → Bool, (∏ w, keepWeight p₀ (τ w)) * f τ ≤
      Real.exp (L - n * p₀ / 2) + β := by
  have hle : ∀ τ : Fin n → Bool, f τ ≤
      (if (((univ.filter fun w => τ w ∈ ({true} : Finset Bool)).card : ℕ) : ℝ) ≤ L then 1
        else 0) + β := by
    intro τ
    have hk : kept τ = univ.filter fun w => τ w ∈ ({true} : Finset Bool) := by
      ext w
      simp [kept]
    split_ifs with h
    · linarith [hf1 τ]
    · rw [zero_add]
      exact hβ τ (by rw [hk]; exact not_le.1 h)
  calc ∑ τ : Fin n → Bool, (∏ w, keepWeight p₀ (τ w)) * f τ
      ≤ ∑ τ : Fin n → Bool, ((∏ w, keepWeight p₀ (τ w)) *
          (if (((univ.filter fun w => τ w ∈ ({true} : Finset Bool)).card : ℕ) : ℝ) ≤ L then 1
            else 0) + (∏ w, keepWeight p₀ (τ w)) * β) := by
        refine sum_le_sum fun τ _ => ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hle τ)
          (prod_nonneg fun w _ => keepWeight_nonneg _ _)
    _ ≤ Real.exp (L - n * p₀ / 2) + β := by
        rw [sum_add_distrib, ← sum_mul, sum_prod_keepWeight, one_mul]
        gcongr
        have := sum_prod_mul_ite_card_le_le (W := Fin n) (keepWeight p₀)
          (keepWeight_nonneg _) (sum_keepWeight _) {true} L
        simpa [keepWeight, Fintype.card_fin] using this

/-- There are at most `(d + 1) n^d` sets of at most `d` vertices in `Fin n`, `n ≥ 1`. -/
theorem card_filter_card_le {d : ℕ} (hn : 1 ≤ n) :
    (#((univ : Finset (Finset (Fin n))).filter fun A => #A ≤ d) : ℝ) ≤
      (d + 1) * (n : ℝ) ^ d := by
  have hsub : (univ : Finset (Finset (Fin n))).filter (fun A => #A ≤ d) ⊆
      (range (d + 1)).biUnion fun k => powersetCard k univ := by
    intro A hA
    simp only [mem_filter, mem_univ, true_and] at hA
    simp only [mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and]
    exact ⟨#A, by omega, rfl⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  have h2 : ∑ k ∈ range (d + 1), #(powersetCard k (univ : Finset (Fin n))) ≤
      ∑ _k ∈ range (d + 1), n ^ d := by
    refine sum_le_sum fun k hk => ?_
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact (Nat.choose_le_pow n k).trans
      (Nat.pow_le_pow_right hn (Nat.lt_succ_iff.1 (mem_range.1 hk)))
  rw [sum_const, card_range, smul_eq_mul] at h2
  have := h1.trans h2
  exact_mod_cast this

end Failure

/-! ### Corollary 19 -/

/-- **Corollary 19 of arXiv:2210.11316, in the polynomial regime.** If `n (p₀ p₁)^d ≥ n^c`
eventually for some `c > 0`, then with probability `1 − n^{-ω(1)}` the flag complex of the
two-parameter random graph `G(n; p₀, p₁)` on its random vertex set `S` is
`(d − 1)`-rationally homologically connected: `H̃_k(Ḡ[S]; ℚ) = 0` for every `k < d`. The
probability of failure, averaged over `S` as in the definition of `twoParam`, is
superpolynomially small. -/
theorem corollary_19 {d : ℕ} {c : ℝ} (hc : 0 < c) {p₀ p₁ : ℕ → I}
    (hp : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ c ≤ n * ((p₀ n : ℝ) * p₁ n) ^ d) :
    SuperPolySmall fun n => ∑ τ : Fin n → Bool, (∏ w, keepWeight (p₀ n) (τ w)) *
      (G(Fin n, p₁ n)).real
        {G | ¬ ∀ k < d, SetChain.HZero ℚ (SetChain.cliqueFaces G (kept τ)) k} := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine SuperPolySmall.zero.mono (Eventually.of_forall fun n => ?_)
    simp
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set ε : ℝ := 1 / (2 * d) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    rw [hε, div_lt_one (by positivity)]
    linarith
  have hεd : ε * d < 1 := by
    rw [hε, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    (eventually_binomialRandom_real_not_hasGap_le hε0 hε1 (by positivity : 0 < c / 2))
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (c / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  set C : ℝ := (d + 1) * (6 + 4 * Real.exp d) with hC
  refine (SuperPolySmall.pow_mul_exp_neg_rpow (c := 1 / 256) (ε := c) (by norm_num) hc C
    (by positivity) (d + 1)).mono ?_
  filter_upwards [hp, eventually_ge_atTop 1, hlim.eventually_ge_atTop 16,
    hlim.eventually_ge_atTop (4 * Real.sqrt M₀)] with n hpn hn1 hn16 hnM
  set q₀ : ℝ := (p₀ n : ℝ) with hq₀def
  set q₁ : ℝ := (p₁ n : ℝ) with hq₁def
  have hq₀ : 0 ≤ q₀ := (p₀ n).2.1
  have hq₀1 : q₀ ≤ 1 := (p₀ n).2.2
  have hq₁ : 0 ≤ q₁ := (p₁ n).2.1
  have hq₁1 : q₁ ≤ 1 := (p₁ n).2.2
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set X := (n : ℝ) * (q₀ * q₁) ^ d with hX
  have hhalf : (n : ℝ) ^ c = (n : ℝ) ^ (c / 2) * (n : ℝ) ^ (c / 2) := by
    rw [← Real.rpow_add (by linarith)]
    ring_nf
  have hXc : (n : ℝ) ^ c ≤ X := hpn
  have hX16 : 16 * (n : ℝ) ^ (c / 2) ≤ X := by
    have : 0 ≤ (n : ℝ) ^ (c / 2) := by positivity
    nlinarith
  have hXM : 16 * (M₀ : ℝ) ≤ X := by
    have h1 : (4 * Real.sqrt M₀) ^ 2 ≤ (n : ℝ) ^ c := by
      rw [hhalf, ← sq]
      gcongr
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
    linarith
  have hX0 : 0 ≤ X := by positivity
  -- `X ≤ n p₀ p₁^k` for `k ≤ d`
  have hXk : ∀ k ≤ d, X ≤ n * q₀ * q₁ ^ k := by
    intro k hk
    have h1 : (q₀ * q₁) ^ d ≤ q₀ * q₁ ^ d := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hq₀ hq₀1 (by omega)) (pow_nonneg hq₁ _)
    have h2 : q₀ * q₁ ^ d ≤ q₀ * q₁ ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq₁ hq₁1 hk) hq₀
    rw [hX, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  have hXn : X ≤ n * q₀ := by simpa using hXk 0 (Nat.zero_le _)
  set E := Real.exp (-(X / 256)) with hEdef
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE4 : Real.exp (-(X / 4)) ≤ E := Real.exp_le_exp.2 (by linarith)
  have hE16 : Real.exp (-(X / 16)) ≤ E := Real.exp_le_exp.2 (by linarith)
  set 𝒜 := (univ : Finset (Finset (Fin n))).filter fun A => #A ≤ d with h𝒜
  -- the failure event for one vertex selection
  have hfail : ∀ τ : Fin n → Bool,
      {G : SimpleGraph (Fin n) |
          ¬ ∀ k < d, SetChain.HZero ℚ (SetChain.cliqueFaces G (kept τ)) k} ⊆
        ⋃ A ∈ 𝒜, ({G | commonLinkIn G A (kept τ \ A) = ∅} ∪
          {G | #A < d ∧ ¬ Spectral.HasGap
            (G.induce (commonLinkIn G A (kept τ \ A) : Set (Fin n))) (1 - ε)}) := by
    intro τ G hG
    by_contra hcon
    refine hG (hZero_cliqueFaces_of_links hε0.le hεd (fun A hA => ?_) (fun A hA => ?_))
    · rw [nonempty_iff_ne_empty]
      intro he
      exact hcon (Set.mem_iUnion₂.2 ⟨A, mem_filter.2 ⟨mem_univ _, hA⟩, Or.inl he⟩)
    · by_contra hg
      exact hcon (Set.mem_iUnion₂.2 ⟨A, mem_filter.2 ⟨mem_univ _, hA.le⟩, Or.inr ⟨hA, hg⟩⟩)
  -- the bound for one set `A`
  have hAbound : ∀ A ∈ 𝒜, ∑ τ : Fin n → Bool, (∏ w, keepWeight (p₀ n) (τ w)) *
      ((G(Fin n, p₁ n)).real {G | commonLinkIn G A (kept τ \ A) = ∅} +
        (G(Fin n, p₁ n)).real {G | #A < d ∧ ¬ Spectral.HasGap
          (G.induce (commonLinkIn G A (kept τ \ A) : Set (Fin n))) (1 - ε)}) ≤
      (n : ℝ) * E + 4 * E + 2 * (Real.exp d * E) := by
    intro A hA
    have hAd : #A ≤ d := (mem_filter.1 hA).2
    have hXA := hXk #A hAd
    set L : ℝ := n * q₀ / 4 + #A with hL
    have hT : ∀ τ : Fin n → Bool, L < #(kept τ) → n * q₀ / 4 < #(kept τ \ A) := by
      intro τ hτ
      have h1 := le_card_sdiff A (kept τ)
      have h2 : #(kept τ) ≤ #(kept τ \ A) + #A := by omega
      have h3 : (#(kept τ) : ℝ) ≤ #(kept τ \ A) + #A := by exact_mod_cast h2
      rw [hL] at hτ
      linarith
    have hpow : 0 ≤ q₁ ^ #A := pow_nonneg hq₁ _
    -- no common neighbour
    have hP := sum_keepWeight_mul_le (p₀ n)
      (fun τ => (G(Fin n, p₁ n)).real {G | commonLinkIn G A (kept τ \ A) = ∅})
      (fun τ => measureReal_le_one) (L := L) (β := Real.exp (-(X / 4))) (Real.exp_pos _).le
      (fun τ hτ => by
        refine (real_commonLinkIn_eq_empty_le (p₁ n) disjoint_sdiff).trans
          (Real.exp_le_exp.2 ?_)
        have := hT τ hτ
        have h4 : n * q₀ / 4 * q₁ ^ #A ≤ #(kept τ \ A) * q₁ ^ #A :=
          mul_le_mul_of_nonneg_right this.le hpow
        nlinarith)
    -- no spectral gap
    have hG := sum_keepWeight_mul_le (p₀ n)
      (fun τ => (G(Fin n, p₁ n)).real {G | #A < d ∧ ¬ Spectral.HasGap
        (G.induce (commonLinkIn G A (kept τ \ A) : Set (Fin n))) (1 - ε)})
      (fun τ => measureReal_le_one) (L := L)
      (β := Real.exp (-(X / 16)) + ((n : ℝ) + 2) * E) (by positivity)
      (fun τ hτ => by
        by_cases hAd' : #A < d
        · have hset : {G : SimpleGraph (Fin n) | #A < d ∧ ¬ Spectral.HasGap
              (G.induce (commonLinkIn G A (kept τ \ A) : Set (Fin n))) (1 - ε)} =
              {G | ¬ Spectral.HasGap
                (G.induce (commonLinkIn G A (kept τ \ A) : Set (Fin n))) (1 - ε)} := by
            ext G
            simp [hAd']
          rw [hset]
          have hXk1 := hXk (#A + 1) hAd'
          have hTτ := hT τ hτ
          refine (real_not_hasGap_commonLinkIn_le (p₁ n) disjoint_sdiff
            (a := n * q₀ * q₁ ^ #A / 16) (B := ((n : ℝ) + 2) * E) (by positivity)
            fun N hN => ?_).trans ?_
          · -- one graph on more than `a` vertices
            have hNn : (#N : ℝ) ≤ n := by
              have := card_le_univ N
              rw [Fintype.card_fin] at this
              exact_mod_cast this
            have hNq : X / 16 ≤ #N * q₁ := by
              have h5 : n * q₀ * q₁ ^ #A / 16 * q₁ ≤ #N * q₁ :=
                mul_le_mul_of_nonneg_right hN.le hq₁
              rw [pow_succ] at hXk1
              nlinarith
            have hM : M₀ ≤ #N := by
              have : (M₀ : ℝ) < #N := by linarith
              exact_mod_cast this.le
            have hc2 : ((#N : ℕ) : ℝ) ^ (c / 2) ≤ #N * (p₁ n : ℝ) := by
              have h6 : ((#N : ℕ) : ℝ) ^ (c / 2) ≤ (n : ℝ) ^ (c / 2) :=
                Real.rpow_le_rpow (by positivity) hNn (by positivity)
              have h7 : (16 : ℝ) ≤ (n : ℝ) ^ (c / 2) := hn16
              linarith
            refine (binomialRandom_real_not_hasGap_induce_le (p₁ n) N (1 - ε)).trans
              ((hM₀ #N hM (p₁ n) hc2).trans ?_)
            refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
              (by positivity)
            rw [← hq₁def]
            linarith
          · -- the lower tail of the common neighbourhood
            have h8 : n * q₀ / 4 * q₁ ^ #A ≤ #(kept τ \ A) * q₁ ^ #A :=
              mul_le_mul_of_nonneg_right hTτ.le hpow
            have h9 : Real.exp (n * q₀ * q₁ ^ #A / 16 - #(kept τ \ A) * (p₁ n : ℝ) ^ #A / 2) ≤
                Real.exp (-(X / 16)) := by
              refine Real.exp_le_exp.2 ?_
              rw [← hq₁def]
              nlinarith
            linarith
        · have hset : {G : SimpleGraph (Fin n) | #A < d ∧ ¬ Spectral.HasGap
              (G.induce (commonLinkIn G A (kept τ \ A) : Set (Fin n))) (1 - ε)} = ∅ := by
            ext G
            simp [hAd']
          rw [hset, measureReal_empty]
          positivity)
    -- the vertex-selection term
    have hsel : Real.exp (L - n * (p₀ n : ℝ) / 2) ≤ Real.exp d * E := by
      rw [hEdef, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : (#A : ℝ) ≤ d := by exact_mod_cast hAd
      rw [hL, ← hq₀def]
      linarith
    simp only [mul_add, sum_add_distrib]
    linarith
  -- the sum over all sets `A`
  have hcard := card_filter_card_le (n := n) (d := d) hn1
  calc ∑ τ : Fin n → Bool, (∏ w, keepWeight (p₀ n) (τ w)) * (G(Fin n, p₁ n)).real
        {G | ¬ ∀ k < d, SetChain.HZero ℚ (SetChain.cliqueFaces G (kept τ)) k}
      ≤ ∑ τ : Fin n → Bool, (∏ w, keepWeight (p₀ n) (τ w)) *
          ∑ A ∈ 𝒜, ((G(Fin n, p₁ n)).real {G | commonLinkIn G A (kept τ \ A) = ∅} +
            (G(Fin n, p₁ n)).real {G | #A < d ∧ ¬ Spectral.HasGap
              (G.induce (commonLinkIn G A (kept τ \ A) : Set (Fin n))) (1 - ε)}) := by
        refine sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_
          (prod_nonneg fun w _ => keepWeight_nonneg _ _)
        refine (measureReal_mono (hfail τ) (measure_ne_top _ _)).trans
          ((measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun A _ => ?_))
        exact measureReal_union_le _ _
    _ = ∑ A ∈ 𝒜, ∑ τ : Fin n → Bool, (∏ w, keepWeight (p₀ n) (τ w)) *
          ((G(Fin n, p₁ n)).real {G | commonLinkIn G A (kept τ \ A) = ∅} +
            (G(Fin n, p₁ n)).real {G | #A < d ∧ ¬ Spectral.HasGap
              (G.induce (commonLinkIn G A (kept τ \ A) : Set (Fin n))) (1 - ε)}) := by
        simp_rw [mul_sum]
        exact sum_comm
    _ ≤ ∑ _A ∈ 𝒜, ((n : ℝ) * E + 4 * E + 2 * (Real.exp d * E)) := sum_le_sum hAbound
    _ = #𝒜 * ((n : ℝ) * E + 4 * E + 2 * (Real.exp d * E)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (d + 1) * (n : ℝ) ^ d * ((n : ℝ) * (6 + 4 * Real.exp d) * E) := by
        have hed : 0 ≤ Real.exp d := (Real.exp_pos _).le
        have h1 : (n : ℝ) * E + 4 * E + 2 * (Real.exp d * E) ≤
            (n : ℝ) * (6 + 4 * Real.exp d) * E := by
          have a1 := mul_le_mul_of_nonneg_right hn1' hE0
          have a2 := mul_le_mul_of_nonneg_right hn1' (mul_nonneg hed hE0)
          have a3 := mul_nonneg hed hE0
          rw [show (n : ℝ) * (6 + 4 * Real.exp d) * E =
            6 * ((n : ℝ) * E) + 4 * ((n : ℝ) * (Real.exp d * E)) by ring]
          linarith
        exact mul_le_mul hcard h1 (by positivity) (by positivity)
    _ ≤ C * (n : ℝ) ^ (d + 1) * Real.exp (-(1 / 256 * (n : ℝ) ^ c)) := by
        have hEle : E ≤ Real.exp (-(1 / 256 * (n : ℝ) ^ c)) :=
          Real.exp_le_exp.2 (by linarith)
        rw [hC, pow_succ]
        have : (0 : ℝ) ≤ (d + 1) * (n : ℝ) ^ d * ((n : ℝ) * (6 + 4 * Real.exp d)) := by
          positivity
        calc (d + 1) * (n : ℝ) ^ d * ((n : ℝ) * (6 + 4 * Real.exp d) * E)
            = (d + 1) * (n : ℝ) ^ d * ((n : ℝ) * (6 + 4 * Real.exp d)) * E := by ring
          _ ≤ (d + 1) * (n : ℝ) ^ d * ((n : ℝ) * (6 + 4 * Real.exp d)) *
              Real.exp (-(1 / 256 * (n : ℝ) ^ c)) := mul_le_mul_of_nonneg_left hEle this
          _ = _ := by ring

end RandomInvolution
