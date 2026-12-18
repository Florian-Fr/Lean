module

public import RandomInvolution.ZHomology

/-!
# Theorem 28 of arXiv:2210.11316, second part, for every `i`

`theorem_28_upper` (in `Theorem28.lean`) compares `f_i(Z̃)` with `f_{i−1}(Z̃)` when
`α (⌈i/2⌉ − 1) < 2`, where both face numbers concentrate around their expectations. This file
removes that hypothesis. Write `K = ⌈i/2⌉`.

* If `α (K − 1) > 2`, or `α (K − 1) = 2` and `i` is even, the expected number of faces with
  `i + 1` vertices tends to `0`, so with high probability `f_i(Z̃) = 0`
  (`whp_faceCount_eq_zero`).
* If `α (K − 1) = 2` and `i = 2K − 1`, write `K = k + 1`, so `α k = 2`. A face with `2k + 2`
  vertices contains a `(k + 1)`-clique (`faceCount_two_mul_add_two_eq_zero`); the number of
  faces with `2k + 2` vertices is bounded in expectation, and once there is a `(k + 1)`-clique
  `σ`, every `k`-clique separated from `σ` gives a face with `2k + 1` vertices
  (`splitCount_le_add_unsepCount`). There are about `n` cliques with `k` vertices
  (`splitCount_lower`), while the pairs of a `(k + 1)`-clique and a `k`-clique that are not
  separated number at most `C n^{1 − α/2}` in expectation (`integral_unsepCount_le_rpow`).
  This is `theorem_28_upper_boundary`.

`theorem_28_upper_all` is the second part of Theorem 28 for every `i ≥ 1`,
`theorem_28_upper_printed` its printed form (`1/(d + 1) < α`, `i ≥ 2d + 2`), and
`theorem_28_upper_Z_all` the same comparison for `Z(G)`.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace RandomInvolution

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Finset Filter TopComb
  TopComb.RandomGraph

variable {α : ℝ}

/-! ### Face numbers are natural numbers -/

theorem splitCount_eq_card {V : Type} [Fintype V] (k ℓ : ℕ) (G : SimpleGraph V) :
    splitCount k ℓ G = #((splitIdx V k ℓ).filter fun x => IsSplitFace G x.1 x.2) := by
  rw [splitCount, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : IsSplitFace G x.1 x.2
  · simp [splitEvent, h]
  · simp [splitEvent, h]

theorem faceCount_eq_zero_of_lt_one {V : Type} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    (h : faceCount m G < 1) : faceCount m G = 0 := by
  have hN : faceCount m G = ((∑ k ∈ range (m + 1),
      #((splitIdx V k (m - k)).filter fun x => IsSplitFace G x.1 x.2) : ℕ) : ℝ) := by
    rw [faceCount, Nat.cast_sum]
    exact sum_congr rfl fun k _ => splitCount_eq_card _ _ G
  rw [hN] at h ⊢
  have h1 : (∑ k ∈ range (m + 1),
      #((splitIdx V k (m - k)).filter fun x => IsSplitFace G x.1 x.2)) < 1 := by
    exact_mod_cast h
  rw [Nat.lt_one_iff.1 h1, Nat.cast_zero]

/-! ### Asymptotic helpers -/

/-- `n^A (n^{-α})^B = n^{A − α B}` for `n ≥ 1`. -/
theorem natCast_pow_mul_pw_pow (hα0 : 0 ≤ α) {n : ℕ} (hn : 1 ≤ n) (A B : ℕ) :
    (n : ℝ) ^ A * (pw α n : ℝ) ^ B = (n : ℝ) ^ ((A : ℝ) - α * B) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [pw_pow hα0 hn, ← Real.rpow_natCast, ← Real.rpow_add hn0]
  ring_nf

/-- `C n^e ≤ c n` for large `n`, if `e < 1` and `c > 0`. -/
theorem eventually_mul_rpow_le {C c e : ℝ} (hc : 0 < c) (he : e < 1) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ e ≤ c * n := by
  have hC : ∀ᶠ n : ℕ in atTop, |C| * (n : ℝ) ^ (-(1 - e)) ≤ c := by
    have h : Tendsto (fun n : ℕ => |C| * (n : ℝ) ^ (-(1 - e))) atTop (nhds 0) := by
      simpa using (tendsto_natCast_rpow_neg (by linarith : 0 < 1 - e)).const_mul |C|
    exact h.eventually (ge_mem_nhds hc)
  filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 : (n : ℝ) ^ e = (n : ℝ) ^ (-(1 - e)) * n := by
    have := Real.rpow_add hn0 (-(1 - e)) 1
    rw [Real.rpow_one, show -(1 - e) + 1 = e by ring] at this
    exact this
  calc C * (n : ℝ) ^ e ≤ |C| * (n : ℝ) ^ e :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hn0.le _)
    _ = |C| * (n : ℝ) ^ (-(1 - e)) * n := by rw [h1]; ring
    _ ≤ c * n := mul_le_mul_of_nonneg_right hn hn0.le

/-- **Markov's inequality, with high probability.** A nonnegative random variable `X_n` with
`E X_n ≤ A_n` satisfies `X_n ≤ n^δ A_n` with high probability, for every `δ > 0`. -/
theorem whp_le_of_integral_le {X : ∀ n, SimpleGraph (Fin n) → ℝ} {A : ℕ → ℝ}
    (hX0 : ∀ n G, 0 ≤ X n G) (hXi : ∀ n, Integrable (X n) (G(Fin n, pw α n)))
    (hA : ∀ᶠ n in atTop, 0 < A n ∧ ∫ G, X n G ∂(G(Fin n, pw α n)) ≤ A n) {δ : ℝ}
    (hδ : 0 < δ) :
    WHP (pw α) fun n G => X n G ≤ (n : ℝ) ^ δ * A n := by
  rw [whp_iff_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_natCast_rpow_neg hδ) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hA, eventually_ge_atTop 1] with n hAn hn1
  obtain ⟨hA0, hAX⟩ := hAn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set T := (n : ℝ) ^ δ * A n with hT
  have hTpos : 0 < T := by positivity
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := G(Fin n, pw α n))
    (Eventually.of_forall fun G => hX0 n G) (hXi n) T
  calc (G(Fin n, pw α n)).real {G | ¬ X n G ≤ T}
      ≤ (G(Fin n, pw α n)).real {G | T ≤ X n G} :=
        measureReal_mono (fun G hG => le_of_lt (not_le.1 hG)) (measure_ne_top _ _)
    _ ≤ A n / T := by
        rw [le_div_iff₀ hTpos, mul_comm]; exact hmk.trans hAX
    _ = (n : ℝ) ^ (-δ) := by
        rw [Real.rpow_neg hn0.le, hT]; field_simp

/-! ### No faces where the expected number tends to `0` -/

/-- If `m < α · bal m`, then with high probability `Z̃(G)` has no face with `m` vertices,
`G ∼ G(n, n^{-α})`: by Markov's inequality, the expected number is at most
`(m + 1) n^{m − α bal m} → 0`. -/
theorem whp_faceCount_eq_zero (hα0 : 0 < α) {m : ℕ} (hm : (m : ℝ) < α * bal m) :
    WHP (pw α) fun _ G => faceCount m G = 0 := by
  set δ := (α * bal m - m) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hev : ∀ᶠ n : ℕ in atTop, ((m : ℝ) + 1) * (n : ℝ) ^ (-δ) < 1 := by
    have h : Tendsto (fun n : ℕ => ((m : ℝ) + 1) * (n : ℝ) ^ (-δ)) atTop (nhds 0) := by
      simpa using (tendsto_natCast_rpow_neg hδ0).const_mul ((m : ℝ) + 1)
    exact h.eventually (gt_mem_nhds one_pos)
  refine ((faceCount_upper hα0 m hδ0).and
    (whp_of_eventually (hev.and (eventually_ge_atTop 1)))).mono ?_
  rintro n G ⟨hG, hlt, hn1⟩
  refine faceCount_eq_zero_of_lt_one (hG.trans_lt (lt_of_eq_of_lt ?_ hlt))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  calc (n : ℝ) ^ δ * ((m + 1) * (n : ℝ) ^ m * (pw α n : ℝ) ^ bal m)
      = ((m : ℝ) + 1) * ((n : ℝ) ^ δ * ((n : ℝ) ^ m * (pw α n : ℝ) ^ bal m)) := by ring
    _ = ((m : ℝ) + 1) * (n : ℝ) ^ (-δ) := by
        rw [natCast_pow_mul_pw_pow hα0.le hn1, ← Real.rpow_add hn0,
          show δ + ((m : ℝ) - α * (bal m : ℕ)) = -δ by rw [hδ]; ring]

/-! ### The boundary case `α k = 2`, `i = 2k + 1` -/

section Boundary

variable {V : Type} [Fintype V]

variable (V) in
/-- The pairs of a `(k + 1)`-set and a `k`-set, each as an element of `splitIdx` with empty
second part. -/
def unsepIdx (k : ℕ) : Finset ((Finset V × Finset V) × (Finset V × Finset V)) :=
  splitIdx V (k + 1) 0 ×ˢ splitIdx V k 0

/-- `z.1.1` and `z.2.1` are cliques of `G` that are not separated: they meet, or an edge joins
them. -/
def unsepEvent (z : (Finset V × Finset V) × (Finset V × Finset V)) : Set (SimpleGraph V) :=
  {G | G.IsClique (z.1.1 : Set V) ∧ G.IsClique (z.2.1 : Set V) ∧ ¬ Sep G z.1.1 z.2.1}

/-- The number of pairs of a `(k + 1)`-clique and a `k`-clique of `G` that are not separated. -/
def unsepCount (k : ℕ) (G : SimpleGraph V) : ℝ :=
  ∑ z ∈ unsepIdx V k, (unsepEvent z).indicator 1 G

theorem unsepCount_eq_card (k : ℕ) (G : SimpleGraph V) :
    unsepCount k G = #((unsepIdx V k).filter fun z => G ∈ unsepEvent z) := by
  rw [unsepCount, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : G ∈ unsepEvent z
  · simp [h]
  · simp [h]

theorem unsepCount_nonneg (k : ℕ) (G : SimpleGraph V) : 0 ≤ unsepCount k G :=
  sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem integrable_unsepCount (p : I) (k : ℕ) :
    Integrable (unsepCount (V := V) k) (G(V, p)) :=
  (memLp_finsetSum _ fun _ _ =>
    (memLp_const (1 : ℝ)).indicator (measurableSet_simpleGraph _).nullMeasurableSet).integrable
    one_le_two

/-- **One clique gives many faces.** If `Q` is a `(k + 1)`-clique, then every `k`-clique
separated from `Q` gives the face `Q ⊔ U` of split `(k + 1, k)`; the other `k`-cliques form
unseparated pairs with `Q`. -/
theorem splitCount_le_add_unsepCount (k : ℕ) {G : SimpleGraph V} {Q : Finset V}
    (hQ : #Q = k + 1) (hcl : G.IsClique (Q : Set V)) :
    splitCount k 0 G ≤ splitCount (k + 1) k G + unsepCount k G := by
  rw [splitCount_eq_card, splitCount_eq_card, unsepCount_eq_card]
  have hsplit := card_filter_add_card_filter_not
    (s := (splitIdx V k 0).filter fun y => IsSplitFace G y.1 y.2) (fun y => Sep G Q y.1)
  have h1 : #(((splitIdx V k 0).filter fun y => IsSplitFace G y.1 y.2).filter
        fun y => Sep G Q y.1) ≤
      #((splitIdx V (k + 1) k).filter fun x => IsSplitFace G x.1 x.2) := by
    refine card_le_card_of_injOn (fun y => (Q, y.1)) ?_ ?_
    · intro y hy
      simp only [mem_coe, mem_filter, mem_splitIdx] at hy
      obtain ⟨⟨⟨hy1, -, -⟩, hface⟩, hsep⟩ := hy
      simp only [mem_coe, mem_filter, mem_splitIdx]
      exact ⟨⟨hQ, hy1, hsep.1⟩, hcl, hface.1, hsep⟩
    · intro y hy y' hy' h
      simp only [mem_coe, mem_filter, mem_splitIdx] at hy hy'
      have e1 : y.1 = y'.1 := (Prod.mk.inj h).2
      have e2 : y.2 = y'.2 := by
        rw [card_eq_zero.1 hy.1.1.2.1, card_eq_zero.1 hy'.1.1.2.1]
      exact Prod.ext e1 e2
  have h2 : #(((splitIdx V k 0).filter fun y => IsSplitFace G y.1 y.2).filter
        fun y => ¬ Sep G Q y.1) ≤
      #((unsepIdx V k).filter fun z => G ∈ unsepEvent z) := by
    refine card_le_card_of_injOn (fun y => ((Q, ∅), y)) ?_ ?_
    · intro y hy
      simp only [mem_coe, mem_filter] at hy
      obtain ⟨⟨hy, hface⟩, hsep⟩ := hy
      simp only [mem_coe, mem_filter, unsepIdx, mem_product]
      exact ⟨⟨mem_splitIdx.2 ⟨hQ, card_empty, disjoint_empty_right Q⟩, hy⟩, hcl, hface.1, hsep⟩
    · intro y _ y' _ h
      exact (Prod.mk.inj h).2
  have : #((splitIdx V k 0).filter fun y => IsSplitFace G y.1 y.2) ≤
      #((splitIdx V (k + 1) k).filter fun x => IsSplitFace G x.1 x.2) +
        #((unsepIdx V k).filter fun z => G ∈ unsepEvent z) := by omega
  exact_mod_cast this

/-- **Without a `(k + 1)`-clique there is no face with `2k + 2` vertices**: one of its two parts
has at least `k + 1` vertices and is a clique. -/
theorem faceCount_two_mul_add_two_eq_zero {k : ℕ} {G : SimpleGraph V}
    (h : ∀ T : Finset V, #T = k + 1 → ¬ G.IsClique (T : Set V)) :
    faceCount (2 * k + 2) G = 0 := by
  rw [faceCount]
  refine sum_eq_zero fun a ha => ?_
  rw [splitCount_eq_card, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  intro x hx hface
  obtain ⟨h1, h2, -⟩ := mem_splitIdx.1 hx
  have ha' : a ≤ 2 * k + 2 := Nat.lt_succ_iff.1 (mem_range.1 ha)
  rcases le_total (k + 1) a with hka | hak
  · obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (s := x.1) (n := k + 1) (by omega)
    exact h T hTc (SimpleGraph.IsClique.subset (coe_subset.2 hT) hface.1)
  · obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (s := x.2) (n := k + 1) (by omega)
    exact h T hTc (SimpleGraph.IsClique.subset (coe_subset.2 hT) hface.2.1)

omit [Fintype V] in
theorem card_samePairs_add (P U : Finset V) :
    #(samePairs P U) + (#(P ∩ U)).choose 2 = (#P).choose 2 + (#U).choose 2 := by
  rw [samePairs, ← card_pairsIn (P ∩ U), ← pairsIn_inter, card_union_add_card_inter,
    card_pairsIn, card_pairsIn]

/-- Two cliques: all pairs inside them are edges. -/
theorem real_unsepEvent_le (p : I) (z : (Finset V × Finset V) × (Finset V × Finset V)) :
    (G(V, p)).real (unsepEvent z) ≤ (p : ℝ) ^ #(samePairs z.1.1 z.2.1) := by
  refine le_of_le_of_eq (measureReal_mono ?_ (measure_ne_top _ _))
    (real_forall_mem_edgeSet p (A := samePairs z.1.1 z.2.1)
      fun e he => not_isDiag_of_mem_pairsIn (samePairs_subset he))
  intro G hG e he
  obtain ⟨h1, h2, -⟩ := hG
  induction e using Sym2.ind with
  | _ a b =>
    rcases mem_union.1 he with h | h <;> obtain ⟨ha, hb, hab⟩ := mk_mem_pairsIn.1 h
    · exact h1 ha hb hab
    · exact h2 ha hb hab

/-- Two disjoint cliques that are not separated: in addition, some pair between them is an
edge. -/
theorem real_unsepEvent_le_of_disjoint (p : I)
    {z : (Finset V × Finset V) × (Finset V × Finset V)} (hd : Disjoint z.1.1 z.2.1) :
    (G(V, p)).real (unsepEvent z) ≤
      #(crossPairs z.1.1 z.2.1) * (p : ℝ) ^ (#(samePairs z.1.1 z.2.1) + 1) := by
  have hsub : unsepEvent z ⊆ ⋃ e ∈ crossPairs z.1.1 z.2.1,
      {G : SimpleGraph V | ∀ e' ∈ insert e (samePairs z.1.1 z.2.1), e' ∈ G.edgeSet} := by
    intro G hG
    obtain ⟨h1, h2, hns⟩ := hG
    have hex : ∃ a ∈ z.1.1, ∃ b ∈ z.2.1, G.Adj a b := by
      by_contra hcon
      push Not at hcon
      exact hns ⟨hd, fun a ha b hb => hcon a ha b hb⟩
    obtain ⟨a, ha, b, hb, hab⟩ := hex
    refine Set.mem_biUnion (x := s(a, b)) (mk_mem_crossPairs.2 (Or.inl ⟨ha, hb⟩)) ?_
    intro e' he'
    rcases mem_insert.1 he' with rfl | he'
    · exact hab
    · induction e' using Sym2.ind with
      | _ a' b' =>
        rcases mem_union.1 he' with h | h <;> obtain ⟨ha', hb', hab'⟩ := mk_mem_pairsIn.1 h
        · exact h1 ha' hb' hab'
        · exact h2 ha' hb' hab'
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun e he => le_of_eq ?_
  have hnot : e ∉ samePairs z.1.1 z.2.1 := fun h =>
    Finset.disjoint_left.1 (disjoint_samePairs_crossPairs hd) h he
  rw [real_forall_mem_edgeSet p ?_, card_insert_of_notMem hnot]
  intro e' he'
  rcases mem_insert.1 he' with rfl | he'
  · exact not_isDiag_of_mem_pairsIn (crossPairs_subset_pairsIn hd he)
  · exact not_isDiag_of_mem_pairsIn (samePairs_subset he')

/-- The bound for one pair, by the size `j` of the intersection. -/
def unsepBound (p : I) (k j : ℕ) : ℝ :=
  if j = 0 then ((k + 1) * (k + 1) : ℝ) * (p : ℝ) ^ ((k + 1).choose 2 + k.choose 2 + 1)
  else (p : ℝ) ^ ((k + 1).choose 2 + k.choose 2 - j.choose 2)

theorem real_unsepEvent_le_unsepBound (p : I) {k : ℕ}
    {z : (Finset V × Finset V) × (Finset V × Finset V)} (hz : z ∈ unsepIdx V k) :
    (G(V, p)).real (unsepEvent z) ≤ unsepBound p k #(z.1.1 ∩ (z.2.1 ∪ z.2.2)) := by
  obtain ⟨hx, hy⟩ := mem_product.1 hz
  obtain ⟨hx1, -, -⟩ := mem_splitIdx.1 hx
  obtain ⟨hy1, hy2, -⟩ := mem_splitIdx.1 hy
  rw [card_eq_zero.1 hy2, union_empty]
  have hsame := card_samePairs_add z.1.1 z.2.1
  rw [hx1, hy1] at hsame
  unfold unsepBound
  split_ifs with hj
  · have hd : Disjoint z.1.1 z.2.1 := by
      rw [Finset.disjoint_iff_inter_eq_empty]; exact card_eq_zero.1 hj
    refine (real_unsepEvent_le_of_disjoint p hd).trans ?_
    rw [card_crossPairs hd, hx1, hy1]
    have hs : #(samePairs z.1.1 z.2.1) = (k + 1).choose 2 + k.choose 2 := by
      rw [hj] at hsame; simpa using hsame
    rw [hs]
    have hp : (0 : ℝ) ≤ (p : ℝ) ^ ((k + 1).choose 2 + k.choose 2 + 1) := pow_nonneg p.2.1 _
    push_cast
    nlinarith
  · refine (real_unsepEvent_le p z).trans (le_of_eq ?_)
    congr 1
    omega

/-- **The expected number of unseparated pairs**, by the size `j` of the intersection. -/
theorem integral_unsepCount_le (p : I) (k : ℕ) :
    ∫ G, unsepCount k G ∂(G(V, p)) ≤
      ∑ j ∈ range (k + 1), (Fintype.card V : ℝ) ^ (k + 1) *
        ((4 ^ (k + 1) * (2 * Fintype.card V) ^ (k - j) : ℕ) : ℝ) * unsepBound p k j := by
  rw [show (fun G => unsepCount k G) =
      fun G => ∑ z ∈ unsepIdx V k, (unsepEvent z).indicator (1 : SimpleGraph V → ℝ) G from rfl,
    PaperLib.ProbabilityTheory.integral_sum_indicator_one _ _ _
      (fun _ _ => measurableSet_simpleGraph _), unsepIdx, sum_product]
  have hb0 : ∀ j, 0 ≤ unsepBound p k j := by
    intro j; unfold unsepBound
    split_ifs
    · exact mul_nonneg (by positivity) (pow_nonneg p.2.1 _)
    · exact pow_nonneg p.2.1 _
  have hrow : ∀ x ∈ splitIdx V (k + 1) 0,
      ∑ y ∈ splitIdx V k 0, (G(V, p)).real (unsepEvent (x, y)) ≤
        ∑ j ∈ range (k + 1), ((4 ^ (k + 1) * (2 * Fintype.card V) ^ (k - j) : ℕ) : ℝ) *
          unsepBound p k j := by
    intro x hx
    obtain ⟨hx1, -, -⟩ := mem_splitIdx.1 hx
    have hmaps : ∀ y ∈ splitIdx V k 0, #(x.1 ∩ (y.1 ∪ y.2)) ∈ range (k + 1) := by
      intro y hy
      obtain ⟨hy1, hy2, -⟩ := mem_splitIdx.1 hy
      have := card_le_card (inter_subset_right (s₁ := x.1) (s₂ := y.1 ∪ y.2))
      have hu : #(y.1 ∪ y.2) ≤ k := by
        rw [card_eq_zero.1 hy2, union_empty, hy1]
      exact mem_range.2 (by omega)
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_le_sum fun j _ => ?_
    calc ∑ y ∈ (splitIdx V k 0).filter (fun y => #(x.1 ∩ (y.1 ∪ y.2)) = j),
          (G(V, p)).real (unsepEvent (x, y))
        ≤ ∑ _y ∈ (splitIdx V k 0).filter (fun y => #(x.1 ∩ (y.1 ∪ y.2)) = j),
            unsepBound p k j := by
          refine sum_le_sum fun y hy => ?_
          obtain ⟨hy, hyj⟩ := mem_filter.1 hy
          have := real_unsepEvent_le_unsepBound p (z := (x, y)) (mem_product.2 ⟨hx, hy⟩)
          simpa [hyj] using this
      _ ≤ ((4 ^ (k + 1) * (2 * Fintype.card V) ^ (k - j) : ℕ) : ℝ) * unsepBound p k j := by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (hb0 j)
          have := card_splitIdx_inter_eq_le (V := V) k 0 j x.1
          rw [hx1, add_zero] at this
          exact_mod_cast this
  calc ∑ x ∈ splitIdx V (k + 1) 0, ∑ y ∈ splitIdx V k 0, (G(V, p)).real (unsepEvent (x, y))
      ≤ ∑ _x ∈ splitIdx V (k + 1) 0, ∑ j ∈ range (k + 1),
          ((4 ^ (k + 1) * (2 * Fintype.card V) ^ (k - j) : ℕ) : ℝ) * unsepBound p k j :=
        sum_le_sum hrow
    _ ≤ (Fintype.card V : ℝ) ^ (k + 1) * ∑ j ∈ range (k + 1),
          ((4 ^ (k + 1) * (2 * Fintype.card V) ^ (k - j) : ℕ) : ℝ) * unsepBound p k j := by
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_
          (sum_nonneg fun j _ => mul_nonneg (by positivity) (hb0 j))
        have := card_splitIdx_le (V := V) (k + 1) 0
        rwa [add_zero] at this
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => by ring

theorem two_mul_choose_two_real (j : ℕ) : 2 * (j.choose 2 : ℝ) = j * j - j := by
  have h := two_mul_choose_two_add j
  have h' : ((2 * j.choose 2 + j : ℕ) : ℝ) = ((j * j : ℕ) : ℝ) := by rw [h]
  push_cast at h'
  linarith

/-- With `α k = 2`, the expected number of unseparated pairs is at most `C n^{1 − α/2}`. -/
theorem integral_unsepCount_le_rpow (hα0 : 0 < α) {k : ℕ} (hαk : α * k = 2) {n : ℕ}
    (hn : 1 ≤ n) :
    ∫ G, unsepCount k G ∂(G(Fin n, pw α n)) ≤
      ((k + 1) * 8 ^ (k + 1) * ((k + 1) * (k + 1)) : ℝ) * (n : ℝ) ^ (1 - α / 2) := by
  refine (integral_unsepCount_le (pw α n) k).trans ?_
  rw [Fintype.card_fin]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 2 * (((k + 1).choose 2 + k.choose 2 : ℕ) : ℝ) = 2 * ((k : ℝ) * k) := by
    push_cast
    rw [mul_add, two_mul_choose_two_real, two_mul_choose_two_real]
    push_cast; ring
  have hterm : ∀ j ∈ range (k + 1), (n : ℝ) ^ (k + 1) *
      ((4 ^ (k + 1) * (2 * n) ^ (k - j) : ℕ) : ℝ) * unsepBound (pw α n) k j ≤
      (8 ^ (k + 1) * ((k + 1) * (k + 1)) : ℝ) * (n : ℝ) ^ (1 - α / 2) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have h42 : ((4 ^ (k + 1) * 2 ^ (k - j) : ℕ) : ℝ) ≤ 8 ^ (k + 1) := by
      have : 4 ^ (k + 1) * 2 ^ (k - j) ≤ 8 ^ (k + 1) := by
        calc 4 ^ (k + 1) * 2 ^ (k - j) ≤ 4 ^ (k + 1) * 2 ^ (k + 1) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
          _ = 8 ^ (k + 1) := by rw [← mul_pow]; norm_num
      exact_mod_cast this
    have hsplit : (n : ℝ) ^ (k + 1) * ((4 ^ (k + 1) * (2 * n) ^ (k - j) : ℕ) : ℝ) =
        ((4 ^ (k + 1) * 2 ^ (k - j) : ℕ) : ℝ) * (n : ℝ) ^ (k + 1 + (k - j)) := by
      push_cast; rw [mul_pow, pow_add]; ring
    rw [hsplit]
    unfold unsepBound
    split_ifs with hj0
    · subst hj0
      rw [Nat.sub_zero]
      have he : (n : ℝ) ^ (k + 1 + k) * (pw α n : ℝ) ^ ((k + 1).choose 2 + k.choose 2 + 1) ≤
          (n : ℝ) ^ (1 - α / 2) := by
        rw [natCast_pow_mul_pw_pow hα0.le hn]
        refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
        push_cast at hs ⊢
        nlinarith
      have hk0 : (0 : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) := by positivity
      calc ((4 ^ (k + 1) * 2 ^ k : ℕ) : ℝ) * (n : ℝ) ^ (k + 1 + k) *
            (((k : ℝ) + 1) * ((k : ℝ) + 1) *
              (pw α n : ℝ) ^ ((k + 1).choose 2 + k.choose 2 + 1))
          = ((4 ^ (k + 1) * 2 ^ k : ℕ) : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 1)) *
              ((n : ℝ) ^ (k + 1 + k) *
                (pw α n : ℝ) ^ ((k + 1).choose 2 + k.choose 2 + 1)) := by ring
        _ ≤ 8 ^ (k + 1) * (((k : ℝ) + 1) * ((k : ℝ) + 1)) * (n : ℝ) ^ (1 - α / 2) := by
            have hP : 0 ≤ (n : ℝ) ^ (k + 1 + k) *
                (pw α n : ℝ) ^ ((k + 1).choose 2 + k.choose 2 + 1) := by
              have := pw_nonneg α n
              positivity
            have h42' : ((4 ^ (k + 1) * 2 ^ k : ℕ) : ℝ) ≤ 8 ^ (k + 1) := by simpa using h42
            exact mul_le_mul (mul_le_mul_of_nonneg_right h42' hk0) he hP (by positivity)
    · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.2 hj0
      have hcj : j.choose 2 ≤ (k + 1).choose 2 + k.choose 2 :=
        (Nat.choose_le_choose 2 (by omega : j ≤ k + 1)).trans (Nat.le_add_right _ _)
      have he : (n : ℝ) ^ (k + 1 + (k - j)) *
          (pw α n : ℝ) ^ ((k + 1).choose 2 + k.choose 2 - j.choose 2) ≤
          (n : ℝ) ^ (1 - α / 2) := by
        rw [natCast_pow_mul_pw_pow hα0.le hn]
        refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
        have hcj2 := two_mul_choose_two_real j
        have hαj : α * j ≤ 2 := by
          rw [← hαk]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hjk) hα0.le
        have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
        rw [Nat.cast_sub hcj, Nat.cast_add (k + 1), Nat.cast_sub hjk]
        push_cast at hs ⊢
        nlinarith [mul_le_mul_of_nonneg_right hαj (by linarith : (0 : ℝ) ≤ j),
          mul_nonneg hα0.le (by linarith : (0 : ℝ) ≤ j - 1)]
      have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) := by nlinarith [k.cast_nonneg (α := ℝ)]
      calc ((4 ^ (k + 1) * 2 ^ (k - j) : ℕ) : ℝ) * (n : ℝ) ^ (k + 1 + (k - j)) *
            (pw α n : ℝ) ^ ((k + 1).choose 2 + k.choose 2 - j.choose 2)
          = ((4 ^ (k + 1) * 2 ^ (k - j) : ℕ) : ℝ) * ((n : ℝ) ^ (k + 1 + (k - j)) *
              (pw α n : ℝ) ^ ((k + 1).choose 2 + k.choose 2 - j.choose 2)) := by ring
        _ ≤ 8 ^ (k + 1) * (n : ℝ) ^ (1 - α / 2) := by
            have hP : 0 ≤ (n : ℝ) ^ (k + 1 + (k - j)) *
                (pw α n : ℝ) ^ ((k + 1).choose 2 + k.choose 2 - j.choose 2) := by
              have := pw_nonneg α n
              positivity
            exact mul_le_mul h42 he hP (by positivity)
        _ ≤ 8 ^ (k + 1) * (((k : ℝ) + 1) * ((k : ℝ) + 1)) * (n : ℝ) ^ (1 - α / 2) := by
            have : (0 : ℝ) ≤ 8 ^ (k + 1) * (n : ℝ) ^ (1 - α / 2) := by positivity
            nlinarith
  calc ∑ j ∈ range (k + 1), (n : ℝ) ^ (k + 1) *
        ((4 ^ (k + 1) * (2 * n) ^ (k - j) : ℕ) : ℝ) * unsepBound (pw α n) k j
      ≤ ∑ _j ∈ range (k + 1),
          (8 ^ (k + 1) * ((k + 1) * (k + 1)) : ℝ) * (n : ℝ) ^ (1 - α / 2) := sum_le_sum hterm
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- **Theorem 28, second part, at the boundary `α k = 2`, `i = 2k + 1`** (with high
probability). For every `γ < 1 = α ⌊i/2⌋ − 1`, with high probability
`n^γ f_{2k+1}(Z̃) ≤ f_{2k}(Z̃)`, `Z̃ = Z̃(G)`, `G ∼ G(n, n^{-α})`; here
`f_{2k+1} = faceCount (2k + 2)` and `f_{2k} = faceCount (2k + 1)`. -/
theorem theorem_28_upper_boundary (hα0 : 0 < α) {k : ℕ} (hk : 1 ≤ k) (hαk : α * k = 2)
    {γ : ℝ} (hγ : γ < 1) :
    WHP (pw α) fun n G => (n : ℝ) ^ γ * faceCount (2 * k + 2) G ≤ faceCount (2 * k + 1) G := by
  set δ := min (1 - γ) (α / 2) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; exact half_pos (lt_min (by linarith) (by linarith))
  have hδ1 : γ + δ < 1 := by
    have := min_le_left (1 - γ) (α / 2); rw [hδ]; linarith
  have hδ2 : 1 - α / 2 + δ < 1 := by
    have := min_le_right (1 - γ) (α / 2); rw [hδ]; linarith
  set C₁ : ℝ := (k + 1) * 8 ^ (k + 1) * ((k + 1) * (k + 1)) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  -- the unseparated pairs, by Markov's inequality
  have hU := whp_le_of_integral_le (α := α) (X := fun n G => unsepCount k G)
    (A := fun n => C₁ * (n : ℝ) ^ (1 - α / 2)) (fun n G => unsepCount_nonneg k G)
    (fun n => integrable_unsepCount _ k)
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      exact ⟨by positivity, integral_unsepCount_le_rpow hα0 hαk hn1⟩) hδ0
  -- the faces with `2k + 2` vertices, by Markov's inequality
  have hF := faceCount_upper hα0 (2 * k + 2) hδ0
  -- the `k`-cliques, by the second moment
  have hM := splitCount_lower hα0 (k := k) (ℓ := 0) (K := k) le_rfl (Nat.zero_le _) (by omega)
    (by nlinarith)
  set c : ℝ := 1 / (4 * 4 ^ (k + 0) * (k.factorial * (0 : ℕ).factorial)) with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have hev := (eventually_mul_rpow_le (C := C₁) (c := c / 2) (half_pos hc0) hδ2).and
    ((eventually_mul_rpow_le (C := ((2 * k + 2 : ℕ) : ℝ) + 1) (c := c / 2) (half_pos hc0)
      hδ1).and (eventually_ge_atTop 1))
  refine (((hU.and hF).and hM).and (whp_of_eventually hev)).mono ?_
  rintro n G ⟨⟨⟨hUn, hFn⟩, hMn⟩, h1, h2, hn1⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hγ0 : 0 ≤ (n : ℝ) ^ γ := Real.rpow_nonneg hn0.le _
  by_cases hcl : ∃ T : Finset (Fin n), #T = k + 1 ∧ G.IsClique (T : Set (Fin n))
  · obtain ⟨Q, hQ, hQc⟩ := hcl
    -- `f_{2k} ≥ #(k-cliques) − #(unseparated pairs) ≥ c n − c n / 2`
    have hface : splitCount (k + 1) k G ≤ faceCount (2 * k + 1) G := by
      have := splitCount_le_faceCount (k := k + 1) (m := 2 * k + 1) (by omega) G
      rwa [show 2 * k + 1 - (k + 1) = k by omega] at this
    have hlow := splitCount_le_add_unsepCount k hQ hQc
    have hMn' : c * n ≤ splitCount k 0 G := by
      refine le_trans (le_of_eq ?_) hMn
      rw [mul_assoc, natCast_pow_mul_pw_pow hα0.le hn1]
      congr 1
      have e1 := two_mul_choose_two_real k
      have h1 : ((k + 0 : ℕ) : ℝ) - α * ((k.choose 2 + Nat.choose 0 2 : ℕ) : ℝ) = 1 := by
        rw [show Nat.choose 0 2 = 0 from rfl, add_zero, add_zero]
        linear_combination (-(α / 2)) * e1 - (((k : ℝ) - 1) / 2) * hαk
      rw [h1, Real.rpow_one]
    have hUn' : unsepCount k G ≤ C₁ * (n : ℝ) ^ (1 - α / 2 + δ) := by
      refine hUn.trans (le_of_eq ?_)
      rw [Real.rpow_add hn0]; ring
    -- `f_{2k+1} ≤ n^δ (2k + 3)`
    have hFn' : faceCount (2 * k + 2) G ≤ (n : ℝ) ^ δ * (((2 * k + 2 : ℕ) : ℝ) + 1) := by
      refine hFn.trans (le_of_eq ?_)
      rw [mul_assoc (((2 * k + 2 : ℕ) : ℝ) + 1), natCast_pow_mul_pw_pow hα0.le hn1]
      have hb : (2 * k + 2 : ℕ) - α * (bal (2 * k + 2) : ℝ) = 0 := by
        have hbal : bal (2 * k + 2) = (k + 1).choose 2 + (k + 1).choose 2 := by
          simp only [bal, show (2 * k + 2 + 1) / 2 = k + 1 by omega,
            show (2 * k + 2) / 2 = k + 1 by omega]
        rw [hbal]
        have := two_mul_choose_two_real (k + 1)
        push_cast at this ⊢
        nlinarith
      rw [hb, Real.rpow_zero, mul_one]
    calc (n : ℝ) ^ γ * faceCount (2 * k + 2) G
        ≤ (n : ℝ) ^ γ * ((n : ℝ) ^ δ * (((2 * k + 2 : ℕ) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hFn' hγ0
      _ = (((2 * k + 2 : ℕ) : ℝ) + 1) * (n : ℝ) ^ (γ + δ) := by
          rw [Real.rpow_add hn0]; ring
      _ ≤ c / 2 * n := h2
      _ ≤ c * n - C₁ * (n : ℝ) ^ (1 - α / 2 + δ) := by linarith
      _ ≤ faceCount (2 * k + 1) G := by linarith
  · push Not at hcl
    rw [faceCount_two_mul_add_two_eq_zero fun T hT => hcl T hT, mul_zero]
    exact faceCount_nonneg _ _

end Boundary

/-! ### Theorem 28, second part -/

/-- **Theorem 28, second part, for every `i ≥ 1`** (with high probability). For every
`γ < α ⌊i/2⌋ − 1`, with high probability `n^γ f_i(Z̃) ≤ f_{i−1}(Z̃)` for `Z̃ = Z̃(G)`,
`G ∼ G(n, n^{-α})`; here `f_{i−1} = faceCount i` and `f_i = faceCount (i + 1)`. Unlike
`theorem_28_upper`, there is no condition on `α (⌈i/2⌉ − 1)`. -/
theorem theorem_28_upper_all (hα0 : 0 < α) {i : ℕ} (hi : 1 ≤ i) {γ : ℝ}
    (hγ : γ < α * (i / 2 : ℕ) - 1) :
    WHP (pw α) fun n G => (n : ℝ) ^ γ * faceCount (i + 1) G ≤ faceCount i G := by
  rcases lt_or_ge (α * ((((i + 1) / 2 : ℕ) : ℝ) - 1)) 2 with hK | hK
  · exact theorem_28_upper hα0 hi hK hγ
  -- no faces with `i + 1` vertices, with high probability
  have hzero : ((i + 1 : ℕ) : ℝ) < α * bal (i + 1) →
      WHP (pw α) fun n G => (n : ℝ) ^ γ * faceCount (i + 1) G ≤ faceCount i G := fun h =>
    (whp_faceCount_eq_zero hα0 h).mono fun n G hG => by
      rw [hG, mul_zero]; exact faceCount_nonneg _ _
  rcases Nat.even_or_odd' i with ⟨r, rfl | rfl⟩
  · -- `i = 2r`: `f_{2r}` has expectation `→ 0`
    rw [show (2 * r + 1) / 2 = r by omega] at hK
    refine hzero ?_
    have hbal : bal (2 * r + 1) = (r + 1).choose 2 + r.choose 2 := by
      simp only [bal, show (2 * r + 1 + 1) / 2 = r + 1 by omega,
        show (2 * r + 1) / 2 = r by omega]
    rw [hbal]
    have h1 := two_mul_choose_two_real (r + 1)
    have h2 := two_mul_choose_two_real r
    have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
    push_cast at h1 h2 ⊢
    nlinarith [mul_le_mul_of_nonneg_right hK hr0]
  · rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega] at hK
    rw [show (2 * r + 1) / 2 = r by omega] at hγ
    push_cast at hK
    rcases hK.lt_or_eq with hK | hK
    · -- `α r > 2`: `f_{2r+1}` has expectation `→ 0`
      refine hzero ?_
      have hbal : bal (2 * r + 1 + 1) = (r + 1).choose 2 + (r + 1).choose 2 := by
        simp only [bal, show (2 * r + 1 + 1 + 1) / 2 = r + 1 by omega,
          show (2 * r + 1 + 1) / 2 = r + 1 by omega]
      rw [hbal]
      have h1 := two_mul_choose_two_real (r + 1)
      have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
      push_cast at h1 ⊢
      nlinarith
    · -- `α r = 2`: the boundary case
      have hαr : α * r = 2 := by linarith
      have hr : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with h | h
        · subst h; simp at hαr
        · exact h
      have h := theorem_28_upper_boundary hα0 hr hαr (γ := γ) (by linarith)
      simpa only [show 2 * r + 1 + 1 = 2 * r + 2 by ring] using h

/-- **Theorem 28, second part, as printed** (with high probability). If `1/(d + 1) < α` and
`i ≥ 2d + 2`, then `α ⌊i/2⌋ − 1 > 0`, and for every `γ < α ⌊i/2⌋ − 1`, with high probability
`n^γ f_i(Z̃) ≤ f_{i−1}(Z̃)`: `f_i ≪ f_{i−1}`. -/
theorem theorem_28_upper_printed {d : ℕ} (hα1 : 1 < α * (d + 1)) {i : ℕ}
    (hi : 2 * d + 2 ≤ i) :
    0 < α * (i / 2 : ℕ) - 1 ∧ ∀ γ < α * (i / 2 : ℕ) - 1,
      WHP (pw α) fun n G => (n : ℝ) ^ γ * faceCount (i + 1) G ≤ faceCount i G := by
  have hα0 : 0 < α := by
    by_contra h
    push Not at h
    nlinarith [(d.cast_nonneg : (0 : ℝ) ≤ d)]
  have hdi : ((d : ℝ) + 1) ≤ ((i / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show d + 1 ≤ i / 2 by omega)
  refine ⟨by nlinarith, fun γ hγ => theorem_28_upper_all hα0 (by omega) hγ⟩

/-- **Theorem 28, second part, for `Z`, for every `i ≥ 1`** (with high probability): for every
`γ < α ⌊i/2⌋ − 1`, with high probability `n^γ f_i(Z) ≤ f_{i−1}(Z)`. -/
theorem theorem_28_upper_Z_all (hα0 : 0 < α) {i : ℕ} (hi : 1 ≤ i) {γ : ℝ}
    (hγ : γ < α * (i / 2 : ℕ) - 1) :
    WHP (pw α) fun n G => (n : ℝ) ^ γ * zFaceCount (i + 1) G ≤ zFaceCount i G :=
  (theorem_28_upper_all hα0 hi hγ).mono fun n G h => by
    rw [faceCount_eq_two_mul G hi, faceCount_eq_two_mul G (by omega)] at h
    unfold zFaceCount
    linarith

end RandomInvolution
