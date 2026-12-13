module

public import RandomInvolution.Defs
public import RandomInvolution.Lemma16Asymptotic

/-!
# Common neighbours in `Z̃(G)`: Lemma 16 transferred to `G(n, n^{-α})`

The proof of part (1) of Theorem 9 in arXiv:2210.11316 (§4) checks the hypotheses of Lemma 12 for
`Z̃ = Z̃(G)`, `G ∼ G(n, n^{-α})`: "if `S` is a set of vertices in `Z̃` of size `2d + 1` without an
antipodal pair then the graph induced on the common neighbors of `S` is distributed as
`H(n − (2d + 1), …)` … Thus by Lemma 16 with overwhelming probability the vertices of `S` have a
common neighbor. As this happens with overwhelming probability for each of the polynomially many
choices of `S`, each such `S` has a common neighbor. Verifying the connectivity condition when
`|S| = 2d` follows from Lemma 16 in the same way."

* `sepGraph G`: the graph of `Z̃(G)` (the relation `sepRel G` without loops);
* `commonNbr G ω`: the common neighbours of the signed set `ω`, i.e. the vertex set of
  `lk(ω₁) ∩ ⋯ ∩ lk(ω_t)`, and `commonLink G ω` the graph induced on it;
* `NoAntipodal ω`: `ω` contains no pair `v⁺, v⁻`;
* `connected_commonLink_of_auxConnected`, `nonempty_commonNbr_of_auxNonempty`: the deterministic
  half of the law identity: the common link is the image of the outcome `linkData G P U` of `H`;
* `wop_commonNbr_nonempty`, `wop_commonLink_connected`: the two hypotheses of Lemma 12 hold with
  overwhelming probability for `G ∼ G(n, n^{-α})`, `0 < α < 1/d`.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace RandomInvolution

open MeasureTheory SimpleGraph unitInterval Finset Filter TopComb TopComb.RandomGraph

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- The graph of `Z̃(G)`. -/
def sepGraph : SimpleGraph (Signed.Label V) := SimpleGraph.fromRel (sepRel G)

/-- The common neighbours in `Z̃(G)` of a signed vertex set `ω`: the vertices of
`lk(ω₁) ∩ ⋯ ∩ lk(ω_t)`. -/
def commonNbr (ω : Finset (Signed.Label V)) : Set (Signed.Label V) :=
  {x | x ∉ ω ∧ ∀ y ∈ ω, sepRel G y x}

/-- The graph of `Z̃(G)` induced on the common neighbours of `ω` (the 1-skeleton of
`lk(ω₁) ∩ ⋯ ∩ lk(ω_t)`). -/
def commonLink (ω : Finset (Signed.Label V)) : SimpleGraph (commonNbr G ω) :=
  (sepGraph G).induce (commonNbr G ω)

/-- A signed vertex set without antipodal pair `v⁺, v⁻`. -/
def NoAntipodal (ω : Finset (Signed.Label V)) : Prop := Disjoint ω.toLeft ω.toRight

theorem inl_mem_commonNbr_iff (ω : Finset (Signed.Label V)) (w : V) :
    Sum.inl w ∈ commonNbr G ω ↔ w ∉ ω.toLeft ∪ ω.toRight ∧
      linkSlot G ω.toLeft ω.toRight w = .A := by
  rw [linkSlot, slotOf_eq_A_iff]
  simp only [commonNbr, Set.mem_ofPred_eq, mem_union, mem_toLeft, mem_toRight, not_or]
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨⟨hw, fun hw' => (h _ hw').1 rfl⟩, fun v hv => ?_, fun u hu => (h _ hu).2⟩
    rcases h _ hv with rfl | h'
    · exact absurd hv hw
    · exact h'
  · rintro ⟨⟨hw, hw'⟩, hP, hU⟩
    refine ⟨hw, ?_⟩
    rintro (v | u) hy
    · exact Or.inr (hP v hy)
    · exact ⟨fun h => hw' (h ▸ hy), hU u hy⟩

theorem inr_mem_commonNbr_iff (ω : Finset (Signed.Label V)) (hne : ω.Nonempty) (w : V) :
    Sum.inr w ∈ commonNbr G ω ↔ w ∉ ω.toLeft ∪ ω.toRight ∧
      linkSlot G ω.toLeft ω.toRight w = .B := by
  have hne' : (ω.toLeft ∪ ω.toRight).Nonempty := by
    obtain ⟨x | x, hx⟩ := hne
    · exact ⟨x, mem_union_left _ (mem_toLeft.2 hx)⟩
    · exact ⟨x, mem_union_right _ (mem_toRight.2 hx)⟩
  rw [linkSlot, slotOf_eq_B_iff hne']
  simp only [commonNbr, Set.mem_ofPred_eq, mem_union, mem_toLeft, mem_toRight, not_or]
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨⟨fun hw' => (h _ hw').1 rfl, hw⟩, fun u hu => ?_, fun v hv => (h _ hv).2⟩
    rcases h _ hu with rfl | h'
    · exact absurd hu hw
    · exact h'
  · rintro ⟨⟨hw', hw⟩, hU, hP⟩
    refine ⟨hw, ?_⟩
    rintro (v | u) hy
    · exact ⟨fun h => hw' (h ▸ hy), hP v hy⟩
    · exact Or.inr (hU u hy)

/-- The common neighbours are nonempty if the outcome of `H` is. -/
theorem nonempty_commonNbr_of_auxNonempty (ω : Finset (Signed.Label V)) (hne : ω.Nonempty)
    (h : AuxNonempty (linkData G ω.toLeft ω.toRight)) : (commonNbr G ω).Nonempty := by
  obtain ⟨w, hw⟩ := h
  change linkSlot G ω.toLeft ω.toRight w.1 ≠ .out at hw
  cases hs : linkSlot G ω.toLeft ω.toRight w.1 with
  | A => exact ⟨_, (inl_mem_commonNbr_iff G ω w.1).2 ⟨w.2, hs⟩⟩
  | B => exact ⟨_, (inr_mem_commonNbr_iff G ω hne w.1).2 ⟨w.2, hs⟩⟩
  | out => exact absurd hs hw

/-- The vertex of `Z̃(G)` of a vertex in slot `s`: `w⁻` in slot `B`, `w⁺` otherwise. -/
def signOf : Slot → V → Signed.Label V
  | .B, w => .inr w
  | _, w => .inl w

theorem signOf_mem (ω : Finset (Signed.Label V)) (hne : ω.Nonempty)
    (w : Rest ω.toLeft ω.toRight) (hw : linkSlot G ω.toLeft ω.toRight w.1 ≠ .out) :
    signOf (linkSlot G ω.toLeft ω.toRight w.1) w.1 ∈ commonNbr G ω := by
  cases hs : linkSlot G ω.toLeft ω.toRight w.1 with
  | A => exact (inl_mem_commonNbr_iff G ω w.1).2 ⟨w.2, hs⟩
  | B => exact (inr_mem_commonNbr_iff G ω hne w.1).2 ⟨w.2, hs⟩
  | out => exact absurd hs hw

/-- The map from the graph of the outcome `linkData G P U` of `H` onto the common link. -/
def linkToCommon (ω : Finset (Signed.Label V)) (hne : ω.Nonempty) :
    ((linkData G ω.toLeft ω.toRight).2.induce
        {w | (linkData G ω.toLeft ω.toRight).1 w ≠ .out}) →g commonLink G ω where
  toFun w := ⟨signOf (linkSlot G ω.toLeft ω.toRight w.1.1) w.1.1, signOf_mem G ω hne w.1 w.2⟩
  map_rel' := by
    rintro ⟨⟨a, ha⟩, ha'⟩ ⟨⟨b, hb⟩, hb'⟩ ⟨hab, h⟩
    change linkSlot G ω.toLeft ω.toRight a ≠ .out at ha'
    change linkSlot G ω.toLeft ω.toRight b ≠ .out at hb'
    have hab' : a ≠ b := fun h' => hab (by subst h'; rfl)
    change slotAdj (linkSlot G ω.toLeft ω.toRight a) (linkSlot G ω.toLeft ω.toRight b)
      (G.Adj a b) at h
    simp only [commonLink, comap_adj, Function.Embedding.coe_subtype, sepGraph, fromRel_adj]
    cases hsa : linkSlot G ω.toLeft ω.toRight a <;>
      cases hsb : linkSlot G ω.toLeft ω.toRight b <;>
      simp only [hsa, hsb, slotAdj] at h ha' hb' <;>
      simp only [signOf, sepRel, ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        not_false_eq_true, true_and, hab']
    all_goals first | exact Or.inl (Or.inr h) | exact Or.inl h

theorem linkToCommon_surjective (ω : Finset (Signed.Label V)) (hne : ω.Nonempty) :
    Function.Surjective (linkToCommon G ω hne) := by
  rintro ⟨x | x, hx⟩
  · obtain ⟨hw, hs⟩ := (inl_mem_commonNbr_iff G ω x).1 hx
    refine ⟨⟨⟨x, hw⟩, by change linkSlot _ _ _ x ≠ _; rw [hs]; simp⟩, ?_⟩
    simp only [linkToCommon, RelHom.coeFn_mk, hs, signOf]
  · obtain ⟨hw, hs⟩ := (inr_mem_commonNbr_iff G ω hne x).1 hx
    refine ⟨⟨⟨x, hw⟩, by change linkSlot _ _ _ x ≠ _; rw [hs]; simp⟩, ?_⟩
    simp only [linkToCommon, RelHom.coeFn_mk, hs, signOf]

/-- The common link is connected if the outcome of `H` is. -/
theorem connected_commonLink_of_auxConnected (ω : Finset (Signed.Label V)) (hne : ω.Nonempty)
    (h : AuxConnected (linkData G ω.toLeft ω.toRight)) : (commonLink G ω).Connected :=
  h.map (linkToCommon G ω hne) (linkToCommon_surjective G ω hne)

/-! ### The probabilistic transfer -/

section Transfer

theorem measurable_linkData (P U : Finset V) : Measurable fun G : SimpleGraph V => linkData G P U :=
  measurable_of_countable _

theorem card_rest (ω : Finset (Signed.Label V)) (hω : NoAntipodal ω) :
    Fintype.card (Rest ω.toLeft ω.toRight) = Fintype.card V - #ω := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe, card_union_of_disjoint hω,
    card_toLeft_add_card_toRight]

/-- The probability that `ω` has no common neighbour is at most the probability that `H` is
empty. -/
theorem real_not_nonempty_commonNbr_le (p : I) (ω : Finset (Signed.Label V)) (hω : NoAntipodal ω)
    (hne : ω.Nonempty) :
    (G(V, p)).real {G | ¬ (commonNbr G ω).Nonempty} ≤
      (linkModel (Rest ω.toLeft ω.toRight) p #ω.toLeft #ω.toRight).real
        {x | ¬ AuxNonempty x} := by
  have hne' : (ω.toLeft ∪ ω.toRight).Nonempty := by
    obtain ⟨x | x, hx⟩ := hne
    · exact ⟨x, mem_union_left _ (mem_toLeft.2 hx)⟩
    · exact ⟨x, mem_union_right _ (mem_toRight.2 hx)⟩
  rw [linkModel, sideProb, sideProb,
    ← map_linkData_binomialRandom (p := p) (P := ω.toLeft) (U := ω.toRight) hω hne',
    map_measureReal_apply (measurable_linkData _ _) (measurableSet_aux _)]
  exact measureReal_mono (fun G hG h => hG (nonempty_commonNbr_of_auxNonempty G ω hne h))
    (measure_ne_top _ _)

/-- The probability that the common link of `ω` is disconnected is at most the probability that
`H` is disconnected. -/
theorem real_not_connected_commonLink_le (p : I) (ω : Finset (Signed.Label V))
    (hω : NoAntipodal ω) (hne : ω.Nonempty) :
    (G(V, p)).real {G | ¬ (commonLink G ω).Connected} ≤
      (linkModel (Rest ω.toLeft ω.toRight) p #ω.toLeft #ω.toRight).real
        {x | ¬ AuxConnected x} := by
  have hne' : (ω.toLeft ∪ ω.toRight).Nonempty := by
    obtain ⟨x | x, hx⟩ := hne
    · exact ⟨x, mem_union_left _ (mem_toLeft.2 hx)⟩
    · exact ⟨x, mem_union_right _ (mem_toRight.2 hx)⟩
  rw [linkModel, sideProb, sideProb,
    ← map_linkData_binomialRandom (p := p) (P := ω.toLeft) (U := ω.toRight) hω hne',
    map_measureReal_apply (measurable_linkData _ _) (measurableSet_aux _)]
  exact measureReal_mono (fun G hG h => hG (connected_commonLink_of_auxConnected G ω hne h))
    (measure_ne_top _ _)

end Transfer

theorem card_finset_len_le (n m : ℕ) :
    Fintype.card {ω : Finset (Signed.Label (Fin n)) // #ω = m} ≤ 2 ^ m * n ^ m := by
  rw [Fintype.card_finset_len, Fintype.card_sum, Fintype.card_fin, ← mul_pow, two_mul]
  exact Nat.choose_le_pow _ _

variable {α : ℝ} {d : ℕ}

/-- **Lemma 16, first hypothesis of Lemma 12.** For `0 < α < 1/d`, with overwhelming probability
every `2d + 1` vertices of `Z̃(G)`, `G ∼ G(n, n^{-α})`, without antipodal pair have a common
neighbour. -/
theorem wop_commonNbr_nonempty (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / d) :
    WOP (pw α) fun n G => ∀ ω : Finset (Signed.Label (Fin n)), #ω = 2 * d + 1 →
      NoAntipodal ω → (commonNbr G ω).Nonempty := by
  have hε : 0 < 1 - d * α := by linarith [one_le_dα_lt hd hα]
  have hev := (Finset.range (2 * d + 2)).eventually_all.2 fun k hk =>
    lemma_16_nonempty_uniform (d := d) hα0 (k := k) (ℓ := 2 * d + 1 - k)
      (by have := Finset.mem_range.1 hk; omega)
  have h := WOP.forall_of_card_le (p := pw α)
    (P := fun n (ω : {ω : Finset (Signed.Label (Fin n)) // #ω = 2 * d + 1}) G =>
      NoAntipodal ω.1 → (commonNbr G ω.1).Nonempty)
    (SuperPolySmall.exp_neg_rpow (by norm_num : (0 : ℝ) < 1 / 8) hε) (2 ^ (2 * d + 1)) (2 * d + 1)
    (Eventually.of_forall fun n => card_finset_len_le n _) (by
      filter_upwards [hev] with n hn
      rintro ⟨ω, hω⟩
      by_cases hω' : NoAntipodal ω
      · have hne : ω.Nonempty := card_pos.1 (by omega)
        have hkl := card_toLeft_add_card_toRight (u := ω)
        have hk := hn #ω.toLeft (Finset.mem_range.2 (by omega)) (Rest ω.toLeft ω.toRight)
          (by have := card_rest ω hω'; rw [Fintype.card_fin, hω] at this; convert this)
        have hℓ : #ω.toRight = 2 * d + 1 - #ω.toLeft := by omega
        rw [← hℓ] at hk
        refine le_trans (measureReal_mono (s₂ := {G | ¬ (commonNbr G ω).Nonempty})
          (fun G hG h => hG fun _ => h) (measure_ne_top _ _)) ?_
        refine (real_not_nonempty_commonNbr_le (pw α n) ω hω' hne).trans ?_
        convert hk using 3
      · have : {G : SimpleGraph (Fin n) | ¬ (NoAntipodal ω → (commonNbr G ω).Nonempty)} = ∅ := by
          ext G; simp [hω']
        rw [this, measureReal_empty]
        positivity)
  exact h.mono fun n G hG ω hω => hG ⟨ω, hω⟩

/-- **Lemma 16, second hypothesis of Lemma 12.** For `0 < α < 1/d`, with overwhelming probability
the common link in `Z̃(G)`, `G ∼ G(n, n^{-α})`, of every `2d` vertices without antipodal pair is
connected (in particular nonempty). -/
theorem wop_commonLink_connected (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / d) :
    WOP (pw α) fun n G => ∀ ω : Finset (Signed.Label (Fin n)), #ω = 2 * d →
      NoAntipodal ω → (commonLink G ω).Connected := by
  have hε : 0 < 1 - d * α := by linarith [one_le_dα_lt hd hα]
  have hev := (Finset.range (2 * d + 1)).eventually_all.2 fun k hk =>
    lemma_16_connected_uniform (d := d) hd hα0 hα (k := k) (ℓ := 2 * d - k)
      (by have := Finset.mem_range.1 hk; omega)
  have h := WOP.forall_of_card_le (p := pw α)
    (P := fun n (ω : {ω : Finset (Signed.Label (Fin n)) // #ω = 2 * d}) G =>
      NoAntipodal ω.1 → (commonLink G ω.1).Connected)
    ((SuperPolySmall.exp_neg_rpow (by positivity : (0 : ℝ) < Real.log 2 / 32) hε).const_mul_pow
      (by norm_num : (0 : ℝ) ≤ 8) 2) (2 ^ (2 * d)) (2 * d)
    (Eventually.of_forall fun n => card_finset_len_le n _) (by
      filter_upwards [hev] with n hn
      rintro ⟨ω, hω⟩
      by_cases hω' : NoAntipodal ω
      · have hne : ω.Nonempty := card_pos.1 (by omega)
        have hkl := card_toLeft_add_card_toRight (u := ω)
        have hk := hn #ω.toLeft (Finset.mem_range.2 (by omega)) (Rest ω.toLeft ω.toRight)
          (by have := card_rest ω hω'; rw [Fintype.card_fin, hω] at this; convert this)
        have hℓ : #ω.toRight = 2 * d - #ω.toLeft := by omega
        rw [← hℓ] at hk
        refine le_trans (measureReal_mono (s₂ := {G | ¬ (commonLink G ω).Connected})
          (fun G hG h => hG fun _ => h) (measure_ne_top _ _)) ?_
        refine (real_not_connected_commonLink_le (pw α n) ω hω' hne).trans ?_
        convert hk using 3
      · have : {G : SimpleGraph (Fin n) | ¬ (NoAntipodal ω → (commonLink G ω).Connected)} = ∅ := by
          ext G; simp [hω']
        rw [this, measureReal_empty]
        positivity)
  exact h.mono fun n G hG ω hω => hG ⟨ω, hω⟩

end RandomInvolution
