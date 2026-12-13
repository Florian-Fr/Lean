module

public import RandomInvolution.LinkGap

/-!
# Theorem 17 and Lemmas 24, 25 with overwhelming probability

* `wop_ne`, `wop_side`, `wop_cross`: for `0 < α`, `d α < 1`, with overwhelming probability every
  face `P * M` with `|P| ≤ 2d + 2`, `|M| ≤ d` extends on the minus side, every side graph
  (`|M| + 1 ≤ d`) and every cross graph (`|P|, |M| ≤ d`, `||P| - |M|| ≤ 1`) has spectral gap at
  least `1 - ε` (union bounds over the `O(n^{4d+4})` pairs);
* `wop_good`: the hypotheses `Good G d (1 - ε)` of the deterministic Theorem 17;
* `theorem_17_hZero`: `H̃_{2d}(Z̃(G); ℚ) = 0` and `H̃_{2d-1}(Z̃(G); ℚ) = 0` (simplicial homology)
  with overwhelming probability for `0 < α`, `d α < 1`; `theorem_17_hZero_printed`, the ranges as
  printed;
* `lemma_21`: Lemma 21 with overwhelming probability (both parts for `0 < α < 1/d`);
* `lemma_24`, `lemma_25`, `lemma_25_of_lt`: the bipartite graph between `A` and `B` in the model
  `H` of the links of `Π_{d+1,d+1}` and `Π_{d,d+1}` has spectral gap larger than `1 - δ` with
  overwhelming probability.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace RandomInvolution

open MeasureTheory SimpleGraph unitInterval Finset Filter TopComb TopComb.RandomGraph

/-! ### Counting pairs of small sets -/

/-- Pairs of sets of at most `K` vertices. -/
abbrev SmallPair (n K : ℕ) := {x : Finset (Fin n) × Finset (Fin n) // x.1.card ≤ K ∧ x.2.card ≤ K}

theorem card_small_le (n K : ℕ) (hn : 1 ≤ n) :
    Fintype.card {s : Finset (Fin n) // s.card ≤ K} ≤ (K + 1) * n ^ K := by
  rw [Fintype.card_subtype]
  have hsub : (univ.filter fun s : Finset (Fin n) => s.card ≤ K) ⊆
      (range (K + 1)).biUnion fun j => powersetCard j (univ : Finset (Fin n)) := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    simp only [mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and]
    exact ⟨s.card, by omega, rfl⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ j ∈ range (K + 1), (powersetCard j (univ : Finset (Fin n))).card
      ≤ ∑ _j ∈ range (K + 1), n ^ K := by
        refine sum_le_sum fun j hj => ?_
        rw [card_powersetCard, card_univ, Fintype.card_fin]
        exact (Nat.choose_le_pow n j).trans (Nat.pow_le_pow_right hn (by
          have := mem_range.1 hj; omega))
    _ = (K + 1) * n ^ K := by rw [sum_const, card_range, smul_eq_mul]

theorem card_smallPair_le (n K : ℕ) (hn : 1 ≤ n) :
    Fintype.card (SmallPair n K) ≤ (K + 1) ^ 2 * n ^ (2 * K) := by
  have h := Fintype.card_le_of_injective (β := {s : Finset (Fin n) // s.card ≤ K} ×
      {s : Finset (Fin n) // s.card ≤ K})
    (fun x : SmallPair n K => ((⟨x.1.1, x.2.1⟩ : {s : Finset (Fin n) // s.card ≤ K}),
      (⟨x.1.2, x.2.2⟩ : {s : Finset (Fin n) // s.card ≤ K})))
    (fun x y h => by
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2))
  rw [Fintype.card_prod] at h
  refine h.trans ?_
  have := card_small_le n K hn
  calc Fintype.card {s : Finset (Fin n) // s.card ≤ K} *
        Fintype.card {s : Finset (Fin n) // s.card ≤ K}
      ≤ ((K + 1) * n ^ K) * ((K + 1) * n ^ K) := Nat.mul_le_mul this this
    _ = (K + 1) ^ 2 * n ^ (2 * K) := by ring

theorem card_rest_ge {n : ℕ} (P M : Finset (Fin n)) :
    n - (P.card + M.card) ≤ Fintype.card (Rest P M) := by
  rw [Fintype.card_subtype]
  refine le_trans ?_ (card_le_card (s := univ \ (P ∪ M)) (fun w hw => by simpa using hw))
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  exact Nat.sub_le_sub_left (card_union_le _ _) _

theorem card_rest_le {n : ℕ} (P M : Finset (Fin n)) : Fintype.card (Rest P M) ≤ n := by
  simp

theorem nonempty_union_of_card {V : Type} [DecidableEq V] {P M : Finset V}
    (h : 1 ≤ P.card + M.card) : (P ∪ M).Nonempty := by
  rw [← card_pos]
  have := card_le_card (subset_union_left (s₁ := P) (s₂ := M))
  have := card_le_card (subset_union_right (s₁ := P) (s₂ := M))
  omega

theorem eventually_imp {p : Prop} {f : ℕ → Prop} (h : p → ∀ᶠ n in atTop, f n) :
    ∀ᶠ n in atTop, p → f n := by
  by_cases hp : p
  · exact (h hp).mono fun _ h _ => h
  · exact Eventually.of_forall fun _ h => absurd h hp

theorem eventually_forall_pairs {A B : ℕ} {Q : ℕ → ℕ → ℕ → Prop}
    (h : ∀ k ≤ A, ∀ ℓ ≤ B, ∀ᶠ n in atTop, Q k ℓ n) :
    ∀ᶠ n in atTop, ∀ k ≤ A, ∀ ℓ ≤ B, Q k ℓ n := by
  have := (range (A + 1)).eventually_all.2 fun k hk =>
    (range (B + 1)).eventually_all.2 fun ℓ hℓ =>
      h k (by have := mem_range.1 hk; omega) ℓ (by have := mem_range.1 hℓ; omega)
  filter_upwards [this] with n hn k hk ℓ hℓ
  exact hn k (mem_range.2 (by omega)) ℓ (mem_range.2 (by omega))

/-! ### Union bounds -/

variable {α : ℝ} {d : ℕ}

/-- Every face `P * M` with `|P| ≤ 2d + 2` and `|M| ≤ d` has an extension on the minus side. -/
theorem wop_ne (hα0 : 0 < α) (hdα : d * α < 1) :
    WOP (pw α) fun n G => ∀ P M : Finset (Fin n), Disjoint P M → 1 ≤ P.card + M.card →
      P.card ≤ 2 * d + 2 → M.card ≤ d → (bSet G P M).Nonempty := by
  have hγ : 0 < 1 - d * α := by linarith
  have hev := eventually_forall_pairs (A := 2 * d + 2) (B := d) fun k _ ℓ hℓ =>
    eventually_imp fun hkl => eventually_noB_le (d := d) hα0 (3 * d + 2) (k := k) hkl hℓ
  have h := WOP.forall_of_card_le (p := pw α) (ι := fun n => SmallPair n (2 * d + 2))
    (P := fun n i G => Disjoint i.1.1 i.1.2 → 1 ≤ i.1.1.card + i.1.2.card →
      i.1.1.card ≤ 2 * d + 2 → i.1.2.card ≤ d → (bSet G i.1.1 i.1.2).Nonempty)
    (SuperPolySmall.exp_neg_rpow (by norm_num : (0 : ℝ) < 1 / 8) hγ) ((2 * d + 3) ^ 2)
    (2 * (2 * d + 2))
    (by filter_upwards [eventually_ge_atTop 1] with n hn using card_smallPair_le n _ hn) (by
      filter_upwards [hev] with n hn
      rintro ⟨⟨P, M⟩, hP, hM⟩
      simp only at hP hM
      by_cases hc : Disjoint P M ∧ 1 ≤ P.card + M.card ∧ P.card ≤ 2 * d + 2 ∧ M.card ≤ d
      · obtain ⟨h1, h2, h3, h4⟩ := hc
        refine le_trans (measureReal_mono (s₂ := {G | ¬ (bSet G P M).Nonempty})
          (fun G hG h => hG fun _ _ _ _ => h) (measure_ne_top _ _)) ?_
        refine (real_not_nonempty_bSet_le (pw α n) h1 (nonempty_union_of_card h2)).trans ?_
        exact hn _ h3 _ h4 h2 _ (le_trans (by omega) (card_rest_ge P M))
      · refine le_trans (measureReal_mono (s₂ := ∅) (fun G hG => (hc (by
          by_contra h'; exact hG fun a b c e => absurd ⟨a, b, c, e⟩ h')).elim)
          (measure_ne_top _ _)) ?_
        rw [measureReal_empty]; exact (Real.exp_pos _).le)
  exact h.mono fun n G hG P M h1 h2 h3 h4 => hG ⟨(P, M), h3, show M.card ≤ _ by omega⟩ h1 h2 h3 h4

theorem side_bound_le {γ : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(1 / 16 * (n : ℝ) ^ γ)) + ((n : ℝ) + 2) * Real.exp (-(1 / 256 * (n : ℝ) ^ γ)) ≤
      11 * (n : ℝ) ^ 1 * Real.exp (-(1 / 256 * (n : ℝ) ^ γ)) := by
  have hx : 0 ≤ (n : ℝ) ^ γ := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h1 : Real.exp (-(1 / 16 * (n : ℝ) ^ γ)) ≤ Real.exp (-(1 / 256 * (n : ℝ) ^ γ)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he := (Real.exp_pos (-(1 / 256 * (n : ℝ) ^ γ))).le
  rw [pow_one]
  nlinarith

/-- Every side graph with `|P| ≤ 2d + 2`, `|M| + 1 ≤ d` has spectral gap at least `1 - ε`. -/
theorem wop_side (hα0 : 0 < α) (hdα : d * α < 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    WOP (pw α) fun n G => ∀ P M : Finset (Fin n), Disjoint P M → 1 ≤ P.card + M.card →
      P.card ≤ 2 * d + 2 → M.card + 1 ≤ d → Spectral.HasGap (sideLk G P M) (1 - ε) := by
  have hγ : 0 < 1 - d * α := by linarith
  have hev := eventually_forall_pairs (A := 2 * d + 2) (B := d) fun k _ ℓ _ =>
    eventually_imp fun hkl => eventually_imp fun hℓ =>
      eventually_side_le (d := d) hα0 hdα (3 * d + 2) (k := k) (ℓ := ℓ) hkl hℓ hε hε1
  have h := WOP.forall_of_card_le (p := pw α) (ι := fun n => SmallPair n (2 * d + 2))
    (P := fun n i G => Disjoint i.1.1 i.1.2 → 1 ≤ i.1.1.card + i.1.2.card →
      i.1.1.card ≤ 2 * d + 2 → i.1.2.card + 1 ≤ d →
        Spectral.HasGap (sideLk G i.1.1 i.1.2) (1 - ε))
    (SuperPolySmall.pow_mul_exp_neg_rpow (by norm_num : (0 : ℝ) < 1 / 256) hγ 11 (by norm_num) 1)
    ((2 * d + 3) ^ 2) (2 * (2 * d + 2))
    (by filter_upwards [eventually_ge_atTop 1] with n hn using card_smallPair_le n _ hn) (by
      filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
      rintro ⟨⟨P, M⟩, hP, hM⟩
      simp only at hP hM
      by_cases hc : Disjoint P M ∧ 1 ≤ P.card + M.card ∧ P.card ≤ 2 * d + 2 ∧ M.card + 1 ≤ d
      · obtain ⟨h1, h2, h3, h4⟩ := hc
        refine le_trans (measureReal_mono (s₂ := {G | ¬ Spectral.HasGap (sideLk G P M) (1 - ε)})
          (fun G hG h => hG fun _ _ _ _ => h) (measure_ne_top _ _)) ?_
        refine (real_not_hasGap_sideLk_le (pw α n) h1 (nonempty_union_of_card h2) _).trans ?_
        exact (hn _ h3 _ (by omega) h2 h4 _ (le_trans (by omega) (card_rest_ge P M))
          (card_rest_le P M)).trans (side_bound_le hn1)
      · refine le_trans (measureReal_mono (s₂ := ∅) (fun G hG => (hc (by
          by_contra h'; exact hG fun a b c e => absurd ⟨a, b, c, e⟩ h')).elim)
          (measure_ne_top _ _)) ?_
        rw [measureReal_empty]; positivity)
  exact h.mono fun n G hG P M h1 h2 h3 h4 => hG ⟨(P, M), h3, show M.card ≤ _ by omega⟩ h1 h2 h3 h4

/-- Every cross graph with `|P|, |M| ≤ d`, `||P| - |M|| ≤ 1` has spectral gap at least
`1 - ε`. -/
theorem wop_cross (hα0 : 0 < α) (hdα : d * α < 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    WOP (pw α) fun n G => ∀ P M : Finset (Fin n), Disjoint P M → 1 ≤ P.card + M.card →
      P.card ≤ d → M.card ≤ d → P.card ≤ M.card + 1 → M.card ≤ P.card + 1 →
        Spectral.HasGap (crossLk G P M) (1 - ε) := by
  have hγ : 0 < 1 - d * α := by linarith
  have hev := eventually_forall_pairs (A := d) (B := d) fun k hk ℓ hℓ =>
    eventually_imp fun hkl => eventually_imp fun hkℓ => eventually_imp fun hℓk =>
      eventually_cross_le (d := d) hα0 hdα (2 * d) (k := k) (ℓ := ℓ) hkl hk hℓ hkℓ hℓk hε hε1
  have h := WOP.forall_of_card_le (p := pw α) (ι := fun n => SmallPair n d)
    (P := fun n i G => Disjoint i.1.1 i.1.2 → 1 ≤ i.1.1.card + i.1.2.card →
      i.1.1.card ≤ i.1.2.card + 1 → i.1.2.card ≤ i.1.1.card + 1 →
        Spectral.HasGap (crossLk G i.1.1 i.1.2) (1 - ε))
    (SuperPolySmall.pow_mul_exp_neg_rpow (by norm_num : (0 : ℝ) < 1 / 256) hγ 11 (by norm_num) 1)
    ((d + 1) ^ 2) (2 * d)
    (by filter_upwards [eventually_ge_atTop 1] with n hn using card_smallPair_le n _ hn) (by
      filter_upwards [hev] with n hn
      rintro ⟨⟨P, M⟩, hP, hM⟩
      simp only at hP hM
      by_cases hc : Disjoint P M ∧ 1 ≤ P.card + M.card ∧ P.card ≤ M.card + 1 ∧
        M.card ≤ P.card + 1
      · obtain ⟨h1, h2, h3, h4⟩ := hc
        refine le_trans (measureReal_mono (s₂ := {G | ¬ Spectral.HasGap (crossLk G P M) (1 - ε)})
          (fun G hG h => hG fun _ _ _ _ => h) (measure_ne_top _ _)) ?_
        refine (real_not_hasGap_crossLk_le (pw α n) h1 (nonempty_union_of_card h2) _).trans ?_
        refine (hn _ hP _ hM h2 h3 h4 _ (le_trans (by omega) (card_rest_ge P M))
          (card_rest_le P M)).trans (le_of_eq ?_)
        rw [pow_one]
      · refine le_trans (measureReal_mono (s₂ := ∅) (fun G hG => (hc (by
          by_contra h'; exact hG fun a b c e => absurd ⟨a, b, c, e⟩ h')).elim)
          (measure_ne_top _ _)) ?_
        rw [measureReal_empty]; positivity)
  exact h.mono fun _ G hG P M h1 h2 h3 h4 h5 h6 => hG ⟨(P, M), h3, h4⟩ h1 h2 h5 h6

/-- The hypotheses of the deterministic Theorem 17 hold with overwhelming probability. -/
theorem wop_good (hα0 : 0 < α) (hdα : d * α < 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    WOP (pw α) fun _ G => Good G d (1 - ε) :=
  (((wop_ne hα0 hdα).and (wop_side hα0 hdα hε hε1)).and (wop_cross hα0 hdα hε hε1)).mono
    fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩

/-! ### Theorem 17 -/

theorem good_margin (d : ℕ) :
    1 - 1 / ((2 * d + 1 : ℕ) : ℝ) < 1 - 1 / (2 * (2 * d + 1 : ℕ) : ℝ) := by
  have h : (0 : ℝ) < ((2 * d + 1 : ℕ) : ℝ) := by positivity
  have : 1 / (2 * (2 * d + 1 : ℕ) : ℝ) < 1 / ((2 * d + 1 : ℕ) : ℝ) :=
    one_div_lt_one_div_of_lt h (by linarith)
  linarith

theorem margin_pos (d : ℕ) : (0 : ℝ) < 1 / (2 * (2 * d + 1 : ℕ) : ℝ) := by positivity

theorem margin_lt_one (d : ℕ) : 1 / (2 * (2 * d + 1 : ℕ) : ℝ) < 1 := by
  rw [div_lt_one (by positivity)]
  have : (1 : ℝ) ≤ ((2 * d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * d + 1)
  linarith

/-- **Theorem 17** (simplicial form, extended range). For `0 < α < 1/d` and
`G ∼ G(n, n^{-α})`, with overwhelming probability `H_{2d}(Z̃(G); ℚ) = 0` and
`H_{2d-1}(Z̃(G); ℚ) = 0`. -/
theorem theorem_17_hZero (hd : 1 ≤ d) (hα0 : 0 < α) (hdα : d * α < 1) :
    WOP (pw α) fun _ G => SetChain.HZero ℚ (zt G) (2 * d) ∧
      SetChain.HZero ℚ (zt G) (2 * d - 1) :=
  (wop_good hα0 hdα (margin_pos d) (margin_lt_one d)).mono fun _ _ hG =>
    ⟨theorem_17_even_det hd hG (good_margin d), theorem_17_odd_det hd hG (good_margin d)⟩

theorem dα_lt_of_lt_succ (hd : 1 ≤ d) (hα : α < 1 / (d + 1 : ℕ)) : α < 1 / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine hα.trans (one_div_lt_one_div_of_lt hd' ?_)
  push_cast; linarith

/-- **Theorem 17** of arXiv:2210.11316 (simplicial form), as printed: for `d ≥ 1`, `0 < α < 1/d`,
with overwhelming probability `H_{2d}(Z̃(G); ℚ) = 0`, and for `0 < α < 1/(d + 1)` with
overwhelming probability `H_{2d-1}(Z̃(G); ℚ) = 0`. -/
theorem theorem_17_hZero_printed (hd : 1 ≤ d) (hα0 : 0 < α) :
    (α < 1 / d → WOP (pw α) fun _ G => SetChain.HZero ℚ (zt G) (2 * d)) ∧
      (α < 1 / (d + 1 : ℕ) → WOP (pw α) fun _ G => SetChain.HZero ℚ (zt G) (2 * d - 1)) :=
  ⟨fun hα => (theorem_17_hZero hd hα0 (one_le_dα_lt hd hα)).mono fun _ _ h => h.1,
    fun hα => (theorem_17_hZero hd hα0 (one_le_dα_lt hd (dα_lt_of_lt_succ hd hα))).mono
      fun _ _ h => h.2⟩

open SetChain in
/-- **Lemma 21** of arXiv:2210.11316 (extended range): for `d ≥ 1` and `0 < α < 1/d`, with
overwhelming probability every rational `2d`-cycle of `Z̃(G)` is homologous to a cycle of
`Π_{d+1,d+1}`, and every rational `(2d-1)`-cycle to a cycle of `Π_{d+1,d} ∪ Π_{d,d+1}`. (The
paper states the second part for `α < 1/(d + 1)`.) -/
theorem lemma_21 (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / d) :
    WOP (pw α) fun n G =>
      (∀ z : Finset (Fin n ⊕ₗ Fin n) →₀ ℚ, supp ℚ (zt G) (2 * d + 1) z → bd ℚ z = 0 →
        ∃ w, supp ℚ (zt G) (2 * d + 2) w ∧
          supp ℚ (piCx G (d + 1) (d + 1)) (2 * d + 1) (z - bd ℚ w)) ∧
      (∀ z : Finset (Fin n ⊕ₗ Fin n) →₀ ℚ, supp ℚ (zt G) (2 * d) z → bd ℚ z = 0 →
        ∃ w, supp ℚ (zt G) (2 * d + 1) w ∧
          supp ℚ (piCx G (d + 1) d ∪ piCx G d (d + 1)) (2 * d) (z - bd ℚ w)) :=
  (wop_good hα0 (one_le_dα_lt hd hα) (margin_pos d) (margin_lt_one d)).mono fun _ _ hG =>
    ⟨fun _ hz hbz => lemma_21_even_det hG (good_margin d) hz hbz,
      fun _ hz hbz => lemma_21_odd_det hd hG (good_margin d) hz hbz⟩

/-! ### Lemmas 24 and 25 -/

theorem superPolySmall_cross (hα0 : 0 < α) (hdα : d * α < 1) (K : ℕ) {k ℓ : ℕ}
    (hkl : 1 ≤ k + ℓ) (hk : k ≤ d) (hℓ : ℓ ≤ d) (hkℓ : k ≤ ℓ + 1) (hℓk : ℓ ≤ k + 1) {δ : ℝ}
    (hδ : 0 < δ) :
    SuperPolySmall fun n => (linkModel (Fin (n - K)) (pw α n) k ℓ).real
      {x | ¬ Spectral.HasGap (auxCross x) (1 - δ)} := by
  have hε : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  have hε1 : min δ (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine (SuperPolySmall.pow_mul_exp_neg_rpow (c := 1 / 256) (by norm_num)
    (by linarith : (0 : ℝ) < 1 - d * α) 11 (by norm_num) 1).mono ?_
  filter_upwards [eventually_cross_le hα0 hdα K hkl hk hℓ hkℓ hℓk hε hε1] with n hn
  have := isProbabilityMeasure_auxMeasure (W := Fin (n - K)) (sideProb_nonneg (pw α n) k ℓ)
    (sideProb_nonneg (pw α n) ℓ k) (sideProb_add_le_one (pw α n) hkl) (pw α n) (pw α n)
    (σ (pw α n))
  refine le_trans (measureReal_mono (s₂ := {x | ¬ Spectral.HasGap (auxCross x) (1 - min δ (1 / 2))})
    (fun x hx h => hx (h.mono (by linarith [min_le_left δ (1 / 2)])))) ?_
  refine (hn (Fin (n - K)) (by simp) (by simp)).trans (le_of_eq ?_)
  rw [pow_one]

/-- **Lemma 24** of arXiv:2210.11316: for `d ≥ 1`, `0 < α < 1/d` and `δ > 0`, the bipartite
graph between `A` and `B` of `H ∼ H(n - 2d, n^{-dα}(1 - n^{-α})^d, n^{-dα}(1 - n^{-α})^d, ·, ·,
1 - n^{-α})` has spectral gap larger than `1 - δ` with overwhelming probability. -/
theorem lemma_24 (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / d) {δ : ℝ} (hδ : 0 < δ) :
    SuperPolySmall fun n => (linkModel (Fin (n - 2 * d)) (pw α n) d d).real
      {x | ¬ Spectral.HasGap (auxCross x) (1 - δ)} :=
  superPolySmall_cross hα0 (one_le_dα_lt hd hα) _ (by omega) le_rfl le_rfl (by omega) (by omega)
    hδ

/-- **Lemma 25** of arXiv:2210.11316, extended range `0 < α < 1/d`: for `d ≥ 1` and `δ > 0`, the
bipartite graph between `A` and `B` of `H ∼ H(n - (2d - 1), n^{-(d-1)α}(1 - n^{-α})^d,
n^{-dα}(1 - n^{-α})^{d-1}, ·, ·, 1 - n^{-α})` has spectral gap larger than `1 - δ` with
overwhelming probability. -/
theorem lemma_25_of_lt (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / d) {δ : ℝ} (hδ : 0 < δ) :
    SuperPolySmall fun n => (linkModel (Fin (n - (2 * d - 1))) (pw α n) (d - 1) d).real
      {x | ¬ Spectral.HasGap (auxCross x) (1 - δ)} :=
  superPolySmall_cross hα0 (one_le_dα_lt hd hα) _ (by omega) (by omega) le_rfl (by omega)
    (by omega) hδ

/-- **Lemma 25** of arXiv:2210.11316, as printed (`0 < α < 1/(d + 1)`). -/
theorem lemma_25 (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / (d + 1 : ℕ)) {δ : ℝ} (hδ : 0 < δ) :
    SuperPolySmall fun n => (linkModel (Fin (n - (2 * d - 1))) (pw α n) (d - 1) d).real
      {x | ¬ Spectral.HasGap (auxCross x) (1 - δ)} :=
  lemma_25_of_lt hd hα0 (dα_lt_of_lt_succ hd hα) hδ

end RandomInvolution
