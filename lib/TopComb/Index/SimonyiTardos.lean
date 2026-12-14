module

public import TopComb.Index.CircularColoring
public import TopComb.Index.BoxComplexRadon
public import TopComb.Convex.MomentCurve

@[expose] public section

/-!
# The Simonyi–Tardos bound for the circular chromatic number

If there is an equivariant map `S^{2k−1} → B₀(G)`, then `χ_c(G) ≥ 2k`
(`le_circularChromaticNumber_of_coindexGE`). This is the theorem of G. Simonyi and G. Tardos
(*Local chromatic number, Ky Fan's theorem, and circular colorings*, Combinatorica 26 (2006)),
Theorem 7 of arXiv:2106.14677.

The proof replaces Ky Fan's lemma by the topological Radon theorem for the box complex
(`BoxComplex.exists_complete_convexHull_meet`). Let `c` be an `r`-circular coloring and let
`θ v ∈ [0, π)` represent `c v`. Put the vertex `v` at the point `γ(θ v)` of the moment curve in
`ℝ^{2k−2}`. The Radon theorem gives vertex sets `σ, τ`, complete to each other, whose convex
hulls meet; their parameters `A = θ(σ)` and `B = θ(τ)` are disjoint. On the moment curve, meeting
hulls contain `k` points of `A` and `k` points of `B` that alternate along the curve
(`MomentCurve.exists_alternating`). Consecutive alternating parameters, and also the first and
the last (`extremes_mem_of_alternating`), come from adjacent vertices, so each of the `2k` gaps
around the circle `ℝ/πℤ` is at least `π/r` (`two_mul_card_mul_le_pi`); the gaps sum to `π`.
-/

noncomputable section

open Real Finset

namespace TopComb

namespace SimonyiTardos

/-- If any two consecutive points of a finite set `U ⊆ ℝ` are at least `g` apart, then
`max U − min U ≥ (|U| − 1) g`. -/
theorem card_sub_one_mul_le_max'_sub_min' {g : ℝ} : ∀ (U : Finset ℝ) (hU : U.Nonempty),
    (∀ u ∈ U, ∀ v ∈ U, u < v → (∀ s ∈ U, ¬ (u < s ∧ s < v)) → g ≤ v - u) →
    ((U.card : ℝ) - 1) * g ≤ U.max' hU - U.min' hU := by
  intro U
  induction U using Finset.induction_on_max with
  | empty => intro hU; exact absurd hU (by simp)
  | insert a s hlt ih =>
    intro hU h
    have has : a ∉ s := fun h => (hlt a h).false
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have hmax : (insert a s).max' hU = a := by
      rw [max'_insert a s hs]; exact max_eq_left (hlt _ (s.max'_mem hs)).le
    have hmin : (insert a s).min' hU = s.min' hs := by
      rw [min'_insert a s hs]
      exact min_eq_right ((s.min'_le _ (s.max'_mem hs)).trans (hlt _ (s.max'_mem hs)).le)
    have ih' := ih hs fun u hu v hv huv hb => h u (mem_insert_of_mem hu) v (mem_insert_of_mem hv)
      huv fun t ht => by
        rcases mem_insert.1 ht with rfl | ht
        · exact fun h' => (lt_asymm h'.2 (hlt v hv))
        · exact hb t ht
    have hgap : g ≤ a - s.max' hs := h _ (mem_insert_of_mem (s.max'_mem hs)) a
      (mem_insert_self a s) (hlt _ (s.max'_mem hs)) fun t ht ⟨h1, h2⟩ => by
        rcases mem_insert.1 ht with rfl | ht
        · exact lt_irrefl _ h2
        · exact absurd (s.le_max' t ht) (not_le.2 h1)
    rw [hmax, hmin, card_insert_of_notMem has]
    push_cast
    linarith

/-- Let `A, B ⊆ ℝ` be disjoint finite sets such that between any two points of `B` lies a point
of `A`. If the least and the greatest point of `A ∪ B` both lie in `A`, then `|B| < |A|`. -/
theorem card_lt_of_extremes_mem {A B : Finset ℝ} (hdisj : Disjoint A B)
    (hB : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ < b₂ → ∃ a ∈ A, b₁ < a ∧ a < b₂) {m M : ℝ} (hmA : m ∈ A)
    (hMA : M ∈ A) (hm : ∀ x ∈ A ∪ B, m ≤ x) (hM : ∀ x ∈ A ∪ B, x ≤ M) : B.card < A.card := by
  have hmB : ∀ b ∈ B, m < b := fun b hb =>
    lt_of_le_of_ne (hm b (mem_union_right _ hb)) fun h => disjoint_left.1 hdisj hmA (h ▸ hb)
  have hMB : ∀ b ∈ B, b < M := fun b hb =>
    lt_of_le_of_ne (hM b (mem_union_right _ hb)) fun h => disjoint_left.1 hdisj hMA (h ▸ hb)
  have hmM : m ≤ M := hM m (mem_union_left _ hmA)
  set S := insert (m - 1) (insert (M + 1) B) with hS
  have h1 : M + 1 ∉ B := fun h => by linarith [hMB _ h]
  have h2 : m - 1 ∉ insert (M + 1) B := by
    rw [mem_insert]; rintro (h | h)
    · linarith
    · linarith [hmB _ h]
  have hcard : S.card = B.card + 2 := by
    rw [hS, card_insert_of_notMem h2, card_insert_of_notMem h1]
  have key := MomentCurve.card_le_card_add_one_of_between (S := S) (T := A)
    fun s₁ hs₁ s₂ hs₂ h12 => by
      rw [hS, mem_insert, mem_insert] at hs₁ hs₂
      rcases hs₁ with rfl | rfl | hs₁
      · refine ⟨m, hmA, by linarith, ?_⟩
        rcases hs₂ with rfl | rfl | hs₂
        · linarith
        · linarith
        · exact hmB _ hs₂
      · rcases hs₂ with rfl | rfl | hs₂
        · linarith
        · linarith
        · linarith [hMB _ hs₂]
      · rcases hs₂ with rfl | rfl | hs₂
        · linarith [hmB _ hs₁]
        · exact ⟨M, hMA, hMB _ hs₁, by linarith⟩
        · exact hB _ hs₁ _ hs₂ h12
  omega

/-- `dist (x, y) ≤ |x − y − zπ|` in `ℝ/πℤ`. -/
theorem dist_coe_le (x y : ℝ) (z : ℤ) :
    dist (x : AddCircle π) (y : AddCircle π) ≤ |x - y - z * π| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact CircularColoring.norm_coe_le_abs_sub _ z

/-- **The gap count.** Let `A, B ⊆ [0, π)` be disjoint finite sets of the same size `n ≥ 1` whose
points alternate (between any two points of one set lies a point of the other), and suppose any
point of `A` and any point of `B` are at distance at least `g` in `ℝ/πℤ`. Then `2 n g ≤ π`. -/
theorem two_mul_card_mul_le_pi {A B : Finset ℝ} {g : ℝ} (hdisj : Disjoint A B)
    (hcard : A.card = B.card) (hne : A.Nonempty) (hI : ∀ x ∈ A ∪ B, 0 ≤ x ∧ x < π)
    (hA : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ < a₂ → ∃ b ∈ B, a₁ < b ∧ b < a₂)
    (hB : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ < b₂ → ∃ a ∈ A, b₁ < a ∧ a < b₂)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, g ≤ dist (a : AddCircle π) (b : AddCircle π)) :
    2 * A.card * g ≤ π := by
  set U := A ∪ B with hU
  have hUne : U.Nonempty := hne.mono subset_union_left
  have hUcard : U.card = 2 * A.card := by rw [hU, card_union_of_disjoint hdisj]; omega
  -- two points of `U`, one in `A` and one in `B`, are at least `g` apart in `ℝ/πℤ`
  have hpair : ∀ u ∈ U, ∀ v ∈ U, (u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) →
      g ≤ dist (u : AddCircle π) (v : AddCircle π) := by
    rintro u - v - (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact hAB u hu v hv
    · rw [dist_comm]; exact hAB v hv u hu
  -- consecutive points of `U` lie in different sets
  have hcons : ∀ u ∈ U, ∀ v ∈ U, u < v → (∀ s ∈ U, ¬ (u < s ∧ s < v)) → g ≤ v - u := by
    intro u hu v hv huv hb
    have hdiff : u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A := by
      rcases mem_union.1 hu with hu' | hu' <;> rcases mem_union.1 hv with hv' | hv'
      · obtain ⟨b, hb', h1, h2⟩ := hA u hu' v hv' huv
        exact absurd ⟨h1, h2⟩ (hb b (mem_union_right _ hb'))
      · exact Or.inl ⟨hu', hv'⟩
      · exact Or.inr ⟨hu', hv'⟩
      · obtain ⟨a, ha', h1, h2⟩ := hB u hu' v hv' huv
        exact absurd ⟨h1, h2⟩ (hb a (mem_union_left _ ha'))
    have := (hpair u hu v hv hdiff).trans (dist_coe_le u v 0)
    rw [Int.cast_zero, zero_mul, sub_zero, abs_sub_comm, abs_of_pos (by linarith)] at this
    exact this
  have hchain := card_sub_one_mul_le_max'_sub_min' U hUne hcons
  set m := U.min' hUne
  set M := U.max' hUne
  have hmU : m ∈ U := U.min'_mem hUne
  have hMU : M ∈ U := U.max'_mem hUne
  have hm : ∀ x ∈ A ∪ B, m ≤ x := fun x hx => U.min'_le x hx
  have hM : ∀ x ∈ A ∪ B, x ≤ M := fun x hx => U.le_max' x hx
  -- the least and the greatest point lie in different sets
  have hext : m ∈ A ∧ M ∈ B ∨ m ∈ B ∧ M ∈ A := by
    rcases mem_union.1 hmU with hm' | hm' <;> rcases mem_union.1 hMU with hM' | hM'
    · exact absurd (card_lt_of_extremes_mem hdisj hB hm' hM' hm hM) (by omega)
    · exact Or.inl ⟨hm', hM'⟩
    · exact Or.inr ⟨hm', hM'⟩
    · exact absurd (card_lt_of_extremes_mem hdisj.symm hA hm' hM' (by rwa [union_comm])
        (by rwa [union_comm])) (by omega)
  have hwrap := (hpair m hmU M hMU hext).trans (dist_coe_le m M (-1))
  have hmM : m ≤ M := U.min'_le M hMU
  have h0 := (hI m hmU).1
  have hπ := (hI M hMU).2
  rw [Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add,
    abs_of_nonneg (by linarith)] at hwrap
  rw [hUcard] at hchain
  push_cast at hchain
  nlinarith

local instance : Fact (0 < π) := ⟨pi_pos⟩

/-- Representatives in `[0, π)` of points of `ℝ/πℤ`. -/
private def rep (x : AddCircle π) : ℝ := (AddCircle.equivIco π 0 x : ℝ)

private theorem rep_mem (x : AddCircle π) : 0 ≤ rep x ∧ rep x < π := by
  have h := Set.mem_Ico.1 (AddCircle.equivIco π 0 x).2
  exact ⟨h.1, h.2.trans_le (by rw [zero_add])⟩

@[simp] private theorem coe_rep (x : AddCircle π) : ((rep x : ℝ) : AddCircle π) = x :=
  AddCircle.coe_equivIco

end SimonyiTardos

open SimonyiTardos

/-- **Simonyi–Tardos.** If `G` has an `r`-circular coloring and there is an equivariant map
`S^{2k−1} → B₀(G)` with `k ≥ 1`, then `r ≥ 2k`. -/
theorem two_mul_le_of_isCircularColoring {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (h : CoindexGE (BoxComplex.involution G) (2 * k - 1)) {r : ℝ} (hr : 0 < r)
    {c : V → AddCircle π} (hc : IsCircularColoring G r c) : (2 * k : ℝ) ≤ r := by
  classical
  set e := 2 * k - 2 with he
  have h' : CoindexGE (BoxComplex.involution G) (e + 1) := by
    rw [show e + 1 = 2 * k - 1 by omega]; exact h
  set θ : V → ℝ := fun v => rep (c v)
  obtain ⟨σ, τ, hadj, hmeet⟩ :=
    BoxComplex.exists_complete_convexHull_meet G h' fun v => MomentCurve.point e (θ v)
  set A := σ.image θ
  set B := τ.image θ
  have hgr : 0 < π / r := div_pos pi_pos hr
  have hAB : ∀ a ∈ A, ∀ b ∈ B, π / r ≤ dist (a : AddCircle π) (b : AddCircle π) := by
    intro a ha b hb
    obtain ⟨u, hu, rfl⟩ := mem_image.1 ha
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hb
    simpa [θ] using hc u w (hadj u hu w hw)
  have hdisj : Disjoint A B := disjoint_left.2 fun a ha hb => by
    have := hAB a ha a hb
    rw [dist_self] at this
    linarith
  have hmeet' : (convexHull ℝ (MomentCurve.point e '' ↑A) ∩
      convexHull ℝ (MomentCurve.point e '' ↑B)).Nonempty := by
    simpa only [A, B, coe_image, Set.image_image] using hmeet
  obtain ⟨A', hA', B', hB', hcard, -, halt₁, halt₂⟩ := MomentCurve.exists_alternating hdisj hmeet'
  have hk₁ : e / 2 + 1 = k := by omega
  have hk₂ : (e + 1) / 2 + 1 = k := by omega
  have hcA : A'.card = k := by rcases hcard with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  have hcB : B'.card = k := by rcases hcard with ⟨-, h1⟩ | ⟨-, h1⟩ <;> omega
  have hne : A'.Nonempty := card_pos.1 (by omega)
  have hI : ∀ x ∈ A' ∪ B', 0 ≤ x ∧ x < π := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨u, -, rfl⟩ := mem_image.1 (hA' hx); exact rep_mem _
    · obtain ⟨u, -, rfl⟩ := mem_image.1 (hB' hx); exact rep_mem _
  have := two_mul_card_mul_le_pi (disjoint_of_subset_left hA' (disjoint_of_subset_right hB' hdisj))
    (hcA.trans hcB.symm) hne hI halt₁ halt₂ fun a ha b hb => hAB a (hA' ha) b (hB' hb)
  rw [hcA, mul_div_assoc', div_le_iff₀ hr] at this
  nlinarith [pi_pos]

/-- **Theorem of Simonyi and Tardos** (Theorem 7 of arXiv:2106.14677): for a finite graph `G`,
an equivariant map `S^{2k−1} → B₀(G)` gives `χ_c(G) ≥ 2k`. -/
theorem le_circularChromaticNumber_of_coindexGE {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (h : CoindexGE (BoxComplex.involution G) (2 * k - 1)) :
    (2 * k : ℝ) ≤ circularChromaticNumber G := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [CharP.cast_eq_zero, mul_zero, circularChromaticNumber]
    exact Real.sInf_nonneg fun r hr => hr.1.le
  obtain ⟨c⟩ := G.colorable_of_fintype
  have hV : 2 * k - 1 + 1 ≤ Fintype.card V := BoxComplex.succ_le_of_coindexGE G h ⟨c⟩
  refine le_csInf ⟨_, by exact_mod_cast (show 0 < Fintype.card V by omega), _,
    isCircularColoring_of_coloring c⟩ ?_
  rintro r ⟨hr, f, hf⟩
  exact two_mul_le_of_isCircularColoring hk h hr hf

end TopComb
