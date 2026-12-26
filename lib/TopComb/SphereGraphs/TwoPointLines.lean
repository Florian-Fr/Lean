module

public import TopComb.SphereGraphs.RankThree

/-!
# Lines with two points in oriented matroids of rank three

Let `M` be an oriented matroid of rank `3` on a finite set. Its points and lines are the flats of
rank one and two of the underlying matroid.

* `OrientedMatroid.sum_numPoints_add_three_le`: **Melchior's inequality**. If the lines
  `L₁, …, L_m` have `p₁, …, p_m` points, then `p₁ + ⋯ + p_m + 3 ≤ 3 m`.
* `OrientedMatroid.three_le_card_lines_two`: at least three lines have exactly two points.
* `OrientedMatroid.exists_isLine_monochromatic`: if the points have two colours, then there is a
  line whose points have the same colour.

The first two results are due to E. Melchior (1940) for arrangements of lines in the projective
plane. The third one is due to G. D. Chakerian for vectors, and to J. Edmonds, L. Lovász and
A. Mandel (1980) for oriented matroids.

**Proof.** The cells of `M` decompose a sphere of dimension two into `v` vertices, `e` edges and `f`
regions, `v + f = e + 2`. Every region has at least three edges, so `3 f ≤ 2 e`, and there are two
vertices for each line and `2 p` edges at a vertex of a line with `p` points. This gives the
inequality. For the third statement a corner is a vertex of a region. If a line contains points of
both colours, then at least four corners at its vertices have edges of different colours, one in
each quadrant defined by two points of different colours; a region with `k` corners has at most
`2 k - 4` such corners. If this holds for all lines, then `4 v ≤ 4 e - 4 f`, a contradiction.
-/

@[expose] public section

open Finset

namespace TopComb.OrientedMatroid

open SignVector SphereGraphs

variable {E : Type*} [Finite E] {M : OrientedMatroid E}

/-- **Melchior's inequality** for an oriented matroid of rank three: the sum of the numbers of
points of all lines, increased by three, is at most three times the number of lines. -/
theorem sum_numPoints_add_three_le (hM : M.rank = 3) :
    ∑ L ∈ M.lines, M.numPoints L + 3 ≤ 3 * #M.lines := by
  classical
  have h1 := card_level_add hM
  have h2 := card_level_one hM
  have h3 := card_level_two hM
  have h4 : 3 * #(M.level 3) ≤ 2 * #(M.level 2) := by
    rw [← sum_card_vertices hM, mul_comm, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun T hT => (card_edges_of_region hT).2
  omega

/-- **At least three lines have exactly two points**, in an oriented matroid of rank three. -/
theorem three_le_card_lines_two (hM : M.rank = 3) :
    3 ≤ #{L ∈ M.lines | M.numPoints L = 2} := by
  have h1 := sum_numPoints_add_three_le hM
  have h2 : 3 * #M.lines ≤ ∑ L ∈ M.lines, (M.numPoints L + if M.numPoints L = 2 then 1 else 0) := by
    rw [mul_comm, ← Nat.nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun L hL => ?_
    have := two_le_numPoints hM (mem_lines.1 hL)
    split_ifs <;> omega
  rw [sum_add_distrib, sum_boole] at h2
  simp only [Nat.cast_id] at h2
  omega

private theorem sign_aux₁ : ∀ a s : SignType, a = 0 ∨ a = s → a ≠ 0 → a = s := by decide

private theorem sign_aux₂ : ∀ a b s : SignType, s ≠ 0 → (a = 0 ∨ a = s) → (b = 0 ∨ b = s) →
    ¬(a ≠ 0 ∧ a = -b) := by decide

private theorem sign_aux₃ : ∀ a t : SignType, a ≠ 0 → t ≠ 0 → a ≠ t → -a = t := by decide

/-- A red and a blue edge at a vertex without separating elements are edges of one region. -/
private theorem twoColored_corner_of_sep (hM : M.rank = 3) {X Y Z : M.Covector}
    {c : M.Covector → Bool} {a b : E} {s t : SignType} (hY : Y ∈ M.level 2) (hZ : Z ∈ M.level 2)
    (hXY : X ≤ Y) (hXZ : X ≤ Z) (hcY : c Y = true) (hcZ : c Z = false) (h1 : (Y.1 ∘ₛ Z.1) a = s)
    (h2 : (Y.1 ∘ₛ Z.1) b = t) (h0 : sep Y.1 Z.1 = ∅) :
    ∃ T ∈ M.level 3, X ≤ T ∧ T.1 a = s ∧ T.1 b = t ∧ ∃ Y ∈ M.level 2, ∃ Z ∈ M.level 2,
      X ≤ Y ∧ X ≤ Z ∧ Y ≤ T ∧ Z ≤ T ∧ c Y = true ∧ c Z = false := by
  have h3 : Y.1 ∘ₛ Z.1 = Z.1 ∘ₛ Y.1 := funext fun e =>
    comp_eq_comp_of_notMem_sep (by rw [h0]; exact Set.notMem_empty e)
  have hYT : Y.1 ≤ₛ Y.1 ∘ₛ Z.1 := conforms_comp _ _
  have hZT : Z.1 ≤ₛ Y.1 ∘ₛ Z.1 := h3 ▸ conforms_comp _ _
  refine ⟨⟨Y.1 ∘ₛ Z.1, M.comp_mem Y.2 Z.2⟩, ?_, hXY.trans hYT, h1, h2, Y, hY, Z, hZ, hXY, hXZ, hYT,
    hZT, hcY, hcZ⟩
  rw [mem_level] at hY hZ ⊢
  have h4 := corank_lt (M.comp_mem Y.2 Z.2) hYT fun h => by
    by_cases h5 : Z.1 = Y.1
    · rw [Covector.ext h5, hcY] at hcZ
      exact absurd hcZ (by decide)
    · have := corank_lt Y.2 (h ▸ hZT) h5
      omega
  have := M.corank_le_rank (Y.1 ∘ₛ Z.1)
  change M.corank (Y.1 ∘ₛ Z.1) = 3
  omega

/-- **A two-coloured corner in every quadrant.** Let `X` be a vertex, and let the edges at `X` have
two colours. If there are a red edge and a blue edge in the quadrant at `X` given by the signs
`s` and `t` of two elements `a` and `b` of the line of `X`, then this quadrant contains a region
with a red and a blue edge at `X`. -/
theorem exists_twoColored_corner (hM : M.rank = 3) {X : M.Covector} (hX : X ∈ M.level 1)
    (c : M.Covector → Bool) {a b : E} (ha : a ∈ zeros X.1) {s t : SignType}
    (hs : s ≠ 0) (ht : t ≠ 0) (n : ℕ) : ∀ Y Z : M.Covector, Y ∈ M.level 2 → Z ∈ M.level 2 →
      X ≤ Y → X ≤ Z → c Y = true → c Z = false → (Y.1 a = 0 ∨ Y.1 a = s) → (Z.1 a = 0 ∨ Z.1 a = s) →
      (Y.1 b = 0 ∨ Y.1 b = t) → (Z.1 b = 0 ∨ Z.1 b = t) → (Y.1 ∘ₛ Z.1) a = s →
      (Y.1 ∘ₛ Z.1) b = t → (sep Y.1 Z.1).ncard ≤ n →
      ∃ T ∈ M.level 3, X ≤ T ∧ T.1 a = s ∧ T.1 b = t ∧ ∃ Y ∈ M.level 2, ∃ Z ∈ M.level 2,
        X ≤ Y ∧ X ≤ Z ∧ Y ≤ T ∧ Z ≤ T ∧ c Y = true ∧ c Z = false := by
  classical
  induction n with
  | zero =>
    intro Y Z hY hZ hXY hXZ hcY hcZ hYa hZa hYb hZb h1 h2 hn
    refine twoColored_corner_of_sep hM hY hZ hXY hXZ hcY hcZ h1 h2 ?_
    exact (Set.ncard_eq_zero (Set.toFinite _)).1 (Nat.le_zero.1 hn)
  | succ n ih =>
    intro Y Z hY hZ hXY hXZ hcY hcZ hYa hZa hYb hZb h1 h2 hn
    obtain h0 | ⟨g, hg⟩ := (sep Y.1 Z.1).eq_empty_or_nonempty
    · exact twoColored_corner_of_sep hM hY hZ hXY hXZ hcY hcZ h1 h2 h0
    obtain ⟨W, hW, hWg, hW'⟩ := M.elim Y.2 Z.2 hg
    have hWa : W a = s := (hW' a (sign_aux₂ _ _ s hs hYa hZa)).trans h1
    have hWb : W b = t := (hW' b (sign_aux₂ _ _ t ht hYb hZb)).trans h2
    have hWa0 : W a ≠ 0 := hWa.symm ▸ hs
    have hWb0 : W b ≠ 0 := hWb.symm ▸ ht
    have hXW : X.1 ≤ₛ W := fun e he => by
      have h3 := Covector.le_iff.1 hXY e he
      have h4 := Covector.le_iff.1 hXZ e he
      have h5 : e ∉ sep Y.1 Z.1 := fun h => by
        have : e ∈ sep X.1 X.1 := ⟨he, h3.trans (h.2.trans (by rw [h4]))⟩
        rw [sep_self] at this
        exact this
      rw [hW' e h5, comp_of_ne_zero (h3 ▸ he), h3]
    have hWcor : (⟨W, hW⟩ : M.Covector) ∈ M.level 2 := by
      rw [mem_level] at hX ⊢
      have h3 := corank_lt hW hXW fun h => hs (by rw [← hWa, ← h, mem_zeros.1 ha])
      have h4 : M.corank W ≠ M.rank := fun h =>
        hg.1 (((mem_topes_iff_corank hW).2 h).2 Y.1 Y.2 (mem_zeros.2 hWg))
      have := M.corank_le_rank W
      change M.corank W = 2
      omega
    have hsub : ∀ {A : Set E}, A ⊆ sep Y.1 Z.1 → g ∉ A → A.ncard ≤ n := fun {A} hA hgA => by
      have := Set.ncard_lt_ncard (Set.ssubset_iff_exists.2 ⟨hA, g, hg, hgA⟩) (Set.toFinite _)
      omega
    cases hcW : c ⟨W, hW⟩ with
    | true =>
      refine ih ⟨W, hW⟩ Z hWcor hZ hXW hXZ hcW hcZ (Or.inr hWa) hZa (Or.inr hWb) hZb
        ((comp_of_ne_zero (X := W) hWa0).trans hWa) ((comp_of_ne_zero (X := W) hWb0).trans hWb)
        (hsub (fun e he => ?_) fun h => h.1 hWg)
      by_contra h3
      have h4 := hW' e h3
      by_cases h5 : Y.1 e = 0
      · rw [comp_of_eq_zero h5] at h4
        have : e ∈ sep Z.1 Z.1 := ⟨h4 ▸ he.1, h4.symm.trans he.2⟩
        rw [sep_self] at this
        exact this
      · rw [comp_of_ne_zero h5] at h4
        exact h3 ⟨h5, h4.symm.trans he.2⟩
    | false =>
      refine ih Y ⟨W, hW⟩ hY hWcor hXY hXW hcY hcW hYa (Or.inr hWa) hYb (Or.inr hWb) ?_ ?_
        (hsub (fun e he => ?_) fun h => h.1 (h.2.trans (congrArg Neg.neg hWg)))
      · by_cases h : Y.1 a = 0
        · exact (comp_of_eq_zero h).trans hWa
        · exact (comp_of_ne_zero h).trans (sign_aux₁ _ _ hYa h)
      · by_cases h : Y.1 b = 0
        · exact (comp_of_eq_zero h).trans hWb
        · exact (comp_of_ne_zero h).trans (sign_aux₁ _ _ hYb h)
      · by_contra h3
        have h4 := hW' e h3
        rw [comp_of_ne_zero he.1] at h4
        have : e ∈ sep Y.1 Y.1 := ⟨he.1, he.2.trans (congrArg Neg.neg h4)⟩
        rw [sep_self] at this
        exact this

/-- For a point `a` and another point `b` of the line of a vertex `X` there is an edge at `X` with
the zero set `a` that has a given sign at `b`. -/
theorem exists_edge_above (hM : M.rank = 3) {X : M.Covector} (hX : X ∈ M.level 1) {a b : E}
    (ha : a ∈ zeros X.1) (hb : b ∈ zeros X.1) (ha' : ¬M.toMatroid.IsLoop a)
    (hab : b ∉ M.toMatroid.closure {a}) {t : SignType} (ht : t ≠ 0) :
    ∃ Y ∈ M.level 2, X ≤ Y ∧ zeros Y.1 = M.toMatroid.closure {a} ∧ Y.1 b = t := by
  classical
  have hP : M.IsPoint (M.toMatroid.closure {a}) :=
    ⟨M.toMatroid.isFlat_closure _, by rw [rk_closure, rk_singleton ha']⟩
  have hPX : M.toMatroid.closure {a} ⊆ zeros X.1 :=
    closure_zeros X.2 ▸ M.toMatroid.closure_subset_closure (Set.singleton_subset_iff.2 ha)
  obtain ⟨Y, hY⟩ := card_pos.1 (card_edges_above_zeros_eq hM hX hP hPX ▸ two_pos)
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hY
  have h4 : Y.1 b ≠ 0 := fun h => hab (h3 ▸ mem_zeros.2 h)
  by_cases h5 : Y.1 b = t
  · exact ⟨Y, h1, h2, h3, h5⟩
  have h6 : zeros (X.1 ∘ₛ -Y.1) = M.toMatroid.closure {a} := by
    rw [zeros_comp, zeros_neg, h3, Set.inter_eq_right.2 hPX]
  refine ⟨⟨X.1 ∘ₛ -Y.1, M.comp_mem X.2 (M.neg_mem Y.2)⟩, ?_, conforms_comp _ _, h6, ?_⟩
  · rw [mem_level] at h1 ⊢
    exact (corank_congr (h6.trans h3.symm)).trans h1
  · refine (comp_of_eq_zero (mem_zeros.1 hb)).trans ?_
    exact sign_aux₃ _ _ h4 ht h5

/-- **Two-coloured points and monochromatic lines.** Let the elements of an oriented matroid of rank
three have two colours, such that parallel elements have the same colour. Then all points of some
line have the same colour. -/
theorem exists_isLine_monochromatic (hM : M.rank = 3) (c : E → Bool)
    (hc : ∀ e f, ¬M.toMatroid.IsLoop f → f ∈ M.toMatroid.closure {e} → c f = c e) :
    ∃ L, M.IsLine L ∧ ∀ e ∈ L, ∀ f ∈ L, ¬M.toMatroid.IsLoop e → ¬M.toMatroid.IsLoop f →
      c e = c f := by
  classical
  by_contra! hcon
  -- the colour of an edge is the colour of its point
  let col : M.Covector → Bool := fun Y => decide (∃ e ∈ zeros Y.1, ¬M.toMatroid.IsLoop e ∧ c e)
  let tw : M.Covector → M.Covector → Prop := fun X T => ∃ Y ∈ M.level 2, ∃ Z ∈ M.level 2,
    X ≤ Y ∧ X ≤ Z ∧ Y ≤ T ∧ Z ≤ T ∧ col Y = true ∧ col Z = false
  -- at least four two-coloured corners at every vertex
  have h1 : ∀ X ∈ M.level 1, 4 ≤ #{T ∈ M.level 3 | X ≤ T ∧ tw X T} := by
    intro X hX
    obtain ⟨a, ha, b, hb, ha', hb', hca, hcb⟩ : ∃ a ∈ zeros X.1, ∃ b ∈ zeros X.1,
        ¬M.toMatroid.IsLoop a ∧ ¬M.toMatroid.IsLoop b ∧ c a = true ∧ c b = false := by
      obtain ⟨e, he, f, hf, he', hf', hne⟩ := hcon _ (isLine_zeros hM hX)
      cases h : c e with
      | true => exact ⟨e, he, f, hf, he', hf', h, by simpa [h] using hne⟩
      | false => exact ⟨f, hf, e, he, hf', he', by simpa [h] using hne, h⟩
    have hab : b ∉ M.toMatroid.closure {a} := fun h => by simp [hc a b hb' h, hca] at hcb
    have hba : a ∉ M.toMatroid.closure {b} := fun h => by simp [hc b a ha' h, hcb] at hca
    have h2 : ∀ s t : SignType, s ≠ 0 → t ≠ 0 →
        ∃ T ∈ ({T ∈ M.level 3 | X ≤ T ∧ tw X T} : Finset _), (T.1 a, T.1 b) = (s, t) := by
      intro s t hs ht
      obtain ⟨Y, hY, hXY, hYz, hYb⟩ := exists_edge_above hM hX ha hb ha' hab ht
      obtain ⟨Z, hZ, hXZ, hZz, hZa⟩ := exists_edge_above hM hX hb ha hb' hba hs
      have hYa : Y.1 a = 0 := mem_zeros.1 (hYz ▸ M.toMatroid.mem_closure_of_mem rfl (by simp))
      have hZb : Z.1 b = 0 := mem_zeros.1 (hZz ▸ M.toMatroid.mem_closure_of_mem rfl (by simp))
      have hcY : col Y = true := decide_eq_true ⟨a, mem_zeros.2 hYa, ha', hca⟩
      have hcZ : col Z = false := decide_eq_false fun ⟨e, he, he', hce⟩ => by
        rw [hZz] at he
        simp [hc b e he' he, hcb] at hce
      obtain ⟨T, hT, hXT, hTa, hTb, h⟩ := exists_twoColored_corner hM hX col ha hs ht _ Y Z hY hZ
        hXY hXZ hcY hcZ (.inl hYa) (.inr hZa) (.inr hYb) (.inl hZb)
        ((comp_of_eq_zero hYa).trans hZa) ((comp_of_ne_zero (hYb ▸ ht)).trans hYb) le_rfl
      exact ⟨T, mem_filter.2 ⟨hT, hXT, h⟩, by rw [hTa, hTb]⟩
    have h3 : ({1, -1} ×ˢ {1, -1} : Finset (SignType × SignType)) ⊆
        ({T ∈ M.level 3 | X ≤ T ∧ tw X T} : Finset _).image fun T => (T.1 a, T.1 b) := by
      rintro ⟨s, t⟩ hst
      rw [mem_product] at hst
      have h0 : ∀ u ∈ ({1, -1} : Finset SignType), u ≠ 0 := by decide
      obtain ⟨T, hT, h⟩ := h2 s t (h0 s hst.1) (h0 t hst.2)
      exact mem_image.2 ⟨T, hT, h⟩
    exact (card_le_card h3).trans card_image_le
  -- at most `2 k - 4` in a region with `k` corners
  have h2 : ∀ T ∈ M.level 3, #{X ∈ M.level 1 | X ≤ T ∧ tw X T} + 4 ≤
      2 * #{X ∈ M.level 1 | X ≤ T} := by
    intro T hT
    have h := card_twoColored_add_four_le (s := {X ∈ M.level 1 | X ≤ T})
      (t := {Y ∈ M.level 2 | Y ≤ T}) (r := (· ≤ ·)) col (card_edges_of_region hT).2
      (card_edges_of_vertex_region hT) card_vertices_of_edge_region
    refine le_trans (Nat.add_le_add_right (card_le_card fun X hX => ?_) 4) h
    obtain ⟨h3, h4, Y, hY, Z, hZ, h5, h6, h7, h8, h9, h10⟩ := mem_filter.1 hX
    exact mem_filter.2 ⟨mem_filter.2 ⟨h3, h4⟩, Y, mem_filter.2 ⟨hY, h7⟩, Z, mem_filter.2 ⟨hZ, h8⟩,
      h5, h6, h9, h10⟩
  have h3 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := M.level 1) (t := M.level 3)
    fun X T => X ≤ T ∧ tw X T
  simp only [bipartiteAbove, bipartiteBelow] at h3
  have h4 := sum_le_sum h1
  have h5 := sum_le_sum h2
  rw [sum_add_distrib, ← mul_sum, sum_card_vertices hM, ← h3] at h5
  simp only [sum_const, Nat.nsmul_eq_mul] at h4 h5
  have h6 := card_level_add hM
  omega

end TopComb.OrientedMatroid
