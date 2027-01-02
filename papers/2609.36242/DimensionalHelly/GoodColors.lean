module

public import DimensionalHelly.Retaining

/-!
# Color classes that contain a vertex, and the reduction of the dimension

* `lemma_4_1`: one of `d + 1` constraints at a vertex can be omitted, Lemma 4.1 of arXiv:2609.36242.
* `lemma_4_3`: an extreme point of a minimal retaining set lies in all members of at least
  `r - k + 1` color classes, Lemma 4.3.
* `lemma_4_5_admissible`, `lemma_4_5`: a retaining set of dimension `d' < d` retains the condition
  for `d'` and for some of the color classes, Lemma 4.5.
-/

@[expose] public section

noncomputable section

open Module Finset TopComb

namespace DimensionalHelly

variable {E ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
  {U : ι → Set E} {c : ι → κ} {d m k : ℕ} {R : Finset κ}

section Convex

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [Fintype ι] in
/-- **Lemma 4.1 of arXiv:2609.36242.** Let `v` be an extreme point of the convex set `Q` of
dimension at most `d`, and let `D i`, `i ∈ T`, be `d + 1` convex sets. If `Q ∩ ⋂ D i = {v}`, then
one of the sets `D i` can be omitted. -/
theorem lemma_4_1 {Q : Set E} (hQ : Convex ℝ Q) (hd : finrank ℝ (vectorSpan ℝ Q) ≤ d) {v : E}
    (hv : v ∈ Q.extremePoints ℝ) {D : ι → Set E} (hD : ∀ i, Convex ℝ (D i)) {T : Finset ι}
    (hT : #T = d + 1) (h : Q ∩ ⋂ i ∈ T, D i = {v}) :
    ∃ T' ⊆ T, #T' = d ∧ Q ∩ ⋂ i ∈ T', D i = {v} := by
  obtain ⟨i, hi, h'⟩ := exists_erase_eq_singleton hQ hd hv hD hT h
  exact ⟨T.erase i, erase_subset _ _, by rw [card_erase_of_mem hi, hT, Nat.add_sub_cancel], h'⟩

/-- **Lemma 4.3 of arXiv:2609.36242.** Let `Q` be a minimal retaining set of dimension at most `d`.
Then every extreme point of `Q` belongs to every member of at least `r - k + 1` color classes. -/
theorem lemma_4_3 (hU : ∀ i, Convex ℝ (U i)) (hm : 1 ≤ m) (hmk : m ≤ k) (hkR : k ≤ #R)
    {Q : Set E} (hQ₀ : IsMinimalRetaining U c d m k R Q) (hd : finrank ℝ (vectorSpan ℝ Q) ≤ d)
    {v : E} (hv : v ∈ Q.extremePoints ℝ) :
    ∃ I ⊆ R, #I = #R - k + 1 ∧ v ∈ commonInter U c I := by
  obtain ⟨-, hQ, hret⟩ := hQ₀.prop
  obtain ⟨G, A, hGA, hsub⟩ := lemma_4_2_vertex hQ₀ hv
  obtain ⟨i₀, hi₀, hne⟩ := hret G A hGA
  -- `d` members `A'` of `G` that cut out the point `v`
  have hT : insert i₀ A ⊆ G := insert_subset (mem_sdiff.1 hi₀).1 hGA.1.1
  obtain ⟨A', hA'T, hA', hA'v⟩ := lemma_4_1 (T := insert i₀ A) hQ hd hv hU
    (by rw [card_insert_of_notMem (mem_sdiff.1 hi₀).2, hGA.1.2.2])
    (hne.subset_singleton_iff.1 (hsub i₀ hi₀))
  have hA'G : A' ⊆ G := hA'T.trans hT
  have hvA' : ∀ i ∈ A', v ∈ U i := by
    have : v ∈ Q ∩ ⋂ i ∈ A', U i := by rw [hA'v]; exact Set.mem_singleton v
    exact Set.mem_iInter₂.1 this.2
  have hvU {F : Finset ι} (hF : IsRequired c d m k R F A') : ∃ i ∈ F \ A', v ∈ U i := by
    obtain ⟨i, hi, x, hxQ, hx⟩ := hret F A' hF
    have hxv : x ∈ Q ∩ ⋂ i ∈ A', U i :=
      ⟨hxQ, Set.mem_iInter₂.2 fun j hj => Set.mem_iInter₂.1 hx j (mem_insert_of_mem hj)⟩
    rw [hA'v] at hxv
    obtain rfl : x = v := hxv
    exact ⟨i, hi, Set.mem_iInter₂.1 hx i (mem_insert_self _ _)⟩
  -- the bad members and the bad colors
  let V : Finset ι := open Classical in (colored c R).filter fun i => v ∉ U i
  have hV {i : ι} : i ∈ V ↔ c i ∈ R ∧ v ∉ U i := by simp [V]
  have hVR : V ⊆ colored c R := fun i hi => mem_colored.2 (hV.1 hi).1
  have hdisj : Disjoint A' V := disjoint_left.2 fun i hi hiV => (hV.1 hiV).2 (hvA' i hi)
  have hbad : #(V.image c) < k := by
    rcases hGA.2 with ⟨hGR, hG, hGk⟩ | ⟨hG, hlt⟩
    · by_contra! hk
      -- `m` bad members that have at least `k` colors together with `A'`
      have hcol : k ≤ #(A'.image c) + m := by
        have h1 : G.image c ⊆ A'.image c ∪ (G \ A').image c := by
          rw [← image_union, union_sdiff_of_subset hA'G]
        have h2 := (card_le_card h1).trans (card_union_le _ _)
        have h3 : #((G \ A').image c) ≤ #(G \ A') := card_image_le
        rw [card_sdiff_of_subset hA'G, hG, hA'] at h3
        omega
      obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq (s := V.image c \ A'.image c)
        (n := k - #(A'.image c)) (by have := le_card_sdiff (A'.image c) (V.image c); omega)
      have hVm : m ≤ #V := (hmk.trans hk).trans card_image_le
      obtain ⟨B, -, hBV, hB, hBJ⟩ := exists_superset_of_colors (c := c) (empty_subset V)
        (hJ.trans sdiff_subset) (N := m) (by rw [card_empty]; omega) hVm
      have hA'B : Disjoint A' B := hdisj.mono_right hBV
      have hcolors : k ≤ #((A' ∪ B).image c) := by
        have h1 : A'.image c ∪ J ⊆ (A' ∪ B).image c := by
          rw [image_union]
          exact union_subset_union_right (subset_union_right.trans hBJ)
        have h2 := card_le_card h1
        rw [card_union_of_disjoint (disjoint_of_subset_right hJ disjoint_sdiff), hJc] at h2
        omega
      have hcard : #(A' ∪ B) = d + m := by rw [card_union_of_disjoint hA'B, hA', hB]
      obtain ⟨i, hi, hvi⟩ := hvU (F := A' ∪ B)
        ⟨⟨subset_union_left, fun h => by rw [← h] at hcard; omega, hA'⟩,
          Or.inl ⟨union_subset (hA'G.trans hGR) (hBV.trans hVR), hcard, hcolors⟩⟩
      refine (hV.1 (hBV ?_)).2 hvi
      rw [union_sdiff_left] at hi
      exact (mem_sdiff.1 hi).1
    · obtain ⟨i, hi, hvi⟩ := hvU (F := colored c R) ⟨⟨hG ▸ hA'G, by
        rw [← hG]
        rintro rfl
        have h1 := card_le_card hT
        rw [card_insert_of_notMem (mem_sdiff.1 hi₀).2, hGA.1.2.2] at h1
        omega, hA'⟩, Or.inr ⟨rfl, hlt⟩⟩
      have h1 : V ⊆ colored c R \ insert i A' := fun j hj =>
        mem_sdiff.2 ⟨mem_colored.2 (hV.1 hj).1, fun h => by
          rcases mem_insert.1 h with rfl | h
          · exact (hV.1 hj).2 hvi
          · exact (hV.1 hj).2 (hvA' j h)⟩
      have h2 := card_le_card h1
      have h3 : insert i A' ⊆ colored c R := insert_subset (mem_sdiff.1 hi).1 (hG ▸ hA'G)
      rw [card_sdiff_of_subset h3, card_insert_of_notMem (mem_sdiff.1 hi).2, hA'] at h2
      have h4 : #(V.image c) ≤ #V := card_image_le
      omega
  obtain ⟨I, hI, hIc⟩ := exists_subset_card_eq (s := R \ V.image c) (n := #R - k + 1)
    (by have := le_card_sdiff (V.image c) R; omega)
  refine ⟨I, hI.trans sdiff_subset, hIc, mem_commonInter.2 fun i hi => ?_⟩
  by_contra hvi
  have := mem_sdiff.1 (hI hi)
  exact this.2 (mem_image_of_mem c (hV.2 ⟨this.1, hvi⟩))

end Convex

/-- **Lemma 4.5 of arXiv:2609.36242**, first part: if `(d, r, m, k)` is in the range of Theorem 1.7,
`j ≤ d - d'`, `j ≤ k - 1` and `k' ≤ m' + d'`, where `k' = k - j` and `m' = min m k'`, then
`(d', r - j, m', k')` is in this range too. -/
theorem lemma_4_5_admissible {d r m k d' j : ℕ} (hr : d + 1 ≤ r) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hkr : k ≤ r) (hd' : d' < d) (hjd : j ≤ d - d') (hjk : j ≤ k - 1)
    (h : k - j ≤ min m (k - j) + d') :
    d' + 1 ≤ r - j ∧ 1 ≤ min m (k - j) ∧ min m (k - j) ≤ r - j ∧ min m (k - j) ≤ k - j ∧
      k - j ≤ min (min m (k - j) + d') (r - j) := by
  omega

/-- **Lemma 4.5 of arXiv:2609.36242**, second part. Let `Q` retain the condition for `(d, r, m, k)`
and the colors in `R₀`. Let `R ⊆ R₀` be obtained by omitting `j` colors, and let `d' < d` with
`j ≤ d - d'` and `j ≤ k - 1`. Then `Q` retains the condition for the colors in `R` and the
parameters `(d', r - j, min m (k - j), k - j)`. In the application `d'` is the dimension of `Q`. -/
theorem lemma_4_5 (hc : Function.Surjective c) {R₀ : Finset κ} (hR : R ⊆ R₀) (hd₀ : d + 1 ≤ #R₀)
    (hm : 1 ≤ m) {d' j : ℕ} (hd' : d' < d) (hj : #R + j = #R₀) (hjd : j ≤ d - d') (hjk : j ≤ k - 1)
    (hk : k ≤ #R₀) {Q : Set E} (hret : Retains U c d m k R₀ Q) :
    Retains U c d' (min m (k - j)) (k - j) R Q := by
  intro G A hGA
  by_contra! hcon
  obtain ⟨⟨hAG, hne, hA⟩, hG⟩ := hGA
  have hGV : G ⊆ colored c R := by
    rcases hG with h | h
    · exact h.1
    · exact h.1.subset
  have hVV : colored c R ⊆ colored c R₀ := fun i hi => mem_colored.2 (hR (mem_colored.1 hi))
  -- `d' + 1` members without a common point in `Q`
  obtain ⟨i, hi⟩ : (G \ A).Nonempty := by
    rw [sdiff_nonempty]
    exact fun h => hne (hAG.antisymm h)
  have hempty := hcon i hi
  have hT : insert i A ⊆ G := insert_subset (mem_sdiff.1 hi).1 hAG
  have hTc : #(insert i A) = d' + 1 := by rw [card_insert_of_notMem (mem_sdiff.1 hi).2, hA]
  -- a required family that contains them
  suffices h : ∃ F : Finset ι, G ⊆ F ∧ d + 1 ≤ #F ∧
      ((F ⊆ colored c R₀ ∧ #F = d + m ∧ k ≤ #(F.image c)) ∨
        (F = colored c R₀ ∧ #(colored c R₀) < d + m)) by
    obtain ⟨F, hGF, hF, h⟩ := h
    obtain ⟨A₁, hA₁, hA₁F, hA₁d⟩ := exists_subsuperset_card_eq (hT.trans hGF)
      (by omega : _ ≤ d) (by omega)
    obtain ⟨i', -, x, hxQ, hx⟩ := hret F A₁ ⟨⟨hA₁F, by rintro rfl; omega, hA₁d⟩, h⟩
    have : x ∈ Q ∩ ⋂ j ∈ insert i A, U j :=
      ⟨hxQ, Set.mem_iInter₂.2 fun j hj =>
        Set.mem_iInter₂.1 hx j (mem_insert_of_mem (hA₁ hj))⟩
    rw [hempty] at this
    exact this
  rcases lt_or_ge #(colored c R₀) (d + m) with hlt | hge
  · exact ⟨_, hGV.trans hVV, hd₀.trans (card_le_card_colored hc R₀), Or.inr ⟨rfl, hlt⟩⟩
  · have hjc : #(R₀ \ R) = j := by rw [card_sdiff_of_subset hR]; omega
    have hGc : #G ≤ d' + min m (k - j) := by
      rcases hG with h | h
      · exact h.2.1.le
      · rw [h.1]; exact h.2.le
    obtain ⟨F, hF1, hF2, hF3, hF4⟩ := exists_superset_of_colors (c := c) (hGV.trans hVV)
      (J := R₀ \ R) (by rw [image_colored hc]; exact sdiff_subset) (N := d + m) (by omega) hge
    refine ⟨F, hF1, by omega, Or.inl ⟨hF2, hF3, ?_⟩⟩
    have hGR : G.image c ⊆ R := by
      rw [← image_colored hc R]; exact image_subset_image hGV
    have h1 := card_le_card hF4
    rw [card_union_of_disjoint (disjoint_of_subset_left hGR disjoint_sdiff), hjc] at h1
    have h2 : k - j ≤ #(G.image c) := by
      rcases hG with h | h
      · exact h.2.2
      · rw [h.1, image_colored hc]; omega
    omega

end DimensionalHelly
