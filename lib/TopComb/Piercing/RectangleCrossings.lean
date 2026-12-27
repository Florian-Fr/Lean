module

public import TopComb.Piercing.RectangleRemoval

@[expose] public section

/-!
# Crossings with rectangles removed at one scale

Let `B` be a finite family of closed rectangles with labels and scales of removal as in
`TopComb.Piercing.RectangleLabels` and `TopComb.Piercing.RectangleRemoval`. A rectangle `S` *spans*
`T` in the direction `d` if the projection of `T` to the axis `d` is strictly contained in that of
`S` and the projections to the other axis intersect.

* `TopComb.Piercing.Rectangles.BoxFamily.IsRemoval.card_crosses_le`: for a rectangle `T` at most
  `256 * W` rectangles `H` that are removed at scale `W` cross `T` vertically with a label at
  distance at most `W / 2` such that the point `P H` does not lie at the height of `T`.
* `TopComb.Piercing.Rectangles.BoxFamily.Spans.inProj_lo_or_hi`,
  `TopComb.Piercing.Rectangles.BoxFamily.Spans.inProj_lo_or_hi_of_not_crosses`,
  `TopComb.Piercing.Rectangles.BoxFamily.corner_or_spans`: the position of the corners of two
  rectangles that intersect.

## References

* S. Zerbib, *A linear bound for piercing axis-parallel rectangles*, arXiv:2612.25000.
-/

noncomputable section

open Finset

namespace TopComb.Piercing.Rectangles.BoxFamily

variable {ι : Type*} {B : BoxFamily ι}

/-! ### Spanning pairs -/

variable (B) in
/-- `S` *spans* `T` in the direction `d`. -/
def Spans (d : Bool) (S T : ι) : Prop :=
  B.SProj d T S ∧ B.MeetProj (!d) S T

theorem MeetProj.symm {d : Bool} {S T : ι} (h : B.MeetProj d S T) : B.MeetProj d T S :=
  ⟨h.2, h.1⟩

theorem Crosses.spans {d : Bool} {S T : ι} (h : B.Crosses d S T) : B.Spans d S T :=
  ⟨h.1, (B.lo_le_hi _ _).trans h.2.2.1, h.2.1.trans (B.lo_le_hi _ _)⟩

/-- If `S` spans `T` in the direction `d`, then an end of the other projection of `S` lies in the
projection of `T`. -/
theorem Spans.inProj_lo_or_hi {d : Bool} {S T : ι} (h : B.Spans d S T) :
    B.InProj (!d) (B.lo (!d) S) T ∨ B.InProj (!d) (B.hi (!d) S) T := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h
  by_contra! hc
  have h6 : B.lo (!d) S < B.lo (!d) T := lt_of_not_ge fun h => hc.1 ⟨h, h4⟩
  have h7 : B.hi (!d) T < B.hi (!d) S := lt_of_not_ge fun h => hc.2 ⟨h5, h⟩
  have h8 := B.antichain T S fun e => by
    rcases Bool.eq_or_eq_not e d with rfl | rfl
    · exact ⟨h1, h2⟩
    · exact ⟨h6.le, h7.le⟩
  have h9 := h8 d
  rcases h3 with h3 | h3
  · exact h3.ne h9.1.symm
  · exact h3.ne h9.2

/-- If `S` spans `T` in the direction `d` without crossing it, then an end of the other projection
of `T` lies in the projection of `S`. -/
theorem Spans.inProj_lo_or_hi_of_not_crosses {d : Bool} {S T : ι} (h : B.Spans d S T)
    (hc : ¬ B.Crosses d S T) :
    B.InProj (!d) (B.lo (!d) T) S ∨ B.InProj (!d) (B.hi (!d) T) S := by
  obtain ⟨h1, h4, h5⟩ := h
  by_contra! h
  have h6 : B.lo (!d) T < B.lo (!d) S := lt_of_not_ge fun h' => h.1 ⟨h', h5⟩
  have h7 : B.hi (!d) S < B.hi (!d) T := lt_of_not_ge fun h' => h.2 ⟨h4, h'⟩
  exact hc ⟨h1, h6.le, h7.le, Or.inl h6⟩

variable (B) in
/-- The rectangle `T` contains a corner of `S`. -/
def Corner (S T : ι) : Prop :=
  ∀ d, B.InProj d (B.lo d S) T ∨ B.InProj d (B.hi d S) T

theorem sProj_of_meetProj {d : Bool} {S T : ι} (h : B.MeetProj d S T)
    (h1 : ¬ B.InProj d (B.lo d S) T) (h2 : ¬ B.InProj d (B.hi d S) T) : B.SProj d T S := by
  have h6 : B.lo d S < B.lo d T := lt_of_not_ge fun h' => h1 ⟨h', h.1⟩
  have h7 : B.hi d T < B.hi d S := lt_of_not_ge fun h' => h2 ⟨h.2, h'⟩
  exact ⟨h6.le, h7.le, Or.inl h6⟩

/-- If `S` and `T` intersect, then `T` contains a corner of `S` or `S` spans `T` in some
direction. -/
theorem corner_or_spans {S T : ι} (h : ∀ d, B.MeetProj d S T) :
    B.Corner S T ∨ ∃ d, B.Spans d S T := by
  by_contra! hc
  refine hc.1 fun d => ?_
  by_contra! h1
  exact hc.2 d ⟨sProj_of_meetProj (h d) h1.1 h1.2, h _⟩

/-! ### The crossings -/

section

variable [Fintype ι] {m : ℕ} {label scale : ι → ℕ} {wit : ι → ℝ} {P : ι → Bool → ℝ}

open scoped Classical in
/-- The bound for the rectangles `H` with labels in one cell. -/
theorem IsRemoval.card_crosses_cell_le (hL : B.IsLabeling m label wit)
    (hR : B.IsRemoval m label scale P) {w c : ℕ} {T : ι} (hw : w ≠ 0) (hwm : w ≤ m)
    (hc : label T / 2 ^ w = c ∨ label T / 2 ^ w = c + 1) :
    #{H | (scale H = w ∧ B.Crosses true H T ∧ 2 * label T ≤ 2 * label H + 2 ^ w ∧
      ¬ B.InProj true (P H true) T) ∧ label H / 2 ^ w = c} ≤ 2 * (64 * 2 ^ w) := by
  let E : Finset ℝ := ({H | B.Crosses true H T ∧ label H / 2 ^ w = c} : Finset ι).image wit
  have hE {x : ℝ} (hx : x ∈ E) : B.InProj false x T ∧
      #{U | B.SProj true T U ∧ label U / 2 ^ w = c ∧ B.InProj false x U} < 2 * 2 ^ w := by
    obtain ⟨H, hH, rfl⟩ := mem_image.1 hx
    simp only [mem_filter, mem_univ, true_and] at hH
    have := hL.card_lt hH.1 w hwm (by rwa [hH.2])
    rw [hH.2] at this
    exact ⟨hH.1.2.inProj (hL.wit_mem H), this⟩
  rcases E.eq_empty_or_nonempty with hE0 | hEne
  · rw [filter_eq_empty_iff.2, card_empty]
    · exact Nat.zero_le _
    · rintro H - ⟨⟨-, h, -⟩, h'⟩
      have : wit H ∈ E := mem_image_of_mem _ (by simp [h, h'])
      simp [hE0] at this
  obtain ⟨u, hu, hmin⟩ := exists_min_image E id hEne
  obtain ⟨v, hv, hmax⟩ := exists_max_image E id hEne
  simp only [id] at hmin hmax
  -- every rectangle in question lies over `u` or over `v`
  have key (H : ι) (hs : scale H = w) (hHT : B.Crosses true H T)
      (hy : ¬ B.InProj true (P H true) T) (hcH : label H / 2 ^ w = c) :
      B.InProj false u H ∨ B.InProj false v H := by
    by_contra! hcon
    have hwH : wit H ∈ E := mem_image_of_mem _ (by simp [hHT, hcH])
    have hw1 := hL.wit_mem H
    have hu1 : u < B.lo false H := lt_of_not_ge fun h =>
      hcon.1 ⟨h, (hmin _ hwH).trans hw1.2⟩
    have hv1 : B.hi false H < v := lt_of_not_ge fun h =>
      hcon.2 ⟨hw1.1.trans (hmax _ hwH), h⟩
    set z := P H false
    have hz : B.InProj false z H := hR.mem H false
    have huz : u ≤ z := hu1.le.trans hz.1
    have hzv : z ≤ v := hz.2.trans hv1.le
    -- many rectangles through `P H` are strictly taller than `T`
    have hQ : ∃ Q : Finset ι, 8 * 2 ^ w ≤ #Q ∧ ∀ U ∈ Q, B.InProj false z U ∧
        label U / 2 ^ w = c ∧ B.SProj true T U := by
      obtain ⟨-, h1, h2⟩ := hR.removable H (by rwa [hs])
      rw [hs] at h1 h2
      have hPy := hR.mem H true
      rcases lt_or_ge (P H true) (B.lo true T) with hlt | hge
      · refine ⟨_, h1, fun U hU => ?_⟩
        simp only [mem_filter, mem_univ, true_and] at hU
        obtain ⟨-, hU1, hU2, hU3⟩ := hU
        have h3 := (hU1 true).1.trans_lt hlt
        exact ⟨hU1 false, hU2.trans hcH, h3.le, hHT.1.2.1.trans hU3, Or.inl h3⟩
      · have hgt : B.hi true T < P H true := lt_of_not_ge fun h => hy ⟨hge, h⟩
        refine ⟨_, h2, fun U hU => ?_⟩
        simp only [mem_filter, mem_univ, true_and] at hU
        obtain ⟨-, hU1, hU2, hU3⟩ := hU
        have h3 := hgt.trans_le (hU1 true).2
        exact ⟨hU1 false, hU2.trans hcH, hU3.trans hHT.1.1, h3.le, Or.inr h3⟩
    obtain ⟨Q, hQc, hQ⟩ := hQ
    -- four points of `E` meet all their projections
    obtain ⟨z₁, hz₁, hmax₁⟩ := exists_max_image {x ∈ E | x ≤ z} id
      ⟨u, mem_filter.2 ⟨hu, huz⟩⟩
    obtain ⟨z₂, hz₂, hmin₂⟩ := exists_min_image {x ∈ E | z ≤ x} id
      ⟨v, mem_filter.2 ⟨hv, hzv⟩⟩
    simp only [id, mem_filter, and_imp] at hmax₁ hmin₂ hz₁ hz₂
    let N : ℝ → Finset ι := fun x =>
      {U | B.SProj true T U ∧ label U / 2 ^ w = c ∧ B.InProj false x U}
    have hsub : Q ⊆ (N u ∪ N v) ∪ (N z₁ ∪ N z₂) := by
      intro U hU
      obtain ⟨hU1, hU2, hU3⟩ := hQ U hU
      have : B.InProj false u U ∨ B.InProj false v U ∨ B.InProj false z₁ U ∨
          B.InProj false z₂ U := by
        by_cases hUT : B.SProj false U T
        · have hwU : wit U ∈ E := mem_image_of_mem _ (by simp [Crosses, hU2, hU3, hUT])
          have hw2 := hL.wit_mem U
          rcases le_total (wit U) z with h | h
          · exact Or.inr (Or.inr (Or.inl
              ⟨hw2.1.trans (hmax₁ _ hwU h), hz₁.2.trans hU1.2⟩))
          · exact Or.inr (Or.inr (Or.inr
              ⟨hU1.1.trans hz₂.2, (hmin₂ _ hwU h).trans hw2.2⟩))
        · have huT := (hE hu).1
          have hvT := (hE hv).1
          by_cases h1 : B.lo false U ≤ B.lo false T
          · exact Or.inl ⟨h1.trans huT.1, huz.trans hU1.2⟩
          · refine Or.inr (Or.inl ⟨hU1.1.trans hzv, hvT.2.trans (le_of_not_gt fun h2 => ?_)⟩)
            exact hUT ⟨(not_le.1 h1).le, h2.le, Or.inr h2⟩
      simp only [mem_union, N, mem_filter, mem_univ, true_and, hU2, hU3]
      tauto
    have h1 := card_le_card hsub
    have h2 := card_union_le (N u ∪ N v) (N z₁ ∪ N z₂)
    have h3 := card_union_le (N u) (N v)
    have h4 := card_union_le (N z₁) (N z₂)
    have h5 : #(N u) < 2 * 2 ^ w := (hE hu).2
    have h6 : #(N v) < 2 * 2 ^ w := (hE hv).2
    have h7 : #(N z₁) < 2 * 2 ^ w := (hE hz₁.1).2
    have h8 : #(N z₂) < 2 * 2 ^ w := (hE hz₂.1).2
    omega
  -- the depth at the two points over a height of `T`
  have hdepth (x : ℝ) : #{H | (scale H = w ∧ B.Crosses true H T ∧
      2 * label T ≤ 2 * label H + 2 ^ w) ∧ B.InProj false x H} ≤ 64 * 2 ^ w := by
    refine hR.card_le w hwm (pt false x (B.lo true T)) _ (fun i hi => ?_) fun i hi j hj => ?_
    · simp only [mem_filter, mem_univ, true_and] at hi
      exact ⟨hi.1.1.le, mem_pt.2 ⟨hi.2, hi.1.2.1.1.inProj (inProj_lo _ _)⟩⟩
    · simp only [mem_filter, mem_univ, true_and] at hi hj
      have := hL.lt_of_crosses hi.1.2.1
      omega
  rw [two_mul (64 * 2 ^ w)]
  refine (card_le_card fun H hH => ?_).trans
    ((card_union_le _ _).trans (add_le_add (hdepth u) (hdepth v)))
  simp only [mem_filter, mem_univ, true_and, mem_union] at hH ⊢
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hH
  exact (key H h1 h2 h4 h5).imp (fun h => ⟨⟨h1, h2, h3⟩, h⟩) fun h => ⟨⟨h1, h2, h3⟩, h⟩

open scoped Classical in
/-- At most `256 * W` rectangles `H` that are removed at scale `W = 2 ^ w > 1` cross `T` vertically
with a label at distance at most `W / 2` such that the point `P H` does not lie at the height
of `T`. -/
theorem IsRemoval.card_crosses_le (hL : B.IsLabeling m label wit)
    (hR : B.IsRemoval m label scale P) {w : ℕ} {T : ι} (hw : w ≠ 0) (hwm : w ≤ m) :
    #{H | scale H = w ∧ B.Crosses true H T ∧ 2 * label T ≤ 2 * label H + 2 ^ w ∧
      ¬ B.InProj true (P H true) T} ≤ 256 * 2 ^ w := by
  have hpos : 0 < 2 ^ w := by positivity
  have h1 := hR.card_crosses_cell_le hL (T := T) hw hwm (Or.inl rfl)
  have hmaps : ∀ H, B.Crosses true H T → 2 * label T ≤ 2 * label H + 2 ^ w →
      label T / 2 ^ w = label H / 2 ^ w ∨ label T / 2 ^ w = label H / 2 ^ w + 1 := by
    intro H h2 h3
    have h4 := hL.lt_of_crosses h2
    have h5 : label H / 2 ^ w ≤ label T / 2 ^ w := Nat.div_le_div_right h4.le
    have h6 : label T / 2 ^ w ≤ label H / 2 ^ w + 1 := by
      rw [← Nat.add_div_right _ hpos]
      exact Nat.div_le_div_right (by omega)
    omega
  rcases Nat.eq_zero_or_pos (label T / 2 ^ w) with h0 | h0
  · refine ((card_le_card fun H hH => ?_).trans h1).trans (by omega)
    simp only [mem_filter, mem_univ, true_and] at hH ⊢
    refine ⟨hH, ?_⟩
    rcases hmaps H hH.2.1 hH.2.2.1 with h | h
    · exact h.symm
    · exact absurd (h.symm.trans h0) (Nat.succ_ne_zero _)
  · have h2 := hR.card_crosses_cell_le hL (T := T) (c := label T / 2 ^ w - 1) hw hwm
      (Or.inr (by omega))
    refine ((card_le_card fun H hH => ?_).trans ((card_union_le _ _).trans
      (add_le_add h1 h2))).trans (by omega)
    simp only [mem_filter, mem_univ, true_and, mem_union] at hH ⊢
    rcases hmaps H hH.2.1 hH.2.2.1 with h | h
    · exact Or.inl ⟨hH, h.symm⟩
    · exact Or.inr ⟨hH, by omega⟩

end

end TopComb.Piercing.Rectangles.BoxFamily
