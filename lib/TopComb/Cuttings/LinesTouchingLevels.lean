module

public import TopComb.Cuttings.LineLevels

@[expose] public section

/-!
# Lines that meet a part of a level

Let finitely many lines `l i` in general position be given. A line that meets a part of the level
`k` contains one of the edges of this part, since exactly two lines pass through each turn. So a
part of a level with `t` turns meets at most `t + 1` of the lines.

## Main results

* `eventuallyEq_of_lineHeight_eq`: a line through a point of a level that is not a turn agrees with
  the level close to this point.
* `card_touching_le`: **a part of a level with `t` turns meets at most `t + 1` lines**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Lemma 4.7.1.
-/

noncomputable section

open Module Set Filter Topology TopComb.KSets

namespace TopComb.Cuttings

variable {ι : Type*} [Fintype ι] {l : ι → ℝ × ℝ} {k : ℕ} {x t : ℝ}

/-- In general position a line through a point of a level that is not a turn agrees with the level
close to this point. -/
theorem eventuallyEq_of_lineHeight_eq (hl : LinesInGeneralPosition l) (hk : k < Fintype.card ι)
    (hx : x ∉ turns l k) {i : ι} (hi : lineHeight (l i) x = lineLevel l k x) :
    lineLevel l k =ᶠ[𝓝 x] lineHeight (l i) := by
  classical
  obtain ⟨j, hj⟩ := exists_eventuallyEq_of_notMem_turns hk hx
  by_cases hij : i = j
  · exact hij ▸ hj
  exfalso
  have hslope : (l i).1 ≠ (l j).1 := fun h => hij (hl.1 h)
  have hij0 : lineHeight (l i) x = lineHeight (l j) x := hi.trans hj.self_of_nhds
  -- the other lines do not pass through the point
  let B : Finset ι := Finset.univ.filter fun m => m ≠ i ∧ lineHeight (l m) x < lineHeight (l j) x
  have h1 : ∀ᶠ z in 𝓝 x, ∀ m, m ≠ i → m ≠ j →
      (lineHeight (l m) z < lineHeight (l j) z ↔ m ∈ B) ∧
        lineHeight (l m) z ≠ lineHeight (l j) z := by
    refine eventually_all.2 fun m => ?_
    by_cases hm : m = i ∨ m = j
    · exact .of_forall fun _ h h' => absurd hm (not_or.2 ⟨h, h'⟩)
    obtain ⟨hmi, hmj⟩ := not_or.1 hm
    have hne : lineHeight (l m) x ≠ lineHeight (l j) x := fun h =>
      hl.2 i j m hij (Ne.symm hmi) (Ne.symm hmj) x hij0 (hij0.trans h.symm)
    simp only [B, Finset.mem_filter_univ]
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [(continuous_lineHeight (l m)).continuousAt.eventually_lt
        (continuous_lineHeight (l j)).continuousAt h] with z hz _ _
      exact ⟨⟨fun _ => ⟨hmi, h⟩, fun _ => hz⟩, hz.ne⟩
    · filter_upwards [(continuous_lineHeight (l j)).continuousAt.eventually_lt
        (continuous_lineHeight (l m)).continuousAt h] with z hz _ _
      exact ⟨⟨fun h' => absurd h' hz.not_gt, fun h' => absurd h'.2 h.not_gt⟩, hz.ne'⟩
  have hiB : i ∉ B := by simp [B]
  have hjB : j ∉ B := by simp [B]
  -- the number of the lines below `l j` close to the point
  have key : ∀ z, (∀ m, m ≠ i → m ≠ j → (lineHeight (l m) z < lineHeight (l j) z ↔ m ∈ B) ∧
      lineHeight (l m) z ≠ lineHeight (l j) z) → lineLevel l k z = lineHeight (l j) z →
      (lineHeight (l i) z < lineHeight (l j) z → k = B.card + 1) ∧
        (lineHeight (l j) z < lineHeight (l i) z → k = B.card) := by
    intro z hz hkz
    obtain ⟨h2, h3⟩ := (lineLevel_eq_iff hk).1 hkz
    constructor <;> intro h
    · have h4 : (Finset.univ.filter fun m => lineHeight (l m) z < lineHeight (l j) z) =
          insert i B := by
        ext m
        rw [Finset.mem_filter_univ, Finset.mem_insert]
        by_cases hmi : m = i
        · simp [hmi, h]
        by_cases hmj : m = j
        · simp [hmj, hjB, Ne.symm hij]
        · simp [hmi, (hz m hmi hmj).1]
      have h5 : (Finset.univ.filter fun m => lineHeight (l m) z ≤ lineHeight (l j) z) ⊆
          insert j (insert i B) := by
        intro m hm
        rw [Finset.mem_filter_univ] at hm
        rw [Finset.mem_insert, ← h4, Finset.mem_filter_univ, or_iff_not_imp_left]
        intro hmj
        by_cases hmi : m = i
        · rwa [hmi]
        · exact hm.lt_of_ne (hz m hmi hmj).2
      have h6 := Finset.card_le_card h5
      have h7 := Finset.card_insert_le j (insert i B)
      rw [h4] at h2
      rw [Finset.card_insert_of_notMem hiB] at h2 h7
      omega
    · have h4 : (Finset.univ.filter fun m => lineHeight (l m) z < lineHeight (l j) z) = B := by
        ext m
        rw [Finset.mem_filter_univ]
        by_cases hmi : m = i
        · simp [hmi, h.not_gt, hiB]
        by_cases hmj : m = j
        · simp [hmj, hjB]
        · exact (hz m hmi hmj).1
      have h5 : (Finset.univ.filter fun m => lineHeight (l m) z ≤ lineHeight (l j) z) ⊆
          insert j B := by
        intro m hm
        rw [Finset.mem_filter_univ] at hm
        rw [Finset.mem_insert, ← h4, Finset.mem_filter_univ, or_iff_not_imp_left]
        intro hmj
        by_cases hmi : m = i
        · rw [hmi] at hm
          exact absurd h hm.not_gt
        · exact hm.lt_of_ne (hz m hmi hmj).2
      have h6 := Finset.card_le_card h5
      have h7 := Finset.card_insert_le j B
      rw [h4] at h2
      omega
  -- the order of `l i` and `l j` is different on the two sides
  have hev := h1.and hj
  obtain ⟨z, ⟨hz, hzk⟩, hzx⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Iio x))).exists
  obtain ⟨w, ⟨hw, hwk⟩, hwx⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Ioi x))).exists
  have hzx : z < x := hzx
  have hwx : x < w := hwx
  have h2 := key z hz hzk
  have h3 := key w hw hwk
  have h4 : ∀ y, lineHeight (l i) y - lineHeight (l j) y = ((l i).1 - (l j).1) * (y - x) := by
    intro y
    simp only [lineHeight] at hij0 ⊢
    linear_combination hij0
  rcases lt_or_gt_of_ne hslope with h5 | h5
  · have h6 := h3.1 (sub_neg.1 (by
      rw [h4]; exact mul_neg_of_neg_of_pos (by linarith) (by linarith)))
    have h7 := h2.2 (sub_pos.1 (by
      rw [h4]; exact mul_pos_of_neg_of_neg (by linarith) (by linarith)))
    omega
  · have h6 := h2.1 (sub_neg.1 (by
      rw [h4]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)))
    have h7 := h3.2 (sub_pos.1 (by rw [h4]; exact mul_pos (by linarith) (by linarith)))
    omega

/-- **The lines that meet a part of a level** (J. Matoušek, *Lectures on Discrete Geometry*, Lemma
4.7.1(i)). Let the lines be in general position, and let `I` be an interval that is a neighbourhood
of each turn of the level `k` in `I`. If `I` contains `t` turns, then at most `t + 1` lines meet the
part of the level over `I`: each of these lines contains one of its `t + 1` edges. -/
theorem card_touching_le (hl : LinesInGeneralPosition l) (hk : k < Fintype.card ι) {I : Set ℝ}
    (hI : I.OrdConnected) (hend : ∀ x ∈ I, x ∈ turns l k → I ∈ 𝓝 x) :
    {i | ∃ x ∈ I, lineHeight (l i) x = lineLevel l k x}.ncard ≤
      {x ∈ (turns l k : Set ℝ) | x ∈ I}.ncard + 1 := by
  classical
  let T : Finset ℝ := (turns l k).filter (· ∈ I)
  have hT : {x ∈ (turns l k : Set ℝ) | x ∈ I} = T := by
    ext x
    simp [T]
  have hleft : (Finset.univ.filter fun i => ∃ x ∈ I, lineHeight (l i) x = lineLevel l k x) =
      {i | ∃ x ∈ I, lineHeight (l i) x = lineLevel l k x} := by simp
  rw [hT, Set.ncard_coe_finset, ← hleft, Set.ncard_coe_finset]
  -- a point in the interior of an edge on the line
  have h1 : ∀ i, (∃ x ∈ I, lineHeight (l i) x = lineLevel l k x) →
      ∃ z ∈ I, z ∉ turns l k ∧ lineLevel l k =ᶠ[𝓝 z] lineHeight (l i) := by
    rintro i ⟨x, hx, hi⟩
    by_cases hxt : x ∈ turns l k
    · -- a turn is the common point of exactly two lines
      obtain ⟨a, b, ha, hb, ha0, hb0, hab⟩ := exists_sides l hk x
      have hab := hab.1 (mem_turns_iff_mem_turnSet.1 hxt)
      have hF : ∀ᶠ z in 𝓝 x, z ∈ I ∧ (z ∈ turns l k → z = x) := by
        have hIx : ∀ᶠ z in 𝓝 x, z ∈ I := hend x hx hxt
        refine hIx.and ?_
        have h2 : IsClosed ((turns l k).erase x : Set ℝ) := (Finset.finite_toSet _).isClosed
        filter_upwards [h2.isOpen_compl.mem_nhds (by simp)] with z hz hz'
        by_contra hne
        exact hz (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hz'⟩))
      have key : ∀ F : Filter ℝ, F.NeBot → F ≤ 𝓝 x → (∀ᶠ z in F, z ≠ x) →
          lineLevel l k =ᶠ[F] lineHeight (l i) →
          ∃ z ∈ I, z ∉ turns l k ∧ lineLevel l k =ᶠ[𝓝 z] lineHeight (l i) := by
        intro F _ hFx hne h
        obtain ⟨z, ⟨hzI, hz⟩, hzx, hzi⟩ := ((hF.filter_mono hFx).and (hne.and h)).exists
        have h3 : z ∉ turns l k := fun h => hzx (hz h)
        exact ⟨z, hzI, h3, eventuallyEq_of_lineHeight_eq hl hk h3 hzi.symm⟩
      have h3 : i = a ∨ i = b := by
        by_contra! h4
        exact hl.2 a b i (fun h => hab (congrArg l h)) h4.1.symm h4.2.symm x (ha0.trans hb0.symm)
          (ha0.trans hi.symm)
      rcases h3 with rfl | rfl
      · refine key (𝓝[<] x) inferInstance nhdsWithin_le_nhds ?_ ha
        filter_upwards [self_mem_nhdsWithin] with z hz using ne_of_lt hz
      · refine key (𝓝[>] x) inferInstance nhdsWithin_le_nhds ?_ hb
        filter_upwards [self_mem_nhdsWithin] with z hz using ne_of_gt hz
    · exact ⟨x, hx, hxt, eventuallyEq_of_lineHeight_eq hl hk hxt hi⟩
  choose! z hzI hzt hz using h1
  -- the number of the turns to the left determines the edge
  rw [← Finset.card_range (T.card + 1)]
  refine Finset.card_le_card_of_injOn (fun i => (T.filter (· < z i)).card) (fun i _ => ?_) ?_
  · exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_filter_le _ _)))
  have key : ∀ i j, (∃ x ∈ I, lineHeight (l i) x = lineLevel l k x) →
      (∃ x ∈ I, lineHeight (l j) x = lineLevel l k x) → z i ≤ z j →
      (T.filter (· < z i)).card = (T.filter (· < z j)).card → i = j := by
    intro i j hi hj hij h
    have h2 : T.filter (· < z i) = T.filter (· < z j) := Finset.eq_of_subset_of_card_le
      (Finset.monotone_filter_right _ fun c _ hc => lt_of_lt_of_le hc hij) h.symm.le
    have h3 : ∀ x ∈ Icc (z i) (z j), ∃ ℓ, lineLevel l k =ᶠ[𝓝 x] lineHeight ℓ := by
      intro x hx
      by_contra h4
      have h5 : x ∈ turns l k := mem_turns.2 h4
      have h6 : x ∈ T := Finset.mem_filter.2 ⟨h5, hI.out (hzI i hi) (hzI j hj) hx⟩
      have h7 : x < z j := hx.2.lt_of_ne fun h8 => hzt j hj (h8 ▸ h5)
      have h8 : x ∈ T.filter (· < z i) := h2 ▸ Finset.mem_filter.2 ⟨h6, h7⟩
      exact absurd (Finset.mem_filter.1 h8).2 hx.1.not_gt
    obtain ⟨ℓ, hℓ⟩ := exists_line_of_forall_eventuallyEq isPreconnected_Icc h3
    have h4 := eq_of_lineHeight_eventuallyEq
      ((hz i hi).symm.trans (hℓ _ (left_mem_Icc.2 hij)))
    have h5 := eq_of_lineHeight_eventuallyEq
      ((hz j hj).symm.trans (hℓ _ (right_mem_Icc.2 hij)))
    exact hl.1 (congrArg Prod.fst (h4.trans h5.symm))
  intro i hi j hj h
  have hi := (Finset.mem_filter_univ i).1 (Finset.mem_coe.1 hi)
  have hj := (Finset.mem_filter_univ j).1 (Finset.mem_coe.1 hj)
  rcases le_total (z i) (z j) with h2 | h2
  · exact key i j hi hj h2 h
  · exact (key j i hj hi h2 h.symm).symm

end TopComb.Cuttings
