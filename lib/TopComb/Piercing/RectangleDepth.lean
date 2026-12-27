module

public import TopComb.Piercing.RectangleDeletion
public import TopComb.Piercing.RectangleFamilies
public import TopComb.Piercing.RectanglePairs
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# The number of rectangles, the depth and the matching number

A finite family of axis-parallel rectangles in which no point lies in more than `D` members and no
`k + 1` members are pairwise disjoint has at most `1327104 * D * k` members.

* `TopComb.Piercing.Rectangles.depthBound`: this statement for all products of two nonempty
  intervals of any kind, with repetitions.
* `TopComb.Piercing.Rectangles.card_le_depth_mul_matchingNumber`: the inequality for the depth and
  the matching number.
* `TopComb.Piercing.Rectangles.BoxFamily.exists_matching`: the statement for closed rectangles such
  that a member that is contained in another one is equal to it.
* `TopComb.Piercing.Rectangles.exists_Icc_subset`: finitely many intervals contain closed bounded
  intervals with the same intersecting pairs.

The proof labels the rectangles, removes them scale by scale, distributes weights among the scales
and takes a random sample; see the modules `TopComb.Piercing.RectangleLabels`,
`TopComb.Piercing.RectangleRemoval`, `TopComb.Piercing.RectangleWeights` and
`TopComb.Piercing.RectangleSample`. To pass to a family in which no member strictly contains another
one, every rectangle is replaced by a minimal member of the family that it contains; this does not
increase the depth.

In the text the constant is `29491200`.

## References

* S. Zerbib, *A linear bound for piercing axis-parallel rectangles*, arXiv:2612.25000.
-/

noncomputable section

open Finset

namespace TopComb.Piercing.Rectangles

/-! ### Closed rectangles -/

open scoped Classical in
/-- A family of closed rectangles of depth at most `D`, in which a member that is contained in
another one is equal to it, has pairwise disjoint members whose number is at least the number of
rectangles divided by `1327104 * D`. This is the proposition on depth of arXiv:2612.25000. -/
theorem BoxFamily.exists_matching {ι : Type*} [Fintype ι] (B : BoxFamily ι) {D : ℕ} (hD : D ≠ 0)
    (hB : ∀ p, #{i | B.Mem p i} ≤ D) :
    ∃ s : Finset ι, (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ ∀ d, B.MeetProj d i j) ∧
      Fintype.card ι ≤ 1327104 * D * #s := by
  have hm : 2 ^ Nat.clog 2 D ≤ 2 * D := by
    rcases (Nat.one_le_iff_ne_zero.2 hD).eq_or_lt with h | h
    · simp [← h]
    · have h1 := Nat.pow_pred_clog_lt_self 2 h
      have h2 : Nat.clog 2 D = (Nat.clog 2 D).pred + 1 :=
        (Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h)).symm
      rw [h2, pow_succ]
      omega
  obtain ⟨L, rfl, hLm⟩ := exists_layeredFamily B
    fun p => (hB p).trans (Nat.le_pow_clog one_lt_two D)
  obtain ⟨x, h0, h1, hx⟩ := L.exists_probabilities
  obtain ⟨s, hs, hcard⟩ := exists_pairwise_not_le_card
    (r := fun i j => ∀ d, L.MeetProj d i j) (fun i j h d => (h d).symm) h0 h1
  refine ⟨s, hs, ?_⟩
  have h2 : (Fintype.card ι : ℝ) ≤ 663552 * 2 ^ L.m * #s := by
    refine hx.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hcard) (by positivity))
    congr!
  have h3 : ((2 : ℝ) ^ L.m) ≤ 2 * D := by
    rw [hLm]
    exact_mod_cast hm
  have h4 : (Fintype.card ι : ℝ) ≤ 1327104 * D * #s :=
    h2.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num))
      (Nat.cast_nonneg _)).trans (le_of_eq (by ring)))
  exact_mod_cast h4

/-! ### Reduction to closed rectangles -/

/-- Finitely many nonempty intervals contain closed bounded intervals such that two of the smaller
intervals intersect if the original ones do. -/
theorem exists_Icc_subset {ι : Type*} [Finite ι] {I : ι → Set ℝ} (hne : ∀ i, (I i).Nonempty)
    (hI : ∀ i, (I i).OrdConnected) :
    ∃ lo hi : ι → ℝ, (∀ i, lo i ≤ hi i) ∧ (∀ i, Set.Icc (lo i) (hi i) ⊆ I i) ∧
      ∀ i j, (I i ∩ I j).Nonempty → lo i ≤ hi j := by
  classical
  cases nonempty_fintype ι
  have hc (i j : ι) : ∃ c ∈ I i, (I i ∩ I j).Nonempty → c ∈ I j := by
    by_cases h : (I i ∩ I j).Nonempty
    · obtain ⟨c, h1, h2⟩ := h
      exact ⟨c, h1, fun _ => h2⟩
    · obtain ⟨c, h1⟩ := hne i
      exact ⟨c, h1, fun h' => absurd h' h⟩
  choose c hc1 hc2 using hc
  -- the chosen points in the interval `I i`
  let S : ι → Finset ℝ := fun i => {x ∈ univ.image fun p : ι × ι => c p.1 p.2 | x ∈ I i}
  have hS {i : ι} (a b : ι) (h : c a b ∈ I i) : c a b ∈ S i :=
    mem_filter.2 ⟨mem_image_of_mem (fun p : ι × ι => c p.1 p.2) (mem_univ (a, b)), h⟩
  have hSne (i : ι) : (S i).Nonempty := ⟨_, hS i i (hc1 i i)⟩
  refine ⟨fun i => (S i).min' (hSne i), fun i => (S i).max' (hSne i),
    fun i => min'_le_max' _ _, fun i => ?_, fun i j h => ?_⟩
  · exact (hI i).out (mem_filter.1 (min'_mem _ (hSne i))).2 (mem_filter.1 (max'_mem _ (hSne i))).2
  · exact (min'_le _ _ (hS i j (hc1 i j))).trans (le_max' _ _ (hS i j (hc2 i j h)))

/-- Every closed rectangle of a finite family contains a minimal member of the family. -/
theorem exists_minimal_box {ι : Type*} [Finite ι] (lo hi : Bool → ι → ℝ) (i : ι) :
    ∃ j, (∀ d, lo d i ≤ lo d j ∧ hi d j ≤ hi d i) ∧
      ∀ k, (∀ d, lo d j ≤ lo d k ∧ hi d k ≤ hi d j) → ∀ d, lo d k = lo d j ∧ hi d k = hi d j := by
  classical
  cases nonempty_fintype ι
  obtain ⟨j, hj, hmin⟩ := exists_min_image
    ({j | ∀ d, lo d i ≤ lo d j ∧ hi d j ≤ hi d i} : Finset ι)
    (fun j => ∑ d, (hi d j - lo d j)) ⟨i, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hj hmin
  refine ⟨j, hj, fun k hk => ?_⟩
  have h1 := hmin k fun d => ⟨(hj d).1.trans (hk d).1, (hk d).2.trans (hj d).2⟩
  rw [Fintype.sum_bool, Fintype.sum_bool] at h1
  have h2 := hk true
  have h3 := hk false
  rintro (_ | _)
  · constructor <;> linarith
  · constructor <;> linarith

/-- **The depth bound for rectangles.** A finite family of axis-parallel rectangles in which no
point lies in more than `D` members and no `k + 1` members are pairwise disjoint has at most
`1327104 * D * k` members. This is Theorem 2 of arXiv:2612.25000, where the constant is
`29491200`. -/
theorem depthBound : DepthBound 1327104 := by
  classical
  intro n F D k hF hD hk
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  have hD0 : D ≠ 0 := by
    rintro rfl
    obtain ⟨p, hp⟩ := (hF ⟨0, hn⟩).nonempty
    have h1 := hD p
    rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff] at h1
    exact h1 (mem_univ ⟨0, hn⟩) hp
  choose I J hI hI' hJ hJ' hIJ using hF
  obtain ⟨lx, hx, hlx, hsx, hmx⟩ := exists_Icc_subset hI hI'
  obtain ⟨ly, hy, hly, hsy, hmy⟩ := exists_Icc_subset hJ hJ'
  let lo : Bool → Fin n → ℝ := fun d => if d then ly else lx
  let hi : Bool → Fin n → ℝ := fun d => if d then hy else hx
  choose σ hσ hσm using exists_minimal_box lo hi
  have hle (d : Bool) (i : Fin n) : lo d i ≤ hi d i := by
    cases d
    exacts [hlx i, hly i]
  let B : BoxFamily (Fin n) :=
    { lo := fun d i => lo d (σ i)
      hi := fun d i => hi d (σ i)
      lo_le_hi := fun d i => hle d (σ i)
      antichain := fun i j h => hσm j (σ i) h }
  have hdepth (p : Bool → ℝ) : #{i | B.Mem p i} ≤ D := by
    refine (card_le_card fun i hi => ?_).trans (hD (p false, p true))
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    rw [hIJ i]
    have h1 := hi false
    have h2 := hi true
    exact ⟨hsx i ⟨(hσ i false).1.trans h1.1, h1.2.trans (hσ i false).2⟩,
      hsy i ⟨(hσ i true).1.trans h2.1, h2.2.trans (hσ i true).2⟩⟩
  obtain ⟨s, hs, hcard⟩ := B.exists_matching hD0 hdepth
  have hinj : Set.InjOn σ s := by
    intro i hi j hj hij
    by_contra hne
    refine hs i hi j hj hne fun d => ?_
    simp only [BoxFamily.MeetProj, B, hij]
    exact ⟨hle d _, hle d _⟩
  have h1 : #s ≤ k := by
    rw [← card_image_of_injOn hinj]
    refine hk _ fun a ha b hb hab => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 ha)
    obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_coe.1 hb)
    refine Set.disjoint_left.2 fun p hp hp' => ?_
    rw [hIJ] at hp hp'
    refine hs i hi j hj (fun h => hab (h ▸ rfl)) fun d => ?_
    cases d
    · exact ⟨hmx _ _ ⟨p.1, hp.1, hp'.1⟩, hmx _ _ ⟨p.1, hp'.1, hp.1⟩⟩
    · exact ⟨hmy _ _ ⟨p.2, hp.2, hp'.2⟩, hmy _ _ ⟨p.2, hp'.2, hp.2⟩⟩
  rw [Fintype.card_fin] at hcard
  exact hcard.trans (Nat.mul_le_mul_left _ h1)

/-- The depth bound holds with every larger constant. -/
theorem DepthBound.mono {A A' : ℕ} (h : DepthBound A) (hA : A ≤ A') : DepthBound A' :=
  fun n F D k hF hD hk => (h n F D k hF hD hk).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hA))

/-- The inequality `|F| ≤ A · D · ν(F)` for a finite family `F` of axis-parallel rectangles with
depth `D` and matching number `ν(F)`, with `A = 1327104`. Theorem 2 of arXiv:2612.25000. -/
theorem card_le_depth_mul_matchingNumber {ι : Type*} [Fintype ι] {F : ι → Set (ℝ × ℝ)}
    (hF : ∀ i, IsRectangle (F i)) :
    Fintype.card ι ≤ 1327104 * depth F * matchingNumber F :=
  depthBound.card_le_depth_mul_matchingNumber hF

end TopComb.Piercing.Rectangles
