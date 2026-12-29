module

public import TopComb.BorsukUlamLyusternikShnirelman

/-!
# Covers of the sphere by open sets and closed sets

If `m + 1` sets cover the sphere `S^m`, and each of them is open or closed, then one of the sets
contains a pair of antipodal points (`TopComb.BorsukUlam.exists_antipodal_mem_of_open_or_closed`).

The proof is the one of J. E. Greene, *A new short proof of Kneser's conjecture*, Amer. Math.
Monthly 109 (2002), 918–920, by induction on the number of closed sets in the cover.

* If all sets are open, a Lebesgue number `δ` of the cover gives closed sets `F i ⊆ U i` that still
  cover the sphere: `F i` is a finite union of closed balls of radius `δ / 2`. The theorem of
  Lyusternik and Shnirel'man for closed sets applies to them
  (`TopComb.BorsukUlam.exists_antipodal_mem_of_open_cover_lebesgue`).
* A closed set `F` without antipodal points has distances at most `2 - ε`
  (`TopComb.BorsukUlam.exists_dist_le_two_sub`), so the open set of all points at distance less than
  `ε / 2` from `F` has no antipodal points either
  (`TopComb.BorsukUlam.neg_notMem_thickening`). It replaces `F` in the cover.
-/

@[expose] public section

open Metric Set TopComb.Examples

namespace TopComb.BorsukUlam

variable {m : ℕ}

/-- The Lyusternik–Shnirel'man theorem for `m + 1` open sets that cover `S^m`, from the one for
closed sets: with a Lebesgue number of the cover, each open set is replaced by a finite union of
closed balls that it contains. -/
theorem exists_antipodal_mem_of_open_cover_lebesgue (U : Fin (m + 1) → Set (Sphere m))
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) : ∃ i x, x ∈ U i ∧ -x ∈ U i := by
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hcov.ge
  choose j hj using fun x : Sphere m ↦ hball x (mem_univ x)
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_finite_subcover_image (b := (univ : Set (Sphere m)))
    (c := fun x ↦ ball x (δ / 2)) (fun _ _ ↦ isOpen_ball)
    fun x _ ↦ mem_iUnion₂.2 ⟨x, mem_univ x, mem_ball_self (half_pos hδ)⟩
  let F (i : Fin (m + 1)) : Set (Sphere m) := ⋃ x ∈ {x ∈ T | j x = i}, closedBall x (δ / 2)
  have hFU (i) : F i ⊆ U i := iUnion₂_subset fun x hx ↦
    (closedBall_subset_ball (half_lt_self hδ)).trans (hx.2 ▸ hj x)
  obtain ⟨i, x, hx, hx'⟩ := exists_antipodal_mem_of_closed_cover F
    (fun i ↦ (hT.1.subset (Set.sep_subset T _)).isClosed_biUnion fun _ _ ↦ isClosed_closedBall)
    (eq_univ_of_forall fun y ↦ by
      obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (hT.2 (mem_univ y))
      exact mem_iUnion.2 ⟨j x, mem_iUnion₂.2 ⟨x, ⟨hx, rfl⟩, ball_subset_closedBall hy⟩⟩)
  exact ⟨i, x, hFU i hx, hFU i hx'⟩

theorem dist_self_neg (x : Sphere m) : dist x (-x) = 2 := by
  rw [Subtype.dist_eq, coe_neg_sphere, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul,
    mem_sphere_zero_iff_norm.1 x.2]
  norm_num

/-- Two points of the unit sphere at distance at least `2` are antipodal. -/
theorem eq_neg_of_two_le_dist {x y : Sphere m} (h : 2 ≤ dist x y) : y = -x := by
  have hx := mem_sphere_zero_iff_norm.1 x.2
  have hy := mem_sphere_zero_iff_norm.1 y.2
  have hp := parallelogram_law_with_norm ℝ x.1 y.1
  rw [Subtype.dist_eq, dist_eq_norm] at h
  have h0 : ‖x.1 + y.1‖ = 0 := by
    rw [hx, hy] at hp
    nlinarith [norm_nonneg (x.1 + y.1)]
  exact Subtype.ext ((neg_eq_of_add_eq_zero_right (norm_eq_zero.1 h0)).symm)

/-- The diameter of a closed set without antipodal points is less than `2`. -/
theorem exists_dist_le_two_sub {F : Set (Sphere m)} (hF : IsClosed F) (h : ∀ x ∈ F, -x ∉ F) :
    ∃ ε > 0, ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 2 - ε := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  have hcont : Continuous fun p : Sphere m × Sphere m ↦ dist p.1 p.2 :=
    continuous_fst.dist continuous_snd
  obtain ⟨p, hp, hmax⟩ := (hF.isCompact.prod hF.isCompact).exists_isMaxOn (hne.prod hne)
    hcont.continuousOn
  have hlt : dist p.1 p.2 < 2 := lt_of_not_ge fun hge ↦ by
    have h2 := (Set.mem_prod.1 hp).2
    rw [eq_neg_of_two_le_dist hge] at h2
    exact h _ (Set.mem_prod.1 hp).1 h2
  refine ⟨2 - dist p.1 p.2, sub_pos.2 hlt, fun x hx y hy ↦ ?_⟩
  rw [sub_sub_cancel]
  exact isMaxOn_iff.1 hmax (x, y) (Set.mem_prod.2 ⟨hx, hy⟩)

/-- If all distances in `F` are at most `2 - ε`, the points at distance less than `ε / 2` from `F`
contain no antipodal pair. -/
theorem neg_notMem_thickening {F : Set (Sphere m)} {ε : ℝ}
    (h : ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 2 - ε) {u : Sphere m} (hu : u ∈ thickening (ε / 2) F) :
    -u ∉ thickening (ε / 2) F := by
  intro hu'
  obtain ⟨x, hx, hux⟩ := mem_thickening_iff.1 hu
  obtain ⟨y, hy, huy⟩ := mem_thickening_iff.1 hu'
  have h1 := dist_self_neg u
  have h2 := dist_triangle4 u x y (-u)
  have h3 := h x hx y hy
  rw [dist_comm y] at h2
  linarith

/-- **The Lemma of Greene** (J. E. Greene, *A new short proof of Kneser's conjecture*, 2002): if
`m + 1` sets, each of them open or closed, cover the sphere `S^m`, then one of the sets contains a
pair of antipodal points. The proof follows the paper, by induction on the number of closed sets. -/
theorem exists_antipodal_mem_of_open_or_closed (C : Fin (m + 1) → Set (Sphere m))
    (hC : ∀ i, IsOpen (C i) ∨ IsClosed (C i)) (hcov : ⋃ i, C i = univ) :
    ∃ i x, x ∈ C i ∧ -x ∈ C i := by
  classical
  -- `T` is the set of indices of the closed sets that remain to be replaced
  suffices H : ∀ (T : Finset (Fin (m + 1))) (C : Fin (m + 1) → Set (Sphere m)),
      (∀ i ∈ T, IsClosed (C i)) → (∀ i ∉ T, IsOpen (C i)) → ⋃ i, C i = univ →
      ∃ i x, x ∈ C i ∧ -x ∈ C i from
    H {i | ¬ IsOpen (C i)} C (fun i hi ↦ (hC i).resolve_left (Finset.mem_filter.1 hi).2)
      (fun i hi ↦ not_not.1 fun h ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)) hcov
  intro T
  induction T using Finset.induction_on with
  | empty =>
    exact fun C _ ho hcov ↦
      exists_antipodal_mem_of_open_cover_lebesgue C (fun i ↦ ho i (Finset.notMem_empty i)) hcov
  | insert a T ha ih =>
    intro C hc ho hcov
    by_contra! hno
    obtain ⟨ε, hε, hdist⟩ := exists_dist_le_two_sub (hc a (Finset.mem_insert_self a T)) (hno a)
    obtain ⟨i, x, hx, hx'⟩ := ih (Function.update C a (thickening (ε / 2) (C a)))
      (fun i hi ↦ by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
        exact hc i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ by
        rcases eq_or_ne i a with rfl | hia
        · rw [Function.update_self]
          exact isOpen_thickening
        · rw [Function.update_of_ne hia]
          exact ho i fun h ↦ (Finset.mem_insert.1 h).elim hia hi)
      (eq_univ_of_univ_subset (hcov.ge.trans (iUnion_mono fun i ↦ by
        rcases eq_or_ne i a with rfl | hia
        · rw [Function.update_self]
          exact self_subset_thickening (half_pos hε) _
        · rw [Function.update_of_ne hia])))
    rcases eq_or_ne i a with rfl | hia
    · rw [Function.update_self] at hx hx'
      exact neg_notMem_thickening hdist hx hx'
    · rw [Function.update_of_ne hia] at hx hx'
      exact hno i x hx hx'

end TopComb.BorsukUlam
