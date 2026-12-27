module

public import TopComb.LowerEnvelopes.BoundaryVertices

/-!
# The levels of the inner vertices of an arrangement of polygons in space

Let a family of polygons in space be given, none of them vertical. An inner vertex of the
arrangement is a point `v` of space, above no wall, such that the gradients of the polygons through
`v` do not lie on a line. Its level is the number of polygons strictly below `v`. The vertices of
level `0` are the vertices of the lower envelope.

For `m` polygons let `v₀` and `v₁` be the numbers of vertices of the levels `0` and `1`. Then
`(m - 3) v₀ + v₁` is at most the sum of the numbers of vertices of level `0` after the deletion of
one polygon. This holds without a condition of general position. If at most three polygons have a
common point, then `v₀ ≤ v₁ + 32 m e σ(m)` for polygons with `e` sides.

## Main definitions

* `TopComb.LowerEnvelopes.PolygonFamily.levelVertices S k`: the inner vertices of level `k`.

## Main results

* `TopComb.LowerEnvelopes.PolygonFamily.card_mul_ncard_levelVertices_zero_add_le`: the inequality
  for the deletion of one polygon.
* `TopComb.LowerEnvelopes.PolygonFamily.ncard_germs_eq`: the number of germs in general position.
* `TopComb.LowerEnvelopes.PolygonFamily.ncard_levelVertices_zero_le`: the comparison of the
  levels `0` and `1`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.5.
-/

@[expose] public section

open Finset

namespace TopComb.LowerEnvelopes

/-- Among linear forms on the plane that do not lie on a line there are three with this property. -/
theorem exists_three_of_spread {ι : Type*} {p : ι → ℝ × ℝ →ₗ[ℝ] ℝ} {P : Set ι} (h : Spread p P) :
    ∃ i ∈ P, ∃ j ∈ P, ∃ k ∈ P, Spread p {i, j, k} := by
  obtain ⟨i, hi, j, hj, hij⟩ := h (1, 0) (by simp)
  obtain ⟨w, hw, hw'⟩ := exists_ne_zero_apply_eq_zero (p i - p j)
  replace hw' : p i w = p j w := sub_eq_zero.1 hw'
  obtain ⟨k, hk, hkw⟩ : ∃ k ∈ P, p k w ≠ p i w := by
    obtain ⟨a, ha, b, hb, hab⟩ := h w hw
    by_cases h1 : p a w = p i w
    · exact ⟨b, hb, fun h2 => hab (h1.trans h2.symm)⟩
    · exact ⟨a, ha, h1⟩
  refine ⟨i, hi, j, hj, k, hk, fun d hd => ?_⟩
  by_cases h1 : p i d = p j d
  · obtain ⟨c, rfl⟩ := (eq_or_exists_eq_smul hw hw' h1).resolve_left fun h2 => hij (by rw [h2])
    refine ⟨k, by simp, i, by simp, fun h2 => hkw ?_⟩
    rw [map_smul, map_smul] at h2
    exact mul_left_cancel₀ (fun h3 => hd (by rw [h3, zero_smul])) h2
  · exact ⟨i, by simp, j, by simp, h1⟩

theorem Spread.mono {ι : Type*} {p : ι → ℝ × ℝ →ₗ[ℝ] ℝ} {P Q : Set ι} (h : Spread p P)
    (hPQ : P ⊆ Q) : Spread p Q := fun d hd => by
  obtain ⟨i, hi, j, hj, hij⟩ := h d hd
  exact ⟨i, hPQ hi, j, hPQ hj, hij⟩

/-- Linear forms on the plane that do not lie on a line are at least three. -/
theorem Spread.three_le_ncard {ι : Type*} {p : ι → ℝ × ℝ →ₗ[ℝ] ℝ} {P : Set ι} (hP : P.Finite)
    (h : Spread p P) : 3 ≤ P.ncard := by
  obtain ⟨i, hi, j, hj, k, hk, h1⟩ := exists_three_of_spread h
  have key : ∀ a b : ι, ¬ Spread p {a, b} := by
    intro a b h2
    obtain ⟨w, hw, hw'⟩ := exists_ne_zero_apply_eq_zero (p a - p b)
    replace hw' : p a w = p b w := sub_eq_zero.1 hw'
    obtain ⟨c, hc, d, hd, hcd⟩ := h2 w hw
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    exacts [hcd rfl, hcd hw', hcd hw'.symm, hcd rfl]
  have hij : i ≠ j := by
    rintro rfl
    exact key i k (h1.mono (by simp))
  have hik : i ≠ k := by
    rintro rfl
    exact key i j (h1.mono (by simp [Set.insert_subset_iff]))
  have hjk : j ≠ k := by
    rintro rfl
    exact key i j (h1.mono (by simp))
  rw [← Set.ncard_eq_three.2 ⟨i, j, k, hij, hik, hjk, rfl⟩]
  refine Set.ncard_le_ncard ?_ hP
  rintro m (rfl | rfl | rfl) <;> assumption

namespace PolygonFamily

variable {ι κ : Type*} {F : PolygonFamily ι κ} {S : Finset ι} {v : (ℝ × ℝ) × ℝ}

/-- The indices of the polygons in `S` that contain the point `v` of space. -/
def through (F : PolygonFamily ι κ) (S : Finset ι) (v : (ℝ × ℝ) × ℝ) : Set ι :=
  {i | i ∈ S ∧ v.1 ∈ F.dom i ∧ F.f i v.1 = v.2}

/-- The indices of the polygons in `S` that pass strictly below the point `v` of space. -/
def below (F : PolygonFamily ι κ) (S : Finset ι) (v : (ℝ × ℝ) × ℝ) : Set ι :=
  {i | i ∈ S ∧ v.1 ∈ F.dom i ∧ F.f i v.1 < v.2}

/-- **The inner vertices of level `k`** of the arrangement of the polygons in `S`: the points of
space above no wall such that the gradients of the polygons through the point do not lie on a line
and exactly `k` polygons pass strictly below the point. -/
def levelVertices (F : PolygonFamily ι κ) (S : Finset ι) (k : ℕ) : Set ((ℝ × ℝ) × ℝ) :=
  {v | F.OffWalls S v.1 ∧ Spread F.slope (F.through S v) ∧ (F.below S v).ncard = k}

theorem finite_below : (F.below S v).Finite := S.finite_toSet.subset fun _ h => h.1

theorem finite_through : (F.through S v).Finite := S.finite_toSet.subset fun _ h => h.1

private theorem Spread.exists_mem {p : ι → ℝ × ℝ →ₗ[ℝ] ℝ} {P : Set ι} (h : Spread p P) :
    ∃ i, i ∈ P := by
  obtain ⟨i, hi, -⟩ := h (1, 0) (by simp)
  exact ⟨i, hi⟩

/-- At a point with no polygon below the polygons through the point are the lowest ones. -/
theorem lowest_eq_through {i : ι} (hi : i ∈ F.through S v) (h : F.below S v = ∅) :
    F.lowest S v.1 = F.through S v := by
  have h1 : ∀ j ∈ S, v.1 ∈ F.dom j → v.2 ≤ F.f j v.1 := fun j hj hvj => not_lt.1 fun h2 =>
    Set.eq_empty_iff_forall_notMem.1 h j ⟨hj, hvj, h2⟩
  ext j
  constructor
  · rintro ⟨hj, hvj, h2⟩
    exact ⟨hj, hvj, le_antisymm ((h2 i hi.1 hi.2.1).trans hi.2.2.le) (h1 j hj hvj)⟩
  · rintro ⟨hj, hvj, h2⟩
    exact ⟨hj, hvj, fun k hk hvk => h2 ▸ h1 k hk hvk⟩

theorem below_eq_empty (h : v ∈ F.levelVertices S 0) : F.below S v = ∅ :=
  (Set.ncard_eq_zero finite_below).1 h.2.2

/-- The vertices of level `0` are the points of the lower envelope above the inner vertices of its
projection. -/
theorem image_fst_levelVertices_zero : Prod.fst '' F.levelVertices S 0 = F.innerVertices S := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨i, hi⟩ := Spread.exists_mem hv.2.1
    refine ⟨hv.1, ?_⟩
    rw [lowest_eq_through hi (below_eq_empty hv)]
    exact hv.2.1
  · rintro ⟨hx, hx'⟩
    obtain ⟨i, hi⟩ := Spread.exists_mem hx'
    have h1 : F.below S (x, F.f i x) = ∅ := Set.eq_empty_iff_forall_notMem.2
      fun j hj => hj.2.2.not_ge (hi.2.2 j hj.1 hj.2.1)
    refine ⟨(x, F.f i x), ⟨hx, ?_, by rw [h1, Set.ncard_empty]⟩, rfl⟩
    rw [← lowest_eq_through (i := i) ⟨hi.1, hi.2.1, rfl⟩ h1]
    exact hx'

theorem injOn_fst_levelVertices_zero : Set.InjOn Prod.fst (F.levelVertices S 0) := by
  rintro ⟨x, z⟩ hv ⟨x', z'⟩ hv' (rfl : x = x')
  obtain ⟨i, hi⟩ := Spread.exists_mem hv.2.1
  obtain ⟨j, hj⟩ := Spread.exists_mem hv'.2.1
  have h1 := lowest_eq_through hi (below_eq_empty hv)
  have h2 := lowest_eq_through hj (below_eq_empty hv')
  have h3 := eq_of_mem_lowest (h1.symm ▸ hi) (h2.symm ▸ hj)
  exact Prod.ext rfl (hi.2.2.symm.trans (h3.trans hj.2.2))

theorem finite_levelVertices_zero : (F.levelVertices S 0).Finite :=
  Set.Finite.of_finite_image (image_fst_levelVertices_zero ▸ finite_innerVertices)
    injOn_fst_levelVertices_zero

theorem ncard_levelVertices_zero : (F.levelVertices S 0).ncard = (F.innerVertices S).ncard := by
  rw [← image_fst_levelVertices_zero, injOn_fst_levelVertices_zero.ncard_image]

variable [DecidableEq ι]

/-- A vertex of level `1` has level `0` after the deletion of the polygon below it. -/
theorem mem_levelVertices_erase {h : ι} (hv : v ∈ F.levelVertices S 1)
    (hh : F.below S v = {h}) : v ∈ F.levelVertices (S.erase h) 0 := by
  have h0 : h ∈ F.below S v := hh ▸ rfl
  refine ⟨hv.1.mono (erase_subset _ _), hv.2.1.mono fun i hi => ?_, ?_⟩
  · exact ⟨mem_erase.2 ⟨fun h1 => h0.2.2.ne (h1 ▸ hi.2.2), hi.1⟩, hi.2⟩
  · rw [Set.ncard_eq_zero finite_below, Set.eq_empty_iff_forall_notMem]
    intro i hi
    have h1 : i ∈ F.below S v := ⟨mem_of_mem_erase hi.1, hi.2⟩
    rw [hh] at h1
    exact (mem_erase.1 hi.1).1 h1

theorem finite_levelVertices_one : (F.levelVertices S 1).Finite := by
  refine (S.finite_toSet.biUnion fun h _ => finite_levelVertices_zero (F := F)
    (S := S.erase h)).subset fun v hv => ?_
  obtain ⟨h, hh⟩ := Set.ncard_eq_one.1 hv.2.2
  have h0 : h ∈ F.below S v := hh ▸ rfl
  exact Set.mem_biUnion (x := h) h0.1 (mem_levelVertices_erase hv hh)

/-- The vertices of level `1` are divided according to the polygon below. -/
private theorem sum_ncard_levelVertices_one :
    ∑ h ∈ S, {v ∈ F.levelVertices S 1 | F.below S v = {h}}.ncard =
      (F.levelVertices S 1).ncard := by
  classical
  have h1 : ∀ v ∈ F.levelVertices S 1, ∃ h, F.below S v = {h} := fun v hv =>
    Set.ncard_eq_one.1 hv.2.2
  rcases (F.levelVertices S 1).eq_empty_or_nonempty with h0 | ⟨v₀, hv₀⟩
  · simp [h0]
  have : Nonempty ι := ⟨(h1 v₀ hv₀).choose⟩
  choose! b hb using h1
  rw [Set.ncard_eq_toFinset_card _ (finite_levelVertices_one (F := F) (S := S)),
    card_eq_sum_card_fiberwise (f := b) (t := S)]
  · refine sum_congr rfl fun h _ => ?_
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp only [Set.mem_ofPred_eq, coe_filter, Set.Finite.mem_toFinset]
    refine and_congr_right fun hv => ?_
    rw [hb v hv, Set.singleton_eq_singleton_iff]
  · intro v hv
    have hv' := (Set.Finite.mem_toFinset _).1 hv
    exact (hb v hv' ▸ rfl : b v ∈ F.below S v).1

/-- **The deletion of one polygon**: for `m` polygons with `v₀` vertices of level `0` and `v₁`
vertices of level `1`, the number `m v₀ + v₁` is at most the sum of the numbers of the vertices of
level `0` after the deletion of one polygon plus `3 v₀`. No condition of general position is
needed. -/
theorem card_mul_ncard_levelVertices_zero_add_le :
    #S * (F.levelVertices S 0).ncard + (F.levelVertices S 1).ncard ≤
      ∑ h ∈ S, (F.levelVertices (S.erase h) 0).ncard + 3 * (F.levelVertices S 0).ncard := by
  classical
  have hfin : (F.levelVertices S 0).Finite := finite_levelVertices_zero
  set G := hfin.toFinset with hG
  have hGc : (F.levelVertices S 0).ncard = #G := Set.ncard_eq_toFinset_card _ hfin
  have h1 : ∀ h ∈ S, #{v ∈ G | v ∈ F.levelVertices (S.erase h) 0} +
      {v ∈ F.levelVertices S 1 | F.below S v = {h}}.ncard ≤
        (F.levelVertices (S.erase h) 0).ncard := by
    intro h _
    rw [← Set.ncard_coe_finset, ← Set.ncard_union_eq ?_ (Finset.finite_toSet _)
      (finite_levelVertices_one.subset (Set.sep_subset _ _))]
    · refine Set.ncard_le_ncard ?_ finite_levelVertices_zero
      rintro v (hv | hv)
      · exact (mem_filter.1 hv).2
      · exact mem_levelVertices_erase hv.1 hv.2
    · refine Set.disjoint_left.2 fun v hv hv' => ?_
      have h2 := (hfin.mem_toFinset.1 (mem_filter.1 hv).1).2.2
      rw [hv'.2, Set.ncard_singleton] at h2
      exact one_ne_zero h2
  -- a vertex is lost for at most three polygons
  have h2 : ∀ v ∈ G, #S ≤ #{h ∈ S | v ∈ F.levelVertices (S.erase h) 0} + 3 := by
    intro v hv
    have hv := hfin.mem_toFinset.1 hv
    obtain ⟨i, hi, j, hj, k, hk, h3⟩ := exists_three_of_spread hv.2.1
    have h4 : S ⊆ {h ∈ S | v ∈ F.levelVertices (S.erase h) 0} ∪ {i, j, k} := by
      intro h hh
      by_cases h5 : h ∈ ({i, j, k} : Finset ι)
      · exact mem_union_right _ h5
      · refine mem_union_left _ (mem_filter.2 ⟨hh, hv.1.mono (erase_subset _ _), ?_, ?_⟩)
        · refine h3.mono ?_
          simp only [mem_insert, mem_singleton, not_or] at h5
          rintro m (rfl | rfl | rfl)
          · exact ⟨mem_erase.2 ⟨Ne.symm h5.1, hi.1⟩, hi.2⟩
          · exact ⟨mem_erase.2 ⟨Ne.symm h5.2.1, hj.1⟩, hj.2⟩
          · exact ⟨mem_erase.2 ⟨Ne.symm h5.2.2, hk.1⟩, hk.2⟩
        · rw [Set.ncard_eq_zero finite_below, Set.eq_empty_iff_forall_notMem]
          exact fun m hm => Set.eq_empty_iff_forall_notMem.1 (below_eq_empty hv) m
            ⟨mem_of_mem_erase hm.1, hm.2⟩
    have h5 := (card_le_card h4).trans (card_union_le _ _)
    have h6 : #({i, j, k} : Finset ι) ≤ 3 := card_le_three
    omega
  have h3 : ∑ h ∈ S, #{v ∈ G | v ∈ F.levelVertices (S.erase h) 0} =
      ∑ v ∈ G, #{h ∈ S | v ∈ F.levelVertices (S.erase h) 0} := by
    simp only [card_filter]
    exact sum_comm
  have h4 := sum_le_sum h2
  rw [sum_const, sum_add_distrib, sum_const, ← h3, smul_eq_mul, smul_eq_mul] at h4
  have h5 := sum_le_sum h1
  rw [sum_add_distrib, sum_ncard_levelVertices_one] at h5
  rw [hGc]
  linarith [mul_comm #S #G, mul_comm 3 #G]

omit [DecidableEq ι] in
private theorem ncard_lowest_eq_three (hS : ∀ v, (F.through S v).ncard ≤ 3) {x : ℝ × ℝ}
    (hx : x ∈ F.innerVertices S) : (F.lowest S x).ncard = 3 := by
  obtain ⟨v, hv, rfl⟩ := image_fst_levelVertices_zero.symm ▸ hx
  obtain ⟨i, hi⟩ := Spread.exists_mem hv.2.1
  rw [lowest_eq_through hi (below_eq_empty hv)]
  exact le_antisymm (hS v) (hv.2.1.three_le_ncard finite_through)

omit [DecidableEq ι] in
/-- If at most three polygons have a common point, then there are exactly three germs at each vertex
of level `0`. -/
theorem ncard_germs_eq (hS : ∀ v, (F.through S v).ncard ≤ 3) :
    (F.germs S).ncard = 3 * (F.levelVertices S 0).ncard := by
  rw [ncard_levelVertices_zero, ← sum_ncard_tieDirections, sum_congr rfl fun x hx =>
    ncard_tieDirections_eq_three (ncard_lowest_eq_three hS ((Set.Finite.mem_toFinset _).1 hx))
      ((Set.Finite.mem_toFinset _).1 hx).2, sum_const, smul_eq_mul, mul_comm,
    ← Set.ncard_eq_toFinset_card _ finite_innerVertices]

/-- **The comparison of the levels `0` and `1`**: if at most three of the `m` polygons with `e`
sides have a common point, then the number of vertices of level `0` is at most the number of
vertices of level `1` plus `32 m e σ(m)`. -/
theorem ncard_levelVertices_zero_le [Fintype κ] (hS : ∀ v, (F.through S v).ncard ≤ 3) :
    (F.levelVertices S 0).ncard ≤ (F.levelVertices S 1).ncard +
      32 * (#S * Fintype.card κ * maxSegmentPieces #S) := by
  classical
  have h1 : {g ∈ F.germs S | (F.lowest S g.1).ncard = 3} = F.germs S :=
    Set.ext fun g => and_iff_left_of_imp fun hg =>
      ncard_lowest_eq_three hS (mem_germs_iff.1 hg).1
  have h2 := ncard_germs_eq hS
  -- every vertex of level one has at most three germs
  have h3 : ∀ h ∈ S, (F.germsAbove S h).ncard ≤
      3 * {v ∈ F.levelVertices S 1 | F.below S v = {h}}.ncard := by
    intro h hh
    have hfin := finite_germsAbove (F := F) (S := S) h
    have h4 : ∀ g ∈ F.germsAbove S h, ∃ v : (ℝ × ℝ) × ℝ, v.1 = g.1 ∧ v ∈ F.levelVertices S 1 ∧
        F.below S v = {h} ∧ F.lowest (S.erase h) g.1 = F.through S v := by
      intro g hg
      obtain ⟨hg1, hg2, hg3⟩ := hg
      have hg4 := (mem_germs_iff.1 hg1).1
      obtain ⟨i, hi⟩ := Spread.exists_mem hg4.2
      have hhl : h ∈ F.lowest S g.1 := hg3 ▸ rfl
      have hlt : F.f h g.1 < F.f i g.1 := by
        refine (hhl.2.2 i (mem_of_mem_erase hi.1) hi.2.1).lt_of_ne fun h5 => ?_
        have h6 : i ∈ F.lowest S g.1 := ⟨mem_of_mem_erase hi.1, hi.2.1, fun k hk hk' =>
          h5 ▸ hhl.2.2 k hk hk'⟩
        rw [hg3] at h6
        exact (mem_erase.1 hi.1).1 h6
      have h5 : F.below S (g.1, F.f i g.1) = {h} := by
        refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨hh, hhl.2.1, hlt⟩, fun k hk => ?_⟩
        by_contra hkh
        exact hk.2.2.not_ge (hi.2.2 k (mem_erase.2 ⟨hkh, hk.1⟩) hk.2.1)
      have h6 : F.lowest (S.erase h) g.1 = F.through S (g.1, F.f i g.1) := by
        ext k
        constructor
        · intro hk
          exact ⟨mem_of_mem_erase hk.1, hk.2.1, eq_of_mem_lowest hk hi⟩
        · intro hk
          refine ⟨mem_erase.2 ⟨fun h7 => hlt.ne (h7 ▸ hk.2.2), hk.1⟩, hk.2.1, fun l hl hl' => ?_⟩
          exact hk.2.2.trans_le (hi.2.2 l hl hl')
      refine ⟨(g.1, F.f i g.1), rfl, ⟨hg2, h6 ▸ hg4.2, ?_⟩, h5, h6⟩
      rw [h5, Set.ncard_singleton]
    choose! V hV1 hV2 hV3 hV4 using h4
    have hVfin : {v ∈ F.levelVertices S 1 | F.below S v = {h}}.Finite :=
      finite_levelVertices_one.subset fun v hv => hv.1
    rw [Set.ncard_eq_toFinset_card _ hfin, Set.ncard_eq_toFinset_card _ hVfin]
    refine (card_le_mul_card_image (f := V) hfin.toFinset 3 fun v hv => ?_).trans
      (Nat.mul_le_mul_left 3 (card_le_card fun v hv => ?_))
    · obtain ⟨g, hg, rfl⟩ := mem_image.1 hv
      have hg := hfin.mem_toFinset.1 hg
      have h5 := (mem_germs_iff.1 hg.1).1.2
      have h6 : (F.lowest (S.erase h) g.1).ncard = 3 := by
        refine le_antisymm ?_ (h5.three_le_ncard (finite_lowest _))
        rw [hV4 g hg]
        exact hS _
      rw [← ncard_tieDirections_eq_three h6 h5, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn Prod.snd (fun g' hg' => ?_) (fun a ha b hb hab => ?_)
        (finite_tieDirections (finite_lowest _))
      · obtain ⟨h7, h8⟩ := mem_filter.1 (mem_coe.1 hg')
        have h7 := hfin.mem_toFinset.1 h7
        have h9 : g'.1 = g.1 := by rw [← hV1 g' h7, h8, hV1 g hg]
        rw [← h9]
        exact (mem_germs_iff.1 h7.1).2
      · obtain ⟨h7, h8⟩ := mem_filter.1 (mem_coe.1 ha)
        obtain ⟨h9, h10⟩ := mem_filter.1 (mem_coe.1 hb)
        refine Prod.ext ?_ hab
        rw [← hV1 a (hfin.mem_toFinset.1 h7), h8, ← h10, hV1 b (hfin.mem_toFinset.1 h9)]
    · obtain ⟨g, hg, rfl⟩ := mem_image.1 hv
      have hg := hfin.mem_toFinset.1 hg
      exact hVfin.mem_toFinset.2 ⟨hV2 g hg, hV3 g hg⟩
  have h4 := sum_le_sum h3
  rw [← mul_sum, sum_ncard_levelVertices_one] at h4
  have h5 := ncard_germs_three_le (F := F) (S := S)
  rw [h1, h2] at h5
  omega

end PolygonFamily

end TopComb.LowerEnvelopes
