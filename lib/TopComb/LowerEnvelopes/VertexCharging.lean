module

public import TopComb.LowerEnvelopes.PlaneSections

/-!
# Lower envelopes of polygons in space: charging of the inner vertices

Let `(x, u)` be a germ of the lower envelope of a family of polygons at an inner vertex `x` that
lies on exactly three polygons `i`, `j`, `k`, where `i` and `j` are the lowest ones in the direction
`u`. In the opposite direction the common line of the polygons `i` and `j` has only the polygon `k`
below it. The line is followed until it reaches a wall or a further polygon. In the second
case the end is a germ of level one. In the first case the points shortly before the end are
crossings of level one of the segments that a vertical plane parallel to the wall cuts out of the
polygons, and the number of these crossings is of the order of the largest number `σ(m)` of pieces
of the lower envelope of `m` segments.

## Main results

* `TopComb.LowerEnvelopes.PolygonFamily.ncard_germs_three_le`: the number of germs at vertices with
  exactly three polygons is at most the number of germs of level one plus `96 m e σ(m)` for `m`
  polygons with `e` sides.
* `TopComb.LowerEnvelopes.PolygonFamily.sub_two_mul_ncard_germs_le`: the recurrence for the number
  of germs.

## References

* B. Tagansky, *A new technique for analyzing substructures in arrangements of piecewise linear
  surfaces*, Discrete Comput. Geom. 16 (1996), 455–479.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.5.
-/

@[expose] public section

open Filter Topology

namespace TopComb.LowerEnvelopes.PolygonFamily

variable {ι κ : Type*} {F : PolygonFamily ι κ} {S : Finset ι}

/-! ### Affine functions on a ray -/

private theorem pos_of_ne_zero {A B s : ℝ} (hA : 0 < A) (hs : 0 ≤ s)
    (h : ∀ t : ℝ, 0 < t → t ≤ s → A - t * B ≠ 0) : 0 < A - s * B := by
  by_contra h1
  have hB : 0 < B := by
    by_contra hB
    nlinarith [mul_nonneg hs (neg_nonneg.2 (not_lt.1 hB))]
  refine h (A / B) (div_pos hA hB) ?_ (by field_simp; ring)
  rw [div_le_iff₀ hB]
  linarith

private theorem nonneg_of_ne_zero {A B s : ℝ} (hA : 0 < A) (hs : 0 ≤ s)
    (h : ∀ t : ℝ, 0 < t → t < s → A - t * B ≠ 0) : 0 ≤ A - s * B := by
  by_contra h1
  have hB : 0 < B := by
    by_contra hB
    nlinarith [mul_nonneg hs (neg_nonneg.2 (not_lt.1 hB))]
  refine h (A / B) (div_pos hA hB) ?_ (by field_simp; ring)
  rw [div_lt_iff₀ hB]
  linarith

/-! ### Following the common line of two polygons -/

/-- The common line of the polygons `i` and `j` leaves the vertex `x` in the direction `-u`; up to
the length `T` it meets no wall and only the polygon `k` lies below it. -/
private structure Exit (F : PolygonFamily ι κ) (S : Finset ι) (x u : ℝ × ℝ) (i j k : ι)
    (T : ℝ) : Prop where
  pos : 0 < T
  memi : i ∈ S
  memj : j ∈ S
  memk : k ∈ S
  ne : F.slope i ≠ F.slope j
  tie : F.slope i u = F.slope j u
  off : ∀ s : ℝ, 0 < s → s < T → F.OffWalls S (x - s • u)
  domi : ∀ s : ℝ, 0 < s → s < T → x - s • u ∈ F.dom i
  domj : ∀ s : ℝ, 0 < s → s < T → x - s • u ∈ F.dom j
  low : ∀ s : ℝ, 0 < s → s < T → F.lowest S (x - s • u) = {k}
  eq : ∀ s : ℝ, F.f i (x - s • u) = F.f j (x - s • u)
  below : ∀ s : ℝ, 0 < s → F.f k (x - s • u) < F.f i (x - s • u)
  above : ∀ s : ℝ, 0 < s → s < T → ∀ m ∈ S, m ≠ i → m ≠ j → m ≠ k → x - s • u ∈ F.dom m →
    F.f i (x - s • u) < F.f m (x - s • u)

private theorem exists_exit [Finite κ] [DecidableEq ι] {x u : ℝ × ℝ} (hg : (x, u) ∈ F.germs S)
    (h3 : (F.lowest S x).ncard = 3) : ∃ i j k T, Exit F S x u i j k T ∧
      ((∃ l ∈ S, ∃ e, F.wall l e (x - T • u) = 0) ∨ (x - T • u, u) ∈ F.germsAbove S k) := by
  obtain ⟨hu, hw, hP, i, hi, j, hj, hij, htie, hmin⟩ := hg
  dsimp only at hu hw hP hi hj htie hmin
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hij' : i ≠ j := fun h => hij (h ▸ rfl)
  -- the third polygon
  obtain ⟨k, hk, hki, hkj, hlow⟩ : ∃ k ∈ F.lowest S x, k ≠ i ∧ k ≠ j ∧
      ∀ m ∈ F.lowest S x, m = i ∨ m = j ∨ m = k := by
    obtain ⟨a, b, c, hab, hac, hbc, h⟩ := Set.ncard_eq_three.1 h3
    rw [h] at hi hj ⊢
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj ⊢
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> simp_all <;> tauto
  have hku : F.slope i u < F.slope k u := by
    refine (hmin k hk).lt_of_ne fun h => ?_
    obtain ⟨a, ha, b, hb, hab⟩ := hP u hu0
    have h4 : ∀ m ∈ F.lowest S x, F.slope m u = F.slope i u := by
      intro m hm
      rcases hlow m hm with rfl | rfl | rfl
      exacts [rfl, htie.symm, h.symm]
    exact hab ((h4 a ha).trans (h4 b hb).symm)
  have hstrict : ∀ m ∈ S, m ≠ i → m ≠ j → m ≠ k → x ∈ F.dom m → F.f i x < F.f m x := by
    intro m hm hmi hmj hmk hxm
    refine (hi.2.2 m hm hxm).lt_of_ne fun h => ?_
    rcases hlow m ⟨hm, hxm, fun l hl hxl => h ▸ hi.2.2 l hl hxl⟩ with h | h | h
    exacts [hmi h, hmj h, hmk h]
  -- the events on the ray
  set Z : Set ℝ := {s | 0 < s ∧ ((∃ l ∈ S, ∃ e, F.wall l e (x - s • u) = 0) ∨
    ∃ m ∈ S, m ≠ i ∧ m ≠ j ∧ m ≠ k ∧ x ∈ F.dom m ∧
      F.f m (x - s • u) = F.f i (x - s • u))} with hZ
  have hZfin : Z.Finite := by
    have h1 : (⋃ l ∈ S, ⋃ e, {s : ℝ | F.wall l e (x - s • u) = 0}).Finite := by
      refine S.finite_toSet.biUnion fun l hl => Set.finite_iUnion fun e => ?_
      refine Set.Subsingleton.finite fun s hs t ht => ?_
      simp only [Set.mem_ofPred_eq, wall_sub_smul] at hs ht
      have h2 := hw l hl e
      have h3 : (F.wall l e).linear u ≠ 0 := fun h => h2 (by rw [h] at hs; linarith)
      exact mul_right_cancel₀ h3 (by linarith)
    have hSfin : {m | m ∈ S ∧ F.f i x < F.f m x}.Finite :=
      S.finite_toSet.subset fun m hm => hm.1
    have h2 : (⋃ m ∈ {m | m ∈ S ∧ F.f i x < F.f m x},
        {s : ℝ | F.f m (x - s • u) = F.f i (x - s • u)}).Finite := by
      refine hSfin.biUnion fun m hm => ?_
      refine Set.Subsingleton.finite fun s hs t ht => ?_
      simp only [Set.mem_ofPred_eq, f_sub_smul] at hs ht
      have h2 : F.f i x < F.f m x := hm.2
      have h3 : F.slope m u - F.slope i u ≠ 0 := fun h => by
        rw [sub_eq_zero.1 h] at hs
        linarith
      exact mul_right_cancel₀ h3 (by linarith)
    refine (h1.union h2).subset ?_
    rintro s ⟨-, ⟨l, hl, e, h⟩ | ⟨m, hm, hmi, hmj, hmk, hxm, h⟩⟩
    · exact Or.inl (Set.mem_biUnion (show l ∈ (S : Set ι) from hl) (Set.mem_iUnion.2 ⟨e, h⟩))
    · exact Or.inr (Set.mem_biUnion (x := m) ⟨hm, hstrict m hm hmi hmj hmk hxm⟩ h)
  have hZne : Z.Nonempty := by
    by_contra h
    have h1 : ∀ s : ℝ, 0 < s → ∀ l ∈ S, ∀ e, F.wall l e (x - s • u) ≠ 0 := fun s hs l hl e h2 =>
      h ⟨s, hs, Or.inl ⟨l, hl, e, h2⟩⟩
    obtain ⟨R, hR⟩ := (F.isBounded_dom i).exists_norm_le
    have h2 : x - (R + ‖x‖ + 1) • u ∈ F.dom i := by
      intro e
      have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR x hi.2.1)
      have h3 := pos_of_ne_zero (B := (F.wall i e).linear u) (s := R + ‖x‖ + 1)
        ((hi.2.1 e).lt_of_ne (hw i hi.1 e).symm) (by positivity)
        fun t ht _ => by rw [← wall_sub_smul]; exact h1 t ht i hi.1 e
      rw [wall_sub_smul]
      exact h3.le
    have h3 := hR _ h2
    have h4 := norm_sub_norm_le ((R + ‖x‖ + 1) • u) x
    rw [norm_smul, hu, mul_one, norm_sub_rev] at h4
    linarith [le_abs_self (R + ‖x‖ + 1), Real.norm_eq_abs (R + ‖x‖ + 1)]
  obtain ⟨T, ⟨hT, hTZ⟩, hTmin⟩ := hZfin.exists_minimalFor id Z hZne
  replace hTmin : ∀ s ∈ Z, T ≤ s := fun s hs => (le_total T s).elim id fun h => hTmin hs h
  -- before an event nothing changes
  have hwall : ∀ s : ℝ, 0 < s →
      (∀ t : ℝ, 0 < t → t ≤ s → ∀ l ∈ S, ∀ e, F.wall l e (x - t • u) ≠ 0) →
      ∀ m ∈ S, (x - s • u ∈ F.dom m ↔ x ∈ F.dom m) := by
    intro s hs h m hm
    refine forall_congr' fun e => ?_
    rcases lt_or_gt_of_ne (hw m hm e) with h1 | h1
    · refine iff_of_false (not_le.2 ?_) (not_le.2 h1)
      have h2 := pos_of_ne_zero (B := -(F.wall m e).linear u) (neg_pos.2 h1) hs.le
        fun t ht hts h2 => h t ht hts m hm e (by rw [wall_sub_smul]; linarith)
      rw [wall_sub_smul]
      linarith
    · refine iff_of_true ?_ h1.le
      rw [wall_sub_smul]
      exact (pos_of_ne_zero h1 hs.le fun t ht hts => by
        rw [← wall_sub_smul]; exact h t ht hts m hm e).le
  have hoff : ∀ t : ℝ, 0 < t → t < T → ∀ l ∈ S, ∀ e, F.wall l e (x - t • u) ≠ 0 :=
    fun t ht htT l hl e h => (hTmin t ⟨ht, Or.inl ⟨l, hl, e, h⟩⟩).not_gt htT
  have hdom : ∀ s : ℝ, 0 < s → s < T → ∀ m ∈ S, (x - s • u ∈ F.dom m ↔ x ∈ F.dom m) :=
    fun s hs hsT => hwall s hs fun t ht hts => hoff t ht (hts.trans_lt hsT)
  have heq : ∀ s : ℝ, F.f i (x - s • u) = F.f j (x - s • u) := fun s => by
    rw [f_sub_smul, f_sub_smul, htie, eq_of_mem_lowest hi hj]
  have hbelow : ∀ s : ℝ, 0 < s → F.f k (x - s • u) < F.f i (x - s • u) := fun s hs => by
    rw [f_sub_smul, f_sub_smul, eq_of_mem_lowest hi hk]
    nlinarith
  have habove : ∀ s : ℝ, 0 < s → s < T → ∀ m ∈ S, m ≠ i → m ≠ j → m ≠ k → x - s • u ∈ F.dom m →
      F.f i (x - s • u) < F.f m (x - s • u) := by
    intro s hs hsT m hm hmi hmj hmk hxm
    have hxm' := (hdom s hs hsT m hm).1 hxm
    have h1 := pos_of_ne_zero (B := F.slope m u - F.slope i u) (s := s)
      (sub_pos.2 (hstrict m hm hmi hmj hmk hxm')) hs.le fun t ht hts h => by
        refine (hTmin t ⟨ht, Or.inr ⟨m, hm, hmi, hmj, hmk, hxm', ?_⟩⟩).not_gt (hts.trans_lt hsT)
        rw [f_sub_smul, f_sub_smul]
        linarith
    rw [f_sub_smul, f_sub_smul]
    linarith
  have hlowk : ∀ s : ℝ, 0 < s → x - s • u ∈ F.dom k →
      (∀ m ∈ S, m ≠ i → m ≠ j → m ≠ k → x - s • u ∈ F.dom m →
        F.f i (x - s • u) ≤ F.f m (x - s • u)) → F.lowest S (x - s • u) = {k} := by
    intro s hs hks h
    have h1 : ∀ m ∈ S, m ≠ k → x - s • u ∈ F.dom m → F.f k (x - s • u) < F.f m (x - s • u) := by
      intro m hm hmk hxm
      by_cases hmi : m = i
      · exact hmi ▸ hbelow s hs
      by_cases hmj : m = j
      · exact hmj ▸ heq s ▸ hbelow s hs
      exact (hbelow s hs).trans_le (h m hm hmi hmj hmk hxm)
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨hk.1, hks, fun m hm hxm => ?_⟩, fun m hm => ?_⟩
    · by_cases hmk : m = k
      · rw [hmk]
      · exact (h1 m hm hmk hxm).le
    · by_contra hmk
      exact (h1 m hm.1 hmk hm.2.1).not_ge (hm.2.2 k hk.1 hks)
  refine ⟨i, j, k, T, ⟨hT, hi.1, hj.1, hk.1, hij, htie, fun s hs hsT => hoff s hs hsT,
    fun s hs hsT => (hdom s hs hsT i hi.1).2 hi.2.1, fun s hs hsT => (hdom s hs hsT j hj.1).2
    hj.2.1, fun s hs hsT => hlowk s hs ((hdom s hs hsT k hk.1).2 hk.2.1)
      fun m hm hmi hmj hmk hxm => (habove s hs hsT m hm hmi hmj hmk hxm).le, heq, hbelow,
    habove⟩, ?_⟩
  by_cases hTw : ∃ l ∈ S, ∃ e, F.wall l e (x - T • u) = 0
  · exact Or.inl hTw
  right
  obtain ⟨m, hm, hmi, hmj, hmk, hxm, hmT⟩ := hTZ.resolve_left hTw
  have hoffT : ∀ t : ℝ, 0 < t → t ≤ T → ∀ l ∈ S, ∀ e, F.wall l e (x - t • u) ≠ 0 := by
    intro t ht htT l hl e h
    rcases htT.lt_or_eq with h1 | rfl
    · exact hoff t ht h1 l hl e h
    · exact hTw ⟨l, hl, e, h⟩
  have hdomT := hwall T hT hoffT
  have haboveT : ∀ m ∈ S, m ≠ i → m ≠ j → m ≠ k → x - T • u ∈ F.dom m →
      F.f i (x - T • u) ≤ F.f m (x - T • u) := by
    intro m hm hmi hmj hmk hxm
    have hxm' := (hdomT m hm).1 hxm
    have h1 := nonneg_of_ne_zero (B := F.slope m u - F.slope i u) (s := T)
      (sub_pos.2 (hstrict m hm hmi hmj hmk hxm')) hT.le fun t ht htT h => by
        refine (hTmin t ⟨ht, Or.inr ⟨m, hm, hmi, hmj, hmk, hxm', ?_⟩⟩).not_gt htT
        rw [f_sub_smul, f_sub_smul]
        linarith
    rw [f_sub_smul, f_sub_smul]
    linarith
  have hall : ∀ l ∈ S.erase k, x - T • u ∈ F.dom l → F.f i (x - T • u) ≤ F.f l (x - T • u) := by
    intro l hl hxl
    obtain ⟨hlk, hl⟩ := Finset.mem_erase.1 hl
    by_cases hli : l = i
    · rw [hli]
    by_cases hlj : l = j
    · rw [hlj, heq T]
    exact haboveT l hl hli hlj hlk hxl
  have hiT : i ∈ F.lowest (S.erase k) (x - T • u) :=
    ⟨Finset.mem_erase.2 ⟨hki.symm, hi.1⟩, (hdomT i hi.1).2 hi.2.1, hall⟩
  have hjT : j ∈ F.lowest (S.erase k) (x - T • u) :=
    ⟨Finset.mem_erase.2 ⟨hkj.symm, hj.1⟩, (hdomT j hj.1).2 hj.2.1, fun l hl hxl =>
      heq T ▸ hall l hl hxl⟩
  have hmT' : m ∈ F.lowest (S.erase k) (x - T • u) :=
    ⟨Finset.mem_erase.2 ⟨hmk, hm⟩, (hdomT m hm).2 hxm, fun l hl hxl => hmT ▸ hall l hl hxl⟩
  refine ⟨⟨hu, fun l hl e => hoffT T hT le_rfl l (Finset.mem_of_mem_erase hl) e, ?_,
    i, hiT, j, hjT, hij, htie, fun l hl => ?_⟩, fun l hl e => hoffT T hT le_rfl l hl e,
    hlowk T hT ((hdomT k hk.1).2 hk.2.1) haboveT⟩
  · intro d hd
    by_cases h1 : F.slope i d = F.slope j d
    · obtain ⟨c, rfl⟩ := (eq_or_exists_eq_smul hu0 htie h1).resolve_left hij
      refine ⟨i, hiT, m, hmT', fun h2 => ?_⟩
      have hc : c ≠ 0 := fun h => hd (by simp [h])
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
      have h4 := hstrict m hm hmi hmj hmk hxm
      rw [f_sub_smul, f_sub_smul, ← mul_left_cancel₀ hc h2] at hmT
      linarith
    · exact ⟨i, hiT, j, hjT, h1⟩
  · dsimp only at hl ⊢
    have h1 := eq_of_mem_lowest hiT hl
    have h2 := hi.2.2 l (Finset.mem_of_mem_erase hl.1)
      ((hdomT l (Finset.mem_of_mem_erase hl.1)).1 hl.2.1)
    rw [f_sub_smul, f_sub_smul] at h1
    by_contra h4
    nlinarith

/-- A vertex with three polygons is determined by a direction and by a point on the way to the first
event. -/
private theorem Exit.eq_of_eq {x x' u : ℝ × ℝ} {i j k i' j' k' : ι} {T T' s s' : ℝ}
    (h : Exit F S x u i j k T) (h' : Exit F S x' u i' j' k' T')
    (hx : (F.lowest S x).ncard = 3) (hx' : (F.lowest S x').ncard = 3) (hs : 0 < s) (hs' : 0 < s')
    (hsT : s ≤ T) (hsT' : s' ≤ T') (heq : x - s • u = x' - s' • u) : x = x' := by
  have key : ∀ {x x' : ℝ × ℝ} {i j k : ι} {T s s' : ℝ}, Exit F S x' u i j k T →
      (F.lowest S x).ncard = 3 → 0 < s → s < s' → s' ≤ T → x - s • u = x' - s' • u → False := by
    intro x x' i j k T s s' h hx hs hss hsT heq
    have h2 : x = x' - (s' - s) • u := by
      rw [sub_smul, ← sub_add, ← heq, sub_add_cancel]
    rw [h2, h.low _ (sub_pos.2 hss) (by linarith), Set.ncard_singleton] at hx
    omega
  rcases lt_trichotomy s s' with h1 | h1 | h1
  · exact (key h' hx hs h1 hsT' heq).elim
  · subst h1
    exact sub_left_injective heq
  · exact (key h hx' hs' h1 hsT heq.symm).elim

/-! ### The number of germs at vertices with three polygons -/

/-- The germs at vertices with three polygons whose way ends on the side `σ` of the wall
`(l, e)`. -/
private def wallGerms (F : PolygonFamily ι κ) (S : Finset ι) (l : ι) (e : κ) (σ : ℝ) :
    Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {g | g ∈ F.germs S ∧ (F.lowest S g.1).ncard = 3 ∧ 0 < σ * F.wall l e g.1 ∧
    ∃ i j k T, Exit F S g.1 g.2 i j k T ∧ F.wall l e (g.1 - T • g.2) = 0}

private theorem ncard_wallGerms_le [Finite κ] (l : ι) (e : κ) {σ : ℝ} (hσ : σ ≠ 0) :
    (wallGerms F S l e σ).ncard ≤ 48 * maxSegmentPieces S.card := by
  classical
  have hfin : (wallGerms F S l e σ).Finite := finite_germs.subset fun g hg => hg.1
  rcases Set.eq_empty_or_nonempty (wallGerms F S l e σ) with h0 | ⟨g₀, hg₀⟩
  · rw [h0, Set.ncard_empty]
    exact Nat.zero_le _
  -- the family has at least three polygons
  have hcard : 2 ≤ S.card := by
    have h1 := Set.ncard_le_ncard (fun i hi => hi.1 : F.lowest S g₀.1 ⊆ (S : Set ι))
      S.finite_toSet
    rw [hg₀.2.1, Set.ncard_coe_finset] at h1
    omega
  obtain ⟨ε, hε, hε0⟩ : ∃ ε : ℝ, (∀ g ∈ wallGerms F S l e σ, ε < σ * F.wall l e g.1) ∧ 0 < ε := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ g ∈ wallGerms F S l e σ, ε < σ * F.wall l e g.1 :=
      (eventually_all_finite hfin).2 fun g hg => nhdsWithin_le_nhds (gt_mem_nhds hg.2.2.1)
    exact (h1.and self_mem_nhdsWithin).exists
  obtain ⟨q, v, w, hw, hlw, hφ, hline⟩ := exists_line_coordinates (F.linear_wall_ne_zero l e)
  set q' := q + (ε / σ) • v
  -- the crossing that belongs to a germ
  have key : ∀ g ∈ wallGerms F S l e σ, ∃ z : ℝ × ℝ, z ∈ (F.planeSection S q' w).crossings 1 ∧
      ∃ i j k T s, Exit F S g.1 g.2 i j k T ∧ 0 < s ∧ s < T ∧
        q' + z.1 • w = g.1 - s • g.2 ∧ z.2 = F.f i (g.1 - s • g.2) ∧
        0 < σ * (F.wall l e).linear g.2 := by
    rintro ⟨x, u⟩ hg
    obtain ⟨-, -, hx, i, j, k, T, hE, hT⟩ := id hg
    dsimp only at hx hT hE ⊢
    have hεx := hε _ hg
    dsimp only at hεx
    set A := F.wall l e x with hA
    set B := (F.wall l e).linear u with hB
    rw [F.wall_sub_smul, ← hA, ← hB] at hT
    have hB0 : 0 < σ * B := by
      have h1 : T * (σ * B) = σ * A := by linear_combination -σ * hT
      exact pos_of_mul_pos_right (h1 ▸ hx) hE.pos.le
    set s := (σ * A - ε) / (σ * B) with hs
    have hs0 : 0 < s := div_pos (by linarith) hB0
    have hsT : s < T := by
      rw [hs, div_lt_iff₀ hB0]
      linarith [show T * (σ * B) = σ * A by linear_combination -σ * hT]
    have hwall : F.wall l e (x - s • u) = ε / σ := by
      rw [F.wall_sub_smul, ← hA, ← hB, eq_div_iff hσ]
      have : s * (σ * B) = σ * A - ε := div_mul_cancel₀ _ hB0.ne'
      linear_combination -this
    obtain ⟨t, ht⟩ := hline (x - s • u)
    rw [hwall] at ht
    have hu0 : u ≠ 0 := fun h => by
      rw [hB, h, map_zero, mul_zero] at hB0
      exact lt_irrefl _ hB0
    have hint : ∀ m (hm : m ∈ S), x - s • u ∈ F.dom m →
        t ∈ Set.Ioo ((F.planeSection S q' w).l ⟨m, hm⟩) ((F.planeSection S q' w).r ⟨m, hm⟩) := by
      intro m hm hxm
      refine mem_Ioo_planeSection hw ⟨m, hm⟩ fun e' => ?_
      rw [← ht]
      exact (hxm e').lt_of_ne (hE.off s hs0 hsT m hm e').symm
    refine ⟨(t, F.f i (x - s • u)), ⟨⟨⟨i, hE.memi⟩, ⟨j, hE.memj⟩, ?_, hint i hE.memi
      (hE.domi s hs0 hsT), hint j hE.memj (hE.domj s hs0 hsT), ?_, ?_⟩, ?_⟩,
      i, j, k, T, s, hE, hs0, hsT, ht.symm, rfl, hB0⟩
    · intro h
      rcases eq_or_exists_eq_smul hu0 hE.tie h with h1 | ⟨c, rfl⟩
      · exact hE.ne h1
      · rw [map_smul, smul_eq_mul] at hlw
        have hc : c ≠ 0 := fun h => hw (by simp [h])
        rw [hB, (mul_eq_zero.1 hlw).resolve_left hc, mul_zero] at hB0
        exact lt_irrefl _ hB0
    · rw [val_planeSection, ← ht]
    · rw [val_planeSection, ← ht]
      exact (hE.eq s).symm
    · refine (Set.ncard_le_ncard (t := {⟨k, hE.memk⟩}) ?_ (Set.finite_singleton _)).trans
        (Set.ncard_singleton _).le
      rintro ⟨m, hm⟩ ⟨h1, h2⟩
      dsimp only at h1 h2
      rw [mem_dom_planeSection hw, ← ht] at h1
      rw [val_planeSection, ← ht] at h2
      dsimp only at h1 h2
      by_contra hmk
      replace hmk : m ≠ k := fun h => hmk (Subtype.ext h)
      by_cases hmi : m = i
      · exact h2.ne (by rw [hmi])
      by_cases hmj : m = j
      · exact h2.ne (by rw [hmj, hE.eq s])
      exact lt_asymm h2 (hE.above s hs0 hsT m hm hmi hmj hmk h1)
  choose! z hz hz' using key
  have h1 : (wallGerms F S l e σ).ncard ≤ ((F.planeSection S q' w).crossings 1).ncard := by
    refine Set.ncard_le_ncard_of_injOn z hz ?_ (SegmentFamily.finite_crossings _ _)
    rintro ⟨x, u⟩ hg ⟨x', u'⟩ hg' hzz
    obtain ⟨i, j, k, T, s, hE, hs, hsT, h1, h2, h3⟩ := hz' _ hg
    obtain ⟨i', j', k', T', s', hE', hs', hsT', h1', h2', h3'⟩ := hz' _ hg'
    dsimp only at hE hE' h1 h1' h2 h2' h3 h3'
    have hy : x - s • u = x' - s' • u' := by rw [← h1, ← h1', hzz]
    have hval : F.f i (x - s • u) = F.f i' (x - s • u) := by
      rw [← h2, hzz, h2', hy]
    -- the two polygons are the same
    have hk : k = k' := by
      have h4 := hE.low s hs hsT
      rw [hy, hE'.low s' hs' hsT'] at h4
      exact (Set.singleton_injective h4).symm
    have hmem : ∀ m ∈ S, m ≠ k → x - s • u ∈ F.dom m →
        F.f m (x - s • u) = F.f i (x - s • u) → m = i ∨ m = j := by
      intro m hm hmk hxm hmv
      by_contra h
      simp only [not_or] at h
      exact (hE.above s hs hsT m hm h.1 h.2 hmk hxm).ne hmv.symm
    have hi' := hmem i' hE'.memi (fun h => (hE'.below s' hs').ne (by rw [h, hk]))
      (hy ▸ hE'.domi s' hs' hsT') hval.symm
    have hj' := hmem j' hE'.memj (fun h => (hE'.below s' hs').ne (by rw [hE'.eq s', h, hk]))
      (hy ▸ hE'.domj s' hs' hsT') (by rw [hy, ← hE'.eq s', ← hy, hval])
    have htie : F.slope i u' = F.slope j u' := by
      have h4 := hE'.tie
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
      · exact absurd rfl hE'.ne
      · exact h4
      · exact h4.symm
      · exact absurd rfl hE'.ne
    have huu : u = u' := by
      rcases eq_or_eq_neg_of_apply_eq hE.ne hg'.1.1 hg.1.1 htie hE.tie with h4 | h4
      · exact h4
      · exfalso
        dsimp only at h4
        rw [h4, map_neg] at h3
        nlinarith
    subst huu
    rw [hE.eq_of_eq hE' hg.2.1 hg'.2.1 hs hs' hsT.le hsT'.le hy]
  refine h1.trans ?_
  have h2 := (F.planeSection S q' w).ncard_crossings_le (k := 1) (by rw [Fintype.card_coe]; omega)
  rw [Fintype.card_coe] at h2
  refine h2.trans ?_
  exact Nat.mul_le_mul_left 48 (maxSegmentPieces_mono (Nat.div_le_self _ _))

/-- **Charging the vertices with three polygons.** For `m` polygons with `e` sides the number of
germs at inner vertices with exactly three polygons is at most the number of germs of level one plus
`96 m e σ(m)`. -/
theorem ncard_germs_three_le [Fintype κ] [DecidableEq ι] :
    {g ∈ F.germs S | (F.lowest S g.1).ncard = 3}.ncard ≤
      ∑ h ∈ S, (F.germsAbove S h).ncard +
        96 * (S.card * Fintype.card κ * maxSegmentPieces S.card) := by
  classical
  set A : ι → Set ((ℝ × ℝ) × (ℝ × ℝ)) := fun h => {g | g ∈ F.germs S ∧
    (F.lowest S g.1).ncard = 3 ∧ ∃ i j T, Exit F S g.1 g.2 i j h T ∧
      (g.1 - T • g.2, g.2) ∈ F.germsAbove S h} with hA
  have hAfin : ∀ h, (A h).Finite := fun h => finite_germs.subset fun g hg => hg.1
  have hWfin : ∀ l e σ, (wallGerms F S l e σ).Finite := fun l e σ =>
    finite_germs.subset fun g hg => hg.1
  have h1 : ∀ h, (A h).ncard ≤ (F.germsAbove S h).ncard := by
    intro h
    have h2 : ∀ g ∈ A h, ∃ T : ℝ, (∃ i j, Exit F S g.1 g.2 i j h T) ∧
        (g.1 - T • g.2, g.2) ∈ F.germsAbove S h := by
      rintro g ⟨-, -, i, j, T, hE, hT⟩
      exact ⟨T, ⟨i, j, hE⟩, hT⟩
    choose! T hE hT using h2
    refine Set.ncard_le_ncard_of_injOn (fun g => (g.1 - T g • g.2, g.2)) hT ?_
      (finite_germsAbove h)
    rintro ⟨x, u⟩ hg ⟨x', u'⟩ hg' h2
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    dsimp only at h3 h4
    subst h4
    obtain ⟨i, j, hE1⟩ := hE _ hg
    obtain ⟨i', j', hE2⟩ := hE _ hg'
    exact Prod.ext (hE1.eq_of_eq hE2 hg.2.1 hg'.2.1 hE1.pos hE2.pos le_rfl le_rfl h3) rfl
  set W : Finset ((ℝ × ℝ) × (ℝ × ℝ)) := (S ×ˢ (Finset.univ : Finset κ)).biUnion fun c =>
    (hWfin c.1 c.2 1).toFinset ∪ (hWfin c.1 c.2 (-1)).toFinset with hW
  have hWc : W.card ≤ 96 * (S.card * Fintype.card κ * maxSegmentPieces S.card) := by
    have h2 : ∀ c ∈ S ×ˢ (Finset.univ : Finset κ), ((hWfin c.1 c.2 1).toFinset ∪
        (hWfin c.1 c.2 (-1)).toFinset).card ≤ 96 * maxSegmentPieces S.card := by
      intro c _
      have h3 := ncard_wallGerms_le (F := F) (S := S) c.1 c.2 (σ := 1) one_ne_zero
      have h4 := ncard_wallGerms_le (F := F) (S := S) c.1 c.2 (σ := -1) (by norm_num)
      rw [Set.ncard_eq_toFinset_card _ (hWfin _ _ _)] at h3 h4
      exact (Finset.card_union_le _ _).trans (by omega)
    refine (Finset.card_biUnion_le_card_mul _ _ _ h2).trans (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_univ]
    ring
  have hsub : {g ∈ F.germs S | (F.lowest S g.1).ncard = 3} ⊆
      ((S.biUnion fun h => (hAfin h).toFinset) ∪ W : Finset _) := by
    rintro ⟨x, u⟩ ⟨hg, h3⟩
    rw [Finset.coe_union]
    obtain ⟨i, j, k, T, hE, ⟨l, hl, e, hT⟩ | hT⟩ := exists_exit hg h3
    · refine Or.inr (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨(l, e), by simpa using hl, ?_⟩))
      rcases lt_or_gt_of_ne (hg.2.1 l hl e) with h4 | h4
      · refine Finset.mem_union_right _ ((hWfin _ _ _).mem_toFinset.2
          ⟨hg, h3, ?_, i, j, k, T, hE, hT⟩)
        dsimp only at h4 ⊢
        linarith
      · refine Finset.mem_union_left _ ((hWfin _ _ _).mem_toFinset.2
          ⟨hg, h3, ?_, i, j, k, T, hE, hT⟩)
        dsimp only at h4 ⊢
        linarith
    · exact Or.inl (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨k, hE.memk,
        (hAfin k).mem_toFinset.2 ⟨hg, h3, i, j, T, hE, hT⟩⟩))
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (Finset.card_union_le _ _).trans (add_le_add ?_ hWc)
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun h _ => ?_)
  rw [← Set.ncard_eq_toFinset_card _ (hAfin h)]
  exact h1 h

/-- **The recurrence for the number of germs**: for `m` polygons with `e` sides, `(m - 2)` times the
number of germs is at most the sum of the numbers of germs after the deletion of one polygon plus
`96 m e σ(m)`. -/
theorem sub_two_mul_ncard_germs_le [Fintype κ] [DecidableEq ι] :
    S.card * (F.germs S).ncard ≤ ∑ h ∈ S, (F.germs (S.erase h)).ncard + 2 * (F.germs S).ncard +
      96 * (S.card * Fintype.card κ * maxSegmentPieces S.card) := by
  have h1 := card_mul_ncard_germs_add_le (F := F) (S := S)
  have h2 := ncard_germs_three_le (F := F) (S := S)
  omega

end TopComb.LowerEnvelopes.PolygonFamily
