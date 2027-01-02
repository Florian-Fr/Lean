import HananiTutteGenusThree.BranchIntersections
import HananiTutteGenusThree.MiddleDisjoint
import HananiTutteGenusThree.LowerCombTables

/-!
# The 28 branch paths of the comb subdivision as one family

For a block `b`, each of the 28 labelled comb edges has an explicit simple path of K between the
corresponding comb vertices. We describe all of them without dependent endpoint casts, by a point
function on the natural numbers, and prove the global intersection property: an interior point
of one branch path lies on no other branch path and is not a comb vertex.
-/

namespace HananiTutteGenusThree.Grid

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

set_option linter.unusedSectionVars false

/-- A simple path of K described by a point function on the natural numbers. -/
structure NPath where
  len : ℕ
  pt : ℕ → KVertex
  inj : ∀ i j, i ≤ len → j ≤ len → pt i = pt j → i = j
  step : ∀ i, i < len → Adj (pt i) (pt (i + 1))

namespace KPath

variable {v w : KVertex}

/-- The points of a path, extended by its finish beyond its length. -/
def ptN (P : KPath v w) (i : ℕ) : KVertex :=
  if h : i ≤ P.length then P.point ⟨i, by omega⟩ else w

theorem ptN_of_le (P : KPath v w) {i : ℕ} (h : i ≤ P.length) :
    P.ptN i = P.point ⟨i, by omega⟩ := dite_eq_left h

def toN (P : KPath v w) : NPath where
  len := P.length
  pt := P.ptN
  inj := by
    intro i j hi hj h
    rw [ptN_of_le P hi, ptN_of_le P hj] at h
    exact congrArg Fin.val (P.inj h)
  step := by
    intro i hi
    rw [ptN_of_le P (by omega), ptN_of_le P (by omega)]
    exact P.step ⟨i, hi⟩

theorem toN_len (P : KPath v w) : P.toN.len = P.length := rfl

theorem toN_pt (P : KPath v w) {i : ℕ} (h : i ≤ P.length) :
    P.toN.pt i = P.point ⟨i, by omega⟩ := ptN_of_le P h

theorem toN_start (P : KPath v w) : P.toN.pt 0 = v := by
  rw [toN_pt P (Nat.zero_le _)]
  exact P.start

theorem toN_finish (P : KPath v w) : P.toN.pt P.toN.len = w := by
  change P.toN.pt P.length = w
  rw [toN_pt P le_rfl]
  exact P.finish

end KPath

/-- The branch path of a labelled comb edge. -/
def cp (b : Block) : CombEdge → NPath
  | .star s =>
    if h : s.val % 4 < 2 then (leftStarPath b (leftPortIdx s) s (leftPort_exact s h)).toN
    else (rightStarPath b (rightPortIdx s) s (rightPort_exact s (by omega))).toN
  | .westSpine j => (KPath.single (west_spine_adj b j.val j.isLt)).toN
  | .eastSpine j => (KPath.single (east_spine_adj b j.val j.isLt)).toN
  | .westAux => (leftAuxToSpine b).toN
  | .eastAux => (rightAuxToSpine b).toN
  | .westMid => (westMidPath b).toN
  | .eastMid => (eastMidPath b).toN

theorem cp_start (b : Block) (c : CombEdge) : (cp b c).pt 0 = combVertex b c.start := by
  cases c with
  | star s =>
    by_cases h : s.val % 4 < 2
    · simp only [cp, dite_eq_left h]
      exact KPath.toN_start _
    · simp only [cp, dite_eq_right h]
      exact KPath.toN_start _
  | westSpine j => exact KPath.toN_start _
  | eastSpine j => exact KPath.toN_start _
  | westAux => exact KPath.toN_start _
  | eastAux => exact KPath.toN_start _
  | westMid => exact KPath.toN_start _
  | eastMid => exact KPath.toN_start _

theorem cp_finish (b : Block) (c : CombEdge) :
    (cp b c).pt (cp b c).len = combVertex b c.finish := by
  cases c with
  | star s =>
    by_cases h : s.val % 4 < 2
    · simp only [cp, dite_eq_left h]
      rw [KPath.toN_finish]
      simp only [CombEdge.finish, ite_eq_left h, combVertex, combCoord]
    · simp only [cp, dite_eq_right h]
      rw [KPath.toN_finish]
      simp only [CombEdge.finish, ite_eq_right h, combVertex, combCoord]
  | westSpine j => exact KPath.toN_finish _
  | eastSpine j => exact KPath.toN_finish _
  | westAux => exact KPath.toN_finish _
  | eastAux => exact KPath.toN_finish _
  | westMid => exact KPath.toN_finish _
  | eastMid => exact KPath.toN_finish _

theorem cp_len_pos (b : Block) (c : CombEdge) : 0 < (cp b c).len := by
  by_contra h
  have h0 : (cp b c).len = 0 := by omega
  have hs := cp_start b c
  have hf := cp_finish b c
  rw [h0] at hf
  have he := combVertex_injective b (hs.symm.trans hf)
  obtain ⟨k, rfl⟩ : ∃ k, edgeOf k = c := by
    cases c with
    | star s => exact ⟨⟨s.val, by omega⟩, by simp [edgeOf, s.isLt]⟩
    | westSpine j => exact ⟨⟨16 + j.val, by omega⟩, by
        simp only [edgeOf]; split_ifs <;> first | omega | (congr 1; exact Fin.ext (by simp))⟩
    | eastSpine j => exact ⟨⟨22 + j.val, by omega⟩, by
        simp only [edgeOf]; split_ifs <;> first | omega | (congr 1; exact Fin.ext (by simp))⟩
    | westAux => exact ⟨12, by decide⟩
    | eastAux => exact ⟨13, by decide⟩
    | westMid => exact ⟨14, by decide⟩
    | eastMid => exact ⟨15, by decide⟩
  exact edgeOf_start_ne_finish k he

/-! ### Supports -/

/-- A set of vertices containing the branch path of a comb edge. -/
def CombSupp (b : Block) : CombEdge → KVertex → Prop
  | .star s => StarSupport b s
  | .westSpine j => fun v => v = .inl (toGrid (westSpine b j.val)) ∨
      v = .inl (toGrid (westSpine b (j.val + 1)))
  | .eastSpine j => fun v => v = .inl (toGrid (eastSpine b j.val)) ∨
      v = .inl (toGrid (eastSpine b (j.val + 1)))
  | .westAux => WestAuxSupport b
  | .eastAux => EastAuxSupport b
  | .westMid => fun v => ∃ k ≤ 3, v = .inl (toGrid (combMiddle b k))
  | .eastMid => fun v => ∃ k, 3 ≤ k ∧ k ≤ 7 ∧ v = .inl (toGrid (combMiddle b k))

theorem single_point {u v : KVertex} (h : Adj u v) (i : ℕ) (hi : i ≤ (KPath.single h).length) :
    (KPath.single h).toN.pt i = u ∨ (KPath.single h).toN.pt i = v := by
  rw [KPath.toN_pt _ hi]
  change (if i = 0 then u else v) = u ∨ (if i = 0 then u else v) = v
  split_ifs
  · exact .inl rfl
  · exact .inr rfl

theorem cp_supp (b : Block) (c : CombEdge) (i : ℕ) (hi : i ≤ (cp b c).len) :
    CombSupp b c ((cp b c).pt i) := by
  cases c with
  | star s =>
    by_cases h : s.val % 4 < 2
    · simp only [cp, dite_eq_left h] at hi ⊢
      rw [KPath.toN_pt _ hi]
      have := leftStarPath_support b (leftPortIdx s) s (leftPort_exact s h) ⟨i, by
        rw [KPath.toN_len] at hi; omega⟩
      simpa [CombSupp, StarSupport, h] using this
    · simp only [cp, dite_eq_right h] at hi ⊢
      rw [KPath.toN_pt _ hi]
      have := rightStarPath_support b (rightPortIdx s) s (rightPort_exact s (by omega)) ⟨i, by
        rw [KPath.toN_len] at hi; omega⟩
      simpa [CombSupp, StarSupport, h] using this
  | westSpine j => exact single_point _ i hi
  | eastSpine j => exact single_point _ i hi
  | westAux =>
    change WestAuxSupport b ((leftAuxToSpine b).toN.pt i)
    rw [KPath.toN_pt _ hi]
    exact leftAuxToSpine_support b ⟨i, by change i ≤ (leftAuxToSpine b).length at hi; omega⟩
  | eastAux =>
    change EastAuxSupport b ((rightAuxToSpine b).toN.pt i)
    rw [KPath.toN_pt _ hi]
    exact rightAuxToSpine_support b ⟨i, by change i ≤ (rightAuxToSpine b).length at hi; omega⟩
  | westMid =>
    have hi' : i ≤ 3 := hi
    refine ⟨3 - i, by omega, ?_⟩
    change (westMidPath b).toN.pt i = _
    rw [KPath.toN_pt _ hi]
    exact west_mid_point b ⟨i, by change i < 4; omega⟩
  | eastMid =>
    have hi' : i ≤ 4 := hi
    refine ⟨3 + i, by omega, by omega, ?_⟩
    change (eastMidPath b).toN.pt i = _
    rw [KPath.toN_pt _ hi]
    exact east_mid_point b ⟨i, by change i < 5; omega⟩

/-! ### Meeting points of supports -/

theorem westSpine_strict (b : Block) (j : ℕ) (hj : j ≤ 6) : StrictBlock b (westSpine b j) := by
  simp [StrictBlock, westSpine]; omega

theorem eastSpine_strict (b : Block) (j : ℕ) (hj : j ≤ 6) : StrictBlock b (eastSpine b j) := by
  simp [StrictBlock, eastSpine]; omega

theorem middle_eq_west (b : Block) {k j : ℕ} (hk : k ≤ 7) (hj : j ≤ 6)
    (h : (.inl (toGrid (combMiddle b k)) : KVertex) = .inl (toGrid (westSpine b j))) :
    k = 0 ∧ j = 3 := by
  have hh := toGrid_inj_of_bounds (strict_bounds b _ (middle_strict b k hk))
    (strict_bounds b _ (westSpine_strict b j hj)) (Sum.inl.inj h)
  have hx := congrArg Prod.fst hh
  have hy := congrArg Prod.snd hh
  simp [combMiddle, westSpine] at hx hy
  omega

theorem middle_eq_east (b : Block) {k j : ℕ} (hk : k ≤ 7) (hj : j ≤ 6)
    (h : (.inl (toGrid (combMiddle b k)) : KVertex) = .inl (toGrid (eastSpine b j))) :
    k = 7 ∧ j = 3 := by
  have hh := toGrid_inj_of_bounds (strict_bounds b _ (middle_strict b k hk))
    (strict_bounds b _ (eastSpine_strict b j hj)) (Sum.inl.inj h)
  have hx := congrArg Prod.fst hh
  have hy := congrArg Prod.snd hh
  simp [combMiddle, eastSpine] at hx hy
  omega

/-- A point of a star support inside the strict block is the finish of the star leg. -/
theorem star_strict (b : Block) (s : Fin 12) (p : NatCoord) (hp : StrictBlock b p)
    (h : StarSupport b s (.inl (toGrid p))) :
    (.inl (toGrid p) : KVertex) = combVertex b (CombEdge.star s).finish := by
  have hh := star_support_inside_block b s p hp h
  by_cases hs : s.val % 4 < 2
  · rw [ite_eq_left hs] at hh
    simp only [CombEdge.finish, ite_eq_left hs, combVertex, combCoord, hh]
  · rw [ite_eq_right hs] at hh
    simp only [CombEdge.finish, ite_eq_right hs, combVertex, combCoord, hh]

/-- The finish of a star leg is a spine vertex. -/
theorem star_finish_spine (b : Block) (s : Fin 12) :
    ∃ j : ℕ, j ≤ 6 ∧ (combVertex b (CombEdge.star s).finish =
      .inl (toGrid (westSpine b j)) ∨ combVertex b (CombEdge.star s).finish =
      .inl (toGrid (eastSpine b j))) := by
  by_cases hs : s.val % 4 < 2
  · refine ⟨(leftPortIdx s).val, by have := (leftPortIdx s).isLt; omega, .inl ?_⟩
    simp only [CombEdge.finish, ite_eq_left hs, combVertex, combCoord]
  · refine ⟨(rightPortIdx s).val, by have := (rightPortIdx s).isLt; omega, .inr ?_⟩
    simp only [CombEdge.finish, ite_eq_right hs, combVertex, combCoord]

/-- Each support point is the grid image of some coordinate, or a center. -/
theorem mid_west_point (b : Block) (v : KVertex) (h : CombSupp b .westMid v) :
    ∃ k ≤ 3, v = .inl (toGrid (combMiddle b k)) := h

/-- Any two distinct comb edges meet, within their supports, only at ends of the first one. -/
theorem supp_meet (b : Block) (c c' : CombEdge) (hne : c ≠ c') (v : KVertex)
    (h : CombSupp b c v) (h' : CombSupp b c' v) :
    v = combVertex b c.start ∨ v = combVertex b c.finish := by
  have hbd := block_bounds b
  -- a helper for the strict-block points of the second support
  cases c with
  | star s =>
    cases c' with
    | star t =>
      have hst : s ≠ t := fun e => hne (by rw [e])
      exact .inl (star_support_intersection b s t hst v h h').1
    | westAux => exact False.elim (aux_star_support_disjoint b s v (.inl h') h)
    | eastAux => exact False.elim (aux_star_support_disjoint b s v (.inr h') h)
    | westMid =>
      obtain ⟨k, hk, rfl⟩ := h'
      exact .inr (star_strict b s _ (middle_strict b k (by omega)) h)
    | eastMid =>
      obtain ⟨k, -, hk, rfl⟩ := h'
      exact .inr (star_strict b s _ (middle_strict b k hk) h)
    | westSpine j =>
      rcases h' with rfl | rfl
      · exact .inr (star_strict b s _ (westSpine_strict b _ (by omega)) h)
      · exact .inr (star_strict b s _ (westSpine_strict b _ (by omega)) h)
    | eastSpine j =>
      rcases h' with rfl | rfl
      · exact .inr (star_strict b s _ (eastSpine_strict b _ (by omega)) h)
      · exact .inr (star_strict b s _ (eastSpine_strict b _ (by omega)) h)
  | westAux =>
    have hfin : ∀ p, StrictBlock b p → WestAuxSupport b (.inl (toGrid p)) →
        (.inl (toGrid p) : KVertex) = combVertex b CombEdge.westAux.finish := by
      intro p hp hs
      rw [west_aux_support_inside_block b p hp hs]
      rfl
    cases c' with
    | star t => exact False.elim (aux_star_support_disjoint b t v (.inl h) h')
    | westAux => exact False.elim (hne rfl)
    | eastAux =>
      exact .inl (aux_support_intersection b v h h')
    | westMid =>
      obtain ⟨k, hk, rfl⟩ := h'
      exact .inr (hfin _ (middle_strict b k (by omega)) h)
    | eastMid =>
      obtain ⟨k, -, hk, rfl⟩ := h'
      exact .inr (hfin _ (middle_strict b k hk) h)
    | westSpine j =>
      rcases h' with rfl | rfl
      · exact .inr (hfin _ (westSpine_strict b _ (by omega)) h)
      · exact .inr (hfin _ (westSpine_strict b _ (by omega)) h)
    | eastSpine j =>
      rcases h' with rfl | rfl
      · exact .inr (hfin _ (eastSpine_strict b _ (by omega)) h)
      · exact .inr (hfin _ (eastSpine_strict b _ (by omega)) h)
  | eastAux =>
    have hfin : ∀ p, StrictBlock b p → EastAuxSupport b (.inl (toGrid p)) →
        (.inl (toGrid p) : KVertex) = combVertex b CombEdge.eastAux.finish := by
      intro p hp hs
      rw [east_aux_support_inside_block b p hp hs]
      rfl
    cases c' with
    | star t => exact False.elim (aux_star_support_disjoint b t v (.inr h) h')
    | westAux =>
      exact .inl (aux_support_intersection b v h' h)
    | eastAux => exact False.elim (hne rfl)
    | westMid =>
      obtain ⟨k, hk, rfl⟩ := h'
      exact .inr (hfin _ (middle_strict b k (by omega)) h)
    | eastMid =>
      obtain ⟨k, -, hk, rfl⟩ := h'
      exact .inr (hfin _ (middle_strict b k hk) h)
    | westSpine j =>
      rcases h' with rfl | rfl
      · exact .inr (hfin _ (westSpine_strict b _ (by omega)) h)
      · exact .inr (hfin _ (westSpine_strict b _ (by omega)) h)
    | eastSpine j =>
      rcases h' with rfl | rfl
      · exact .inr (hfin _ (eastSpine_strict b _ (by omega)) h)
      · exact .inr (hfin _ (eastSpine_strict b _ (by omega)) h)
  | westMid =>
    obtain ⟨k, hk, rfl⟩ := h
    have hw : ∀ j, j ≤ 6 → (.inl (toGrid (combMiddle b k)) : KVertex) =
        .inl (toGrid (westSpine b j)) →
        (.inl (toGrid (combMiddle b k)) : KVertex) = combVertex b CombEdge.westMid.finish := by
      intro j hj he
      obtain ⟨hk0, hj3⟩ := middle_eq_west b (by omega) hj he
      subst hj3
      exact he
    have he : ∀ j, j ≤ 6 → (.inl (toGrid (combMiddle b k)) : KVertex) ≠
        .inl (toGrid (eastSpine b j)) := by
      intro j hj he
      have := middle_eq_east b (by omega) hj he
      omega
    cases c' with
    | star t =>
      have h2 := star_strict b t _ (middle_strict b k (by omega)) h'
      obtain ⟨j, hj, hj' | hj'⟩ := star_finish_spine b t
      · exact .inr (hw j hj (h2.trans hj'))
      · exact False.elim (he j hj (h2.trans hj'))
    | westAux =>
      have h2 := west_aux_support_inside_block b _ (middle_strict b k (by omega)) h'
      have := middle_eq_west b (k := k) (j := 0) (by omega) (by omega) (by rw [h2])
      omega
    | eastAux =>
      have h2 := east_aux_support_inside_block b _ (middle_strict b k (by omega)) h'
      exact False.elim (he 6 (by omega) (by rw [h2]))
    | westMid => exact False.elim (hne rfl)
    | eastMid =>
      obtain ⟨k', hk1, hk2, hkk⟩ := h'
      have hh := toGrid_inj_of_bounds (strict_bounds b _ (middle_strict b k (by omega)))
        (strict_bounds b _ (middle_strict b k' hk2)) (Sum.inl.inj hkk)
      have hx := congrArg Prod.fst hh
      simp [combMiddle] at hx
      have hk3 : k = 3 := by omega
      subst hk3
      exact .inl rfl
    | westSpine j =>
      rcases h' with h' | h'
      · exact .inr (hw _ (by omega) h')
      · exact .inr (hw _ (by omega) h')
    | eastSpine j =>
      rcases h' with h' | h'
      · exact False.elim (he _ (by omega) h')
      · exact False.elim (he _ (by omega) h')
  | eastMid =>
    obtain ⟨k, hk3, hk, rfl⟩ := h
    have hw : ∀ j, j ≤ 6 → (.inl (toGrid (combMiddle b k)) : KVertex) =
        .inl (toGrid (eastSpine b j)) →
        (.inl (toGrid (combMiddle b k)) : KVertex) = combVertex b CombEdge.eastMid.finish := by
      intro j hj he
      obtain ⟨hk0, hj3⟩ := middle_eq_east b hk hj he
      subst hj3
      exact he
    have he : ∀ j, j ≤ 6 → (.inl (toGrid (combMiddle b k)) : KVertex) ≠
        .inl (toGrid (westSpine b j)) := by
      intro j hj he
      have := middle_eq_west b hk hj he
      omega
    cases c' with
    | star t =>
      have h2 := star_strict b t _ (middle_strict b k hk) h'
      obtain ⟨j, hj, hj' | hj'⟩ := star_finish_spine b t
      · exact False.elim (he j hj (h2.trans hj'))
      · exact .inr (hw j hj (h2.trans hj'))
    | westAux =>
      have h2 := west_aux_support_inside_block b _ (middle_strict b k hk) h'
      exact False.elim (he 0 (by omega) (by rw [h2]))
    | eastAux =>
      have h2 := east_aux_support_inside_block b _ (middle_strict b k hk) h'
      have := middle_eq_east b (k := k) (j := 6) hk (by omega) (by rw [h2])
      omega
    | westMid =>
      obtain ⟨k', hk1, hkk⟩ := h'
      have hh := toGrid_inj_of_bounds (strict_bounds b _ (middle_strict b k hk))
        (strict_bounds b _ (middle_strict b k' (by omega))) (Sum.inl.inj hkk)
      have hx := congrArg Prod.fst hh
      simp [combMiddle] at hx
      have hk3' : k = 3 := by omega
      subst hk3'
      exact .inl rfl
    | eastMid => exact False.elim (hne rfl)
    | westSpine j =>
      rcases h' with h' | h'
      · exact False.elim (he _ (by omega) h')
      · exact False.elim (he _ (by omega) h')
    | eastSpine j =>
      rcases h' with h' | h'
      · exact .inr (hw _ (by omega) h')
      · exact .inr (hw _ (by omega) h')
  | westSpine j =>
    rcases h with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  | eastSpine j =>
    rcases h with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl

/-! ### Interior points -/

/-- An interior point of a branch path lies on no other branch path. -/
theorem cp_interior_unique (b : Block) {c c' : CombEdge} {i j : ℕ} (hi0 : 0 < i)
    (hi : i < (cp b c).len) (hj : j ≤ (cp b c').len) (h : (cp b c).pt i = (cp b c').pt j) :
    c = c' ∧ i = j := by
  by_cases hc : c = c'
  · subst hc
    exact ⟨rfl, (cp b c).inj i j hi.le hj h⟩
  · have hm := supp_meet b c c' hc _ (cp_supp b c i hi.le) (h ▸ cp_supp b c' j hj)
    rw [← cp_start, ← cp_finish] at hm
    rcases hm with hm | hm
    · have := (cp b c).inj i 0 hi.le (Nat.zero_le _) hm
      omega
    · have := (cp b c).inj i _ hi.le le_rfl hm
      omega

/-- An interior point of a branch path is not a comb vertex. -/
theorem cp_interior_not_comb (b : Block) {c : CombEdge} {i : ℕ} (hi0 : 0 < i)
    (hi : i < (cp b c).len) (u : CombVertex) : (cp b c).pt i ≠ combVertex b u := by
  intro h
  obtain ⟨q, rfl⟩ := cv_surjective u
  rcases dart_cases q with ⟨hs, _⟩ | ⟨hs, _⟩
  · have hu : cv q = (edgeOf (edgeIdx q)).start := by simp [cv, hs]
    rw [hu, ← cp_start] at h
    have := (cp_interior_unique b hi0 hi (Nat.zero_le _) h).2
    omega
  · have hu : cv q = (edgeOf (edgeIdx q)).finish := by simp [cv, hs]
    rw [hu, ← cp_finish] at h
    obtain ⟨rfl, h2⟩ := cp_interior_unique b hi0 hi le_rfl h
    omega

/-- A point of a branch path equal to a comb vertex is one of its two ends. -/
theorem cp_at_comb (b : Block) {c : CombEdge} {i : ℕ} (hi : i ≤ (cp b c).len) (u : CombVertex)
    (h : (cp b c).pt i = combVertex b u) :
    (i = 0 ∧ u = c.start) ∨ (i = (cp b c).len ∧ u = c.finish) := by
  by_cases h0 : i = 0
  · subst h0
    rw [cp_start] at h
    exact .inl ⟨rfl, combVertex_injective b h.symm⟩
  · by_cases hl : i = (cp b c).len
    · subst hl
      rw [cp_finish] at h
      exact .inr ⟨rfl, combVertex_injective b h.symm⟩
    · exact False.elim (cp_interior_not_comb b (by omega) (by omega) u h)

end HananiTutteGenusThree.Grid
