import HananiTutteGenusThree.LowerTarget

/-!
# Second and penultimate points of the branch paths

The comb darts leave a comb vertex towards the second point (at the start of a branch path) or
towards the penultimate point (at its finish). We compute these points exactly.
-/

namespace HananiTutteGenusThree.Grid

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

set_option linter.unusedSectionVars false

variable (b : Block)

/-- The unit steps in the four compass directions: east, north, west, south. -/
def stepDir (d : Fin 4) (p : NatCoord) : NatCoord :=
  if d.val = 0 then east p else if d.val = 1 then north p else if d.val = 2 then west p
  else south p

theorem leftStar_pt (j : Fin 7) (s : Fin 12) (hport : port s = toGrid (101, 480 + j.val))
    (i : ℕ) (hi0 : 0 < i) (hi : i ≤ routeLength 480 (blockX b) (blockY b) j.val + 1) :
    (leftStarPath b j s hport).toN.pt i =
      .inl (toGrid (routePoint 480 (blockX b) (blockY b) j.val (i - 1))) := by
  have hlen : (leftStarPath b j s hport).length =
      routeLength 480 (blockX b) (blockY b) j.val + 2 := rfl
  rw [KPath.toN_pt _ (by rw [hlen]; omega)]
  change (if h : i ≤ routeLength 480 (blockX b) (blockY b) j.val + 1 then
    (if i = 0 then (Sum.inr (centerOf s) : KVertex) else
      .inl (toGrid (routePoint 480 (blockX b) (blockY b) j.val (i - 1))))
    else .inl (toGrid (westSpine b j.val))) = _
  rw [dite_eq_left hi, ite_eq_right (by omega)]

theorem rightStar_pt (j : Fin 7) (s : Fin 12) (hport : port s = toGrid (899, 481 + j.val))
    (i : ℕ) (hi0 : 0 < i)
    (hi : i ≤ routeLength 481 (1000 - (blockX b + 9)) (blockY b) j.val + 1) :
    (rightStarPath b j s hport).toN.pt i =
      .inl (toGrid (rightPoint (blockX b) (blockY b) j.val (i - 1))) := by
  have hlen : (rightStarPath b j s hport).length =
      routeLength 481 (1000 - (blockX b + 9)) (blockY b) j.val + 2 := rfl
  rw [KPath.toN_pt _ (by rw [hlen]; omega)]
  change (if h : i ≤ routeLength 481 (1000 - (blockX b + 9)) (blockY b) j.val + 1 then
    (if i = 0 then (Sum.inr (centerOf s) : KVertex) else
      .inl (toGrid (rightPoint (blockX b) (blockY b) j.val (i - 1))))
    else .inl (toGrid (eastSpine b j.val))) = _
  rw [dite_eq_left hi, ite_eq_right (by omega)]

/-- The second point of a star leg is its port. -/
theorem star_second (s : Fin 12) : (cp b (.star s)).pt 1 = .inl (port s) := by
  by_cases h : s.val % 4 < 2
  · simp only [cp, dite_eq_left h]
    rw [leftStar_pt b _ s _ 1 (by omega) (by omega), leftPort_exact s h]
    simp [route_start]
  · simp only [cp, dite_eq_right h]
    rw [rightStar_pt b _ s _ 1 (by omega) (by omega), rightPort_exact s (by omega)]
    simp [rightPoint, route_start, reflect]

/-- The penultimate point of a star leg is the boundary vertex next to its spine vertex. -/
theorem star_penult (s : Fin 12) :
    (cp b (.star s)).pt ((cp b (.star s)).len - 1) =
      if s.val % 4 < 2 then .inl (toGrid (westBoundary b (leftPortIdx s).val))
      else .inl (toGrid (eastBoundary b (rightPortIdx s).val)) := by
  obtain ⟨ha, ha', hb, hb'⟩ := block_bounds b
  by_cases h : s.val % 4 < 2
  · simp only [cp, dite_eq_left h, ite_eq_left h]
    have hlen : (leftStarPath b (leftPortIdx s) s (leftPort_exact s h)).toN.len =
        routeLength 480 (blockX b) (blockY b) (leftPortIdx s).val + 2 := rfl
    rw [hlen, show routeLength 480 (blockX b) (blockY b) (leftPortIdx s).val + 2 - 1 =
      routeLength 480 (blockX b) (blockY b) (leftPortIdx s).val + 1 from rfl,
      leftStar_pt b _ s _ _ (by omega) le_rfl, Nat.add_sub_cancel,
      route_end _ _ _ _ ha (leftPortIdx s).isLt]
    rfl
  · simp only [cp, dite_eq_right h, ite_eq_right h]
    have hlen : (rightStarPath b (rightPortIdx s) s (rightPort_exact s (by omega))).toN.len =
        routeLength 481 (1000 - (blockX b + 9)) (blockY b) (rightPortIdx s).val + 2 := rfl
    rw [hlen, show routeLength 481 (1000 - (blockX b + 9)) (blockY b) (rightPortIdx s).val + 2 - 1
      = routeLength 481 (1000 - (blockX b + 9)) (blockY b) (rightPortIdx s).val + 1 from rfl,
      rightStar_pt b _ s _ _ (by omega) le_rfl, Nat.add_sub_cancel]
    unfold rightPoint
    rw [route_end _ _ _ _ (by omega) (rightPortIdx s).isLt]
    congr 2
    apply Prod.ext <;> simp [reflect, eastBoundary]
    all_goals omega

theorem westAux_penult :
    (cp b .westAux).pt ((cp b .westAux).len - 1) = .inl (toGrid (westBoundary b 0)) := by
  obtain ⟨ha, ha', hb, hb'⟩ := block_bounds b
  let n := routeLength 480 (blockX b) (blockY b) 0
  have hn : 0 < n := by
    have h := bend_bounds 480 (blockY b) 0 (by decide)
    simp only [n, routeLength]
    omega
  have hlen : (cp b .westAux).len = 991 + n + 1 := rfl
  rw [hlen, show 991 + n + 1 - 1 = 991 + n from rfl]
  change (leftAuxToSpine b).toN.pt (991 + n) = _
  rw [KPath.toN_pt _ (by change 991 + n ≤ 991 + n + 1; omega)]
  change (if h : 991 + n ≤ 991 + n then
    (Sum.inl (toGrid (joinNat (fun k => auxPoint (991 - k))
      (routePoint 480 (blockX b) (blockY b) 0) 991 (991 + n))) : KVertex)
    else .inl (toGrid (westSpine b 0))) = _
  rw [dite_eq_left le_rfl, joinNat, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  rw [route_end _ _ _ _ ha (by decide)]
  rfl

theorem eastAux_penult :
    (cp b .eastAux).pt ((cp b .eastAux).len - 1) = .inl (toGrid (eastBoundary b 6)) := by
  obtain ⟨ha, ha', hb, hb'⟩ := block_bounds b
  let n := routeLength 481 (1000 - (blockX b + 9)) (blockY b) 6
  have hn : 0 < n := by
    have h := bend_bounds 481 (blockY b) 6 (by decide)
    simp only [n, routeLength]
    omega
  have hlen : (cp b .eastAux).len = 964 + n + 1 := rfl
  rw [hlen, show 964 + n + 1 - 1 = 964 + n from rfl]
  change (rightAuxToSpine b).toN.pt (964 + n) = _
  rw [KPath.toN_pt _ (by change 964 + n ≤ 964 + n + 1; omega)]
  change (if h : 964 + n ≤ 964 + n then
    (Sum.inl (toGrid (joinNat (fun k => auxPoint (991 + k))
      (rightPoint (blockX b) (blockY b) 6) 964 (964 + n))) : KVertex)
    else .inl (toGrid (eastSpine b 6))) = _
  rw [dite_eq_left le_rfl, joinNat, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  unfold rightPoint
  rw [route_end _ _ _ _ (by omega) (by decide)]
  congr 2
  apply Prod.ext <;> simp [reflect, eastBoundary] <;> omega

theorem westMid_penult :
    (cp b .westMid).pt ((cp b .westMid).len - 1) = .inl (toGrid (combMiddle b 1)) := by
  change (westMidPath b).toN.pt 2 = _
  rw [KPath.toN_pt _ (by change 2 ≤ 3; omega)]
  exact west_mid_point b ⟨2, by change 2 < 4; omega⟩

theorem eastMid_penult :
    (cp b .eastMid).pt ((cp b .eastMid).len - 1) = .inl (toGrid (combMiddle b 6)) := by
  change (eastMidPath b).toN.pt 3 = _
  rw [KPath.toN_pt _ (by change 3 ≤ 4; omega)]
  exact east_mid_point b ⟨3, by change 3 < 5; omega⟩

theorem westSpine_len (j : Fin 6) : (cp b (.westSpine j)).len = 1 := rfl
theorem eastSpine_len (j : Fin 6) : (cp b (.eastSpine j)).len = 1 := rfl

theorem westSpine_pt1 (j : Fin 6) :
    (cp b (.westSpine j)).pt 1 = .inl (toGrid (westSpine b (j.val + 1))) := by
  have := cp_finish b (.westSpine j)
  rw [westSpine_len] at this
  exact this

theorem eastSpine_pt1 (j : Fin 6) :
    (cp b (.eastSpine j)).pt 1 = .inl (toGrid (eastSpine b (j.val + 1))) := by
  have := cp_finish b (.eastSpine j)
  rw [eastSpine_len] at this
  exact this

theorem westSpine_pt0 (j : Fin 6) :
    (cp b (.westSpine j)).pt 0 = .inl (toGrid (westSpine b j.val)) := cp_start b _

theorem eastSpine_pt0 (j : Fin 6) :
    (cp b (.eastSpine j)).pt 0 = .inl (toGrid (eastSpine b j.val)) := cp_start b _

end HananiTutteGenusThree.Grid
