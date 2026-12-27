module

public import TopComb.LowerEnvelopes.FanSegments

/-!
# The separation of fans for segments

If a fan word with fans of two segments is realized by segments, then so is the word that arises by
the separation of the fans: the lower segment of each fan is translated to the left by a small
number `δ > 0`. At its left end it is the lowest segment. At the old left end the upper segment
begins below it, and it is the lowest segment again as soon as the upper segment has crossed it.
All conditions are checked for `δ → 0`.

The composition is treated in `TopComb.LowerEnvelopes.FanSegmentComposition`.

## Main results

* `TopComb.LowerEnvelopes.IsRealizable.separate`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.2.
-/

@[expose] public section

open List Filter Topology TopComb.DavenportSchinzel TopComb.DavenportSchinzel.FanToken

namespace TopComb.LowerEnvelopes

variable {f M F G i j : ℕ} {W : List FanToken}

private theorem mul_add_inj (hi : i < M) (hj : j < M) :
    F * M + i = G * M + j ↔ F = G ∧ i = j := by
  constructor
  · intro h
    have h1 := congrArg (· / M) h
    have h2 := congrArg (· % M) h
    have hM : 0 < M := by omega
    simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
    subst h2
    exact ⟨Nat.eq_of_mul_eq_mul_right hM (by omega), rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem mul_add_div (hi : i < M) : (F * M + i) / M = F := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]

private theorem mul_add_mod (hi : i < M) : (F * M + i) % M = i := by
  rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hi]

private theorem exists_eq_mul_add {X : ℕ} (hX : X < f * M) :
    ∃ F i, F < f ∧ i < M ∧ X = F * M + i :=
  have hM : 0 < M := Nat.pos_of_ne_zero fun h => by simp [h] at hX
  ⟨X / M, X % M, (Nat.div_lt_iff_lt_mul hM).2 hX, Nat.mod_lt _ hM, (Nat.div_add_mod' X M).symm⟩

/-! ### Separation -/

/-- **Separation for segments.** -/
theorem IsRealizable.separate (hW : IsFanWord f 2 W) (h : IsRealizable f 2 W) :
    IsRealizable (f * 2) 1 (separateFans W) := by
  intro r
  obtain ⟨S, L, rfl, hS⟩ := h 2
  -- the point at which the first segment is lowest again
  let w : ℕ → ℝ := fun F => (S (F, 0)).slope / ((S (F, 1)).slope - (S (F, 0)).slope) + 1
  let T : ℝ → ℕ × ℕ → FanSegment := fun δ z =>
    { S (z.1 / 2, z.1 % 2) with
      left := (S (z.1 / 2, 0)).left + δ * ((z.1 % 2 : ℕ) - 1 : ℝ)
      height := (S (z.1 / 2, 0)).height }
  let B : FanToken × ℝ → List (FanToken × ℝ) := fun q => q.1.rec
    (fun F => [(start (F * 2), -1), (start (F * 2 + 1), 0), (letter (F * 2) 0, w F)])
    (fun F j => [(letter (F * 2 + j) 0, 0)])
  have hslope : ∀ F < f, 0 < (S (F, 0)).slope ∧ (S (F, 0)).slope < (S (F, 1)).slope := by
    intro F hF
    have h1 := hS.slope_pos (F, 0) hF (by simp)
    have h2 := hS.mul_slope_le F 0 1 hF (by omega) (by omega)
    exact ⟨h1, by linarith⟩
  have hw : ∀ F < f, 0 < w F ∧ (S (F, 0)).slope * (w F + 1) < (S (F, 1)).slope * w F := by
    intro F hF
    obtain ⟨h1, h2⟩ := hslope F hF
    have h3 : 0 < (S (F, 1)).slope - (S (F, 0)).slope := by linarith
    have h4 : 0 < w F := by positivity
    refine ⟨h4, ?_⟩
    have h5 : w F * ((S (F, 1)).slope - (S (F, 0)).slope) =
        (S (F, 0)).slope + ((S (F, 1)).slope - (S (F, 0)).slope) := by
      simp only [w]
      field_simp
    nlinarith
  have hlt : ∀ q ∈ L, q.1.read.1 < f ∧ q.1.read.2 < 2 := fun q hq =>
    hW.read_lt (by omega) (mem_map_of_mem hq)
  have hB : L.flatMap (fun q => (B q).map Prod.fst) = separateFans (L.map Prod.fst) := by
    rw [separateFans, flatMap_map]
    refine flatMap_congr fun q _ => ?_
    obtain ⟨t, x⟩ := q
    cases t <;> rfl
  rw [← hB]
  refine exists_isFanRealization_of_eventually hS.pairwise T B ?_ ?_
    (fun F i j _ hi hj => by omega) ?_ ?_ ?_
  · -- the order of the points
    rintro ⟨t, x⟩ hq
    cases t with
    | start F =>
      have h1 : 0 < w F := (hw F (hlt _ hq).1).1
      have h2 : -1 < w F := by linarith
      simp [B, h1, h2]
    | letter F j => simp [B]
  · -- the segments
    intro X l hX hl
    obtain rfl : l = 0 := by omega
    obtain ⟨F, i, hF, hi, rfl⟩ := exists_eq_mul_add hX
    simp only [T, mul_add_div hi, mul_add_mod hi]
    refine Eventually.and ?_ (Eventually.of_forall fun _ => hS.slope_pos (F, i) hF hi)
    refine eventually_lt_of_continuous (by fun_prop) (by fun_prop) ?_
    rw [zero_mul, add_zero, ← hS.left_eq_left hW hF hi]
    exact hS.left_lt_right (F, i) hF hi
  · -- the points
    rintro ⟨t, x⟩ hq e he
    obtain ⟨y, hy⟩ := hS.exists_isFanWitness _ hq
    -- the segments of other fans, and the segments that are not lowest
    have other : ∀ (w' : ℝ) (y' : ℝ → ℝ), Continuous y' → y' 0 = y → ∀ F i, F < f → i < 2 →
        ¬ Hits (F, i) t → ∀ᶠ δ in 𝓝[>] (0 : ℝ), (T δ (F * 2 + i, 0)).left ≤ x + δ * w' →
          x + δ * w' ≤ (T δ (F * 2 + i, 0)).right →
            y' δ < (T δ (F * 2 + i, 0)).eval (x + δ * w') := by
      intro w' y' hy' hy0 F i hF hi hh
      refine eventually_lt_eval (T := fun δ => T δ (F * 2 + i, 0)) (x := fun δ => x + δ * w')
        (by simp only [T]; fun_prop) (by simp only [T]; fun_prop) (by simp only [T]; fun_prop)
        (by simp only [T]; fun_prop) (by fun_prop) hy' ?_
      simp only [T, mul_add_div hi, mul_add_mod hi, zero_mul, add_zero, FanSegment.eval, hy0]
      rw [← hS.left_eq_left hW hF hi, ← hS.height_eq_height hW hF hi]
      exact (hy (F, i) hF hi).2 hh
    cases t with
    | letter G k =>
      obtain rfl := mem_singleton.1 he
      obtain ⟨hG, hk⟩ := hlt _ hq
      simp only [read_letter] at hG hk
      have h1 := (hy (G, k) hG hk).1 rfl
      have hne := hS.ne_left hW (by omega) hq hG (by simp)
      have hle := hS.left_eq_left hW hG hk ▸ h1.1
      refine ⟨fun δ => (T δ (G * 2 + k, 0)).eval x, fun X l hX hl => ?_⟩
      obtain rfl : l = 0 := by omega
      obtain ⟨F, i, hF, hi, rfl⟩ := exists_eq_mul_add hX
      by_cases hh : F = G ∧ i = k
      · obtain ⟨rfl, rfl⟩ := hh
        have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (T δ (F * 2 + i, 0)).left < x := by
          refine eventually_lt_of_continuous (by simp only [T]; fun_prop) (by fun_prop) ?_
          simp only [T, mul_add_div hi, zero_mul, add_zero]
          exact lt_of_le_of_ne hle hne.symm
        refine h2.mono fun δ h2 => ⟨fun _ => ?_, fun h => absurd rfl h⟩
        simp only [mul_zero, add_zero, and_true]
        refine ⟨h2.le, ?_⟩
        simp only [T, mul_add_div hi, mul_add_mod hi]
        exact h1.2.1
      · have h2 : ¬ Hits (F, i) (letter G k) := fun h => hh (Prod.ext_iff.1 h)
        refine (other 0 (fun δ => (T δ (G * 2 + k, 0)).eval x) ?_ ?_ F i hF hi h2).mono
          fun δ h3 => ⟨fun h => absurd ((mul_add_inj hi hk).1 (congrArg Prod.fst h)) hh,
            fun _ => h3⟩
        · simp only [T, FanSegment.eval]
          fun_prop
        · simp only [T, mul_add_div hk, mul_add_mod hk, zero_mul, add_zero, FanSegment.eval]
          rw [← hS.left_eq_left hW hG hk, ← hS.height_eq_height hW hG hk]
          exact h1.2.2
    | start G =>
      have hG : G < f := (hlt _ hq).1
      obtain ⟨hw0, hw1⟩ := hw G hG
      obtain ⟨hs0, hs1⟩ := hslope G hG
      have ha : (S (G, 0)).left = x := hS.left_eq _ hq G 0 (by omega) rfl
      have hh0 : (S (G, 0)).height = y := by
        have := ((hy (G, 0) hG (by simp)).1 rfl).2.2
        simpa [FanSegment.eval, ha] using this
      have hb : ∀ (w' : ℝ) i, i < 2 → ∀ᶠ δ in 𝓝[>] (0 : ℝ), x + δ * w' < (S (G, i)).right := by
        intro w' i hi
        refine eventually_lt_of_continuous (by fun_prop) (by fun_prop) ?_
        rw [zero_mul, add_zero, ← ha, ← hS.left_eq_left hW hG hi]
        exact hS.left_lt_right (G, i) hG hi
      have hT0 : ∀ δ, T δ (G * 2 + 0, 0) = ⟨x - δ, (S (G, 0)).right, (S (G, 0)).slope, y⟩ := by
        intro δ
        simp only [T, mul_add_div (show 0 < 2 by omega), mul_add_mod (show 0 < 2 by omega), ha, hh0]
        congr 1
        push_cast
        ring
      have hT1 : ∀ δ, T δ (G * 2 + 1, 0) = ⟨x, (S (G, 1)).right, (S (G, 1)).slope, y⟩ := by
        intro δ
        simp only [T, mul_add_div (show 1 < 2 by omega), mul_add_mod (show 1 < 2 by omega), ha, hh0]
        congr 1
        push_cast
        ring
      -- it suffices to consider the two segments of the fan
      have key : ∀ (e : FanToken × ℝ) (c : ℝ), (∀ F i, F < f → i < 2 → F ≠ G →
          ¬ Hits (F * 2 + i, 0) e.1) →
          (∀ i, i < 2 → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
            (Hits (G * 2 + i, 0) e.1 → (T δ (G * 2 + i, 0)).left ≤ x + δ * e.2 ∧
              x + δ * e.2 ≤ (T δ (G * 2 + i, 0)).right ∧
              (T δ (G * 2 + i, 0)).eval (x + δ * e.2) = y + δ * c) ∧
            (¬ Hits (G * 2 + i, 0) e.1 → (T δ (G * 2 + i, 0)).left ≤ x + δ * e.2 →
              x + δ * e.2 ≤ (T δ (G * 2 + i, 0)).right →
              y + δ * c < (T δ (G * 2 + i, 0)).eval (x + δ * e.2))) →
          ∃ y' : ℝ → ℝ, ∀ X l, X < f * 2 → l < 1 → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
            (Hits (X, l) e.1 → (T δ (X, l)).left ≤ x + δ * e.2 ∧
              x + δ * e.2 ≤ (T δ (X, l)).right ∧ (T δ (X, l)).eval (x + δ * e.2) = y' δ) ∧
            (¬ Hits (X, l) e.1 → (T δ (X, l)).left ≤ x + δ * e.2 →
              x + δ * e.2 ≤ (T δ (X, l)).right → y' δ < (T δ (X, l)).eval (x + δ * e.2)) := by
        intro e c h1 h2
        refine ⟨fun δ => y + δ * c, fun X l hX hl => ?_⟩
        obtain rfl : l = 0 := by omega
        obtain ⟨F, i, hF, hi, rfl⟩ := exists_eq_mul_add hX
        by_cases hFG : F = G
        · subst hFG
          exact h2 i hi
        · exact (other e.2 (fun δ => y + δ * c) (by fun_prop) (by simp) F i hF hi hFG).mono
            fun δ h3 => ⟨fun h => absurd h (h1 F i hF hi hFG), fun _ => h3⟩
      simp only [B, mem_cons, not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · refine key _ 0 (fun F i _ hi hFG h => hFG ((mul_add_inj hi (show 0 < 2 by omega)).1 h).1)
          fun i hi => ?_
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · filter_upwards [hb (-1) 0 (by omega)] with δ h1
          rw [hT0]
          refine ⟨fun _ => ⟨by simp only; linarith, h1.le, ?_⟩, fun h => absurd rfl h⟩
          simp only [FanSegment.eval]
          ring
        · filter_upwards [self_mem_nhdsWithin] with δ hδ
          have hδ : 0 < δ := hδ
          rw [hT1]
          exact ⟨fun h => absurd ((mul_add_inj (i := 1) (j := 0) (by omega) (by omega)).1 h).2
            (by omega), fun _ h => absurd h (by simp only; linarith)⟩
      · refine key _ 0 (fun F i _ hi hFG h => hFG ((mul_add_inj hi (show 1 < 2 by omega)).1 h).1)
          fun i hi => ?_
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · filter_upwards [self_mem_nhdsWithin] with δ hδ
          have hδ : 0 < δ := hδ
          rw [hT0]
          refine ⟨fun h => absurd ((mul_add_inj (i := 0) (j := 1) (by omega) (by omega)).1 h).2
            (by omega), fun _ _ _ => ?_⟩
          simp only [FanSegment.eval]
          nlinarith
        · filter_upwards [hb 0 1 (by omega)] with δ h1
          rw [hT1]
          refine ⟨fun _ => ⟨by simp, h1.le, ?_⟩, fun h => absurd rfl h⟩
          simp [FanSegment.eval]
      · refine key _ ((S (G, 0)).slope * (w G + 1)) (fun F i _ hi hFG h => hFG
          ((mul_add_inj hi (show 0 < 2 by omega)).1 (congrArg Prod.fst h)).1) fun i hi => ?_
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · filter_upwards [hb (w G) 0 (by omega), self_mem_nhdsWithin] with δ h1 hδ
          have hδ : 0 < δ := hδ
          rw [hT0]
          refine ⟨fun _ => ⟨by simp only; nlinarith, h1.le, ?_⟩, fun h => absurd rfl h⟩
          simp only [FanSegment.eval]
          ring
        · filter_upwards [self_mem_nhdsWithin] with δ hδ
          have hδ : 0 < δ := hδ
          rw [hT1]
          refine ⟨fun h => absurd ((mul_add_inj (i := 1) (j := 0) (by omega) (by omega)).1
            (congrArg Prod.fst h)).2 (by omega), fun _ _ _ => ?_⟩
          simp only [FanSegment.eval]
          nlinarith [mul_lt_mul_of_pos_left hw1 hδ]
  · -- the left ends
    rintro ⟨t, x⟩ hq e he X l hX hl hs δ
    obtain ⟨F, i, hF, hi, rfl⟩ := exists_eq_mul_add hX
    cases t with
    | letter G k =>
      obtain rfl := mem_singleton.1 he
      cases hs
    | start G =>
      have ha : (S (G, 0)).left = x := hS.left_eq _ hq G 0 (by omega) rfl
      simp only [B, mem_cons, not_mem_nil, or_false] at he
      simp only [T, mul_add_div hi, mul_add_mod hi]
      rcases he with rfl | rfl | rfl
      · obtain ⟨rfl, rfl⟩ := (mul_add_inj (i := 0) (by omega) hi).1 (start.inj hs)
        simp [ha]
      · obtain ⟨rfl, rfl⟩ := (mul_add_inj (i := 1) (by omega) hi).1 (start.inj hs)
        simp [ha]
      · cases hs
  · rintro ⟨t, x⟩ hq e he F hs
    have := (hlt _ hq).1
    cases t with
    | letter G k =>
      obtain rfl := mem_singleton.1 he
      cases hs
    | start G =>
      simp only [read_start] at this
      simp only [B, mem_cons, not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · cases hs; omega
      · cases hs; omega
      · cases hs

end TopComb.LowerEnvelopes
