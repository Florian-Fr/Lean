module

public import TopComb.LowerEnvelopes.FanSegments

/-!
# The composition of fan words for segments

If two fan words are realized by segments, then so is their composition.

Let `V` be realized by segments with the left ends `p_0 < p_1 < …` of the fans, and let `W` be
realized by fans with slopes `s_0 < s_1 < …` that increase at least by a factor which is large in
comparison with the numbers `p_j`. First the function `λ x` with a large number `λ` is added to the
segments for `W`. At the left end of a fan of `W` a copy of the segments for `V` is placed, with the
factor `δ` for the first and `δ ρ` for the second coordinate, where `ρ` is small. The segment `j` of
the fan is moved to the left end of the fan `j` of the copy. In the scale of the copy it is nearly
the segment on the line `y = (λ + s_j) (x - p_j)`. Let `θ > 0` be smaller than the differences of
the numbers `p_j`. At `x = λ θ / s_j` the `j`-th of these segments is the lowest one, and these
points are on the right of the copy.

Here `δ > 0` is a small number, and the conditions are checked for `δ → 0`.

## Main results

* `TopComb.LowerEnvelopes.IsRealizable.compose`: the composition.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.2.
-/

@[expose] public section

open List Filter Topology TopComb.DavenportSchinzel TopComb.DavenportSchinzel.FanToken

namespace TopComb.LowerEnvelopes

variable {f m M F G i j l : ℕ} {V W : List FanToken} {v : FanToken}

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

private theorem eventually_forall_lt {l : Filter ℝ} {n : ℕ} {P : ℕ → ℝ → Prop}
    (h : ∀ i < n, ∀ᶠ δ in l, P i δ) : ∀ᶠ δ in l, ∀ i < n, P i δ :=
  (eventually_all_finite (Set.finite_Iio n)).2 h

/-- The slopes and the scale of the copies in the composition. The numbers `p j` are the left ends
of the fans of the copy and `s F j` are the slopes. For a large number `c` the lines
`y = (c + s F j) (x - p j)` are lowest in decreasing order of `j` at the points `c θ / s F j`, which
are on the right of `U`. -/
private theorem exists_large {p : ℕ → ℝ} {s : ℕ → ℕ → ℝ} {θ D : ℝ} (hθ : 0 < θ)
    (h1 : ∀ k < M, ∀ j < k, θ < p k - p j) (h2 : ∀ j < M, ∀ k < M, p j - p k < D)
    (hs : ∀ F < f, ∀ j < M, 0 < s F j)
    (hs' : ∀ F < f, ∀ j < M, ∀ k < j, (1 + D / θ) * s F k ≤ s F j) (U : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ F < f, ∀ k < M, U < c * θ / s F k ∧ ∀ j < M, j ≠ k →
      (c + s F k) * (c * θ / s F k - p k) < (c + s F j) * (c * θ / s F k - p j) := by
  have key : ∀ᶠ c in atTop, ∀ F < f, ∀ k < M, U < c * θ / s F k ∧ ∀ j < M, j ≠ k →
      (c + s F k) * (c * θ / s F k - p k) < (c + s F j) * (c * θ / s F k - p j) := by
    refine eventually_forall_lt fun F hF => eventually_forall_lt fun k hk => ?_
    have hk0 := hs F hF k hk
    refine Eventually.and ?_ (eventually_forall_lt fun j hj => ?_)
    · filter_upwards [eventually_gt_atTop (U * s F k / θ)] with c hc
      rw [div_lt_iff₀ hθ] at hc
      rwa [lt_div_iff₀ hk0]
    · by_cases hjk : j = k
      · exact Eventually.of_forall fun _ h => absurd hjk h
      have hj0 := hs F hF j hj
      have h3 : 0 < θ * (s F j / s F k - 1) + p k - p j := by
        rcases lt_or_gt_of_ne hjk with h | h
        · have h4 : 0 < θ * (s F j / s F k) := by positivity
          linarith [h1 k hk j h]
        · have h4 : 1 + D / θ ≤ s F j / s F k := (le_div_iff₀ hk0).2 (hs' F hF j hj k h)
          have h5 : θ * (D / θ) ≤ θ * (s F j / s F k - 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hθ.le
          rw [mul_div_cancel₀ _ hθ.ne'] at h5
          linarith [h2 j hj k hk]
      filter_upwards [eventually_gt_atTop
        (-(s F k * p k - s F j * p j) / (θ * (s F j / s F k - 1) + p k - p j))] with c hc _
      rw [div_lt_iff₀ h3] at hc
      have h4 : (c + s F j) * (c * θ / s F k - p j) - (c + s F k) * (c * θ / s F k - p k) =
          c * (θ * (s F j / s F k - 1) + p k - p j) + (s F k * p k - s F j * p j) := by
        field_simp
        ring
      linarith
  obtain ⟨c, h3, h4⟩ := (key.and (eventually_gt_atTop 0)).exists
  exact ⟨c, h4, h3⟩

private theorem hits_shiftToken (hi : i < M) (hv : v.read.1 < M) :
    Hits (F * M + i, l) (shiftToken M G v) ↔ F = G ∧ Hits (i, l) v := by
  cases v with
  | start k => exact mul_add_inj hi hv
  | letter k n =>
    have h : F * M + i = G * M + k ↔ F = G ∧ i = k := mul_add_inj hi hv
    simp only [shiftToken, hits_letter, Prod.mk.injEq, h, and_assoc]

/-- **Composition for segments.** -/
theorem IsRealizable.compose (hM : 1 ≤ M) (hm : 1 ≤ m) (hV : IsFanWord M m V)
    (hW : IsFanWord f M W) (hV' : IsRealizable M m V) (hW' : IsRealizable f M W) :
    IsRealizable (f * M) (m + 1) (composeFans M m V W) := by
  intro r
  obtain ⟨A, K, rfl, hA⟩ := hV' r
  let p : ℕ → ℝ := fun i => (A (i, 0)).left
  let h : ℕ → ℝ := fun i => (A (i, 0)).height
  -- the differences of the left ends
  obtain ⟨θ, hθ1, hθ⟩ : ∃ θ : ℝ, (∀ k < M, ∀ j < k, θ < p k - p j) ∧ 0 < θ := by
    refine Eventually.exists (f := 𝓝[>] (0 : ℝ)) (Eventually.and ?_ self_mem_nhdsWithin)
    refine eventually_forall_lt fun k hk => eventually_forall_lt fun j hj => ?_
    exact eventually_lt_of_continuous (by fun_prop) (by fun_prop)
      (sub_pos.2 (hA.left_lt_left hV hm hj hk))
  obtain ⟨D, hD, hD0⟩ : ∃ D : ℝ, (∀ j < M, ∀ k < M, p j - p k < D) ∧ 0 < D :=
    ((eventually_forall_lt fun j _ => eventually_forall_lt fun k _ =>
      eventually_gt_atTop (p j - p k)).and (eventually_gt_atTop 0)).exists
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ i < M, ∀ l < m, (A (i, l)).right < U :=
    (eventually_forall_lt fun i _ => eventually_forall_lt fun l _ =>
      eventually_gt_atTop (A (i, l)).right).exists
  obtain ⟨S, L, rfl, hS⟩ := hW' (1 + D / θ)
  let a : ℕ → ℝ := fun F => (S (F, 0)).left
  let s : ℕ → ℕ → ℝ := fun F i => (S (F, i)).slope
  have hs0 : ∀ F < f, ∀ j < M, 0 < s F j := fun F hF j hj => hS.slope_pos (F, j) hF hj
  have hR : 1 < 1 + D / θ := by linarith [div_pos hD0 hθ]
  have hs1 : ∀ F < f, ∀ j < M, ∀ k < j, (1 + D / θ) * s F k ≤ s F j := fun F hF j hj k hk =>
    hS.mul_slope_le F k j hF hk hj
  have hs2 : ∀ F < f, ∀ j < M, ∀ k < j, s F k < s F j := fun F hF j hj k hk => by
    nlinarith [hs1 F hF j hj k hk, hs0 F hF k (hk.trans hj)]
  obtain ⟨c, hc, hc1⟩ := exists_large hθ hθ1 hD hs0 hs1 U
  choose! y hy using hA.exists_isFanWitness
  -- the factor for the second coordinate
  obtain ⟨ρ, hρ1, hρ2, hρ3, hρ⟩ : ∃ ρ : ℝ,
      (∀ F < f, ∀ k < M, ∀ j < M, j ≠ k → ρ * h k + (c + s F k) * (c * θ / s F k - p k) <
        ρ * h j + (c + s F j) * (c * θ / s F k - p j)) ∧
      (∀ q ∈ K, ∀ F < f, ∀ j < M, p j < q.2 →
        ρ * y q < ρ * h j + (c + s F j) * (q.2 - p j)) ∧
      (∀ F < f, ∀ i < M, ∀ l < m, r * (ρ * (A (i, l)).slope) ≤ c + s F i) ∧ 0 < ρ := by
    refine Eventually.exists (f := 𝓝[>] (0 : ℝ)) (Eventually.and ?_ (Eventually.and ?_
      (Eventually.and ?_ self_mem_nhdsWithin)))
    · refine eventually_forall_lt fun F hF => eventually_forall_lt fun k hk =>
        eventually_forall_lt fun j hj => ?_
      by_cases hjk : j = k
      · exact Eventually.of_forall fun _ h => absurd hjk h
      · refine (eventually_lt_of_continuous (by fun_prop) (by fun_prop) ?_).mono fun _ h _ => h
        simpa using (hc1 F hF k hk).2 j hj hjk
    · refine (eventually_all_finite (List.finite_toSet K)).2 fun q _ =>
        eventually_forall_lt fun F hF => eventually_forall_lt fun j hj => ?_
      by_cases hjq : p j < q.2
      · refine (eventually_lt_of_continuous (by fun_prop) (by fun_prop) ?_).mono fun _ h _ => h
        simpa using mul_pos (add_pos hc (hs0 F hF j hj)) (sub_pos.2 hjq)
      · exact Eventually.of_forall fun _ h => absurd h hjq
    · refine eventually_forall_lt fun F hF => eventually_forall_lt fun i hi =>
        eventually_forall_lt fun l hl => ?_
      refine (eventually_lt_of_continuous (by fun_prop) (by fun_prop) ?_).mono fun _ h => h.le
      simpa using add_pos hc (hs0 F hF i hi)
  -- the segments
  let b : ℕ → ℝ := fun F => (S (F, 0)).height + c * a F
  let T : ℝ → ℕ × ℕ → FanSegment := fun δ z =>
    if z.2 < m then
      ⟨a (z.1 / M) + δ * p (z.1 % M), a (z.1 / M) + δ * (A (z.1 % M, z.2)).right,
        ρ * (A (z.1 % M, z.2)).slope, b (z.1 / M) + δ * (ρ * h (z.1 % M))⟩
    else ⟨a (z.1 / M) + δ * p (z.1 % M), (S (z.1 / M, z.1 % M)).right,
        c + s (z.1 / M) (z.1 % M), b (z.1 / M) + δ * (ρ * h (z.1 % M))⟩
  have hT1 : ∀ δ F i l, i < M → l < m → T δ (F * M + i, l) = ⟨a F + δ * p i,
      a F + δ * (A (i, l)).right, ρ * (A (i, l)).slope, b F + δ * (ρ * h i)⟩ := by
    intro δ F i l hi hl
    simp only [T, mul_add_div hi, mul_add_mod hi, hl, ite_true]
  have hT2 : ∀ δ F i, i < M → T δ (F * M + i, m) = ⟨a F + δ * p i, (S (F, i)).right,
      c + s F i, b F + δ * (ρ * h i)⟩ := by
    intro δ F i hi
    simp only [T, mul_add_div hi, mul_add_mod hi, lt_irrefl, ite_false]
  let B : FanToken × ℝ → List (FanToken × ℝ) := fun q => q.1.rec
    (fun F => (K.map fun e => (shiftToken M F e.1, e.2)) ++
      (range M).reverse.map fun j => (letter (F * M + j) m, c * θ / s F j))
    (fun F j => [(letter (F * M + j) m, 0)])
  have hB : L.flatMap (fun q => (B q).map Prod.fst) =
      composeFans M m (K.map Prod.fst) (L.map Prod.fst) := by
    rw [composeFans, flatMap_map]
    refine flatMap_congr fun q _ => ?_
    obtain ⟨t, x⟩ := q
    cases t with
    | start F => simp [B, composeStep, Function.comp_def]
    | letter F j => rfl
  have hltL : ∀ q ∈ L, q.1.read.1 < f ∧ q.1.read.2 < M := fun q hq =>
    hW.read_lt hM (mem_map_of_mem hq)
  have hltK : ∀ q ∈ K, q.1.read.1 < M ∧ q.1.read.2 < m := fun q hq =>
    hV.read_lt hm (mem_map_of_mem hq)
  have hKU : ∀ q ∈ K, q.2 < U := fun q hq =>
    ((hy q hq _ (hltK q hq).1 (hltK q hq).2).1 (hits_read _)).2.1.trans_lt
      (hU _ (hltK q hq).1 _ (hltK q hq).2)
  have hcases : ∀ X l, X < f * M → l < m + 1 → ∃ F i, F < f ∧ i < M ∧ X = F * M + i ∧
      (l < m ∨ m = l) := fun X l hX hl => by
    obtain ⟨F, i, hF, hi, rfl⟩ := exists_eq_mul_add hX
    exact ⟨F, i, hF, hi, rfl, by omega⟩
  rw [← hB]
  refine exists_isFanRealization_of_eventually hS.pairwise T B ?_ ?_ ?_ ?_ ?_ ?_
  · -- the order of the points
    rintro ⟨t, x⟩ hq
    cases t with
    | letter F j => exact pairwise_singleton _ _
    | start F =>
      have hF : F < f := (hltL _ hq).1
      refine pairwise_append.2 ⟨pairwise_map.2 hA.pairwise, pairwise_map.2 (pairwise_reverse.2
        (pairwise_lt_range.imp_of_mem fun {i j} _ hj hij => ?_)), fun d hd e he => ?_⟩
      · exact div_lt_div_of_pos_left (mul_pos hc hθ) (hs0 F hF i (hij.trans (mem_range.1 hj)))
          (hs2 F hF j (mem_range.1 hj) i hij)
      · obtain ⟨q, hq, rfl⟩ := mem_map.1 hd
        obtain ⟨j, hj, rfl⟩ := mem_map.1 he
        exact (hKU q hq).trans (hc1 F hF j (mem_range.1 (mem_reverse.1 hj))).1
  · -- the segments
    intro X l hX hl
    obtain ⟨F, i, hF, hi, rfl, hl | rfl⟩ := hcases X l hX hl
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ : 0 < δ := hδ
      rw [hT1 _ _ _ _ hi hl]
      have h3 := hA.left_lt_right (i, l) hi hl
      rw [hA.left_eq_left hV hi hl] at h3
      exact ⟨(add_lt_add_iff_left _).2 (mul_lt_mul_of_pos_left h3 hδ),
        mul_pos hρ (hA.slope_pos (i, l) hi hl)⟩
    · simp only [hT2 _ _ _ hi]
      refine Eventually.and ?_ (Eventually.of_forall fun _ => add_pos hc (hs0 F hF i hi))
      refine eventually_lt_of_continuous (by fun_prop) (by fun_prop) ?_
      rw [zero_mul, add_zero]
      exact (hS.left_eq_left hW hF hi).symm.trans_lt (hS.left_lt_right (F, i) hF hi)
  · -- the slopes
    intro X i j hX hij hj
    obtain ⟨F, k, hF, hk, rfl, hj | rfl⟩ := hcases X j hX hj
    · refine Eventually.of_forall fun δ => ?_
      rw [hT1 _ _ _ _ hk hj, hT1 _ _ _ _ hk (hij.trans hj)]
      have h3 := mul_le_mul_of_nonneg_left (hA.mul_slope_le k i j hk hij hj) hρ.le
      simp only
      linarith
    · refine Eventually.of_forall fun δ => ?_
      rw [hT2 _ _ _ hk, hT1 _ _ _ _ hk hij]
      exact hρ3 F hF k hk i hij
  · -- the points
    rintro ⟨t, x⟩ hq e he
    obtain ⟨y₀, hy₀⟩ := hS.exists_isFanWitness _ hq
    -- the segments of the fans of `W`, and the copies at other fans
    have hcont : ∀ (w' : ℝ) F i, i < M →
        Continuous fun δ => (T δ (F * M + i, m)).eval (x + δ * w') := by
      intro w' F i hi
      simp only [hT2 _ _ _ hi, FanSegment.eval]
      fun_prop
    have heval : ∀ F i, F < f → i < M →
        (T 0 (F * M + i, m)).eval x = (S (F, i)).eval x + c * x := by
      intro F i hF hi
      simp only [hT2 _ _ _ hi, FanSegment.eval, hS.left_eq_left hW hF hi,
        hS.height_eq_height hW hF hi, a, b, s]
      ring
    have other₂ : ∀ (w' : ℝ) (y' : ℝ → ℝ), Continuous y' → y' 0 = y₀ + c * x → ∀ F i, F < f →
        i < M → ¬ Hits (F, i) t → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          (T δ (F * M + i, m)).left ≤ x + δ * w' → x + δ * w' ≤ (T δ (F * M + i, m)).right →
            y' δ < (T δ (F * M + i, m)).eval (x + δ * w') := by
      intro w' y' hy' hy0 F i hF hi hh
      refine eventually_lt_eval (T := fun δ => T δ (F * M + i, m)) (x := fun δ => x + δ * w')
        (by simp only [hT2 _ _ _ hi]; fun_prop) (by simp only [hT2 _ _ _ hi]; fun_prop)
        (by simp only [hT2 _ _ _ hi]; fun_prop) (by simp only [hT2 _ _ _ hi]; fun_prop)
        (by fun_prop) hy' ?_
      simp only [zero_mul, add_zero, heval F i hF hi, hy0]
      simp only [hT2 _ _ _ hi, zero_mul, add_zero]
      intro h3 h4
      exact (add_lt_add_iff_right _).2
        ((hy₀ (F, i) hF hi).2 hh ((hS.left_eq_left hW hF hi).trans_le h3) h4)
    have other₁ : ∀ (w' : ℝ) (y' : ℝ → ℝ) F i l, i < M → l < m → a F ≠ x →
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), (T δ (F * M + i, l)).left ≤ x + δ * w' →
          x + δ * w' ≤ (T δ (F * M + i, l)).right →
            y' δ < (T δ (F * M + i, l)).eval (x + δ * w') := by
      intro w' y' F i l hi hl hne
      simp only [hT1 _ _ _ _ hi hl]
      rcases lt_or_gt_of_ne hne with h3 | h3
      · exact (eventually_lt_of_continuous (g := fun δ => a F + δ * (A (i, l)).right)
          (h := fun δ => x + δ * w') (by fun_prop) (by fun_prop) (by simpa using h3)).mono
          fun _ h _ h' => absurd h' (not_le.2 h)
      · exact (eventually_lt_of_continuous (g := fun δ => x + δ * w')
          (h := fun δ => a F + δ * p i) (by fun_prop) (by fun_prop) (by simpa using h3)).mono
          fun _ h h' => absurd h' (not_le.2 h)
    cases t with
    | letter G k =>
      obtain rfl := mem_singleton.1 he
      obtain ⟨hG, hk⟩ := hltL _ hq
      simp only [read_letter] at hG hk
      have h1 := (hy₀ (G, k) hG hk).1 rfl
      refine ⟨fun δ => (T δ (G * M + k, m)).eval (x + δ * 0), fun X l hX hl => ?_⟩
      obtain ⟨F, i, hF, hi, rfl, hl | rfl⟩ := hcases X l hX hl
      · refine (other₁ 0 (fun δ => (T δ (G * M + k, m)).eval (x + δ * 0)) F i l hi hl
          (hS.ne_left hW hM hq hF (by simp)).symm).mono fun δ h3 =>
            ⟨fun h => absurd (congrArg Prod.snd h) hl.ne, fun _ => h3⟩
      by_cases hh : F = G ∧ i = k
      · obtain ⟨rfl, rfl⟩ := hh
        have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), a F + δ * p i < x := by
          refine eventually_lt_of_continuous (by fun_prop) (by fun_prop) ?_
          rw [zero_mul, add_zero]
          exact lt_of_le_of_ne ((hS.left_eq_left hW hF hi).symm.trans_le h1.1)
            (hS.ne_left hW hM hq hF (by simp)).symm
        refine h2.mono fun δ h2 => ⟨fun _ => ?_, fun h => absurd rfl h⟩
        refine ⟨?_, ?_, rfl⟩
        · rw [hT2 _ _ _ hi, mul_zero, add_zero]
          exact h2.le
        · rw [hT2 _ _ _ hi, mul_zero, add_zero]
          exact h1.2.1
      · have h2 : ¬ Hits (F, i) (letter G k) := fun h => hh (Prod.ext_iff.1 h)
        refine (other₂ 0 _ (hcont 0 G k hk) ?_ F i hF hi h2).mono fun δ h3 =>
          ⟨fun h => absurd ((mul_add_inj hi hk).1 (congrArg Prod.fst h)) hh, fun _ => h3⟩
        rw [zero_mul, add_zero, heval G k hG hk, h1.2.2]
    | start G =>
      have hG : G < f := (hltL _ hq).1
      have ha : a G = x := hS.left_eq _ hq G 0 hM rfl
      have hb : b G = y₀ + c * x := by
        have h3 := ((hy₀ (G, 0) hG hM).1 rfl).2.2
        simp only [FanSegment.eval] at h3
        simp only [b, ha]
        rw [← h3, show (S (G, 0)).left = x from ha]
        ring
      have hright : ∀ (w' : ℝ) i, i < M → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          x + δ * w' < (S (G, i)).right := by
        intro w' i hi
        refine eventually_lt_of_continuous (by fun_prop) (by fun_prop) ?_
        rw [zero_mul, add_zero, ← ha]
        exact (hS.left_eq_left hW hG hi).symm.trans_lt (hS.left_lt_right (G, i) hG hi)
      have hneG : ∀ F < f, F ≠ G → a F ≠ x := fun F hF hFG h3 =>
        hFG (hS.left_injective hW hM hF hG (h3.trans ha.symm))
      -- the values in the scale of the copy
      have eval₁ : ∀ δ w' i l, i < M → l < m → (T δ (G * M + i, l)).eval (x + δ * w') =
          b G + δ * (ρ * (A (i, l)).eval w') := by
        intro δ w' i l hi hl
        simp only [hT1 _ _ _ _ hi hl, FanSegment.eval, ha, hA.left_eq_left hV hi hl,
          hA.height_eq_height hV hi hl, p, h]
        ring
      have eval₂ : ∀ δ w' i, i < M → (T δ (G * M + i, m)).eval (x + δ * w') =
          b G + δ * (ρ * h i + (c + s G i) * (w' - p i)) := by
        intro δ w' i hi
        simp only [hT2 _ _ _ hi, FanSegment.eval, ha]
        ring
      -- it suffices to consider the segments of the fan and its copy
      have key : ∀ (e : FanToken × ℝ) (d : ℝ),
          (∀ F i l, i < M → F ≠ G → ¬ Hits (F * M + i, l) e.1) →
          (∀ i l, i < M → l < m →
            (Hits (G * M + i, l) e.1 → p i ≤ e.2 ∧ e.2 ≤ (A (i, l)).right ∧
              ρ * (A (i, l)).eval e.2 = d) ∧
            (¬ Hits (G * M + i, l) e.1 → p i ≤ e.2 → e.2 ≤ (A (i, l)).right →
              d < ρ * (A (i, l)).eval e.2)) →
          (∀ i, i < M →
            (Hits (G * M + i, m) e.1 → p i ≤ e.2 ∧
              ρ * h i + (c + s G i) * (e.2 - p i) = d) ∧
            (¬ Hits (G * M + i, m) e.1 → p i ≤ e.2 →
              d < ρ * h i + (c + s G i) * (e.2 - p i))) →
          ∃ y' : ℝ → ℝ, ∀ X l, X < f * M → l < m + 1 → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
            (Hits (X, l) e.1 → (T δ (X, l)).left ≤ x + δ * e.2 ∧
              x + δ * e.2 ≤ (T δ (X, l)).right ∧ (T δ (X, l)).eval (x + δ * e.2) = y' δ) ∧
            (¬ Hits (X, l) e.1 → (T δ (X, l)).left ≤ x + δ * e.2 →
              x + δ * e.2 ≤ (T δ (X, l)).right → y' δ < (T δ (X, l)).eval (x + δ * e.2)) := by
        intro e d h1 h2 h3
        refine ⟨fun δ => b G + δ * d, fun X l hX hl => ?_⟩
        obtain ⟨F, i, hF, hi, rfl, hl | rfl⟩ := hcases X l hX hl
        · by_cases hFG : F = G
          · subst hFG
            filter_upwards [self_mem_nhdsWithin] with δ hδ
            have hδ : 0 < δ := hδ
            rw [eval₁ δ e.2 i l hi hl, hT1 _ _ _ _ hi hl]
            simp only [ha, add_le_add_iff_left, add_lt_add_iff_left, mul_le_mul_iff_right₀ hδ,
              mul_lt_mul_iff_right₀ hδ, add_right_inj, mul_right_inj' hδ.ne']
            exact h2 i l hi hl
          · exact (other₁ e.2 (fun δ => b G + δ * d) F i l hi hl (hneG F hF hFG)).mono
              fun δ h4 => ⟨fun h => absurd h (h1 F i l hi hFG), fun _ => h4⟩
        · by_cases hFG : F = G
          · subst hFG
            filter_upwards [self_mem_nhdsWithin, hright e.2 i hi] with δ hδ h4
            have hδ : 0 < δ := hδ
            rw [eval₂ δ e.2 i hi, hT2 _ _ _ hi]
            simp only [ha, add_le_add_iff_left, add_lt_add_iff_left, mul_le_mul_iff_right₀ hδ,
              mul_lt_mul_iff_right₀ hδ, add_right_inj, mul_right_inj' hδ.ne']
            exact ⟨fun h => ⟨((h3 i hi).1 h).1, h4.le, ((h3 i hi).1 h).2⟩,
              fun h h5 _ => (h3 i hi).2 h h5⟩
          · exact (other₂ e.2 (fun δ => b G + δ * d) (by fun_prop) (by simp [hb]) F i hF hi
              hFG).mono fun δ h4 => ⟨fun h => absurd h (h1 F i _ hi hFG), fun _ => h4⟩
      rcases mem_append.1 he with he | he
      · -- the points of the copy
        obtain ⟨q, hqK, rfl⟩ := mem_map.1 he
        have hv := (hltK q hqK).1
        refine key _ (ρ * y q) (fun F i l hi hFG h => hFG ((hits_shiftToken hi hv).1 h).1)
          (fun i l hi hl => ?_) (fun i hi => ?_)
        · have h3 := hy q hqK (i, l) hi hl
          rw [hA.left_eq_left hV hi hl] at h3
          rw [hits_shiftToken hi hv]
          simp only [true_and, mul_lt_mul_iff_right₀ hρ, mul_right_inj' hρ.ne']
          exact h3
        · rw [hits_shiftToken hi hv]
          simp only [true_and]
          by_cases h3 : q.1 = start i
          · have h4 : p i = q.2 := hA.left_eq q hqK i 0 hm h3
            have h5 := ((hy q hqK (i, 0) hi hm).1 (by rw [h3]; rfl)).2.2
            have h6 : h i = y q := by
              rw [← h5, ← h4]
              simp [FanSegment.eval, p, h]
            refine ⟨fun _ => ⟨h4.le, by rw [h4, h6]; ring⟩, fun h7 => absurd ?_ h7⟩
            rw [h3]
            rfl
          · refine ⟨fun h4 => ?_, fun _ h4 => hρ2 q hqK G hG i hi
              (lt_of_le_of_ne h4 (hA.ne_left hV hm hqK hi h3).symm)⟩
            obtain ⟨v, u⟩ := q
            cases v with
            | start j => exact absurd (congrArg start (Eq.symm h4)) h3
            | letter j n =>
              have h5 := (hltK _ hqK).2
              have h6 : m = n := congrArg Prod.snd h4
              simp only [read_letter] at h5
              omega
      · -- the points on the right of the copy
        obtain ⟨k, hk, rfl⟩ := mem_map.1 he
        have hk : k < M := mem_range.1 (mem_reverse.1 hk)
        have h3 : U < c * θ / s G k := (hc1 G hG k hk).1
        refine key _ (ρ * h k + (c + s G k) * (c * θ / s G k - p k)) (fun F i l hi hFG h =>
          hFG ((mul_add_inj hi hk).1 (congrArg Prod.fst h)).1) (fun i l hi hl =>
            ⟨fun h => absurd (congrArg Prod.snd h) hl.ne, fun _ _ h =>
              absurd (h.trans_lt (hU i hi l hl)) h3.not_gt⟩)
          (fun i hi => ⟨fun h => ?_, fun h _ => ?_⟩)
        · obtain rfl : i = k := ((mul_add_inj hi hk).1 (congrArg Prod.fst h)).2
          exact ⟨((hA.left_lt_right (i, 0) hi hm).trans ((hU i hi 0 hm).trans h3)).le, rfl⟩
        · exact hρ1 G hG k hk i hi fun h4 => h (by rw [h4]; rfl)
  · -- the left ends
    rintro ⟨t, x⟩ hq e he X l hX hl h3 δ
    cases t with
    | letter G k =>
      obtain rfl := mem_singleton.1 he
      cases h3
    | start G =>
      have ha : a G = x := hS.left_eq _ hq G 0 hM rfl
      rcases mem_append.1 he with he | he
      · obtain ⟨⟨v, u⟩, hqK, rfl⟩ := mem_map.1 he
        cases v with
        | letter j n => cases h3
        | start j =>
          have hj : j < M := (hltK _ hqK).1
          obtain rfl : G * M + j = X := start.inj h3
          have h4 : p j = u := hA.left_eq _ hqK j 0 hm rfl
          rcases (Nat.lt_succ_iff_lt_or_eq.1 hl) with hl | rfl
          · rw [hT1 _ _ _ _ hj hl]
            simp only [ha, h4]
          · rw [hT2 _ _ _ hj]
            simp only [ha, h4]
      · obtain ⟨k, -, rfl⟩ := mem_map.1 he
        cases h3
  · rintro ⟨t, x⟩ hq e he F h3
    cases t with
    | letter G k =>
      obtain rfl := mem_singleton.1 he
      cases h3
    | start G =>
      have hG : G < f := (hltL _ hq).1
      rcases mem_append.1 he with he | he
      · obtain ⟨⟨v, u⟩, hqK, rfl⟩ := mem_map.1 he
        cases v with
        | letter j n => cases h3
        | start j =>
          have hj : j < M := (hltK _ hqK).1
          obtain rfl : G * M + j = F := start.inj h3
          calc G * M + j < G * M + M := by omega
            _ = (G + 1) * M := (Nat.succ_mul _ _).symm
            _ ≤ f * M := Nat.mul_le_mul_right _ hG
      · obtain ⟨k, -, rfl⟩ := mem_map.1 he
        cases h3

end TopComb.LowerEnvelopes
