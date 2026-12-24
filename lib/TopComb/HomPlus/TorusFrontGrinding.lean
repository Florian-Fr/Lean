module

public import TopComb.HomPlus.TorusFrontCollapse

/-!
# Flips of extreme corners

Let `S` be a torus front with `m, n ≥ 1` northbound and eastbound edges.

* `mem_seExtreme_flipAt_iff`, `mem_nwExtreme_iff_flipAt`: an extreme corner of a front is extreme
  after its elementary flip, on the opposite side, if and only if the width of the front is at most
  `√2`.
* `add_one_notMem_nwExtreme`, `add_one_notMem_seExtreme`: the flips of the extreme corners on one
  side do not interfere with each other. `not_adjacent_extreme`: for fronts of width greater than
  `√2` the flips of extreme corners on different sides do not interfere either.
  `exists_adjacent_extreme`: a front with `m = 2` and `n = 1` of width `2 √2 / 3` has neighbouring
  extreme corners on different sides.
* `exists_flip_extreme`: for fronts of width greater than `√2`, a flip of extreme corners does not
  increase the width, the flip of all extreme corners on one side decreases it, and all horizontal
  legs still have length at least `g` if this holds for `S` and `m g < m + n`.
* `hasLegs_of_isThinFront`: the horizontal legs of a thin front have length at least `g` if
  `m g < m + n`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsections 20.4.3 and 20.4.4,
  pp. 363–364.
-/

@[expose] public section

open Finset

namespace TopComb.TorusFront

variable {m n g : ℕ} [NeZero (m + n)] {S : Finset (ZMod (m + n))} {b : ℤ → ℤ}

/-! ### Extreme corners after a flip -/

omit [NeZero (m + n)] in
theorem level_sub_ite (b : ℤ → ℤ) (p : ℤ → Prop) [DecidablePred p] (i : ℤ) :
    level m n (fun i => b i - if p i then 1 else 0) i =
      level m n b i - if p i then ((m + n : ℕ) : ℤ) else 0 := by
  rw [level, level]
  split_ifs <;> ring

theorem IsHeight.level_le_top (h : IsHeight S b) (hS : #S = m) (i : ℤ) :
    level m n b i ≤ top m n b := TorusFront.level_le_top (h.add_period' hS) i

theorem IsHeight.bot_le_level (h : IsHeight S b) (hS : #S = m) (i : ℤ) :
    bot m n b ≤ level m n b i := TorusFront.bot_le_level (h.add_period' hS) i

/-- The elementary flip of a northwestern sharp corner in terms of height functions. -/
theorem IsHeight.flipAt_singleton (h : IsHeight S b) (hS : #S = m) {z : ZMod (m + n)}
    (hz : IsNW S z) : IsHeight (flipAt S {z})
      (fun i => b i - if (i : ZMod (m + n)) = z then 1 else 0) ∧ #(flipAt S {z}) = m := by
  let F : Flip m n := ⟨S, hS, {z}, by simpa using hz⟩
  have hF : F.IsLift (fun i => b i - if (i : ZMod (m + n)) ∈ F.corners then 1 else 0) b :=
    ⟨h, fun _ => rfl⟩
  refine ⟨?_, Flip.card_of_mem_members (F := F) (Flip.mem_members.2 ⟨{z}, subset_rfl, rfl⟩)⟩
  simpa [F] using hF.isHeight_flipAt subset_rfl

/-- **A northwestern extreme corner is a southeastern extreme corner after its elementary flip if
and only if the width is at most `√2`.** -/
theorem mem_seExtreme_flipAt_iff (hm : 0 < m) (hn : 0 < n) (hS : #S = m) {z : ZMod (m + n)}
    (hz : z ∈ nwExtreme S) : z ∈ seExtreme (flipAt S {z}) ↔ frontWidth S ≤ √2 := by
  have h := isHeight_height S
  obtain ⟨h', hS'⟩ := h.flipAt_singleton hS (isNW_of_mem_nwExtreme hm hn hS hz)
  obtain ⟨i, rfl⟩ := exists_int z
  rw [h.mem_nwExtreme hS] at hz
  rw [h'.mem_seExtreme hS', frontWidth_le_sqrt_two_iff_top h]
  have hi := level_sub_ite (m := m) (n := n) (height S)
    (fun j => (j : ZMod (m + n)) = (i : ZMod (m + n))) i
  rw [ite_eq_left rfl] at hi
  constructor
  · intro h₁
    obtain ⟨j, hj⟩ := exists_level_eq_bot m n (height S)
    have h₂ := h'.bot_le_level hS' j
    rw [← h₁, hi, level_sub_ite] at h₂
    split_ifs at h₂ <;> omega
  · intro h₁
    refine le_antisymm ?_ (h'.bot_le_level hS' i)
    obtain ⟨j, hj⟩ := exists_level_eq_bot m n
      (fun j => height S j - if (j : ZMod (m + n)) = (i : ZMod (m + n)) then 1 else 0)
    rw [← hj, hi, level_sub_ite]
    have h₂ := bot_le_level (h.add_period' hS) j
    split_ifs with h₃
    · have := eq_of_intCast_eq (N := m + n) (fun i => level_add_period (h.add_period' hS i)) h₃
      omega
    · omega

/-- **A southeastern extreme corner arises from a northwestern extreme corner by an elementary flip
if and only if the width is at most `√2`.** Here the front with the southeastern corner is
`flipAt S {z}`. -/
theorem mem_nwExtreme_iff_flipAt (hS : #S = m) {z : ZMod (m + n)} (hzS : IsNW S z)
    (hz : z ∈ seExtreme (flipAt S {z})) : z ∈ nwExtreme S ↔ frontWidth (flipAt S {z}) ≤ √2 := by
  have h := isHeight_height S
  obtain ⟨h', hS'⟩ := h.flipAt_singleton hS hzS
  obtain ⟨i, rfl⟩ := exists_int z
  rw [h'.mem_seExtreme hS'] at hz
  rw [h.mem_nwExtreme hS, frontWidth_le_sqrt_two_iff_top h']
  have hi := level_sub_ite (m := m) (n := n) (height S)
    (fun j => (j : ZMod (m + n)) = (i : ZMod (m + n))) i
  rw [ite_eq_left rfl] at hi
  constructor
  · intro h₁
    obtain ⟨j, hj⟩ := exists_level_eq_top m n
      (fun j => height S j - if (j : ZMod (m + n)) = (i : ZMod (m + n)) then 1 else 0)
    rw [← hj, ← hz, hi, level_sub_ite]
    have h₂ := level_le_top (h.add_period' hS) j
    split_ifs <;> omega
  · intro h₁
    refine le_antisymm (level_le_top (h.add_period' hS) i) ?_
    obtain ⟨j, hj⟩ := exists_level_eq_top m n (height S)
    have h₂ := h'.level_le_top hS' j
    rw [level_sub_ite] at h₂
    split_ifs at h₂ with h₃
    · have := eq_of_intCast_eq (N := m + n) (fun i => level_add_period (h.add_period' hS i)) h₃
      omega
    · omega

/-! ### Extreme corners do not interfere -/

theorem add_one_notMem_nwExtreme (hm : 0 < m) (hn : 0 < n) (hS : #S = m) {z : ZMod (m + n)}
    (hz : z ∈ nwExtreme S) : z + 1 ∉ nwExtreme S := fun h =>
  (isNW_of_mem_nwExtreme hm hn hS hz).2 (by simpa using (isNW_of_mem_nwExtreme hm hn hS h).1)

theorem add_one_notMem_seExtreme (hm : 0 < m) (hn : 0 < n) (hS : #S = m) {z : ZMod (m + n)}
    (hz : z ∈ seExtreme S) : z + 1 ∉ seExtreme S := fun h =>
  (isSE_of_mem_seExtreme hm hn hS h).1 (by simpa using (isSE_of_mem_seExtreme hm hn hS hz).2)

/-- **In a front of width greater than `√2` no extreme corners are neighbours.** -/
theorem not_adjacent_extreme (hS : #S = m) (hw : √2 < frontWidth S) {z : ZMod (m + n)} :
    ¬ (z ∈ nwExtreme S ∧ z + 1 ∈ seExtreme S) ∧ ¬ (z ∈ seExtreme S ∧ z + 1 ∈ nwExtreme S) := by
  have h := isHeight_height S
  obtain ⟨i, rfl⟩ := exists_int z
  have hi : ((i : ZMod (m + n)) + 1) = ((i + 1 : ℤ) : ZMod (m + n)) := by push_cast; rfl
  rw [hi, h.mem_nwExtreme hS, h.mem_seExtreme hS, h.mem_nwExtreme hS, h.mem_seExtreme hS]
  have hw' := (frontWidth_le_sqrt_two_iff_top h).not.1 (not_le.2 hw)
  have := h.level_succ i
  constructor <;> rintro ⟨h₁, h₂⟩ <;> split_ifs at this <;> omega

/-! ### Flips of extreme corners of wide fronts -/

/-- **Flips of extreme corners of a front of width greater than `√2`.** Let `K` be a set of
northwestern extreme corners and let `J` be a set of southeastern extreme corners. The elementary
flips of these corners lead to a front `S'` whose width is not greater than the width of `S`. The
width of `S'` is smaller if `K` or `J` consists of all extreme corners on the respective side. If
the horizontal legs of `S` have length at least `g`, so do the horizontal legs of `S'`. -/
theorem exists_flip_extreme (hm : 0 < m) (hn : 0 < n) (hS : #S = m) (hw : √2 < frontWidth S)
    (h : IsHeight S b) {K J : Finset (ZMod (m + n))} (hK : K ⊆ nwExtreme S)
    (hJ : J ⊆ seExtreme S) : ∃ S' : Finset (ZMod (m + n)), #S' = m ∧
      IsHeight S' (fun i => b i + ((if (i : ZMod (m + n)) ∈ J then 1 else 0) -
        if (i : ZMod (m + n)) ∈ K then 1 else 0)) ∧
      frontWidth S' ≤ frontWidth S ∧
      (K = nwExtreme S ∨ J = seExtreme S → frontWidth S' < frontWidth S) ∧
      (m * g < m + n → HasLegs g S → HasLegs g S') := by
  have hw' := (frontWidth_le_sqrt_two_iff_top h).not.1 (not_le.2 hw)
  have hb := h.add_period' hS
  have hK' : ∀ i : ℤ, (i : ZMod (m + n)) ∈ K → level m n b i = top m n b := fun i hi =>
    (h.mem_nwExtreme hS i).1 (hK hi)
  have hJ' : ∀ i : ℤ, (i : ZMod (m + n)) ∈ J → level m n b i = bot m n b := fun i hi =>
    (h.mem_seExtreme hS i).1 (hJ hi)
  let c : ℤ → ℤ := fun i => b i + ((if (i : ZMod (m + n)) ∈ J then 1 else 0) -
    if (i : ZMod (m + n)) ∈ K then 1 else 0)
  have hc : ∀ i, c i = b i + ((if (i : ZMod (m + n)) ∈ J then 1 else 0) -
    if (i : ZMod (m + n)) ∈ K then 1 else 0) := fun _ => rfl
  have hp : ∀ i, c (i + (m + n : ℕ)) = c i + m := fun i => by
    rw [hc, hc, hb, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
    ring
  have hstep : ∀ i, c i ≤ c (i + 1) ∧ c (i + 1) ≤ c i + 1 := fun i => by
    have h₁ := h.level_succ i
    have h₂ := h i
    have h₃ := hK' i
    have h₄ := hJ' i
    have h₅ := hK' (i + 1)
    have h₆ := hJ' (i + 1)
    have h₇ := level_le_top hb i
    have h₈ := level_le_top hb (i + 1)
    have h₉ := bot_le_level hb i
    have h₀ := bot_le_level hb (i + 1)
    rw [hc, hc]
    split_ifs at h₁ h₂ ⊢ <;> simp_all <;> omega
  obtain ⟨S', hS', hcard⟩ := exists_isHeight_of_steps hp (fun i => (hstep i).1) fun i => (hstep i).2
  have hlevel : ∀ i, level m n c i = level m n b i +
      ((if (i : ZMod (m + n)) ∈ J then ((m + n : ℕ) : ℤ) else 0) -
        if (i : ZMod (m + n)) ∈ K then ((m + n : ℕ) : ℤ) else 0) := fun i => by
    rw [level, level, hc]
    split_ifs <;> ring
  have htop : top m n c ≤ top m n b ∧ (K = nwExtreme S → top m n c < top m n b) := by
    obtain ⟨i, hi⟩ := exists_level_eq_top m n c
    rw [← hi, hlevel]
    have h₁ := level_le_top hb i
    have h₂ := hJ' i
    refine ⟨by
      split_ifs with h₃ h₄ h₄
      · omega
      · have := h₂ h₃
        omega
      · omega
      · omega, ?_⟩
    rintro rfl
    have h₄ := h.mem_nwExtreme hS i
    split_ifs with h₃ h₅ h₅
    · have := h₂ h₃
      have := h₄.1 h₅
      omega
    · have := h₂ h₃
      omega
    · omega
    · have := h₄.not.1 h₅
      omega
  have hbot : bot m n b ≤ bot m n c ∧ (J = seExtreme S → bot m n b < bot m n c) := by
    obtain ⟨i, hi⟩ := exists_level_eq_bot m n c
    rw [← hi, hlevel]
    have h₁ := bot_le_level hb i
    have h₂ := hK' i
    refine ⟨by
      split_ifs with h₃ h₄ h₄
      · omega
      · omega
      · have := h₂ h₄
        omega
      · omega, ?_⟩
    rintro rfl
    have h₄ := h.mem_seExtreme hS i
    split_ifs with h₃ h₅ h₅
    · have := h₂ h₅
      have := h₄.1 h₃
      omega
    · omega
    · have := h₂ h₅
      omega
    · have := h₄.not.1 h₃
      omega
  have hpos : (0 : ℝ) < (m + n : ℕ) := cast_add_pos
  refine ⟨S', hcard, hS', ?_, fun hKJ => ?_, fun hg hlegs => ?_⟩
  · rw [frontWidth_eq hS', frontWidth_eq h]
    gcongr
    exacts [htop.1, hbot.1]
  · rw [frontWidth_eq hS', frontWidth_eq h]
    have : top m n c - bot m n c < top m n b - bot m n b := by
      have := htop.1
      have := hbot.1
      rcases hKJ with h' | h'
      · have := htop.2 h'
        omega
      · have := hbot.2 h'
        omega
    gcongr
  · refine hS'.hasLegs_iff.2 fun i => ?_
    have h₁ := h.hasLegs_iff.1 hlegs i
    have h₂ := h.mono (show i ≤ i + g by omega)
    have h₃ := hK' i
    have h₄ := hJ' (i + g)
    have h₅ := level_le_top hb (i + g)
    have h₆ := bot_le_level hb i
    have h₇ : level m n b (i + g) =
        level m n b i + (m + n : ℕ) * (b (i + g) - b i) - (m * g : ℕ) := by
      rw [level, level]
      push_cast
      ring
    have hg' : ((m * g : ℕ) : ℤ) < (m + n : ℕ) := by exact_mod_cast hg
    change c (i + g) ≤ c i + 1
    rw [hc, hc]
    obtain h₈ | h₈ : b (i + g) - b i = 0 ∨ b (i + g) - b i = 1 := by omega
    · rw [h₈, mul_zero, add_zero] at h₇
      by_cases h₉ : (i : ZMod (m + n)) ∈ K
      · by_cases h₀ : ((i + g : ℤ) : ZMod (m + n)) ∈ J
        · have := h₃ h₉
          have := h₄ h₀
          omega
        · rw [ite_eq_right h₀]
          split_ifs <;> omega
      · rw [ite_eq_right h₉]
        split_ifs <;> omega
    · rw [h₈, mul_one] at h₇
      have h₉ : (i : ZMod (m + n)) ∉ K := fun h' => by
        have := h₃ h'
        omega
      have h₀ : ((i + g : ℤ) : ZMod (m + n)) ∉ J := fun h' => by
        have := h₄ h'
        omega
      rw [ite_eq_right h₉, ite_eq_right h₀]
      split_ifs <;> omega

/-- **The horizontal legs of a thin front have length at least `g`** if `m (g - 1) < n`. -/
theorem hasLegs_of_isThinFront (hS : #S = m) (hg : m * g < m + n) (h : IsThinFront S) :
    HasLegs g S := by
  have hS' := isHeight_height S
  refine hS'.hasLegs_iff.2 fun i => ?_
  have h₁ := (frontWidth_le_sqrt_two_iff hS' hS).1 h (i + g) i
  have h₂ : level m n (height S) (i + g) - level m n (height S) i =
      (m + n : ℕ) * (height S (i + g) - height S i) - (m * g : ℕ) := by
    rw [level, level]
    push_cast
    ring
  have hg' : ((m * g : ℕ) : ℤ) < (m + n : ℕ) := by exact_mod_cast hg
  by_contra h₃
  have := mul_le_mul_of_nonneg_left (show 2 ≤ height S (i + g) - height S i by omega)
    (Int.natCast_nonneg (m + n))
  omega

/-! ### An example with neighbouring extreme corners -/

/-- **Extreme corners on different sides can be neighbours in a front of width greater than
`√2 / 2`.** The front with two northbound edges followed by one eastbound edge has width `2 √2 / 3`.
Its vertex `2` is a northwestern extreme corner, and its vertex `3 = 0` is a southeastern extreme
corner. -/
theorem exists_adjacent_extreme : ∃ S : Finset (ZMod (2 + 1)), #S = 2 ∧
    frontWidth (m := 2) (n := 1) S = 2 * √2 / 3 ∧ √2 / 2 < frontWidth (m := 2) (n := 1) S ∧
      ∃ z, z ∈ nwExtreme (m := 2) (n := 1) S ∧ z + 1 ∈ seExtreme (m := 2) (n := 1) S := by
  let S : Finset (ZMod (2 + 1)) := {0, 1}
  have hS : #S = 2 := rfl
  have h := isHeight_height S
  have h₀ := height_zero S
  have h₁ : height S 1 = 1 := by simpa [S, h₀] using h 0
  have h₂ : height S 2 = 2 := by simpa [S, h₁] using h 1
  have hv : ∀ z : ZMod (2 + 1), level 2 1 (height S) z.val = z.val := by
    intro z
    obtain rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 := by revert z; decide
    · change level 2 1 (height S) 0 = 0
      simp [level, h₀]
    · change level 2 1 (height S) 1 = 1
      simp [level, h₁]
    · change level 2 1 (height S) 2 = 2
      simp [level, h₂]
  have htop : top 2 1 (height S) = 2 := by
    simp only [top, hv]
    rfl
  have hbot : bot 2 1 (height S) = 0 := by
    simp only [bot, hv]
    rfl
  have hw : frontWidth (m := 2) (n := 1) S = 2 * √2 / 3 := by
    rw [frontWidth, htop, hbot]
    push_cast
    ring
  refine ⟨S, hS, hw, ?_, ((2 : ℤ) : ZMod (2 + 1)), (h.mem_nwExtreme (n := 1) hS 2).2 ?_, ?_⟩
  · rw [hw]
    have : 0 < √2 := by positivity
    linarith
  · rw [htop]
    exact hv 2
  · rw [show ((2 : ℤ) : ZMod (2 + 1)) + 1 = ((0 : ℤ) : ZMod (2 + 1)) by decide,
      h.mem_seExtreme (n := 1) hS, hbot]
    exact hv 0

end TopComb.TorusFront
