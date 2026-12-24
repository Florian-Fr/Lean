module

public import TopComb.HomPlus.TorusFrontComplex
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The width of torus fronts and flips

* `level m n b i`: the value of the linear form `n y - m x` at the vertex `i` of a front with `m`
  northbound and `n` eastbound edges. The form is constant on the parallels to the line `L` through
  `(0, 0)` and `(n, m)`.
* `nwMillstone`, `seMillstone`: the two parallels to `L` that are tangential to the front from the
  northwest and from the southeast (`millstones_tangential`).
* `frontWidth S`: **the width of a front**, the distance of the millstones measured along the line
  `x = -y` (`dist_millstones`). It is at least `√2 / 2`, with equality only for the alternating
  fronts with `m = n` (`frontWidth_eq_sqrt_two_div_two_iff`).
* `IsThinFront`, `IsVeryThin`: fronts of width at most `√2` and less than `√2`.
* `Flip.width`, `Flip.IsThin`: the width of a flip is the maximum of the widths of its members.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Definition 20.18 and
  Subsections 20.4.3 and 20.4.4, pp. 362–365.
-/

@[expose] public section

open Finset

namespace TopComb.TorusFront

variable {m n g : ℕ}

/-! ### Levels -/

section Level

variable {a b c : ℤ → ℤ} {i j k : ℤ}

variable (m n) in
/-- The level `n y - m x` of the vertex `(x, y) = (i - b i, b i)` of a front with the height
function `b`. The lines of constant level are the parallels to the line `L` through `(0, 0)` and
`(n, m)`, and points of higher level lie to the northwest. -/
def level (b : ℤ → ℤ) (i : ℤ) : ℤ := (m + n : ℕ) * b i - m * i

theorem level_eq (b : ℤ → ℤ) (i : ℤ) : level m n b i = n * b i - m * (i - b i) := by
  rw [level]; push_cast; ring

theorem level_add_period (hb : b (i + (m + n : ℕ)) = b i + m) :
    level m n b (i + (m + n : ℕ)) = level m n b i := by
  rw [level, level, hb]; ring

theorem level_add_const : level m n (fun i => b i + k) i = level m n b i + (m + n : ℕ) * k := by
  rw [level, level]; ring

theorem level_mono (h : a i ≤ b i) : level m n a i ≤ level m n b i := by
  rw [level, level]
  have := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg (m + n))
  omega

variable [NeZero (m + n)]

variable (m n) in
/-- The largest level of a vertex. -/
def top (b : ℤ → ℤ) : ℤ := univ.sup' univ_nonempty fun z : ZMod (m + n) => level m n b z.val

variable (m n) in
/-- The smallest level of a vertex. -/
def bot (b : ℤ → ℤ) : ℤ := univ.inf' univ_nonempty fun z : ZMod (m + n) => level m n b z.val

theorem level_val (hb : ∀ i, b (i + (m + n : ℕ)) = b i + m) (i : ℤ) :
    level m n b ((i : ZMod (m + n)).val : ℤ) = level m n b i :=
  eq_of_intCast_eq (N := m + n) (fun i => level_add_period (hb i)) (by simp)

theorem level_le_top (hb : ∀ i, b (i + (m + n : ℕ)) = b i + m) (i : ℤ) :
    level m n b i ≤ top m n b := by
  rw [← level_val hb]
  exact le_sup' (fun z : ZMod (m + n) => level m n b z.val) (mem_univ _)

theorem bot_le_level (hb : ∀ i, b (i + (m + n : ℕ)) = b i + m) (i : ℤ) :
    bot m n b ≤ level m n b i := by
  rw [← level_val hb]
  exact inf'_le (fun z : ZMod (m + n) => level m n b z.val) (mem_univ _)

variable (m n) in
theorem exists_level_eq_top (b : ℤ → ℤ) : ∃ i, level m n b i = top m n b := by
  obtain ⟨z, -, hz⟩ := exists_mem_eq_sup' univ_nonempty fun z : ZMod (m + n) => level m n b z.val
  exact ⟨_, hz.symm⟩

variable (m n) in
theorem exists_level_eq_bot (b : ℤ → ℤ) : ∃ i, level m n b i = bot m n b := by
  obtain ⟨z, -, hz⟩ := exists_mem_eq_inf' univ_nonempty fun z : ZMod (m + n) => level m n b z.val
  exact ⟨_, hz.symm⟩

theorem top_add_const : top m n (fun i => b i + k) = top m n b + (m + n : ℕ) * k := by
  simp only [top, level_add_const]
  exact (sup'_add _ _ _ _).symm

theorem bot_add_const : bot m n (fun i => b i + k) = bot m n b + (m + n : ℕ) * k := by
  simp only [bot, level_add_const]
  refine le_antisymm ?_ (le_inf' _ _ fun z hz => ?_)
  · obtain ⟨z, hz, h⟩ := exists_mem_eq_inf' univ_nonempty
      fun z : ZMod (m + n) => level m n b z.val
    rw [h]
    exact inf'_le (fun z : ZMod (m + n) => level m n b z.val + (m + n : ℕ) * k) hz
  · have := inf'_le (fun z : ZMod (m + n) => level m n b z.val) hz
    omega

theorem top_mono (h : ∀ i, a i ≤ b i) : top m n a ≤ top m n b :=
  sup'_mono_fun fun _ _ => level_mono (h _)

theorem bot_mono (h : ∀ i, a i ≤ b i) : bot m n a ≤ bot m n b :=
  inf'_mono_fun fun _ _ => level_mono (h _)

end Level

/-! ### The width of a front -/

section Front

variable {S : Finset (ZMod (m + n))} {b : ℤ → ℤ}

/-- The height function of the representative of a front that starts at the origin. -/
noncomputable def height {N : ℕ} (S : Finset (ZMod N)) : ℤ → ℤ := (exists_isHeight S).choose

theorem isHeight_height {N : ℕ} (S : Finset (ZMod N)) : IsHeight S (height S) :=
  (exists_isHeight S).choose_spec.1

@[simp]
theorem height_zero {N : ℕ} (S : Finset (ZMod N)) : height S 0 = 0 :=
  (exists_isHeight S).choose_spec.2

variable [NeZero (m + n)]

theorem IsHeight.add_period' (h : IsHeight S b) (hS : #S = m) (i : ℤ) :
    b (i + (m + n : ℕ)) = b i + m := by rw [h.add_period, hS]

/-- **The width of a torus front**: the distance, measured along the line `x = -y`, of the two
parallels to `L` that touch the front from the northwest and from the southeast
(`TorusFront.dist_millstones`). A translation by `(-1, 1)` changes the level `n y - m x` by
`m + n`. -/
noncomputable def frontWidth (S : Finset (ZMod (m + n))) : ℝ :=
  √2 * ((top m n (height S) - bot m n (height S) : ℤ) / (m + n : ℕ))

theorem top_sub_bot_eq (h : IsHeight S b) :
    top m n (height S) - bot m n (height S) = top m n b - bot m n b := by
  have h₁ : b = fun i => height S i + (b 0 - height S 0) :=
    funext ((isHeight_height S).eq_add h)
  rw [h₁, top_add_const, bot_add_const]
  ring

theorem frontWidth_eq (h : IsHeight S b) :
    frontWidth S = √2 * ((top m n b - bot m n b : ℤ) / (m + n : ℕ)) := by
  rw [frontWidth, top_sub_bot_eq h]

theorem cast_add_pos : (0 : ℝ) < (m + n : ℕ) := Nat.cast_pos.2 (Nat.pos_of_neZero _)

theorem frontWidth_le_sqrt_two_iff_top (h : IsHeight S b) :
    frontWidth S ≤ √2 ↔ top m n b - bot m n b ≤ (m + n : ℕ) := by
  rw [frontWidth_eq h, mul_le_iff_le_one_right (by positivity), div_le_one cast_add_pos]
  exact_mod_cast Iff.rfl

theorem frontWidth_lt_sqrt_two_iff_top (h : IsHeight S b) :
    frontWidth S < √2 ↔ top m n b - bot m n b < (m + n : ℕ) := by
  rw [frontWidth_eq h, mul_lt_iff_lt_one_right (by positivity), div_lt_one cast_add_pos]
  exact_mod_cast Iff.rfl

theorem frontWidth_le_sqrt_two_iff (h : IsHeight S b) (hS : #S = m) :
    frontWidth S ≤ √2 ↔ ∀ i j, level m n b i - level m n b j ≤ (m + n : ℕ) := by
  rw [frontWidth_le_sqrt_two_iff_top h]
  have hb := h.add_period' hS
  refine ⟨fun h' i j => ?_, fun h' => ?_⟩
  · linarith [level_le_top hb i, bot_le_level hb j]
  · obtain ⟨i, hi⟩ := exists_level_eq_top m n b
    obtain ⟨j, hj⟩ := exists_level_eq_bot m n b
    rw [← hi, ← hj]
    exact h' i j

theorem frontWidth_lt_sqrt_two_iff (h : IsHeight S b) (hS : #S = m) :
    frontWidth S < √2 ↔ ∀ i j, level m n b i - level m n b j < (m + n : ℕ) := by
  rw [frontWidth_lt_sqrt_two_iff_top h]
  have hb := h.add_period' hS
  refine ⟨fun h' i j => ?_, fun h' => ?_⟩
  · linarith [level_le_top hb i, bot_le_level hb j]
  · obtain ⟨i, hi⟩ := exists_level_eq_top m n b
    obtain ⟨j, hj⟩ := exists_level_eq_bot m n b
    rw [← hi, ← hj]
    exact h' i j

/-- A torus front is **thin** if its width is at most `√2`. -/
def IsThinFront (S : Finset (ZMod (m + n))) : Prop := frontWidth S ≤ √2

/-- A torus front is **very thin** if its width is less than `√2`. -/
def IsVeryThin (S : Finset (ZMod (m + n))) : Prop := frontWidth S < √2

end Front

/-! ### The millstones -/

section Millstones

variable {S : Finset (ZMod (m + n))} {b : ℤ → ℤ} {p q : EuclideanSpace ℝ (Fin 2)}

variable (m n) in
/-- The line `n y - m x = c` in the plane. For `c = 0` this is the line `L` through `(0, 0)` and
`(n, m)`; the other lines are the parallels to `L`. -/
def levelLine (c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {p | n * p 1 - m * p 0 = c}

/-- The vertex `i` of the grid path with the height function `b`. -/
noncomputable def vertexPoint (b : ℤ → ℤ) (i : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[((i - b i : ℤ) : ℝ), ((b i : ℤ) : ℝ)]

theorem vertexPoint_mem_levelLine (b : ℤ → ℤ) (i : ℤ) :
    vertexPoint b i ∈ levelLine m n (level m n b i) := by
  simp [vertexPoint, levelLine, level_eq]

variable [NeZero (m + n)]

/-- **The northwestern millstone** of a front. -/
noncomputable def nwMillstone (S : Finset (ZMod (m + n))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  levelLine m n (top m n (height S))

/-- **The southeastern millstone** of a front. -/
noncomputable def seMillstone (S : Finset (ZMod (m + n))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  levelLine m n (bot m n (height S))

/-- The millstones are tangential to the front: the vertices of the front lie on or between them,
and each of them contains a vertex. -/
theorem millstones_tangential (hS : #S = m) :
    (∀ i, ∃ c : ℝ, vertexPoint (height S) i ∈ levelLine m n c ∧ bot m n (height S) ≤ c ∧
      c ≤ top m n (height S)) ∧ (∃ i, vertexPoint (height S) i ∈ nwMillstone S) ∧
      ∃ i, vertexPoint (height S) i ∈ seMillstone S := by
  have h := (isHeight_height S).add_period' hS
  refine ⟨fun i => ⟨_, vertexPoint_mem_levelLine _ i, ?_, ?_⟩, ?_, ?_⟩
  · exact_mod_cast bot_le_level h i
  · exact_mod_cast level_le_top h i
  · obtain ⟨i, hi⟩ := exists_level_eq_top m n (height S)
    exact ⟨i, by rw [nwMillstone, ← hi]; exact vertexPoint_mem_levelLine _ i⟩
  · obtain ⟨i, hi⟩ := exists_level_eq_bot m n (height S)
    exact ⟨i, by rw [seMillstone, ← hi]; exact vertexPoint_mem_levelLine _ i⟩

theorem bot_le_top (b : ℤ → ℤ) : bot m n b ≤ top m n b :=
  (inf'_le _ (mem_univ (0 : ZMod (m + n)))).trans
    (le_sup' (fun z : ZMod (m + n) => level m n b z.val) (mem_univ _))

/-- **The width is the distance between the millstones, measured along the line `x = -y`.** -/
theorem dist_millstones (hp : p ∈ nwMillstone S) (hq : q ∈ seMillstone S) (hp' : p 0 = -p 1)
    (hq' : q 0 = -q 1) : dist p q = frontWidth S := by
  have h₀ := cast_add_pos (m := m) (n := n)
  have h₁ : ((m + n : ℕ) : ℝ) * p 1 = top m n (height S) := by
    have : n * p 1 - m * p 0 = _ := hp
    rw [hp'] at this
    rw [← this]
    push_cast
    ring
  have h₂ : ((m + n : ℕ) : ℝ) * q 1 = bot m n (height S) := by
    have : n * q 1 - m * q 0 = _ := hq
    rw [hq'] at this
    rw [← this]
    push_cast
    ring
  have h₃ : p 1 - q 1 = ((top m n (height S) - bot m n (height S) : ℤ) : ℝ) / (m + n : ℕ) := by
    rw [eq_div_iff h₀.ne', Int.cast_sub, ← h₁, ← h₂]
    ring
  have h₄ : 0 ≤ p 1 - q 1 := by
    rw [h₃]
    exact div_nonneg (by exact_mod_cast sub_nonneg.2 (bot_le_top _)) h₀.le
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, hp',
    hq', show (-p 1 - -q 1) ^ 2 + (p 1 - q 1) ^ 2 = 2 * (p 1 - q 1) ^ 2 by ring,
    Real.sqrt_mul zero_le_two, Real.sqrt_sq h₄, frontWidth, ← h₃]

end Millstones

/-! ### The smallest width -/

section Smallest

variable {S : Finset (ZMod (m + n))} {b : ℤ → ℤ}

theorem IsHeight.level_succ (h : IsHeight S b) (i : ℤ) : level m n b (i + 1) =
    level m n b i + if (i : ZMod (m + n)) ∈ S then (n : ℤ) else -m := by
  rw [level, level, h]
  push_cast
  split_ifs <;> ring

variable [NeZero (m + n)]

theorem level_sub_le (h : IsHeight S b) (hS : #S = m) (i j : ℤ) :
    level m n b i - level m n b j ≤ top m n b - bot m n b :=
  sub_le_sub (level_le_top (h.add_period' hS) i) (bot_le_level (h.add_period' hS) j)

theorem le_top_sub_bot (h : IsHeight S b) (hS : #S = m) (hm : 0 < m) (hn : 0 < n) :
    (n : ℤ) ≤ top m n b - bot m n b ∧ (m : ℤ) ≤ top m n b - bot m n b := by
  constructor
  · obtain ⟨z, hz⟩ := card_pos.1 (hS ▸ hm)
    obtain ⟨i, rfl⟩ := exists_int z
    have := level_sub_le h hS (i + 1) i
    rwa [h.level_succ, ite_eq_left hz, add_sub_cancel_left] at this
  · obtain ⟨z, hz⟩ : ∃ z, z ∉ S := by
      by_contra! h'
      have := card_univ (α := ZMod (m + n))
      rw [← eq_univ_iff_forall.2 h', ZMod.card, hS] at this
      omega
    obtain ⟨i, rfl⟩ := exists_int z
    have := level_sub_le h hS i (i + 1)
    rwa [h.level_succ, ite_eq_right hz, show ∀ x y : ℤ, x - (x + -y) = y by intros; ring] at this

/-- **The width of a front is at least `√2 / 2`.** -/
theorem sqrt_two_div_two_le_frontWidth (hS : #S = m) (hm : 0 < m) (hn : 0 < n) :
    √2 / 2 ≤ frontWidth S := by
  obtain ⟨h₁, h₂⟩ := le_top_sub_bot (isHeight_height S) hS hm hn
  rw [frontWidth, div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [div_le_div_iff₀ two_pos cast_add_pos, one_mul]
  exact_mod_cast (by push_cast; linarith : ((m + n : ℕ) : ℤ) ≤ _)

/-- **The width `√2 / 2` occurs only for `m = n`**, for the fronts in which northbound and eastbound
edges alternate at every step. -/
theorem frontWidth_eq_sqrt_two_div_two_iff (hS : #S = m) (hm : 0 < m) (hn : 0 < n) :
    frontWidth S = √2 / 2 ↔ m = n ∧ ∀ i, i ∈ S ↔ i + 1 ∉ S := by
  have h := isHeight_height S
  have h₀ : frontWidth S = √2 / 2 ↔
      2 * (top m n (height S) - bot m n (height S)) = (m + n : ℕ) := by
    rw [frontWidth, show √2 / 2 = √2 * (1 / 2) by ring, mul_right_inj' (by positivity),
      div_eq_div_iff cast_add_pos.ne' two_ne_zero, one_mul, mul_comm]
    exact_mod_cast Iff.rfl
  rw [h₀]
  constructor
  · intro h₁
    obtain ⟨h₂, h₃⟩ := le_top_sub_bot h hS hm hn
    push_cast at h₁
    refine ⟨by omega, fun z => ?_⟩
    obtain ⟨i, rfl⟩ := exists_int z
    have h₄ := h.level_succ i
    have h₅ := h.level_succ (i + 1)
    have h₆ := level_sub_le h hS (i + 1 + 1) i
    have h₇ := level_sub_le h hS i (i + 1 + 1)
    rw [Int.cast_add, Int.cast_one] at h₅
    by_cases h₈ : (i : ZMod (m + n)) ∈ S <;> by_cases h₉ : (i : ZMod (m + n)) + 1 ∈ S <;>
      simp only [h₈, h₉, ite_true, ite_false, not_true, not_false_iff] at h₄ h₅ ⊢ <;> omega
  · rintro ⟨hmn, hS'⟩
    have key : ∀ i : ℤ, level m n (height S) i + (if (i : ZMod (m + n)) ∈ S then (n : ℤ) else 0) =
        level m n (height S) 0 + if ((0 : ℤ) : ZMod (m + n)) ∈ S then (n : ℤ) else 0 := by
      have step : ∀ i : ℤ, level m n (height S) (i + 1) +
          (if ((i + 1 : ℤ) : ZMod (m + n)) ∈ S then (n : ℤ) else 0) =
            level m n (height S) i + if (i : ZMod (m + n)) ∈ S then (n : ℤ) else 0 := fun i => by
        have h₁ := hS' (i : ZMod (m + n))
        rw [h.level_succ, Int.cast_add, Int.cast_one]
        by_cases h₂ : (i : ZMod (m + n)) + 1 ∈ S
        · have h₃ := h₁.not.2 (not_not.2 h₂)
          simp only [h₂, h₃, ite_true, ite_false]
          omega
        · simp only [h₂, h₁.2 h₂, ite_true, ite_false]
          omega
      intro i
      induction i using Int.induction_on with
      | zero => rfl
      | succ i ih => rw [step, ih]
      | pred i ih => rw [← ih, ← step (-i - 1), sub_add_cancel]
    obtain ⟨i, hi⟩ := exists_level_eq_top m n (height S)
    obtain ⟨j, hj⟩ := exists_level_eq_bot m n (height S)
    have h₁ := key i
    have h₂ := key j
    have h₃ := (le_top_sub_bot h hS hm hn).1
    push_cast
    split_ifs at h₁ h₂ <;> omega

end Smallest

/-! ### The width of a flip -/

namespace Flip

variable {F G : Flip m n} {a b : ℤ → ℤ}

theorem north_mem_members (F : Flip m n) : F.north ∈ F.members :=
  mem_members.2 ⟨∅, empty_subset _, flipAt_empty _⟩

theorem members_nonempty (F : Flip m n) : F.members.Nonempty := ⟨_, F.north_mem_members⟩

variable [NeZero (m + n)]

/-- **The width of a flip** is the maximum of the widths of its members. -/
noncomputable def width (F : Flip m n) : ℝ := F.members.sup' F.members_nonempty frontWidth

/-- A flip is **thin** if its width is at most `√2`. -/
def IsThin (F : Flip m n) : Prop := F.width ≤ √2

theorem width_mono (h : F ≤ G) : F.width ≤ G.width := sup'_mono _ (members_subset h) _

theorem isThin_iff_members : F.IsThin ↔ ∀ S ∈ F.members, IsThinFront S := by
  rw [IsThin, width, sup'_le_iff]
  rfl

theorem isThin_vertex_iff {S : Finset (ZMod (m + n))} (h : #S = m) :
    (vertex S h).IsThin ↔ IsThinFront S := by
  simp [isThin_iff_members, members_vertex]

/-- **Thin flips in terms of a lift.** -/
theorem IsLift.isThin_iff (h : F.IsLift a b) :
    F.IsThin ↔ ∀ i j, level m n b i - level m n a j ≤ (m + n : ℕ) := by
  classical
  rw [isThin_iff_members]
  constructor
  · intro hF i j
    by_cases hij : (i : ZMod (m + n)) = j
    · have h₁ : level m n a i = level m n a j :=
        eq_of_intCast_eq (N := m + n) (fun i => level_add_period (h.low_add i)) hij
      rw [← h₁, level, level]
      have := mul_le_mul_of_nonneg_left (h.le_add_one i) (Int.natCast_nonneg (m + n))
      rw [mul_add, mul_one] at this
      omega
    · -- a member that agrees with `b` at `i` and with `a` at `j`
      let c : ℤ → ℤ := fun l => if (l : ZMod (m + n)) = i then b l else a l
      have hc : ∀ l, c l = if (l : ZMod (m + n)) = i then b l else a l := fun _ => rfl
      have hp : ∀ l, c (l + (m + n : ℕ)) = c l + m := fun l => by
        rw [hc, hc, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero, h.high_add,
          h.low_add]
        split_ifs <;> rfl
      have h₁ : ∀ l, a l ≤ c l := fun l => by
        rw [hc]
        split_ifs
        exacts [h.le l, le_rfl]
      have h₂ : ∀ l, c l ≤ b l := fun l => by
        rw [hc]
        split_ifs
        exacts [le_rfl, h.le l]
      obtain ⟨G, hG, hG'⟩ := h.exists_face hp hp (fun _ => le_rfl) h₁ h₂
      have h₃ := (frontWidth_le_sqrt_two_iff hG'.height G.card_north).1
        (hF _ (members_subset hG G.north_mem_members)) i j
      rwa [level, level, hc, hc, ite_eq_left rfl, ite_eq_right (Ne.symm hij)] at h₃
  · intro hF S hS
    obtain ⟨c, hc, h₁, h₂, h₃⟩ := h.mem_members_iff.1 hS
    refine (frontWidth_le_sqrt_two_iff hc (card_of_mem_members hS)).2 fun i j => ?_
    linarith [hF i j, level_mono (m := m) (n := n) (h₂ j), level_mono (m := m) (n := n) (h₃ i)]

end Flip

end TopComb.TorusFront
