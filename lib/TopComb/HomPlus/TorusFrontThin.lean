module

public import TopComb.HomPlus.TorusFrontCollapse
public import Mathlib.Data.Int.GCD
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The complex of the thin flips

Let `m, n ≥ 1` and `m + n > m g`. The complex of the thin flips of fronts with `m` northbound and
`n` eastbound edges and horizontal legs of length at least `g` consists of `(m + n) / gcd(m, n)`
cubes of dimension `gcd(m, n)` that form a cycle.

* `thinHeight m n k`: the height functions of the very thin fronts, the best approximations of the
  parallels to the line `L` from one side.
* `thinVertex`, `thinCube`: the very thin fronts and the maximal thin flips, for `k : ℤ`. The cube
  `thinCube k` contains the end vertices `thinVertex k` and `thinVertex (k + 1)`.
* `exists_garland`: **the garland**; the cubes and the vertices are numbered by the residue classes
  modulo `(m + n) / gcd(m, n)`, consecutive cubes have one common end vertex, and other cubes do not
  meet.
* `ncard_maximal_thinComplex`: the number of the maximal cells.
* `isVeryThin_iff`, `ncard_isVeryThin`: the very thin fronts are the end vertices of the cubes, and
  there are `(m + n) / gcd(m, n)` of them. `frontWidth_of_isVeryThin`: their width.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.4.4,
  pp. 364–365, and Proposition 20.20, p. 366.
-/

@[expose] public section

open Finset

namespace TopComb.TorusFront

variable {m n g : ℕ}

/-! ### The height functions of the very thin fronts -/

section Heights

variable {i j k l x : ℤ}

variable (m n) in
/-- The least integer `x` such that the level of the point with the height `x` on the line
`x + y = i` is at least `gcd(m, n) k`. -/
def thinHeight (k i : ℤ) : ℤ := -((-(m * i + m.gcd n * k)) / (m + n : ℕ))

variable [NeZero (m + n)]

theorem cast_pos_int : (0 : ℤ) < (m + n : ℕ) := Nat.cast_pos.2 (Nat.pos_of_neZero _)

theorem le_level_thinHeight : (m.gcd n * k : ℤ) ≤ level m n (thinHeight m n k) i := by
  rw [level, thinHeight]
  have := Int.mul_ediv_self_le (x := -(m * i + m.gcd n * k)) (cast_pos_int (m := m) (n := n)).ne'
  linarith

theorem level_thinHeight_lt : level m n (thinHeight m n k) i < m.gcd n * k + (m + n : ℕ) := by
  rw [level, thinHeight]
  have := Int.lt_mul_ediv_self_add (x := -(m * i + m.gcd n * k)) (cast_pos_int (m := m) (n := n))
  linarith

theorem thinHeight_le (h : (m.gcd n * k : ℤ) ≤ (m + n : ℕ) * x - m * i) :
    thinHeight m n k i ≤ x := by
  have h₁ := level_thinHeight_lt (m := m) (n := n) (k := k) (i := i)
  rw [level] at h₁
  by_contra! h₂
  have := mul_le_mul_of_nonneg_left (show x + 1 ≤ thinHeight m n k i from h₂)
    (cast_pos_int (m := m) (n := n)).le
  linarith

theorem le_thinHeight (h : (m + n : ℕ) * x - m * i < m.gcd n * k + (m + n : ℕ)) :
    x ≤ thinHeight m n k i := by
  have h₁ := le_level_thinHeight (m := m) (n := n) (k := k) (i := i)
  rw [level] at h₁
  by_contra! h₂
  have := mul_le_mul_of_nonneg_left (show thinHeight m n k i + 1 ≤ x from h₂)
    (cast_pos_int (m := m) (n := n)).le
  linarith

theorem eq_thinHeight (h : (m.gcd n * k : ℤ) ≤ (m + n : ℕ) * x - m * i)
    (h' : (m + n : ℕ) * x - m * i < m.gcd n * k + (m + n : ℕ)) : x = thinHeight m n k i :=
  le_antisymm (le_thinHeight h') (thinHeight_le h)

omit [NeZero (m + n)] in
theorem gcd_dvd_level (b : ℤ → ℤ) (i : ℤ) : (m.gcd n : ℤ) ∣ level m n b i := by
  have h₁ : (m.gcd n : ℤ) ∣ m := by exact_mod_cast Nat.gcd_dvd_left m n
  have h₂ : (m.gcd n : ℤ) ∣ n := by exact_mod_cast Nat.gcd_dvd_right m n
  rw [level]
  push_cast
  exact dvd_sub ((dvd_add h₁ h₂).mul_right _) (h₁.mul_right _)

omit [NeZero (m + n)] in
theorem gcd_pos_int [NeZero (m + n)] : (0 : ℤ) < m.gcd n := by
  refine Nat.cast_pos.2 (Nat.gcd_pos_iff.2 ?_)
  have := Nat.pos_of_neZero (m + n)
  omega

theorem level_thinHeight_le :
    level m n (thinHeight m n k) i ≤ m.gcd n * (k - 1) + (m + n : ℕ) := by
  obtain ⟨u, hu⟩ := gcd_dvd_level (m := m) (n := n) (thinHeight m n k) i
  have h₁ := level_thinHeight_lt (m := m) (n := n) (k := k) (i := i)
  obtain ⟨w, hw⟩ : (m.gcd n : ℤ) ∣ (m + n : ℕ) := by
    exact_mod_cast dvd_add (Nat.gcd_dvd_left m n) (Nat.gcd_dvd_right m n)
  rw [hu, hw] at h₁ ⊢
  rw [← mul_add] at h₁ ⊢
  have := lt_of_mul_lt_mul_left h₁ (gcd_pos_int (m := m) (n := n)).le
  exact mul_le_mul_of_nonneg_left (by omega) (gcd_pos_int (m := m) (n := n)).le

theorem thinHeight_add_period (i : ℤ) :
    thinHeight m n k (i + (m + n : ℕ)) = thinHeight m n k i + m := by
  refine (eq_thinHeight ?_ ?_).symm
  · have := le_level_thinHeight (m := m) (n := n) (k := k) (i := i)
    rw [level] at this
    linarith
  · have := level_thinHeight_lt (m := m) (n := n) (k := k) (i := i)
    rw [level] at this
    linarith

theorem gcd_le_add : (m.gcd n : ℤ) ≤ (m + n : ℕ) :=
  Int.le_of_dvd cast_pos_int
    (by exact_mod_cast dvd_add (Nat.gcd_dvd_left m n) (Nat.gcd_dvd_right m n))

omit [NeZero (m + n)] in
theorem gcd_mul_div : (m.gcd n : ℤ) * ((m + n) / m.gcd n : ℕ) = (m + n : ℕ) := by
  exact_mod_cast Nat.mul_div_cancel' (dvd_add (Nat.gcd_dvd_left m n) (Nat.gcd_dvd_right m n))

theorem thinHeight_add_mul (k l i : ℤ) :
    thinHeight m n (k + ((m + n) / m.gcd n : ℕ) * l) i = thinHeight m n k i + l := by
  have h : (m.gcd n : ℤ) * (k + ((m + n) / m.gcd n : ℕ) * l) =
      m.gcd n * k + (m + n : ℕ) * l := by
    rw [mul_add, ← mul_assoc, gcd_mul_div]
  refine (eq_thinHeight ?_ ?_).symm <;> rw [h]
  · have := le_level_thinHeight (m := m) (n := n) (k := k) (i := i)
    rw [level] at this
    linarith
  · have := level_thinHeight_lt (m := m) (n := n) (k := k) (i := i)
    rw [level] at this
    linarith

theorem thinHeight_mono (h : k ≤ l) (i : ℤ) : thinHeight m n k i ≤ thinHeight m n l i := by
  refine thinHeight_le ?_
  have h₁ := le_level_thinHeight (m := m) (n := n) (k := l) (i := i)
  rw [level] at h₁
  exact (mul_le_mul_of_nonneg_left h (gcd_pos_int (m := m) (n := n)).le).trans h₁

omit [NeZero (m + n)] in
/-- By the identity of Bézout, each multiple of `gcd(m, n)` occurs as a level. -/
theorem exists_dvd (k : ℤ) : ∃ i : ℤ, ((m + n : ℕ) : ℤ) ∣ m * i + m.gcd n * k := by
  have h := Nat.gcd_eq_gcd_ab m (m + n)
  rw [show m.gcd (m + n) = m.gcd n by simp] at h
  exact ⟨-(m.gcdA (m + n) * k), m.gcdB (m + n) * k, by rw [h]; ring⟩

theorem level_thinHeight_eq_iff :
    level m n (thinHeight m n k) i = m.gcd n * k ↔ ((m + n : ℕ) : ℤ) ∣ m * i + m.gcd n * k := by
  constructor
  · intro h
    rw [level] at h
    exact ⟨thinHeight m n k i, by linarith⟩
  · rintro ⟨x, hx⟩
    have := cast_pos_int (m := m) (n := n)
    rw [level, ← eq_thinHeight (x := x) (by linarith) (by linarith)]
    linarith

variable (m n) in
theorem exists_level_thinHeight_eq (k : ℤ) :
    ∃ i, level m n (thinHeight m n k) i = m.gcd n * k := by
  obtain ⟨i, hi⟩ := exists_dvd (m := m) (n := n) k
  exact ⟨i, level_thinHeight_eq_iff.2 hi⟩

theorem le_of_thinHeight_le (h : ∀ i, thinHeight m n k i ≤ thinHeight m n l i) : k ≤ l := by
  obtain ⟨i, hi⟩ := exists_level_thinHeight_eq m n l
  have h₁ := level_mono (m := m) (n := n) (h i)
  have h₂ := le_level_thinHeight (m := m) (n := n) (k := k) (i := i)
  exact le_of_mul_le_mul_left ((h₂.trans h₁).trans hi.le) (gcd_pos_int (m := m) (n := n))

theorem thinHeight_injective : Function.Injective (thinHeight m n) := fun _ _ h =>
  le_antisymm (le_of_thinHeight_le fun _ => by rw [h]) (le_of_thinHeight_le fun _ => by rw [h])

theorem thinHeight_succ_eq_iff : thinHeight m n k i = thinHeight m n (k + 1) i - 1 ↔
    ((m + n : ℕ) : ℤ) ∣ m * i + m.gcd n * k := by
  have h₀ := gcd_pos_int (m := m) (n := n)
  have h₁ := level_thinHeight_le (m := m) (n := n) (k := k + 1) (i := i)
  have h₂ := le_level_thinHeight (m := m) (n := n) (k := k) (i := i)
  rw [add_sub_cancel_right] at h₁
  rw [← level_thinHeight_eq_iff]
  constructor
  · intro h
    have := Flip.level_sub_one (m := m) (n := n) (thinHeight m n (k + 1)) i h
    omega
  · intro h
    rw [eq_sub_iff_add_eq]
    rw [level] at h
    have := gcd_le_add (m := m) (n := n)
    refine eq_thinHeight ?_ ?_ <;> linarith

theorem thinHeight_le_succ (hm : 0 < m) : thinHeight m n (k + 1) i ≤ thinHeight m n k (i + 1) := by
  refine le_thinHeight ?_
  have h₁ := level_thinHeight_le (m := m) (n := n) (k := k + 1) (i := i)
  rw [level] at h₁
  have : (0 : ℤ) < m := by exact_mod_cast hm
  linarith

theorem thinHeight_succ_le (hn : 0 < n) :
    thinHeight m n (k + 1) (i + 1) ≤ thinHeight m n k i + 1 := by
  rw [← sub_le_iff_le_add]
  refine le_thinHeight ?_
  have h₁ := level_thinHeight_le (m := m) (n := n) (k := k + 1) (i := i + 1)
  rw [level] at h₁
  have : (0 : ℤ) < n := by exact_mod_cast hn
  push_cast at h₁ ⊢
  linarith

end Heights

/-! ### The cubes -/

section Cubes

variable [NeZero (m + n)] {hm : 0 < m} {hn : 0 < n} {k l : ℤ} {F : Flip m n}

theorem exists_thinCube (hm : 0 < m) (hn : 0 < n) (k : ℤ) :
    ∃ F : Flip m n, F.IsLift (thinHeight m n k) (thinHeight m n (k + 1)) :=
  Flip.exists_flip_isLift thinHeight_add_period thinHeight_add_period
    (thinHeight_mono (by omega)) (fun _ => thinHeight_le_succ hm) fun _ => thinHeight_succ_le hn

theorem exists_thinVertex (hm : 0 < m) (hn : 0 < n) (k : ℤ) :
    ∃ F : Flip m n, F.IsLift (thinHeight m n k) (thinHeight m n k) :=
  Flip.exists_flip_isLift thinHeight_add_period thinHeight_add_period (fun _ => le_rfl)
    (fun _ => (thinHeight_mono (by omega) _).trans (thinHeight_le_succ hm))
    fun _ => (thinHeight_mono (by omega) _).trans (thinHeight_succ_le hn)

/-- **The maximal cubes of the thin complex.** -/
noncomputable def thinCube (hm : 0 < m) (hn : 0 < n) (k : ℤ) : Flip m n :=
  (exists_thinCube hm hn k).choose

/-- **The vertices of the very thin fronts.** -/
noncomputable def thinVertex (hm : 0 < m) (hn : 0 < n) (k : ℤ) : Flip m n :=
  (exists_thinVertex hm hn k).choose

theorem isLift_thinCube (k : ℤ) :
    (thinCube hm hn k).IsLift (thinHeight m n k) (thinHeight m n (k + 1)) :=
  (exists_thinCube hm hn k).choose_spec

theorem isLift_thinVertex (k : ℤ) :
    (thinVertex hm hn k).IsLift (thinHeight m n k) (thinHeight m n k) :=
  (exists_thinVertex hm hn k).choose_spec

theorem thinVertex_le_thinCube (k : ℤ) : thinVertex hm hn k ≤ thinCube hm hn k :=
  (isLift_thinVertex k).le_of (isLift_thinCube k) (fun _ => le_rfl) (thinHeight_mono (by omega))

theorem thinVertex_succ_le_thinCube (k : ℤ) : thinVertex hm hn (k + 1) ≤ thinCube hm hn k :=
  (isLift_thinVertex _).le_of (isLift_thinCube k) (thinHeight_mono (by omega)) fun _ => le_rfl

omit [NeZero (m + n)] in
theorem thinVertex_corners [NeZero (m + n)] (k : ℤ) : (thinVertex hm hn k).corners = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨i, rfl⟩ := exists_int z
  rw [(isLift_thinVertex k).mem_corners] at hz
  omega

theorem dim_thinVertex (k : ℤ) : (thinVertex hm hn k).dim = 0 := by
  rw [Flip.dim, thinVertex_corners, card_empty]

/-- The front `thinVertex (k + 1)` is the member of the cube `k` with all corners in the
northwestern position. -/
theorem north_thinCube (k : ℤ) : (thinCube hm hn k).north = (thinVertex hm hn (k + 1)).north :=
  (isLift_thinCube k).height.unique (isLift_thinVertex _).height

/-- The front `thinVertex k` is the member of the cube `k` with all corners in the southeastern
position. It is the opposite vertex. -/
theorem flipAt_thinCube (k : ℤ) : flipAt (thinCube hm hn k).north (thinCube hm hn k).corners =
    (thinVertex hm hn k).north := by
  have h := isLift_thinCube (hm := hm) (hn := hn) k
  refine (h.isHeight_flipAt subset_rfl).unique ?_
  rw [← funext h.low]
  exact (isLift_thinVertex k).height

/-- **The cubes have the dimension `gcd(m, n)`.** -/
theorem dim_thinCube (k : ℤ) : (thinCube hm hn k).dim = m.gcd n := by
  have hmem : ∀ z : ZMod (m + n), z ∈ (thinCube hm hn k).corners ↔
      (m : ZMod (m + n)) * z + (m.gcd n * k : ℤ) = 0 := fun z => by
    obtain ⟨i, rfl⟩ := exists_int z
    rw [(isLift_thinCube k).mem_corners, thinHeight_succ_eq_iff,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rfl
  obtain ⟨i, hi⟩ := exists_dvd (m := m) (n := n) k
  have hi' : (m : ZMod (m + n)) * i + (m.gcd n * k : ℤ) = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
    rw [← hi]
    push_cast
    rfl
  have h₁ := IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod (m + n)) m
  rw [Nat.card_zmod, Nat.gcd_comm, show m.gcd (m + n) = m.gcd n by simp] at h₁
  have hker : ∀ z, z ∈ (nsmulAddMonoidHom m : ZMod (m + n) →+ ZMod (m + n)).ker ↔
      (m : ZMod (m + n)) * z = 0 := fun z => by
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, nsmul_eq_mul]
  rw [Flip.dim, ← h₁, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr ⟨fun z => ⟨z.1 - i, ?_⟩, fun z => ⟨z.1 + i, ?_⟩, fun z => ?_, fun z => ?_⟩
  · rw [hker, mul_sub, ← add_sub_add_right_eq_sub _ _ ((m.gcd n * k : ℤ) : ZMod (m + n)), hi',
      (hmem _).1 z.2, sub_zero]
  · rw [hmem, mul_add, (hker _).1 z.2, zero_add, hi']
  · simp
  · simp

theorem thinCube_mem_frontComplex (hg : m * g < m + n) (k : ℤ) :
    thinCube hm hn k ∈ frontComplex m n g := by
  rw [(isLift_thinCube k).mem_frontComplex_iff]
  intro c _ hac hcb i
  have h₁ := level_mono (m := m) (n := n) (hac i)
  have h₂ := level_mono (m := m) (n := n) (hcb (i + g))
  have h₃ := le_level_thinHeight (m := m) (n := n) (k := k) (i := i)
  have h₄ := level_thinHeight_le (m := m) (n := n) (k := k + 1) (i := i + g)
  have h₅ : ((m * g : ℕ) : ℤ) < (m + n : ℕ) := by exact_mod_cast hg
  by_contra! h₆
  have h₇ := mul_le_mul_of_nonneg_left (show c i + 2 ≤ c (i + g) by omega)
    (cast_pos_int (m := m) (n := n)).le
  have h₈ : level m n c (i + g) - level m n c i ≤ (m + n : ℕ) := by linarith
  rw [level, level] at h₈
  push_cast at h₅ h₇ h₈
  linarith

/-- **A flip is thin if and only if it is a face of one of the cubes.** -/
theorem isThin_iff_exists_le_thinCube (hm : 0 < m) (hn : 0 < n) :
    F.IsThin ↔ ∃ k, F ≤ thinCube hm hn k := by
  obtain ⟨a, b, hF⟩ := F.exists_isLift
  rw [hF.isThin_iff]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := exists_level_eq_bot m n a
    obtain ⟨k, hk⟩ := gcd_dvd_level (m := m) (n := n) a j
    refine ⟨k, hF.le_of (isLift_thinCube k) (fun i => thinHeight_le ?_) fun i => le_thinHeight ?_⟩
    · rw [← hk, hj]
      exact bot_le_level hF.low_add i
    · have := h i j
      have := gcd_pos_int (m := m) (n := n)
      rw [hk, level] at *
      linarith
  · rintro ⟨k, hk⟩
    have hthin : (thinCube hm hn k).IsThin := (isLift_thinCube k).isThin_iff.2 fun i j => by
      have h₁ := level_thinHeight_le (m := m) (n := n) (k := k + 1) (i := i)
      have h₂ := le_level_thinHeight (m := m) (n := n) (k := k) (i := j)
      linarith
    exact hF.isThin_iff.1 ((Flip.width_mono hk).trans hthin)

/-- For `n > m (g - 1)` the thin complex consists of the faces of the cubes `thinCube k`. In
particular all thin flips satisfy the condition on the horizontal legs. -/
theorem mem_thinComplex_iff (hm : 0 < m) (hn : 0 < n) (hg : m * g < m + n) :
    F ∈ thinComplex m n g ↔ ∃ k, F ≤ thinCube hm hn k := by
  refine ⟨fun h => (isThin_iff_exists_le_thinCube hm hn).1 h.2, fun h => ⟨?_,
    (isThin_iff_exists_le_thinCube hm hn).2 h⟩⟩
  obtain ⟨k, hk⟩ := h
  exact isLowerSet_frontComplex hk (thinCube_mem_frontComplex hg k)

/-! ### The cyclic arrangement -/

theorem thinCube_eq_iff : thinCube hm hn k = thinCube hm hn l ↔
    (k : ZMod ((m + n) / m.gcd n)) = l := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · intro h
    obtain ⟨c, hc, -⟩ := (isLift_thinCube k).eq_add (h ▸ isLift_thinCube l)
    refine ⟨c, ?_⟩
    have : thinHeight m n l = thinHeight m n (k + ((m + n) / m.gcd n : ℕ) * c) := by
      rw [hc]
      exact funext fun i => (thinHeight_add_mul k c i).symm
    linarith [thinHeight_injective this]
  · rintro ⟨c, hc⟩
    obtain rfl : l = k + ((m + n) / m.gcd n : ℕ) * c := by linarith
    refine ((isLift_thinCube k).add_const c).unique ?_
    have h := isLift_thinCube (hm := hm) (hn := hn) (k + ((m + n) / m.gcd n : ℕ) * c)
    rw [add_right_comm] at h
    rwa [funext (thinHeight_add_mul k c), funext (thinHeight_add_mul (k + 1) c)] at h

theorem thinVertex_eq_iff : thinVertex hm hn k = thinVertex hm hn l ↔
    (k : ZMod ((m + n) / m.gcd n)) = l := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · intro h
    obtain ⟨c, hc, -⟩ := (isLift_thinVertex k).eq_add (h ▸ isLift_thinVertex l)
    refine ⟨c, ?_⟩
    have : thinHeight m n l = thinHeight m n (k + ((m + n) / m.gcd n : ℕ) * c) := by
      rw [hc]
      exact funext fun i => (thinHeight_add_mul k c i).symm
    linarith [thinHeight_injective this]
  · rintro ⟨c, hc⟩
    obtain rfl : l = k + ((m + n) / m.gcd n : ℕ) * c := by linarith
    refine ((isLift_thinVertex k).add_const c).unique ?_
    have h := isLift_thinVertex (hm := hm) (hn := hn) (k + ((m + n) / m.gcd n : ℕ) * c)
    rwa [funext (thinHeight_add_mul k c)] at h

/-- **Two different cubes meet only in a common end vertex**, and only if they are neighbours in the
cyclic order. -/
theorem eq_thinVertex_of_le_of_le (hk : F ≤ thinCube hm hn k) (hl : F ≤ thinCube hm hn l)
    (hne : thinCube hm hn k ≠ thinCube hm hn l) :
    (F = thinVertex hm hn (k + 1) ∧ thinCube hm hn l = thinCube hm hn (k + 1)) ∨
      F = thinVertex hm hn k ∧ thinCube hm hn k = thinCube hm hn (l + 1) := by
  obtain ⟨a, b, hF, h₁, h₂⟩ := (isLift_thinCube k).exists_below hk
  obtain ⟨a', b', hl', h₃, h₄⟩ := hF.exists_above hl
  obtain ⟨c, rfl, rfl⟩ := (isLift_thinCube l).eq_add hl'
  obtain ⟨l', hl''⟩ : ∃ l', l' = l + ((m + n) / m.gcd n : ℕ) * c := ⟨_, rfl⟩
  have hc₁ : ∀ i, thinHeight m n l i + c = thinHeight m n l' i := fun i => by
    rw [hl'', thinHeight_add_mul]
  have hc₂ : ∀ i, thinHeight m n (l + 1) i + c = thinHeight m n (l' + 1) i := fun i => by
    rw [hl'', add_right_comm, thinHeight_add_mul]
  simp only [hc₁, hc₂] at h₃ h₄
  have hll : thinCube hm hn l = thinCube hm hn l' := by
    rw [thinCube_eq_iff, hl'', Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, add_zero]
  have h₅ := le_of_thinHeight_le fun i => ((h₁ i).trans (hF.le i)).trans (h₄ i)
  have h₆ := le_of_thinHeight_le fun i => ((h₃ i).trans (hF.le i)).trans (h₂ i)
  rcases lt_trichotomy l' k with h | rfl | h
  · obtain rfl : k = l' + 1 := by omega
    refine Or.inr ⟨?_, ?_⟩
    · obtain rfl : a = thinHeight m n (l' + 1) :=
        funext fun i => le_antisymm ((hF.le i).trans (h₄ i)) (h₁ i)
      obtain rfl : b = thinHeight m n (l' + 1) :=
        funext fun i => le_antisymm (h₄ i) (hF.le i)
      exact hF.unique (isLift_thinVertex _)
    · rw [thinCube_eq_iff] at hll ⊢
      push_cast
      rw [hll]
  · exact (hne hll.symm).elim
  · obtain rfl : l' = k + 1 := by omega
    refine Or.inl ⟨?_, hll⟩
    obtain rfl : a = thinHeight m n (k + 1) :=
      funext fun i => le_antisymm ((hF.le i).trans (h₂ i)) (h₃ i)
    obtain rfl : b = thinHeight m n (k + 1) := funext fun i => le_antisymm (h₂ i) (hF.le i)
    exact hF.unique (isLift_thinVertex _)

theorem thinVertex_eq_vertex (k : ℤ) : thinVertex hm hn k =
    vertex (thinVertex hm hn k).north (thinVertex hm hn k).card_north :=
  dim_eq_zero_iff.1 (dim_thinVertex k)

/-- The very thin vertices of the cube `k` are its two end vertices. -/
theorem thinVertex_le_thinCube_iff : thinVertex hm hn l ≤ thinCube hm hn k ↔
    thinVertex hm hn l = thinVertex hm hn k ∨ thinVertex hm hn l = thinVertex hm hn (k + 1) := by
  constructor
  · intro h
    obtain ⟨a, b, hF, h₁, h₂⟩ := (isLift_thinCube k).exists_below h
    obtain ⟨c, rfl, rfl⟩ := (isLift_thinVertex l).eq_add hF
    simp only [← thinHeight_add_mul] at h₁ h₂
    have h₃ := le_of_thinHeight_le h₁
    have h₄ := le_of_thinHeight_le h₂
    have h₅ : thinVertex hm hn l = thinVertex hm hn (l + ((m + n) / m.gcd n : ℕ) * c) := by
      rw [thinVertex_eq_iff, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
        zero_mul, add_zero]
    rw [h₅]
    rcases h₃.eq_or_lt with h₆ | h₆
    · exact Or.inl (by rw [← h₆])
    · exact Or.inr (by rw [le_antisymm h₄ h₆])
  · rintro (h | h) <;> rw [h]
    exacts [thinVertex_le_thinCube k, thinVertex_succ_le_thinCube k]

/-- The cubes are the maximal cells. -/
theorem thinCube_le_iff : thinCube hm hn k ≤ thinCube hm hn l ↔
    thinCube hm hn k = thinCube hm hn l := by
  refine ⟨fun h => ?_, fun h => h.le⟩
  by_contra hne
  have h₁ := dim_thinCube (hm := hm) (hn := hn) k
  have h₂ := gcd_pos_int (m := m) (n := n)
  rcases eq_thinVertex_of_le_of_le le_rfl h hne with h' | h' <;>
    rw [h'.1, dim_thinVertex] at h₁ <;> omega

theorem thinCube_ne_thinVertex : thinCube hm hn k ≠ thinVertex hm hn l := fun h => by
  have h₁ := dim_thinCube (hm := hm) (hn := hn) k
  have h₂ := gcd_pos_int (m := m) (n := n)
  rw [h, dim_thinVertex] at h₁
  omega

/-! ### The very thin fronts -/

/-- **The very thin fronts** are the fronts that approximate the line `L` as closely as possible. -/
theorem isVeryThin_iff (hm : 0 < m) (hn : 0 < n) {S : Finset (ZMod (m + n))} (hS : #S = m) :
    IsVeryThin S ↔ ∃ k, S = (thinVertex hm hn k).north := by
  have h := isHeight_height S
  rw [IsVeryThin, frontWidth_lt_sqrt_two_iff h hS]
  constructor
  · intro hlt
    obtain ⟨j, hj⟩ := exists_level_eq_bot m n (height S)
    obtain ⟨k, hk⟩ := gcd_dvd_level (m := m) (n := n) (height S) j
    have : height S = thinHeight m n k := funext fun i => by
      have h₁ := hlt i j
      have h₂ := bot_le_level (h.add_period' hS) i
      rw [hk] at h₁ hj
      rw [← hj] at h₂
      rw [level] at h₁ h₂
      exact eq_thinHeight h₂ (by linarith)
    exact ⟨k, h.unique (this ▸ (isLift_thinVertex k).height)⟩
  · rintro ⟨k, rfl⟩ i j
    obtain ⟨c, hc⟩ : ∃ c, ∀ i, height (thinVertex hm hn k).north i = thinHeight m n k i + c :=
      ⟨_, (isLift_thinVertex k).height.eq_add h⟩
    have h₁ := level_thinHeight_lt (m := m) (n := n) (k := k) (i := i)
    have h₂ := le_level_thinHeight (m := m) (n := n) (k := k) (i := j)
    rw [show height (thinVertex hm hn k).north = fun i => thinHeight m n k i + c from funext hc,
      level_add_const, level_add_const]
    linarith

/-- Each cube contains exactly two very thin fronts, and these are opposite vertices: in one of them
all corners are in the southeastern position, in the other one in the northwestern position. -/
theorem isVeryThin_iff_of_mem_members {S : Finset (ZMod (m + n))}
    (hS : S ∈ (thinCube hm hn k).members) : IsVeryThin S ↔
      S = flipAt (thinCube hm hn k).north (thinCube hm hn k).corners ∨
        S = (thinCube hm hn k).north := by
  have hcard := Flip.card_of_mem_members hS
  rw [isVeryThin_iff hm hn hcard, flipAt_thinCube, north_thinCube]
  constructor
  · rintro ⟨l, rfl⟩
    rw [← vertex_le_iff hcard, ← thinVertex_eq_vertex, thinVertex_le_thinCube_iff] at hS
    exact hS.imp (congrArg Flip.north) (congrArg Flip.north)
  · rintro (h | h)
    exacts [⟨_, h⟩, ⟨_, h⟩]

/-! ### Proposition 20.20 -/

omit [NeZero (m + n)] in
theorem two_le_div (hm : 0 < m) (hn : 0 < n) : 2 ≤ (m + n) / m.gcd n := by
  rw [Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_left n hm)]
  have := Nat.gcd_le_left n hm
  have := Nat.gcd_le_right m hn
  omega

theorem exists_zmod_family {α : Type*} {K : ℕ} {f : ℤ → α}
    (h : ∀ k l : ℤ, f k = f l ↔ (k : ZMod K) = l) :
    ∃ f' : ZMod K → α, Function.Injective f' ∧ ∀ k : ℤ, f' k = f k := by
  have h₁ : ∀ k : ℤ, f ((k : ZMod K).cast) = f k := fun k => (h _ _).2 (by simp)
  refine ⟨fun z => f z.cast, fun z w hzw => ?_, h₁⟩
  simpa using (h _ _).1 hzw

/-- **The complex of the thin flips is a garland of cubes** (Kozlov, Proposition 20.20). For
`n > m (g - 1)`, in the form `m g < m + n`, there are cubes `Q i` and vertices `v i`, both indexed
by the residue classes modulo `(m + n) / gcd(m, n)`, with the following properties. The complex
consists of the faces of the cubes `Q i`; the cubes are different and have dimension `gcd(m, n)`;
the vertices `v i` and `v (i + 1)` are different, and they are the opposite vertices of `Q i` in
which all corners are in the southeastern and in the northwestern position; and different cubes
`Q i` and `Q j` have at most a common end vertex, namely `v (i + 1)` for `j = i + 1` and `v i` for
`i = j + 1`. -/
theorem exists_garland (hm : 0 < m) (hn : 0 < n) (hg : m * g < m + n) :
    ∃ Q v : ZMod ((m + n) / m.gcd n) → Flip m n,
      Function.Injective Q ∧ Function.Injective v ∧
      (∀ F, F ∈ thinComplex m n g ↔ ∃ i, F ≤ Q i) ∧
      (∀ i, (Q i).dim = m.gcd n) ∧ (∀ i, (v i).dim = 0) ∧
      (∀ i, (v i).north = flipAt (Q i).north (Q i).corners ∧ (v (i + 1)).north = (Q i).north) ∧
      (∀ i, v i ≤ Q i ∧ v (i + 1) ≤ Q i) ∧
      ∀ i j F, i ≠ j → F ≤ Q i → F ≤ Q j →
        (F = v (i + 1) ∧ j = i + 1) ∨ (F = v i ∧ i = j + 1) := by
  obtain ⟨Q, hQ, hQ'⟩ := exists_zmod_family fun k l => thinCube_eq_iff (hm := hm) (hn := hn)
    (k := k) (l := l)
  obtain ⟨v, hv, hv'⟩ := exists_zmod_family fun k l => thinVertex_eq_iff (hm := hm) (hn := hn)
    (k := k) (l := l)
  have hv₁ : ∀ k : ℤ, v (k + 1) = thinVertex hm hn (k + 1) := fun k => by
    rw [← hv', Int.cast_add, Int.cast_one]
  refine ⟨Q, v, hQ, hv, fun F => ?_, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_, ?_⟩
  · rw [mem_thinComplex_iff hm hn hg]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by rwa [hQ']⟩
    · rintro ⟨z, hz⟩
      obtain ⟨k, rfl⟩ := exists_int z
      exact ⟨k, by rwa [hQ'] at hz⟩
  · obtain ⟨k, rfl⟩ := exists_int z
    rw [hQ', dim_thinCube]
  · obtain ⟨k, rfl⟩ := exists_int z
    rw [hv', dim_thinVertex]
  · obtain ⟨k, rfl⟩ := exists_int z
    rw [hv₁, hv', hQ', flipAt_thinCube, north_thinCube]
    exact ⟨rfl, rfl⟩
  · obtain ⟨k, rfl⟩ := exists_int z
    rw [hv₁, hv', hQ']
    exact ⟨thinVertex_le_thinCube k, thinVertex_succ_le_thinCube k⟩
  · intro z w F hne hz hw
    obtain ⟨k, rfl⟩ := exists_int z
    obtain ⟨l, rfl⟩ := exists_int w
    rw [hQ'] at hz hw
    rcases eq_thinVertex_of_le_of_le hz hw fun h => hne (by rwa [thinCube_eq_iff] at h)
      with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · refine Or.inl ⟨by rw [hv₁, h₁], ?_⟩
      rw [thinCube_eq_iff] at h₂
      simpa using h₂
    · refine Or.inr ⟨by rw [hv', h₁], ?_⟩
      rw [thinCube_eq_iff] at h₂
      simpa using h₂

/-- The number of the maximal cells of the complex of the thin flips is `(m + n) / gcd(m, n)`. -/
theorem ncard_maximal_thinComplex (hm : 0 < m) (hn : 0 < n) (hg : m * g < m + n) :
    {F | Maximal (· ∈ thinComplex m n g) F}.ncard = (m + n) / m.gcd n := by
  obtain ⟨Q, hQ, hQ'⟩ := exists_zmod_family fun k l => thinCube_eq_iff (hm := hm) (hn := hn)
    (k := k) (l := l)
  have hset : {F | Maximal (· ∈ thinComplex m n g) F} = Set.range Q := by
    ext F
    constructor
    · rintro ⟨h₁, h₂⟩
      obtain ⟨k, hk⟩ := (mem_thinComplex_iff hm hn hg).1 h₁
      have h₃ := h₂ ((mem_thinComplex_iff hm hn hg).2 ⟨k, le_rfl⟩) hk
      exact ⟨k, (hQ' k).trans (le_antisymm h₃ hk)⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨k, rfl⟩ := exists_int z
      rw [hQ']
      refine ⟨(mem_thinComplex_iff hm hn hg).2 ⟨k, le_rfl⟩, fun G hG hle => ?_⟩
      obtain ⟨l, hl⟩ := (mem_thinComplex_iff hm hn hg).1 hG
      rwa [thinCube_le_iff.1 (hle.trans hl)]
  rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ hQ, Set.ncard_univ, Nat.card_zmod]

/-- There are exactly `(m + n) / gcd(m, n)` very thin fronts. -/
theorem ncard_isVeryThin (hm : 0 < m) (hn : 0 < n) :
    {S : Finset (ZMod (m + n)) | #S = m ∧ IsVeryThin S}.ncard = (m + n) / m.gcd n := by
  obtain ⟨v, hv, hv'⟩ := exists_zmod_family fun k l => thinVertex_eq_iff (hm := hm) (hn := hn)
    (k := k) (l := l)
  have hset : {S : Finset (ZMod (m + n)) | #S = m ∧ IsVeryThin S} =
      Set.range fun z => (v z).north := by
    ext S
    constructor
    · rintro ⟨h₁, h₂⟩
      obtain ⟨k, rfl⟩ := (isVeryThin_iff hm hn h₁).1 h₂
      exact ⟨k, by simp only [hv']⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨k, rfl⟩ := exists_int z
      simp only [hv']
      exact ⟨Flip.card_north _, (isVeryThin_iff hm hn (Flip.card_north _)).2 ⟨k, rfl⟩⟩
  rw [hset, ← Set.image_univ, Set.ncard_image_of_injective, Set.ncard_univ, Nat.card_zmod]
  intro z w h
  refine hv ?_
  obtain ⟨k, rfl⟩ := exists_int z
  obtain ⟨l, rfl⟩ := exists_int w
  simp only [hv'] at h ⊢
  exact Flip.ext h (by rw [thinVertex_corners, thinVertex_corners])

/-- **The width of a very thin front depends only on `m` and `n`**: it is
`√2 (m + n - gcd(m, n)) / (m + n)`. -/
theorem frontWidth_of_isVeryThin (hm : 0 < m) (hn : 0 < n) {S : Finset (ZMod (m + n))}
    (hS : #S = m) (h : IsVeryThin S) :
    frontWidth S = √2 * (((m + n : ℕ) - m.gcd n : ℤ) / (m + n : ℕ)) := by
  obtain ⟨k, rfl⟩ := (isVeryThin_iff hm hn hS).1 h
  have hk := (isLift_thinVertex (hm := hm) (hn := hn) k).height
  have hp := hk.add_period' hS
  have htop : top m n (thinHeight m n k) = m.gcd n * (k - 1) + (m + n : ℕ) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨i, hi⟩ := exists_level_eq_top m n (thinHeight m n k)
      exact hi ▸ level_thinHeight_le
    · obtain ⟨i, x, hx⟩ := exists_dvd (m := m) (n := n) (k - 1)
      have h₁ := gcd_le_add (m := m) (n := n)
      have h₂ := gcd_pos_int (m := m) (n := n)
      have h₃ : x + 1 = thinHeight m n k i := eq_thinHeight (by linarith) (by linarith)
      refine le_trans (le_of_eq ?_) (level_le_top hp i)
      rw [level, ← h₃]
      linarith
  have hbot : bot m n (thinHeight m n k) = m.gcd n * k := by
    refine le_antisymm ?_ ?_
    · obtain ⟨i, hi⟩ := exists_level_thinHeight_eq m n k
      exact (bot_le_level hp i).trans_eq hi
    · obtain ⟨i, hi⟩ := exists_level_eq_bot m n (thinHeight m n k)
      exact hi ▸ le_level_thinHeight
  rw [frontWidth_eq hk, htop, hbot]
  push_cast
  ring

end Cubes

end TopComb.TorusFront
