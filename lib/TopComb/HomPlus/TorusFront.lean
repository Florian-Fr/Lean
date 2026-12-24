module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Torus fronts and their flips

A torus front with `m` northbound and `n` eastbound edges is a closed path in the torus that is the
quotient of the plane by the translations by `(-1, 1)` and `(n, m)`; it is the image of a grid path
from `(0, 0)` to `(n, m)`, see `TopComb.HomPlus.TorusFrontPath`. The edges and the vertices of a
front are numbered by the residue classes modulo `m + n`, where the edge `i` leads from the vertex
`i` to the vertex `i + 1`, and the front is given by the set of its northbound edges.

* `IsNW`, `IsSE`: northwestern and southeastern sharp corners.
* `flipAt S K`: the front that arises from `S` if the northwestern corners in `K` are replaced by
  southeastern corners.
* `IsHeight S b`: the function `b : ℤ → ℤ` gives the second coordinates of the vertices of a
  periodic continuation of the front `S`.
* `Flip m n`: the flips of torus fronts, with their partial order; `Flip.members`: the fronts that
  belong to a flip.
* `Flip.IsLift F a b`: flips are intervals `a ≤ b` of height functions, up to a common translation.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.4.2,
  pp. 360–361.
-/

@[expose] public section

open Finset

namespace TopComb.TorusFront

/-! ### Sharp corners and flips of sets of edges -/

section Words

variable {N : ℕ} {S K : Finset (ZMod N)} {i e : ZMod N}

/-- **A northwestern sharp corner**: the vertex `i` is entered by a northbound edge and exited by an
eastbound edge. Here `S` is the set of northbound edges, and the edge `i` leads from the vertex `i`
to the vertex `i + 1`. -/
def IsNW (S : Finset (ZMod N)) (i : ZMod N) : Prop := i - 1 ∈ S ∧ i ∉ S

/-- **A southeastern sharp corner**: the vertex `i` is entered by an eastbound edge and exited by a
northbound edge. -/
def IsSE (S : Finset (ZMod N)) (i : ZMod N) : Prop := i - 1 ∉ S ∧ i ∈ S

instance : Decidable (IsNW S i) := inferInstanceAs (Decidable (_ ∧ _))

instance : Decidable (IsSE S i) := inferInstanceAs (Decidable (_ ∧ _))

/-- The set of northbound edges after the northwestern sharp corners in `K` are replaced by
southeastern sharp corners: for each `i ∈ K` the northbound edge `i - 1` is replaced by `i`. -/
def flipAt (S K : Finset (ZMod N)) : Finset (ZMod N) := S \ K.image (· - 1) ∪ K

theorem mem_flipAt : e ∈ flipAt S K ↔ (e ∈ S ∧ e + 1 ∉ K) ∨ e ∈ K := by
  have : e ∈ K.image (· - 1) ↔ e + 1 ∈ K := by
    rw [mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rwa [sub_add_cancel]
    · exact fun h => ⟨_, h, add_sub_cancel_right _ _⟩
  rw [flipAt, mem_union, mem_sdiff, this]

@[simp]
theorem flipAt_empty (S : Finset (ZMod N)) : flipAt S ∅ = S := by
  ext e
  simp [mem_flipAt]

end Words

/-! ### Periodic functions on the integers -/

section Periodic

variable {N : ℕ} {α : Type*} {g : ℤ → α}

theorem eq_of_intCast_eq (hg : ∀ i, g (i + N) = g i) {i j : ℤ} (h : (i : ZMod N) = j) :
    g i = g j := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub i j N).1 h
  obtain rfl : j = i + k * N := by linarith
  exact ((show Function.Periodic g (N : ℤ) from hg).int_mul k i).symm

/-- The residue classes with a given `N`-periodic property. -/
def classes [NeZero N] (p : ℤ → Prop) [DecidablePred p] : Finset (ZMod N) :=
  univ.filter fun z => p z.val

theorem intCast_mem_classes [NeZero N] {p : ℤ → Prop} [DecidablePred p]
    (hp : ∀ i, p (i + N) ↔ p i) {i : ℤ} : (i : ZMod N) ∈ classes p ↔ p i := by
  rw [classes, mem_filter, and_iff_right (mem_univ _)]
  exact iff_of_eq (eq_of_intCast_eq (g := p) (fun i => propext (hp i)) (by simp))

theorem exists_int (z : ZMod N) : ∃ i : ℤ, (i : ZMod N) = z := ZMod.intCast_surjective z

end Periodic

/-! ### Height functions -/

section Steps

variable {N : ℕ} {S : Finset (ZMod N)} {b b' : ℤ → ℤ}

/-- The function `b` is **a height function** of the set `S` of northbound edges: `b i` is the
second coordinate of the vertex `i` of a grid path that is continued periodically. The first
coordinate of the vertex is `i - b i`. -/
def IsHeight (S : Finset (ZMod N)) (b : ℤ → ℤ) : Prop :=
  ∀ i : ℤ, b (i + 1) = b i + if (i : ZMod N) ∈ S then 1 else 0

theorem exists_isHeight (S : Finset (ZMod N)) : ∃ b, IsHeight S b ∧ b 0 = 0 := by
  let s : ℤ → ℤ := fun i => if (i : ZMod N) ∈ S then 1 else 0
  refine ⟨fun i => ∑ j ∈ Ico 0 i, s j - ∑ j ∈ Ico i 0, s j, fun i => ?_, by simp⟩
  change _ = _ + s i
  rcases le_or_gt 0 i with h | h
  · have h₁ : Ico (0 : ℤ) (i + 1) = insert i (Ico 0 i) := by ext; simp; omega
    have h₂ : Ico (i + 1) (0 : ℤ) = ∅ := by ext; simp; omega
    have h₃ : Ico i (0 : ℤ) = ∅ := by ext; simp; omega
    simp only [h₁, h₂, h₃]
    rw [sum_insert (by simp)]
    ring
  · have h₁ : Ico i (0 : ℤ) = insert i (Ico (i + 1) 0) := by ext; simp; omega
    have h₂ : Ico (0 : ℤ) (i + 1) = ∅ := by ext; simp; omega
    have h₃ : Ico (0 : ℤ) i = ∅ := by ext; simp; omega
    simp only [h₁, h₂, h₃]
    rw [sum_insert (by simp)]
    simp

namespace IsHeight

theorem add_const (h : IsHeight S b) (k : ℤ) : IsHeight S fun i => b i + k := fun i => by
  have := h i
  simp only [this]
  ring

theorem eq_add (h : IsHeight S b) (h' : IsHeight S b') (i : ℤ) : b' i = b i + (b' 0 - b 0) := by
  induction i using Int.induction_on with
  | zero => ring
  | succ i ih => rw [h, h', ih]; ring
  | pred i ih =>
    have h₁ := h (-i - 1)
    have h₂ := h' (-i - 1)
    rw [sub_add_cancel] at h₁ h₂
    linarith

theorem add_natCast (h : IsHeight S b) (i : ℤ) (k : ℕ) :
    b (i + k) = b i + ∑ j ∈ range k, if ((i + j : ℤ) : ZMod N) ∈ S then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ← add_assoc, ← ih, ← h, Nat.cast_succ, add_assoc]

/-- Height functions are periodic up to the number of northbound edges. -/
theorem add_period [NeZero N] (h : IsHeight S b) (i : ℤ) : b (i + N) = b i + #S := by
  rw [h.add_natCast]
  have h₁ : ∑ j ∈ range N, (if ((i + j : ℤ) : ZMod N) ∈ S then 1 else 0 : ℤ) =
      ∑ z : ZMod N, if z ∈ S then 1 else 0 := by
    refine sum_nbij' (fun j => ((i + j : ℤ) : ZMod N)) (fun z => (z - i).val) (by simp)
      (fun z _ => mem_range.2 (ZMod.val_lt _)) (fun j hj => ?_) (fun z _ => ?_) (by simp)
    · simp only [Int.cast_add, Int.cast_natCast, add_sub_cancel_left]
      exact ZMod.val_cast_of_lt (mem_range.1 hj)
    · simp
  rw [h₁]
  simp

theorem le_succ (h : IsHeight S b) (i : ℤ) : b i ≤ b (i + 1) := by
  rw [h]; split_ifs <;> omega

theorem succ_le (h : IsHeight S b) (i : ℤ) : b (i + 1) ≤ b i + 1 := by
  rw [h]; split_ifs <;> omega

theorem mono (h : IsHeight S b) : Monotone b := monotone_int_of_le_succ h.le_succ

theorem mem_iff (h : IsHeight S b) (i : ℤ) : (i : ZMod N) ∈ S ↔ b (i + 1) = b i + 1 := by
  rw [h]; split_ifs with h' <;> simp [h']

theorem notMem_iff (h : IsHeight S b) (i : ℤ) : (i : ZMod N) ∉ S ↔ b (i + 1) = b i := by
  rw [h]; split_ifs with h' <;> simp [h']

/-- A height function determines the set of northbound edges. -/
theorem unique {S' : Finset (ZMod N)} (h : IsHeight S b) (h' : IsHeight S' b) : S = S' := by
  ext z
  obtain ⟨i, rfl⟩ := exists_int z
  rw [h.mem_iff, h'.mem_iff]

end IsHeight

/-- A periodic function with steps `0` and `1` is a height function. -/
theorem exists_isHeight_of_steps [NeZero N] {m : ℕ} (hp : ∀ i, b (i + N) = b i + m)
    (h₁ : ∀ i, b i ≤ b (i + 1)) (h₂ : ∀ i, b (i + 1) ≤ b i + 1) :
    ∃ S : Finset (ZMod N), IsHeight S b ∧ #S = m := by
  have hS : IsHeight (N := N) (classes fun i => b (i + 1) = b i + 1) b := fun i => by
    have h := intCast_mem_classes (N := N) (p := fun i => b (i + 1) = b i + 1) (i := i) fun i => by
      rw [add_right_comm, hp, hp]
      omega
    have := h₁ i
    have := h₂ i
    split_ifs with h' <;> rw [h] at h' <;> omega
  refine ⟨_, hS, ?_⟩
  have := hS.add_period 0
  rw [hp] at this
  omega

end Steps

/-! ### Flips -/

variable {m n g : ℕ}

/-- **A flip of an `(m, n)`-torus front**, that is, a cell of the cubical complex of torus fronts
with `m` northbound and `n` eastbound edges. The edges and the vertices of a front are numbered by
the residue classes modulo `m + n`; the edge `i` leads from the vertex `i` to the vertex `i + 1`.
A flip consists of a front, given by its set `north` of northbound edges, and of a set `corners` of
sharp corners of this front that may be flipped. The front is chosen so that all these corners are
northwestern; they are noninterfering by `Flip.add_one_notMem_corners`. -/
@[ext]
structure Flip (m n : ℕ) where
  /-- The set of northbound edges of the front in which all corners of the flip are in the
  northwestern position. -/
  north : Finset (ZMod (m + n))
  /-- There are `m` northbound edges. -/
  card_north : #north = m
  /-- The corners of the flip. -/
  corners : Finset (ZMod (m + n))
  /-- The corners of the flip are northwestern sharp corners of the front. -/
  isNW : ∀ i ∈ corners, IsNW north i

namespace Flip

variable {F G H : Flip m n} {a b a' b' c : ℤ → ℤ}

instance : DecidableEq (Flip m n) := fun F G =>
  decidable_of_iff (F.north = G.north ∧ F.corners = G.corners) Flip.ext_iff.symm

/-- The elementary flips of a flip do not interfere with each other. -/
theorem add_one_notMem_corners {i : ZMod (m + n)} (h : i ∈ F.corners) : i + 1 ∉ F.corners :=
  fun h' => (F.isNW i h).2 (by simpa using (F.isNW _ h').1)

/-- **The members of a flip**: the fronts that arise if one of the two positions is chosen for each
corner of the flip. -/
def members (F : Flip m n) : Finset (Finset (ZMod (m + n))) :=
  F.corners.powerset.image (flipAt F.north)

theorem mem_members {S : Finset (ZMod (m + n))} :
    S ∈ F.members ↔ ∃ K ⊆ F.corners, flipAt F.north K = S := by
  simp [members]

/-- The flip `F` is a face of the flip `G` if the corners of `F` are corners of `G` and the front of
`F` arises from the front of `G` by the choice of the southeastern position for some of the other
corners of `G`. -/
instance : LE (Flip m n) :=
  ⟨fun F G => F.corners ⊆ G.corners ∧
    ∃ K ⊆ G.corners, Disjoint K F.corners ∧ F.north = flipAt G.north K⟩

theorem le_def : F ≤ G ↔ F.corners ⊆ G.corners ∧
    ∃ K ⊆ G.corners, Disjoint K F.corners ∧ F.north = flipAt G.north K := Iff.rfl

/-! ### Flips as intervals of height functions -/

/-- **A lift** of the flip `F` consists of the height functions `a ≤ b` of the two members of `F` in
which all corners are in the southeastern and in the northwestern position. -/
structure IsLift (F : Flip m n) (a b : ℤ → ℤ) : Prop where
  /-- The function `b` is a height function of the front `F.north`. -/
  height : IsHeight F.north b
  /-- The function `a` arises from `b` by the flip of all corners. -/
  low (i : ℤ) : a i = b i - if (i : ZMod (m + n)) ∈ F.corners then 1 else 0

theorem exists_isLift (F : Flip m n) : ∃ a b, F.IsLift a b := by
  obtain ⟨b, hb, -⟩ := exists_isHeight F.north
  exact ⟨_, b, hb, fun _ => rfl⟩

namespace IsLift

theorem add_const (h : F.IsLift a b) (k : ℤ) : F.IsLift (fun i => a i + k) fun i => b i + k :=
  ⟨h.height.add_const k, fun i => by simp only [h.low i]; ring⟩

theorem le (h : F.IsLift a b) (i : ℤ) : a i ≤ b i := by
  rw [h.low]; split_ifs <;> omega

theorem le_add_one (h : F.IsLift a b) (i : ℤ) : b i ≤ a i + 1 := by
  rw [h.low]; split_ifs <;> omega

theorem mem_corners (h : F.IsLift a b) (i : ℤ) :
    (i : ZMod (m + n)) ∈ F.corners ↔ a i = b i - 1 := by
  rw [h.low]; split_ifs with h'
  · simp [h']
  · simp only [h', false_iff]
    omega

theorem notMem_corners (h : F.IsLift a b) (i : ℤ) :
    (i : ZMod (m + n)) ∉ F.corners ↔ a i = b i := by
  rw [h.low]; split_ifs with h' <;> simp [h']

theorem high_le_low_succ (h : F.IsLift a b) (i : ℤ) : b i ≤ a (i + 1) := by
  rw [h.low]
  split_ifs with h'
  · have := (F.isNW _ h').1
    rw [Int.cast_add, Int.cast_one, add_sub_cancel_right, h.height.mem_iff] at this
    omega
  · simpa using h.height.le_succ i

theorem high_succ_le_low (h : F.IsLift a b) (i : ℤ) : b (i + 1) ≤ a i + 1 := by
  rw [h.low]
  split_ifs with h'
  · have := (h.height.notMem_iff i).1 (F.isNW _ h').2
    omega
  · simpa using h.height.succ_le i

variable [NeZero (m + n)]

theorem high_add (h : F.IsLift a b) (i : ℤ) : b (i + (m + n : ℕ)) = b i + m := by
  rw [h.height.add_period, F.card_north]

theorem low_add (h : F.IsLift a b) (i : ℤ) : a (i + (m + n : ℕ)) = a i + m := by
  rw [h.low, h.low, h.high_add, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
  ring

omit [NeZero (m + n)] in
/-- Two lifts of a flip differ by a translation. -/
theorem eq_add (h : F.IsLift a b) (h' : F.IsLift a' b') :
    ∃ k, a' = (fun i => a i + k) ∧ b' = fun i => b i + k := by
  have := h.height.eq_add h'.height
  refine ⟨b' 0 - b 0, funext fun i => ?_, funext this⟩
  rw [h.low, h'.low, this]
  ring

omit [NeZero (m + n)] in
/-- A lift determines the flip. -/
theorem unique (h : F.IsLift a b) (h' : G.IsLift a b) : F = G := by
  refine Flip.ext (h.height.unique h'.height) (Finset.ext fun z => ?_)
  obtain ⟨i, rfl⟩ := exists_int z
  rw [h.mem_corners, h'.mem_corners]

end IsLift

/-- **Flips are intervals of height functions.** Let `a ≤ b` be periodic functions such that all
functions between them have steps `0` and `1`. Then `(a, b)` is a lift of a flip. -/
theorem exists_flip_isLift [NeZero (m + n)] (hb : ∀ i, b (i + (m + n : ℕ)) = b i + m)
    (ha : ∀ i, a (i + (m + n : ℕ)) = a i + m) (hab : ∀ i, a i ≤ b i) (h₁ : ∀ i, b i ≤ a (i + 1))
    (h₂ : ∀ i, b (i + 1) ≤ a i + 1) : ∃ F : Flip m n, F.IsLift a b := by
  obtain ⟨S, hS, hm⟩ := exists_isHeight_of_steps hb (fun i => (h₁ i).trans (hab _))
    fun i => (h₂ i).trans (by linarith [hab i])
  have hJ : ∀ i : ℤ, (i : ZMod (m + n)) ∈ classes (fun i => a i ≠ b i) ↔ a i ≠ b i := fun i =>
    intCast_mem_classes fun i => by rw [ha, hb]; omega
  refine ⟨⟨S, hm, classes fun i => a i ≠ b i, fun z hz => ?_⟩, hS, fun i => ?_⟩
  · obtain ⟨i, rfl⟩ := exists_int z
    rw [hJ] at hz
    have h₃ := hab i
    have h₄ := h₁ (i - 1)
    have h₅ := h₂ i
    have h₆ := hS.succ_le (i - 1)
    have h₇ := hS.le_succ i
    rw [sub_add_cancel] at h₄ h₆
    refine ⟨?_, (hS.notMem_iff i).2 (by omega)⟩
    have := (hS.mem_iff (i - 1)).2 (by rw [sub_add_cancel]; omega)
    simpa using this
  · have h₃ := hab i
    have h₄ := (h₁ i).trans (hab _)
    have h₅ := h₂ i
    change a i = b i - if (i : ZMod (m + n)) ∈ classes (fun i => a i ≠ b i) then 1 else 0
    split_ifs with h <;> rw [hJ] at h <;> omega

/-! ### Members as height functions -/

/-- The height function of a member of a flip. -/
theorem IsLift.isHeight_flipAt (h : F.IsLift a b) {K : Finset (ZMod (m + n))}
    (hK : K ⊆ F.corners) :
    IsHeight (flipAt F.north K) fun i => b i - if (i : ZMod (m + n)) ∈ K then 1 else 0 := by
  intro i
  have h₁ := h.height i
  have h₂ := F.isNW (i : ZMod (m + n))
  have h₃ := F.isNW ((i + 1 : ℤ) : ZMod (m + n))
  rw [Int.cast_add, Int.cast_one, IsNW, add_sub_cancel_right] at h₃
  have h₄ := F.add_one_notMem_corners (i := (i : ZMod (m + n)))
  have h₅ := @hK (i : ZMod (m + n))
  have h₆ := @hK ((i : ZMod (m + n)) + 1)
  simp only [mem_flipAt, Int.cast_add, Int.cast_one, h₁]
  by_cases hi : (i : ZMod (m + n)) ∈ K
  · have h₇ : (i : ZMod (m + n)) + 1 ∉ K := fun h => h₄ (h₅ hi) (h₆ h)
    simp [hi, h₇, (h₂ (h₅ hi)).2]
  · by_cases hi' : (i : ZMod (m + n)) + 1 ∈ K
    · simp [hi, hi', (h₃ (h₆ hi')).1]
    · simp [hi, hi']

/-- The periodic functions between the two functions of a lift are given by sets of corners. -/
theorem IsLift.exists_subset [NeZero (m + n)] (h : F.IsLift a b)
    (hc : ∀ i, c (i + (m + n : ℕ)) = c i + m) (hac : ∀ i, a i ≤ c i) (hcb : ∀ i, c i ≤ b i) :
    ∃ K ⊆ F.corners, c = fun i => b i - if (i : ZMod (m + n)) ∈ K then 1 else 0 := by
  have hK : ∀ i : ℤ, (i : ZMod (m + n)) ∈ classes (fun i => c i ≠ b i) ↔ c i ≠ b i := fun i =>
    intCast_mem_classes fun i => by rw [hc, h.high_add]; omega
  refine ⟨classes fun i => c i ≠ b i, fun z hz => ?_, funext fun i => ?_⟩
  · obtain ⟨i, rfl⟩ := exists_int z
    rw [hK] at hz
    by_contra h'
    rw [h.notMem_corners] at h'
    exact hz (le_antisymm (hcb i) (h' ▸ hac i))
  · have h₁ := hac i
    have h₂ := hcb i
    have h₃ := h.le_add_one i
    split_ifs with h' <;> rw [hK] at h' <;> omega

/-- **The members of a flip are the height functions between the two functions of a lift.** -/
theorem IsLift.mem_members_iff [NeZero (m + n)] (h : F.IsLift a b) {S : Finset (ZMod (m + n))} :
    S ∈ F.members ↔ ∃ c, IsHeight S c ∧ (∀ i, c (i + (m + n : ℕ)) = c i + m) ∧
      (∀ i, a i ≤ c i) ∧ ∀ i, c i ≤ b i := by
  rw [mem_members]
  constructor
  · rintro ⟨K, hK, rfl⟩
    refine ⟨_, h.isHeight_flipAt hK, fun i => ?_, fun i => ?_, fun i => ?_⟩
    · rw [h.high_add, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
      ring
    · rw [h.low]
      have := @hK i
      split_ifs <;> simp_all
    · split_ifs <;> omega
  · rintro ⟨c, hS, hc, hac, hcb⟩
    obtain ⟨K, hK, rfl⟩ := h.exists_subset hc hac hcb
    exact ⟨K, hK, (h.isHeight_flipAt hK).unique hS⟩

theorem card_of_mem_members [NeZero (m + n)] {S : Finset (ZMod (m + n))} (h : S ∈ F.members) :
    #S = m := by
  obtain ⟨a, b, hF⟩ := F.exists_isLift
  obtain ⟨c, hS, hc, -⟩ := hF.mem_members_iff.1 h
  have h₁ := hS.add_period 0
  rw [hc] at h₁
  omega

/-! ### The order of the flips -/

theorem IsLift.exists_below (h : G.IsLift a' b') (hle : F ≤ G) :
    ∃ a b, F.IsLift a b ∧ (∀ i, a' i ≤ a i) ∧ ∀ i, b i ≤ b' i := by
  obtain ⟨hJ, K, hK, hd, hS⟩ := hle
  refine ⟨_, _, ⟨hS ▸ h.isHeight_flipAt hK, fun _ => rfl⟩, fun i => ?_, fun i => ?_⟩
  · rw [h.low]
    have h₁ := @hJ i
    have h₂ := @hK i
    have h₃ : (i : ZMod (m + n)) ∈ K → (i : ZMod (m + n)) ∉ F.corners := fun h =>
      Finset.disjoint_left.1 hd h
    split_ifs <;> simp_all
  · split_ifs <;> omega

theorem IsLift.exists_above (h : F.IsLift a b) (hle : F ≤ G) :
    ∃ a' b', G.IsLift a' b' ∧ (∀ i, a' i ≤ a i) ∧ ∀ i, b i ≤ b' i := by
  obtain ⟨a', b', h'⟩ := G.exists_isLift
  obtain ⟨a₁, b₁, h₁, h₂, h₃⟩ := h'.exists_below hle
  obtain ⟨k, rfl, rfl⟩ := h₁.eq_add h
  exact ⟨_, _, h'.add_const k, fun i => by linarith [h₂ i], fun i => by linarith [h₃ i]⟩

variable [NeZero (m + n)]

/-- **The order of the flips is the inclusion of intervals.** -/
theorem IsLift.le_of (h : F.IsLift a b) (h' : G.IsLift a' b') (ha : ∀ i, a' i ≤ a i)
    (hb : ∀ i, b i ≤ b' i) : F ≤ G := by
  obtain ⟨K, hK, hbK⟩ := h'.exists_subset h.high_add (fun i => (ha i).trans (h.le i)) hb
  refine ⟨fun z hz => ?_, K, hK, Finset.disjoint_left.2 fun z hz hz' => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := exists_int z
    rw [h.mem_corners] at hz
    rw [h'.mem_corners]
    linarith [ha i, hb i, h'.le_add_one i]
  · obtain ⟨i, rfl⟩ := exists_int z
    rw [h.mem_corners] at hz'
    have h₁ := congrFun hbK i
    rw [ite_eq_left hz] at h₁
    linarith [ha i, h'.le_add_one i]
  · exact (hbK ▸ h.height).unique (h'.isHeight_flipAt hK)

omit [NeZero (m + n)] in
/-- Two lifts of a flip inside the lift of one flip are equal. -/
theorem IsLift.eq_of_between (h : G.IsLift a' b') (h₁ : F.IsLift a b) {k : ℤ}
    (ha : ∀ i, a' i ≤ a i) (hb : ∀ i, b i ≤ b' i) (hak : ∀ i, a' i ≤ a i + k)
    (hbk : ∀ i, b i + k ≤ b' i) : k = 0 := by
  by_contra hk
  -- all vertices of `G` would be corners
  have key : ∀ i : ℤ, (i : ZMod (m + n)) ∈ G.corners := fun i => by
    rw [h.mem_corners]
    have := h.le_add_one i
    have := h₁.le i
    have := ha i
    have := hb i
    have := hak i
    have := hbk i
    omega
  have := key 1
  rw [Int.cast_one, ← zero_add (1 : ZMod (m + n))] at this
  exact G.add_one_notMem_corners (by simpa using key 0) this

instance : PartialOrder (Flip m n) where
  le_refl F := ⟨subset_rfl, ∅, empty_subset _, disjoint_empty_left _, (flipAt_empty _).symm⟩
  le_trans F G H h₁ h₂ := by
    obtain ⟨a, b, hG⟩ := G.exists_isLift
    obtain ⟨a₁, b₁, hF, h₃, h₄⟩ := hG.exists_below h₁
    obtain ⟨a₂, b₂, hH, h₅, h₆⟩ := hG.exists_above h₂
    exact hF.le_of hH (fun i => (h₅ i).trans (h₃ i)) fun i => (h₄ i).trans (h₆ i)
  le_antisymm F G h₁ h₂ := by
    obtain ⟨a, b, hG⟩ := G.exists_isLift
    obtain ⟨a₁, b₁, hF, h₃, h₄⟩ := hG.exists_below h₁
    obtain ⟨a₂, b₂, hG', h₅, h₆⟩ := hF.exists_below h₂
    obtain ⟨k, rfl, rfl⟩ := hG.eq_add hG'
    obtain rfl := hG.eq_of_between hG (fun _ => le_rfl) (fun _ => le_rfl)
      (fun i => (h₃ i).trans (h₅ i)) fun i => (h₆ i).trans (h₄ i)
    obtain rfl : a₁ = a := funext fun i => le_antisymm (by simpa using h₅ i) (h₃ i)
    obtain rfl : b₁ = b := funext fun i => le_antisymm (h₄ i) (by simpa using h₆ i)
    exact hF.unique hG

/-- The order of the faces of a flip is the inclusion of intervals inside a given lift. -/
theorem IsLift.le_iff_of_between (h : H.IsLift a' b') {a₁ b₁ a₂ b₂ : ℤ → ℤ}
    (hF : F.IsLift a₁ b₁) (hG : G.IsLift a₂ b₂) (h₁ : ∀ i, a' i ≤ a₁ i) (h₂ : ∀ i, b₁ i ≤ b' i)
    (h₃ : ∀ i, a' i ≤ a₂ i) (h₄ : ∀ i, b₂ i ≤ b' i) :
    F ≤ G ↔ (∀ i, a₂ i ≤ a₁ i) ∧ ∀ i, b₁ i ≤ b₂ i := by
  refine ⟨fun hle => ?_, fun hle => hF.le_of hG hle.1 hle.2⟩
  obtain ⟨a₃, b₃, hF', h₅, h₆⟩ := hG.exists_below hle
  obtain ⟨k, rfl, rfl⟩ := hF.eq_add hF'
  obtain rfl := h.eq_of_between hF h₁ h₂ (fun i => (h₃ i).trans (h₅ i))
    fun i => (h₆ i).trans (h₄ i)
  exact ⟨by simpa using h₅, by simpa using h₆⟩

end Flip

end TopComb.TorusFront
