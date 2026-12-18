module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Prod.Basic
import Mathlib.Tactic.Group

/-!
# Simple cycles in a three-row grid and their labels

The grid graph on the lattice points `(c, r)` with `r ∈ {0, 1, 2}`, in which the top-row edge from
`(k, 2)` to `(k + 1, 2)` carries a label `y k` in a group (`TopComb.GridCycles.lab`; all other
edges carry `1`). A closed edge path is given by a function `c : ℕ → ℕ × ℕ` and its length `L`,
with `c L = c 0`; it is a simple cycle when its first `L` points are distinct
(`TopComb.GridCycles.IsGridCycle`). The three families of cycles used to realize a presentation:

* `fillerCycle k`, the boundary of the bottom square `[k, k + 1] × [0, 1]`; its product is `1`;
* `blockCycle a d`, `d ≥ 1`, the boundary of the rectangle `[a, a + d] × [0, 2]`; its product is
  `y a ⋯ y (a + d - 1)`, and its last edge is the top edge `a + d - 1`;
* `fingerCycle k e`, `e ≥ 2`, the boundary of the comb made of the bottom strip
  `[k, k + e + 1] × [0, 1]` and the two upper squares over `[k, k + 1]` and `[k + e, k + e + 1]`;
  its product is `y (k + e) * y k`, and its last edge is the top edge `k`.

These are the attaching cycles of the `2`-cells in `Simplicial/PresentationComplex.lean`.
The declarations are in the namespace `TopComb.GridCycles`.
-/

@[expose] public section

namespace TopComb.GridCycles

/-- Closes a goal about grid points by `omega` or by a contradictory hypothesis. -/
macro "grid_omega" : tactic => `(tactic| first | omega | contradiction)

/-- Closes a goal about grid points by `omega` after simplifying pairs and `True`. -/
macro "grid_prop" : tactic =>
  `(tactic| first | grid_omega | (simp only [Prod.mk.injEq, and_true, true_and, true_or, or_true,
    and_self] <;> grid_omega))

/-- Closes an equation of grid points by `omega` on the coordinates. -/
macro "grid_eq" : tactic =>
  `(tactic| first | contradiction | (simp only [Prod.mk.injEq, and_true, true_and] <;> grid_omega))

/-- Points of the grid. -/
abbrev Pt := ℕ × ℕ

/-- Lattice neighbours. -/
def Adj (u v : Pt) : Prop :=
  (u.2 = v.2 ∧ (v.1 = u.1 + 1 ∨ u.1 = v.1 + 1)) ∨ (u.1 = v.1 ∧ (v.2 = u.2 + 1 ∨ u.2 = v.2 + 1))

theorem Adj.symm {u v : Pt} (h : Adj u v) : Adj v u := by
  unfold Adj at *
  omega

theorem Adj.ne {u v : Pt} (h : Adj u v) : u ≠ v := by
  rintro rfl
  unfold Adj at h
  omega

/-- A step of the spanning tree: a vertical edge or an edge of the bottom row. -/
def IsTreeStep (u v : Pt) : Prop :=
  u.1 = v.1 ∨ (u.2 = 0 ∧ v.2 = 0)

section Labels

variable {G : Type*} [Group G] (y : ℕ → G)

/-- The label of the oriented edge `uv`: `y k` along the top edge `k` from left to right, its
inverse from right to left, and `1` otherwise. -/
def lab (u v : Pt) : G :=
  if u.2 = 2 ∧ v.2 = 2 ∧ v.1 = u.1 + 1 then y u.1
  else if u.2 = 2 ∧ v.2 = 2 ∧ u.1 = v.1 + 1 then (y v.1)⁻¹ else 1

theorem lab_self (u : Pt) : lab y u u = 1 := by
  simp [lab]

theorem lab_swap (u v : Pt) : lab y v u = (lab y u v)⁻¹ := by
  unfold lab
  split_ifs <;> first | omega | simp

theorem lab_top (k : ℕ) : lab y (k, 2) (k + 1, 2) = y k := by
  simp [lab]

theorem lab_eq_one_of_ne {u v : Pt} (h : u.2 ≠ 2 ∨ v.2 ≠ 2) : lab y u v = 1 := by
  unfold lab
  split_ifs <;> first | rfl | omega

theorem lab_eq_one_of_treeStep {u v : Pt} (h : IsTreeStep u v) : lab y u v = 1 := by
  unfold lab IsTreeStep at *
  split_ifs <;> first | rfl | omega

/-- The product of the labels along the first `m` steps of `c`. -/
def pathProd (c : ℕ → Pt) (m : ℕ) : G :=
  ((List.range m).map fun i => lab y (c i) (c (i + 1))).prod

@[simp] theorem pathProd_zero (c : ℕ → Pt) : pathProd y c 0 = 1 := rfl

theorem pathProd_succ (c : ℕ → Pt) (m : ℕ) :
    pathProd y c (m + 1) = pathProd y c m * lab y (c m) (c (m + 1)) := by
  simp [pathProd, List.range_succ]

/-- If all labels from step `m` on are `1`, the product is constant from `m` on. -/
theorem pathProd_of_lab_eq_one (c : ℕ → Pt) {m m' : ℕ} (hmm : m ≤ m')
    (h : ∀ i, m ≤ i → i < m' → lab y (c i) (c (i + 1)) = 1) :
    pathProd y c m' = pathProd y c m := by
  induction m', hmm using Nat.le_induction with
  | base => rfl
  | succ m' hm ih =>
    rw [pathProd_succ, h m' hm (Nat.lt_succ_self _), mul_one,
      ih fun i hi hi' => h i hi (Nat.lt_succ_of_lt hi')]

/-- The product of `y a, …, y (a + d - 1)`. -/
def segProd (a d : ℕ) : G :=
  ((List.range d).map fun s => y (a + s)).prod

theorem segProd_succ (a d : ℕ) : segProd y a (d + 1) = segProd y a d * y (a + d) := by
  simp [segProd, List.range_succ]

end Labels

/-! ### Simple cycles -/

/-- A simple cycle of length `L` in the grid `{0, …, N} × {0, 1, 2}`: consecutive points are
neighbours, `c L = c 0`, and the points `c 0, …, c (L - 1)` are distinct. -/
structure IsGridCycle (N : ℕ) (c : ℕ → Pt) (L : ℕ) : Prop where
  three : 3 ≤ L
  range : ∀ i ≤ L, (c i).1 ≤ N ∧ (c i).2 ≤ 2
  adj : ∀ i < L, Adj (c i) (c (i + 1))
  close : c L = c 0
  inj : ∀ i < L, ∀ j < L, c i = c j → i = j

/-! ### The boundaries of the bottom squares -/

/-- The boundary of the square `[k, k + 1] × [0, 1]`, starting at `(k + 1, 1)` and ending with
the edge from `(k, 1)` to `(k + 1, 1)`. -/
def fillerCycle (k : ℕ) (i : ℕ) : Pt :=
  if i = 1 then (k + 1, 0) else if i = 2 then (k, 0) else if i = 3 then (k, 1) else (k + 1, 1)

theorem isGridCycle_fillerCycle {N k : ℕ} (hk : k + 1 ≤ N) :
    IsGridCycle N (fillerCycle k) 4 where
  three := by norm_num
  range i _ := by unfold fillerCycle; split_ifs <;> dsimp only <;> grid_omega
  adj i hi := by
    unfold fillerCycle Adj
    split_ifs <;> dsimp only <;> grid_omega
  close := by simp [fillerCycle]
  inj i hi j hj h := by
    unfold fillerCycle at h
    split_ifs at h <;> simp only [Prod.mk.injEq, and_true, true_and] at h <;> grid_omega

theorem fillerCycle_treeStep (k : ℕ) {i : ℕ} (hi : i < 3) :
    IsTreeStep (fillerCycle k i) (fillerCycle k (i + 1)) := by
  unfold fillerCycle IsTreeStep
  split_ifs <;> dsimp only <;> grid_omega

theorem fillerCycle_last (k : ℕ) : fillerCycle k 3 = (k, 1) ∧ fillerCycle k 4 = (k + 1, 1) := by
  simp [fillerCycle]

/-! ### The boundaries of rectangles -/

/-- The boundary of the rectangle `[a, a + d] × [0, 2]`, `d ≥ 1`: from `(a + d, 2)` down the
right side, left along the bottom row, up the left side and right along the top row, ending with
the top edge `a + d - 1`. -/
def blockCycle (a d : ℕ) (i : ℕ) : Pt :=
  if i = 0 then (a + d, 2) else if i = 1 then (a + d, 1)
  else if i ≤ d + 2 then (a + d - (i - 2), 0) else if i = d + 3 then (a, 1)
  else (a + (i - (d + 4)), 2)

/-- The length of `blockCycle a d`. -/
def blockLen (d : ℕ) : ℕ := 2 * d + 4

theorem isGridCycle_blockCycle {N a d : ℕ} (hd : 1 ≤ d) (hN : a + d ≤ N) :
    IsGridCycle N (blockCycle a d) (blockLen d) where
  three := by unfold blockLen; omega
  range i hi := by
    unfold blockLen at hi
    unfold blockCycle; split_ifs <;> dsimp only <;> grid_omega
  adj i hi := by
    unfold blockLen at hi
    unfold blockCycle Adj
    split_ifs <;> dsimp only <;> grid_omega
  close := by
    unfold blockCycle blockLen
    split_ifs <;> grid_eq
  inj i hi j hj h := by
    unfold blockLen at hi hj
    unfold blockCycle at h
    split_ifs at h <;> simp only [Prod.mk.injEq, and_true, true_and] at h <;> grid_omega

/-- The steps of `blockCycle a d` before the last one are tree steps or top edges
`a + s → a + s + 1` with `s + 1 < d`. -/
theorem blockCycle_step (a d : ℕ) {i : ℕ} (hi : i + 1 < blockLen d) :
    IsTreeStep (blockCycle a d i) (blockCycle a d (i + 1)) ∨
      ∃ s, s + 1 < d ∧ blockCycle a d i = (a + s, 2) ∧ blockCycle a d (i + 1) = (a + s + 1, 2) := by
  unfold blockLen at hi
  unfold blockCycle IsTreeStep
  by_cases h : i + 1 ≤ d + 4
  · left
    split_ifs <;> dsimp only <;> grid_omega
  · right
    refine ⟨i - (d + 4), by omega, ?_, ?_⟩ <;> split_ifs <;> grid_eq

theorem blockCycle_last (a d : ℕ) (hd : 1 ≤ d) :
    blockCycle a d (blockLen d - 1) = (a + (d - 1), 2) ∧
      blockCycle a d (blockLen d) = (a + (d - 1) + 1, 2) := by
  unfold blockCycle blockLen
  constructor <;> split_ifs <;> grid_eq

section Labels

variable {G : Type*} [Group G] (y : ℕ → G)

/-- The labels along `blockCycle a d`: `y (a + s)` at step `d + 4 + s`, and `1` otherwise. -/
theorem lab_blockCycle (a d : ℕ) {i : ℕ} (hi : i < blockLen d) :
    lab y (blockCycle a d i) (blockCycle a d (i + 1)) =
      if d + 4 ≤ i then y (a + (i - (d + 4))) else 1 := by
  unfold blockLen at hi
  split_ifs with h
  · have h1 : blockCycle a d i = (a + (i - (d + 4)), 2) := by
      unfold blockCycle; split_ifs <;> grid_eq
    have h2 : blockCycle a d (i + 1) = (a + (i - (d + 4)) + 1, 2) := by
      unfold blockCycle; split_ifs <;> grid_eq
    rw [h1, h2, lab_top]
  · apply lab_eq_one_of_ne
    unfold blockCycle
    split_ifs <;> dsimp only <;> grid_omega

theorem pathProd_blockCycle (a d : ℕ) {m : ℕ} (hm : m ≤ blockLen d) :
    pathProd y (blockCycle a d) m = if d + 4 ≤ m then segProd y a (m - (d + 4)) else 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pathProd_succ, ih (by omega), lab_blockCycle y a d (by omega)]
    by_cases h1 : d + 4 ≤ m
    · have h1' : d + 4 ≤ m + 1 := by omega
      simp only [h1, h1', ↓reduceIte]
      rw [show m + 1 - (d + 4) = m - (d + 4) + 1 by omega, segProd_succ]
    · by_cases h2 : d + 4 = m + 1
      · have h2' : d + 4 ≤ m + 1 := by omega
        simp only [h1, h2', ↓reduceIte]
        rw [show m + 1 - (d + 4) = 0 by omega]
        simp [segProd]
      · have h2' : ¬ d + 4 ≤ m + 1 := by omega
        simp only [h1, h2', ↓reduceIte, mul_one]

/-- The product of the labels around `blockCycle a d` is `y a ⋯ y (a + d - 1)`. -/
theorem pathProd_blockCycle_len (a d : ℕ) :
    pathProd y (blockCycle a d) (blockLen d) = segProd y a d := by
  have h : d + 4 ≤ blockLen d := by unfold blockLen; omega
  rw [pathProd_blockCycle y a d le_rfl]
  simp only [h, ↓reduceIte]
  congr 1
  unfold blockLen
  omega

end Labels

/-! ### Two-finger combs -/

/-- The boundary of the comb made of the strip `[k, k' + 1] × [0, 1]` and the squares
`[k, k + 1] × [1, 2]` and `[k', k' + 1] × [1, 2]`, for `k + 2 ≤ k'`: from `(k + 1, 2)` down, right
along row `1`, over the top edge `k'`, down the right side, left along the bottom row, up the left
side, ending with the top edge `k`. Here `e = k' - k`. -/
def fingerCycle (k e : ℕ) (i : ℕ) : Pt :=
  if i = 0 then (k + 1, 2) else if i ≤ e then (k + i, 1)
  else if i = e + 1 then (k + e, 2) else if i = e + 2 then (k + e + 1, 2)
  else if i = e + 3 then (k + e + 1, 1) else if i ≤ 2 * e + 5 then (k + e + 1 - (i - (e + 4)), 0)
  else if i = 2 * e + 6 then (k, 1) else if i = 2 * e + 7 then (k, 2) else (k + 1, 2)

/-- The length of `fingerCycle k e`. -/
def fingerLen (e : ℕ) : ℕ := 2 * e + 8

/-- The points of `fingerCycle k e`, segment by segment. -/
theorem fingerCycle_val (k e : ℕ) {i : ℕ} (hi : i ≤ fingerLen e) :
    (i = 0 ∧ fingerCycle k e i = (k + 1, 2)) ∨
    (1 ≤ i ∧ i ≤ e ∧ fingerCycle k e i = (k + i, 1)) ∨
    (i = e + 1 ∧ fingerCycle k e i = (k + e, 2)) ∨
    (i = e + 2 ∧ fingerCycle k e i = (k + e + 1, 2)) ∨
    (i = e + 3 ∧ fingerCycle k e i = (k + e + 1, 1)) ∨
    (e + 4 ≤ i ∧ i ≤ 2 * e + 5 ∧ fingerCycle k e i = (k + e + 1 - (i - (e + 4)), 0)) ∨
    (i = 2 * e + 6 ∧ fingerCycle k e i = (k, 1)) ∨
    (i = 2 * e + 7 ∧ fingerCycle k e i = (k, 2)) ∨
    (i = 2 * e + 8 ∧ fingerCycle k e i = (k + 1, 2)) := by
  unfold fingerLen at hi
  unfold fingerCycle
  by_cases h0 : i = 0
  · exact Or.inl ⟨h0, by split_ifs; grid_eq⟩
  by_cases h1 : i ≤ e
  · exact Or.inr (Or.inl ⟨by omega, h1, by split_ifs; grid_eq⟩)
  by_cases h2 : i = e + 1
  · exact Or.inr (Or.inr (Or.inl ⟨h2, by split_ifs; grid_eq⟩))
  by_cases h3 : i = e + 2
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, by split_ifs; grid_eq⟩)))
  by_cases h4 : i = e + 3
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, by split_ifs; grid_eq⟩))))
  by_cases h5 : i ≤ 2 * e + 5
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by omega, h5, by split_ifs; grid_eq⟩)))))
  by_cases h6 : i = 2 * e + 6
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h6, by split_ifs; grid_eq⟩))))))
  by_cases h7 : i = 2 * e + 7
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h7, by split_ifs; grid_eq⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨by omega, by split_ifs; grid_eq⟩)))))))

theorem isGridCycle_fingerCycle {N k e : ℕ} (he : 2 ≤ e) (hN : k + e + 1 ≤ N) :
    IsGridCycle N (fingerCycle k e) (fingerLen e) where
  three := by unfold fingerLen; omega
  range i hi := by
    rcases fingerCycle_val k e hi with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
      ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> dsimp only <;> omega
  adj i hi := by
    have hi' : i + 1 ≤ fingerLen e := hi
    have hi'' : i ≤ fingerLen e := by omega
    unfold Adj
    rcases fingerCycle_val k e hi'' with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
      ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
    rcases fingerCycle_val k e hi' with ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ |
      ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [h, h'] <;> dsimp only <;>
      unfold fingerLen at * <;> omega
  close := by
    rcases fingerCycle_val k e (le_refl (fingerLen e)) with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ |
      ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> unfold fingerLen at * <;>
      first | omega | (rw [h]; simp [fingerCycle])
  inj i hi j hj h := by
    rcases fingerCycle_val k e hi.le with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ |
      ⟨_, _, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
    rcases fingerCycle_val k e hj.le with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ |
      ⟨_, _, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h1, h2, Prod.mk.injEq] at h <;>
      unfold fingerLen at * <;> omega

/-- The steps of `fingerCycle k e` before the last one are tree steps, steps in row `1`, or the
top edge `k + e`. -/
theorem fingerCycle_step (k e : ℕ) (he : 2 ≤ e) {i : ℕ} (hi : i + 1 < fingerLen e) :
    IsTreeStep (fingerCycle k e i) (fingerCycle k e (i + 1)) ∨
      ((fingerCycle k e i).2 = 1 ∧ (fingerCycle k e (i + 1)).2 = 1) ∨
      (fingerCycle k e i = (k + e, 2) ∧ fingerCycle k e (i + 1) = (k + e + 1, 2)) := by
  unfold IsTreeStep
  rcases fingerCycle_val k e (show i ≤ fingerLen e by omega) with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ |
    ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
  rcases fingerCycle_val k e (show i + 1 ≤ fingerLen e by omega) with ⟨_, h'⟩ | ⟨_, _, h'⟩ |
    ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
    rw [h, h'] <;> unfold fingerLen at * <;> grid_prop

theorem fingerCycle_last (k e : ℕ) :
    fingerCycle k e (fingerLen e - 1) = (k, 2) ∧ fingerCycle k e (fingerLen e) = (k + 1, 2) := by
  unfold fingerCycle fingerLen
  constructor <;> split_ifs <;> grid_eq

section Labels

variable {G : Type*} [Group G] (y : ℕ → G)

theorem lab_fingerCycle (k e : ℕ) (he : 2 ≤ e) {i : ℕ} (hi : i < fingerLen e) :
    lab y (fingerCycle k e i) (fingerCycle k e (i + 1)) =
      if i = e + 1 then y (k + e) else if i = 2 * e + 7 then y k else 1 := by
  have hi' : i + 1 ≤ fingerLen e := hi
  rcases fingerCycle_val k e hi.le with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ |
    ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
  rcases fingerCycle_val k e hi' with ⟨_, h'⟩ | ⟨_, _, h'⟩ |
    ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
    unfold fingerLen at * <;>
    first
    | omega
    | (rw [h, h']; unfold lab; dsimp only; split_ifs <;> first | rfl | omega | simp_all)

/-- The product of the labels around `fingerCycle k e` is `y (k + e) * y k`. -/
theorem pathProd_fingerCycle_len (k e : ℕ) (he : 2 ≤ e) :
    pathProd y (fingerCycle k e) (fingerLen e) = y (k + e) * y k := by
  have hlab : ∀ i < fingerLen e, i ≠ e + 1 → i ≠ 2 * e + 7 →
      lab y (fingerCycle k e i) (fingerCycle k e (i + 1)) = 1 := fun i hi h1 h2 => by
    rw [lab_fingerCycle y k e he hi]
    simp [h1, h2]
  have h1 : pathProd y (fingerCycle k e) (e + 1) = 1 := by
    rw [pathProd_of_lab_eq_one y _ (Nat.zero_le _) fun i _ hi =>
      hlab i (by unfold fingerLen; omega) (by omega) (by omega)]
    rfl
  have h2 : pathProd y (fingerCycle k e) (e + 2) = y (k + e) := by
    rw [pathProd_succ, h1, lab_fingerCycle y k e he (by unfold fingerLen; omega)]
    simp
  have h3 : pathProd y (fingerCycle k e) (2 * e + 7) = y (k + e) := by
    rw [pathProd_of_lab_eq_one y _ (show e + 2 ≤ 2 * e + 7 by omega) fun i hi hi' =>
      hlab i (by unfold fingerLen; omega) (by omega) (by omega), h2]
  unfold fingerLen
  rw [pathProd_succ, h3, lab_fingerCycle y k e he (by unfold fingerLen; omega)]
  simp [show 2 * e + 7 ≠ e + 1 by omega]

end Labels

end TopComb.GridCycles
