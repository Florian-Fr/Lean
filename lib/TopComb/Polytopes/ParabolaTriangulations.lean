module

public import TopComb.Subdivisions.PolygonTriangles

/-!
# Triangulations of the polygon on the parabola

The points `(i, i ^ 2)` for `0 ≤ i ≤ n` are the vertices of a convex polygon, and the triangle with
the vertices `i < j < k` has the area `(j - i) (k - i) (k - j) / 2`. For points `p 0, …, p n` of a
vector space the vector of a triangulation is the sum of `area(i, j, k) • (p i + p j + p k)` over
its triangles. This module contains the computations with these vectors; the triangulations are
given by binary trees.

* `TopComb.Polytopes.treeVector p t a`: the vector of the triangulation given by the tree `t` of the
  polygon with the vertices `a, a + 1, …, a + m + 1`.
* `TopComb.Polytopes.treeVector_one`, `TopComb.Polytopes.treeVector_id`,
  `TopComb.Polytopes.treeVector_sq`: the values for `p i = 1`, `i` and `i ^ 2`. They do not depend
  on the triangulation.
* `TopComb.Polytopes.diagonalForm i j`: the function `k ↦ max 0 ((k - i) (j - k))`. If `(i, j)` is a
  chord of the triangulation, its value is `diagonalMinimum (j - i)`
  (`TopComb.Polytopes.treeVector_diagonalForm`).
* `TopComb.Polytopes.treeVector_staircase_dotProduct`: **for `p i = e_1 + ⋯ + e_i` all vectors lie
  on a sphere around the origin.** The square of the norm is computed by recursion over the tree.
* `TopComb.Polytopes.exists_eq_sum_diagonalForm`: every real function on `{0, …, n}` is a polynomial
  of degree at most two plus a nonnegative combination of functions `diagonalForm i j` for pairwise
  noncrossing diagonals `(i, j)`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Example 9.11 and Proposition 9.12.
-/

@[expose] public section

namespace TopComb.Polytopes

open BinaryTree Finset

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The area of the triangle with the vertices `(i, i ^ 2)`, `(j, j ^ 2)`, `(k, k ^ 2)` for
`i < j < k`. -/
noncomputable def parabolaArea (x : ℕ × ℕ × ℕ) : ℝ :=
  ((x.2.1 : ℝ) - x.1) * (x.2.2 - x.1) * (x.2.2 - x.2.1) / 2

/-- The vector of the triangulation given by a tree, for the polygon on the parabola with the
vertices `a, a + 1, …, a + m + 1`. -/
noncomputable def treeVector (p : ℕ → V) (t : BinaryTree Unit) (a : ℕ) : V :=
  ∑ x ∈ triangles t a, parabolaArea x • (p x.1 + p x.2.1 + p x.2.2)

@[simp] theorem treeVector_nil (p : ℕ → V) (a : ℕ) : treeVector p nil a = 0 := rfl

theorem treeVector_node (p : ℕ → V) (l r : BinaryTree Unit) (a : ℕ) :
    treeVector p (node () l r) a = parabolaArea
        (a, a + l.numNodes + 1, a + l.numNodes + r.numNodes + 2) •
        (p a + p (a + l.numNodes + 1) + p (a + l.numNodes + r.numNodes + 2)) +
      (treeVector p l a + treeVector p r (a + l.numNodes + 1)) :=
  sum_triangles_node _ l r a

theorem treeVector_congr {p q : ℕ → V} {t : BinaryTree Unit} {a : ℕ}
    (h : ∀ i, a ≤ i → i ≤ a + t.numNodes + 1 → p i = q i) :
    treeVector p t a = treeVector q t a := by
  refine sum_congr rfl fun x hx => ?_
  have := le_of_mem_triangles hx
  rw [h x.1 (by omega) (by omega), h x.2.1 (by omega) (by omega), h x.2.2 (by omega) (by omega)]

theorem map_treeVector (f : V →ₗ[ℝ] W) (p : ℕ → V) (t : BinaryTree Unit) (a : ℕ) :
    f (treeVector p t a) = treeVector (fun i => f (p i)) t a := by
  simp [treeVector, map_sum]

theorem treeVector_add (p q : ℕ → V) (t : BinaryTree Unit) (a : ℕ) :
    treeVector (fun i => p i + q i) t a = treeVector p t a + treeVector q t a := by
  rw [treeVector, treeVector, treeVector, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← smul_add]
  congr 1
  abel

theorem treeVector_smul (c : ℝ) (p : ℕ → V) (t : BinaryTree Unit) (a : ℕ) :
    treeVector (fun i => c • p i) t a = c • treeVector p t a :=
  (map_treeVector (LinearMap.lsmul ℝ V c) p t a).symm

theorem treeVector_mul (c : ℝ) (p : ℕ → ℝ) (t : BinaryTree Unit) (a : ℕ) :
    treeVector (fun i => c * p i) t a = c * treeVector p t a := treeVector_smul c p t a

theorem treeVector_zero (t : BinaryTree Unit) (a : ℕ) : treeVector (fun _ => (0 : V)) t a = 0 := by
  simp [treeVector]

/-- The vector is a sum over the triangles, so a function that vanishes on the polygon gives `0`. -/
theorem treeVector_eq_zero {p : ℕ → V} {t : BinaryTree Unit} {a : ℕ}
    (h : ∀ i, a ≤ i → i ≤ a + t.numNodes + 1 → p i = 0) : treeVector p t a = 0 :=
  (treeVector_congr h).trans (treeVector_zero t a)

theorem parabolaArea_pos {x : ℕ × ℕ × ℕ} (h1 : x.1 < x.2.1) (h2 : x.2.1 < x.2.2) :
    0 < parabolaArea x := by
  have h1' : (x.1 : ℝ) < x.2.1 := by exact_mod_cast h1
  have h2' : (x.2.1 : ℝ) < x.2.2 := by exact_mod_cast h2
  have := mul_pos (mul_pos (sub_pos.2 h1') (sub_pos.2 (h1'.trans h2'))) (sub_pos.2 h2')
  rw [parabolaArea]
  linarith

/-- The areas are integers. -/
theorem exists_parabolaArea_eq (x : ℕ × ℕ × ℕ) : ∃ z : ℤ, parabolaArea x = z := by
  obtain ⟨z, hz⟩ : (2 : ℤ) ∣ ((x.2.1 : ℤ) - x.1) * (x.2.2 - x.1) * (x.2.2 - x.2.1) := by
    generalize (x.1 : ℤ) = i
    generalize (x.2.1 : ℤ) = j
    generalize (x.2.2 : ℤ) = k
    rw [← even_iff_two_dvd]
    simp only [Int.even_mul, Int.even_sub]
    tauto
  refine ⟨z, ?_⟩
  have h : (((x.2.1 : ℝ) - x.1) * (x.2.2 - x.1) * (x.2.2 - x.2.1)) = 2 * z := by exact_mod_cast hz
  rw [parabolaArea, h]
  ring

/-! ### Moments -/

/-- The sum of the areas, multiplied by three. -/
theorem treeVector_one (t : BinaryTree Unit) (a : ℕ) :
    treeVector (fun _ => (1 : ℝ)) t a = (((t.numNodes : ℝ) + 1) ^ 3 - (t.numNodes + 1)) / 2 := by
  induction t generalizing a with
  | nil => simp [numNodes]
  | node _ l r ihl ihr =>
    rw [treeVector_node, ihl, ihr, numNodes, parabolaArea]
    push_cast
    ring

/-- The first moment. -/
theorem treeVector_id (t : BinaryTree Unit) (a : ℕ) :
    treeVector (fun i => (i : ℝ)) t a =
      (((t.numNodes : ℝ) + 1) ^ 3 - (t.numNodes + 1)) / 2 * (a + (t.numNodes + 1) / 2) := by
  induction t generalizing a with
  | nil => simp [numNodes]
  | node _ l r ihl ihr =>
    rw [treeVector_node, ihl, ihr, numNodes, parabolaArea]
    push_cast
    ring

/-- The second moment. -/
theorem treeVector_sq (t : BinaryTree Unit) (a : ℕ) :
    treeVector (fun i => (i : ℝ) ^ 2) t a =
      (((t.numNodes : ℝ) + 1) ^ 3 - (t.numNodes + 1)) / 2 *
        (a ^ 2 + a * (t.numNodes + 1) + (6 * (t.numNodes + 1) ^ 2 + 1) / 15) := by
  induction t generalizing a with
  | nil => simp [numNodes]
  | node _ l r ihl ihr =>
    rw [treeVector_node, ihl, ihr, numNodes, parabolaArea]
    push_cast
    ring

/-! ### Diagonals -/

/-- The function on the vertices of the polygon that belongs to the diagonal `(i, j)`: its value at
the vertex `(k, k ^ 2)` is `(k - i) (j - k)` for `i ≤ k ≤ j` and `0` otherwise. -/
noncomputable def diagonalForm (i j k : ℕ) : ℝ := max 0 (((k : ℝ) - i) * (j - k))

/-- The value of `diagonalForm i j` at the triangulations that contain the diagonal `(i, j)`, for
`d = j - i`. -/
noncomputable def diagonalMinimum (d : ℕ) : ℝ := (d + 1).choose 3 * (3 * (d : ℝ) ^ 2 - 2) / 10

theorem cast_choose_three (d : ℕ) : ((d + 1).choose 3 : ℝ) = ((d : ℝ) ^ 3 - d) / 6 := by
  induction d with
  | zero => simp [Nat.choose]
  | succ d ih =>
    rw [Nat.choose_succ_succ' (d + 1) 2, Nat.cast_add, ih, Nat.cast_choose_two]
    push_cast
    ring

theorem diagonalMinimum_eq (d : ℕ) :
    diagonalMinimum d = ((d : ℝ) ^ 3 - d) * (3 * (d : ℝ) ^ 2 - 2) / 60 := by
  rw [diagonalMinimum, cast_choose_three]
  ring

theorem diagonalForm_nonneg (i j k : ℕ) : 0 ≤ diagonalForm i j k := le_max_left _ _

theorem diagonalForm_of_le {i j k : ℕ} (h1 : i ≤ k) (h2 : k ≤ j) :
    diagonalForm i j k = ((k : ℝ) - i) * (j - k) :=
  max_eq_right (mul_nonneg (sub_nonneg.2 (by exact_mod_cast h1))
    (sub_nonneg.2 (by exact_mod_cast h2)))

theorem diagonalForm_of_outside {i j k : ℕ} (hij : i ≤ j) (h : k ≤ i ∨ j ≤ k) :
    diagonalForm i j k = 0 := by
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  refine max_eq_left ?_
  rcases h with h | h
  · have h' : (k : ℝ) ≤ i := by exact_mod_cast h
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · have h' : (j : ℝ) ≤ k := by exact_mod_cast h
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-- For the longest chord of a polygon the function is a polynomial, and its value does not depend
on the triangulation. -/
theorem treeVector_diagonalForm_root (t : BinaryTree Unit) (a : ℕ) :
    treeVector (diagonalForm a (a + t.numNodes + 1)) t a = diagonalMinimum (t.numNodes + 1) := by
  have h : treeVector (diagonalForm a (a + t.numNodes + 1)) t a =
      treeVector (fun i => ((-(a : ℝ) * (a + t.numNodes + 1)) * 1 +
        (2 * a + t.numNodes + 1) * (i : ℝ)) + (-1) * (i : ℝ) ^ 2) t a :=
    treeVector_congr fun i h1 h2 => by
      rw [diagonalForm_of_le h1 h2]
      push_cast
      ring
  rw [h, treeVector_add, treeVector_add, treeVector_mul, treeVector_mul, treeVector_mul,
    treeVector_one, treeVector_id, treeVector_sq, diagonalMinimum_eq]
  push_cast
  ring

/-- **The value of a diagonal**: if the triangulation contains the diagonal `(i, j)`, then the value
of `diagonalForm i j` at its vector is `diagonalMinimum (j - i)`. -/
theorem treeVector_diagonalForm {t : BinaryTree Unit} {a i j : ℕ} (h : (i, j) ∈ chords t a) :
    treeVector (diagonalForm i j) t a = diagonalMinimum (j - i) := by
  induction t generalizing a with
  | nil => simp [chords] at h
  | node _ l r ihl ihr =>
    rw [chords, mem_insert, mem_union] at h
    rcases h with h | h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have := treeVector_diagonalForm_root (node () l r) i
      rw [numNodes] at this
      rw [show i + l.numNodes + r.numNodes + 2 = i + (l.numNodes + r.numNodes + 1) + 1 by omega,
        this]
      congr 1
      omega
    · have h1 := (isChordSet_chords l a).1.le _ h
      simp only at h1
      rw [treeVector_node, ihl h, treeVector_eq_zero (t := r) fun k h2 _ =>
          diagonalForm_of_outside (by omega) (.inr (by omega)),
        diagonalForm_of_outside (by omega) (.inl h1.1),
        diagonalForm_of_outside (by omega) (.inr (by omega)),
        diagonalForm_of_outside (by omega) (.inr (by omega))]
      simp
    · have h1 := (isChordSet_chords r _).1.le _ h
      simp only at h1
      rw [treeVector_node, ihr h, treeVector_eq_zero (t := l) fun k _ h2 =>
          diagonalForm_of_outside (by omega) (.inl (by omega)),
        diagonalForm_of_outside (by omega) (.inl (by omega)),
        diagonalForm_of_outside (by omega) (.inl (by omega)),
        diagonalForm_of_outside (by omega) (.inr (by omega))]
      simp

/-! ### The sphere -/

/-- The point `e_1 + ⋯ + e_i` of `ℝ ^ n`, with the coordinates `1, …, 1, 0, …, 0`. -/
def staircasePoint (n i : ℕ) : Fin n → ℝ := fun k => if (k : ℕ) < i then 1 else 0

theorem staircasePoint_dotProduct {n i j : ℕ} (hij : i ≤ j) (hi : i ≤ n) :
    staircasePoint n i ⬝ᵥ staircasePoint n j = i := by
  have h (k : Fin n) : staircasePoint n i k * staircasePoint n j k =
      if (k : ℕ) < i then 1 else 0 := by
    rw [staircasePoint, staircasePoint]
    by_cases h : (k : ℕ) < i
    · simp [h, h.trans_le hij]
    · simp [h]
  rw [dotProduct]
  simp_rw [h]
  rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right hi]

/-- The scalar product with `e_1 + ⋯ + e_j` for `j` after the polygon is the first moment. -/
private theorem staircase_dotProduct_of_le {n a j : ℕ} {t : BinaryTree Unit}
    (h : a + t.numNodes + 1 ≤ j) (hj : j ≤ n) :
    staircasePoint n j ⬝ᵥ treeVector (staircasePoint n) t a =
      treeVector (fun i => (i : ℝ)) t a := by
  have := map_treeVector (dotProductBilin ℝ ℝ (staircasePoint n j)) (staircasePoint n) t a
  refine this.trans (treeVector_congr fun i _ h2 => ?_)
  change staircasePoint n j ⬝ᵥ staircasePoint n i = i
  rw [dotProduct_comm, staircasePoint_dotProduct (by omega) (by omega)]

/-- The scalar product with `e_1 + ⋯ + e_j` for `j` before the polygon is `j` times the sum of the
areas. -/
private theorem staircase_dotProduct_of_ge {n a j : ℕ} {t : BinaryTree Unit} (h : j ≤ a)
    (ha : a ≤ n) : staircasePoint n j ⬝ᵥ treeVector (staircasePoint n) t a =
      j * treeVector (fun _ => (1 : ℝ)) t a := by
  have := map_treeVector (dotProductBilin ℝ ℝ (staircasePoint n j)) (staircasePoint n) t a
  rw [← treeVector_mul]
  refine this.trans (treeVector_congr fun i h1 _ => ?_)
  change staircasePoint n j ⬝ᵥ staircasePoint n i = j * 1
  rw [staircasePoint_dotProduct (by omega) (by omega), mul_one]

/-- The square of the norm of the vector of a triangulation of the polygon with the vertices
`a, …, a + d`, with `d = m + 1`. -/
theorem treeVector_staircase_dotProduct {n : ℕ} (t : BinaryTree Unit) (a : ℕ)
    (h : a + t.numNodes + 1 ≤ n) :
    treeVector (staircasePoint n) t a ⬝ᵥ treeVector (staircasePoint n) t a =
      (((t.numNodes : ℝ) + 1) ^ 3 - (t.numNodes + 1)) / 6 *
          (30 * (t.numNodes + 1) ^ 4 - 33 * (t.numNodes + 1) ^ 2 + 2) / 70 +
        a * (((t.numNodes : ℝ) + 1) ^ 3 - (t.numNodes + 1)) ^ 2 / 4 := by
  induction t generalizing a with
  | nil => simp [numNodes]
  | node _ l r ihl ihr =>
    rw [numNodes] at h
    set b := a + l.numNodes + 1 with hb
    set c := a + l.numNodes + r.numNodes + 2 with hc
    set f := staircasePoint n with hf
    set L := treeVector f l a with hL
    set R := treeVector f r b with hR
    have hLR : L ⬝ᵥ R = treeVector (fun i => (i : ℝ)) l a * treeVector (fun _ => (1 : ℝ)) r b := by
      have h1 := map_treeVector (dotProductBilin ℝ ℝ L) f r b
      rw [← treeVector_mul]
      refine h1.trans (treeVector_congr fun i h2 h3 => ?_)
      change L ⬝ᵥ f i = _
      rw [dotProduct_comm, mul_one]
      exact staircase_dotProduct_of_le (by omega) (by omega)
    have e1 : f a ⬝ᵥ f a = a := staircasePoint_dotProduct le_rfl (by omega)
    have e2 : f a ⬝ᵥ f b = a := staircasePoint_dotProduct (by omega) (by omega)
    have e3 : f a ⬝ᵥ f c = a := staircasePoint_dotProduct (by omega) (by omega)
    have e4 : f b ⬝ᵥ f b = b := staircasePoint_dotProduct le_rfl (by omega)
    have e5 : f b ⬝ᵥ f c = b := staircasePoint_dotProduct (by omega) (by omega)
    have e6 : f c ⬝ᵥ f c = c := staircasePoint_dotProduct le_rfl (by omega)
    have l1 : f a ⬝ᵥ L = _ := staircase_dotProduct_of_ge le_rfl (by omega)
    have l2 : f b ⬝ᵥ L = _ := staircase_dotProduct_of_le (by omega) (by omega)
    have l3 : f c ⬝ᵥ L = _ := staircase_dotProduct_of_le (by omega) (by omega)
    have r1 : f a ⬝ᵥ R = _ := staircase_dotProduct_of_ge (by omega) (by omega)
    have r2 : f b ⬝ᵥ R = _ := staircase_dotProduct_of_ge le_rfl (by omega)
    have r3 : f c ⬝ᵥ R = _ := staircase_dotProduct_of_le (by omega) (by omega)
    have key (s : ℝ) (u v w x y : Fin n → ℝ) : (s • (u + v + w) + (x + y)) ⬝ᵥ (s • (u + v + w) +
        (x + y)) = s ^ 2 * (u ⬝ᵥ u + v ⬝ᵥ v + w ⬝ᵥ w + 2 * (u ⬝ᵥ v + u ⬝ᵥ w + v ⬝ᵥ w)) +
        2 * s * (u ⬝ᵥ x + v ⬝ᵥ x + w ⬝ᵥ x + u ⬝ᵥ y + v ⬝ᵥ y + w ⬝ᵥ y) +
          (x ⬝ᵥ x + 2 * (x ⬝ᵥ y) + y ⬝ᵥ y) := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm v u, dotProduct_comm w u, dotProduct_comm w v, dotProduct_comm x u,
        dotProduct_comm x v, dotProduct_comm x w, dotProduct_comm y u, dotProduct_comm y v,
        dotProduct_comm y w, dotProduct_comm y x]
      ring
    rw [treeVector_node, key, e1, e2, e3, e4, e5, e6, l1, l2, l3, r1, r2, r3, hLR,
      ihl a (by omega), ihr b (by omega), treeVector_one, treeVector_id, treeVector_one,
      treeVector_id, parabolaArea, numNodes, hc, hb]
    push_cast
    ring

/-! ### Functions on the vertices -/

/-- A function on `{i, …, j}` with the value `0` at both ends is a multiple of `(k - i) (j - k)`
plus a nonnegative combination of functions of noncrossing shorter diagonals. The factor is
nonnegative if the function is nonnegative. -/
theorem exists_eq_sum_diagonalForm_of_ends {i j : ℕ} (hij : i < j) (h : ℕ → ℝ) (hi : h i = 0)
    (hj : h j = 0) : ∃ (c : ℝ) (N : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ), IsChordSet i j N ∧
      (i, j) ∉ N ∧ (∀ p, 0 ≤ w p) ∧ (∀ k, i ≤ k → k ≤ j → h k = c * (((k : ℝ) - i) * (j - k)) +
        ∑ p ∈ N, w p * diagonalForm p.1 p.2 k) ∧ ((∀ k, i ≤ k → k ≤ j → 0 ≤ h k) → 0 ≤ c) := by
  classical
  induction hn : j - i using Nat.strong_induction_on generalizing i j h with
  | _ n ih =>
    by_cases hij2 : j = i + 1
    · subst hij2
      refine ⟨0, ∅, 0, ⟨by simp, by simp⟩, by simp, by simp, fun k h1 h2 => ?_, fun _ => le_rfl⟩
      have : k = i ∨ k = i + 1 := by omega
      rcases this with rfl | rfl <;> simp [hi, hj]
    -- the least factor for an inner vertex
    obtain ⟨r, hr, hmin⟩ := (Finset.Ioo i j).exists_min_image
      (fun k => h k / (((k : ℝ) - i) * (j - k))) ⟨i + 1, Finset.mem_Ioo.2 (by omega)⟩
    rw [Finset.mem_Ioo] at hr
    have hpos (k : ℕ) (h1 : i < k) (h2 : k < j) : 0 < ((k : ℝ) - i) * (j - k) :=
      mul_pos (sub_pos.2 (by exact_mod_cast h1)) (sub_pos.2 (by exact_mod_cast h2))
    set c := h r / (((r : ℝ) - i) * (j - r)) with hc
    set g : ℕ → ℝ := fun k => h k - c * (((k : ℝ) - i) * (j - k)) with hg
    have hgi : g i = 0 := by simp [hg, hi]
    have hgj : g j = 0 := by simp [hg, hj]
    have hgr : g r = 0 := by
      have := (hpos r hr.1 hr.2).ne'
      rw [hg]
      simp only
      rw [hc, div_mul_cancel₀ _ this, sub_self]
    have hg0 (k : ℕ) (h1 : i ≤ k) (h2 : k ≤ j) : 0 ≤ g k := by
      rcases h1.eq_or_lt with rfl | h1
      · exact hgi.ge
      rcases h2.eq_or_lt with rfl | h2
      · exact hgj.ge
      have := (le_div_iff₀ (hpos k h1 h2)).1 (hmin k (Finset.mem_Ioo.2 ⟨h1, h2⟩))
      exact sub_nonneg.2 this
    obtain ⟨c₁, N₁, w₁, hN₁, hn₁, hw₁, he₁, hc₁⟩ := ih (r - i) (by omega) hr.1 g hgi hgr rfl
    obtain ⟨c₂, N₂, w₂, hN₂, hn₂, hw₂, he₂, hc₂⟩ := ih (j - r) (by omega) hr.2 g hgr hgj rfl
    have hc₁ := hc₁ fun k h1 h2 => hg0 k h1 (h2.trans hr.2.le)
    have hc₂ := hc₂ fun k h1 h2 => hg0 k (hr.1.le.trans h1) h2
    -- the chord sets with the longest chords
    set M₁ := if i + 2 ≤ r then insert (i, r) N₁ else N₁ with hM₁
    set M₂ := if r + 2 ≤ j then insert (r, j) N₂ else N₂ with hM₂
    have hch₁ : IsChordSet i r M₁ := by
      rw [hM₁]
      split_ifs with h1
      · refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
        · rcases Finset.mem_insert.1 hp with rfl | hp
          · exact ⟨le_rfl, h1, le_rfl⟩
          · exact hN₁.le p hp
        · unfold Crosses at hpq
          rcases Finset.mem_insert.1 hp with rfl | hp <;>
            rcases Finset.mem_insert.1 hq with rfl | hq
          · omega
          · have := hN₁.le q hq
            simp only at hpq
            omega
          · have := hN₁.le p hp
            simp only at hpq
            omega
          · exact hN₁.noncrossing p hp q hq hpq
      · exact hN₁
    have hch₂ : IsChordSet r j M₂ := by
      rw [hM₂]
      split_ifs with h1
      · refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
        · rcases Finset.mem_insert.1 hp with rfl | hp
          · exact ⟨le_rfl, h1, le_rfl⟩
          · exact hN₂.le p hp
        · unfold Crosses at hpq
          rcases Finset.mem_insert.1 hp with rfl | hp <;>
            rcases Finset.mem_insert.1 hq with rfl | hq
          · omega
          · have := hN₂.le q hq
            simp only at hpq
            omega
          · have := hN₂.le p hp
            simp only at hpq
            omega
          · exact hN₂.noncrossing p hp q hq hpq
      · exact hN₂
    set v₁ : ℕ × ℕ → ℝ := fun p => if p = (i, r) then c₁ else w₁ p with hv₁
    set v₂ : ℕ × ℕ → ℝ := fun p => if p = (r, j) then c₂ else w₂ p with hv₂
    have hs₁ (k : ℕ) (h1 : i ≤ k) (h2 : k ≤ r) :
        g k = ∑ p ∈ M₁, v₁ p * diagonalForm p.1 p.2 k := by
      have h3 : ∑ p ∈ N₁, v₁ p * diagonalForm p.1 p.2 k = ∑ p ∈ N₁, w₁ p * diagonalForm p.1 p.2 k :=
        sum_congr rfl fun p hp => by
          have h5 : p ≠ (i, r) := fun h => hn₁ (h ▸ hp)
          simp only [hv₁, h5, ite_false]
      rw [he₁ k h1 h2, hM₁]
      split_ifs with h4
      · rw [sum_insert hn₁, h3, hv₁]
        simp only [ite_true]
        rw [diagonalForm_of_le h1 h2]
      · rw [h3, add_eq_right, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, Nat.cast_inj,
          Nat.cast_inj]
        omega
    have hs₂ (k : ℕ) (h1 : r ≤ k) (h2 : k ≤ j) :
        g k = ∑ p ∈ M₂, v₂ p * diagonalForm p.1 p.2 k := by
      have h3 : ∑ p ∈ N₂, v₂ p * diagonalForm p.1 p.2 k = ∑ p ∈ N₂, w₂ p * diagonalForm p.1 p.2 k :=
        sum_congr rfl fun p hp => by
          have h5 : p ≠ (r, j) := fun h => hn₂ (h ▸ hp)
          simp only [hv₂, h5, ite_false]
      rw [he₂ k h1 h2, hM₂]
      split_ifs with h4
      · rw [sum_insert hn₂, h3, hv₂]
        simp only [ite_true]
        rw [diagonalForm_of_le h1 h2]
      · rw [h3, add_eq_right, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, Nat.cast_inj,
          Nat.cast_inj]
        omega
    have hdisj : Disjoint M₁ M₂ := Finset.disjoint_left.2 fun p hp hq => by
      have h1 := hch₁.le p hp
      have h2 := hch₂.le p hq
      omega
    refine ⟨c, M₁ ∪ M₂, fun p => if p.2 ≤ r then v₁ p else v₂ p, ⟨fun p hp => ?_,
      fun p hp q hq hpq => ?_⟩, fun hp => ?_, fun p => ?_, fun k h1 h2 => ?_, fun h0 => ?_⟩
    · rcases Finset.mem_union.1 hp with hp | hp
      · have := hch₁.le p hp
        omega
      · have := hch₂.le p hp
        omega
    · rcases Finset.mem_union.1 hp with hp | hp <;> rcases Finset.mem_union.1 hq with hq | hq
      · exact hch₁.noncrossing p hp q hq hpq
      · have h1 := hch₁.le p hp
        have h2 := hch₂.le q hq
        unfold Crosses at hpq
        omega
      · have h1 := hch₂.le p hp
        have h2 := hch₁.le q hq
        unfold Crosses at hpq
        omega
      · exact hch₂.noncrossing p hp q hq hpq
    · rcases Finset.mem_union.1 hp with hp | hp
      · have := hch₁.le _ hp
        simp only at this
        omega
      · have := hch₂.le _ hp
        simp only at this
        omega
    · simp only [hv₁, hv₂]
      split_ifs
      · exact hc₁
      · exact hw₁ p
      · exact hc₂
      · exact hw₂ p
    · have h3 : ∑ p ∈ M₁, (if p.2 ≤ r then v₁ p else v₂ p) * diagonalForm p.1 p.2 k =
          ∑ p ∈ M₁, v₁ p * diagonalForm p.1 p.2 k :=
        sum_congr rfl fun p hp => by rw [ite_eq_left (hch₁.le p hp).2.2]
      have h4 : ∑ p ∈ M₂, (if p.2 ≤ r then v₁ p else v₂ p) * diagonalForm p.1 p.2 k =
          ∑ p ∈ M₂, v₂ p * diagonalForm p.1 p.2 k :=
        sum_congr rfl fun p hp => by
          have := hch₂.le p hp
          rw [ite_eq_right (by omega)]
      have h5 : h k = c * (((k : ℝ) - i) * (j - k)) + g k := by simp [hg]
      rw [sum_union hdisj, h3, h4, h5]
      congr 1
      rcases le_total k r with h6 | h6
      · rw [hs₁ k h1 h6, left_eq_add]
        refine sum_eq_zero fun p hp => ?_
        have := hch₂.le p hp
        rw [diagonalForm_of_outside (by omega) (.inl (by omega)), mul_zero]
      · rw [hs₂ k h6 h2, right_eq_add]
        refine sum_eq_zero fun p hp => ?_
        have := hch₁.le p hp
        rw [diagonalForm_of_outside (by omega) (.inr (by omega)), mul_zero]
    · exact div_nonneg (h0 r hr.1.le hr.2.le) (hpos r hr.1 hr.2).le

/-- **Functions on the vertices of the polygon on the parabola**: every function on `{0, …, n}` is a
polynomial of degree at most two plus a nonnegative combination of the functions of pairwise
noncrossing diagonals. -/
theorem exists_eq_sum_diagonalForm {n : ℕ} (hn : 0 < n) (h : ℕ → ℝ) :
    ∃ (α β γ : ℝ) (N : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ), IsChordSet 0 n N ∧ (0, n) ∉ N ∧
      (∀ p, 0 ≤ w p) ∧ ∀ k ≤ n, h k = α + β * k + γ * (k : ℝ) ^ 2 +
        ∑ p ∈ N, w p * diagonalForm p.1 p.2 k := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨c, N, w, h1, h2, h3, h4, -⟩ := exists_eq_sum_diagonalForm_of_ends hn
    (fun k => h k - (h 0 + (h n - h 0) / n * k)) (by simp) (by field_simp; ring)
  refine ⟨h 0, (h n - h 0) / n + c * n, -c, N, w, h1, h2, h3, fun k hk => ?_⟩
  have h5 := h4 k (Nat.zero_le k) hk
  simp only [Nat.cast_zero, sub_zero] at h5
  linear_combination h5

end TopComb.Polytopes
