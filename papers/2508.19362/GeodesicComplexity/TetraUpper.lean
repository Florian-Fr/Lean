module

public import GeodesicComplexity.PolynomialStrata
public import GeodesicComplexity.TetraBound

@[expose] public section

/-!
# Five planning domains on the regular tetrahedron

The product of the regular tetrahedron with itself is the disjoint union of five locally closed sets
with geodesic motion planning rules. Together with the lower bound this shows that the geodesic
complexity of the regular tetrahedron is three or four, which is the main theorem of D. M. Davis,
*Geodesic complexity of a tetrahedron*, Graduate J. Math. 8 (2023), 15–22, arXiv:2306.11059.

The rectangle `[0, 4] × [0, 3]` in the coordinates of the development is mapped onto the
tetrahedron. Every point has a canonical lift to this rectangle, which is obtained from any other
lift by one of five affine maps, depending on signs of affine functions. The squared distances
between lifts are polynomials. Thus the product has five strata on which the canonical lifts are
continuous and the comparisons of these distances are locally constant, and on each stratum the
segment to a nearest lift, chosen by the comparisons only, depends continuously on the endpoints.
-/

noncomputable section

namespace GeodesicComplexity

open Set Filter Topology MvPolynomial unitInterval

namespace Tetrahedron

/-! ### Canonical lifts -/

/-- The five affine maps of the first coordinate that relate the lifts of a point to the
rectangle. -/
def move (i : Fin 5) (a : ℝ) : ℝ := ![a, 4 - a, 2 - a, 6 - a, a - 4] i

open Classical in
/-- The index of the map that gives the canonical lift. -/
def moveIndex (a b : ℝ) : Fin 5 :=
  if b = 0 then (if a ≤ 2 then 0 else 1)
  else if b = 3 then
    (if a = 4 then 4 else if a ≤ 1 then 0 else if a ≤ 2 then 2 else if a ≤ 3 then 0 else 3)
  else (if a = 4 then 4 else 0)

/-- The first coordinate of the canonical lift. -/
def canon (a b : ℝ) : ℝ := move (moveIndex a b) a

theorem canon_mem {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 4) : canon a b ∈ Icc (0 : ℝ) 4 := by
  obtain ⟨h1, h2⟩ := ha
  unfold canon moveIndex
  split_ifs <;> simp only [move, mem_Icc] <;> simp <;> constructor <;> linarith

theorem point_eq_iff {a b a' b' : ℝ} : point a b = point a' b' ↔ a = a' ∧ b = b' := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ by rw [h.1, h.2]⟩
  · have h0 := congrArg (fun v : Plane ↦ v 0) h
    simpa using h0
  · simpa using congrArg (fun v : Plane ↦ v 1) h

theorem point_add (a b a' b' : ℝ) : point a b + point a' b' = point (a + a') (b + b') := by
  ext i
  fin_cases i <;> simp [PiLp.add_apply, mul_add]

theorem neg_point (a b : ℝ) : -point a b = point (-a) (-b) := by
  ext i
  fin_cases i <;> simp [PiLp.neg_apply]

/-- The lifts of a point in coordinates. -/
theorem sameOrbit_point_iff {a b : ℝ} {z : Plane} : SameOrbit (point a b) z ↔
    ∃ m n : ℤ, z = point (a + (4 * m + 2 * n)) (b + 6 * n) ∨
      z = point (-a + (4 * m + 2 * n)) (-b + 6 * n) := by
  simp only [SameOrbit, translation, neg_point, point_add]

theorem sameOrbit_canon (a b : ℝ) : SameOrbit (point a b) (point (canon a b) b) := by
  have h0 : SameOrbit (point a b) (point a b) := SameOrbit.refl _
  have h4 : SameOrbit (point a b) (point (a - 4) b) :=
    sameOrbit_point_iff.2 ⟨-1, 0, .inl (point_eq_iff.2 ⟨by push_cast; ring, by simp⟩)⟩
  have h1 (hb : b = 0) : SameOrbit (point a b) (point (4 - a) b) :=
    sameOrbit_point_iff.2 ⟨1, 0, .inr (point_eq_iff.2 ⟨by push_cast; ring, by simp [hb]⟩)⟩
  have h2 (hb : b = 3) : SameOrbit (point a b) (point (2 - a) b) :=
    sameOrbit_point_iff.2 ⟨0, 1, .inr (point_eq_iff.2 ⟨by push_cast; ring, by rw [hb]; norm_num⟩)⟩
  have h3 (hb : b = 3) : SameOrbit (point a b) (point (6 - a) b) :=
    sameOrbit_point_iff.2 ⟨1, 1, .inr (point_eq_iff.2 ⟨by push_cast; ring, by rw [hb]; norm_num⟩)⟩
  unfold canon moveIndex
  split_ifs with h h' h h' h' h' h'
  exacts [h0, h1 h, h4, h0, h2 h, h0, h3 h, h4, h0]

private theorem canon_three_eq {a a' : ℝ} (h1 : 0 ≤ a) (h2 : a ≤ 4) (h1' : 0 ≤ a') (h2' : a' ≤ 4)
    (h : a' + a = 2 ∨ a' + a = 6) : canon a' 3 = canon a 3 := by
  have hthree (x : ℝ) : moveIndex x 3 = if x = 4 then 4 else if x ≤ 1 then 0 else if x ≤ 2 then 2
      else if x ≤ 3 then 0 else 3 := by simp [moveIndex]
  unfold canon
  rw [hthree, hthree]
  split_ifs <;> simp [move] <;> grind

/-- Two lifts to the rectangle of the same point have the same canonical lift. -/
theorem canon_eq_of_sameOrbit {a b a' b' : ℝ} (ha : a ∈ Icc (0 : ℝ) 4) (hb : b ∈ Icc (0 : ℝ) 3)
    (ha' : a' ∈ Icc (0 : ℝ) 4) (hb' : b' ∈ Icc (0 : ℝ) 3)
    (h : SameOrbit (point a b) (point a' b')) : b' = b ∧ canon a' b' = canon a b := by
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨h3, h4⟩ := hb
  obtain ⟨h1', h2'⟩ := ha'
  obtain ⟨h3', h4'⟩ := hb'
  obtain ⟨m, n, h | h⟩ := sameOrbit_point_iff.1 h <;> obtain ⟨hA, hB⟩ := point_eq_iff.1 h
  · obtain rfl : n = 0 := by
      have h5 : (-1 : ℝ) < n := by linarith
      have h6 : (n : ℝ) < 1 := by linarith
      have h5 : (-1 : ℤ) < n := by exact_mod_cast h5
      have h6 : n < 1 := by exact_mod_cast h6
      omega
    have hm : m = -1 ∨ m = 0 ∨ m = 1 := by
      push_cast at hA
      have h5 : (-2 : ℝ) < m := by linarith
      have h6 : (m : ℝ) < 2 := by linarith
      have h5 : (-2 : ℤ) < m := by exact_mod_cast h5
      have h6 : m < 2 := by exact_mod_cast h6
      omega
    obtain rfl : b' = b := by simpa using hB
    refine ⟨rfl, ?_⟩
    rcases hm with rfl | rfl | rfl <;> push_cast at hA
    · obtain rfl : a = 4 := by linarith
      obtain rfl : a' = 0 := by linarith
      unfold canon moveIndex
      split_ifs <;> simp [move] <;> grind
    · obtain rfl : a' = a := by linarith
      rfl
    · obtain rfl : a = 0 := by linarith
      obtain rfl : a' = 4 := by linarith
      unfold canon moveIndex
      split_ifs <;> simp [move] <;> grind
  · have hn : n = 0 ∨ n = 1 := by
      have h5 : (-1 : ℝ) < n := by linarith
      have h6 : (n : ℝ) < 2 := by linarith
      have h5 : (-1 : ℤ) < n := by exact_mod_cast h5
      have h6 : n < 2 := by exact_mod_cast h6
      omega
    rcases hn with rfl | rfl <;> push_cast at hA hB
    · obtain rfl : b = 0 := by linarith
      obtain rfl : b' = 0 := by linarith
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by
        have h5 : (-1 : ℝ) < m := by linarith
        have h6 : (m : ℝ) < 3 := by linarith
        have h5 : (-1 : ℤ) < m := by exact_mod_cast h5
        have h6 : m < 3 := by exact_mod_cast h6
        omega
      refine ⟨rfl, ?_⟩
      rcases hm with rfl | rfl | rfl <;> push_cast at hA <;>
        unfold canon moveIndex <;> split_ifs <;> simp [move] <;> grind
    · obtain rfl : b = 3 := by linarith
      obtain rfl : b' = 3 := by linarith
      have hm : m = 0 ∨ m = 1 := by
        have h5 : (-1 : ℝ) < m := by linarith
        have h6 : (m : ℝ) < 2 := by linarith
        have h5 : (-1 : ℤ) < m := by exact_mod_cast h5
        have h6 : m < 2 := by exact_mod_cast h6
        omega
      refine ⟨rfl, ?_⟩
      rcases hm with rfl | rfl <;> push_cast at hA
      · exact canon_three_eq h1 h2 h1' h2' (.inl (by linarith))
      · exact canon_three_eq h1 h2 h1' h2' (.inr (by linarith))

/-- Every point has a lift to the rectangle. -/
theorem exists_lift (t : Tetrahedron) :
    ∃ v : ℝ × ℝ, v.1 ∈ Icc (0 : ℝ) 4 ∧ v.2 ∈ Icc (0 : ℝ) 3 ∧ mk (point v.1 v.2) = t := by
  obtain ⟨x, rfl⟩ := mk_surjective t
  obtain ⟨a, b, rfl⟩ : ∃ a b, x = point a b := by
    refine ⟨x 0 / Real.sqrt 3, x 1, ?_⟩
    ext i
    fin_cases i
    · simp; field_simp
    · simp
  -- First move the second coordinate to the interval `[0, 3]`.
  obtain ⟨a', b', hb', h⟩ : ∃ a' b', b' ∈ Icc (0 : ℝ) 3 ∧ SameOrbit (point a b) (point a' b') := by
    let n : ℤ := ⌊b / 6⌋
    have h1 : (n : ℝ) ≤ b / 6 := Int.floor_le _
    have h2 : b / 6 < n + 1 := Int.lt_floor_add_one _
    rcases le_or_gt (b - 6 * n) 3 with h | h
    · refine ⟨a - 2 * n, b - 6 * n, ⟨by linarith, h⟩, sameOrbit_point_iff.2 ⟨0, -n, .inl ?_⟩⟩
      exact point_eq_iff.2 ⟨by push_cast; ring, by push_cast; ring⟩
    · refine ⟨-a + 2 * (n + 1), -b + 6 * (n + 1), ⟨by linarith, by linarith⟩,
        sameOrbit_point_iff.2 ⟨0, n + 1, .inr ?_⟩⟩
      exact point_eq_iff.2 ⟨by push_cast; ring, by push_cast; ring⟩
  let m : ℤ := ⌊a' / 4⌋
  have h1 : (m : ℝ) ≤ a' / 4 := Int.floor_le _
  have h2 : a' / 4 < m + 1 := Int.lt_floor_add_one _
  refine ⟨(a' - 4 * m, b'), ⟨by dsimp only; linarith, by dsimp only; linarith⟩, hb',
    mk_eq_mk_iff.2 (SameOrbit.symm (h.trans (sameOrbit_point_iff.2 ⟨-m, 0, .inl ?_⟩)))⟩
  exact point_eq_iff.2 ⟨by push_cast; ring, by simp⟩

/-- The canonical lift of a point. -/
def canonLift (t : Tetrahedron) : ℝ × ℝ :=
  (canon (exists_lift t).choose.1 (exists_lift t).choose.2, (exists_lift t).choose.2)

theorem canonLift_mk {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 4) (hb : b ∈ Icc (0 : ℝ) 3) :
    canonLift (mk (point a b)) = (canon a b, b) := by
  obtain ⟨h1, h2, h3⟩ := (exists_lift (mk (point a b))).choose_spec
  obtain ⟨h4, h5⟩ := canon_eq_of_sameOrbit ha hb h1 h2 (mk_eq_mk_iff.1 h3).symm
  exact Prod.ext h5 h4

theorem mk_canonLift (t : Tetrahedron) : mk (point (canonLift t).1 (canonLift t).2) = t := by
  obtain ⟨⟨a, b⟩, ha, hb, rfl⟩ := exists_lift t
  rw [canonLift_mk ha hb]
  exact mk_eq_mk_iff.2 (sameOrbit_canon a b).symm

theorem canonLift_mem (t : Tetrahedron) :
    (canonLift t).1 ∈ Icc (0 : ℝ) 4 ∧ (canonLift t).2 ∈ Icc (0 : ℝ) 3 := by
  obtain ⟨⟨a, b⟩, ha, hb, rfl⟩ := exists_lift t
  rw [canonLift_mk ha hb]
  exact ⟨canon_mem ha, hb⟩

/-! ### Comparison of distances -/

/-- The lifts of the second point that are compared: a sign and two numbers between `-6` and
`6`. -/
abbrev LiftIndex := Bool × Fin 13 × Fin 13

/-- The sign of an index. -/
def LiftIndex.sign (c : LiftIndex) : ℝ := if c.1 then 1 else -1

/-- The first coordinate of the translation of an index. -/
def LiftIndex.shift (c : LiftIndex) : ℝ := 4 * ((c.2.1 : ℝ) - 6) + 2 * ((c.2.2 : ℝ) - 6)

/-- The second coordinate of the translation of an index. -/
def LiftIndex.height (c : LiftIndex) : ℝ := 6 * ((c.2.2 : ℝ) - 6)

/-- The lift of the point with coordinates `a`, `b` that belongs to an index. -/
def indexLift (c : LiftIndex) (a b : ℝ) : Plane :=
  point (c.sign * a + c.shift) (c.sign * b + c.height)

theorem sameOrbit_indexLift (c : LiftIndex) (a b : ℝ) :
    SameOrbit (point a b) (indexLift c a b) := by
  obtain ⟨s, m, n⟩ := c
  refine sameOrbit_point_iff.2 ⟨(m : ℤ) - 6, (n : ℤ) - 6, ?_⟩
  cases s
  · refine .inr (point_eq_iff.2 ⟨?_, ?_⟩) <;>
      simp [LiftIndex.sign, LiftIndex.shift, LiftIndex.height]
  · refine .inl (point_eq_iff.2 ⟨?_, ?_⟩) <;>
      simp [LiftIndex.sign, LiftIndex.shift, LiftIndex.height]

theorem dist_point_sq (a b a' b' : ℝ) :
    dist (point a b) (point a' b') ^ 2 = 3 * (a - a') ^ 2 + (b - b') ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp only [point_zero_coord, point_one_coord, Real.dist_eq, sq_abs, ← mul_sub, mul_pow]
  rw [Real.sq_sqrt (by norm_num)]

/-- The squared distance to the lift of an index as a polynomial in the four coordinates. -/
def costPoly (c : LiftIndex) : MvPolynomial (Fin 4) ℝ :=
  C 3 * (X 0 - (C c.sign * X 2 + C c.shift)) ^ 2 + (X 1 - (C c.sign * X 3 + C c.height)) ^ 2

theorem eval_costPoly (c : LiftIndex) (u : Fin 4 → ℝ) :
    eval u (costPoly c) = dist (point (u 0) (u 1)) (indexLift c (u 2) (u 3)) ^ 2 := by
  rw [indexLift, dist_point_sq]
  simp [costPoly]

/-- A nearest lift among the finitely many lifts with an index is a nearest lift. -/
theorem dist_mk_eq_of_forall_le {a b a' b' : ℝ} (ha : a ∈ Icc (0 : ℝ) 4) (hb : b ∈ Icc (0 : ℝ) 3)
    (ha' : a' ∈ Icc (0 : ℝ) 4) (hb' : b' ∈ Icc (0 : ℝ) 3) {c : LiftIndex}
    (h : ∀ c', dist (point a b) (indexLift c a' b') ≤ dist (point a b) (indexLift c' a' b')) :
    dist (mk (point a b)) (mk (indexLift c a' b')) =
      dist (point a b) (indexLift c a' b') := by
  refine le_antisymm (dist_mk_le _ _) ?_
  obtain ⟨z, hz, hd⟩ := exists_dist_eq (point a b) (indexLift c a' b')
  rw [hd]
  replace hz := (sameOrbit_indexLift c a' b').trans hz
  have hid : indexLift (true, 6, 6) a' b' = point a' b' := by
    refine point_eq_iff.2 ⟨?_, ?_⟩ <;> simp [LiftIndex.sign, LiftIndex.shift, LiftIndex.height]
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨h3, h4⟩ := hb
  obtain ⟨h1', h2'⟩ := ha'
  obtain ⟨h3', h4'⟩ := hb'
  obtain ⟨s, m, n, hs⟩ : ∃ (s : Bool) (m n : ℤ), z =
      point ((if s then 1 else -1) * a' + (4 * m + 2 * n))
        ((if s then 1 else -1) * b' + 6 * n) := by
    obtain ⟨m, n, h | h⟩ := sameOrbit_point_iff.1 hz
    · exact ⟨true, m, n, by simpa using h⟩
    · exact ⟨false, m, n, by simpa using h⟩
  by_cases hmn : (-6 ≤ m ∧ m ≤ 6) ∧ (-6 ≤ n ∧ n ≤ 6)
  · -- The lift has an index.
    have hz' : z = indexLift (s, ⟨(m + 6).toNat, by omega⟩, ⟨(n + 6).toNat, by omega⟩) a' b' := by
      have hm : (((m + 6).toNat : ℕ) : ℝ) = m + 6 := by
        have : (((m + 6).toNat : ℕ) : ℤ) = m + 6 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast congrArg (Int.cast (R := ℝ)) this
      have hn : (((n + 6).toNat : ℕ) : ℝ) = n + 6 := by
        have : (((n + 6).toNat : ℕ) : ℤ) = n + 6 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast congrArg (Int.cast (R := ℝ)) this
      rw [hs, indexLift]
      refine point_eq_iff.2 ⟨?_, ?_⟩ <;>
        simp only [LiftIndex.sign, LiftIndex.shift, LiftIndex.height, hm, hn] <;> ring
    rw [hz']
    exact h _
  · -- The other lifts are farther away than the point itself.
    refine (h (true, 6, 6)).trans ?_
    rw [hid]
    refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [hs, dist_point_sq, dist_point_sq]
    have hle : 3 * (a - a') ^ 2 + (b - b') ^ 2 ≤ 57 := by nlinarith
    refine hle.trans ?_
    have hsa : |(if s then (1 : ℝ) else -1) * a'| ≤ 4 := by
      cases s <;> simp [abs_of_nonneg h1', h2']
    have hsb : |(if s then (1 : ℝ) else -1) * b'| ≤ 3 := by
      cases s <;> simp [abs_of_nonneg h3', h4']
    obtain ⟨h5, h6⟩ := abs_le.1 hsa
    obtain ⟨h7, h8⟩ := abs_le.1 hsb
    generalize (if s then (1 : ℝ) else -1) * a' = A at *
    generalize (if s then (1 : ℝ) else -1) * b' = B at *
    by_cases hn : -6 ≤ n ∧ n ≤ 6
    · have hn1 : (-6 : ℝ) ≤ n := by exact_mod_cast hn.1
      have hn2 : (n : ℝ) ≤ 6 := by exact_mod_cast hn.2
      have hm : m ≤ -7 ∨ 7 ≤ m := by omega
      have h9 : 64 ≤ (a - (A + (4 * m + 2 * n))) ^ 2 := by
        rcases hm with hm | hm
        · have hm : (m : ℝ) ≤ -7 := by exact_mod_cast hm
          nlinarith
        · have hm : (7 : ℝ) ≤ m := by exact_mod_cast hm
          nlinarith
      nlinarith [sq_nonneg (b - (B + 6 * n))]
    · have hn : n ≤ -7 ∨ 7 ≤ n := by omega
      have h9 : 64 ≤ (b - (B + 6 * n)) ^ 2 := by
        rcases hn with hn | hn
        · have hn : (n : ℝ) ≤ -7 := by exact_mod_cast hn
          nlinarith
        · have hn : (7 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
      nlinarith [sq_nonneg (a - (A + (4 * m + 2 * n)))]

/-! ### The planning rules -/

/-- The pair of points of the tetrahedron with given coordinates. -/
def pairMk (u : Fin 4 → ℝ) : Tetrahedron × Tetrahedron :=
  (mk (point (u 0) (u 1)), mk (point (u 2) (u 3)))

theorem continuous_pairMk : Continuous pairMk := by
  have h (i j : Fin 4) : Continuous fun u : Fin 4 → ℝ ↦ mk (point (u i) (u j)) :=
    continuous_mk.comp (continuous_point.comp (f := fun u : Fin 4 → ℝ ↦ (u i, u j))
      ((continuous_apply i).prodMk (continuous_apply j)))
  exact (h 0 1).prodMk (h 2 3)

/-- The coordinates of the canonical lifts of a pair of points. -/
def pairLift (p : Tetrahedron × Tetrahedron) : Fin 4 → ℝ :=
  ![(canonLift p.1).1, (canonLift p.1).2, (canonLift p.2).1, (canonLift p.2).2]

theorem pairMk_pairLift (p : Tetrahedron × Tetrahedron) : pairMk (pairLift p) = p :=
  Prod.ext (mk_canonLift p.1) (mk_canonLift p.2)

/-- The affine maps that relate lifts, as polynomials. -/
def movePoly (i : Fin 5) (p : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 4) ℝ :=
  ![p, C 4 - p, C 2 - p, C 6 - p, p - C 4] i

theorem eval_movePoly (u : Fin 4 → ℝ) (i : Fin 5) (p : MvPolynomial (Fin 4) ℝ) :
    eval u (movePoly i p) = move i (eval u p) := by
  fin_cases i <;> simp [movePoly, move]

/-- The affine functions whose signs determine the canonical lift. -/
def cellPoly (i : Fin 6) (p q : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 4) ℝ :=
  ![q, q - C 3, p - C 4, p - C 1, p - C 2, p - C 3] i

theorem moveIndex_eq {u v : Fin 4 → ℝ} {p q : MvPolynomial (Fin 4) ℝ}
    (h : SameSigns (fun i ↦ cellPoly i p q) u v) :
    moveIndex (eval u p) (eval u q) = moveIndex (eval v p) (eval v q) := by
  have h0 := (h 0).1
  have h1 := (h 1).1
  have h2 := (h 2).1
  have h3 := (h 3).2
  have h4 := (h 4).2
  have h5 := (h 5).2
  simp only [cellPoly, Matrix.cons_val, map_sub, eval_C, sub_eq_zero, sub_nonpos]
    at h0 h1 h2 h3 h4 h5
  simp only [moveIndex, h0, h1, h2, h3, h4, h5]

/-- The product of the tetrahedron with itself is the disjoint union of five locally closed sets on
which the canonical lifts are continuous and all comparisons of distances of lifts are locally
constant. -/
theorem exists_pair_strata : ∃ S : Fin 5 → Set (Tetrahedron × Tetrahedron), IsPartition S ∧
    (∀ j, IsLocallyClosed (S j)) ∧ (∀ j, ContinuousOn pairLift (S j)) ∧
    ∀ j, ∀ x ∈ S j, ∀ᶠ y in 𝓝[S j] x, ∀ c c' : LiftIndex,
      (eval (pairLift y) (costPoly c) ≤ eval (pairLift y) (costPoly c') ↔
        eval (pairLift x) (costPoly c) ≤ eval (pairLift x) (costPoly c')) := by
  have hK {u : Fin 4 → ℝ} (hu : u ∈ Icc (0 : Fin 4 → ℝ) ![4, 3, 4, 3]) :
      (u 0 ∈ Icc (0 : ℝ) 4 ∧ u 1 ∈ Icc (0 : ℝ) 3) ∧ u 2 ∈ Icc (0 : ℝ) 4 ∧ u 3 ∈ Icc (0 : ℝ) 3 :=
    ⟨⟨⟨hu.1 0, hu.2 0⟩, hu.1 1, hu.2 1⟩, ⟨hu.1 2, hu.2 2⟩, hu.1 3, hu.2 3⟩
  obtain ⟨S, h1, h2, h3, h4⟩ := exists_strata_of_section
    (K := Icc (0 : Fin 4 → ℝ) ![4, 3, 4, 3]) isCompact_Icc continuous_pairMk (fun p ↦ by
      refine ⟨pairLift p, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, pairMk_pairLift p⟩ <;> fin_cases i
      exacts [(canonLift_mem p.1).1.1, (canonLift_mem p.1).2.1, (canonLift_mem p.2).1.1,
        (canonLift_mem p.2).2.1, (canonLift_mem p.1).1.2, (canonLift_mem p.1).2.2,
        (canonLift_mem p.2).1.2, (canonLift_mem p.2).2.2]) pairLift
    (fun k : Fin 5 × Fin 5 ↦ ![movePoly k.1 (X 0), X 1, movePoly k.2 (X 2), X 3])
    (fun i : Fin 6 ⊕ Fin 6 ↦ i.elim (cellPoly · (X 0) (X 1)) (cellPoly · (X 2) (X 3)))
    (fun z _ ↦ ⟨(moveIndex (z 0) (z 1), moveIndex (z 2) (z 3)), fun y hy hs ↦ by
      have hy' := hK hy
      have e1 := moveIndex_eq (fun i ↦ hs (.inl i))
      have e2 := moveIndex_eq (fun i ↦ hs (.inr i))
      simp only [eval_X] at e1 e2
      funext i
      fin_cases i <;>
        simp [pairLift, pairMk, canonLift_mk hy'.1.1 hy'.1.2, canonLift_mk hy'.2.1 hy'.2.2,
          eval_movePoly, canon, e1, e2]⟩)
    (fun c : LiftIndex × LiftIndex ↦ costPoly c.1 - costPoly c.2)
  refine ⟨S, h1, h2, h3, fun j x hx ↦ (h4 j x hx).mono fun y hy c c' ↦ ?_⟩
  simpa only [map_sub, sub_nonpos] using (hy (c, c')).2

open Classical in
/-- An index that is minimal for a relation, if there is one. -/
def minIndex (R : LiftIndex → LiftIndex → Prop) : LiftIndex :=
  if h : ∃ c, ∀ c', R c c' then h.choose else (true, 0, 0)

/-- The index of the chosen nearest lift. -/
def pairIndex (p : Tetrahedron × Tetrahedron) : LiftIndex :=
  minIndex fun c c' ↦ eval (pairLift p) (costPoly c) ≤ eval (pairLift p) (costPoly c')

theorem pairIndex_le (p : Tetrahedron × Tetrahedron) (c : LiftIndex) :
    eval (pairLift p) (costPoly (pairIndex p)) ≤ eval (pairLift p) (costPoly c) := by
  have h : ∃ c, ∀ c', eval (pairLift p) (costPoly c) ≤ eval (pairLift p) (costPoly c') := by
    obtain ⟨c, -, hc⟩ := Finset.univ.exists_min_image
      (fun c : LiftIndex ↦ eval (pairLift p) (costPoly c)) Finset.univ_nonempty
    exact ⟨c, fun c' ↦ hc c' (Finset.mem_univ _)⟩
  unfold pairIndex minIndex
  rw [dite_eq_left h]
  exact h.choose_spec c

/-- The segment from the first canonical lift to the lift of an index of the second one. -/
def indexSegment (c : LiftIndex) (u : Fin 4 → ℝ) : C(I, Tetrahedron) :=
  segment (point (u 0) (u 1)) (indexLift c (u 2) (u 3))

theorem continuous_indexSegment (c : LiftIndex) : Continuous (indexSegment c) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h1 : Continuous fun v : (Fin 4 → ℝ) × I ↦ point (v.1 0) (v.1 1) :=
    continuous_point.comp (f := fun v : (Fin 4 → ℝ) × I ↦ (v.1 0, v.1 1)) (by fun_prop)
  have h2 : Continuous fun v : (Fin 4 → ℝ) × I ↦ indexLift c (v.1 2) (v.1 3) :=
    continuous_point.comp (f := fun v : (Fin 4 → ℝ) × I ↦
      (c.sign * v.1 2 + c.shift, c.sign * v.1 3 + c.height)) (by fun_prop)
  change Continuous fun v : (Fin 4 → ℝ) × I ↦
    mk (AffineMap.lineMap (point (v.1 0) (v.1 1)) (indexLift c (v.1 2) (v.1 3)) (v.2 : ℝ))
  simp only [AffineMap.lineMap_apply_module]
  fun_prop

/-- The chosen geodesic between two points. -/
def pairGeodesic (p : Tetrahedron × Tetrahedron) : GX Tetrahedron :=
  ⟨indexSegment (pairIndex p) (pairLift p), isGeodesic_segment (dist_mk_eq_of_forall_le
    (canonLift_mem p.1).1 (canonLift_mem p.1).2 (canonLift_mem p.2).1 (canonLift_mem p.2).2
    fun c ↦ by
      have h := pairIndex_le p c
      rw [eval_costPoly, eval_costPoly] at h
      exact (sq_le_sq₀ dist_nonneg dist_nonneg).1 h)⟩

theorem π_pairGeodesic (p : Tetrahedron × Tetrahedron) : π (pairGeodesic p) = p := by
  refine Prod.ext ?_ ?_
  · change mk (AffineMap.lineMap _ _ (0 : ℝ)) = p.1
    rw [AffineMap.lineMap_apply_zero]
    exact mk_canonLift p.1
  · change mk (AffineMap.lineMap _ _ (1 : ℝ)) = p.2
    rw [AffineMap.lineMap_apply_one]
    exact (mk_eq_mk_iff.2 (sameOrbit_indexLift _ _ _).symm).trans (mk_canonLift p.2)

end Tetrahedron

open Tetrahedron in
/-- The product of the regular tetrahedron with itself is the disjoint union of five locally compact
sets with geodesic motion planning rules (arXiv:2306.11059, Theorem 3.1). -/
theorem tetrahedron_GC_upper : GC Tetrahedron ≤ 4 := by
  obtain ⟨S, hS, hloc, hlift, hconst⟩ := exists_pair_strata
  have hc (j : Fin 5) : ContinuousOn pairGeodesic (S j) := by
    intro x hx
    refine tendsto_subtype_rng.2 ?_
    have h : ContinuousWithinAt (fun p ↦ indexSegment (pairIndex x) (pairLift p)) (S j) x :=
      (continuous_indexSegment _).continuousAt.comp_continuousWithinAt (hlift j x hx)
    refine h.congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [hconst j x hx] with y hy
    have hi : pairIndex y = pairIndex x :=
      congrArg minIndex (funext fun c ↦ funext fun c' ↦ propext (hy c c'))
    change indexSegment (pairIndex y) (pairLift y) = _
    rw [hi]
  exact iInf₂_le_of_le 4 ⟨S, hS, fun j ↦ (hloc j).locallyCompactSpace, fun j ↦
    ⟨⟨(S j).domRestrict pairGeodesic, (hc j).domRestrict, fun x ↦ π_pairGeodesic x⟩⟩⟩
    (by norm_num)

/-- The geodesic complexity of the regular tetrahedron is three or four (arXiv:2306.11059,
Theorem 1.1). -/
theorem tetrahedron_GC_eq : GC Tetrahedron = 3 ∨ GC Tetrahedron = 4 := by
  have h1 := tetrahedron_GC
  have h2 := tetrahedron_GC_upper
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (by simp) h2)
  rw [← hn] at h1 h2 ⊢
  have h3 : 3 ≤ n := by exact_mod_cast h1
  have h4 : n ≤ 4 := by exact_mod_cast h2
  obtain rfl | rfl : n = 3 ∨ n = 4 := by omega
  exacts [.inl rfl, .inr rfl]

end GeodesicComplexity
