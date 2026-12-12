module

public import TopComb.OddMaps.IcosahedronCover

@[expose] public section

/-!
# The 600-cell

The 120 vertices of the 600-cell inscribed in `S³`: the 8 points `±eᵢ`, the 16 points
`(±½, ±½, ±½, ±½)`, and the 96 even coordinate permutations of `(±φ/2, ±½, ±φ⁻¹/2, 0)`, where
`φ` is the golden ratio. Their coordinates lie in `¼ ℤ[√5]`; the vertices are stored exactly
(`Vec`, four times the point, with coordinates `a + b√5` for integers `a`, `b`), and the finite
checks below are decided by the kernel.

* Packing: distinct vertices make an angle at least `π/5`, so their Euclidean distance is at
  least `φ⁻¹` (`pi_div_five_le_angle`, `inv_goldenRatio_le_dist`), and both bounds are attained.
  Up to sign, any two distinct vertices make an angle at least `π/5` (`abs_inner_le`); the 60
  lines through the vertices form a projective code (`pi_div_five_le_projCode`).
* Covering: every point of `S³` is within angle `arccos ((3 + √5)/(4√2))` of a vertex
  (`exists_inner_ge`), and the centre of the cell spanned by `e₀`, `(φ/2, ½, φ⁻¹/2, 0)`,
  `(φ/2, ½, −φ⁻¹/2, 0)`, `(φ/2, φ⁻¹/2, 0, ½)` is at exactly this angle from its nearest
  vertices (`cellCentre_inner_le`, `cellCentre_inner_eq`), so this is the covering radius.

The covering proof uses that the vertices form a group under quaternion multiplication (the
binary icosahedral group): left multiplication by a vertex `v` is an isometry preserving the
vertex set, so a point whose nearest vertex is `v` is moved to a point whose nearest vertex is
`e₀`. Such a point lies in the cone over the Voronoi cell of `e₀`, which is cut out by the twelve
neighbours `(φ/2, u)` of `e₀`; the `u` form an icosahedron, and the covering inequality of the
icosahedron (`icosa_quadratic_le`) bounds the cone.

From the formalization of arXiv:2301.00246 (`papers/2301.00246`): Remark 5.9. The packing part
serves Remark 4.2 of arXiv:2106.14677 as well.
-/

noncomputable section
namespace TopComb.OddMaps.Hexacosichoron
open Rips
open scoped InnerProductSpace RealInnerProductSpace goldenRatio

/-! ### Exact arithmetic in `ℤ[√5]` -/

/-- The number `a + b√5`. -/
structure Coord where
  a : ℤ
  b : ℤ
deriving DecidableEq

namespace Coord

instance : Zero Coord := ⟨⟨0, 0⟩⟩
instance : Add Coord := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg Coord := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub Coord := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul Coord := ⟨fun x y => ⟨x.a * y.a + 5 * x.b * y.b, x.a * y.b + x.b * y.a⟩⟩

/-- The real number `a + b√5`. -/
def val (x : Coord) : ℝ := x.a + x.b * √5

theorem sqrt5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

@[simp] theorem val_zero : val 0 = 0 := by simp [val, show (0 : Coord) = ⟨0, 0⟩ from rfl]
@[simp] theorem val_add (x y : Coord) : val (x + y) = val x + val y := by
  simp only [val, show x + y = ⟨x.a + y.a, x.b + y.b⟩ from rfl]; push_cast; ring
@[simp] theorem val_neg (x : Coord) : val (-x) = -val x := by
  simp only [val, show -x = ⟨-x.a, -x.b⟩ from rfl]; push_cast; ring
@[simp] theorem val_sub (x y : Coord) : val (x - y) = val x - val y := by
  simp only [val, show x - y = ⟨x.a - y.a, x.b - y.b⟩ from rfl]; push_cast; ring
@[simp] theorem val_mul (x y : Coord) : val (x * y) = val x * val y := by
  simp only [val, show x * y = ⟨x.a * y.a + 5 * x.b * y.b, x.a * y.b + x.b * y.a⟩ from rfl]
  push_cast
  linear_combination (-(x.b : ℝ) * y.b) * sqrt5_sq

/-- A sufficient test for `0 ≤ a + b√5`, decidable by evaluation. -/
def nonnegB (x : Coord) : Bool :=
  if 0 ≤ x.a then (decide (0 ≤ x.b) || decide (5 * x.b * x.b ≤ x.a * x.a))
  else (decide (0 ≤ x.b) && decide (x.a * x.a ≤ 5 * x.b * x.b))

theorem val_nonneg_of_nonnegB {x : Coord} (h : x.nonnegB = true) : 0 ≤ x.val := by
  have s0 : 0 ≤ √5 := Real.sqrt_nonneg 5
  have s2 := sqrt5_sq
  unfold nonnegB at h
  unfold val
  split_ifs at h with ha
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · have : (0 : ℝ) ≤ x.b := by exact_mod_cast of_decide_eq_true h
      have : (0 : ℝ) ≤ x.a := by exact_mod_cast ha
      positivity
    · have h' : (5 : ℝ) * x.b * x.b ≤ x.a * x.a := by exact_mod_cast of_decide_eq_true h
      have ha' : (0 : ℝ) ≤ x.a := by exact_mod_cast ha
      by_contra hc
      nlinarith [mul_self_nonneg ((x.b : ℝ) * √5)]
  · obtain ⟨hb, h⟩ := Bool.and_eq_true_iff.mp h
    have hb' : (0 : ℝ) ≤ x.b := by exact_mod_cast of_decide_eq_true hb
    have h' : (x.a : ℝ) * x.a ≤ 5 * x.b * x.b := by exact_mod_cast of_decide_eq_true h
    have ha' : (x.a : ℝ) < 0 := by exact_mod_cast not_le.mp ha
    by_contra hc
    nlinarith [mul_nonneg hb' s0]

end Coord

/-! ### Vectors -/

/-- A vector of `ℝ⁴` with coordinates in `ℤ[√5]`. A vertex of the 600-cell is stored as four
times its coordinates. -/
structure Vec where
  x0 : Coord
  x1 : Coord
  x2 : Coord
  x3 : Coord
deriving DecidableEq

namespace Vec

def ofFn (f : Fin 4 → Coord) : Vec := ⟨f 0, f 1, f 2, f 3⟩
def neg (v : Vec) : Vec := ⟨-v.x0, -v.x1, -v.x2, -v.x3⟩
def dot (v w : Vec) : Coord := v.x0 * w.x0 + v.x1 * w.x1 + v.x2 * w.x2 + v.x3 * w.x3
/-- Quaternion multiplication, the coordinates being the real part and the `i`, `j`, `k`
parts. -/
def mul (v w : Vec) : Vec :=
  ⟨v.x0 * w.x0 - v.x1 * w.x1 - v.x2 * w.x2 - v.x3 * w.x3,
   v.x0 * w.x1 + v.x1 * w.x0 + v.x2 * w.x3 - v.x3 * w.x2,
   v.x0 * w.x2 - v.x1 * w.x3 + v.x2 * w.x0 + v.x3 * w.x1,
   v.x0 * w.x3 + v.x1 * w.x2 - v.x2 * w.x1 + v.x3 * w.x0⟩
def scale4 (v : Vec) : Vec :=
  ⟨⟨4 * v.x0.a, 4 * v.x0.b⟩, ⟨4 * v.x1.a, 4 * v.x1.b⟩, ⟨4 * v.x2.a, 4 * v.x2.b⟩,
   ⟨4 * v.x3.a, 4 * v.x3.b⟩⟩

/-- The vector of `ℝ⁴` with the real coordinates of `v`. -/
def raw (v : Vec) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![v.x0.val, v.x1.val, v.x2.val, v.x3.val]

/-- The point of `ℝ⁴` stored by `v`: a quarter of `raw v`. -/
def toR (v : Vec) : EuclideanSpace ℝ (Fin 4) := (4 : ℝ)⁻¹ • v.raw

end Vec

/-! ### Real quaternions -/

theorem inner_eq (x y : EuclideanSpace ℝ (Fin 4)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
  simp only [star_trivial]
  ring

/-- Quaternion multiplication on `ℝ⁴`. -/
def qmul (x y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2,
    x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1,
    x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0]

/-- Quaternion conjugation on `ℝ⁴`. -/
def qconj (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x 0, -x 1, -x 2, -x 3]

theorem inner_qmul_qconj (a y b : EuclideanSpace ℝ (Fin 4)) :
    ⟪qmul (qconj a) y, b⟫ = ⟪y, qmul a b⟫ := by
  simp only [inner_eq, qmul, qconj]
  simp
  ring

theorem norm_sq_qmul (x y : EuclideanSpace ℝ (Fin 4)) :
    ‖qmul x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_eq, qmul]
  simp
  ring

theorem norm_qconj (x : EuclideanSpace ℝ (Fin 4)) : ‖qconj x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [← real_inner_self_eq_norm_sq, inner_eq, qconj]
  simp

theorem qmul_e0 (x : EuclideanSpace ℝ (Fin 4)) :
    qmul x (EuclideanSpace.single 0 1) = x := by
  ext i
  fin_cases i <;> simp [qmul]

namespace Vec

@[simp] theorem raw_apply (v : Vec) :
    v.raw 0 = v.x0.val ∧ v.raw 1 = v.x1.val ∧ v.raw 2 = v.x2.val ∧ v.raw 3 = v.x3.val := by
  simp [raw]

theorem inner_raw (v w : Vec) : ⟪v.raw, w.raw⟫ = (v.dot w).val := by
  simp [inner_eq, raw, dot]

theorem inner_toR (v w : Vec) : ⟪v.toR, w.toR⟫ = (v.dot w).val / 16 := by
  rw [toR, toR, real_inner_smul_left, real_inner_smul_right, inner_raw]
  ring

theorem raw_mul (v w : Vec) : (v.mul w).raw = qmul v.raw w.raw := by
  ext i
  fin_cases i <;> simp [raw, mul, qmul]

theorem raw_scale4 (v : Vec) : v.scale4.raw = (4 : ℝ) • v.raw := by
  ext i
  fin_cases i <;> simp [raw, scale4, Coord.val] <;> ring

theorem toR_mul {v w u : Vec} (h : v.mul w = u.scale4) : qmul v.toR w.toR = u.toR := by
  have e := congrArg raw h
  rw [raw_mul, raw_scale4] at e
  ext i
  have ei := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z i) e
  simp only [qmul, toR, PiLp.smul_apply, smul_eq_mul] at ei ⊢
  fin_cases i <;> simp at ei ⊢ <;> linear_combination (1 / 16 : ℝ) * ei

theorem toR_neg (v : Vec) : v.neg.toR = -v.toR := by
  ext i
  fin_cases i <;> simp [toR, raw, neg]

end Vec

/-! ### The vertices -/

/-- The 8 vertices `±eᵢ` (times four). -/
def axisVerts : List Vec := [0, 1, 2, 3].flatMap fun (i : Fin 4) =>
  [(⟨4, 0⟩ : Coord), ⟨-4, 0⟩].map fun s => Vec.ofFn fun j => if j = i then s else 0

/-- The 16 vertices `(±½, ±½, ±½, ±½)` (times four). -/
def halfVerts : List Vec :=
  [(⟨2, 0⟩ : Coord), ⟨-2, 0⟩].flatMap fun s0 => [(⟨2, 0⟩ : Coord), ⟨-2, 0⟩].flatMap fun s1 =>
    [(⟨2, 0⟩ : Coord), ⟨-2, 0⟩].flatMap fun s2 => [(⟨2, 0⟩ : Coord), ⟨-2, 0⟩].map fun s3 =>
      ⟨s0, s1, s2, s3⟩

/-- The twelve even permutations of `{0, 1, 2, 3}`. -/
def evenPerms : List (Fin 4 → Fin 4) :=
  [![0, 1, 2, 3], ![0, 2, 3, 1], ![0, 3, 1, 2], ![1, 0, 3, 2], ![1, 2, 0, 3], ![1, 3, 2, 0],
   ![2, 0, 1, 3], ![2, 1, 3, 0], ![2, 3, 0, 1], ![3, 0, 2, 1], ![3, 1, 0, 2], ![3, 2, 1, 0]]

/-- `x` and `-x`. -/
def pm (x : Coord) : List Coord := [x, -x]

/-- The 96 vertices: even permutations of `(±φ/2, ±½, ±φ⁻¹/2, 0)` (times four, so
`4 · φ/2 = 1 + √5`, `4 · ½ = 2`, `4 · φ⁻¹/2 = −1 + √5`). -/
def evenVerts : List Vec := evenPerms.flatMap fun σ => (pm ⟨1, 1⟩).flatMap fun p =>
  (pm ⟨2, 0⟩).flatMap fun h => (pm ⟨-1, 1⟩).map fun q =>
    Vec.ofFn fun j => ![p, h, q, 0] (σ j)

/-- The 120 vertices of the 600-cell (times four). -/
def vertices : List Vec := axisVerts ++ halfVerts ++ evenVerts

/-- The twelve neighbours of `e₀`, the vertices with first coordinate `φ/2`. -/
def nbrs : List Vec := vertices.filter fun v => v.x0 = ⟨1, 1⟩

theorem evenPerms_bijective : ∀ σ ∈ evenPerms, Function.Bijective σ := by decide +kernel

theorem vertices_length : vertices.length = 120 := by decide +kernel

theorem vertices_nodup : vertices.Nodup := by decide +kernel

theorem dot_self_of_mem : ∀ v ∈ vertices, v.dot v = ⟨16, 0⟩ := by decide +kernel

theorem neg_mem : ∀ v ∈ vertices, v.neg ∈ vertices := by decide +kernel

/-- The possible values of `16 ⟨v, w⟩` for vertices `v ≠ ±w`: `0`, `±8`, `±(4 + 4√5)`,
`±(4√5 − 4)`. -/
private def dotValues : List Coord := [⟨-4, -4⟩, ⟨-8, 0⟩, ⟨4, -4⟩, 0, ⟨-4, 4⟩, ⟨8, 0⟩, ⟨4, 4⟩]

private theorem dot_mem_dotValues : ∀ v ∈ vertices, ∀ w ∈ vertices, v ≠ w → v ≠ w.neg →
    v.dot w ∈ dotValues := by
  decide +kernel

private theorem mul_nbrs_mem : ∀ v ∈ vertices, ∀ w ∈ nbrs, ∃ u ∈ vertices,
    v.mul w = u.scale4 := by
  decide +kernel

theorem norm_toR {v : Vec} (hv : v ∈ vertices) : ‖v.toR‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← real_inner_self_eq_norm_sq,
    Vec.inner_toR, dot_self_of_mem v hv]
  simp [Coord.val]

/-- A vertex as a point of `S³`. -/
def point (v : Vec) (hv : v ∈ vertices) : S 3 :=
  ⟨v.toR, mem_sphere_zero_iff_norm.mpr (norm_toR hv)⟩

/-- The 120 vertices as a set of points of `S³`. -/
def points : Finset (S 3) := (vertices.attach.map fun v => point v.1 v.2).toFinset

theorem card_points_le : points.card ≤ 120 := by
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map, List.length_attach, vertices_length]

theorem mem_points {v : Vec} (hv : v ∈ vertices) : point v hv ∈ points :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨v, hv⟩, List.mem_attach _ _, rfl⟩)

/-! ### Packing -/

private theorem gold_eq : (1 + √5) / 4 = φ / 2 := by rw [Real.goldenRatio]; ring

/-- Up to sign, distinct vertices `v ≠ ±w` satisfy `|⟨v, w⟩| ≤ φ/2 = cos (π/5)`. -/
theorem abs_inner_le {v w : Vec} (hv : v ∈ vertices) (hw : w ∈ vertices) (h₁ : v ≠ w)
    (h₂ : v ≠ w.neg) : |⟪v.toR, w.toR⟫| ≤ φ / 2 := by
  rw [Vec.inner_toR, ← gold_eq, abs_le]
  have s0 : 0 ≤ √5 := Real.sqrt_nonneg 5
  have s1 : 2 ≤ √5 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hm := dot_mem_dotValues v hv w hw h₁ h₂
  simp only [dotValues, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h <;> rw [h] <;>
    simp [Coord.val, show (0 : Coord) = ⟨0, 0⟩ from rfl] <;>
    first | (constructor <;> linarith) | linarith

/-- Distinct vertices satisfy `⟨v, w⟩ ≤ φ/2`. -/
theorem inner_le {v w : Vec} (hv : v ∈ vertices) (hw : w ∈ vertices) (h : v ≠ w) :
    ⟪v.toR, w.toR⟫ ≤ φ / 2 := by
  by_cases h₂ : v = w.neg
  · subst h₂
    rw [Vec.toR_neg, inner_neg_left, real_inner_self_eq_norm_sq, norm_toR hw]
    linarith [Real.goldenRatio_pos]
  · exact (le_abs_self _).trans (abs_inner_le hv hw h h₂)

theorem arccos_half_goldenRatio : Real.arccos (φ / 2) = Real.pi / 5 := by
  rw [← gold_eq, ← Real.cos_pi_div_five, Real.arccos_cos (by positivity)
    (by linarith [Real.pi_pos])]

/-- Distinct vertices make an angle at least `π/5` (Remark 5.9 of arXiv:2301.00246). -/
theorem pi_div_five_le_angle {v w : Vec} (hv : v ∈ vertices) (hw : w ∈ vertices) (h : v ≠ w) :
    Real.pi / 5 ≤ InnerProductGeometry.angle v.toR w.toR := by
  rw [InnerProductGeometry.angle, norm_toR hv, norm_toR hw, mul_one, div_one,
    ← arccos_half_goldenRatio]
  exact Real.arccos_le_arccos (inner_le hv hw h)

/-- Distinct vertices are at Euclidean distance at least `φ⁻¹` (Remark 5.9 of
arXiv:2301.00246). -/
theorem inv_goldenRatio_le_dist {v w : Vec} (hv : v ∈ vertices) (hw : w ∈ vertices)
    (h : v ≠ w) : φ⁻¹ ≤ dist v.toR w.toR := by
  rw [dist_eq_norm]
  have hi := inner_le hv hw h
  have e : ‖v.toR - w.toR‖ ^ 2 = 2 - 2 * ⟪v.toR, w.toR⟫ := by
    rw [@norm_sub_sq_real, norm_toR hv, norm_toR hw]; ring
  have g : φ⁻¹ ^ 2 = 2 - φ := by
    rw [Real.inv_goldenRatio, neg_sq, Real.goldenConj_sq, ← Real.one_sub_goldenConj]
    ring
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), e, g]
  linarith

/-- The vertices `e₀` and `(φ/2, ½, φ⁻¹/2, 0)`. -/
def e0 : Vec := ⟨⟨4, 0⟩, 0, 0, 0⟩
def a1 : Vec := ⟨⟨1, 1⟩, ⟨2, 0⟩, ⟨-1, 1⟩, 0⟩
/-- The vertices `(φ/2, ½, −φ⁻¹/2, 0)` and `(φ/2, φ⁻¹/2, 0, ½)`. -/
def a2 : Vec := ⟨⟨1, 1⟩, ⟨2, 0⟩, ⟨1, -1⟩, 0⟩
def a3 : Vec := ⟨⟨1, 1⟩, ⟨-1, 1⟩, 0, ⟨2, 0⟩⟩

theorem e0_mem : e0 ∈ vertices := by decide +kernel
theorem a1_mem : a1 ∈ vertices := by decide +kernel
theorem a2_mem : a2 ∈ vertices := by decide +kernel
theorem a3_mem : a3 ∈ vertices := by decide +kernel

/-- The four vertices `e₀`, `a₁`, `a₂`, `a₃` are pairwise at angle `π/5`: the bound
`pi_div_five_le_angle` is attained. -/
theorem inner_cell : ∀ v ∈ [e0, a1, a2, a3], ∀ w ∈ [e0, a1, a2, a3], v ≠ w →
    ⟪v.toR, w.toR⟫ = φ / 2 := by
  have key : ∀ v ∈ [e0, a1, a2, a3], ∀ w ∈ [e0, a1, a2, a3], v ≠ w →
      v.dot w = ⟨4, 4⟩ := by decide +kernel
  intro v hv w hw h
  rw [Vec.inner_toR, key v hv w hw h, ← gold_eq]
  simp [Coord.val]
  ring

/-! ### Lines -/

def Coord.posB (x : Coord) : Bool := x.nonnegB && x != 0

/-- The first nonzero coordinate is positive: one vertex from each antipodal pair. -/
def Vec.isRep (v : Vec) : Bool :=
  if v.x0 ≠ 0 then v.x0.posB else if v.x1 ≠ 0 then v.x1.posB else
    if v.x2 ≠ 0 then v.x2.posB else v.x3.posB

/-- One vertex from each of the 60 antipodal pairs. -/
def lineReps : List Vec := vertices.filter Vec.isRep

theorem lineReps_length : lineReps.length = 60 := by decide +kernel

theorem lineReps_cover : ∀ v ∈ vertices, v ∈ lineReps ∨ v.neg ∈ lineReps := by decide +kernel

private theorem lineReps_neg : ∀ v ∈ lineReps, ∀ w ∈ lineReps, v ≠ w.neg := by decide +kernel

theorem lineReps_sub : ∀ v ∈ lineReps, v ∈ vertices := fun _ h => List.mem_of_mem_filter h

/-- The 60 lines through the vertices of the 600-cell form a projective code of 60 points in
`ℝP³` with minimal angle `π/5` (Remark 4.2 of arXiv:2106.14677). -/
theorem pi_div_five_le_projCode : Real.pi / 5 ≤ projCode 3 60 := by
  have hn : lineReps.Nodup := vertices_nodup.filter _
  let f : Fin 60 → S 3 := fun i =>
    point (lineReps.get (i.cast lineReps_length.symm)) (lineReps_sub _ (List.get_mem _ _))
  refine le_projCode_of_lifted_code (by norm_num) f fun i j hij => ?_
  set v := lineReps.get (i.cast lineReps_length.symm)
  set w := lineReps.get (j.cast lineReps_length.symm)
  have hv : v ∈ lineReps := List.get_mem _ _
  have hw : w ∈ lineReps := List.get_mem _ _
  have hvw : v ≠ w := fun e => hij (by
    have := (hn.get_inj_iff).mp e
    exact Fin.ext (by simpa using congrArg Fin.val this))
  have ha := abs_inner_le (lineReps_sub v hv) (lineReps_sub w hw) hvw (lineReps_neg v hv w hw)
  rw [← arccos_half_goldenRatio]
  apply le_min
  · rw [angle_formula]
    exact Real.arccos_le_arccos ((le_abs_self _).trans ha)
  · rw [angle_formula]
    change Real.arccos (φ / 2) ≤ Real.arccos ⟪v.toR, -w.toR⟫_ℝ
    rw [inner_neg_right]
    exact Real.arccos_le_arccos ((neg_le_abs _).trans ha)

/-! ### Covering -/

/-- The cosine `(3 + √5)/(4√2) = φ²/(2√2)` of the angle between the centre of a cell of the
600-cell and its vertices. -/
def coverCos : ℝ := (3 + √5) / (4 * √2)

theorem coverCos_sq : coverCos ^ 2 = (2 + 3 * φ) / 8 := by
  have h5 := Coord.sqrt5_sq
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < √2 := by positivity
  rw [coverCos, div_pow, mul_pow, h2, Real.goldenRatio]
  field_simp
  linear_combination 8 * h5

theorem coverCos_pos : 0 < coverCos := by unfold coverCos; positivity

private theorem mul_gold {x y t : ℝ} (h : x + (φ - 1) * y ≤ (2 - φ) * t) :
    φ * x + y ≤ (φ - 1) * t := by
  have hφ := Real.goldenRatio_sq
  have h' := mul_le_mul_of_nonneg_left h Real.goldenRatio_pos.le
  nlinarith [congrArg (· * y) hφ, congrArg (· * t) hφ]

/-- A point in the cone over the Voronoi cell of `e₀`, cut out by the twelve neighbours of `e₀`,
makes an angle at most `arccos coverCos` with `e₀`. -/
theorem le_of_forall_nbrs {z : EuclideanSpace ℝ (Fin 4)}
    (hz : ∀ w ∈ nbrs, ⟪z, w.toR⟫ ≤ z 0) : coverCos * ‖z‖ ≤ z 0 := by
  have hφ := Real.goldenRatio_sq
  have h5 : √5 = 2 * φ - 1 := by rw [Real.goldenRatio]; ring
  -- the twelve neighbours, as linear inequalities in the coordinates
  have use : ∀ p0 q0 p1 q1 p2 q2 p3 q3 : ℤ,
      (⟨⟨p0, q0⟩, ⟨p1, q1⟩, ⟨p2, q2⟩, ⟨p3, q3⟩⟩ : Vec) ∈ nbrs →
      ((p0 + q0 * (2 * φ - 1)) * z 0 + (p1 + q1 * (2 * φ - 1)) * z 1 +
        (p2 + q2 * (2 * φ - 1)) * z 2 + (p3 + q3 * (2 * φ - 1)) * z 3) / 4 ≤ z 0 := by
    intro p0 q0 p1 q1 p2 q2 p3 q3 hw
    have := hz _ hw
    rw [inner_eq] at this
    simp only [Vec.toR, PiLp.smul_apply, smul_eq_mul, Vec.raw_apply, Coord.val, h5] at this
    linarith
  set t := z 0
  -- the three pairs of coordinates, each from four neighbours
  have g1 : |z 1| + (φ - 1) * |z 2| ≤ (2 - φ) * t := by
    have n1 := use 1 1 2 0 (-1) 1 0 0 (by decide +kernel)
    have n2 := use 1 1 2 0 1 (-1) 0 0 (by decide +kernel)
    have n3 := use 1 1 (-2) 0 (-1) 1 0 0 (by decide +kernel)
    have n4 := use 1 1 (-2) 0 1 (-1) 0 0 (by decide +kernel)
    push_cast at n1 n2 n3 n4
    rcases abs_cases (z 1) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      rcases abs_cases (z 2) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] <;> linarith
  have g2 : |z 3| + (φ - 1) * |z 1| ≤ (2 - φ) * t := by
    have n1 := use 1 1 (-1) 1 0 0 2 0 (by decide +kernel)
    have n2 := use 1 1 1 (-1) 0 0 2 0 (by decide +kernel)
    have n3 := use 1 1 (-1) 1 0 0 (-2) 0 (by decide +kernel)
    have n4 := use 1 1 1 (-1) 0 0 (-2) 0 (by decide +kernel)
    push_cast at n1 n2 n3 n4
    rcases abs_cases (z 1) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      rcases abs_cases (z 3) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] <;> linarith
  have g3 : |z 2| + (φ - 1) * |z 3| ≤ (2 - φ) * t := by
    have n1 := use 1 1 0 0 2 0 (-1) 1 (by decide +kernel)
    have n2 := use 1 1 0 0 2 0 1 (-1) (by decide +kernel)
    have n3 := use 1 1 0 0 (-2) 0 (-1) 1 (by decide +kernel)
    have n4 := use 1 1 0 0 (-2) 0 1 (-1) (by decide +kernel)
    push_cast at n1 n2 n3 n4
    rcases abs_cases (z 2) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      rcases abs_cases (z 3) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] <;> linarith
  set A := |z 3|
  set B := |z 2|
  set C := |z 1|
  -- the three forms of the icosahedral inequality are at most `(φ - 1) t`
  have f1 : B + φ * C ≤ (φ - 1) * t := by have := mul_gold g1; linarith
  have f2 : φ * A + C ≤ (φ - 1) * t := mul_gold g2
  have f3 : A + φ * B ≤ (φ - 1) * t := by have := mul_gold g3; linarith
  have hA : 0 ≤ A := abs_nonneg _
  have hB : 0 ≤ B := abs_nonneg _
  have hC : 0 ≤ C := abs_nonneg _
  have q := icosa_quadratic_le hA hB hC
  set M := max (max (B + φ * C) (φ * A + C)) (A + φ * B)
  have hM : M ≤ (φ - 1) * t := max_le (max_le f1 f2) f3
  have hM0 : 0 ≤ M := (by positivity : 0 ≤ B + φ * C).trans
    ((le_max_left _ _).trans (le_max_left _ _))
  have hφ1 : 0 < φ - 1 := sub_pos.mpr Real.one_lt_goldenRatio
  have ht : 0 ≤ t := (mul_nonneg_iff_of_pos_left hφ1).mp (hM0.trans hM)
  have hsq : M ^ 2 ≤ ((φ - 1) * t) ^ 2 := pow_le_pow_left₀ hM0 hM 2
  have e : ((φ - 1) * t) ^ 2 = (2 - φ) * t ^ 2 := by linear_combination t ^ 2 * hφ
  have hn : ‖z‖ ^ 2 = t ^ 2 + C ^ 2 + B ^ 2 + A ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq]; simp only [A, B, C, sq_abs]; ring
  rw [← sq_le_sq₀ (mul_nonneg coverCos_pos.le (norm_nonneg _)) ht, mul_pow, coverCos_sq, hn]
  linarith

/-- Every vector `y` of `ℝ⁴` makes an angle at most `arccos coverCos` with some vertex of the
600-cell: the covering radius of the 600-cell (Remark 5.9 of arXiv:2301.00246). -/
theorem exists_inner_ge (y : EuclideanSpace ℝ (Fin 4)) :
    ∃ v ∈ vertices, coverCos * ‖y‖ ≤ ⟪y, v.toR⟫ := by
  classical
  obtain ⟨v, hv, hmax⟩ := vertices.toFinset.exists_max_image (fun v => ⟪y, v.toR⟫)
    ⟨e0, List.mem_toFinset.mpr e0_mem⟩
  rw [List.mem_toFinset] at hv
  refine ⟨v, hv, ?_⟩
  set z := qmul (qconj v.toR) y
  have hz0 : z 0 = ⟪y, v.toR⟫ := by
    have := inner_qmul_qconj v.toR y (EuclideanSpace.single 0 1)
    rw [qmul_e0, EuclideanSpace.inner_single_right] at this
    simpa using this
  have hzn : ‖z‖ = ‖y‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_qmul, norm_qconj, norm_toR hv,
      one_pow, one_mul]
  have key := le_of_forall_nbrs (z := z) fun w hw => by
    obtain ⟨u, hu, e⟩ := mul_nbrs_mem v hv w hw
    rw [hz0, inner_qmul_qconj, Vec.toR_mul e]
    exact hmax u (List.mem_toFinset.mpr hu)
  rwa [hzn, hz0] at key

/-- Every point of `S³` is within angle `arccos coverCos` of a vertex of the 600-cell. -/
theorem exists_angle_le (x : S 3) :
    ∃ v, ∃ hv : v ∈ vertices, θ x (point v hv) ≤ Real.arccos coverCos := by
  obtain ⟨v, hv, h⟩ := exists_inner_ge x.val
  refine ⟨v, hv, ?_⟩
  rw [angle_formula]
  apply Real.arccos_le_arccos
  simpa [unit x, point] using h

/-- The centre of the cell spanned by `e₀`, `a₁`, `a₂`, `a₃` (four times the sum of the four
vertices). -/
def cellSum : Vec := ⟨⟨7, 3⟩, ⟨3, 1⟩, 0, ⟨2, 0⟩⟩

private theorem cellSum_check : ∀ v ∈ vertices, (cellSum.dot e0 - cellSum.dot v).nonnegB := by
  decide +kernel

private theorem cellSum_eq : ∀ v ∈ [e0, a1, a2, a3], cellSum.dot v = ⟨28, 12⟩ := by
  decide +kernel

private theorem norm_raw_cellSum : ‖cellSum.raw‖ = 4 * √(7 + 3 * √5) := by
  have e : cellSum.dot cellSum = ⟨112, 48⟩ := by decide
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← real_inner_self_eq_norm_sq,
    Vec.inner_raw, mul_pow, Real.sq_sqrt (by positivity), e]
  simp only [Coord.val]
  push_cast
  ring

private theorem coverCos_mul : coverCos * (4 * √(7 + 3 * √5)) = 7 + 3 * √5 := by
  have h5 := Coord.sqrt5_sq
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq : √(7 + 3 * √5) ^ 2 = 7 + 3 * √5 := Real.sq_sqrt (by positivity)
  have hp : 0 < √2 := by positivity
  -- `3 + √5 = √2 · √(7 + 3√5)`
  have e : 3 + √5 = √2 * √(7 + 3 * √5) := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, h2, hq]
    linear_combination h5
  rw [coverCos, e]
  field_simp
  rw [hq]

/-- No vertex is closer to the centre of the cell spanned by `e₀`, `a₁`, `a₂`, `a₃` than at
angle `arccos coverCos`. -/
theorem cellCentre_inner_le {v : Vec} (hv : v ∈ vertices) :
    ⟪cellSum.raw, v.toR⟫ ≤ coverCos * ‖cellSum.raw‖ := by
  have h := Coord.val_nonneg_of_nonnegB (cellSum_check v hv)
  rw [Coord.val_sub, cellSum_eq e0 (by simp)] at h
  rw [Vec.toR, real_inner_smul_right, Vec.inner_raw, norm_raw_cellSum, coverCos_mul]
  simp only [Coord.val] at h ⊢
  push_cast at h ⊢
  linarith

/-- The four vertices of the cell are at angle exactly `arccos coverCos` from its centre. -/
theorem cellCentre_inner_eq : ∀ v ∈ [e0, a1, a2, a3],
    ⟪cellSum.raw, v.toR⟫ = coverCos * ‖cellSum.raw‖ := by
  intro v hv
  rw [Vec.toR, real_inner_smul_right, Vec.inner_raw, cellSum_eq v hv, norm_raw_cellSum,
    coverCos_mul]
  simp only [Coord.val]
  push_cast
  ring

end TopComb.OddMaps.Hexacosichoron
