module

public import FewVertices.SevenVertexEmbedding
public import FewVertices.Polyhedron
public import Mathlib.Analysis.Convex.GaugeRescale

@[expose] public section

/-! # Remark 11: the seven-vertex complex is a 3-ball with octahedral boundary

Remark 11 of arXiv:2109.04855 describes its complex `Σ` as a triangulation of a 3-ball whose
boundary is an octahedron. Combinatorially, every triangle of `Σ` lies in one or two of its
tetrahedra (`remark11_triangle_card`), and the triangles in exactly one tetrahedron span the
boundary complex of the octahedron with antipodal pairs `{1,6}`, `{2,3}`, `{4,5}`
(`remark11_boundary`). The eight tetrahedra around `v` form the cone over the octahedron with
antipodal pairs `{1,4}`, `{2,5}`, `{3,6}` (`remark11_link`).

Topologically, the straight realization of `SevenVertexEmbedding` maps `Σ` onto the polyhedron
`hull` cut out by the planes of the eight boundary triangles. It covers the polyhedron: a
decision tree of planes through triangles of `Σ` places every point of the polyhedron in one
tetrahedron, whose barycentric coordinates are then nonnegative. The realization is injective,
so it is a homeomorphism from `Σ` onto this compact convex body, and the gauge homeomorphism
takes the body onto the closed unit ball and its frontier, the image of the boundary complex,
onto the unit sphere (`remark11_ball`).
-/

noncomputable section
namespace FewVertices

open Finset TopComb Metric

/-- The triangles of the complex `Σ` of Remark 11 that lie in exactly one of its tetrahedra. -/
def remark11BoundaryTriangles : Finset (Finset (Fin 7)) :=
  (univ.powersetCard 3).filter fun s => (remark11Facets.filter (s ⊆ ·)).card = 1

/-- The boundary complex of `Σ`: the nonempty subsets of the triangles of `Σ` that lie in exactly
one of its tetrahedra. -/
def sevenVertexBoundary : Cx 6 where
  faces := {s | s.Nonempty ∧ ∃ t ∈ remark11BoundaryTriangles, s ⊆ t}
  nonempty_of_mem _ hs := hs.1
  down_closed _ hs _ hsub hne := by
    obtain ⟨_, t, ht, hs⟩ := hs
    exact ⟨hne, t, ht, hsub.trans hs⟩

/-- The boundary complex of the octahedron on the vertices `a, a', b, b', c, c'` with antipodal
pairs `{a,a'}`, `{b,b'}`, `{c,c'}`: the nonempty sets of these vertices containing no antipodal
pair. -/
def octahedron (a a' b b' c c' : Fin 7) : Cx 6 where
  faces := {s | s.Nonempty ∧ s ⊆ {a, a', b, b', c, c'} ∧ ¬ {a, a'} ⊆ s ∧ ¬ {b, b'} ⊆ s ∧
    ¬ {c, c'} ⊆ s}
  nonempty_of_mem _ hs := hs.1
  down_closed _ hs _ hsub hne := ⟨hne, hsub.trans hs.2.1, fun h => hs.2.2.1 (h.trans hsub),
    fun h => hs.2.2.2.1 (h.trans hsub), fun h => hs.2.2.2.2 (h.trans hsub)⟩

/-- **Remark 11 of arXiv:2109.04855, triangles.** Every triangle of `Σ` lies in one or two of
its tetrahedra. -/
theorem remark11_triangle_card : ∀ s : Finset (Fin 7), s.card = 3 →
    (∃ t ∈ remark11Facets, s ⊆ t) →
      (remark11Facets.filter (s ⊆ ·)).card = 1 ∨ (remark11Facets.filter (s ⊆ ·)).card = 2 := by
  decide +kernel

/-- **Remark 11 of arXiv:2109.04855, boundary.** The boundary complex of `Σ` is the boundary of
the octahedron with antipodal pairs `{1,6}`, `{2,3}`, `{4,5}`. -/
theorem remark11_boundary : sevenVertexBoundary = octahedron 1 6 2 3 4 5 := by
  apply cx_eq_of_faces_eq
  ext s
  change (s.Nonempty ∧ ∃ t ∈ remark11BoundaryTriangles, s ⊆ t) ↔
    (s.Nonempty ∧ s ⊆ {1, 6, 2, 3, 4, 5} ∧ ¬ {1, 6} ⊆ s ∧ ¬ {2, 3} ⊆ s ∧ ¬ {4, 5} ⊆ s)
  revert s
  decide +kernel

/-- **Remark 11 of arXiv:2109.04855, the tetrahedra around `v`.** The link of the vertex `v`
(label `0`) in `Σ` is the boundary of the octahedron with antipodal pairs `{1,4}`, `{2,5}`,
`{3,6}`; so the eight tetrahedra containing `v` form the cone from `v` over this octahedron. -/
theorem remark11_link : ∀ s : Finset (Fin 7),
    (s.Nonempty ∧ 0 ∉ s ∧ insert 0 s ∈ sevenVertexComplex.faces) ↔
      s ∈ (octahedron 1 4 2 5 3 6).faces := by
  change ∀ s : Finset (Fin 7),
    (s.Nonempty ∧ 0 ∉ s ∧ ((insert 0 s).Nonempty ∧ ∃ t ∈ remark11Facets, insert 0 s ⊆ t)) ↔
      (s.Nonempty ∧ s ⊆ {1, 4, 2, 5, 3, 6} ∧ ¬ {1, 4} ⊆ s ∧ ¬ {2, 5} ⊆ s ∧ ¬ {3, 6} ⊆ s)
  decide +kernel

namespace SevenVertexBall

open Polyhedron SevenVertexEmbedding

/-- The eight facet functionals of the hull, in the order of `boundaryTriangle`. -/
def hullFacet : Fin 8 → Fin 4 → ℤ :=
  ![![1, 0, 0, -1],
    ![1, 0, 0, 1],
    ![2, -1, 0, 1],
    ![3, -1, -1, 0],
    ![2, 1, -1, 1],
    ![3, 2, -1, 0],
    ![2, 0, 1, 1],
    ![3, -1, 2, 0]]

/-- The boundary triangles, the zero sets of the facet functionals. -/
def boundaryTriangle : Fin 8 → Finset (Fin 7) :=
  ![{1,3,5}, {2,4,6}, {1,2,4}, {1,3,4}, {3,4,6}, {3,5,6}, {2,5,6}, {1,2,5}]

/-- The tetrahedra of `Σ`, in the order of `remark11Facets`. -/
def tetrahedron : Fin 11 → Finset (Fin 7) :=
  ![{1,2,3,4}, {3,4,5,6}, {5,6,1,2}, {0,1,2,3}, {0,2,3,4}, {0,3,4,5}, {0,4,5,6}, {0,5,6,1},
    {0,6,1,2}, {0,1,3,5}, {0,2,4,6}]

/-- Denominators of the barycentric coordinates in each tetrahedron. -/
def baryDen : Fin 11 → ℕ := ![18, 18, 18, 9, 3, 9, 3, 9, 3, 27, 9]

/-- Numerators of the barycentric coordinates: row `i`, column `v` is `baryDen i` times the
barycentric coordinate of the vertex `v` in tetrahedron `i` (zero if `v` is not a vertex). -/
def baryNum : Fin 11 → Fin 7 → Fin 4 → ℤ :=
  ![![0, ![-3, 6, 0, 3], ![18, -6, -6, 0], ![12, -6, 0, 6], ![-9, 6, 6, -9], 0, 0],
    ![0, 0, 0, ![-3, -6, 6, 3], ![18, 12, -6, 0], ![12, 6, -6, 6], ![-9, -12, 6, -9]],
    ![0, ![12, 0, 6, 6], ![-9, 6, -12, -9], 0, 0, ![-3, 0, -6, 3], ![18, -6, 12, 0]],
    ![![9, -6, -6, 9], ![0, 2, -1, 3], ![0, 3, 3, -9], ![0, 1, 4, -3], 0, 0, 0],
    ![![3, -6, 0, -3], 0, ![0, 5, -1, 3], ![0, 3, 0, 3], ![0, -2, 1, -3], 0, 0],
    ![![9, 12, -6, 9], 0, 0, ![0, -1, 2, 3], ![0, -6, 3, -9], ![0, -5, 1, -3], 0],
    ![![3, 6, -6, -3], 0, 0, 0, ![0, -4, 5, 3], ![0, -3, 3, 3], ![0, 1, -2, -3]],
    ![![9, -6, 12, 9], ![0, 4, -5, -3], 0, 0, 0, ![0, -1, -1, 3], ![0, 3, -6, -9]],
    ![![3, 0, 6, -3], ![0, 0, -3, 3], ![0, 1, 1, -3], 0, 0, 0, ![0, -1, -4, 3]],
    ![![27, 0, 0, -27], ![0, 6, -3, 9], 0, ![0, -3, 6, 9], 0, ![0, -3, -3, 9], 0],
    ![![9, 0, 0, 9], 0, ![0, 3, -3, -3], 0, ![0, 0, 3, -3], 0, ![0, -3, 0, -3]]]

theorem tetrahedron_image : univ.image tetrahedron = remark11Facets := by decide +kernel

theorem boundaryTriangle_image : univ.image boundaryTriangle = remark11BoundaryTriangles := by
  decide +kernel

/-- The value of an integer functional at a vertex of the realization. -/
def height (g : Fin 4 → ℤ) (v : Fin 7) : ℤ :=
  g 0 + g 1 * coordinates v 0 + g 2 * coordinates v 1 + g 3 * coordinates v 2

theorem eval_position (g : Fin 4 → ℤ) (v : Fin 7) : eval g (position v) = height g v := by
  simp [eval, height, position, Fin.sum_univ_three]
  ring

theorem height_hullFacet_nonneg : ∀ k v, 0 ≤ height (hullFacet k) v := by decide +kernel

theorem height_hullFacet_eq_zero : ∀ k v, height (hullFacet k) v = 0 ↔ v ∈ boundaryTriangle k := by
  decide +kernel

theorem hullFacet_const_pos : ∀ k, 0 < hullFacet k 0 := by decide

theorem hullFacet_linear : ∀ k, ∃ i : Fin 3, hullFacet k i.succ ≠ 0 := by decide

theorem baryNum_sum :
    ∀ i (c : Fin 4), ∑ v, baryNum i v c = if c = 0 then (baryDen i : ℤ) else 0 := by
  decide +kernel

theorem baryNum_coord : ∀ i (j : Fin 3) (c : Fin 4),
    ∑ v, coordinates v j * baryNum i v c = if c = j.succ then (baryDen i : ℤ) else 0 := by
  decide +kernel

theorem baryNum_eq_zero : ∀ i v, v ∉ tetrahedron i → baryNum i v = 0 := by decide +kernel

theorem baryDen_pos : ∀ i, 0 < baryDen i := by decide

/-- The straight realization of `Σ` from `SevenVertexEmbedding`. -/
def realize (x : Fin 7 → ℝ) : Point 3 := ∑ v, x v • position v

theorem continuous_realize : Continuous realize :=
  continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const

/-- The convex hull of the six outer vertices, cut out by the planes of the eight boundary
triangles. -/
def hull : Set (Point 3) := region hullFacet

theorem eval_realize {x : Fin 7 → ℝ} (hx : ∑ v, x v = 1) (g : Fin 4 → ℤ) :
    eval g (realize x) = ∑ v, x v * height g v := by
  simp only [realize, eval_sum g x position hx, eval_position]

theorem realize_mem_hull {x : Fin 7 → ℝ} (hx : x ∈ Simplex 6) : realize x ∈ hull := fun k => by
  rw [eval_realize hx.2]
  exact sum_nonneg fun v _ => mul_nonneg (hx.1 v) (by exact_mod_cast height_hullFacet_nonneg k v)

/-- A point of the simplex realized on the plane of a boundary triangle is supported on it. -/
theorem supp_subset_of_eval_eq_zero {x : Fin 7 → ℝ} (hx : x ∈ Simplex 6) {k : Fin 8}
    (h : eval (hullFacet k) (realize x) = 0) : supp x ⊆ boundaryTriangle k := by
  rw [eval_realize hx.2] at h
  have hz := (sum_eq_zero_iff_of_nonneg fun v _ =>
    mul_nonneg (hx.1 v) (by exact_mod_cast height_hullFacet_nonneg k v)).mp h
  intro v hv
  rw [← height_hullFacet_eq_zero]
  rcases mul_eq_zero.mp (hz v (mem_univ v)) with h0 | h0
  · exact absurd h0 (mem_supp.mp hv)
  · exact_mod_cast h0

/-- The barycentric coordinates of `y` with respect to tetrahedron `i`. -/
def baryPoint (i : Fin 11) (y : Point 3) (v : Fin 7) : ℝ := eval (baryNum i v) y / baryDen i

theorem baryDen_ne_zero (i : Fin 11) : (baryDen i : ℝ) ≠ 0 := by
  exact_mod_cast (baryDen_pos i).ne'

theorem sum_baryPoint (i : Fin 11) (y : Point 3) : ∑ v, baryPoint i y v = 1 := by
  have hc (c : Fin 4) : ∑ v, (baryNum i v c : ℝ) = if c = 0 then (baryDen i : ℝ) else 0 := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (baryNum_sum i c)
    push_cast at h
    rw [h]
  simp only [baryPoint, ← sum_div, eval, sum_add_distrib]
  rw [sum_comm]
  simp only [← sum_mul, hc, Fin.succ_ne_zero, ite_false, zero_mul, sum_const_zero, ite_true,
    add_zero]
  exact div_self (baryDen_ne_zero i)

theorem realize_baryPoint (i : Fin 11) (y : Point 3) : realize (baryPoint i y) = y := by
  have hc (j : Fin 3) (c : Fin 4) : ∑ v, (coordinates v j : ℝ) * (baryNum i v c : ℝ) =
      if c = j.succ then (baryDen i : ℝ) else 0 := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (baryNum_coord i j c)
    push_cast at h
    rw [h]
  ext j
  have hp (v : Fin 7) : (position v) j = (coordinates v j : ℝ) := by simp [position]
  simp only [realize, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, hp, baryPoint, eval]
  simp only [div_mul_eq_mul_div, ← sum_div, add_mul, sum_add_distrib, sum_mul]
  rw [sum_comm]
  have e1 : ∑ v, (baryNum i v 0 : ℝ) * coordinates v j = 0 := by
    rw [← (hc j 0).trans (ite_eq_right (Fin.succ_ne_zero j).symm)]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have e2 (l : Fin 3) : ∑ v, (baryNum i v l.succ : ℝ) * y l * coordinates v j =
      (if l.succ = j.succ then (baryDen i : ℝ) else 0) * y l := by
    rw [← hc j l.succ, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [e1, zero_add, sum_congr rfl fun l _ => e2 l]
  simp only [Fin.succ_inj, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  field_simp [baryDen_ne_zero i]

theorem baryPoint_mem {i : Fin 11} {y : Point 3} (h : ∀ v, 0 ≤ eval (baryNum i v) y) :
    baryPoint i y ∈ sevenVertexComplex.space := by
  have hs : baryPoint i y ∈ Simplex 6 :=
    ⟨fun v => div_nonneg (h v) (Nat.cast_nonneg _), sum_baryPoint i y⟩
  refine ⟨hs.1, hs.2, supp_nonempty_of_mem_Simplex hs, tetrahedron i, ?_, ?_⟩
  · rw [← tetrahedron_image]
    exact mem_image_of_mem _ (mem_univ i)
  · intro v hv
    by_contra hvi
    apply mem_supp.mp hv
    simp [baryPoint, baryNum_eq_zero i v hvi, eval]

/-- Local tactic for the leaves of the decision tree in `exists_bary_nonneg`. -/
local macro "bary_leaf" : tactic =>
  `(tactic| (intro v; fin_cases v <;> simp [eval, baryNum, Fin.sum_univ_three] <;> linarith))

set_option maxHeartbeats 4000000 in
/-- Every point of the hull lies in one of the eleven tetrahedra. The case distinction is a
decision tree over planes through triangles of `Σ`; at each leaf the barycentric coordinates of
one tetrahedron are nonnegative, a linear consequence of the inequalities along the branch and
the facet inequalities of the hull. -/
theorem exists_bary_nonneg {y : Point 3} (hy : y ∈ hull) :
    ∃ i, ∀ v, 0 ≤ eval (baryNum i v) y := by
  have h0 : 0 ≤ eval (hullFacet 0) y := hy 0
  have h1 : 0 ≤ eval (hullFacet 1) y := hy 1
  have h2 : 0 ≤ eval (hullFacet 2) y := hy 2
  have h3 : 0 ≤ eval (hullFacet 3) y := hy 3
  have h4 : 0 ≤ eval (hullFacet 4) y := hy 4
  have h5 : 0 ≤ eval (hullFacet 5) y := hy 5
  have h6 : 0 ≤ eval (hullFacet 6) y := hy 6
  have h7 : 0 ≤ eval (hullFacet 7) y := hy 7
  simp [eval, hullFacet, Fin.sum_univ_three] at h0 h1 h2 h3 h4 h5 h6 h7
  rcases le_total 0 ((0 : ℝ) + 1 * y 0 + 4 * y 1 + -3 * y 2) with _ | _
  · rcases le_total 0 ((0 : ℝ) + -1 * y 0 + -1 * y 1 + 3 * y 2) with _ | _
    · rcases le_total 0 ((0 : ℝ) + 2 * y 0 + -1 * y 1 + 3 * y 2) with _ | _
      · exact ⟨9, by bary_leaf⟩
      · rcases le_total 0 ((-3 : ℝ) + -4 * y 0 + 2 * y 1 + -3 * y 2) with _ | _
        · exact ⟨1, by bary_leaf⟩
        · exact ⟨5, by bary_leaf⟩
    · rcases le_total 0 ((0 : ℝ) + -5 * y 0 + 1 * y 1 + -3 * y 2) with _ | _
      · rcases le_total 0 ((-3 : ℝ) + -4 * y 0 + 2 * y 1 + -3 * y 2) with _ | _
        · rcases le_total 0 ((1 : ℝ) + 2 * y 0 + -2 * y 1 + -1 * y 2) with _ | _
          · rcases le_total 0 ((0 : ℝ) + -1 * y 0 + 1 * y 1 + 1 * y 2) with _ | _
            · exact ⟨6, by bary_leaf⟩
            · exact ⟨10, by bary_leaf⟩
          · exact ⟨1, by bary_leaf⟩
        · rcases le_total 0 ((0 : ℝ) + -1 * y 0 + 2 * y 1 + 3 * y 2) with _ | _
          · exact ⟨5, by bary_leaf⟩
          · rcases le_total 0 ((0 : ℝ) + -1 * y 0 + 1 * y 1 + 1 * y 2) with _ | _
            · exact ⟨6, by bary_leaf⟩
            · exact ⟨10, by bary_leaf⟩
      · rcases le_total 0 ((-3 : ℝ) + 2 * y 0 + 2 * y 1 + -3 * y 2) with _ | _
        · rcases le_total 0 ((1 : ℝ) + -2 * y 0 + 0 * y 1 + -1 * y 2) with _ | _
          · rcases le_total 0 ((0 : ℝ) + 1 * y 0 + 0 * y 1 + 1 * y 2) with _ | _
            · exact ⟨4, by bary_leaf⟩
            · exact ⟨10, by bary_leaf⟩
          · exact ⟨0, by bary_leaf⟩
        · rcases le_total 0 ((0 : ℝ) + 2 * y 0 + -1 * y 1 + 3 * y 2) with _ | _
          · exact ⟨3, by bary_leaf⟩
          · rcases le_total 0 ((0 : ℝ) + 1 * y 0 + 0 * y 1 + 1 * y 2) with _ | _
            · exact ⟨4, by bary_leaf⟩
            · exact ⟨10, by bary_leaf⟩
  · rcases le_total 0 ((0 : ℝ) + 2 * y 0 + -1 * y 1 + 3 * y 2) with _ | _
    · rcases le_total 0 ((0 : ℝ) + -1 * y 0 + 2 * y 1 + 3 * y 2) with _ | _
      · exact ⟨9, by bary_leaf⟩
      · rcases le_total 0 ((1 : ℝ) + 0 * y 0 + 2 * y 1 + -1 * y 2) with _ | _
        · rcases le_total 0 ((0 : ℝ) + -1 * y 0 + -1 * y 1 + 3 * y 2) with _ | _
          · exact ⟨7, by bary_leaf⟩
          · exact ⟨8, by bary_leaf⟩
        · rcases le_total 0 ((-3 : ℝ) + 2 * y 0 + -4 * y 1 + -3 * y 2) with _ | _
          · exact ⟨2, by bary_leaf⟩
          · exact ⟨7, by bary_leaf⟩
    · rcases le_total 0 ((0 : ℝ) + 4 * y 0 + -5 * y 1 + -3 * y 2) with _ | _
      · rcases le_total 0 ((1 : ℝ) + 0 * y 0 + 2 * y 1 + -1 * y 2) with _ | _
        · rcases le_total 0 ((0 : ℝ) + -1 * y 0 + -1 * y 1 + 3 * y 2) with _ | _
          · exact ⟨7, by bary_leaf⟩
          · rcases le_total 0 ((0 : ℝ) + 0 * y 0 + 1 * y 1 + -1 * y 2) with _ | _
            · exact ⟨10, by bary_leaf⟩
            · exact ⟨8, by bary_leaf⟩
        · rcases le_total 0 ((-3 : ℝ) + 2 * y 0 + -4 * y 1 + -3 * y 2) with _ | _
          · exact ⟨2, by bary_leaf⟩
          · exact ⟨7, by bary_leaf⟩
      · rcases le_total 0 ((0 : ℝ) + -1 * y 0 + -1 * y 1 + 3 * y 2) with _ | _
        · rcases le_total 0 ((-3 : ℝ) + -4 * y 0 + 2 * y 1 + -3 * y 2) with _ | _
          · rcases le_total 0 ((1 : ℝ) + 2 * y 0 + -2 * y 1 + -1 * y 2) with _ | _
            · exact ⟨6, by bary_leaf⟩
            · exact ⟨1, by bary_leaf⟩
          · rcases le_total 0 ((0 : ℝ) + -1 * y 0 + 2 * y 1 + 3 * y 2) with _ | _
            · exact ⟨5, by bary_leaf⟩
            · exact ⟨6, by bary_leaf⟩
        · rcases le_total 0 ((1 : ℝ) + 2 * y 0 + -2 * y 1 + -1 * y 2) with _ | _
          · rcases le_total 0 ((0 : ℝ) + -1 * y 0 + 1 * y 1 + 1 * y 2) with _ | _
            · exact ⟨6, by bary_leaf⟩
            · exact ⟨10, by bary_leaf⟩
          · exact ⟨1, by bary_leaf⟩

/-- The realization maps `Σ` onto the hull. -/
theorem image_realize : realize '' sevenVertexComplex.space = hull := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact realize_mem_hull ⟨hx.1, hx.2.1⟩
  · intro y hy
    obtain ⟨i, hi⟩ := exists_bary_nonneg hy
    exact ⟨baryPoint i y, baryPoint_mem hi, realize_baryPoint i y⟩

theorem isCompact_space : IsCompact sevenVertexComplex.space :=
  (isCompact_Simplex 6).of_isClosed_subset sevenVertexComplex.isClosed_space
    fun _ hx => ⟨hx.1, hx.2.1⟩

theorem isCompact_hull : IsCompact hull :=
  image_realize ▸ isCompact_space.image continuous_realize

theorem zero_mem_interior_hull : (0 : Point 3) ∈ interior hull :=
  strict_subset_interior hullFacet fun k => by
    simpa [eval] using hullFacet_const_pos k

theorem frontier_hull : frontier hull = {y | y ∈ hull ∧ ∃ k, eval (hullFacet k) y = 0} :=
  frontier_region hullFacet hullFacet_linear

/-- The realization of a point of `Σ` lies on the frontier of the hull exactly when the point
lies in the boundary complex. -/
theorem realize_mem_frontier_iff {x : Fin 7 → ℝ} (hx : x ∈ sevenVertexComplex.space) :
    realize x ∈ frontier hull ↔ x ∈ sevenVertexBoundary.space := by
  have hs : x ∈ Simplex 6 := ⟨hx.1, hx.2.1⟩
  rw [frontier_hull]
  constructor
  · rintro ⟨-, k, hk⟩
    refine ⟨hx.1, hx.2.1, supp_nonempty_of_mem_Simplex hs, boundaryTriangle k, ?_,
      supp_subset_of_eval_eq_zero hs hk⟩
    rw [← boundaryTriangle_image]
    exact mem_image_of_mem _ (mem_univ k)
  · rintro ⟨-, -, -, t, ht, hst⟩
    rw [← boundaryTriangle_image] at ht
    obtain ⟨k, -, rfl⟩ := mem_image.mp ht
    refine ⟨realize_mem_hull hs, k, ?_⟩
    rw [eval_realize hs.2]
    apply sum_eq_zero
    intro v _
    by_cases hv : v ∈ supp x
    · rw [(height_hullFacet_eq_zero k v).mpr (hst hv)]
      simp
    · rw [notMem_supp.mp hv, zero_mul]

end SevenVertexBall

open SevenVertexBall Polyhedron in
/-- **Remark 11 of arXiv:2109.04855, 3-ball.** The complex `Σ` is homeomorphic to the closed
unit ball in `ℝ³` by a homeomorphism that takes its boundary complex onto the unit sphere. -/
theorem remark11_ball : ∃ h : sevenVertexComplex.space ≃ₜ closedBall (0 : Point 3) 1,
    ∀ x, (h x : Point 3) ∈ sphere (0 : Point 3) 1 ↔
      (x : Fin 7 → ℝ) ∈ sevenVertexBoundary.space := by
  have : CompactSpace sevenVertexComplex.space := isCompact_iff_compactSpace.mp isCompact_space
  have hbij : Function.Bijective fun x : sevenVertexComplex.space =>
      (⟨realize x, image_realize ▸ Set.mem_image_of_mem realize x.2⟩ : hull) := by
    refine ⟨fun x y hxy => Subtype.ext (SevenVertexEmbedding.injective_on x.2 y.2
      (congrArg Subtype.val hxy)), fun y => ?_⟩
    have hy : (y : Point 3) ∈ realize '' sevenVertexComplex.space := by
      rw [image_realize]
      exact y.2
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let φ : sevenVertexComplex.space ≃ₜ hull :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
      ((continuous_realize.comp continuous_subtype_val).subtype_mk _)
  obtain ⟨H, -, hcl, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (show Convex ℝ hull from convex_region hullFacet) ⟨0, zero_mem_interior_hull⟩
    isCompact_hull.isBounded
  rw [isCompact_hull.isClosed.closure_eq] at hcl
  refine ⟨φ.trans ((H.image hull).trans (Homeomorph.setCongr hcl)), fun x => ?_⟩
  change H (realize x) ∈ sphere (0 : Point 3) 1 ↔ _
  rw [← hfr, H.injective.mem_set_image, realize_mem_frontier_iff x.2]

end FewVertices
