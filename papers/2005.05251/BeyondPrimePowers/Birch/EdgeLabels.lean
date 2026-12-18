module

public import BeyondPrimePowers.Birch.Drawing
public import TopComb.Planar.JordanIndex
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Edge labels seen from a point outside the drawing

Integer increments add to the winding number around each triangle. Changing the chosen vertex
arguments switches the mod-two edge labels.
-/

namespace BeyondPrimePowers.Birch

open Finset Set TauCeti TopComb.Planar
open scoped unitInterval

noncomputable section

variable {N : ℕ} (D : Drawing N) {p : ℂ} (hp : p ∉ D.trace)

/-- The direction to a drawn vertex from a point outside the drawing. -/
abbrev Drawing.vertexDirection (i : Fin (N + 1)) : Circle :=
  direction (D.vertex i - p) (sub_ne_zero.mpr (fun h => hp (h ▸ D.vertex_mem_trace i)))

/-- A choice of real arguments at all the vertices, relative to a viewpoint. -/
abbrev Drawing.VertexLifts :=
  ∀ i : Fin (N + 1), AngleLift (D.vertexDirection hp i)

include hp in
theorem Drawing.edge_avoids (i j : Fin (N + 1)) (t : I) : D.edge i j t ≠ p :=
  fun h => hp (h ▸ D.edge_mem_trace i j t)

/-- The integer increment on a drawn edge when the vertex arguments are fixed. -/
def Drawing.edgeIncrement (lifts : D.VertexLifts hp) (i j : Fin (N + 1)) : ℤ :=
  angleIncrement (directionPath (D.edge i j) p (D.edge_avoids hp i j)) (lifts i) (lifts j)

theorem Drawing.edgeIncrement_swap (lifts : D.VertexLifts hp) (i j : Fin (N + 1)) :
    D.edgeIncrement hp lifts j i = -D.edgeIncrement hp lifts i j := by
  rw [Drawing.edgeIncrement, Drawing.edgeIncrement, ← angleIncrement_symm]
  apply angleIncrement_congr _ rfl rfl
  intro t
  apply Circle.ext
  rw [coe_directionPath_apply]
  change (D.edge j i t - p) / ‖D.edge j i t - p‖ =
    (directionPath (D.edge i j) p (D.edge_avoids hp i j) (unitInterval.symm t) : ℂ)
  rw [coe_directionPath_apply, ← D.edge_symm i j]
  rfl

@[simp]
theorem Drawing.edgeIncrement_diag (lifts : D.VertexLifts hp) (i : Fin (N + 1)) :
    D.edgeIncrement hp lifts i i = 0 := by
  have h := D.edgeIncrement_swap hp lifts i i
  omega

/-- Shifting the chosen arguments changes each edge increment by the difference of the shifts. -/
theorem Drawing.edgeIncrement_shift (lifts : D.VertexLifts hp) (s : Fin (N + 1) → ℤ)
    (i j : Fin (N + 1)) :
    D.edgeIncrement hp (fun k => (lifts k).shift (s k)) i j =
      D.edgeIncrement hp lifts i j + s i - s j := angleIncrement_shift ..

/-- The integer sum around the oriented triple `i,j,k`. -/
def Drawing.triangleIndex (lifts : D.VertexLifts hp) (i j k : Fin (N + 1)) : ℤ :=
  D.edgeIncrement hp lifts i j + D.edgeIncrement hp lifts j k + D.edgeIncrement hp lifts k i

include hp in
theorem Drawing.triangle_avoids (i j k : Fin (N + 1)) (t : I) : D.triangle i j k t ≠ p := by
  intro h
  apply hp
  have hm : p ∈ range (D.triangle i j k) := ⟨t, h⟩
  rw [Drawing.triangle, Path.trans_range, Path.trans_range] at hm
  rcases hm with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
  · exact hu ▸ D.edge_mem_trace i j u
  · exact hu ▸ D.edge_mem_trace j k u
  · exact hu ▸ D.edge_mem_trace k i u

/-- The integer edge sum equals the winding of the drawn triangle. -/
theorem Drawing.triangleIndex_eq_winding (lifts : D.VertexLifts hp) (i j k : Fin (N + 1)) :
    D.triangleIndex hp lifts i j k = winding (D.triangle i j k) p (D.triangle_avoids hp i j k) := by
  let e := D.edge i j
  let f := D.edge j k
  let g := D.edge k i
  have hf : ∀ t, (f.trans g) t ≠ p := by
    intro t h
    have hmem : p ∈ range (f.trans g) := ⟨t, h⟩
    rw [Path.trans_range] at hmem
    rcases hmem with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact D.edge_avoids hp j k u hu
    · exact D.edge_avoids hp k i u hu
  have hl : ∀ t, (e.trans (f.trans g)) t ≠ p := D.triangle_avoids hp i j k
  change _ = Circle.degree (directionPath (e.trans (f.trans g)) p hl)
  rw [← angleIncrement_loop (directionPath (e.trans (f.trans g)) p hl) (lifts i)]
  rw [directionPath_trans e (f.trans g) (D.edge_avoids hp i j) hf,
    directionPath_trans f g (D.edge_avoids hp j k) (D.edge_avoids hp k i)]
  rw [angleIncrement_trans _ _ _ (lifts j) _, angleIncrement_trans _ _ _ (lifts k) _]
  exact add_assoc ..

/-- The Jordan index condition on an integer triangle label. -/
theorem Drawing.triangleIndex_bound (lifts : D.VertexLifts hp) (i j k : Fin (N + 1)) :
    -1 ≤ D.triangleIndex hp lifts i j k ∧ D.triangleIndex hp lifts i j k ≤ 1 := by
  by_cases hij : i = j
  · subst j
    simp [Drawing.triangleIndex, D.edgeIncrement_swap hp lifts i k]
  by_cases hjk : j = k
  · subst k
    simp [Drawing.triangleIndex, D.edgeIncrement_swap hp lifts i j]
  by_cases hki : k = i
  · subst k
    simp [Drawing.triangleIndex, D.edgeIncrement_swap hp lifts i j]
  have hsimple := D.isSimpleLoop_triangle hij hjk hki
  rw [D.triangleIndex_eq_winding hp]
  by_cases hin : p ∈ filledHull (range (D.triangle i j k))
  · rcases Int.isUnit_iff.mp
      (hsimple.isUnit_winding_of_mem_filledHull (D.triangle_avoids hp i j k) hin) with h | h <;>
      simp [h]
  · simp [hsimple.winding_eq_zero_of_notMem_filledHull (D.triangle_avoids hp i j k) hin]

/-- The triangle winds oddly precisely when the point is in its bounded complementary component. -/
theorem Drawing.triangleIndex_odd_iff (lifts : D.VertexLifts hp) {i j k : Fin (N + 1)}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    Odd (D.triangleIndex hp lifts i j k) ↔
      Bornology.IsBounded (connectedComponentIn (D.toFun '' threeCycle {i, j, k})ᶜ p) := by
  rw [D.triangleIndex_eq_winding hp,
    (D.isSimpleLoop_triangle hij hjk hki).winding_odd_iff, D.range_triangle hij hjk hki]
  exact TauCeti.mem_filledHull_iff

/-- Changing the vertex lifts switches the binary edge labels. -/
theorem Drawing.edgeParity_shift (lifts : D.VertexLifts hp) (s : Fin (N + 1) → ℤ)
    (i j : Fin (N + 1)) :
    (D.edgeIncrement hp (fun k => (lifts k).shift (s k)) i j : ZMod 2) =
      (D.edgeIncrement hp lifts i j : ZMod 2) + s i + s j := by
  rw [D.edgeIncrement_shift, Int.cast_sub, Int.cast_add, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

/-- The transport increment of a vertex argument along a path of viewpoints. -/
def Drawing.vertexTransport {q : ℂ} (hq : q ∉ D.trace) (η : Path p q)
    (lp : D.VertexLifts hp) (lq : D.VertexLifts hq)
    (i : Fin (N + 1)) (h : ∀ t, D.vertex i ≠ η t) : ℤ :=
  angleIncrement (movingDirectionPath η (D.vertex i) h) (lp i) (lq i)

/-- On an edge disjoint from the viewpoint path, the variation of the edge label equals the
variation of the transported vertex labels, modulo two. -/
theorem Drawing.vertexTransport_square {q : ℂ} (hq : q ∉ D.trace) (η : Path p q)
    (lp : D.VertexLifts hp) (lq : D.VertexLifts hq) (i j : Fin (N + 1))
    (h : ∀ s t, D.edge i j s ≠ η t) :
    (D.vertexTransport hp hq η lp lq i (fun t => Path.source (D.edge i j) ▸ h 0 t) : ZMod 2) +
        (D.vertexTransport hp hq η lp lq j (fun t => Path.target (D.edge i j) ▸ h 1 t) : ZMod 2) =
      (D.edgeIncrement hp lp i j : ZMod 2) + (D.edgeIncrement hq lq i j : ZMod 2) := by
  have heq : D.edgeIncrement hp lp i j +
      D.vertexTransport hp hq η lp lq j (fun t => Path.target (D.edge i j) ▸ h 1 t) =
      D.vertexTransport hp hq η lp lq i (fun t => Path.source (D.edge i j) ▸ h 0 t) +
        D.edgeIncrement hq lq i j :=
    angleIncrement_of_disjoint_paths (D.edge i j) η h (lp i) (lp j) (lq i) (lq j)
  have hmod := congrArg (Int.cast : ℤ → ZMod 2) heq
  simp only [Int.cast_add] at hmod
  let m := (D.edgeIncrement hp lp i j : ZMod 2)
  let n := (D.edgeIncrement hq lq i j : ZMod 2)
  let x := (D.vertexTransport hp hq η lp lq i (fun t => Path.source (D.edge i j) ▸ h 0 t) : ZMod 2)
  let y := (D.vertexTransport hp hq η lp lq j (fun t => Path.target (D.edge i j) ▸ h 1 t) : ZMod 2)
  change x + y = m + n
  change m + y = x + n at hmod
  have hdiff : x - y = m - n := by
    linear_combination -hmod
  simpa only [sub_eq_add_neg, ZMod.neg_eq_self_mod_two] using hdiff

/-- Additivity of the index on the oriented faces of a tetrahedron. -/
theorem Drawing.triangleIndex_additive (lifts : D.VertexLifts hp) (u i j k : Fin (N + 1)) :
    D.triangleIndex hp lifts i j k =
      D.triangleIndex hp lifts u i j + D.triangleIndex hp lifts u j k -
        D.triangleIndex hp lifts u i k := by
  unfold Drawing.triangleIndex
  rw [D.edgeIncrement_swap hp lifts u j, D.edgeIncrement_swap hp lifts i k]
  ring

/-- Two consecutive nonzero signs in a link must be opposite when the chord has zero index. -/
theorem Drawing.link_indices_opposite (lifts : D.VertexLifts hp) (u i j k : Fin (N + 1))
    (hi : D.triangleIndex hp lifts u i j ≠ 0) (hj : D.triangleIndex hp lifts u j k ≠ 0)
    (hchord : D.triangleIndex hp lifts u i k = 0) :
    D.triangleIndex hp lifts u i j + D.triangleIndex hp lifts u j k = 0 := by
  have h := D.triangleIndex_additive hp lifts u i j k
  have h₁ := D.triangleIndex_bound hp lifts u i j
  have h₂ := D.triangleIndex_bound hp lifts u j k
  have h₃ := D.triangleIndex_bound hp lifts i j k
  omega

/-- The link of an index arising from a drawing has no induced five-cycle. -/
theorem Drawing.no_link_fiveCycle (lifts : D.VertexLifts hp) (u : Fin (N + 1))
    (v : Fin 5 → Fin (N + 1))
    (hside : ∀ r, D.triangleIndex hp lifts u (v r) (v (r + 1)) ≠ 0)
    (hchord : ∀ r, D.triangleIndex hp lifts u (v r) (v (r + 2)) = 0) : False := by
  let w (r : Fin 5) := D.triangleIndex hp lifts u (v r) (v (r + 1))
  have hw (r : Fin 5) : w r + w (r + 1) = 0 := by
    have h := D.link_indices_opposite hp lifts u (v r) (v (r + 1)) (v (r + 2))
      (hside r) (by simpa [add_assoc] using hside (r + 1)) (hchord r)
    simpa [w, add_assoc] using h
  have h₀ : w 0 + w 1 = 0 := hw 0
  have h₁ : w 1 + w 2 = 0 := hw 1
  have h₂ : w 2 + w 3 = 0 := hw 2
  have h₃ : w 3 + w 4 = 0 := hw 3
  have h₄ : w 4 + w 0 = 0 := hw 4
  have hn : w 0 ≠ 0 := hside 0
  omega

end

end BeyondPrimePowers.Birch
