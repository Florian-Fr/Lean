module

public import TopComb.Incidences.ArcDrawings
public import TopComb.Incidences.Curves
public import TopComb.Incidences.UnitDistances

@[expose] public section

/-!
# Arcs of circles between consecutive points

Let `P` be a finite set of points in the plane. Consecutive points of `P` on a circle are joined by
the arc of the circle between them. For a family of circles this gives a drawing of a multigraph
with the vertex set `P`.

* `TopComb.Incidences.circleCurve c r`: the parametrization of the circle with center `c` and radius
  `r` by the real numbers. It is injective and omits one point of the circle
  (`TopComb.Incidences.mem_range_circleCurve`), so that the graph of consecutive points
  `TopComb.Incidences.CurveEdge` and its drawing `TopComb.Incidences.curveDrawing` are available.
* `TopComb.Incidences.ncard_crossingPairs_curveDrawing_le_mul`: for `m` curves, any two with at most
  `s` common points, the drawing has at most `s C(m, 2)` crossing pairs. For different circles
  `s = 2` (`TopComb.Incidences.encard_range_circleCurve_inter_le_two`).
* `TopComb.Incidences.CurveEdge.eq_of_ends_eq`: two edges on one curve have different pairs of ends,
  so that the multiplicity of an edge is the number of the curves on which its ends are
  consecutive.

## References

* L. A. Székely, *Crossing numbers and hard Erdős problems in discrete geometry*, Combin. Probab.
  Comput. 6 (1997), 353–358.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 4.4.
-/

noncomputable section

open Finset

namespace TopComb.Incidences

/-! ### Consecutive points on curves -/

section Curves

variable {X κ : Type*} {γ : κ → ℝ → X} {hγ : ∀ k, Function.Injective (γ k)} {P : Finset X}

/-- Two edges on the same curve with the same ends are equal. -/
theorem CurveEdge.eq_of_ends_eq {e e' : CurveEdge hγ P} (hk : e.1 = e'.1) (h : e.ends = e'.ends) :
    e = e' := by
  refine CurveEdge.ext hk ?_
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · have h1 : γ e.1 e.fst = γ e'.1 e'.fst := congrArg Subtype.val h1
    rw [← hk] at h1
    exact hγ _ h1
  · have h1 : γ e.1 e.fst = γ e'.1 e'.snd := congrArg Subtype.val h1
    have h2 : γ e.1 e.snd = γ e'.1 e'.fst := congrArg Subtype.val h2
    rw [← hk] at h1 h2
    have := hγ _ h1
    have := hγ _ h2
    linarith [e.fst_lt_snd, e'.fst_lt_snd]

variable [TopologicalSpace X]

/-- **Crossings of the graph of consecutive points on curves**: if any two of `m` curves have at
most `s` common points, then at most `s C(m, 2)` pairs of edges cross. -/
theorem ncard_crossingPairs_curveDrawing_le_mul [Finite κ] (hc : ∀ k, Continuous (γ k)) {s : ℕ}
    (hs : ∀ k k', k ≠ k' → (Set.range (γ k) ∩ Set.range (γ k')).encard ≤ s) :
    (curveDrawing (hγ := hγ) (P := P) hc).crossingPairs.ncard ≤ s * (Nat.card κ).choose 2 := by
  refine CrossingDrawing.ncard_crossingPairs_le_of_curves _ (fun e => e.1)
    (fun k => Set.range (γ k)) (fun e x hx => ?_) (fun e e' hne hk => ?_) hs
  · obtain ⟨-, t, -, rfl⟩ := exists_of_mem_interior hc hx
    exact ⟨t, rfl⟩
  · by_contra hd
    exact ne_of_crosses hc ⟨hne, Set.not_disjoint_iff_nonempty_inter.1 hd⟩ hk

end Curves

/-! ### Circles -/

/-- The Euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- **The rational parametrization of a circle** with center `c` and radius `r`. It omits the
point `c - (r, 0)`. -/
def circleCurve (c : ℝ²) (r t : ℝ) : ℝ² :=
  !₂[c 0 + r * ((1 - t ^ 2) / (1 + t ^ 2)), c 1 + r * (2 * t / (1 + t ^ 2))]

variable {c c' : ℝ²} {r r' : ℝ}

theorem continuous_circleCurve (c : ℝ²) (r : ℝ) : Continuous (circleCurve c r) := by
  have h (t : ℝ) : 1 + t ^ 2 ≠ 0 := by positivity
  unfold circleCurve
  fun_prop (disch := exact h _)

theorem dist_circleCurve (hr : 0 ≤ r) (t : ℝ) : dist (circleCurve c r t) c = r := by
  have h : 1 + t ^ 2 ≠ 0 := by positivity
  rw [dist_eq_iff_sq hr]
  change (c 0 + r * ((1 - t ^ 2) / (1 + t ^ 2)) - c 0) ^ 2 +
    (c 1 + r * (2 * t / (1 + t ^ 2)) - c 1) ^ 2 = r ^ 2
  field_simp
  ring

theorem injective_circleCurve (c : ℝ²) (hr : r ≠ 0) : Function.Injective (circleCurve c r) := by
  intro t s h
  have h0 := congrArg (fun x : ℝ² => x 0) h
  have h1 := congrArg (fun x : ℝ² => x 1) h
  have ht : 1 + t ^ 2 ≠ 0 := by positivity
  have hs : 1 + s ^ 2 ≠ 0 := by positivity
  have h0 : (1 - t ^ 2) / (1 + t ^ 2) = (1 - s ^ 2) / (1 + s ^ 2) :=
    mul_left_cancel₀ hr (add_left_cancel h0)
  have h1 : 2 * t / (1 + t ^ 2) = 2 * s / (1 + s ^ 2) :=
    mul_left_cancel₀ hr (add_left_cancel h1)
  rw [div_eq_div_iff ht hs] at h0 h1
  have h2 : t ^ 2 = s ^ 2 := by linarith
  rw [h2] at h1
  linarith [mul_right_cancel₀ hs h1]

/-- The parametrization reaches every point of the circle apart from `c - (r, 0)`. -/
theorem mem_range_circleCurve {x : ℝ²} (hx : dist x c = r) (hne : x ≠ !₂[c 0 - r, c 1]) :
    x ∈ Set.range (circleCurve c r) := by
  have hr : 0 ≤ r := hx ▸ dist_nonneg
  have h1 : (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 = r ^ 2 := (dist_eq_iff_sq hr).1 hx
  have h2 : r + (x 0 - c 0) ≠ 0 := by
    intro h
    refine hne (PiLp.ext fun i => ?_)
    have h3 : (x 1 - c 1) ^ 2 = 0 := by
      rw [show x 0 - c 0 = -r by linarith] at h1
      linarith
    fin_cases i
    · change x 0 = c 0 - r
      linarith
    · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  refine ⟨(x 1 - c 1) / (r + (x 0 - c 0)), PiLp.ext fun i => ?_⟩
  set a := x 0 - c 0 with ha
  set b := x 1 - c 1 with hb
  have hr0 : r ≠ 0 := by
    rintro rfl
    have : a ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg b]) (sq_nonneg a)
    exact h2 (by simpa using this)
  have h3 : 1 + (b / (r + a)) ^ 2 = 2 * r / (r + a) := by
    field_simp
    linear_combination h1
  fin_cases i
  · change c 0 + r * ((1 - (b / (r + a)) ^ 2) / (1 + (b / (r + a)) ^ 2)) = x 0
    have h4 : 1 - (b / (r + a)) ^ 2 = 2 * a / (r + a) := by
      field_simp
      linear_combination -h1
    rw [h3, h4]
    field_simp
    linarith
  · change c 1 + r * (2 * (b / (r + a)) / (1 + (b / (r + a)) ^ 2)) = x 1
    rw [h3]
    field_simp
    linarith

/-- The parametrizations of two different circles have at most two common points. -/
theorem encard_range_circleCurve_inter_le_two (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (h : (c, r) ≠ (c', r')) :
    (Set.range (circleCurve c r) ∩ Set.range (circleCurve c' r')).encard ≤ 2 := by
  refine (Set.encard_le_encard (Set.inter_subset_inter ?_ ?_)).trans
    (encard_sphere_inter_sphere_le_two h)
  · rintro _ ⟨t, rfl⟩
    exact dist_circleCurve hr t
  · rintro _ ⟨t, rfl⟩
    exact dist_circleCurve hr' t

/-- A line and a circle have at most two common points. -/
theorem encard_line_inter_sphere_le_two {ℓ : AffineSubspace ℝ ℝ²}
    (hℓ : Module.finrank ℝ ℓ.direction = 1) (c : ℝ²) (r : ℝ) :
    ((ℓ : Set ℝ²) ∩ Metric.sphere c r).encard ≤ 2 := by
  by_contra! hS
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := exists_three_of_two_lt_encard hS
  have h1 : AffineIndependent ℝ ![x, y, z] :=
    EuclideanGeometry.Cospherical.affineIndependent_of_ne
      ⟨c, r, by rintro p (rfl | rfl | rfl); exacts [hx.2, hy.2, hz.2]⟩ hxy hxz hyz
  refine affineIndependent_iff_not_collinear_set.1 h1 ?_
  refine Collinear.subset (s₂ := (ℓ : Set ℝ²)) ?_ (collinear_iff_finrank_le_one.2 ?_)
  · rintro p (rfl | rfl | rfl)
    exacts [hx.1, hy.1, hz.1]
  · rw [← direction_affineSpan, AffineSubspace.affineSpan_coe]
    exact hℓ.le

end TopComb.Incidences
