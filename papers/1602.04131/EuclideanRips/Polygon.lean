module

public import EuclideanRips.Basic
public import TopComb.Nerve.Models
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Crosspolytopal Rips complexes

Example 6.4 of arXiv:1602.04131: the Rips complex of the vertex set of a regular `2(d + 1)`-gon
inscribed in a circle of radius `1/2` is isomorphic to the boundary `O_d` of the
`(d + 1)`-dimensional crosspolytope (`TopComb.Nerve.crossBoundary (d + 1)`). Two vertices are at
distance `sin(π |k − l| / (2d + 2)) < 1` unless they are opposite, at distance `1`, so the Rips
complex is the flag complex of the complete graph minus a perfect matching.
-/

@[expose] public section

noncomputable section

open Real TopComb

namespace EuclideanRips

/-- The `k`-th vertex of the regular `m`-gon inscribed in the circle of radius `ρ` about the
origin. -/
def polygonPoint (m : ℕ) (ρ : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[ρ * cos (2 * π * k / m), ρ * sin (2 * π * k / m)]

/-- The vertex set of the regular `m`-gon inscribed in the circle of radius `ρ` about the
origin. -/
def regularPolygon (m : ℕ) (ρ : ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.range m).image (polygonPoint m ρ)

private theorem dist_circle (a b : ℝ) :
    dist (!₂[(1 / 2 : ℝ) * cos a, 1 / 2 * sin a] : EuclideanSpace ℝ (Fin 2))
      !₂[1 / 2 * cos b, 1 / 2 * sin b] = √((1 - cos (a - b)) / 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cos_sub]
  nlinarith [sin_sq_add_cos_sq a, sin_sq_add_cos_sq b]

private theorem neg_one_lt_cos {t : ℝ} (ht : |t| < π) : -1 < cos t := by
  rw [← cos_abs, ← cos_pi]
  exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg t) le_rfl ht

private theorem cos_lt_one {t : ℝ} (ht : |t| < π) (h0 : t ≠ 0) : cos t < 1 := by
  rw [← cos_abs, ← cos_zero]
  exact cos_lt_cos_of_nonneg_of_le_pi le_rfl ht.le (abs_pos.2 h0)

/-- The vertex of the regular `2(d + 1)`-gon of circumradius `1/2` labelled by a vertex `(i, b)` of
the crosspolytope: the `i`-th vertex for `b = false`, its opposite vertex for `b = true`. -/
def crossVertex (d : ℕ) (p : Fin (d + 1) × Bool) : EuclideanSpace ℝ (Fin 2) :=
  polygonPoint (2 * (d + 1)) (1 / 2) (p.1 + if p.2 then d + 1 else 0)

private theorem angle_crossVertex (d : ℕ) (p : Fin (d + 1) × Bool) :
    2 * π * ((p.1 + if p.2 then d + 1 else 0 : ℕ) : ℝ) / ((2 * (d + 1) : ℕ) : ℝ) =
      π * p.1 / (d + 1) + if p.2 then π else 0 := by
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  split_ifs
  · push_cast
    field_simp
  · push_cast
    field_simp
    ring

/-- The angle of the vertex labelled `(i, b)`. -/
private def crossAngle (d : ℕ) (p : Fin (d + 1) × Bool) : ℝ :=
  π * p.1 / (d + 1) + if p.2 then π else 0

private theorem dist_crossVertex (d : ℕ) (p q : Fin (d + 1) × Bool) :
    dist (crossVertex d p) (crossVertex d q) =
      √((1 - cos (crossAngle d p - crossAngle d q)) / 2) := by
  rw [crossVertex, crossVertex, polygonPoint, polygonPoint, angle_crossVertex,
    angle_crossVertex, dist_circle, crossAngle, crossAngle]

private theorem abs_angle_lt (d : ℕ) (i j : Fin (d + 1)) :
    |π * i / (d + 1) - π * j / (d + 1)| < π := by
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hij : |(i : ℝ) - j| < d + 1 := by
    rw [abs_lt]
    have hi : (i : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have hj : (j : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.1 j.2
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ), Nat.cast_nonneg (α := ℝ) (j : ℕ)]
  rw [show π * i / (d + 1) - π * j / (d + 1) = π * ((i - j) / (d + 1)) by ring, abs_mul,
    abs_of_pos pi_pos, abs_div, abs_of_pos hd]
  calc π * (|(i : ℝ) - j| / (d + 1)) < π * 1 := by
        gcongr
        exact (div_lt_one hd).2 hij
    _ = π := mul_one π

private theorem angle_eq_zero_iff (d : ℕ) (i j : Fin (d + 1)) :
    π * i / (d + 1) - π * j / (d + 1) = 0 ↔ i = j := by
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  constructor
  · intro h
    have : (i : ℝ) = j := by
      rw [div_sub_div_same, div_eq_zero_iff, ← mul_sub, mul_eq_zero, sub_eq_zero] at h
      rcases h with (h | h) | h
      · exact absurd h pi_ne_zero
      · exact h
      · exact absurd h hd
    exact Fin.ext (by exact_mod_cast this)
  · rintro rfl
    exact sub_self _

/-- The cosine of the angle between two labelled vertices: `cos t` for labels with the same
sign, `−cos t` for opposite signs, where `t = π (i − j) / (d + 1)`. -/
private theorem cos_crossAngle_sub (d : ℕ) (p q : Fin (d + 1) × Bool) :
    cos (crossAngle d p - crossAngle d q) =
      if p.2 = q.2 then cos (π * p.1 / (d + 1) - π * q.1 / (d + 1))
      else -cos (π * p.1 / (d + 1) - π * q.1 / (d + 1)) := by
  obtain ⟨i, b⟩ := p
  obtain ⟨j, c⟩ := q
  simp only [crossAngle]
  cases b <;> cases c
  · simp
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [show π * i / (d + 1) - (π * j / (d + 1) + π) =
      π * i / (d + 1) - π * j / (d + 1) - π by ring, cos_sub_pi]
  · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, add_zero]
    rw [show π * i / (d + 1) + π - π * j / (d + 1) =
      π * i / (d + 1) - π * j / (d + 1) + π by ring, cos_add_pi]
  · simp

/-- Two vertices of the polygon are at distance less than `1` unless they are opposite. -/
theorem dist_crossVertex_lt_one_iff (d : ℕ) (p q : Fin (d + 1) × Bool) :
    dist (crossVertex d p) (crossVertex d q) < 1 ↔ ¬(p.1 = q.1 ∧ p.2 ≠ q.2) := by
  rw [dist_crossVertex, sqrt_lt' one_pos, cos_crossAngle_sub]
  have ht := abs_angle_lt d p.1 q.1
  have h0 := angle_eq_zero_iff d p.1 q.1
  split_ifs with hpq
  · simp only [hpq, ne_eq, not_true_eq_false, and_false, not_false_eq_true, iff_true]
    linarith [neg_one_lt_cos ht]
  · simp only [ne_eq, hpq, not_false_eq_true, and_true]
    constructor
    · intro h hij
      rw [h0.2 hij, cos_zero] at h
      linarith
    · intro hij
      linarith [cos_lt_one ht (fun h => hij (h0.1 h))]

theorem crossVertex_injective (d : ℕ) : Function.Injective (crossVertex d) := by
  intro p q hpq
  have hd : dist (crossVertex d p) (crossVertex d q) = 0 := by rw [hpq, dist_self]
  have hle := neg_one_le_cos (crossAngle d p - crossAngle d q)
  rw [dist_crossVertex, sqrt_eq_zero (by linarith [cos_le_one (crossAngle d p -
    crossAngle d q)]), cos_crossAngle_sub] at hd
  have ht := abs_angle_lt d p.1 q.1
  have h0 := angle_eq_zero_iff d p.1 q.1
  split_ifs at hd with hpq'
  · by_cases h : π * p.1 / (d + 1) - π * q.1 / (d + 1) = 0
    · exact Prod.ext (h0.1 h) hpq'
    · linarith [cos_lt_one ht h]
  · linarith [neg_one_lt_cos ht]

/-- The vertices of the polygon are exactly the labelled vertices. -/
theorem regularPolygon_eq_image (d : ℕ) :
    regularPolygon (2 * (d + 1)) (1 / 2) = Finset.univ.image (crossVertex d) := by
  classical
  ext x
  simp only [regularPolygon, Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and,
    crossVertex]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases hkd : k < d + 1
    · exact ⟨(⟨k, hkd⟩, false), by simp⟩
    · refine ⟨(⟨k - (d + 1), by omega⟩, true), ?_⟩
      simp only [ite_true]
      congr 1
      omega
  · rintro ⟨⟨i, b⟩, rfl⟩
    refine ⟨_, ?_, rfl⟩
    have := i.2
    split_ifs <;> omega

/-- Example 6.4 of arXiv:1602.04131: the Rips complex of the vertex set of a regular
`2(d + 1)`-gon inscribed in a circle of radius `1/2` is isomorphic to the boundary `O_d` of the
`(d + 1)`-dimensional crosspolytope: it is the image of `crossBoundary (d + 1)` under a bijection
from its vertex set onto the polygon. -/
theorem example_6_4 (d : ℕ) :
    ∃ f : Fin (d + 1) × Bool ↪ EuclideanSpace ℝ (Fin 2),
      Finset.univ.map f = regularPolygon (2 * (d + 1)) (1 / 2) ∧
      Rips (regularPolygon (2 * (d + 1)) (1 / 2)) 1 = (Nerve.crossBoundary (d + 1)).map f := by
  classical
  let f : Fin (d + 1) × Bool ↪ EuclideanSpace ℝ (Fin 2) := ⟨_, crossVertex_injective d⟩
  refine ⟨f, by rw [regularPolygon_eq_image, Finset.map_eq_image]; rfl, ?_⟩
  rw [regularPolygon_eq_image]
  apply SetLike.ext
  intro s
  rw [PreAbstractSimplicialComplex.mem_map_iff, mem_Rips_iff one_pos]
  constructor
  · rintro ⟨hne, hsub, hpair⟩
    refine ⟨s.preimage f f.injective.injOn, ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (hsub hx)
      exact ⟨p, by simpa [f] using hx⟩
    · rintro i ⟨h1, h2⟩
      have := (dist_crossVertex_lt_one_iff d (i, false) (i, true)).1
        (hpair _ (by simpa [f] using h1) _ (by simpa [f] using h2))
      simp at this
    · rw [Finset.image_preimage]
      refine Finset.filter_true_of_mem fun x hx => ?_
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (hsub hx)
      exact ⟨p, rfl⟩
  · rintro ⟨σ, ⟨hne, hσ⟩, rfl⟩
    refine ⟨hne.image _, fun x hx => ?_, ?_⟩
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
    · intro x hx y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
      refine (dist_crossVertex_lt_one_iff d p q).2 ?_
      rintro ⟨h1, h2⟩
      obtain ⟨i, b⟩ := p
      obtain ⟨j, c⟩ := q
      simp only at h1 h2
      subst h1
      cases b <;> cases c <;> simp at h2
      · exact hσ i ⟨hp, hq⟩
      · exact hσ i ⟨hq, hp⟩

/-- Example 6.4 of arXiv:1602.04131, topologically: the Rips complex of the regular
`2(d + 1)`-gon of circumradius `1/2` has the polyhedron of `O_d`. -/
theorem example_6_4_homeomorph (d : ℕ) :
    Nonempty (Nerve.Poly (Rips (regularPolygon (2 * (d + 1)) (1 / 2)) 1) ≃ₜ
      Nerve.Poly (Nerve.crossBoundary (d + 1))) := by
  classical
  obtain ⟨f, -, hf⟩ := example_6_4 d
  exact ⟨(Nerve.congrHomeomorph hf).trans (Nerve.relabelHomeomorph _ f).symm⟩

end EuclideanRips
