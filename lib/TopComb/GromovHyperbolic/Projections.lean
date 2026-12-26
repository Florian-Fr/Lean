module

public import TopComb.GromovHyperbolic.ThinTriangles

/-!
# Nearest points in a segment

Let `X` be a geodesic space with `δ`-thin triangles, and let `S` be a segment from `b'` to `c'`
such that `b'` is a point of `S` closest to `b`, and `c'` is a point of `S` closest to `c`. If
`dist b' c' > 6 δ`, then the path from `b` over `b'` and `c'` to `c` is efficient in the following
sense: `dist b c ≥ dist b b' + dist c c' - 4 δ`
(`HasThinTriangles.dist_add_dist_sub_le_of_infDist_eq`). Thus the projections of `b` and `c` to a
segment are close to each other if `dist b c` is smaller than this bound
(`HasThinTriangles.dist_le_of_infDist_eq`).

This is Lemma 8.4.24 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), with
the strict inequality for `dist b' c'` and the constant `4 δ` in place of `6 δ`. For `δ = 0` the
strict inequality is necessary: take `b = c` and `b' = c'`.
-/

@[expose] public section

open Set Metric TauCeti

namespace TopComb.GromovHyperbolic

variable {X : Type*} [PseudoMetricSpace X] {b c b' c' : X} {δ : ℝ} {S : Set X}

/-- If `b'` is a point of `S` closest to `b`, and a point `p` of `S` is at distance at most `r` from
a segment from `b'` to `b`, then `dist b' p ≤ 2 r`. -/
theorem dist_le_two_mul_of_infDist_eq {T : Set X} (hT : IsSegment T b' b)
    (hb : dist b b' = infDist b S) {p q : X} {r : ℝ} (hp : p ∈ S) (hq : q ∈ T)
    (hpq : dist p q ≤ r) : dist b' p ≤ 2 * r := by
  have h1 : dist b b' ≤ dist b p := hb ▸ infDist_le_dist_of_mem hp
  have h2 := hT.dist_add_dist hq
  linarith [dist_triangle b q p, dist_triangle b' q p, dist_comm p q, dist_comm b q, dist_comm b b']

/-- **Projection to a segment**: in a geodesic space with `δ`-thin triangles, let `b'` and `c'` be
the endpoints of the segment `S` and closest points of `S` to `b` and `c`. If `dist b' c' > 6 δ`,
then `dist b c ≥ dist b b' + dist c c' - 4 δ`. -/
theorem HasThinTriangles.dist_add_dist_sub_le_of_infDist_eq [IsGeodesicSpace X]
    (h : HasThinTriangles δ X) (hS : IsSegment S b' c') (hb : dist b b' = infDist b S)
    (hc : dist c c' = infDist c S) (hd : 6 * δ < dist b' c') :
    dist b b' + dist c c' - 4 * δ ≤ dist b c := by
  have hδ := h.nonneg
  obtain ⟨A, hA⟩ := exists_isSegment b c
  obtain ⟨B, hB⟩ := exists_isSegment b' b
  obtain ⟨C, hC⟩ := exists_isSegment c' c
  obtain ⟨D, hD⟩ := exists_isSegment b' c
  -- A point of `S` far from both endpoints.
  obtain ⟨p, hp, h1, h2⟩ := hS.exists_dist_eq
    (show 0 ≤ (4 * δ + (dist b' c' - 2 * δ)) / 2 by linarith) (by linarith)
  have hA' {q : X} (hq : q ∈ A) (hpq : dist p q ≤ 2 * δ) :
      dist b b' + dist c c' - 4 * δ ≤ dist b c := by
    have h3 : dist b b' ≤ dist b p := hb ▸ infDist_le_dist_of_mem hp
    have h4 : dist c c' ≤ dist c p := hc ▸ infDist_le_dist_of_mem hp
    linarith [hA.dist_add_dist hq, dist_triangle b q p, dist_triangle c q p, dist_comm p q,
      dist_comm c q]
  -- It is close to one of the segments from `b'` to `b`, from `b` to `c`, from `c'` to `c`.
  obtain ⟨q, hq | hq, hpq⟩ := h.2 hS hC.symm hD.symm p hp
  · linarith [dist_le_two_mul_of_infDist_eq hC hc hp hq hpq, dist_comm p c']
  · obtain ⟨r, hr | hr, hqr⟩ := h.2 hD hA hB.symm q hq
    · exact hA' hr (by linarith [dist_triangle p q r])
    · linarith [dist_le_two_mul_of_infDist_eq hB hb hp hr
        (show dist p r ≤ 2 * δ by linarith [dist_triangle p q r])]

/-- **The projections of two points to a segment are close** if the distance of the points is
smaller than the sum of their distances from the segment, up to `4 δ`. -/
theorem HasThinTriangles.dist_le_of_infDist_eq [IsGeodesicSpace X]
    (h : HasThinTriangles δ X) (hS : IsSegment S b' c') (hb : dist b b' = infDist b S)
    (hc : dist c c' = infDist c S) (hd : dist b c < dist b b' + dist c c' - 4 * δ) :
    dist b' c' ≤ 6 * δ :=
  not_lt.1 fun h' ↦ hd.not_ge (h.dist_add_dist_sub_le_of_infDist_eq hS hb hc h')

end TopComb.GromovHyperbolic
