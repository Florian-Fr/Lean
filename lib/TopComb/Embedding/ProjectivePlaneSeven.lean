module

public import TopComb.Embedding.ProjectivePlanes

@[expose] public section

/-!
# The complex projective plane in `ℝ⁷`

The image of `cp2Embedding : ℂP² → ℝ⁸` lies on a quadric that misses one point, and a
stereographic projection from that point embeds `ℂP²` into `ℝ⁷`.

In the coordinates `p = (|z₀|², |z₁|², z₀z̄₁, z₀z̄₂, z₁z̄₂)` of `cp2Embedding`, put `s = p₀ + p₁`.
From `|z₀|² + |z₁|² + |z₂|² = 1` and `|zᵢz̄ⱼ|² = |zᵢ|²|zⱼ|²`,
`(p₀ − p₁)² + 4 (p₂² + ⋯ + p₇²) = s (4 − 3s)`.
With `u = 3s − 2` this is the ellipsoid `u² + 3(p₀ − p₁)² + 12(p₂² + ⋯ + p₇²) = 4`, and
`s ≤ 1` keeps the image away from its point `u = 2`. The map
`p ↦ (p₀ − p₁, p₂, …, p₇) / (4 − 3s)` is the stereographic projection from that point. It
gives the embedding `ℂP² → ℝ⁷` behind the lower bound `8k` at `d = 8k + 7` of Corollary 1.1 of
arXiv:2010.11996 for the manifold `ℂP²`, which the paper takes from Kühnel's nine-vertex
triangulation.
-/

noncomputable section

open Topology ComplexConjugate

namespace TopComb.Embedding

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

local notation "S⁵" => Metric.sphere (0 : EuclideanSpace ℂ (Fin 3)) 1

/-- The denominator `4 − 3 (p₀ + p₁)` of the stereographic projection, cut off below at `1`.
On the image of `cp2Embedding` it is at least `1`, so the cut-off is never active there. -/
def cp2StereoDenom (p : E 8) : ℝ := max 1 (4 - 3 * (p 0 + p 1))

/-- The stereographic projection `p ↦ (p₀ − p₁, p₂, …, p₇) / (4 − 3 (p₀ + p₁))` from `ℝ⁸`
to `ℝ⁷`. -/
def cp2Stereo (p : E 8) : E 7 :=
  (cp2StereoDenom p)⁻¹ • WithLp.toLp 2 ![p 0 - p 1, p 2, p 3, p 4, p 5, p 6, p 7]

theorem continuous_cp2Stereo : Continuous cp2Stereo := by
  have hc (i : Fin 8) : Continuous fun p : E 8 => p i :=
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  have hd : Continuous cp2StereoDenom :=
    continuous_const.max (continuous_const.sub (continuous_const.mul ((hc 0).add (hc 1))))
  refine (hd.inv₀ fun p => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  fin_cases i
  · exact (hc 0).sub (hc 1)
  · exact hc 2
  · exact hc 3
  · exact hc 4
  · exact hc 5
  · exact hc 6
  · exact hc 7

/-- The quadric through the image of `cp2Hermitian`, and the range of `|z₀|² + |z₁|²`. -/
theorem cp2Hermitian_quadric (z : S⁵) :
    let p := cp2Hermitian z
    (p 0 - p 1)^2 + 4 * (p 2^2 + p 3^2 + p 4^2 + p 5^2 + p 6^2 + p 7^2) =
        (p 0 + p 1) * (4 - 3 * (p 0 + p 1)) ∧ p 0 + p 1 ≤ 1 := by
  intro p
  have hsum := sphere_normSq_sum z
  have hprod (i j : Fin 3) :
      (z.val i * conj (z.val j)).re^2 + (z.val i * conj (z.val j)).im^2 =
        Complex.normSq (z.val i) * Complex.normSq (z.val j) := by
    rw [← Complex.normSq_conj (z.val j), ← Complex.normSq_mul, Complex.normSq_apply]
    ring
  have h01 := hprod 0 1
  have h02 := hprod 0 2
  have h12 := hprod 1 2
  have h2 := Complex.normSq_nonneg (z.val 2)
  simp only [p, cp2Hermitian, PiLp.toLp_apply, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  refine ⟨?_, by linarith⟩
  linear_combination
    4 * (Complex.normSq (z.val 0) + Complex.normSq (z.val 1)) * hsum + 4 * h01 + 4 * h02 +
      4 * h12

/-- The stereographic projection is injective on points of the quadric with `p₀ + p₁ ≤ 1`. -/
theorem cp2Stereo_injOn {p q : E 8}
    (hp : (p 0 - p 1)^2 + 4 * (p 2^2 + p 3^2 + p 4^2 + p 5^2 + p 6^2 + p 7^2) =
      (p 0 + p 1) * (4 - 3 * (p 0 + p 1)))
    (hq : (q 0 - q 1)^2 + 4 * (q 2^2 + q 3^2 + q 4^2 + q 5^2 + q 6^2 + q 7^2) =
      (q 0 + q 1) * (4 - 3 * (q 0 + q 1)))
    (hp1 : p 0 + p 1 ≤ 1) (hq1 : q 0 + q 1 ≤ 1) (h : cp2Stereo p = cp2Stereo q) : p = q := by
  set D := 4 - 3 * (p 0 + p 1) with hD
  set D' := 4 - 3 * (q 0 + q 1) with hD'
  have hDpos : 0 < D := by linarith
  have hD'pos : 0 < D' := by linarith
  have hden : cp2StereoDenom p = D := max_eq_right (by linarith)
  have hden' : cp2StereoDenom q = D' := max_eq_right (by linarith)
  -- The coordinates of the two projections, cross-multiplied.
  have hco (j : Fin 7) := congrArg (fun u : E 7 => u j) h
  have cross (a b : ℝ) (hab : D⁻¹ * a = D'⁻¹ * b) : a * D' = b * D := by
    field_simp at hab
    linarith
  have e0 := cross _ _ (by simpa [cp2Stereo, hden, hden'] using hco 0)
  have e2 := cross _ _ (by simpa [cp2Stereo, hden, hden'] using hco 1)
  have e3 := cross _ _ (by simpa [cp2Stereo, hden, hden'] using hco 2)
  have e4 := cross _ _ (by simpa [cp2Stereo, hden, hden'] using hco 3)
  have e5 := cross _ _ (by simpa [cp2Stereo, hden, hden'] using hco 4)
  have e6 := cross _ _ (by simpa [cp2Stereo, hden, hden'] using hco 5)
  have e7 := cross _ _ (by simpa [cp2Stereo, hden, hden'] using hco 6)
  -- Comparing the quadric equations gives `s D' = s' D`, hence `s = s'`.
  have key : ((p 0 + p 1) * D) * D'^2 = ((q 0 + q 1) * D') * D^2 := by
    rw [← hp, ← hq]
    linear_combination
      ((p 0 - p 1) * D' + (q 0 - q 1) * D) * e0 + 4 * (p 2 * D' + q 2 * D) * e2 +
        4 * (p 3 * D' + q 3 * D) * e3 + 4 * (p 4 * D' + q 4 * D) * e4 +
        4 * (p 5 * D' + q 5 * D) * e5 + 4 * (p 6 * D' + q 6 * D) * e6 +
        4 * (p 7 * D' + q 7 * D) * e7
  have hss : (p 0 + p 1) * D' = (q 0 + q 1) * D := by
    have hne : D * D' ≠ 0 := (mul_pos hDpos hD'pos).ne'
    apply mul_left_cancel₀ hne
    linear_combination key
  have hs : p 0 + p 1 = q 0 + q 1 := by
    rw [hD, hD'] at hss
    ring_nf at hss
    linarith
  have hDD : D' = D := by rw [hD, hD', hs]
  rw [hDD] at e0 e2 e3 e4 e5 e6 e7
  have c0 := mul_right_cancel₀ hDpos.ne' e0
  ext i
  fin_cases i
  · change p 0 = q 0
    linarith
  · change p 1 = q 1
    linarith
  · exact mul_right_cancel₀ hDpos.ne' e2
  · exact mul_right_cancel₀ hDpos.ne' e3
  · exact mul_right_cancel₀ hDpos.ne' e4
  · exact mul_right_cancel₀ hDpos.ne' e5
  · exact mul_right_cancel₀ hDpos.ne' e6
  · exact mul_right_cancel₀ hDpos.ne' e7

/-- The embedding `ℂP² → ℝ⁷`: `cp2Embedding` followed by the stereographic projection
`cp2Stereo`. -/
def cp2Embedding7 : C(TauCeti.ComplexProjectiveSpace 2, E 7) :=
  ⟨cp2Stereo ∘ cp2Embedding, continuous_cp2Stereo.comp cp2Embedding.continuous⟩

theorem cp2Embedding7_injective : Function.Injective cp2Embedding7 := by
  intro a b hab
  apply cp2Embedding_injective
  induction a using TauCeti.ComplexProjectiveSpace.inductionOn with | h z => ?_
  induction b using TauCeti.ComplexProjectiveSpace.inductionOn with | h w => ?_
  change cp2Stereo (cp2Embedding _) = cp2Stereo (cp2Embedding _) at hab
  rw [cp2Embedding_mk, cp2Embedding_mk] at hab ⊢
  obtain ⟨hz, hz1⟩ := cp2Hermitian_quadric z
  obtain ⟨hw, hw1⟩ := cp2Hermitian_quadric w
  exact cp2Stereo_injOn hz hw hz1 hw1 hab

/-- `ℂP²` embeds into `ℝ⁷`. -/
theorem cp2Embedding7_isEmbedding : IsEmbedding cp2Embedding7 :=
  (cp2Embedding7.continuous.isClosedEmbedding cp2Embedding7_injective).isEmbedding

end TopComb.Embedding
