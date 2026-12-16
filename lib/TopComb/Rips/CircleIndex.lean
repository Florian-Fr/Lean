module

public import TopComb.OddMaps.RipsUpper
public import TopComb.Circle.TrigMoment

@[expose] public section

/-!
# The index of the Vietoris–Rips complex of the circle

`TopComb.Rips.indexLE_vr_circle`: for `0 ≤ r < 2π(l+1)/(2l+3)`, the antipodal action on the
Vietoris–Rips complex `VR(S¹; r)` (geodesic metric of circumference `2π`, edges at distance
`≤ r`, weak topology) has index at most `2l + 1`: the affine extension of the symmetric
trigonometric moment curve `SM_{2l+2}` (`TopComb.Circle.smOnCircle`) is odd and has no zero,
because the convex hull of `SM_{2l+2}` on a set of pairwise distances less than `2π(l+1)/(2l+3)`
misses the origin (Lemma 2.1 of arXiv:2106.14677, Theorem 5 of arXiv:1907.06276,
`TopComb.Circle.zero_notMem_convexHull_symTrigMoment`).

With the coindex `2l + 1` of Theorem 5.1 of arXiv:2301.00246 this gives
`ind VR(S¹; r) = coind VR(S¹; r) = 2l + 1` for `2πl/(2l+1) < r < 2π(l+1)/(2l+3)`, consistent
with the homotopy types `VR(S¹; r) ≃ S^{2l+1}` of M. Adamaszek and H. Adams (arXiv:1503.03669).
-/

noncomputable section

open Real Set AbstractSimplicialComplex

namespace TopComb.Rips

/-- The symmetric trigonometric moment curve `SM_{2l+2}` on the unit circle, with values in
`ℝ^{(2l+1)+1}`. -/
def circleSymMoment (l : ℕ) (x : S 1) : EuclideanSpace ℝ (Fin (2 * l + 1 + 1)) :=
  WithLp.toLp 2 fun i => Circle.smOnCircle (l + 1) x (Fin.cast (by ring) i)

theorem circleSymMoment_neg (l : ℕ) (x : S 1) : circleSymMoment l (-x) = -circleSymMoment l x := by
  ext i
  simp [circleSymMoment, Circle.smOnCircle_neg]

/-- The moment curve `circleSymMoment l` as a continuous map. -/
theorem continuous_circleSymMoment (l : ℕ) : Continuous (circleSymMoment l) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
    (continuous_apply _).comp (Circle.smOnCircle (l + 1)).continuous)

/-- **Lemma 2.1 of arXiv:2106.14677 on the unit circle**: on a set of points of the unit circle at
pairwise distances less than `2π(l+1)/(2l+3)`, the convex hull of `SM_{2l+2}` misses the origin. -/
theorem zero_notMem_convexHull_circleSymMoment (l : ℕ) {A : Set (S 1)}
    (hA : ∀ a ∈ A, ∀ b ∈ A, θ a b < 2 * π * (l + 1) / (2 * l + 3)) :
    (0 : EuclideanSpace ℝ (Fin (2 * l + 1 + 1))) ∉ convexHull ℝ (circleSymMoment l '' A) := by
  classical
  intro h0
  choose t ht using fun v : S 1 => circlePoint_surjective v
  let X : Set ℝ := t '' A
  have hX : ∀ s ∈ X, ∀ s' ∈ X,
      θ (circlePoint s) (circlePoint s') < 2 * π * (l + 1 : ℕ) / (2 * (l + 1 : ℕ) + 1) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [ht a, ht b]
    have he : 2 * π * ((l + 1 : ℕ) : ℝ) / (2 * ((l + 1 : ℕ) : ℝ) + 1) =
        2 * π * (l + 1) / (2 * l + 3) := by push_cast; ring_nf
    rw [he]
    exact hA a ha b hb
  let E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (show 2 * l + 1 + 1 = 2 * (l + 1)
    by ring))
  apply Circle.zero_notMem_convexHull_symTrigMoment hX
  have hE : E.toLinearEquiv.toLinearMap '' convexHull ℝ (circleSymMoment l '' A) =
      convexHull ℝ (E.toLinearEquiv.toLinearMap '' (circleSymMoment l '' A)) :=
    LinearMap.image_convexHull _ _
  have himg : E.toLinearEquiv.toLinearMap '' (circleSymMoment l '' A) =
      Circle.symTrigMoment (l + 1) '' X := by
    ext z
    simp only [Set.mem_image, X]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨t v, ⟨v, hv, rfl⟩, ?_⟩
      ext j
      have h1 := congrFun (Circle.smOnCircle_circlePoint (l + 1) (t v)) j
      rw [ht v] at h1
      simp [E, circleSymMoment, h1]
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
      ext j
      have h1 := congrFun (Circle.smOnCircle_circlePoint (l + 1) (t v)) j
      rw [ht v] at h1
      simp [E, circleSymMoment, h1]
  rw [← himg, ← hE]
  exact ⟨0, h0, map_zero _⟩

/-- **The index of the Vietoris–Rips complex of the circle**: for `0 ≤ r < 2π(l+1)/(2l+3)`
there is an odd map `VR(S¹; r) → S^{2l+1}`. -/
theorem indexLE_vr_circle (l : ℕ) {r : ℝ} (h0 : 0 ≤ r) (hr : r < π)
    (hl : r < 2 * π * (l + 1) / (2 * l + 3)) :
    IndexLE (action (whole 1) hr h0) (2 * l + 1) := by
  classical
  let K := vr (whole 1) hr h0
  let g := OddMaps.affineExtension K (circleSymMoment l)
  refine indexLE_of_nonzero g (fun x hx => ?_) fun x =>
    OddMaps.affineExtension_odd (refl (whole 1) hr h0) (circleSymMoment l)
      (fun v => circleSymMoment_neg l v) x
  have hface := support_mem K x
  apply zero_notMem_convexHull_circleSymMoment l (A := (x.1.support : Set (S 1)))
    fun a ha b hb => (hface.2 a ha b hb).trans_lt hl
  have hsum : ∑ v ∈ x.1.support, x.1 v = 1 := Realization.sum_eq_one K x
  have hx' : ∑ v ∈ x.1.support, x.1 v • circleSymMoment l v = 0 := hx
  rw [← hx']
  exact (convex_convexHull ℝ _).sum_mem (fun v _ => Realization.nonneg K x v) hsum
    fun v hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩

end TopComb.Rips
