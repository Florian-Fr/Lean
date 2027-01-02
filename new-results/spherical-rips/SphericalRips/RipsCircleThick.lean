import SphericalRips.RipsCircleAA
import SphericalRips.RipsJoinPlateau

/-!
# The continuous Adamaszek–Adams theorem for the metric thickening

The forms of `SphericalRips.RipsCircle.vrCircle_homology` and
`SphericalRips.RipsCircle.fibre_homology_of_join` for the strict metric thickening
`VR^m_<(S¹; r) = AThick 1 hr` of the angular circle and for joins with the angular circle
`Sph 1`, the conventions of `SphericalRips.vrRealization_homotopyEquiv` and of the law spaces.
-/

noncomputable section

open Real TopComb TopComb.Examples SphericalRips.JoinPlateau

namespace SphericalRips.RipsCircle

/-- `Hₖ(VR^m_<(S¹; r); ℤ) ≅ Hₖ(S^{2l+1}; ℤ)` for `2πl/(2l+1) < r ≤ 2π(l+1)/(2l+3)`. -/
theorem vrCircleThick_homology (l : ℕ) {r : ℝ} (hr : 0 < r)
    (h₁ : 2 * π * l / (2 * l + 1) < r) (hrl : r ≤ 2 * π * (l + 1) / (2 * l + 3)) (k : ℕ) :
    Nonempty (Hz k (AThick 1 hr) ≃ₗ[ℤ] Hz k (Sphere (2 * l + 1))) := by
  obtain ⟨E, -⟩ := vrRealization_homotopyEquiv 1 hr
  obtain ⟨e⟩ := vrCircle_homology l hr h₁ hrl k
  exact ⟨(hequiv k E).symm.trans e⟩

/-- The fibre consequence for the thickening and the angular circle: if
`VR^m_<(S¹; r) ≃ Sph 1 ∗ T` with `T` compact Hausdorff and path-connected, `p = 2m + 3` and
`u_p < r ≤ u_{p+2}`, then `Hₖ(T; ℤ) ≅ Hₖ(S^{p-2}; ℤ)`. -/
theorem fibre_homology_of_thick_join (m : ℕ) {r : ℝ} (hr : 0 < r)
    (h₁ : 2 * π * (m + 1) / (2 * (m + 1) + 1) < r)
    (hrl : r ≤ 2 * π * (m + 1 + 1) / (2 * (m + 1) + 3)) {T : Type} [TopologicalSpace T]
    [CompactSpace T] [T2Space T] [PathConnectedSpace T]
    (e : ContinuousMap.HomotopyEquiv (AThick 1 hr) (QuotientJoin (Sph 1) T)) (k : ℕ) :
    Nonempty (Hz k T ≃ₗ[ℤ] Hz k (Sphere (2 * m + 1))) := by
  obtain ⟨E, -⟩ := vrRealization_homotopyEquiv 1 hr
  exact fibre_homology_of_join m hr h₁ hrl ((E.trans e).trans
    (QuotientJoin.congr Discontinuity.AngSphere.homeomorph
      (Homeomorph.refl T)).toHomotopyEquiv) k

/-- Positive degrees of `fibre_homology_of_thick_join`, for a nonempty `T`. -/
theorem fibre_homology_succ_of_thick_join (m : ℕ) {r : ℝ} (hr : 0 < r)
    (h₁ : 2 * π * (m + 1) / (2 * (m + 1) + 1) < r)
    (hrl : r ≤ 2 * π * (m + 1 + 1) / (2 * (m + 1) + 3)) {T : Type} [TopologicalSpace T]
    [CompactSpace T] [T2Space T] [Nonempty T]
    (e : ContinuousMap.HomotopyEquiv (AThick 1 hr) (QuotientJoin (Sph 1) T)) (j : ℕ) :
    Nonempty (Hz (j + 1) T ≃ₗ[ℤ] Hz (j + 1) (Sphere (2 * m + 1))) := by
  obtain ⟨E, -⟩ := vrRealization_homotopyEquiv 1 hr
  exact fibre_homology_succ_of_join m hr h₁ hrl ((E.trans e).trans
    (QuotientJoin.congr Discontinuity.AngSphere.homeomorph
      (Homeomorph.refl T)).toHomotopyEquiv) j

end SphericalRips.RipsCircle
