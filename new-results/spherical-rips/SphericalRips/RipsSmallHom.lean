import SphericalRips.RipsSmallType
import SphericalRips.RipsConnJoin
import TopComb.Connectivity.Glue

/-!
# Homology and connectivity of `VR(S^n; r)` for `0 < r ≤ ζ_n`

Consequences of `VR(S^n; r) ≃ S^n` for `0 < r ≤ ζ_n` (module `RipsSmallType`) used in the
manuscript: in Corollary `cor:finite` (`VR(S^n; r)` is simply connected for `r ≤ ζ_n`, `n ≥ 2`) and
in the proof of Theorem `thm:main-s2` (the integral homology of `VR(S²; r)` for `r ≤ r₃` is that of
`S²`, which differs from the first row of Table `tab:homology`).

* `isZero_hz_sphere`, `hzSphereIso`: `H_j(S^n; ℤ) = 0` for `j ≥ 1`, `j ≠ n`, and `H_n(S^n; ℤ) ≅ ℤ`
  for `n ≥ 1` (TauCeti's reduced homology of spheres).
* `isZero_hz_vr`, `hzVrIso`, `conn_vr`, `simplyConnectedSpace_vr`: the same groups for
  `|VR(S^n; r)|`, `0 < r ≤ ζ_n`; its connectivity is `n - 1`, and it is simply connected for
  `n ≥ 2`.
* `isZero_hz_vr_two`, `conn_vr_two`: on `S²`, for `0 < r ≤ r₃`, `H_j(VR(S²; r)) = 0` for
  `j ≥ 1`, `j ≠ 2` (in particular `H₄ = 0`), and `conn VR(S²; r) = 1`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopComb TopComb.Rips AbstractSimplicialComplex
open SphericalRips.Conn TopologicalSpace

namespace SphericalRips.Small

variable {n : ℕ}

/-! ### Integral homology of the sphere -/

/-- `H_{q+1}(S^n; ℤ) = 0` when `q + 1 ≠ n`. -/
theorem isZero_hz_sphere (n q : ℕ) (hq : q + 1 ≠ n) :
    IsZero (Hz (TopComb.Examples.Sphere n) (q + 1)) :=
  (TauCeti.isZero_reducedSingularHomologyFunctor_sphere_of_ne (ModuleCat.of ℤ ℤ)
    (E := EuclideanSpace ℝ (Fin (n + 1))) (by simp) hq).of_iso
    ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) q).app _).symm

/-- `H_n(S^n; ℤ) ≅ ℤ` for `n ≥ 1`, through the generator of the standard basis. -/
def hzSphereIso (k : ℕ) : Hz (TopComb.Examples.Sphere (k + 1)) (k + 1) ≅ ModuleCat.of ℤ ℤ :=
  ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) k).app _).symm ≪≫
    TauCeti.reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ)
      (EuclideanSpace.basisFun (Fin (k + 1 + 1)) ℝ)

theorem not_isZero_int : ¬ IsZero (ModuleCat.of ℤ ℤ) := fun h => by
  have := ModuleCat.subsingleton_of_isZero h
  exact absurd (Subsingleton.elim (0 : ℤ) 1) (by norm_num)

/-- The `n`-sphere has connectivity `n - 1` (`n ≥ 1`). -/
theorem conn_sphere (k : ℕ) :
    conn (TopComb.Examples.Sphere (k + 1)) = ((k : ℤ) : WithTop ℤ) := by
  rw [conn_eq_natCast_iff]
  exact ⟨isConnBelow_sphere (k + 1),
    not_isConnBelow_of_not_isZero fun h => not_isZero_int (h.of_iso (hzSphereIso k).symm)⟩

/-! ### The complexes `VR(S^n; r)` for `0 < r ≤ ζ_n` -/

/-- `H_{q+1}(VR(S^n; r); ℤ) = 0` for `q + 1 ≠ n` and `0 < r ≤ ζ_n`. -/
theorem isZero_hz_vr {r : ℝ} (hr : 0 < r) (hrz : r ≤ zeta n) (q : ℕ) (hq : q + 1 ≠ n) :
    IsZero (Hz (vietorisRipsComplex (GeoSphere n) r hr).Realization (q + 1)) :=
  let ⟨e⟩ := vr_homotopyEquiv_sphere hr hrz
  (isZero_hz_sphere n q hq).of_iso (hzIsoOfHomotopyEquiv e (q + 1))

/-- `H_n(VR(S^n; r); ℤ) ≅ ℤ` for `n ≥ 1` and `0 < r ≤ ζ_n`. -/
theorem hzVrIso {k : ℕ} {r : ℝ} (hr : 0 < r) (hrz : r ≤ zeta (k + 1)) :
    Nonempty (Hz (vietorisRipsComplex (GeoSphere (k + 1)) r hr).Realization (k + 1) ≅
      ModuleCat.of ℤ ℤ) :=
  let ⟨e⟩ := vr_homotopyEquiv_sphere hr hrz
  ⟨hzIsoOfHomotopyEquiv e (k + 1) ≪≫ hzSphereIso k⟩

/-- `conn VR(S^n; r) = n - 1` for `n ≥ 1` and `0 < r ≤ ζ_n`. -/
theorem conn_vr {k : ℕ} {r : ℝ} (hr : 0 < r) (hrz : r ≤ zeta (k + 1)) :
    conn (vietorisRipsComplex (GeoSphere (k + 1)) r hr).Realization = ((k : ℤ) : WithTop ℤ) :=
  let ⟨e⟩ := vr_homotopyEquiv_sphere hr hrz
  (conn_congr e).trans (conn_sphere k)

/-- **`VR(S^n; r)` is simply connected for `n ≥ 2` and `0 < r ≤ ζ_n`** (used in Corollary
`cor:finite`). -/
theorem simplyConnectedSpace_vr (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) (hrz : r ≤ zeta n) :
    SimplyConnectedSpace (vietorisRipsComplex (GeoSphere n) r hr).Realization := by
  obtain ⟨e⟩ := vr_homotopyEquiv_sphere hr hrz
  have h : IsConnBelow 2 (TopComb.Examples.Sphere n) := (isConnBelow_sphere n).mono hn
  have h' : IsConnBelow 2 (vietorisRipsComplex (GeoSphere n) r hr).Realization := by
    rw [← connGE_sub_one_iff] at h ⊢
    exact (connGE_congr e).2 h
  exact isConnBelow_two_iff_simplyConnectedSpace.1 h'

/-! ### The two-sphere up to `r₃` -/

/-- On `S²`, for `0 < r ≤ r₃`: `H_j(VR(S²; r); ℤ) = 0` for `j ≥ 1`, `j ≠ 2`. -/
theorem isZero_hz_vr_two {r : ℝ} (hr : 0 < r) (hr3 : r ≤ rP 3) (q : ℕ) (hq : q + 1 ≠ 2) :
    IsZero (Hz (vietorisRipsComplex (GeoSphere 2) r hr).Realization (q + 1)) :=
  isZero_hz_vr hr (hr3.trans_eq rP_three) q hq

/-- On `S²`, for `0 < r ≤ r₃`: `H₄(VR(S²; r); ℤ) = 0`. -/
theorem isZero_hz_vr_two_four {r : ℝ} (hr : 0 < r) (hr3 : r ≤ rP 3) :
    IsZero (Hz (vietorisRipsComplex (GeoSphere 2) r hr).Realization 4) :=
  isZero_hz_vr_two hr hr3 3 (by norm_num)

/-- On `S²`, for `0 < r ≤ r₃`: `H₂(VR(S²; r); ℤ) ≅ ℤ`. -/
theorem hzVrIso_two {r : ℝ} (hr : 0 < r) (hr3 : r ≤ rP 3) :
    Nonempty (Hz (vietorisRipsComplex (GeoSphere 2) r hr).Realization 2 ≅ ModuleCat.of ℤ ℤ) :=
  hzVrIso (k := 1) hr (hr3.trans_eq rP_three)

/-- On `S²`, for `0 < r ≤ r₃`: `conn VR(S²; r) = 1`. -/
theorem conn_vr_two {r : ℝ} (hr : 0 < r) (hr3 : r ≤ rP 3) :
    conn (vietorisRipsComplex (GeoSphere 2) r hr).Realization = ((1 : ℤ) : WithTop ℤ) :=
  conn_vr (k := 1) hr (hr3.trans_eq rP_three)

end SphericalRips.Small
