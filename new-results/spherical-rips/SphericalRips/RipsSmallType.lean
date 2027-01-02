import SphericalRips.RipsJoinPlateau
import SphericalRips.RipsMWGapMain
import SphericalRips.RipsGapSpectrum
import TopComb.MetricThickening.CriticalSphere.Spheres

/-!
# The sphere type of `VR(S^n; r)` for `0 < r ≤ ζ_n`

Manuscript, Introduction: *Lim, Mémoli and Okutan proved that `VR(S^n; r) ≃ S^n` for
`0 < r ≤ ζ_n`, where `ζ_n = arccos(-1/(n+1))` is the diameter of the inscribed regular simplex*;
this is used in Corollary `cor:finite` (simple connectivity for `r ≤ ζ_n`) and in the proof of
Theorem `thm:main-s2` (the homotopy type of `VR(S²; r)` is that of `S²` for `r ≤ r₃ = ζ₂`).
Here it is proved for every `n`, for the strict complex with the weak topology, with no cited
input:

* `vrIncl_homotopyEquiv_of_le_zeta`: for `0 < r ≤ s ≤ ζ_n` the inclusion
  `VR(S^n; r) ↪ VR(S^n; s)` is a homotopy equivalence. No diameter in `(0, ζ_n)` is stationary
  (`not_stationaryDiam_of_lt_zeta`), so the gap criterion `mwCriterion` applies to `[r, s)`.
* `baryMap`: for `0 < r ≤ ζ_n` the map `|VR(S^n; r)| → S^n` sending a point, viewed as a finitely
  supported probability law `Σ λᵢ δ_{xᵢ}`, to the radial projection of `Σ λᵢ xᵢ`. The mean does not
  vanish because the support has diameter less than `ζ_n` (spherical Jung bound). The formula does
  not depend on the scale, so `baryMap` commutes with the inclusions (`baryMap_comp_incl`).
* `baryMap_homotopyEquiv_of_le`: for `0 < r ≤ π/2`, `baryMap` is a homotopy equivalence. This is
  the library theorem `TopComb.CriticalSphere.proposition_5_3_lt` (the strict Vietoris–Rips
  metric thickening of the sphere is homotopy equivalent to the sphere, by the linear homotopy to
  the Dirac mass at the normalized barycenter) composed with the library equivalence between the
  weak realization and the metric thickening (`vrRealization_homotopyEquiv`).
* `baryMap_homotopyEquiv`: **for `0 < r ≤ ζ_n`, `baryMap : |VR(S^n; r)| → S^n` is a homotopy
  equivalence** (`π/2 < ζ_n`, and two out of three with the inclusion from `min r (π/2)`).
* `vr_homotopyEquiv_sphere`, `sphereTypeUpTo_zeta`: `VR(S^n; r) ≃ S^n` for `0 < r ≤ ζ_n`, and the
  named statement `SphereTypeUpTo n (zeta n)`.
-/

noncomputable section

open Real Topology TopComb TopComb.Rips TopComb.Discontinuity TopComb.CriticalSphere
open AbstractSimplicialComplex ContinuousMap
open SphericalRips.JoinPlateau

namespace SphericalRips.Small

variable {n : ℕ}

/-! ### Homotopy-equivalence bookkeeping -/

section Tools

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map homotopic to a homotopy equivalence is a homotopy equivalence with that map as its
forward map. -/
def homotopyEquivOfHomotopic (e : X ≃ₕ Y) (f : C(X, Y)) (h : f.Homotopic e.toFun) :
    X ≃ₕ Y where
  toFun := f
  invFun := e.invFun
  left_inv := ((ContinuousMap.Homotopic.refl e.invFun).comp h).trans e.left_inv
  right_inv := (h.comp (ContinuousMap.Homotopic.refl e.invFun)).trans e.right_inv

/-- Two out of three: if `g ∘ i = f` with `i` and `f` homotopy equivalences, then `g` is a
homotopy equivalence with forward map `g`. -/
theorem exists_homotopyEquiv_of_comp (i : X ≃ₕ Y) (f : X ≃ₕ Z) (g : C(Y, Z))
    (h : g.comp i.toFun = f.toFun) : ∃ e : Y ≃ₕ Z, e.toFun = g := by
  refine ⟨homotopyEquivOfHomotopic (i.symm.trans f) g ?_, rfl⟩
  have h1 : g.Homotopic (g.comp (i.toFun.comp i.invFun)) :=
    (ContinuousMap.Homotopic.refl g).comp i.right_inv.symm
  have h2 : g.comp (i.toFun.comp i.invFun) = f.toFun.comp i.invFun := by
    rw [← ContinuousMap.comp_assoc, h]
  rw [h2] at h1
  exact h1

end Tools

/-! ### The scales up to `ζ_n` -/

theorem zeta_le_pi' (n : ℕ) : zeta n ≤ π := arccos_le_pi _

theorem pi_div_two_lt_zeta' (n : ℕ) : π / 2 < zeta n := by
  have h := half_pi_lt_arccos (E := SphereAmbient n) (by simp)
  have hd : (Module.finrank ℝ (SphereAmbient n) : ℝ) = (n : ℝ) + 1 := by simp
  rwa [hd] at h

/-- No stationary diameter of `S^n` lies in `[r, s)` when `0 < r` and `s ≤ ζ_n`. -/
theorem not_stationary_of_le_zeta {r s : ℝ} (hr : 0 < r) (hs : s ≤ zeta n) :
    ∀ D, r ≤ D → D < s → ¬ StationaryDiam n D := fun _ hD1 hD2 =>
  not_stationaryDiam_of_lt_zeta (hr.trans_le hD1) (hD2.trans_le hs)

/-- **The inclusions below `ζ_n` are homotopy equivalences.** For `0 < r ≤ s ≤ ζ_n` the inclusion
`VR(S^n; r) ↪ VR(S^n; s)` of weak realizations of strict Vietoris–Rips complexes is a homotopy
equivalence. -/
theorem vrIncl_homotopyEquiv_of_le_zeta {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hs : s ≤ zeta n) :
    ∃ e : (vietorisRipsComplex (GeoSphere n) r hr).Realization ≃ₕ
        (vietorisRipsComplex (GeoSphere n) s (hr.trans_le hrs)).Realization,
      ⇑e.toFun = realizationMap (vietorisRipsComplex_mono _ hr (hr.trans_le hrs) hrs) :=
  mwCriterion n r s hr hrs (hs.trans (zeta_le_pi' n)) (not_stationary_of_le_zeta hr hs)

/-! ### The normalized barycenter -/

/-- Distances on the angular sphere are at most `π`. -/
theorem dist_le_pi (x y : Sph n) : dist x y ≤ π := by
  rw [AngSphere.dist_eq_angle]
  exact InnerProductGeometry.angle_le_pi _ _

/-- A law of the strict thickening as a law of the closed thickening at scale `π`. -/
def toThickPi {r : ℝ} (hr : 0 < r) (μ : AThick n hr) :
    TopComb.MetricThickening (Sph n) π :=
  ⟨μ.1, fun x _ y _ => dist_le_pi x y⟩

theorem continuous_toThickPi {r : ℝ} (hr : 0 < r) : Continuous (toThickPi (n := n) hr) :=
  (Isometry.of_dist_eq fun _ _ => rfl : Isometry (toThickPi (n := n) hr)).continuous

theorem sphereMean_eq_barycenter {r : ℝ} (hr : 0 < r) (μ : AThick n hr) :
    sphereMean μ.1 = MetricThickening.barycenter (toThickPi hr μ) := rfl

/-- **Spherical Jung bound.** A law of `VR^m_<(S^n; r)` with `r ≤ ζ_n` has a nonzero mean. -/
theorem sphereMean_ne_zero_of_le_zeta {r : ℝ} (hr : 0 < r) (hrz : r ≤ zeta n) (μ : AThick n hr) :
    sphereMean μ.1 ≠ 0 := by
  obtain ⟨ρ, hρr, hρs⟩ := exists_lt_forall_dist_le μ.1.support_nonempty (mem_vrLt.1 μ.2).2
  have hd : (Module.finrank ℝ (SphereAmbient n) : ℝ) = (n : ℝ) + 1 := by simp
  have hρ : ρ < arccos (-1 / (Module.finrank ℝ (SphereAmbient n) : ℝ)) := by
    rw [hd]; exact hρr.trans_le hrz
  exact MetricThickening.barycenter_ne_zero (E := SphereAmbient n) (by simp) hρ
    (⟨μ.1, hρs⟩ : TopComb.MetricThickening (Sph n) ρ)

theorem continuous_sphereMean {r : ℝ} (hr : 0 < r) :
    Continuous fun μ : AThick n hr => sphereMean μ.1 := by
  have h : (fun μ : AThick n hr => sphereMean μ.1) =
      (MetricThickening.barycenter : TopComb.MetricThickening (Sph n) π → SphereAmbient n) ∘
        toThickPi hr := funext fun μ => sphereMean_eq_barycenter hr μ
  rw [h]
  exact MetricThickening.continuous_barycenter.comp (continuous_toThickPi hr)

/-- The radial projection of nonzero vectors to the angular sphere. -/
def normalizeMap : C({x : SphereAmbient n // x ≠ 0}, Sph n) :=
  ⟨fun x => AngSphere.normalize (x : SphereAmbient n) x.property, AngSphere.continuous_normalize⟩

/-- The nonzero mean of a law of `VR^m_<(S^n; r)`, `r ≤ ζ_n`. -/
def meanMap {r : ℝ} (hr : 0 < r) (hrz : r ≤ zeta n) :
    C(AThick n hr, {x : SphereAmbient n // x ≠ 0}) :=
  ⟨fun μ => ⟨sphereMean μ.1, sphereMean_ne_zero_of_le_zeta hr hrz μ⟩,
    (continuous_sphereMean hr).subtype_mk _⟩

/-- The normalized barycenter `VR^m_<(S^n; r) → S^n`, `μ ↦ f(μ)/‖f(μ)‖`, for `0 < r ≤ ζ_n`. -/
def thickBary {r : ℝ} (hr : 0 < r) (hrz : r ≤ zeta n) : C(AThick n hr, Sph n) :=
  normalizeMap.comp (meanMap hr hrz)

/-- The law on the angular sphere of a point of the weak realization of `VR(S^n; r)`. -/
def lawMap {r : ℝ} (hr : 0 < r) :
    C((vietorisRipsComplex (GeoSphere n) r hr).Realization, AThick n hr) :=
  (thickIso n hr : C(ComplexThickening (vietorisRipsLtComplex (GeoSphere n) hr), AThick n hr)).comp
    (ComplexThickening.toThickening (vietorisRipsLtComplex (GeoSphere n) hr))

theorem lawMap_val {r : ℝ} (hr : 0 < r) (x : (vietorisRipsComplex (GeoSphere n) r hr).Realization) :
    (lawMap hr x).1 = FiniteProbability.map (AngSphere.geoSphereIsometry n)
      (ComplexThickening.toThickening (vietorisRipsLtComplex (GeoSphere n) hr) x).1 := rfl

/-- The law of a point does not depend on the scale. -/
theorem lawMap_realizationMap {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s)
    (x : (vietorisRipsComplex (GeoSphere n) r hr).Realization) :
    (lawMap hs (realizationMap (vietorisRipsComplex_mono _ hr hs hrs) x)).1 = (lawMap hr x).1 := by
  rw [lawMap_val, lawMap_val]
  exact congrArg (FiniteProbability.map _) (toThickening_realizationMap n hr hs hrs x)

/-- **The barycentric map** `|VR(S^n; r)| → S^n` for `0 < r ≤ ζ_n`: a point, viewed as the law
`Σ λᵢ δ_{xᵢ}` on the sphere, goes to the radial projection of `Σ λᵢ xᵢ`. -/
def baryMap {r : ℝ} (hr : 0 < r) (hrz : r ≤ zeta n) :
    C((vietorisRipsComplex (GeoSphere n) r hr).Realization, TopComb.Examples.Sphere n) :=
  (AngSphere.homeomorph (E := SphereAmbient n) :
    C(Sph n, TopComb.Examples.Sphere n)).comp
    ((thickBary hr hrz).comp (lawMap hr))

theorem baryMap_apply {r : ℝ} (hr : 0 < r) (hrz : r ≤ zeta n)
    (x : (vietorisRipsComplex (GeoSphere n) r hr).Realization) :
    baryMap hr hrz x = AngSphere.homeomorph (AngSphere.normalize (sphereMean (lawMap hr x).1)
      (sphereMean_ne_zero_of_le_zeta hr hrz _)) := rfl

/-- **Naturality**: the barycentric maps commute with the inclusions between scales. -/
theorem baryMap_comp_incl {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s)
    (hsz : s ≤ zeta n) :
    (baryMap hs hsz).comp (MWGap.vrIncl (n := n) hr hs hrs) =
      baryMap hr (hrs.trans hsz) := by
  ext1 x
  rw [ContinuousMap.comp_apply, baryMap_apply, baryMap_apply]
  congr 1

/-! ### Small scales -/

/-- **`VR(S^n; r) ≃ S^n` for `0 < r ≤ π/2`, by the barycentric map.** -/
theorem baryMap_homotopyEquiv_of_le {r : ℝ} (hr : 0 < r) (hr2 : r ≤ π / 2) :
    ∃ e : (vietorisRipsComplex (GeoSphere n) r hr).Realization ≃ₕ TopComb.Examples.Sphere n,
      e.toFun = baryMap hr (hr2.trans (pi_div_two_lt_zeta' n).le) := by
  obtain ⟨E₁, hE₁⟩ := vrRealization_homotopyEquiv n hr
  obtain ⟨e₂, he₂, -⟩ := proposition_5_3_lt (E := SphereAmbient n) (by simp) hr hr2
  let E : (vietorisRipsComplex (GeoSphere n) r hr).Realization ≃ₕ TopComb.Examples.Sphere n :=
    (E₁.trans e₂).trans (AngSphere.homeomorph (E := SphereAmbient n)).toHomotopyEquiv
  refine ⟨E, ContinuousMap.ext fun x => ?_⟩
  obtain ⟨hm, hx⟩ := he₂ (E₁.toFun x)
  change AngSphere.homeomorph (e₂.toFun (E₁.toFun x)) = _
  rw [hx, baryMap_apply]
  congr 1
  apply AngSphere.ext
  simp only [AngSphere.coe_normalize]
  have h1 : (E₁.toFun x).1 = (lawMap hr x).1 := hE₁ x
  rw [h1]

/-! ### All scales up to `ζ_n` -/

/-- **`VR(S^n; r) ≃ S^n` for `0 < r ≤ ζ_n` (Lim–Mémoli–Okutan), by the barycentric map.** For
every `n` and `0 < r ≤ ζ_n = arccos(-1/(n+1))`, the barycentric map from the weak realization of
the strict Vietoris–Rips complex `VR(S^n; r)` to `S^n` is a homotopy equivalence. -/
theorem baryMap_homotopyEquiv {r : ℝ} (hr : 0 < r) (hrz : r ≤ zeta n) :
    ∃ e : (vietorisRipsComplex (GeoSphere n) r hr).Realization ≃ₕ TopComb.Examples.Sphere n,
      e.toFun = baryMap hr hrz := by
  set a := min r (π / 2) with ha
  have ha0 : 0 < a := lt_min hr (by positivity)
  have har : a ≤ r := min_le_left _ _
  have ha2 : a ≤ π / 2 := min_le_right _ _
  obtain ⟨f, hf⟩ := baryMap_homotopyEquiv_of_le (n := n) ha0 ha2
  obtain ⟨i, hi⟩ := vrIncl_homotopyEquiv_of_le_zeta (n := n) ha0 har hrz
  refine exists_homotopyEquiv_of_comp i f (baryMap hr hrz) ?_
  rw [hf]
  have hi' : i.toFun = MWGap.vrIncl (n := n) ha0 hr har :=
    ContinuousMap.ext fun x => congrFun hi x
  rw [hi']
  exact baryMap_comp_incl ha0 hr har hrz

/-- **`VR(S^n; r) ≃ S^n` for `0 < r ≤ ζ_n`** (manuscript, Introduction, after Lim–Mémoli–Okutan;
no cited input). -/
theorem vr_homotopyEquiv_sphere {r : ℝ} (hr : 0 < r) (hrz : r ≤ zeta n) :
    Nonempty ((vietorisRipsComplex (GeoSphere n) r hr).Realization ≃ₕ
      TopComb.Examples.Sphere n) :=
  let ⟨e, _⟩ := baryMap_homotopyEquiv hr hrz; ⟨e⟩

/-- The strict Vietoris–Rips complexes `VR(S^n; r)` with `0 < r ≤ t` all have the homotopy type
of `S^n`. -/
def SphereTypeUpTo (n : ℕ) (t : ℝ) : Prop :=
  ∀ (r : ℝ) (hr : 0 < r), r ≤ t →
    Nonempty ((vietorisRipsComplex (GeoSphere n) r hr).Realization ≃ₕ TopComb.Examples.Sphere n)

/-- `VR(S^n; r) ≃ S^n` for every `0 < r ≤ ζ_n`. -/
theorem sphereTypeUpTo_zeta (n : ℕ) : SphereTypeUpTo n (zeta n) := fun _ hr hrz =>
  vr_homotopyEquiv_sphere hr hrz

/-- On `S²`: `VR(S²; r) ≃ S²` for `0 < r ≤ r₃`, the diameter of the regular tetrahedron. -/
theorem sphereTypeUpTo_r3 : SphereTypeUpTo 2 (rP 3) := by
  rw [rP_three]; exact sphereTypeUpTo_zeta 2

end SphericalRips.Small
