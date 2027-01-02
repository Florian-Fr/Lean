import SphericalRips.RipsJoinIncl
import SphericalRips.RipsFinal
import TopComb.MetricThickening.Vietoris.Complexes
import TopComb.MetricThickening.CriticalSphere.Theorem54General

/-!
# The homotopy type of the first plateau (Theorem `thm:firstplateau`)

* `exists_plateau_sandwich` (no cited input, every `n ≥ 1`): for every `c > ζ_n` there is
  `b ∈ (ζ_n, c)` such that the join `J = S^n ∗ F_n` of the sphere with the space of inscribed
  regular simplices is a homotopy retract of the strict thickening `VR^m_<(S^n; b)`, and the
  inclusion into `VR^m_<(S^n; c)` factors through `J` up to homotopy.
* `vrRealization_homotopyEquiv`: the realization `|VR(S^n; r)|` (weak topology) of the strict
  complex is homotopy equivalent to the thickening `VR^m_<(S^n; r)`, naturally in `r`
  (the library theorem `TopComb.exists_homotopyEquiv_vietorisRipsLtComplex`, transported from the
  geodesic sphere `GeoSphere n` to the angular sphere by `AngSphere.geoSphereIsometry`).
* `first_plateau_homotopyEquiv`: given the cited criterion `MWCriterion n`
  (proved: `mwCriterion`; hypothesis-free forms `_uncond`), for `n ≥ 2` and
  `ζ_n < r ≤ r*_n` (closed endpoint included), `VR(S^n; r) ≃ S^n ∗ SO(n+1)/A_{n+2}`.
-/

noncomputable section

open Set Topology Filter Metric Real unitInterval TopComb TopComb.CriticalSphere
open TopComb.AlexandrovSpaces TopComb.Rips.Plateau ContinuousMap TopComb.Discontinuity TopComb.Rips
open AbstractSimplicialComplex
open scoped RealInnerProductSpace

namespace SphericalRips.JoinPlateau

variable {m : ℕ}

/-- **The join is a homotopy retract just above the simplex scale** (no cited input). For
`m ≥ 1` and `c > ζ_m` there are `b` with `ζ_m < b < c` and maps `f : J → VR^m_<(S^m; b)`,
`g : VR^m_<(S^m; b) → J` with `g ∘ f ≃ id_J` and `i ∘ f ∘ g ≃ i` for the inclusion
`i : VR^m_<(S^m; b) → VR^m_<(S^m; c)`. -/
theorem exists_plateau_sandwich (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c) (hζc : simplexAngle m < c) :
    ∃ (b : ℝ) (hb : 0 < b) (hbc : b ≤ c), simplexAngle m < b ∧ b < c ∧
      ∃ (f : C(SimplexJoin m, AThick m hb)) (g : C(AThick m hb, SimplexJoin m)),
        (g.comp f).Homotopic (ContinuousMap.id _) ∧
        ((athickIncl hb hc hbc).comp (f.comp g)).Homotopic (athickIncl hb hc hbc) := by
  set gap := c - simplexAngle m with hgap
  have hg : 0 < gap := by linarith
  obtain ⟨ε, ⟨hε0, hεt⟩, R, hfix, hR⟩ := exists_recovery hm (η := gap / 3) (t₀ := gap / 3)
    (by positivity) (by positivity)
  have hGR : GoodRecovery m R ε (gap / 3) :=
    ⟨hfix, fun μ hd hs => (hR μ hd hs).1, fun μ hd hs => (hR μ hd hs).2⟩
  have hρ := criticalDiskRadius_pos (finrank_pos' m)
  set δ := min ε (criticalDiskRadius (SphereAmbient m)) / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hδε : 2 * δ ≤ ε := by
    rw [hδdef]; linarith [min_le_left ε (criticalDiskRadius (SphereAmbient m))]
  have hδρ : 2 * δ ≤ criticalDiskRadius (SphereAmbient m) := by
    rw [hδdef]; linarith [min_le_right ε (criticalDiskRadius (SphereAmbient m))]
  have hζ0 := simplexAngle_nonneg m
  set b := simplexAngle m + ε with hbdef
  have hb : 0 < b := by linarith
  have hζb : simplexAngle m < b := by linarith
  have hbc' : b < c := by linarith
  have hbη : b + gap / 3 ≤ c := by linarith
  refine ⟨b, hb, hbc'.le, hζb, hbc', phiMap hb hζb, gammaMap hGR hδ hδε hb le_rfl,
    gamma_comp_phi_homotopic hGR hδ hδε hδρ hb le_rfl hζb, ?_⟩
  exact incl_comp_homotopic hGR hδ hδε hb le_rfl hζb hc hbc'.le hbη

end SphericalRips.JoinPlateau

namespace SphericalRips

open JoinPlateau

/-! ### From the geodesic sphere to the angular sphere -/

theorem vietorisRipsLtComplex_eq (n : ℕ) {r : ℝ} (hr : 0 < r) :
    vietorisRipsLtComplex (GeoSphere n) hr = vietorisRipsComplex (GeoSphere n) r hr := rfl

/-- The isometry `GeoSphere n ≃ᵢ S^n` moves the strict Vietoris–Rips thickenings. -/
def thickIsoMap (n : ℕ) {r : ℝ} (hr : 0 < r) :
    C(ComplexThickening (vietorisRipsLtComplex (GeoSphere n) hr), AThick n hr) := by
  classical
  refine ⟨ComplexThickening.map (AngSphere.geoSphereIsometry n) fun τ hτ => ?_, ?_⟩
  · refine mem_vrLt.2 ⟨(mem_vietorisRipsLt.1 hτ).1.image _, fun x hx y hy => ?_⟩
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
    rw [(AngSphere.geoSphereIsometry n).dist_eq]
    exact (mem_vietorisRipsLt.1 hτ).2 x' hx' y' hy'
  · exact (ComplexThickening.lipschitzWith_map
      (AngSphere.geoSphereIsometry n).isometry.lipschitzWith _).continuous

/-- The inverse direction. -/
def thickIsoInv (n : ℕ) {r : ℝ} (hr : 0 < r) :
    C(AThick n hr, ComplexThickening (vietorisRipsLtComplex (GeoSphere n) hr)) := by
  classical
  refine ⟨ComplexThickening.map (AngSphere.geoSphereIsometry n).symm fun τ hτ => ?_, ?_⟩
  · refine ⟨(mem_vrLt.1 hτ).1.image _, fun x hx y hy => ?_⟩
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
    rw [(AngSphere.geoSphereIsometry n).symm.dist_eq]
    exact (mem_vrLt.1 hτ).2 x' hx' y' hy'
  · exact (ComplexThickening.lipschitzWith_map
      (AngSphere.geoSphereIsometry n).symm.isometry.lipschitzWith _).continuous

/-- The strict Vietoris–Rips thickenings of `GeoSphere n` and of the angular sphere agree. -/
def thickIso (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ComplexThickening (vietorisRipsLtComplex (GeoSphere n) hr) ≃ₜ AThick n hr where
  toFun := thickIsoMap n hr
  invFun := thickIsoInv n hr
  left_inv μ := Subtype.ext (by
    change FiniteProbability.map _ (FiniteProbability.map _ μ.1) = μ.1
    rw [FiniteProbability.map_map]
    convert FiniteProbability.map_id μ.1
    funext x; exact (AngSphere.geoSphereIsometry n).symm_apply_apply x)
  right_inv μ := Subtype.ext (by
    change FiniteProbability.map _ (FiniteProbability.map _ μ.1) = μ.1
    rw [FiniteProbability.map_map]
    convert FiniteProbability.map_id μ.1
    funext x; exact (AngSphere.geoSphereIsometry n).apply_symm_apply x)
  continuous_toFun := (thickIsoMap n hr).continuous
  continuous_invFun := (thickIsoInv n hr).continuous

/-- **`|VR(S^n; r)| ≃ VR^m_<(S^n; r)`**: the library homotopy equivalence between the weak
realization of the strict Vietoris–Rips complex and its metric thickening, on the angular sphere. -/
theorem vrRealization_homotopyEquiv (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ E : (vietorisRipsComplex (GeoSphere n) r hr).Realization ≃ₕ AThick n hr,
      ∀ x, (E.toFun x).1 = FiniteProbability.map (AngSphere.geoSphereIsometry n)
        (ComplexThickening.toThickening (vietorisRipsLtComplex (GeoSphere n) hr) x).1 := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_vietorisRipsLtComplex (X := GeoSphere n) hr
  refine ⟨e.trans (thickIso n hr).toHomotopyEquiv, fun x => ?_⟩
  change (thickIsoMap n hr (e.toFun x)).1 = _
  rw [he]
  rfl

/-- The weights of the barycentric map do not depend on the scale. -/
theorem toThickening_realizationMap (n : ℕ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s)
    (x : (vietorisRipsComplex (GeoSphere n) r hr).Realization) :
    (ComplexThickening.toThickening (vietorisRipsLtComplex (GeoSphere n) hs)
      (realizationMap (vietorisRipsComplex_mono _ hr hs hrs) x)).1 =
      (ComplexThickening.toThickening (vietorisRipsLtComplex (GeoSphere n) hr) x).1 :=
  FiniteProbability.ext (by exact realizationMap_val (vietorisRipsComplex_mono _ hr hs hrs) x)

theorem zeta_eq_simplexAngle (n : ℕ) : zeta n = simplexAngle n := rfl

/-- **Theorem `thm:firstplateau`, homotopy type.** Given the critical-diameter criterion of
Mémoli and Wang (`MWCriterion n`), for `n ≥ 2` and `ζ_n < r ≤ r*_n`, the strict Vietoris–Rips
complex `VR(S^n; r)` with the weak topology is homotopy equivalent to the join of `S^n` with the
space `F_n` of inscribed regular simplices. The closed endpoint `r = r*_n` is included. -/
theorem first_plateau_homotopyEquiv_simplexJoin {n : ℕ} (hn : 2 ≤ n) (hMW : MWCriterion n)
    {r : ℝ} (hr : zeta n < r) (hrs : r ≤ rStar n) (h0 : 0 < r) :
    Nonempty ((vietorisRipsComplex (GeoSphere n) r h0).Realization ≃ₕ SimplexJoin n) := by
  rw [zeta_eq_simplexAngle] at hr
  obtain ⟨b, hb, hbr, hζb, -, f, g, hgf, hfg⟩ :=
    exists_plateau_sandwich (m := n) (by omega) h0 hr
  obtain ⟨hb0, k, hk⟩ := first_plateau_inclusion hn hMW (r := b) (s := r)
    (by rw [zeta_eq_simplexAngle]; exact hζb) hbr hrs
  obtain ⟨Eb, hEb⟩ := vrRealization_homotopyEquiv n hb0
  obtain ⟨Er, hEr⟩ := vrRealization_homotopyEquiv n h0
  have hnat : (athickIncl hb0 h0 hbr).comp Eb.toFun = Er.toFun.comp k.toFun := by
    ext x : 1
    apply Subtype.ext
    change (Eb.toFun x).1 = (Er.toFun (k.toFun x)).1
    rw [hEb, hEr, hk]
    exact congrArg _ (toThickening_realizationMap n hb0 h0 hbr x).symm
  have hi := homotopic_of_comm Eb Er k _ hnat
  have hX := homotopyEquivOfSandwich f g (athickIncl hb0 h0 hbr) _ hi hgf hfg
  exact ⟨(k.symm.trans Eb).trans hX⟩

/-- **Theorem `thm:firstplateau`** (and the first line of Theorem `thm:main-drop`). Given
`MWCriterion n`, for `n ≥ 2` and `ζ_n < r ≤ r*_n`:
`VR(S^n; r) ≃ S^n ∗ SO(n+1)/A_{n+2}`, a homotopy equivalence of the weak realization of the
strict complex with the join of the sphere and the rotation group modulo the alternating group of
the vertices of a regular simplex. -/
theorem first_plateau_homotopyEquiv {n : ℕ} (hn : 2 ≤ n) (hMW : MWCriterion n) {r : ℝ}
    (hr : zeta n < r) (hrs : r ≤ rStar n) (h0 : 0 < r) :
    Nonempty ((vietorisRipsComplex (GeoSphere n) r h0).Realization ≃ₕ
      QuotientJoin (TopComb.Examples.Sphere n) (RegularFrame.SimplexRotationQuotient n)) := by
  obtain ⟨e⟩ := first_plateau_homotopyEquiv_simplexJoin hn hMW hr hrs h0
  exact ⟨e.trans (QuotientJoin.congr AngSphere.homeomorph
    (RegularFrame.simplexModuliHomeomorph n).symm).toHomotopyEquiv⟩

end SphericalRips
