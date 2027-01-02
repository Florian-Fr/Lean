import SphericalRips.RipsStationary
import TopComb.Rips.Critical.GeoSphere
import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex

/-!
# Bridge to the strict Vietoris–Rips complexes of `TopComb`

`TopComb.Rips.GeoSphere n` is the unit sphere of `ℝ^{n+1}` with the geodesic metric, and
`AbstractSimplicialComplex.vietorisRipsComplex X r hr` has as faces the nonempty finsets of
pairwise distance `< r` (the strict convention of the manuscript). We show:

* `critSet_mem_vietorisRips_iff`: the critical configuration `X_*` (with `n + 4` vertices) is a
  simplex of `VR(S^n; r)` iff `r > r*_n`;
* `critSet_maximal`: at the closed scale `r*_n` no further point of `S^n` is within distance
  `r*_n` of every vertex of `X_*` (Lemma `lem:rigid`);
* the same two statements for the regular odd pyramids on `S²` and `r_p`;
* `MWCriterion`: the cited Mémoli–Wang critical-diameter criterion, stated as a named `Prop`
  (not assumed anywhere in this file) (proved: `mwCriterion`; hypothesis-free forms `_uncond`).
-/

noncomputable section

open Real Finset TopComb.Rips AbstractSimplicialComplex
open scoped RealInnerProductSpace

namespace SphericalRips

/-- A unit vector of `ℝ^{n+1}` as a point of the geodesic sphere. -/
def toGeo {n : ℕ} (x : Eu (n + 1)) (hx : ‖x‖ = 1) : GeoSphere n :=
  GeoSphere.ofSphere ⟨x, by simpa [mem_sphere_zero_iff_norm] using hx⟩

theorem toGeo_val {n : ℕ} (x : Eu (n + 1)) (hx : ‖x‖ = 1) :
    ((toGeo x hx).toSphere : Eu (n + 1)) = x := rfl

theorem dist_toGeo {n : ℕ} (x y : Eu (n + 1)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    dist (toGeo x hx) (toGeo y hy) = arccos ⟪x, y⟫ := by
  rw [GeoSphere.dist_eq_theta, angle_formula]; rfl

/-- Every point of the geodesic sphere comes from a unit vector. -/
theorem exists_toGeo {n : ℕ} (y : GeoSphere n) :
    ∃ (v : Eu (n + 1)) (hv : ‖v‖ = 1), y = toGeo v hv :=
  ⟨(y.toSphere : Eu (n + 1)), by simp, rfl⟩

/-- Classical decidable equality on the geodesic sphere, needed to form vertex finsets. It is a
`local` instance: importers do not see it, so it cannot create instance diamonds downstream. -/
noncomputable local instance instDecEqGeoSphere {n : ℕ} : DecidableEq (GeoSphere n) :=
  Classical.decEq _

section Config

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- The vertex set of a unit configuration, as a finset of the geodesic sphere. -/
def configSet (x : ι → Eu (n + 1)) (hx : IsUnit x) : Finset (GeoSphere n) :=
  univ.image fun i => toGeo (x i) (hx i)

theorem card_configSet (x : ι → Eu (n + 1)) (hx : IsUnit x) (hinj : Function.Injective x) :
    (configSet x hx).card = Fintype.card ι := by
  unfold configSet
  rw [card_image_of_injective _ fun i j h => hinj (by
    have := congrArg (fun y : GeoSphere n => (y.toSphere : Eu (n + 1))) h
    simpa only [toGeo_val] using this), card_univ]

theorem configSet_mem_vietorisRips_iff [Nonempty ι] (x : ι → Eu (n + 1)) (hx : IsUnit x)
    {a : ℝ} (hb : PairBound x a) (ht : AllTight x a) {r : ℝ} (hr : 0 < r) :
    configSet x hx ∈ vietorisRipsComplex (GeoSphere n) r hr ↔ arccos (-a) < r := by
  rw [mem_vietorisRipsComplex_iff, ← strict_clique_iff x hx hb ht r]
  unfold configSet
  constructor
  · rintro ⟨-, h⟩ i j
    have := h _ (mem_image_of_mem _ (mem_univ i)) _ (mem_image_of_mem _ (mem_univ j))
    rwa [dist_toGeo] at this
  · intro h
    refine ⟨image_nonempty.mpr univ_nonempty, ?_⟩
    intro u hu v hv
    obtain ⟨i, -, rfl⟩ := mem_image.mp hu
    obtain ⟨j, -, rfl⟩ := mem_image.mp hv
    rw [dist_toGeo]; exact h i j

theorem configSet_maximal (x : ι → Eu (n + 1)) (hx : IsUnit x) {a : ℝ} (ha0 : -1 ≤ a)
    (hrig : Rigid x a) (y : GeoSphere n) (hy : ∀ u ∈ configSet x hx, dist y u ≤ arccos (-a)) :
    y ∈ configSet x hx := by
  unfold configSet at hy ⊢
  obtain ⟨v, hv, rfl⟩ := exists_toGeo y
  have hcomp : ∀ i, -a ≤ ⟪v, x i⟫ := by
    intro i
    have h := hy _ (mem_image_of_mem _ (mem_univ i))
    rw [dist_toGeo] at h
    by_contra hlt; push Not at hlt
    have hlo : -1 ≤ ⟪v, x i⟫ := by
      have := abs_real_inner_le_norm v (x i)
      rw [hv, hx i, one_mul] at this; linarith [neg_abs_le ⟪v, x i⟫]
    have := arccos_lt_arccos hlo hlt (by linarith)
    linarith
  obtain ⟨i, hi⟩ := hrig v hv hcomp
  subst hi
  exact mem_image_of_mem _ (mem_univ i)

end Config

/-! ## The critical configuration and the odd pyramids -/

/-- The vertex set of `X_*` on `S^n`, `n = k + 1`. -/
def critSet (k : ℕ) : Finset (GeoSphere (k + 1)) := configSet (crit k) (crit_props k).1

theorem card_critSet (k : ℕ) : (critSet k).card = (k + 1) + 4 := by
  rw [critSet, card_configSet _ _ (crit_props k).2.1, card_idx]

/-- **First-plateau endpoint, extremal side.** `X_*` is a simplex of the strict Rips complex
`VR(S^n; r)` exactly when `r > r*_n = arccos(-1/(n-2+√5))`. -/
theorem critSet_mem_vietorisRips_iff (k : ℕ) {r : ℝ} (hr : 0 < r) :
    critSet k ∈ vietorisRipsComplex (GeoSphere (k + 1)) r hr ↔ rStar (k + 1) < r := by
  rw [critSet, rStar_eq]
  exact configSet_mem_vietorisRips_iff _ _ (crit_pairBound k).1 (crit_pairBound k).2 hr

/-- **Lemma `lem:rigid`.** At the closed scale `r*_n`, every point of `S^n` within distance `r*_n`
of all vertices of `X_*` is a vertex of `X_*`. -/
theorem critSet_maximal (k : ℕ) (y : GeoSphere (k + 1))
    (hy : ∀ u ∈ critSet k, dist y u ≤ rStar (k + 1)) : y ∈ critSet k := by
  rw [rStar_eq] at hy
  exact configSet_maximal _ _ (by linarith [alphaStar_pos (n := k + 1) (by omega)])
    (crit_rigid k) y hy

/-- The vertex set of the regular `p`-gonal pyramid on `S²`. -/
def pyramidSet (p : ℕ) (hp3 : 2 < p) : Finset (GeoSphere 2) :=
  configSet (pyramid p) (pyramid_unit hp3)

theorem card_pyramidSet {p : ℕ} (hp3 : 2 < p) : (pyramidSet p hp3).card = p + 1 := by
  rw [pyramidSet, card_configSet _ _ (pyramid_injective hp3), card_pyramid]

theorem pyramidSet_mem_vietorisRips_iff {p : ℕ} (hp : Odd p) (hp3 : 2 < p) {r : ℝ}
    (hr : 0 < r) :
    pyramidSet p hp3 ∈ vietorisRipsComplex (GeoSphere 2) r hr ↔ rP p < r := by
  have : Nonempty (Option (Fin p)) := ⟨none⟩
  exact configSet_mem_vietorisRips_iff _ _ (pyramid_pairBound hp hp3) (pyramid_allTight hp3) hr

theorem pyramidSet_maximal {p : ℕ} (hp : Odd p) (hp3 : 2 < p) (y : GeoSphere 2)
    (hy : ∀ u ∈ pyramidSet p hp3, dist y u ≤ rP p) : y ∈ pyramidSet p hp3 :=
  configSet_maximal _ _ (by linarith [aP_pos hp3]) (pyramid_rigid hp hp3) y hy

/-! ## The cited critical-diameter criterion -/

/-- **Cited input** (Mémoli–Wang, *Critical diameters and Vietoris–Rips filtrations*,
arXiv:2609.33009v2, Cor. 3.19(i) together with Prop. 4.2, strict convention, specialized to the
round sphere `S^n`): if the half-open interval `[r, s)` contains no stationary diameter value,
the inclusion `VR(S^n; r) ↪ VR(S^n; s)` of weak realizations is a homotopy equivalence.
This is a named proposition; it is *not* assumed in any theorem of this file. It is proved as
`mwCriterion` (module `RipsMWGapMain`). -/
def MWCriterion (n : ℕ) : Prop :=
  ∀ (r s : ℝ) (hr : 0 < r) (hrs : r ≤ s), s ≤ π →
    (∀ D, r ≤ D → D < s → ¬ StationaryDiam n D) →
    ∃ e : ContinuousMap.HomotopyEquiv (vietorisRipsComplex (GeoSphere n) r hr).Realization
        (vietorisRipsComplex (GeoSphere n) s (hr.trans_le hrs)).Realization,
      ⇑e.toFun = realizationMap (vietorisRipsComplex_mono _ hr (hr.trans_le hrs) hrs)

end SphericalRips
