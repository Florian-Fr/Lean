import SphericalRips.RipsCircleHom
import TopComb.Rips.CircleIndex
import TopComb.Rips.CircleSample
import TopComb.Rips.Critical.GeoSphere
import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex

/-!
# The moment map on the Vietoris–Rips complexes of the circle

Let `VR(S¹; r)` be the strict Vietoris–Rips complex of the circle with its geodesic metric
(circumference `2π`), `vrc r hr = vietorisRipsComplex (GeoSphere 1) r hr`, with the weak topology
(`AbstractSimplicialComplex.Realization`). This is the complex `VR(S¹; r)` of the manuscript
(`prop:circle`(3)).

* `momentMap l hrl : |VR(S¹; r)| → S^{2l+1}` for `r ≤ 2π(l+1)/(2l+3)`: the normalized affine
  extension of the symmetric trigonometric moment curve `SM_{2l+2}`
  (`TopComb.Rips.circleSymMoment`).
  It is well defined because the convex hull of `SM_{2l+2}` on a set of diameter less than
  `2π(l+1)/(2l+3)` misses the origin (`TopComb.Rips.zero_notMem_convexHull_circleSymMoment`).
* `sampleVR`: the Vietoris–Rips complex (closed, at a scale `r' < π`) of `N` evenly spaced points,
  `N` even (`TopComb.Rips.circleSample`), which is the clique complex `N̄(N, j)` of
  arXiv:1410.4336 for `2πj/N ≤ r' < 2π(j+1)/N`; `sampleJ : |sampleVR| → |VR(S¹; r)|` for `r' < r`.
* `sampleMoment_hmap_ne_zero`: in the odd regime `l/(2l+1) < j/N < (l+1)/(2l+3)` the composite
  `|N̄(N, j)| → |VR(S¹; r)| → S^{2l+1}` is nonzero on `H_{2l+1}(-; ℤ)`. The complex is
  `2l`-connected
  (Theorem 8.2 of arXiv:1410.4336, `TopComb.Rips.connectedBelow_vr_circleSample`), so it receives
  an odd map from `S^{2l+1}`; the composite is an odd self-map of `S^{2l+1}`, nonzero in homology
  by Borsuk's theorem. Since `H_{2l+1}(N̄(N, j); ℤ) ≅ ℤ`, the map is injective there
  (`sampleMoment_injective`).
-/

noncomputable section

open Set Real TopComb TopComb.Rips TopComb.Examples AbstractSimplicialComplex
open PreAbstractSimplicialComplex

namespace SphericalRips.RipsCircle

open scoped Classical

/-- The strict Vietoris–Rips complex `VR(S¹; r)` of the geodesic circle of circumference `2π`. -/
abbrev vrc (r : ℝ) (hr : 0 < r) : AbstractSimplicialComplex (GeoSphere 1) :=
  vietorisRipsComplex (GeoSphere 1) r hr

theorem mem_vrc {r : ℝ} {hr : 0 < r} {σ : Finset (GeoSphere 1)} :
    σ ∈ vrc r hr ↔ σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y < r := Iff.rfl

/-- The moment curve on the geodesic circle. -/
def smG (l : ℕ) (v : GeoSphere 1) : EuclideanSpace ℝ (Fin (2 * l + 1 + 1)) :=
  circleSymMoment l v.toSphere

/-- The affine extension of the moment curve over `|VR(S¹; r)|`. -/
def momentAff (l : ℕ) {r : ℝ} (hr : 0 < r) :
    C((vrc r hr).Realization, EuclideanSpace ℝ (Fin (2 * l + 1 + 1))) :=
  OddMaps.affineExtension (vrc r hr) (smG l)

theorem momentAff_ne_zero (l : ℕ) {r : ℝ} (hr : 0 < r) (hrl : r ≤ 2 * π * (l + 1) / (2 * l + 3))
    (x : (vrc r hr).Realization) : momentAff l hr x ≠ 0 := by
  classical
  intro hx
  have hface := (mem_vrc.1 (support_mem (vrc r hr) x)).2
  apply zero_notMem_convexHull_circleSymMoment l
    (A := GeoSphere.toSphere '' (x.1.support : Set (GeoSphere 1)))
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (hface a ha b hb).trans_le hrl
  have hsum : ∑ v ∈ x.1.support, x.1 v = 1 := Realization.sum_eq_one (vrc r hr) x
  have hx' : ∑ v ∈ x.1.support, x.1 v • smG l v = 0 := hx
  rw [← hx']
  exact (convex_convexHull ℝ _).sum_mem (fun v _ => Realization.nonneg (vrc r hr) x v) hsum
    fun v hv => subset_convexHull ℝ _ ⟨v.toSphere, ⟨v, hv, rfl⟩, rfl⟩

/-- **The moment map** `|VR(S¹; r)| → S^{2l+1}`, for `r ≤ 2π(l+1)/(2l+3)`. -/
def momentMap (l : ℕ) {r : ℝ} (hr : 0 < r) (hrl : r ≤ 2 * π * (l + 1) / (2 * l + 3)) :
    C((vrc r hr).Realization, Sphere (2 * l + 1)) where
  toFun x := ⟨NormedSpace.normalize (momentAff l hr x), by
    rw [mem_sphere_zero_iff_norm]
    exact NormedSpace.norm_normalize_eq_one_iff.2 (momentAff_ne_zero l hr hrl x)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((momentAff l hr).continuous.norm.inv₀
      (fun x => norm_ne_zero_iff.2 (momentAff_ne_zero l hr hrl x))).smul (momentAff l hr).continuous

theorem momentMap_val (l : ℕ) {r : ℝ} (hr : 0 < r) (hrl : r ≤ 2 * π * (l + 1) / (2 * l + 3))
    (x : (vrc r hr).Realization) :
    (momentMap l hr hrl x : EuclideanSpace ℝ (Fin (2 * l + 1 + 1))) =
      NormedSpace.normalize (momentAff l hr x) := rfl

/-! ### Evenly spaced samples -/

/-- The antipodally closed model of `N` evenly spaced points, `N` even. -/
def sampleModel (N : ℕ) (hN : Even N) : Model 1 ↥(circleSample N) :=
  sample (circleSample N) (neg_mem_circleSample hN)

/-- The Vietoris–Rips complex of `N` evenly spaced points at a closed scale `r' < π`. -/
abbrev sampleVR (N : ℕ) (hN : Even N) {r' : ℝ} (hr' : r' < π) (h0' : 0 ≤ r') :
    AbstractSimplicialComplex ↥(circleSample N) :=
  FlagComplex.complex (graph (sampleModel N hN) hr') (refl (sampleModel N hN) hr' h0')

theorem mem_sampleVR {N : ℕ} {hN : Even N} {r' : ℝ} {hr' : r' < π} {h0' : 0 ≤ r'}
    {σ : Finset ↥(circleSample N)} :
    σ ∈ sampleVR N hN hr' h0' ↔ σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, θ x.val y.val ≤ r' := Iff.rfl

/-- The inclusion of the sample complex at scale `r'` into `VR(S¹; r)` for `r' < r`. -/
def sampleIncl (N : ℕ) (hN : Even N) {r' r : ℝ} (hr' : r' < π) (h0' : 0 ≤ r') (hr : 0 < r)
    (hrr : r' < r) :
    SimplicialMap (sampleVR N hN hr' h0').toPreAbstractSimplicialComplex
      (vrc r hr).toPreAbstractSimplicialComplex where
  toFun v := GeoSphere.ofSphere v.val
  map_face' σ hσ := by
    classical
    refine mem_vrc.2 ⟨(mem_sampleVR.1 hσ).1.image _, ?_⟩
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    exact ((mem_sampleVR.1 hσ).2 a ha b hb).trans_lt hrr

/-- The realization `|N̄(N, j)| → |VR(S¹; r)|` of the inclusion of the sample. -/
def sampleJ (N : ℕ) (hN : Even N) {r' r : ℝ} (hr' : r' < π) (h0' : 0 ≤ r') (hr : 0 < r)
    (hrr : r' < r) : C((sampleVR N hN hr' h0').Realization, (vrc r hr).Realization) := by
  classical
  exact (sampleIncl N hN hr' h0' hr hrr).realizationMap

/-- The moment map restricted to the sample complex. -/
def sampleMoment (l : ℕ) (N : ℕ) (hN : Even N) {r' r : ℝ} (hr' : r' < π) (h0' : 0 ≤ r')
    (hr : 0 < r) (hrr : r' < r) (hrl : r ≤ 2 * π * (l + 1) / (2 * l + 3)) :
    C((sampleVR N hN hr' h0').Realization, Sphere (2 * l + 1)) :=
  (momentMap l hr hrl).comp (sampleJ N hN hr' h0' hr hrr)

theorem momentAff_sampleJ (l : ℕ) (N : ℕ) (hN : Even N) {r' r : ℝ} (hr' : r' < π) (h0' : 0 ≤ r')
    (hr : 0 < r) (hrr : r' < r) (y : (sampleVR N hN hr' h0').Realization) :
    momentAff l hr (sampleJ N hN hr' h0' hr hrr y) =
      OddMaps.affineExtension (sampleVR N hN hr' h0') (fun v => circleSymMoment l v.val) y := by
  classical
  simp only [momentAff, OddMaps.affineExtension_apply, sampleJ]
  rw [SimplicialMap.realizationMap_val, Finsupp.sum_mapDomain_index
    (h := fun v t => t • smG l v) (fun _ => zero_smul ℝ _)
    (fun _ _ _ => add_smul _ _ _)]
  rfl

/-- The sample moment map is odd for the antipodal action on the sample complex. -/
theorem sampleMoment_odd (l : ℕ) (N : ℕ) (hN : Even N) {r' r : ℝ} (hr' : r' < π) (h0' : 0 ≤ r')
    (hr : 0 < r) (hrr : r' < r) (hrl : r ≤ 2 * π * (l + 1) / (2 * l + 3))
    (y : (sampleVR N hN hr' h0').Realization) :
    sampleMoment l N hN hr' h0' hr hrr hrl (action (sampleModel N hN) hr' h0' y) =
      -sampleMoment l N hN hr' h0' hr hrr hrl y := by
  apply Subtype.ext
  change NormedSpace.normalize (momentAff l hr (sampleJ N hN hr' h0' hr hrr _)) =
    -NormedSpace.normalize (momentAff l hr (sampleJ N hN hr' h0' hr hrr y))
  rw [momentAff_sampleJ, momentAff_sampleJ, ← NormedSpace.normalize_neg]
  congr 1
  exact OddMaps.affineExtension_odd (refl (sampleModel N hN) hr' h0') _
    (fun v => circleSymMoment_neg l v.val) y

/-- The antipodal action on the sample complex is an involution. -/
theorem action_involutive (N : ℕ) (hN : Even N) {r' : ℝ} (hr' : r' < π) (h0' : 0 ≤ r') :
    Function.Involutive (action (sampleModel N hN) hr' h0') := by
  classical
  intro y
  apply Subtype.ext
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ y.1) = y.1
  rw [← Finsupp.mapDomain_comp]
  have h : ∀ v, (FlagComplex.deck (refl (sampleModel N hN) hr' h0'))
      ((FlagComplex.deck (refl (sampleModel N hN) hr' h0')) v) = v :=
    fun v => (sampleModel N hN).ss v
  rw [show ⇑(FlagComplex.deck (refl (sampleModel N hN) hr' h0')) ∘
    ⇑(FlagComplex.deck (refl (sampleModel N hN) hr' h0')) = id from funext h,
    Finsupp.mapDomain_id]

/-! ### The odd regime -/

/-- In the odd regime the sample complex `N̄(N, j)` is homotopy equivalent to `S^{2l+1}`
(Theorem 8.2 of arXiv:1410.4336, through `TopComb.Rips.vr_circleSample_eq_map`). -/
theorem nonempty_sampleVR_homotopyEquiv {N : ℕ} [NeZero N] (hN : Even N) {j : ℕ} (l : ℕ)
    (hl₁ : l * N < j * (2 * l + 1)) (hl₂ : j * (2 * l + 3) < (l + 1) * N) {r' : ℝ}
    (hr' : r' < π) (h0' : 0 ≤ r') (h₁ : 2 * π * j / N ≤ r') (h₂ : r' < 2 * π * (j + 1) / N) :
    Nonempty (ContinuousMap.HomotopyEquiv (sampleVR N hN hr' h0').Realization
      (Sphere (2 * l + 1))) := by
  classical
  obtain ⟨e⟩ := Nerve.Circular.nonempty_homotopyEquiv_cliqueComplex_odd
    (n := N) (k := j) (by nlinarith) l hl₁ hl₂
  let f : (sampleVR N hN hr' h0').Realization ≃ₜ
      (Nerve.Circular.cliqueComplex N j).Realization :=
    (Nerve.realizationHomeomorph _).trans
      ((Nerve.congrHomeomorph (vr_circleSample_eq_map hN hr' h0' h₁ h₂)).trans
        ((Nerve.relabelHomeomorph _ (circleSampleEquiv N).toEmbedding).symm.trans
          (Nerve.realizationHomeomorph _).symm))
  exact ⟨f.toHomotopyEquiv.trans e⟩

/-- **Nontriviality of the moment map on samples.** In the odd regime the composite
`|N̄(N, j)| → |VR(S¹; r)| → S^{2l+1}` is nonzero on `H_{2l+1}(-; ℤ)`. -/
theorem sampleMoment_hmap_ne_zero (l : ℕ) {N : ℕ} [NeZero N] (hN : Even N) {j : ℕ}
    (hl₁ : l * N < j * (2 * l + 1)) (hl₂ : j * (2 * l + 3) < (l + 1) * N) {r' r : ℝ}
    (hr' : r' < π) (h0' : 0 ≤ r') (h₁ : 2 * π * j / N ≤ r') (h₂ : r' < 2 * π * (j + 1) / N)
    (hr : 0 < r) (hrr : r' < r) (hrl : r ≤ 2 * π * (l + 1) / (2 * l + 3)) :
    hmap (2 * l + 1) (sampleMoment l N hN hr' h0' hr hrr hrl) ≠ 0 := by
  have hconn := connectedBelow_vr_circleSample hN l hl₁ hl₂ hr' h0' h₁ h₂
  obtain ⟨g, hg⟩ := ConnectedCover.coindex (τ := action (sampleModel N hN) hr' h0')
    (action_involutive N hN hr' h0') hconn
  have hodd : ∀ x, ((sampleMoment l N hN hr' h0' hr hrr hrl).comp g) (-x) =
      -((sampleMoment l N hN hr' h0' hr hrr hrl).comp g) x := by
    intro x
    simp only [ContinuousMap.comp_apply]
    rw [hg, sampleMoment_odd]
  intro h0
  apply singularHomologyMap_ne_zero_of_odd (by omega) _ hodd
  ext z
  rw [LinearMap.zero_apply]
  rw [hmap_comp, h0, LinearMap.zero_apply]

/-- `H_{2l+1}(N̄(N, j); ℤ) ≅ ℤ` in the odd regime. -/
theorem nonempty_Hz_sampleVR_top (l : ℕ) {N : ℕ} [NeZero N] (hN : Even N) {j : ℕ}
    (hl₁ : l * N < j * (2 * l + 1)) (hl₂ : j * (2 * l + 3) < (l + 1) * N) {r' : ℝ}
    (hr' : r' < π) (h0' : 0 ≤ r') (h₁ : 2 * π * j / N ≤ r') (h₂ : r' < 2 * π * (j + 1) / N) :
    Nonempty (Hz (2 * l + 1) (sampleVR N hN hr' h0').Realization ≃ₗ[ℤ] ℤ) := by
  obtain ⟨e⟩ := nonempty_sampleVR_homotopyEquiv hN l hl₁ hl₂ hr' h0' h₁ h₂
  obtain ⟨eS⟩ := nonempty_Hz_sphere_top (2 * l)
  exact ⟨(hequiv (2 * l + 1) e).trans eS⟩

/-- **Injectivity of the moment map on samples** in degree `2l + 1`. -/
theorem sampleMoment_injective (l : ℕ) {N : ℕ} [NeZero N] (hN : Even N) {j : ℕ}
    (hl₁ : l * N < j * (2 * l + 1)) (hl₂ : j * (2 * l + 3) < (l + 1) * N) {r' r : ℝ}
    (hr' : r' < π) (h0' : 0 ≤ r') (h₁ : 2 * π * j / N ≤ r') (h₂ : r' < 2 * π * (j + 1) / N)
    (hr : 0 < r) (hrr : r' < r) (hrl : r ≤ 2 * π * (l + 1) / (2 * l + 3)) :
    Function.Injective (hmap (2 * l + 1) (sampleMoment l N hN hr' h0' hr hrr hrl)) := by
  obtain ⟨eK⟩ := nonempty_Hz_sampleVR_top l hN hl₁ hl₂ hr' h0' h₁ h₂
  obtain ⟨eS⟩ := nonempty_Hz_sphere_top (2 * l)
  exact injective_of_ne_zero eK eS _
    (sampleMoment_hmap_ne_zero l hN hl₁ hl₂ hr' h0' h₁ h₂ hr hrr hrl)

/-- Away from degrees `0` and `2l + 1` the sample complex has no homology in the odd regime. -/
theorem subsingleton_Hz_sampleVR (l : ℕ) {N : ℕ} [NeZero N] (hN : Even N) {j : ℕ}
    (hl₁ : l * N < j * (2 * l + 1)) (hl₂ : j * (2 * l + 3) < (l + 1) * N) {r' : ℝ}
    (hr' : r' < π) (h0' : 0 ≤ r') (h₁ : 2 * π * j / N ≤ r') (h₂ : r' < 2 * π * (j + 1) / N)
    {k : ℕ} (hk0 : k ≠ 0) (hk : k ≠ 2 * l + 1) :
    Subsingleton (Hz k (sampleVR N hN hr' h0').Realization) := by
  obtain ⟨e⟩ := nonempty_sampleVR_homotopyEquiv hN l hl₁ hl₂ hr' h0' h₁ h₂
  have := subsingleton_Hz_sphere (m := 2 * l + 1) hk0 hk
  exact (hequiv k e).toEquiv.subsingleton

/-- The sample complex is path-connected in the odd regime. -/
theorem pathConnected_sampleVR (l : ℕ) {N : ℕ} [NeZero N] (hN : Even N) {j : ℕ}
    (hl₁ : l * N < j * (2 * l + 1)) (hl₂ : j * (2 * l + 3) < (l + 1) * N) {r' : ℝ}
    (hr' : r' < π) (h0' : 0 ≤ r') (h₁ : 2 * π * j / N ≤ r') (h₂ : r' < 2 * π * (j + 1) / N) :
    PathConnectedSpace (sampleVR N hN hr' h0').Realization :=
  (connectedBelow_vr_circleSample hN l hl₁ hl₂ hr' h0' h₁ h₂).1

end SphericalRips.RipsCircle
