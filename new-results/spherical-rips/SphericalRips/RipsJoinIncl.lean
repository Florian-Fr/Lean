import SphericalRips.RipsJoinCore

/-!
# `i ∘ Φ ∘ Γ ≃ i` in the larger thickening

For `μ ∈ VR^m_<(S^m; b)` the homotopy runs along two straight lines of laws in `VR^m_<(S^m; c)`:
from `μ` to `μ₁ = (1 - κ) μ + κ μ⁺`, where `μ⁺` is the reweighting of `μ` to the open hemisphere of
its mean and `κ = 1` once `‖mean μ‖ ≥ δ/2`, and from `μ₁` to `Φ(Γ μ)`. Every pair of support points
of the laws on these segments has distance less than `c`: support points of `μ` are within `b`,
vertices of the recovered simplex within `b + η ≤ c` of them, and points of `μ⁺` within `π/2 < ζ`
of the mean direction, which is within `ζ` of the vertices that `Φ` uses together with it.
-/

noncomputable section

open Set Topology Filter Metric Real unitInterval TopComb TopComb.CriticalSphere
open TopComb.AlexandrovSpaces TopComb.Rips.Plateau ContinuousMap TopComb.Discontinuity TopComb.Rips
open scoped RealInnerProductSpace

namespace SphericalRips.JoinPlateau

variable {m : ℕ}

attribute [local irreducible] simplexSide joinLaw sphereMean

open Classical in
/-- The reweighting to the open hemisphere of the mean (the law itself if the mean vanishes). -/
def plusFun (μ : FiniteProbability (Sph m)) : FiniteProbability (Sph m) :=
  if h : sphereMean μ ≠ 0 then hemisphereReweight μ h else μ

theorem plusFun_of_ne {μ : FiniteProbability (Sph m)} (h : sphereMean μ ≠ 0) :
    plusFun μ = hemisphereReweight μ h := by
  classical
  simp [plusFun, h]

theorem support_plusFun (μ : FiniteProbability (Sph m)) :
    ∀ x ∈ (plusFun μ).weights.support, x ∈ μ.weights.support := by
  classical
  intro x hx
  unfold plusFun at hx
  split_ifs at hx with h
  · exact hemisphereReweight_support_subset μ h hx
  · exact hx

/-- The weight `κ = min(max(4‖mean‖/δ - 1, 0), 1)`. -/
def kap (δ : ℝ) (μ : FiniteProbability (Sph m)) : I :=
  projIcc 0 1 zero_le_one (4 * δ⁻¹ * ‖sphereMean μ‖ - 1)

/-- The first segment ends at `μ₁`. -/
def firstFun (δ : ℝ) (μ : FiniteProbability (Sph m)) : FiniteProbability (Sph m) :=
  FiniteProbability.mix (kap δ μ) μ (plusFun μ)

theorem support_firstFun (δ : ℝ) (μ : FiniteProbability (Sph m)) :
    ∀ x ∈ (firstFun δ μ).weights.support, x ∈ μ.weights.support := fun x hx =>
  (mem_support_mix hx).elim id (support_plusFun μ x)

theorem firstFun_of_ge {δ : ℝ} (hδ : 0 < δ) {μ : FiniteProbability (Sph m)}
    (h : δ / 2 ≤ ‖sphereMean μ‖) (hne : sphereMean μ ≠ 0) :
    firstFun δ μ = hemisphereReweight μ hne := by
  have hk : kap δ μ = 1 := by
    have h1 : 1 / 2 ≤ δ⁻¹ * ‖sphereMean μ‖ := by
      rw [← div_eq_inv_mul, le_div_iff₀ hδ]; linarith
    refine projIcc_of_right_le _ ?_
    rw [mul_assoc]; linarith
  rw [firstFun, hk, FiniteProbability.mix_one, plusFun_of_ne hne]

theorem continuous_firstFun {δ : ℝ} (hδ : 0 < δ) : Continuous (firstFun (m := m) δ) := by
  refine continuous_iff_continuousAt.2 fun μ => ?_
  have hk : Continuous (kap (m := m) δ) :=
    continuous_projIcc.comp ((continuous_const.mul continuous_sphereMean.norm).sub
      continuous_const)
  by_cases h : sphereMean μ = 0
  · have hev : ∀ᶠ ν in 𝓝 μ, ‖sphereMean ν‖ < δ / 4 :=
      (continuous_sphereMean.norm.continuousAt).eventually
        (gt_mem_nhds (by simp only [h, norm_zero]; positivity))
    refine continuous_id.continuousAt.congr ?_
    filter_upwards [hev] with ν hν
    have hk0 : kap δ ν = 0 := by
      refine projIcc_of_le_left _ ?_
      have h1 : δ⁻¹ * ‖sphereMean ν‖ < 1 / 4 := by
        rw [← div_eq_inv_mul, div_lt_iff₀ hδ]; linarith
      rw [mul_assoc]; linarith
    rw [id, firstFun, hk0, FiniteProbability.mix_zero]
  · have hopen : IsOpen {ν : FiniteProbability (Sph m) | sphereMean ν ≠ 0} :=
      isOpen_ne_fun continuous_sphereMean continuous_const
    have hp : ContinuousAt (plusFun (m := m)) μ := by
      have hc : ContinuousOn (plusFun (m := m)) {ν | sphereMean ν ≠ 0} := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : {ν : FiniteProbability (Sph m) | sphereMean ν ≠ 0}.domRestrict plusFun =
            fun ν => hemisphereReweight ν.1 ν.2 := funext fun ν => plusFun_of_ne ν.2
        rw [this]
        exact continuous_hemisphereReweight
      exact hc.continuousAt (hopen.mem_nhds h)
    have h' := FiniteProbability.continuous_mix.continuousAt.comp
      (hk.continuousAt.prodMk (continuousAt_id.prodMk hp))
    simp only [Function.comp_def] at h'
    exact h'

variable {R : FiniteProbability (Sph m) → SimplexSpace m} {ε η δ b c : ℝ}

/-- The first segment as a map into `VR^m_<(S^m; c)`. -/
def firstMap (hδ : 0 < δ) (hb : 0 < b) (hc : 0 < c) (hbc : b ≤ c) :
    C(AThick m hb, AThick m hc) :=
  ⟨fun μ => ⟨firstFun δ μ.1, mem_vrLt.2 ⟨FiniteProbability.support_nonempty _, fun x hx y hy =>
    ((mem_vrLt.1 μ.2).2 x (support_firstFun δ _ x hx) y (support_firstFun δ _ y hy)).trans_le hbc⟩⟩,
    ((continuous_firstFun hδ).comp continuous_subtype_val).subtype_mk _⟩

theorem incl_homotopic_first (hδ : 0 < δ) (hb : 0 < b) (hc : 0 < c) (hbc : b ≤ c) :
    (athickIncl (m := m) hb hc hbc).Homotopic (firstMap hδ hb hc hbc) := by
  refine homotopic_of_dist_lt _ _ fun μ x hx y hy => ?_
  have hs : ∀ z, (z ∈ (athickIncl hb hc hbc μ).1.weights.support ∨
      z ∈ (firstMap hδ hb hc hbc μ).1.weights.support) → z ∈ μ.1.weights.support :=
    fun z hz => hz.elim id (support_firstFun δ _ z)
  exact ((mem_vrLt.1 μ.2).2 x (hs x hx) y (hs y hy)).trans_le hbc

/-- The mean direction of a law with nonzero mean. -/
theorem jl_of_gamma {δ : ℝ} (hδ : 0 < δ) (μ : FiniteProbability (Sph m))
    (hne : sphereMean μ ≠ 0) :
    gammaFun R δ μ = QuotientJoin.mk (AngSphere.normalize _ hne, R μ,
      projIcc 0 1 zero_le_one (δ⁻¹ * ‖sphereMean μ‖)) := by
  have hv : δ⁻¹ • sphereMean μ ≠ 0 := smul_ne_zero (inv_ne_zero hδ.ne') hne
  rw [gammaFun, QuotientJoin.radial_of_ne_zero _ hv,
    normalize_eq_of_eq_smul hv hne (inv_pos.2 hδ) rfl, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hδ.le)]

variable (hR : GoodRecovery m R ε η) (hδ : 0 < δ) (hδε : 2 * δ ≤ ε) (hb : 0 < b)
  (hbε : b ≤ simplexAngle m + ε) (hζb : simplexAngle m < b) (hc : 0 < c) (hbc : b ≤ c)
  (hbη : b + η ≤ c)

include hR hbε hbη in
/-- A support point of `μ` and a vertex of the recovered simplex are at distance less than `c`. -/
theorem dist_lt_of_vertex (μ : AThick m hb) (hs : ‖sphereMean μ.1‖ ≤ ε) {x a : Sph m}
    (hx : x ∈ μ.1.weights.support) (ha : a ∈ (R μ.1).1.1.weights.support) : dist x a < c := by
  have hd : DiamLE μ.1 (simplexAngle m + ε) := fun x hx y hy =>
    ((mem_vrLt.1 μ.2).2 x hx y hy).le.trans hbε
  obtain ⟨z, hz, hza⟩ := hR.near μ.1 hd hs a ha
  have := (mem_vrLt.1 μ.2).2 x hx z hz
  linarith [dist_triangle x z a]

include hR hδ hδε hbε hζb hbη in
/-- **The second segment.** -/
theorem first_homotopic_phi_gamma :
    (firstMap (m := m) hδ hb hc hbc).Homotopic
      ((athickIncl hb hc hbc).comp ((phiMap hb hζb).comp (gammaMap hR hδ hδε hb hbε))) := by
  refine homotopic_of_dist_lt _ _ fun μ => ?_
  have hζc : simplexAngle m < c := hζb.trans_le hbc
  have hπ : π / 2 < c := (pi_div_two_lt_simplexAngle m).trans hζc
  have hdμ : ∀ x ∈ μ.1.weights.support, ∀ y ∈ μ.1.weights.support, dist x y < c :=
    fun x hx y hy => ((mem_vrLt.1 μ.2).2 x hx y hy).trans_le hbc
  set s := ‖sphereMean μ.1‖ with hsdef
  have hν : ((athickIncl hb hc hbc).comp ((phiMap hb hζb).comp (gammaMap hR hδ hδε hb hbε)) μ).1 =
      (phiMap hb hζb (gammaFun R δ μ.1)).1 := rfl
  rw [hν]
  rcases lt_or_ge s (δ / 2) with hsm | hsm
  · -- small mean: the law of `Φ ∘ Γ` lives on the recovered simplex
    have hsε : s ≤ ε := by linarith
    have hsupp : ∀ z ∈ (phiMap hb hζb (gammaFun R δ μ.1)).1.weights.support,
        z ∈ (R μ.1).1.1.weights.support := by
      by_cases h0 : sphereMean μ.1 = 0
      · rw [gammaFun, h0, smul_zero, QuotientJoin.radial_zero _ (basePt m), phiMap_mk, jl_zero]
        exact fun z hz => hz
      · rw [jl_of_gamma hδ μ.1 h0, phiMap_mk]
        refine support_jl_of_le ?_
        change ((projIcc 0 1 zero_le_one (δ⁻¹ * s) : I) : ℝ) ≤ 1 / 2
        rw [coe_projIcc]
        have : δ⁻¹ * s ≤ 1 / 2 := by rw [← div_eq_inv_mul, div_le_iff₀ hδ]; linarith
        exact max_le (by norm_num) (min_le_of_right_le this)
    have key : ∀ z, (z ∈ (firstMap hδ hb hc hbc μ).1.weights.support ∨
        z ∈ (phiMap hb hζb (gammaFun R δ μ.1)).1.weights.support) →
        z ∈ μ.1.weights.support ∨ z ∈ (R μ.1).1.1.weights.support := fun z hz =>
      hz.imp (support_firstFun δ _ z) (hsupp z)
    intro x hx y hy
    rcases key x hx with hx | hx <;> rcases key y hy with hy | hy
    · exact hdμ x hx y hy
    · exact dist_lt_of_vertex hR hb hbε hbη μ hsε hx hy
    · rw [dist_comm]; exact dist_lt_of_vertex hR hb hbε hbη μ hsε hy hx
    · exact (dist_le_of_simplex _ hx hy).trans_lt hζc
  · -- large mean: hemisphere points, the mean direction, and vertices near it
    have hne : sphereMean μ.1 ≠ 0 := by
      intro h; rw [hsdef, h, norm_zero] at hsm; linarith
    set y₀ := AngSphere.normalize _ hne
    have hfirst := firstFun_of_ge hδ hsm hne
    have hsupp : ∀ z ∈ (phiMap hb hζb (gammaFun R δ μ.1)).1.weights.support,
        z = y₀ ∨ (s < δ ∧ z ∈ (R μ.1).1.1.weights.support ∧ dist z y₀ ≤ simplexAngle m) := by
      rw [jl_of_gamma hδ μ.1 hne, phiMap_mk]
      intro z hz
      set t : I := projIcc 0 1 zero_le_one (δ⁻¹ * s)
      have ht : 1 / 2 ≤ (t : ℝ) := by
        rw [coe_projIcc]
        have : 1 / 2 ≤ δ⁻¹ * s := by rw [← div_eq_inv_mul, le_div_iff₀ hδ]; linarith
        exact le_max_of_le_right (le_min (by norm_num) this)
      rcases lt_or_ge s δ with hsδ | hsδ
      · rcases support_jl_of_ge ht z hz with h | h
        · exact .inr ⟨hsδ, support_simplexSide_subset _ _ _ h,
            (dist_le_of_mem_simplexSide _ _ _ h).trans_eq (regularSimplexAngle_eq m)⟩
        · exact .inl h
      · have ht1 : t = 1 := projIcc_of_right_le _ (by
          rw [← div_eq_inv_mul, le_div_iff₀ hδ, one_mul]; exact hsδ)
        change z ∈ (jl (y₀, R μ.1, t)).weights.support at hz
        rw [ht1, jl_one, FiniteProbability.support_dirac, Finset.mem_singleton] at hz
        exact .inl hz
    have hplus : ∀ z ∈ (firstMap hδ hb hc hbc μ).1.weights.support,
        z ∈ μ.1.weights.support ∧ dist z y₀ < π / 2 := by
      intro z hz
      change z ∈ (firstFun δ μ.1).weights.support at hz
      rw [hfirst] at hz
      refine ⟨hemisphereReweight_support_subset _ _ hz, ?_⟩
      rw [dist_comm]
      exact dist_lt_of_inner_pos (inner_pos_of_mem_hemisphereReweight hz)
    -- classify the points
    have key : ∀ z, (z ∈ (firstMap hδ hb hc hbc μ).1.weights.support ∨
        z ∈ (phiMap hb hζb (gammaFun R δ μ.1)).1.weights.support) →
        (z ∈ μ.1.weights.support ∧ dist z y₀ < π / 2) ∨ z = y₀ ∨
          (s < δ ∧ z ∈ (R μ.1).1.1.weights.support ∧ dist z y₀ ≤ simplexAngle m) :=
      fun z hz => hz.elim (fun h => .inl (hplus z h)) fun h => .inr (hsupp z h)
    have hε : s < δ → s ≤ ε := fun h => by linarith
    intro x hx y hy
    rcases key x hx with ⟨hx1, hx2⟩ | rfl | ⟨hxs, hx1, hx2⟩ <;>
      rcases key y hy with ⟨hy1, hy2⟩ | rfl | ⟨hys, hy1, hy2⟩
    · exact hdμ x hx1 y hy1
    · exact hx2.trans hπ
    · exact dist_lt_of_vertex hR hb hbε hbη μ (hε hys) hx1 hy1
    · rw [dist_comm]; exact hy2.trans hπ
    · rw [dist_self]; exact hc
    · rw [dist_comm]; exact hy2.trans_lt hζc
    · rw [dist_comm]; exact dist_lt_of_vertex hR hb hbε hbη μ (hε hxs) hy1 hx1
    · exact hx2.trans_lt hζc
    · exact (dist_le_of_simplex _ hx1 hy1).trans_lt hζc

include hR hδ hδε hbε hζb hbη in
/-- **`i ∘ Φ ∘ Γ ≃ i`** in `VR^m_<(S^m; c)`. -/
theorem incl_comp_homotopic :
    ((athickIncl (m := m) hb hc hbc).comp ((phiMap hb hζb).comp
      (gammaMap hR hδ hδε hb hbε))).Homotopic (athickIncl hb hc hbc) :=
  ((incl_homotopic_first hδ hb hc hbc).trans
    (first_homotopic_phi_gamma hR hδ hδε hb hbε hζb hc hbc hbη)).symm

end SphericalRips.JoinPlateau
