module

public import UnitSphereFib.Unlinked
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import PaperLib.Analysis.BrouwerDegree.Sphere
public import TopComb.Obstruction.DegreeCalculus

@[expose] public section

/-!
# Interlaced unit spheres are linked

Let `S₁`, `S₂` be disjoint interlaced unit `n`-spheres in `ℝ^d`, `d ≤ 2n + 1` (so `d = 2n + 1`).
Write `x − c₂ = a + b` with `a ∈ W₂`, `b ∈ W₂ᗮ`, and let
`Ψ(x) = (‖a‖² − 1, b) ∈ ℝ × W₂ᗮ ≅ ℝ^{n+1}`; it vanishes exactly on `S₂`. For a parametrization
`e` of `S₁`, the map `G(y) = Ψ(c₁ + e y)` on the closed unit ball of `ℝ^{n+1}` vanishes exactly
at the point `y₀` with `c₁ + e y₀` the point of `S₂` inside `S₁`, and its derivative there is
injective: a vector of `W₁ ∩ W₂` (a line, spanned by the chord `q − p` of `S₂`) orthogonal to
`a₀ = p − c₂` is `0`, because `⟪a₀, q − p⟫ = −‖q − p‖² / 2`. So `G` is a local homeomorphism at
its single zero, its Brouwer degree on the ball is odd (`TopComb.odd_brouwerDegree_iff`), and
by the radial formula the sphere degree of `G / ‖G‖` restricted to the unit sphere is odd. A
null-homotopy of `S₁` in `ℝ^d ∖ S₂` would make this degree `0`.

* `UnitSphere.odd_sphereDegree_of_isInterlaced`: the sphere degree of `G / ‖G‖` is odd, for
  `Ψ = T ∘ (‖a‖² − 1, b)` with any injective linear map `T : ℝ × W₂ᗮ → ℝ^{n+1}`.
* `UnitSphere.not_nullhomotopicIn_of_isInterlaced`: no parametrization of `S₁` is
  null-homotopic in `ℝ^d ∖ S₂`.
-/

noncomputable section

open Set Module Metric TauCeti

namespace UnitSphereFib

variable {d n : ℕ}

/-- In a subspace of dimension at most `1` containing `v ≠ 0`, every vector is a multiple of
`v`. -/
theorem exists_eq_smul_of_finrank_le_one {V : Submodule ℝ (Euc d)} (hV : finrank ℝ V ≤ 1)
    {v w : Euc d} (hv : v ∈ V) (hv0 : v ≠ 0) (hw : w ∈ V) : ∃ c : ℝ, w = c • v := by
  obtain ⟨z, hz⟩ := finrank_le_one_iff.1 hV
  obtain ⟨a, ha⟩ := hz ⟨v, hv⟩
  obtain ⟨b, hb⟩ := hz ⟨w, hw⟩
  have hv' : v = a • (z : Euc d) := by
    have := congrArg Subtype.val ha; simpa using this.symm
  have hw' : w = b • (z : Euc d) := by
    have := congrArg Subtype.val hb; simpa using this.symm
  have ha0 : a ≠ 0 := by rintro rfl; exact hv0 (by simp [hv'])
  exact ⟨b / a, by rw [hw', hv', smul_smul, div_mul_cancel₀ _ ha0]⟩

/-- If `f` is null-homotopic in `ℝ^d ∖ A` and `Ψ : ℝ^d → E` vanishes only on `A`, then
`x ↦ Ψ(f x) / ‖Ψ(f x)‖` is null-homotopic as a map to the unit sphere of `E`. -/
theorem nullhomotopic_normalize_of_nullhomotopicIn {X E : Type*} [TopologicalSpace X]
    [Nonempty X] [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set (Euc d)} {Ψ : Euc d → E}
    (hΨ : Continuous Ψ) (hΨA : ∀ x, x ∉ A → Ψ x ≠ 0) {f : C(X, Euc d)}
    (hf : NullhomotopicIn f A) (g : C(X, sphere (0 : E) 1))
    (hg : ∀ x, (g x : E) = ‖Ψ (f x)‖⁻¹ • Ψ (f x)) : g.Nullhomotopic := by
  obtain ⟨H, h0, ⟨c, h1⟩, hA⟩ := hf
  have hne : ∀ p, Ψ (H p) ≠ 0 := fun p => hΨA _ (hA p.1 p.2)
  have hsph : ∀ p, ‖Ψ (H p)‖⁻¹ • Ψ (H p) ∈ sphere (0 : E) 1 := fun p => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne p))]
  let K : C(unitInterval × X, sphere (0 : E) 1) :=
    ⟨fun p => ⟨_, hsph p⟩, by
      have hc : Continuous fun p => Ψ (H p) := hΨ.comp H.continuous
      exact ((hc.norm.inv₀ fun p => norm_ne_zero_iff.2 (hne p)).smul hc).subtype_mk _⟩
  obtain ⟨x0⟩ := ‹Nonempty X›
  refine ⟨K (1, x0), ⟨⟨K, fun x => ?_, fun x => ?_⟩⟩⟩
  · apply Subtype.ext
    change ‖Ψ (H (0, x))‖⁻¹ • Ψ (H (0, x)) = _
    rw [h0, hg]
  · apply Subtype.ext
    change ‖Ψ (H (1, x))‖⁻¹ • Ψ (H (1, x)) = ‖Ψ (H (1, x0))‖⁻¹ • Ψ (H (1, x0))
    rw [h1, h1]

namespace UnitSphere

/-- The map `x ↦ (‖a‖² − 1, b)`, `x − c = a + b` with `a ∈ W` and `b ∈ Wᗮ`, which vanishes exactly
on the unit sphere `S`. -/
def normalMap (S : UnitSphere d n) (x : Euc d) : ℝ × S.planeᗮ :=
  (‖S.plane.starProjection (x - S.center)‖ ^ 2 - 1,
    S.planeᗮ.orthogonalProjectionOnto (x - S.center))

theorem continuous_normalMap (S : UnitSphere d n) : Continuous S.normalMap := by
  unfold normalMap; fun_prop

theorem normalMap_eq_zero_iff (S : UnitSphere d n) {x : Euc d} :
    S.normalMap x = 0 ↔ x ∈ S.carrier := by
  simp only [normalMap, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal, sub_eq_zero,
    mem_carrier]
  constructor
  · rintro ⟨h1, h2⟩
    rw [Submodule.starProjection_eq_self_iff.2 h2] at h1
    exact ⟨h2, (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1⟩
  · rintro ⟨h2, h1⟩
    rw [Submodule.starProjection_eq_self_iff.2 h2, h1, one_pow]
    exact ⟨rfl, h2⟩

/-- The derivative of `normalMap` at `x`. -/
def normalMapDeriv (S : UnitSphere d n) (x : Euc d) : Euc d →L[ℝ] ℝ × S.planeᗮ :=
  ((2 • innerSL ℝ (S.plane.starProjection (x - S.center))).comp S.plane.starProjection).prod
    S.planeᗮ.orthogonalProjectionOnto

theorem hasStrictFDerivAt_normalMap (S : UnitSphere d n) (x : Euc d) :
    HasStrictFDerivAt S.normalMap (S.normalMapDeriv x) x := by
  have hsub : HasStrictFDerivAt (fun y : Euc d => y - S.center) (ContinuousLinearMap.id ℝ _) x :=
    (hasStrictFDerivAt_id x).sub_const _
  have h1 := (S.plane.starProjection.hasStrictFDerivAt.comp x hsub)
  have h2 := ((hasStrictFDerivAt_norm_sq _).comp x h1).sub_const 1
  have h3 := S.planeᗮ.orthogonalProjectionOnto.hasStrictFDerivAt.comp x hsub
  exact (h2.prodMk h3).congr_fderiv (by ext <;> simp [normalMapDeriv])

variable {S₁ S₂ : UnitSphere d n}

/-- For disjoint interlaced unit spheres with `p` the point of `S₂` inside `S₁`, a vector of
`W₁ ∩ W₂` orthogonal to `p − c₂` vanishes. -/
theorem eq_zero_of_mem_inf_of_inner_eq_zero (hdisj : Disjoint S₁.carrier S₂.carrier)
    {p q : Euc d} (hp : p ∈ S₂.carrier) (hp₁ : p ∈ S₁.affinePlane)
    (hpin : ‖p - S₁.center‖ < 1) (hq : q ∈ S₂.carrier) (hq₁ : q ∈ S₁.affinePlane)
    (hqout : 1 < ‖q - S₁.center‖) {w : Euc d} (hw : w ∈ S₁.plane ⊓ S₂.plane)
    (hw0 : inner ℝ (p - S₂.center) w = 0) : w = 0 := by
  have hV := finrank_inf_le_one hdisj hp hp₁ hpin hq hq₁ hqout
  have hqp := sub_mem_inf_of_mem hp hp₁ hq hq₁
  have hqp0 : q - p ≠ 0 := by
    intro h0
    rw [sub_eq_zero.1 h0] at hqout
    exact absurd (hpin.trans hqout) (lt_irrefl _)
  obtain ⟨c, rfl⟩ := exists_eq_smul_of_finrank_le_one hV hqp hqp0 hw
  have hinner : 2 * inner ℝ (p - S₂.center) (q - p) = -‖q - p‖ ^ 2 := by
    have h := norm_add_sq_real (p - S₂.center) (q - p)
    rw [show p - S₂.center + (q - p) = q - S₂.center by abel, hq.2, hp.2] at h
    linarith
  rw [real_inner_smul_right] at hw0
  have hne : inner ℝ (p - S₂.center) (q - p) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hinner
    have : ‖q - p‖ ^ 2 = 0 := by linarith
    exact hqp0 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
  rw [(mul_eq_zero.1 hw0).resolve_right hne, zero_smul]

/-- **The degree of an interlaced pair.** Let `S₁`, `S₂` be disjoint interlaced unit spheres,
`e` a parametrization of `S₁` and `T : ℝ × W₂ᗮ → ℝ^{n+1}` an injective linear map. Then the map
`y ↦ Ψ(c₁ + e y) / ‖Ψ(c₁ + e y)‖`, `Ψ = T ∘ normalMap S₂`, of the unit sphere of `ℝ^{n+1}` to
itself has odd degree. -/
theorem odd_sphereDegree_of_isInterlaced (hdisj : Disjoint S₁.carrier S₂.carrier)
    (hI : IsInterlaced S₁ S₂) {e : Euc (n + 1) →ₗᵢ[ℝ] Euc d} (he : S₁.IsParam e)
    (T₀ : (ℝ × S₂.planeᗮ) →L[ℝ] Euc (n + 1)) (hT₀ : Function.Injective T₀)
    (φ₀ : C(sphere (0 : Euc (n + 1)) 1, sphere (0 : Euc (n + 1)) 1))
    (hφ₀ : ∀ y, (φ₀ y : Euc (n + 1)) =
      ‖T₀ (S₂.normalMap (S₁.param e y))‖⁻¹ • T₀ (S₂.normalMap (S₁.param e y))) :
    Odd φ₀.sphereDegree := by
  have hd' : 2 * n + 1 ≤ d := two_mul_add_one_le_of_isInterlaced hdisj hI
  obtain ⟨⟨p, ⟨hp, hp₁, hpin⟩, hpu⟩, ⟨q, ⟨hq, hq₁, hqout⟩, -⟩⟩ := hI
  -- the target `ℝ × W₂ᗮ ≅ ℝ^{n+1}`
  have hfin : finrank ℝ (ℝ × S₂.planeᗮ) = finrank ℝ (Euc (n + 1)) := by
    have h := S₂.plane.finrank_add_finrank_orthogonal
    have hle := LinearMap.finrank_le_finrank_of_injective (f := T₀.toLinearMap) hT₀
    rw [S₂.finrank_plane, finrank_euclideanSpace_fin] at h
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin] at hle ⊢
    omega
  have hsurj : Function.Surjective T₀ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hT₀
  set T : (ℝ × S₂.planeᗮ) ≃L[ℝ] Euc (n + 1) :=
    (LinearEquiv.ofBijective T₀.toLinearMap ⟨hT₀, hsurj⟩).toContinuousLinearEquiv
  set Ψ : Euc d → Euc (n + 1) := fun x => T (S₂.normalMap x) with hΨdef
  have hΨ : Continuous Ψ := T.continuous.comp S₂.continuous_normalMap
  have hΨ0 : ∀ x, Ψ x = 0 ↔ x ∈ S₂.carrier := fun x => by
    rw [hΨdef, T.map_eq_zero_iff, normalMap_eq_zero_iff]
  set G : Euc (n + 1) → Euc (n + 1) := fun y => Ψ (S₁.center + e y) with hGdef
  have hG : Continuous G := hΨ.comp (continuous_const.add e.continuous)
  have hP : ∀ y, S₁.center + e y ∈ S₁.affinePlane := fun y => by
    rw [mem_affinePlane, add_sub_cancel_left]; exact he.mem_plane y
  -- the single zero of `G` in the ball
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, e y₀ = p - S₁.center := by
    have : p - S₁.center ∈ LinearMap.range e.toLinearMap := by rw [he]; exact hp₁
    exact this
  have hpy₀ : S₁.center + e y₀ = p := by rw [hy₀]; abel
  have hzero : {y ∈ ball (0 : Euc (n + 1)) 1 | G y = 0} = {y₀} := by
    ext y
    simp only [mem_ofPred_eq, mem_singleton_iff, mem_ball_zero_iff]
    constructor
    · rintro ⟨hy, hGy⟩
      have h1 := (hΨ0 _).1 hGy
      have h2 := hpu _ ⟨h1, hP y, by rw [add_sub_cancel_left, e.norm_map]; exact hy⟩
      exact e.injective (by rw [hy₀, ← h2]; abel)
    · rintro rfl
      refine ⟨by rw [← e.norm_map, hy₀]; exact hpin, ?_⟩
      exact (hΨ0 _).2 (by rw [hpy₀]; exact hp)
  -- the derivative at `y₀` is injective
  set D : Euc (n + 1) →L[ℝ] Euc (n + 1) :=
    (T : (ℝ × S₂.planeᗮ) →L[ℝ] Euc (n + 1)).comp
      ((S₂.normalMapDeriv p).comp e.toContinuousLinearMap) with hDdef
  have hD : HasStrictFDerivAt G D y₀ := by
    have h1 : HasStrictFDerivAt (fun y => S₁.center + e y) e.toContinuousLinearMap y₀ :=
      e.toContinuousLinearMap.hasStrictFDerivAt.const_add _
    have h2 : HasStrictFDerivAt S₂.normalMap (S₂.normalMapDeriv p) (S₁.center + e y₀) := by
      rw [hpy₀]; exact S₂.hasStrictFDerivAt_normalMap p
    exact T.hasStrictFDerivAt.comp y₀ (h2.comp y₀ h1)
  have hDinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun h hDh => ?_
    have h0 : S₂.normalMapDeriv p (e h) = 0 := by
      have : T (S₂.normalMapDeriv p (e h)) = 0 := hDh
      rwa [T.map_eq_zero_iff] at this
    simp only [normalMapDeriv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
      Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal] at h0
    obtain ⟨h01, h02⟩ := h0
    rw [Submodule.starProjection_eq_self_iff.2 h02,
      Submodule.starProjection_eq_self_iff.2 hp.1] at h01
    have hinner : inner ℝ (p - S₂.center) (e h) = 0 := by
      simpa [innerSL_apply_apply, inner_sub_left] using h01
    have := eq_zero_of_mem_inf_of_inner_eq_zero hdisj hp hp₁ hpin hq hq₁ hqout
      ⟨he.mem_plane h, h02⟩ hinner
    exact e.injective (by rw [this, map_zero])
  set De : Euc (n + 1) ≃L[ℝ] Euc (n + 1) :=
    (LinearEquiv.ofInjectiveEndo D.toLinearMap hDinj).toContinuousLinearEquiv
  have hDe : HasStrictFDerivAt G (De : Euc (n + 1) →L[ℝ] Euc (n + 1)) y₀ := hD
  have hloc : IsLocalHomeomorphOn G {y ∈ ball (0 : Euc (n + 1)) 1 | G y = 0} := by
    rw [hzero]
    rintro y rfl
    exact ⟨hDe.toOpenPartialHomeomorph G, hDe.mem_toOpenPartialHomeomorph_source,
      hDe.toOpenPartialHomeomorph_coe.symm⟩
  have hodd : Odd (brouwerDegree G (ball 0 1) 0) := by
    rw [TopComb.odd_brouwerDegree_iff isOpen_ball hG.continuousOn
      (by rw [hzero]; exact finite_singleton _) hloc, hzero, ncard_singleton]
    exact odd_one
  -- the ball formula
  have hGne : ∀ y ∈ sphere (0 : Euc (n + 1)) 1, G y ≠ 0 := by
    intro y hy hGy
    have h1 := (hΨ0 _).1 hGy
    refine Set.disjoint_left.1 hdisj ⟨?_, ?_⟩ h1
    · rw [add_sub_cancel_left]; exact he.mem_plane y
    · rw [add_sub_cancel_left, e.norm_map]; simpa using hy
  set φ : Euc (n + 1) → Euc (n + 1) := fun y => ‖G y‖⁻¹ • G y with hφdef
  have hφc : ContinuousOn φ (sphere 0 1) :=
    (hG.norm.continuousOn.inv₀ fun y hy => norm_ne_zero_iff.2 (hGne y hy)).smul
      hG.continuousOn
  have hφm : MapsTo φ (sphere 0 1) (sphere 0 1) := by
    intro y hy
    rw [mem_sphere_zero_iff_norm, hφdef, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hGne y hy))]
  have hball := BrouwerDegree.brouwerDegree_ball_eq_sphereDegree_of_norm_normalized_sub_lt
    one_pos hG.continuousOn (by simpa using hGne) hφc hφm (fun y hy => by
      have hy1 : ‖y‖ = 1 := by simpa using hy
      simp [hy1, hφdef])
  have hφeq : BrouwerDegree.sphereMapOfMapsTo φ hφc hφm = φ₀ := by
    ext y
    rw [BrouwerDegree.coe_sphereMapOfMapsTo_apply, hφ₀]
    rfl
  rwa [hball, hφeq] at hodd

/-- **Lemma 2.1, linked direction.** If `S₁`, `S₂` are disjoint interlaced unit `n`-spheres in
`ℝ^d`, `d ≤ 2n + 1`, then no parametrization of `S₁` is null-homotopic in `ℝ^d ∖ S₂`. -/
theorem not_nullhomotopicIn_of_isInterlaced (hd : d ≤ 2 * n + 1)
    (hdisj : Disjoint S₁.carrier S₂.carrier) (hI : IsInterlaced S₁ S₂)
    {e : Euc (n + 1) →ₗᵢ[ℝ] Euc d} (he : S₁.IsParam e) :
    ¬ NullhomotopicIn (S₁.param e) S₂.carrier := by
  intro hnull
  have hd' : 2 * n + 1 ≤ d := two_mul_add_one_le_of_isInterlaced hdisj hI
  have hfin : finrank ℝ (ℝ × S₂.planeᗮ) = finrank ℝ (Euc (n + 1)) := by
    have h := S₂.plane.finrank_add_finrank_orthogonal
    rw [S₂.finrank_plane, finrank_euclideanSpace_fin] at h
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    omega
  set T : (ℝ × S₂.planeᗮ) ≃L[ℝ] Euc (n + 1) := ContinuousLinearEquiv.ofFinrankEq hfin
  have hΨ : Continuous fun x => T (S₂.normalMap x) := T.continuous.comp S₂.continuous_normalMap
  have hΨ0 : ∀ x, x ∉ S₂.carrier → T (S₂.normalMap x) ≠ 0 := fun x hx => by
    rwa [Ne, T.map_eq_zero_iff, normalMap_eq_zero_iff]
  have hne : ∀ y, T (S₂.normalMap (S₁.param e y)) ≠ 0 := fun y =>
    hΨ0 _ (Set.disjoint_left.1 hdisj (param_mem_carrier he y))
  set φ := TauCeti.normalizeToSphere _ (hΨ.comp (S₁.param e).continuous) hne
  have hφ : ∀ y, (φ y : Euc (n + 1)) =
      ‖T (S₂.normalMap (S₁.param e y))‖⁻¹ • T (S₂.normalMap (S₁.param e y)) := fun y => by
    rw [TauCeti.coe_normalizeToSphere_apply]; rfl
  have hodd := odd_sphereDegree_of_isInterlaced hdisj hI he
    (T : (ℝ × S₂.planeᗮ) →L[ℝ] Euc (n + 1)) T.injective φ hφ
  have : Nonempty (sphere (0 : Euc (n + 1)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hnh : φ.Nullhomotopic :=
    nullhomotopic_normalize_of_nullhomotopicIn hΨ hΨ0 hnull φ hφ
  rw [hnh.sphereDegree_eq_zero] at hodd
  exact absurd hodd (by decide)

end UnitSphere

end UnitSphereFib
