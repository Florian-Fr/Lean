module

public import UnitSphereFib.LinkingDegree
public import UnitSphereFib.Transversal

@[expose] public section

/-!
# Interlacing with a fixed fiber is locally constant

Let `S₁`, `S₂` be disjoint unit `n`-spheres in `ℝ^d`, `n + 2 ≤ d`, let `e` parametrize `S₁` and
let `T : ℝ × W₂ᗮ → ℝ^{n+1}` be an injective linear map. With `Ψ = T ∘ normalMap S₂`, which
vanishes exactly on `S₂`, the map `y ↦ Ψ(c₁ + e y) / ‖Ψ(c₁ + e y)‖` of the unit sphere of
`ℝ^{n+1}` has odd degree iff `S₁` and `S₂` are interlaced: if they are, the degree is odd
(`UnitSphere.odd_sphereDegree_of_isInterlaced`); if not, `S₁` contracts in `ℝ^d ∖ S₂`
(`UnitSphere.nullhomotopicIn_of_not_isInterlaced`) and the degree is `0`.

In a fibration of an open `E ⊆ ℝ^{2n+1}`, fix a fiber `C = F p` and a point `x₀ ∈ E ∖ C`. For
`x` near `x₀`, the projection onto `W_{x₀}ᗮ` is injective on `W_xᗮ` (as `‖P_x − P_{x₀}‖ < 1`),
so `T_x (r, b) = A (r, π_{W_{x₀}ᗮ} b)`, with a fixed linear isomorphism
`A : ℝ × W_{x₀}ᗮ ≅ ℝ^{n+1}`, is injective. Along the segment from `x₀` to `x` the fibers stay
disjoint from `C`, and the normalized maps `T ∘ normalMap` of these fibers on `C` form a
homotopy. So the degree, and with it interlacing with `C`, is the same for `x` and `x₀`.

* `UnitSphere.odd_sphereDegree_iff_isInterlaced`: the degree criterion.
* `isLocallyConstant_isInterlaced`: interlacing with `F p` is locally constant on `E ∖ F p`.
-/

noncomputable section

open Set Module Metric Topology Filter

namespace UnitSphereFib

variable {d n : ℕ}

namespace UnitSphere

variable {S₁ S₂ : UnitSphere d n}

/-- **The degree criterion for interlacing.** Let `S₁`, `S₂` be disjoint unit `n`-spheres in
`ℝ^d`, `n + 2 ≤ d`, `e` a parametrization of `S₁` and `T : ℝ × W₂ᗮ → ℝ^{n+1}` an injective linear
map. The map `y ↦ Ψ(c₁ + e y) / ‖Ψ(c₁ + e y)‖`, `Ψ = T ∘ normalMap S₂`, of the unit sphere of
`ℝ^{n+1}` to itself has odd degree iff `S₁` and `S₂` are interlaced. -/
theorem odd_sphereDegree_iff_isInterlaced (hd : n + 2 ≤ d)
    (hdisj : Disjoint S₁.carrier S₂.carrier) {e : Euc (n + 1) →ₗᵢ[ℝ] Euc d} (he : S₁.IsParam e)
    (T : (ℝ × S₂.planeᗮ) →L[ℝ] Euc (n + 1)) (hT : Function.Injective T)
    (φ : C(sphere (0 : Euc (n + 1)) 1, sphere (0 : Euc (n + 1)) 1))
    (hφ : ∀ y, (φ y : Euc (n + 1)) =
      ‖T (S₂.normalMap (S₁.param e y))‖⁻¹ • T (S₂.normalMap (S₁.param e y))) :
    Odd φ.sphereDegree ↔ IsInterlaced S₁ S₂ := by
  refine ⟨fun hodd => ?_, fun hI => odd_sphereDegree_of_isInterlaced hdisj hI he T hT φ hφ⟩
  by_contra hI
  have : Nonempty (sphere (0 : Euc (n + 1)) 1) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hnh : φ.Nullhomotopic :=
    nullhomotopic_normalize_of_nullhomotopicIn (T.continuous.comp S₂.continuous_normalMap)
      (fun x hx h0 => hx ((normalMap_eq_zero_iff S₂).1 (hT (h0.trans (map_zero T).symm))))
      (nullhomotopicIn_of_not_isInterlaced hd hdisj hI he) φ hφ
  rw [hnh.sphereDegree_eq_zero] at hodd
  exact absurd hodd (by decide)

/-- The linear map `(r, b) ↦ A (r, π_{W₀ᗮ} b)` on `ℝ × Wᗮ`, `W` the subspace of `S`. -/
def normalTransfer {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W₀ : Submodule ℝ (Euc d)) (A : (ℝ × W₀ᗮ) →L[ℝ] V) (S : UnitSphere d n) :
    (ℝ × S.planeᗮ) →L[ℝ] V :=
  A.comp ((ContinuousLinearMap.id ℝ ℝ).prodMap
    (W₀ᗮ.orthogonalProjectionOnto.comp S.planeᗮ.subtypeL))

theorem normalTransfer_normalMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W₀ : Submodule ℝ (Euc d)) (A : (ℝ × W₀ᗮ) →L[ℝ] V) (S : UnitSphere d n) (z : Euc d) :
    normalTransfer W₀ A S (S.normalMap z) =
      A (‖S.plane.starProjection (z - S.center)‖ ^ 2 - 1,
        W₀ᗮ.orthogonalProjectionOnto
          (z - S.center - S.plane.starProjection (z - S.center))) := by
  simp [normalTransfer, normalMap, Submodule.orthogonalProjectionOnto_orthogonal]

/-- If the projection onto the subspace of `S` is close to the projection onto `W₀`, then the
projection onto `W₀ᗮ` is injective on the orthogonal complement of the subspace of `S`. -/
theorem injective_orthogonalProjectionOnto_comp (W₀ : Submodule ℝ (Euc d)) (S : UnitSphere d n)
    (h : ‖S.plane.starProjection - W₀.starProjection‖ < 1) :
    Function.Injective (W₀ᗮ.orthogonalProjectionOnto.comp S.planeᗮ.subtypeL) := by
  refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal] at hb
  have h1 : S.plane.starProjection (b : Euc d) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).2 b.2
  have h2 : W₀.starProjection (b : Euc d) = b := Submodule.starProjection_eq_self_iff.2 hb
  have h3 : (b : Euc d) = -((S.plane.starProjection - W₀.starProjection) (b : Euc d)) := by
    simp [h1, h2]
  have h4 : ‖(b : Euc d)‖ ≤ ‖S.plane.starProjection - W₀.starProjection‖ * ‖(b : Euc d)‖ := by
    conv_lhs => rw [h3, norm_neg]
    exact ContinuousLinearMap.le_opNorm _ _
  have h5 : ‖(b : Euc d)‖ = 0 := by nlinarith [norm_nonneg (b : Euc d)]
  exact Subtype.ext (norm_eq_zero.1 h5)

theorem injective_normalTransfer {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W₀ : Submodule ℝ (Euc d)) {A : (ℝ × W₀ᗮ) →L[ℝ] V} (hA : Function.Injective A)
    (S : UnitSphere d n) (h : ‖S.plane.starProjection - W₀.starProjection‖ < 1) :
    Function.Injective (normalTransfer W₀ A S) :=
  hA.comp (Function.injective_id.prodMap (injective_orthogonalProjectionOnto_comp W₀ S h))

end UnitSphere

namespace IsFibration

variable {E : Set (Euc d)} {F : Euc d → UnitSphere d n}

/-- A point of `E` off the fiber `F p` lies on a fiber disjoint from `F p`. -/
theorem disjoint_carrier (hF : IsFibration E n F) {p x : Euc d} (hp : p ∈ E) (hx : x ∈ E)
    (hxp : x ∉ (F p).carrier) : Disjoint (F p).carrier (F x).carrier := by
  refine Set.disjoint_left.2 fun z hzp hzx => hxp ?_
  rw [hF.eq_of_mem_of_mem hp hx hzp hzx]
  exact hF.mem x hx

/-- Near a point `x₀ ∈ E ∖ F p`, the fibers are interlaced with `F p` iff `F x₀` is. -/
theorem eventually_isInterlaced_iff (hd : d = 2 * n + 1) (hn : 1 ≤ n) (hE : IsOpen E)
    (hF : IsFibration E n F) {p x₀ : Euc d} (hp : p ∈ E) (hx₀ : x₀ ∈ E)
    (hx₀p : x₀ ∉ (F p).carrier) :
    ∀ᶠ x in 𝓝 x₀, (IsInterlaced (F p) (F x) ↔ IsInterlaced (F p) (F x₀)) := by
  set P : Euc d → Euc d →L[ℝ] Euc d := fun x => (F x).plane.starProjection with hPdef
  set W₀ := (F x₀).plane
  have hfin : finrank ℝ (ℝ × W₀ᗮ) = finrank ℝ (Euc (n + 1)) := by
    have h := W₀.finrank_add_finrank_orthogonal
    rw [(F x₀).finrank_plane, finrank_euclideanSpace_fin] at h
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    omega
  set A : (ℝ × W₀ᗮ) ≃L[ℝ] Euc (n + 1) := ContinuousLinearEquiv.ofFinrankEq hfin
  set U := (E \ (F p).carrier) ∩ P ⁻¹' ball (P x₀) 1
  have hU : IsOpen U :=
    hF.continuousOn_proj.mono sdiff_subset |>.isOpen_inter_preimage
      (hE.sdiff (F p).isClosed_carrier) isOpen_ball
  have hx₀U : x₀ ∈ U := ⟨⟨hx₀, hx₀p⟩, mem_ball_self one_pos⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀U
  filter_upwards [ball_mem_nhds x₀ hr] with x hx
  obtain ⟨e, he⟩ := (F p).exists_isParam
  -- the segment from `x₀` to `x`
  set γ : unitInterval → Euc d := fun t => x₀ + (t : ℝ) • (x - x₀) with hγdef
  have hγc : Continuous γ := by fun_prop
  have hγU : ∀ t, γ t ∈ U := fun t =>
    hrU ((convex_ball x₀ r).add_smul_sub_mem (mem_ball_self hr) hx ⟨t.2.1, t.2.2⟩)
  have hγE : ∀ t, γ t ∈ E := fun t => (hγU t).1.1
  have hcγ : Continuous fun t => (F (γ t)).center :=
    hF.continuousOn_center.comp_continuous hγc hγE
  have hPγ : Continuous fun t => P (γ t) :=
    hF.continuousOn_proj.comp_continuous hγc hγE
  set T : unitInterval → Euc d → Euc (n + 1) := fun t z =>
    UnitSphere.normalTransfer W₀ (A : (ℝ × W₀ᗮ) →L[ℝ] Euc (n + 1)) (F (γ t))
      ((F (γ t)).normalMap z) with hTdef
  have hTinj : ∀ t, Function.Injective
      (UnitSphere.normalTransfer W₀ (A : (ℝ × W₀ᗮ) →L[ℝ] Euc (n + 1)) (F (γ t))) := fun t =>
    UnitSphere.injective_normalTransfer W₀ A.injective _ (by
      have := (hγU t).2
      rwa [mem_preimage, mem_ball, dist_eq_norm] at this)
  -- the homotopy
  set Ψ : unitInterval × sphere (0 : Euc (n + 1)) 1 → Euc (n + 1) :=
    fun q => T q.1 ((F p).param e q.2) with hΨdef
  have hΨc : Continuous Ψ := by
    have : Ψ = fun q => A (‖P (γ q.1) ((F p).param e q.2 - (F (γ q.1)).center)‖ ^ 2 - 1,
        W₀ᗮ.orthogonalProjectionOnto ((F p).param e q.2 - (F (γ q.1)).center -
          P (γ q.1) ((F p).param e q.2 - (F (γ q.1)).center))) := by
      ext1 q
      simp only [hΨdef, hTdef, UnitSphere.normalTransfer_normalMap, hPdef]
      rfl
    rw [this]
    have h1 := hcγ.comp (continuous_fst (Y := sphere (0 : Euc (n + 1)) 1))
    have h2 := hPγ.comp (continuous_fst (Y := sphere (0 : Euc (n + 1)) 1))
    have h3 := ((F p).param e).continuous.comp (continuous_snd (X := unitInterval))
    have h4 := h2.clm_apply (h3.sub h1)
    exact A.continuous.comp (((h4.norm.pow 2).sub continuous_const).prodMk
      (W₀ᗮ.orthogonalProjectionOnto.continuous.comp ((h3.sub h1).sub h4)))
  have hΨ0 : ∀ q, Ψ q ≠ 0 := fun q h0 => by
    have h := (map_eq_zero_iff _ (hTinj q.1)).1 h0
    rw [UnitSphere.normalMap_eq_zero_iff] at h
    exact Set.disjoint_left.1 (hF.disjoint_carrier hp (hγE q.1) (hγU q.1).1.2)
      (UnitSphere.param_mem_carrier he q.2) h
  set f : unitInterval → C(sphere (0 : Euc (n + 1)) 1, sphere (0 : Euc (n + 1)) 1) := fun t =>
    TauCeti.normalizeToSphere (fun y => Ψ (t, y)) (hΨc.comp (Continuous.prodMk_right t))
      fun y => hΨ0 (t, y) with hfdef
  have hodd : ∀ t, Odd (f t).sphereDegree ↔ IsInterlaced (F p) (F (γ t)) := fun t =>
    UnitSphere.odd_sphereDegree_iff_isInterlaced (by omega)
      (hF.disjoint_carrier hp (hγE t) (hγU t).1.2) he _ (hTinj t) (f t) fun y => by
        rw [hfdef, TauCeti.coe_normalizeToSphere_apply]; rfl
  have hH : (f 0).Homotopic (f 1) := ⟨{
    toFun := TauCeti.normalizeToSphere Ψ hΨc hΨ0
    continuous_toFun := (TauCeti.normalizeToSphere Ψ hΨc hΨ0).continuous
    map_zero_left := fun y => Subtype.ext (by
      rw [TauCeti.coe_normalizeToSphere_apply, hfdef, TauCeti.coe_normalizeToSphere_apply])
    map_one_left := fun y => Subtype.ext (by
      rw [TauCeti.coe_normalizeToSphere_apply, hfdef, TauCeti.coe_normalizeToSphere_apply]) }⟩
  have h0 := hodd 0
  have h1 := hodd 1
  have hγ0 : γ 0 = x₀ := by simp [hγdef]
  have hγ1 : γ 1 = x := by simp [hγdef]
  rw [hγ0] at h0
  rw [hγ1] at h1
  rw [← h1, ← h0, hH.sphereDegree_eq]

end IsFibration

/-- **Interlacing with a fiber is locally constant.** In a unit `n`-sphere fibration of an open
`E ⊆ ℝ^{2n+1}`, `n ≥ 1`, whether the fiber through `x` is interlaced with a fixed fiber `F p` is
locally constant on `E ∖ F p`. -/
theorem isLocallyConstant_isInterlaced {E : Set (Euc (2 * n + 1))}
    {F : Euc (2 * n + 1) → UnitSphere (2 * n + 1) n} (hn : 1 ≤ n) (hE : IsOpen E)
    (hF : IsFibration E n F) {p : Euc (2 * n + 1)} (hp : p ∈ E) :
    IsLocallyConstant (fun x : ↥(E \ (F p).carrier) => IsInterlaced (F p) (F x)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have h := hF.eventually_isInterlaced_iff rfl hn hE hp x.2.1 x.2.2
  filter_upwards [continuous_subtype_val.continuousAt.eventually h] with y hy
  exact propext hy

end UnitSphereFib
