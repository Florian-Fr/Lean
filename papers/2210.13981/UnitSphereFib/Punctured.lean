module

public import UnitSphereFib.InterlaceDegree

@[expose] public section

/-!
# A fibered region minus a fiber is connected

Let `C` be a unit `n`-sphere in `ℝ^d` with center `c` and subspace `W`, `n ≥ 1`, `n + 2 ≤ d`. For
`0 < ε < 1` the open set `N_ε` of points `z = c + a + b`, `a ∈ W`, `b ∈ Wᗮ`, with
`|‖a‖ − 1| < ε` and `‖b‖ < ε` contains `C`, lies in the `2ε`-thickening of `C`, and `N_ε ∖ C` is
the image of the path-connected set `S(W) × S(ℝ × Wᗮ) × (0, ε)` under
`(ω, σ, t) ↦ c + (1 + t σ₁) ω + t σ₂` (both spheres have dimension at least `1`).

If `E` is connected and contains a thickening of a fiber `C = F p`, a separation of `E ∖ C` puts
`N_ε ∖ C` on one side; adding `N_ε` to that side separates `E`. So `E ∖ C` is connected. With
`isLocallyConstant_isInterlaced`, one fiber interlaced with `F p` makes all fibers through
`E ∖ F p` interlaced with `F p`.

* `isPreconnected_diff_of_subset`: removing a closed set with a connected punctured neighbourhood.
* `isConnected_diff_carrier`: `E ∖ F p` is connected.
* `isInterlaced_of_isInterlaced`: interlacing with `F p` spreads over `E ∖ F p`.
-/

noncomputable section

open Set Module Metric

namespace UnitSphereFib

variable {d n : ℕ}

/-- **Removing a set with a connected punctured neighbourhood.** Let `E` be preconnected and
`E ∖ C` open. If an open `N ⊇ C` has `N ∖ C` inside a preconnected `G ⊆ E ∖ C`, then `E ∖ C` is
preconnected. -/
theorem isPreconnected_diff_of_subset {X : Type*} [TopologicalSpace X] {E C N G : Set X}
    (hE : IsPreconnected E) (hEC : IsOpen (E \ C)) (hN : IsOpen N) (hCN : C ⊆ N)
    (hNG : N \ C ⊆ G) (hG : IsPreconnected G) (hGE : G ⊆ E \ C) : IsPreconnected (E \ C) := by
  intro u v hu hv hsuv ⟨x, hxs, hxu⟩ ⟨y, hys, hyv⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hdisj : Disjoint ((E \ C) ∩ u) ((E \ C) ∩ v) := by
    rw [Set.disjoint_left]
    rintro z ⟨hz, hzu⟩ ⟨-, hzv⟩
    have : z ∈ (E \ C) ∩ (u ∩ v) := ⟨hz, hzu, hzv⟩
    rwa [hne] at this
  have hGuv : G ⊆ (E \ C) ∩ u ∪ (E \ C) ∩ v := fun z hz =>
    (hsuv (hGE hz)).imp (fun h => ⟨hGE hz, h⟩) fun h => ⟨hGE hz, h⟩
  have hcover : ∀ O₁ O₂ : Set X, (E \ C) ∩ u ⊆ O₁ ∪ O₂ → (E \ C) ∩ v ⊆ O₁ ∪ O₂ →
      N ⊆ O₁ ∪ O₂ → E ⊆ O₁ ∪ O₂ := by
    intro O₁ O₂ h1 h2 h3 z hz
    by_cases hzC : z ∈ C
    · exact h3 (hCN hzC)
    · rcases hsuv ⟨hz, hzC⟩ with h | h
      · exact h1 ⟨⟨hz, hzC⟩, h⟩
      · exact h2 ⟨⟨hz, hzC⟩, h⟩
  have hu' := hEC.inter hu
  have hv' := hEC.inter hv
  rcases hG.subset_or_subset hu' hv' hdisj hGuv with hGu | hGv
  · obtain ⟨z, hzE, hz1, hz2⟩ := hE _ _ (hu'.union hN) hv'
      (hcover _ _ (fun z hz => Or.inl (Or.inl hz)) (fun z hz => Or.inr hz)
        fun z hz => Or.inl (Or.inr hz))
      ⟨x, hxs.1, Or.inl ⟨hxs, hxu⟩⟩ ⟨y, hys.1, hys, hyv⟩
    rcases hz1 with hz1 | hz1
    · exact Set.disjoint_left.1 hdisj hz1 hz2
    · exact Set.disjoint_left.1 hdisj (hGu (hNG ⟨hz1, hz2.1.2⟩)) hz2
  · obtain ⟨z, hzE, hz1, hz2⟩ := hE _ _ hu' (hv'.union hN)
      (hcover _ _ (fun z hz => Or.inl hz) (fun z hz => Or.inr (Or.inl hz))
        fun z hz => Or.inr (Or.inr hz))
      ⟨x, hxs.1, hxs, hxu⟩ ⟨y, hys.1, Or.inl ⟨hys, hyv⟩⟩
    rcases hz2 with hz2 | hz2
    · exact Set.disjoint_left.1 hdisj hz1 hz2
    · exact Set.disjoint_left.1 hdisj hz1 (hGv (hNG ⟨hz2, hz1.1.2⟩))

namespace UnitSphere

/-- The open neighbourhood `N_ε` of `S`: the points `c + a + b`, `a ∈ W`, `b ∈ Wᗮ`, with
`|‖a‖ − 1| < ε` and `‖b‖ < ε`. -/
def normalTube (S : UnitSphere d n) (ε : ℝ) : Set (Euc d) :=
  {z | |‖S.plane.starProjection (z - S.center)‖ - 1| < ε ∧
    ‖z - S.center - S.plane.starProjection (z - S.center)‖ < ε}

theorem isOpen_normalTube (S : UnitSphere d n) (ε : ℝ) : IsOpen (S.normalTube ε) := by
  have h : Continuous fun z => S.plane.starProjection (z - S.center) := by fun_prop
  exact (isOpen_lt ((h.norm.sub continuous_const).abs) continuous_const).inter
    (isOpen_lt ((continuous_id.sub continuous_const).sub h).norm continuous_const)

theorem carrier_subset_normalTube (S : UnitSphere d n) {ε : ℝ} (hε : 0 < ε) :
    S.carrier ⊆ S.normalTube ε := by
  intro z hz
  have hP : S.plane.starProjection (z - S.center) = z - S.center :=
    Submodule.starProjection_eq_self_iff.2 hz.1
  show |‖S.plane.starProjection (z - S.center)‖ - 1| < ε ∧
    ‖z - S.center - S.plane.starProjection (z - S.center)‖ < ε
  rw [hP, hz.2]
  simpa using hε

theorem normalTube_subset_thickening (S : UnitSphere d n) {ε : ℝ} (hε1 : ε < 1) :
    S.normalTube ε ⊆ thickening (2 * ε) S.carrier := by
  rintro z ⟨h1, h2⟩
  set a := S.plane.starProjection (z - S.center)
  have ha : 0 < ‖a‖ := by
    have := (abs_lt.1 h1).1; linarith
  refine mem_thickening_iff.2 ⟨S.center + ‖a‖⁻¹ • a, ⟨?_, ?_⟩, ?_⟩
  · rw [add_sub_cancel_left]
    exact S.plane.smul_mem _ (Submodule.starProjection_apply_mem _ _)
  · rw [add_sub_cancel_left, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha.ne']
  · rw [dist_eq_norm]
    have : z - (S.center + ‖a‖⁻¹ • a) = (1 - ‖a‖⁻¹) • a + (z - S.center - a) := by
      rw [sub_smul, one_smul]; abel
    rw [this]
    refine (norm_add_le _ _).trans_lt ?_
    have h3 : ‖(1 - ‖a‖⁻¹) • a‖ = |‖a‖ - 1| := by
      have h4 : (1 - ‖a‖⁻¹) * ‖a‖ = ‖a‖ - 1 := by field_simp
      rw [norm_smul, Real.norm_eq_abs, ← h4, abs_mul, abs_norm]
    rw [h3]
    linarith

/-- The map `(ω, σ, t) ↦ c + (1 + t σ₁) ω + t σ₂` onto the punctured tube. -/
def normalTubeMap (S : UnitSphere d n) (q : S.plane × ((ℝ × S.planeᗮ) × ℝ)) : Euc d :=
  S.center + (1 + q.2.2 * q.2.1.1) • (q.1 : Euc d) + q.2.2 • (q.2.1.2 : Euc d)

theorem continuous_normalTubeMap (S : UnitSphere d n) : Continuous S.normalTubeMap := by
  unfold normalTubeMap; fun_prop

/-- The punctured tube `N_ε ∖ S` is the image of `S(W) × S(ℝ × Wᗮ) × (0, ε)`. -/
theorem normalTube_diff_carrier (S : UnitSphere d n) {ε : ℝ} (hε1 : ε < 1) :
    S.normalTube ε \ S.carrier =
      S.normalTubeMap '' (sphere (0 : S.plane) 1 ×ˢ (sphere (0 : ℝ × S.planeᗮ) 1 ×ˢ Ioo 0 ε)) := by
  ext z
  constructor
  · rintro ⟨⟨h1, h2⟩, hzC⟩
    set a := S.plane.starProjection (z - S.center)
    set b := z - S.center - a
    have ha : 0 < ‖a‖ := by
      have := (abs_lt.1 h1).1; linarith
    have hb : b ∈ S.planeᗮ := S.plane.sub_starProjection_mem_orthogonal _
    set v : ℝ × S.planeᗮ := (‖a‖ - 1, ⟨b, hb⟩)
    have hv : 0 < ‖v‖ := by
      refine norm_pos_iff.2 fun hv0 => hzC ?_
      have hs : ‖a‖ - 1 = 0 := congrArg Prod.fst hv0
      have hb0 : b = 0 := congrArg (fun w => ((w.2 : S.planeᗮ) : Euc d)) hv0
      have hza : z - S.center = a := by rw [← sub_eq_zero]; exact hb0
      refine ⟨?_, ?_⟩
      · rw [hza]; exact Submodule.starProjection_apply_mem _ _
      · rw [hza]; linarith
    have hvε : ‖v‖ < ε := by
      rw [Prod.norm_def, max_lt_iff]
      exact ⟨by rwa [Real.norm_eq_abs], by simpa using h2⟩
    refine ⟨(⟨‖a‖⁻¹ • a, S.plane.smul_mem _ (Submodule.starProjection_apply_mem _ _)⟩,
      (‖v‖⁻¹ • v, ‖v‖)), ⟨?_, ?_, hv, hvε⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, ← Submodule.norm_coe, Submodule.coe_mk, norm_smul,
        norm_inv, norm_norm, inv_mul_cancel₀ ha.ne']
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv.ne']
    · simp only [normalTubeMap, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Submodule.coe_smul, v]
      rw [← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul, smul_smul, smul_smul,
        mul_inv_cancel₀ hv.ne', one_smul, add_sub_cancel, mul_inv_cancel₀ ha.ne', one_smul]
      simp only [b]; abel
  · rintro ⟨⟨ω, σ, t⟩, ⟨hω, hσ, ht0, htε⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hω hσ
    have hσ1 : |σ.1| ≤ 1 := by
      have := norm_fst_le σ; rwa [hσ, Real.norm_eq_abs] at this
    have hσ2 : ‖(σ.2 : Euc d)‖ ≤ 1 := by
      have := norm_snd_le σ; rwa [hσ] at this
    have hts : |t * σ.1| < 1 := by
      rw [abs_mul, abs_of_pos ht0]; nlinarith
    have hsub : S.normalTubeMap (ω, σ, t) - S.center =
        (1 + t * σ.1) • (ω : Euc d) + t • (σ.2 : Euc d) := by
      simp only [normalTubeMap]; abel
    have hP : S.plane.starProjection (S.normalTubeMap (ω, σ, t) - S.center) =
        (1 + t * σ.1) • (ω : Euc d) :=
      Submodule.eq_starProjection_of_mem_orthogonal' (S.plane.smul_mem _ ω.2)
        (S.planeᗮ.smul_mem _ σ.2.2) hsub
    have hPn : ‖S.plane.starProjection (S.normalTubeMap (ω, σ, t) - S.center)‖ = 1 + t * σ.1 := by
      rw [hP, norm_smul, Real.norm_eq_abs, Submodule.norm_coe, hω, mul_one,
        abs_of_pos (by linarith [(abs_lt.1 hts).1])]
    have hb : S.normalTubeMap (ω, σ, t) - S.center -
        S.plane.starProjection (S.normalTubeMap (ω, σ, t) - S.center) = t • (σ.2 : Euc d) := by
      rw [hP, hsub, add_sub_cancel_left]
    have hbn : ‖t • (σ.2 : Euc d)‖ = t * ‖(σ.2 : Euc d)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hPn, add_sub_cancel_left, abs_mul, abs_of_pos ht0]; nlinarith
    · rw [hb, hbn]; nlinarith
    · rintro ⟨hzW, hz1⟩
      have h2 : t • (σ.2 : Euc d) = 0 := by
        rw [← hb, Submodule.starProjection_eq_self_iff.2 hzW, sub_self]
      have hσ20 : (σ.2 : Euc d) = 0 := (smul_eq_zero.1 h2).resolve_left ht0.ne'
      have hσ10 : σ.1 = 0 := by
        rw [← Submodule.starProjection_eq_self_iff.2 hzW, hPn] at hz1
        have := mul_eq_zero.1 (show t * σ.1 = 0 by linarith)
        exact this.resolve_left ht0.ne'
      have : σ = 0 := Prod.ext hσ10 (Subtype.ext hσ20)
      rw [this, norm_zero] at hσ
      exact zero_ne_one hσ

/-- For `n ≥ 1`, `n + 2 ≤ d` and `0 < ε < 1`, the punctured tube `N_ε ∖ S` is path connected. -/
theorem isPathConnected_normalTube_diff_carrier (S : UnitSphere d n) (hn : 1 ≤ n) (hd : n + 2 ≤ d)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : IsPathConnected (S.normalTube ε \ S.carrier) := by
  rw [S.normalTube_diff_carrier hε1]
  have hW : 1 < Module.rank ℝ S.plane :=
    one_lt_rank_of_one_lt_finrank (by rw [S.finrank_plane]; omega)
  have hWo : 1 < Module.rank ℝ (ℝ × S.planeᗮ) := by
    refine one_lt_rank_of_one_lt_finrank ?_
    have h := S.plane.finrank_add_finrank_orthogonal
    rw [S.finrank_plane, finrank_euclideanSpace_fin] at h
    rw [Module.finrank_prod, Module.finrank_self]
    omega
  exact ((isPathConnected_sphere hW 0 zero_le_one).prod
    ((isPathConnected_sphere hWo 0 zero_le_one).prod
      ((convex_Ioo 0 ε).isPathConnected (nonempty_Ioo.2 hε)))).image S.continuous_normalTubeMap

end UnitSphere

/-- **A fibered region minus a fiber is connected.** For a unit `n`-sphere fibration of a
connected open `E ⊆ ℝ^d`, `n ≥ 1`, `n + 2 ≤ d`, and `p ∈ E`, the set `E ∖ F p` is connected. -/
theorem isConnected_diff_carrier_of_le {E : Set (Euc d)} {F : Euc d → UnitSphere d n}
    (hn : 1 ≤ n) (hd : n + 2 ≤ d) (hE : IsOpen E) (hc : IsConnected E)
    (hF : IsFibration E n F) {p : Euc d} (hp : p ∈ E) : IsConnected (E \ (F p).carrier) := by
  obtain ⟨δ, hδ, hδE⟩ := hF.exists_thickening_subset hE hp isOpen_univ (mem_univ _)
  set ε := min (δ / 2) (1 / 2)
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hεδ : 2 * ε ≤ δ := by linarith [min_le_left (δ / 2) (1 / 2)]
  set C := F p
  have hNE : C.normalTube ε ⊆ E := fun z hz =>
    (hδE (thickening_mono hεδ _ (C.normalTube_subset_thickening hε1 hz))).1
  have hG := C.isPathConnected_normalTube_diff_carrier hn hd hε hε1
  have hGE : C.normalTube ε \ C.carrier ⊆ E \ C.carrier := sdiff_subset_sdiff_left hNE
  refine ⟨hG.nonempty.mono hGE, ?_⟩
  exact isPreconnected_diff_of_subset hc.isPreconnected (hE.sdiff C.isClosed_carrier)
    (C.isOpen_normalTube ε) (C.carrier_subset_normalTube hε) subset_rfl
    hG.isConnected.isPreconnected hGE

/-- **A fibered region minus a fiber is connected**, in `ℝ^{2n+1}`: for a unit `n`-sphere
fibration of a connected open `E ⊆ ℝ^{2n+1}`, `n ≥ 1`, and `p ∈ E`, the set `E ∖ F p` is
connected. -/
theorem isConnected_diff_carrier {E : Set (Euc (2 * n + 1))}
    {F : Euc (2 * n + 1) → UnitSphere (2 * n + 1) n} (hn : 1 ≤ n) (hE : IsOpen E)
    (hc : IsConnected E) (hF : IsFibration E n F) {p : Euc (2 * n + 1)} (hp : p ∈ E) :
    IsConnected (E \ (F p).carrier) :=
  isConnected_diff_carrier_of_le hn (by omega) hE hc hF hp

/-- **Interlacing with a fiber spreads.** In a unit `n`-sphere fibration of a connected open
`E ⊆ ℝ^{2n+1}`, `n ≥ 1`, if one fiber `F q ≠ F p` is interlaced with `F p`, then every fiber
`F x ≠ F p`, `x ∈ E`, is interlaced with `F p`. -/
theorem isInterlaced_of_isInterlaced {E : Set (Euc (2 * n + 1))}
    {F : Euc (2 * n + 1) → UnitSphere (2 * n + 1) n} (hn : 1 ≤ n) (hE : IsOpen E)
    (hc : IsConnected E) (hF : IsFibration E n F) {p q x : Euc (2 * n + 1)} (hp : p ∈ E)
    (hq : q ∈ E) (hqp : F q ≠ F p) (hI : IsInterlaced (F p) (F q)) (hx : x ∈ E)
    (hxp : F x ≠ F p) : IsInterlaced (F p) (F x) := by
  have hoff : ∀ y ∈ E, F y ≠ F p → y ∉ (F p).carrier := fun y hy hyp hyC =>
    hyp (hF.eq_of_mem p hp y hyC)
  have : PreconnectedSpace ↥(E \ (F p).carrier) :=
    Subtype.preconnectedSpace (isConnected_diff_carrier hn hE hc hF hp).isPreconnected
  have h := (isLocallyConstant_isInterlaced hn hE hF hp).apply_eq_of_preconnectedSpace
    ⟨q, hq, hoff q hq hqp⟩ ⟨x, hx, hoff x hx hxp⟩
  exact (h ▸ hI : IsInterlaced (F p) (F x))

end UnitSphereFib
