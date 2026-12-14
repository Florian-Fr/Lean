module

public import UnitSphereFib.Lemma23
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

@[expose] public section

/-!
# The skew planes of a fibration fill an open set

Let `E ⊆ ℝ^{2n+1}` be open and fibered by unit `n`-spheres whose skew planes `Q = c + Wᗮ` are
pairwise disjoint for distinct fibers. Fix `p₀ ∈ E` on the fiber `C` with center `c₀`, subspace
`W₀`, and `a₀ = p₀ − c₀`. On the slice `p₀ + ℝ a₀ + W₀ᗮ` (of dimension `n + 1`, transversal to
`C` at `p₀`) and the parameter space `W₀ᗮ` of the planes, the map
`Φ(t, k, k') = c(y) + π_{W(y)ᗮ} k'`, `y = p₀ + t a₀ + k`, is continuous and, for small `t`, `k`,
injective: two points of the slice near `p₀` never lie on a common fiber close to `C` (a chord
of a unit sphere near `C` through the slice would be nearly tangent to `C` at `p₀` and nearly
orthogonal to it), and `π_{W(y)ᗮ}` is injective on `W₀ᗮ` for `W(y)` close to `W₀`. By invariance
of domain its image is open; it lies in the union of the skew planes.

* `UnitSphere.eq_of_mem_carrier_of_near`: the chord estimate.
* `exists_isOpen_subset_iUnion_skewPlane`: the union of the skew planes contains a nonempty
  open set.
-/

noncomputable section

open Set Module Metric

namespace UnitSphereFib

variable {d n : ℕ}

namespace UnitSphere

/-- **Chord estimate.** Let `a₀ ∈ W₀` be a unit vector, `G` a unit sphere whose center is within
`1/4` of `c₀` and whose projection is within `1/4` of the projection onto `W₀`. If two points
`c₀ + a₀ + tᵢ a₀ + kᵢ`, `kᵢ ∈ W₀ᗮ`, `|tᵢ|, ‖kᵢ‖ ≤ 1/32`, lie on `G`, they are equal. -/
theorem eq_of_mem_carrier_of_near {W₀ : Submodule ℝ (Euc d)} {c₀ a₀ : Euc d} (ha₀ : a₀ ∈ W₀)
    (ha₀1 : ‖a₀‖ = 1) (G : UnitSphere d n)
    (hP : ‖(G.plane.starProjection : Euc d →L[ℝ] Euc d) - W₀.starProjection‖ ≤ 1 / 4)
    (hc : ‖G.center - c₀‖ ≤ 1 / 4) {t₁ t₂ : ℝ} {k₁ k₂ : Euc d} (hk₁ : k₁ ∈ W₀ᗮ)
    (hk₂ : k₂ ∈ W₀ᗮ) (ht₁ : |t₁| ≤ 1 / 32) (ht₂ : |t₂| ≤ 1 / 32) (hk₁n : ‖k₁‖ ≤ 1 / 32)
    (hk₂n : ‖k₂‖ ≤ 1 / 32) (hy₁ : c₀ + a₀ + t₁ • a₀ + k₁ ∈ G.carrier)
    (hy₂ : c₀ + a₀ + t₂ • a₀ + k₂ ∈ G.carrier) : t₁ = t₂ ∧ k₁ = k₂ := by
  set y₁ := c₀ + a₀ + t₁ • a₀ + k₁
  set y₂ := c₀ + a₀ + t₂ • a₀ + k₂
  set s := t₂ - t₁
  set k := k₂ - k₁
  have hk : k ∈ W₀ᗮ := W₀ᗮ.sub_mem hk₂ hk₁
  set v := y₂ - y₁
  have hv : v = s • a₀ + k := by simp only [v, y₁, y₂, s, k, sub_smul]; abel
  have hka : inner ℝ a₀ k = 0 := W₀.inner_right_of_mem_orthogonal ha₀ hk
  have haa : inner ℝ a₀ a₀ = 1 := by rw [real_inner_self_eq_norm_sq, ha₀1, one_pow]
  -- `v` lies in `W_G`
  have hvW : v ∈ G.plane := by
    have : v = (y₂ - G.center) - (y₁ - G.center) := by simp only [v]; abel
    rw [this]; exact G.plane.sub_mem hy₂.1 hy₁.1
  -- `‖k‖ ≤ ‖v‖ / 4`
  have hkv : ‖k‖ ≤ ‖v‖ / 4 := by
    have h1 : G.plane.starProjection v = v := Submodule.starProjection_eq_self_iff.2 hvW
    have h2 : W₀.starProjection v = s • a₀ := by
      rw [hv, map_add, map_smul, Submodule.starProjection_eq_self_iff.2 ha₀,
        (W₀.starProjection_apply_eq_zero_iff).2 hk, add_zero]
    have h3 : k = ((G.plane.starProjection : Euc d →L[ℝ] Euc d) - W₀.starProjection) v := by
      change k = G.plane.starProjection v - W₀.starProjection v
      rw [h1, h2, hv]; abel
    rw [h3]
    calc _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 / 4 * ‖v‖ := by gcongr
      _ = ‖v‖ / 4 := by ring
  -- Pythagoras
  have hvn : ‖v‖ ^ 2 = s ^ 2 + ‖k‖ ^ 2 := by
    rw [hv, norm_add_sq_real, real_inner_smul_left, hka, norm_smul, ha₀1, Real.norm_eq_abs,
      mul_one, sq_abs]; ring
  -- the chord relation `2 ⟪v, y₁ − c⟫ = −‖v‖²`
  have hchord : 2 * inner ℝ v (y₁ - G.center) = -‖v‖ ^ 2 := by
    have h := norm_add_sq_real (y₁ - G.center) v
    rw [show y₁ - G.center + v = y₂ - G.center by simp only [v]; abel, hy₂.2, hy₁.2,
      real_inner_comm] at h
    linarith
  set e := t₁ • a₀ + k₁ + (c₀ - G.center)
  have hye : y₁ - G.center = a₀ + e := by simp only [y₁, e]; abel
  have he : ‖e‖ ≤ 5 / 16 := by
    have h1 : ‖t₁ • a₀‖ ≤ 1 / 32 := by rw [norm_smul, ha₀1, mul_one, Real.norm_eq_abs]; exact ht₁
    have h2 : ‖c₀ - G.center‖ ≤ 1 / 4 := by rw [norm_sub_rev]; exact hc
    calc ‖e‖ ≤ ‖t₁ • a₀ + k₁‖ + ‖c₀ - G.center‖ := norm_add_le _ _
      _ ≤ ‖t₁ • a₀‖ + ‖k₁‖ + ‖c₀ - G.center‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 5 / 16 := by linarith
  have hva : inner ℝ v a₀ = s := by
    rw [hv, inner_add_left, real_inner_smul_left, haa, real_inner_comm, hka]; ring
  have hs : |s| ≤ ‖v‖ ^ 2 / 2 + ‖v‖ * (5 / 16) := by
    rw [hye, inner_add_right, hva] at hchord
    have h1 : |inner ℝ v e| ≤ ‖v‖ * (5 / 16) :=
      (abs_real_inner_le_norm v e).trans (by gcongr)
    have hs_eq : s = -‖v‖ ^ 2 / 2 - inner ℝ v e := by linarith
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2, sq_nonneg ‖v‖]
  have hsb : |s| ≤ 1 / 16 := by
    rw [abs_le] at ht₁ ht₂ ⊢; constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
  have hkb : ‖k‖ ≤ 1 / 16 := by
    calc ‖k‖ ≤ ‖k₂‖ + ‖k₁‖ := norm_sub_le _ _
      _ ≤ 1 / 16 := by linarith
  have hvb : ‖v‖ ≤ 1 / 8 := by
    have : ‖v‖ ≤ |s| + ‖k‖ := by
      rw [hv]
      calc _ ≤ ‖s • a₀‖ + ‖k‖ := norm_add_le _ _
        _ = |s| + ‖k‖ := by rw [norm_smul, ha₀1, mul_one, Real.norm_eq_abs]
    linarith
  have hsdef : s = t₂ - t₁ := rfl
  have hkdef : k = k₂ - k₁ := rfl
  clear_value y₁ y₂ v e s k
  have hnv := norm_nonneg v
  have hvv : ‖v‖ ^ 2 ≤ ‖v‖ * (1 / 8) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hvb hnv
  have hs' : |s| ≤ ‖v‖ * (3 / 8) := by linarith
  have h1 : s ^ 2 ≤ (‖v‖ * (3 / 8)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg s) hs' 2
  have h2 : ‖k‖ ^ 2 ≤ (‖v‖ / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg k) hkv 2
  have hv2 : ‖v‖ ^ 2 ≤ 0 := by
    have : ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 * (13 / 64) := by
      calc ‖v‖ ^ 2 = s ^ 2 + ‖k‖ ^ 2 := hvn
        _ ≤ (‖v‖ * (3 / 8)) ^ 2 + (‖v‖ / 4) ^ 2 := add_le_add h1 h2
        _ = ‖v‖ ^ 2 * (13 / 64) := by ring
    linarith [sq_nonneg ‖v‖]
  have hk2 : ‖k‖ ^ 2 ≤ 0 := by linarith [sq_nonneg s]
  have hs2 : s ^ 2 ≤ 0 := by linarith [sq_nonneg ‖k‖]
  have hk0 : k = 0 := by
    have : ‖k‖ ^ 2 = 0 := le_antisymm hk2 (sq_nonneg _)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have hs0 : s = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hs2 (sq_nonneg _))
  rw [hsdef] at hs0
  rw [hkdef] at hk0
  exact ⟨(sub_eq_zero.1 hs0).symm, (sub_eq_zero.1 hk0).symm⟩

end UnitSphere

/-- **The skew planes fill an open set.** Let `E ⊆ ℝ^{2n+1}` be open and nonempty, fibered by unit
`n`-spheres whose skew planes are pairwise disjoint for distinct fibers. Then the union of the
skew planes of the fibers contains a nonempty open set. -/
theorem exists_isOpen_subset_iUnion_skewPlane (hd : d = 2 * n + 1) {E : Set (Euc d)}
    (hE : IsOpen E) {F : Euc d → UnitSphere d n} (hF : IsFibration E n F)
    (hQ : ∀ p ∈ E, ∀ q ∈ E, F p ≠ F q →
      Disjoint ((F p).skewPlane : Set (Euc d)) (F q).skewPlane)
    {p₀ : Euc d} (hp₀ : p₀ ∈ E) :
    ∃ U : Set (Euc d), IsOpen U ∧ U.Nonempty ∧
      U ⊆ ⋃ p ∈ E, ((F p).skewPlane : Set (Euc d)) := by
  set C := F p₀
  set c₀ := C.center
  set W₀ := C.plane
  set a₀ := p₀ - c₀ with ha₀def
  have hC : p₀ ∈ C.carrier := hF.mem p₀ hp₀
  have ha₀ : a₀ ∈ W₀ := hC.1
  have ha₀1 : ‖a₀‖ = 1 := hC.2
  have hp₀a : p₀ = c₀ + a₀ := by rw [ha₀def]; abel
  -- the fibers through points near `p₀` are close to `C`
  obtain ⟨ρ₁, hρ₁, hρ₁c⟩ := Metric.continuousWithinAt_iff.1
    (hF.continuousOn_center p₀ hp₀) (1 / 4) (by norm_num)
  obtain ⟨ρ₂, hρ₂, hρ₂c⟩ := Metric.continuousWithinAt_iff.1
    (hF.continuousOn_proj p₀ hp₀) (1 / 4) (by norm_num)
  obtain ⟨ρ₃, hρ₃, hρ₃E⟩ := Metric.isOpen_iff.1 hE p₀ hp₀
  set r := min (min ρ₁ ρ₂) (min ρ₃ (1 / 16)) / 2 with hrdef
  have hr : 0 < r := by
    rw [hrdef]; exact half_pos (lt_min (lt_min hρ₁ hρ₂) (lt_min hρ₃ (by norm_num)))
  have hr1 : 2 * r ≤ ρ₁ := by
    rw [hrdef]; linarith [min_le_left (min ρ₁ ρ₂) (min ρ₃ (1 / 16)), min_le_left ρ₁ ρ₂]
  have hr2 : 2 * r ≤ ρ₂ := by
    rw [hrdef]; linarith [min_le_left (min ρ₁ ρ₂) (min ρ₃ (1 / 16)), min_le_right ρ₁ ρ₂]
  have hr3 : 2 * r ≤ ρ₃ := by
    rw [hrdef]; linarith [min_le_right (min ρ₁ ρ₂) (min ρ₃ (1 / 16)), min_le_left ρ₃ (1 / 16)]
  have hr4 : r ≤ 1 / 32 := by
    rw [hrdef]; linarith [min_le_right (min ρ₁ ρ₂) (min ρ₃ (1 / 16)), min_le_right ρ₃ (1 / 16)]
  set K := W₀ᗮ
  set Y : ℝ × K × K → Euc d := fun z => p₀ + z.1 • a₀ + (z.2.1 : Euc d) with hYdef
  set Φ : ℝ × K × K → Euc d := fun z =>
    (F (Y z)).center + ((z.2.2 : Euc d) - (F (Y z)).plane.starProjection (z.2.2 : Euc d))
    with hΦdef
  set Ω : Set (ℝ × K × K) := {z | |z.1| < r ∧ ‖(z.2.1 : Euc d)‖ < r} with hΩdef
  have hΩ : IsOpen Ω :=
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_snd))) continuous_const)
  have hY : Continuous Y := by rw [hYdef]; fun_prop
  have hYdist : ∀ z ∈ Ω, dist (Y z) p₀ < 2 * r := by
    rintro z ⟨h1, h2⟩
    rw [dist_eq_norm, hYdef]
    simp only
    rw [show p₀ + z.1 • a₀ + (z.2.1 : Euc d) - p₀ = z.1 • a₀ + (z.2.1 : Euc d) by abel]
    calc _ ≤ ‖z.1 • a₀‖ + ‖(z.2.1 : Euc d)‖ := norm_add_le _ _
      _ < r + r := by
        rw [norm_smul, ha₀1, mul_one, Real.norm_eq_abs]; exact add_lt_add h1 h2
      _ = 2 * r := by ring
  have hYE : MapsTo Y Ω E := fun z hz =>
    hρ₃E (mem_ball.2 ((hYdist z hz).trans_le hr3))
  have hnearc : ∀ z ∈ Ω, ‖(F (Y z)).center - c₀‖ ≤ 1 / 4 := fun z hz => by
    rw [← dist_eq_norm]; exact (hρ₁c (hYE hz) ((hYdist z hz).trans_le hr1)).le
  have hnearP : ∀ z ∈ Ω, ‖((F (Y z)).plane.starProjection : Euc d →L[ℝ] Euc d) -
      W₀.starProjection‖ ≤ 1 / 4 := fun z hz => by
    rw [← dist_eq_norm]; exact (hρ₂c (hYE hz) ((hYdist z hz).trans_le hr2)).le
  -- continuity
  have hΦc : ContinuousOn Φ Ω := by
    have hc : ContinuousOn (fun z => (F (Y z)).center) Ω :=
      hF.continuousOn_center.comp hY.continuousOn hYE
    have hP : ContinuousOn
        (fun z => ((F (Y z)).plane.starProjection : Euc d →L[ℝ] Euc d)) Ω :=
      hF.continuousOn_proj.comp hY.continuousOn hYE
    have hk : Continuous fun z : ℝ × K × K => (z.2.2 : Euc d) := by fun_prop
    exact hc.add (hk.continuousOn.sub (hP.clm_apply hk.continuousOn))
  -- injectivity
  have hmemQ : ∀ z, Φ z ∈ (F (Y z)).skewPlane := fun z => by
    rw [UnitSphere.mem_skewPlane, hΦdef]
    simp only [add_sub_cancel_left]
    exact Submodule.sub_starProjection_mem_orthogonal _
  have hΦi : InjOn Φ Ω := by
    rintro z₁ hz₁ z₂ hz₂ h12
    have hG : F (Y z₁) = F (Y z₂) := by
      by_contra hne
      exact Set.disjoint_left.1 (hQ _ (hYE hz₁) _ (hYE hz₂) hne) (hmemQ z₁)
        (h12 ▸ hmemQ z₂)
    set G := F (Y z₁)
    have hy₁ : c₀ + a₀ + z₁.1 • a₀ + (z₁.2.1 : Euc d) ∈ G.carrier := by
      rw [← hp₀a]; exact hF.mem _ (hYE hz₁)
    have hy₂ : c₀ + a₀ + z₂.1 • a₀ + (z₂.2.1 : Euc d) ∈ G.carrier := by
      rw [← hp₀a, hG]; exact hF.mem _ (hYE hz₂)
    obtain ⟨ht, hk⟩ := UnitSphere.eq_of_mem_carrier_of_near ha₀ ha₀1 G (hnearP z₁ hz₁)
      (hnearc z₁ hz₁) z₁.2.1.2 z₂.2.1.2 (hz₁.1.le.trans hr4) (hz₂.1.le.trans hr4)
      (hz₁.2.le.trans hr4) (hz₂.2.le.trans hr4) hy₁ hy₂
    have hY12 : Y z₁ = Y z₂ := by rw [hYdef]; simp only [ht, hk]
    have hk' : (z₁.2.2 : Euc d) = z₂.2.2 := by
      have h := h12
      simp only [hΦdef, hY12, add_right_inj] at h
      set κ := (z₁.2.2 : Euc d) - z₂.2.2
      have hκK : κ ∈ K := K.sub_mem z₁.2.2.2 z₂.2.2.2
      set P := ((F (Y z₂)).plane.starProjection : Euc d →L[ℝ] Euc d)
      have hκ : κ = (P - W₀.starProjection) κ := by
        have h0 : W₀.starProjection κ = 0 := (W₀.starProjection_apply_eq_zero_iff).2 hκK
        change κ = P κ - W₀.starProjection κ
        rw [h0, sub_zero, map_sub]
        simp only [κ]
        exact (sub_eq_sub_iff_sub_eq_sub).1 h
      have hle : ‖κ‖ ≤ 1 / 4 * ‖κ‖ := by
        calc ‖κ‖ = ‖(P - W₀.starProjection) κ‖ := by rw [← hκ]
          _ ≤ ‖P - W₀.starProjection‖ * ‖κ‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 / 4 * ‖κ‖ := by
            gcongr; exact hnearP z₂ hz₂
      have : κ = 0 := norm_eq_zero.1 (by linarith [norm_nonneg κ])
      exact sub_eq_zero.1 this
    exact Prod.ext ht (Prod.ext (Subtype.ext hk) (Subtype.ext hk'))
  have hfin : finrank ℝ (ℝ × K × K) = finrank ℝ (Euc d) := by
    have h := W₀.finrank_add_finrank_orthogonal
    rw [C.finrank_plane, finrank_euclideanSpace_fin] at h
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      finrank_euclideanSpace_fin]
    change 1 + (finrank ℝ ↥W₀ᗮ + finrank ℝ ↥W₀ᗮ) = d
    omega
  refine ⟨Φ '' Ω, hΩ.image_of_continuousOn_of_injOn hΦc hΦi hfin,
    ⟨Φ 0, 0, by simp [hΩdef, hr], rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact mem_iUnion₂.2 ⟨Y z, hYE hz, hmemQ z⟩

/-- **Lemma 2.3 of arXiv:2210.13981, open set.** In a fibration of a nonempty open
`E ⊆ ℝ^{2n+1}`, `n ≥ 1`, by pairwise linked unit `n`-spheres, the union of the skew planes of the
fibers contains a nonempty open set. -/
theorem lemma_2_3_open {E : Set (Euc (2 * n + 1))}
    {F : Euc (2 * n + 1) → UnitSphere (2 * n + 1) n} (hn : 1 ≤ n) (hE : IsOpen E)
    (hne : E.Nonempty) (hF : IsFibration E n F)
    (hlink : ∀ p ∈ E, ∀ q ∈ E, F p ≠ F q → Linked (F p) (F q)) :
    ∃ U : Set (Euc (2 * n + 1)), IsOpen U ∧ U.Nonempty ∧
      U ⊆ ⋃ p ∈ E, ((F p).skewPlane : Set (Euc (2 * n + 1))) :=
  exists_isOpen_subset_iUnion_skewPlane rfl hE hF
    (fun _ hp _ hq hpq => (lemma_2_3_skew hn hlink hp hq hpq).1) hne.some_mem

/-- **Lemma 2.3 of arXiv:2210.13981 (reduction to skew planes).** Let `E ⊆ ℝ^{2n+1}`, `n ≥ 1`,
be open and nonempty, fibered by pairwise linked unit `n`-spheres. Then the skew planes
`Q = c + Wᗮ` of distinct fibers are skew, the skew plane of the fiber through `p` depends
continuously on `p ∈ E`, and the skew planes fill a nonempty open set. -/
theorem lemma_2_3_reduction {E : Set (Euc (2 * n + 1))}
    {F : Euc (2 * n + 1) → UnitSphere (2 * n + 1) n} (hn : 1 ≤ n) (hE : IsOpen E)
    (hne : E.Nonempty) (hF : IsFibration E n F)
    (hlink : ∀ p ∈ E, ∀ q ∈ E, F p ≠ F q → Linked (F p) (F q)) :
    (∀ p ∈ E, ∀ q ∈ E, F p ≠ F q → AreSkew (F p).skewPlane (F q).skewPlane) ∧
      (ContinuousOn (fun p => (F p).center) E ∧
        ContinuousOn (fun p => ((F p).skewPlane.direction.starProjection :
          Euc (2 * n + 1) →L[ℝ] Euc (2 * n + 1))) E) ∧
      ∃ U : Set (Euc (2 * n + 1)), IsOpen U ∧ U.Nonempty ∧
        U ⊆ ⋃ p ∈ E, ((F p).skewPlane : Set (Euc (2 * n + 1))) :=
  ⟨fun _ hp _ hq hpq => lemma_2_3_skew hn hlink hp hq hpq, lemma_2_3_continuous hF,
    lemma_2_3_open hn hE hne hF hlink⟩

end UnitSphereFib
