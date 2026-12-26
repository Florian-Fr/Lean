module

public import TopComb.MetricCoverings.LocalIsometries
public import TopComb.PolyhedralSpaces.Links

/-!
# Neighbourhoods in spaces glued from cells are cones over links

Let `x` be a point of a space `P` that is glued from cells, and let `ρ` be a cone radius at `x`. The
map `CellAtlas.logMap` sends the point with the polar coordinates `(r, ξ)` at `x` to the point of
the cone `KCone κ (Link x)` with these coordinates. It maps the ball of the radius `ρ / 3` about `x`
isometrically onto the ball of this radius about the apex.

* `CellAtlas.IsConeRadius.edist_eq`: the distance of two points near `x` in polar coordinates.
* `CellAtlas.IsConeRadius.edist_logMap`, `CellAtlas.IsConeRadius.image_logMap_eball`: the balls of
  the radius `ρ / 3` are isometric.
* `CellAtlas.IsConeRadius.isLocalIsometryAt_logMap`: the map is a local isometry at `x`.
* `CellAtlas.IsConeRadius.ballEquiv`: the isometry of the balls as an equivalence.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Proposition 3.6.20.
* M. R. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  Theorem I.7.16.
-/

@[expose] public section

open Set Filter Real TauCeti TopComb.LengthStructures TopComb.MetricGluing TopComb.MetricCones
open scoped ENNReal Topology

namespace TopComb.PolyhedralSpaces.CellAtlas

variable {P T : Type*} {X : T → Type*} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
  {A : T → Type*} (C : CellAtlas P D A) {κ : ℝ} (K : ∀ t, ConeCharts κ (X t)) (x : P) (ρ : ℝ)

open Classical in
/-- The map that sends the point with the polar coordinates `r < ρ` and `ξ` at `x` to the point of
the cone over the link with these coordinates, and `x` to the apex. -/
noncomputable def logMap (y : P) : KCone κ (C.Link K x) :=
  if h : ∃ (r : ℝ) (ξ : C.Link K x), r ∈ Ioo 0 ρ ∧ C.HasPolar K x r ξ y then
    KCone.mk κ h.choose h.choose_spec.choose else KCone.apex

namespace IsConeRadius

variable {C K x ρ} {ξ η : C.Link K x} {y z : P} {r s : ℝ} (h : C.IsConeRadius K x ρ)
include h

theorem logMap_eq (hr : r ∈ Ioo 0 ρ) (hy : C.HasPolar K x r ξ y) :
    C.logMap K x ρ y = KCone.mk κ r ξ := by
  have hex : ∃ (r : ℝ) (ξ : C.Link K x), r ∈ Ioo 0 ρ ∧ C.HasPolar K x r ξ y := ⟨r, ξ, hr, hy⟩
  rw [logMap, dite_eq_left hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec.choose_spec
  obtain ⟨h3, h4⟩ := h.hasPolar_inj h1 hr h2 hy
  rw [h4, h3]

theorem logMap_self : C.logMap K x ρ x = KCone.apex := by
  rw [logMap, dite_eq_right]
  rintro ⟨r, ξ, hr, hξ⟩
  exact h.ne_of_hasPolar hr hξ rfl

section Distances

variable [PseudoEMetricSpace P] (hC : C.IsGlued)
include hC

theorem edist_of_hasPolar (hr : r ∈ Ioo 0 ρ) (hy : C.HasPolar K x r ξ y) :
    edist x y = ENNReal.ofReal r := by
  refine le_antisymm (hC.edist_le (h.joined_of_hasPolar hr hy)) (le_of_forall_gt fun c hc => ?_)
  obtain ⟨n, L, hL, hLc⟩ := hC.edist_lt_iff.1 hc
  exact (ENNReal.ofReal_le_ofReal (h.le_of_joined hr hy hL)).trans_lt hLc

/-- A point near `x` has polar coordinates. -/
theorem exists_hasPolar_of_edist_lt (hd : edist x y < ENNReal.ofReal ρ) (hne : x ≠ y) :
    ∃ r ∈ Ioo 0 ρ, ∃ ξ, C.HasPolar K x r ξ y := by
  obtain ⟨n, L, hL, hLρ⟩ := hC.exists_joined_of_lt hd
  obtain ⟨r, hr, -, hξ⟩ := h.exists_hasPolar_of_joined hL hLρ hne
  exact ⟨r, hr, hξ⟩

/-- **The distance in polar coordinates**: two points near `x` with the polar coordinates `(r, ξ)`
and `(s, η)` have the same distance as the points with these coordinates in the cone over the
link. -/
theorem edist_eq (hr : r ∈ Ioo 0 (ρ / 3)) (hs : s ∈ Ioo 0 (ρ / 3)) (hy : C.HasPolar K x r ξ y)
    (hz : C.HasPolar K x s η z) :
    edist y z = ENNReal.ofReal (sideDist κ r s (angDist ξ η)) := by
  have hr' : r ∈ Ioo 0 ρ := ⟨hr.1, by linarith [hr.2, h.pos]⟩
  have hs' : s ∈ Ioo 0 ρ := ⟨hs.1, by linarith [hs.2, h.pos]⟩
  have hrπ := (h.sqrt_mul_lt hr').le
  have hsπ := (h.sqrt_mul_lt hs').le
  have hadd (θ : ℝ) : sideDist κ r s θ ≤ r + s := sideDist_le_add hr.1.le hrπ hs.1.le hsπ θ
  have hpi : sideDist κ r s π = r + s :=
    sideDist_pi hr.1.le hrπ hs.1.le hsπ (h.sqrt_mul_add_le hr'.2 hs'.2)
  apply le_antisymm
  · rcases (angDist_le_pi ξ η).lt_or_eq with hlt | heq
    · have hlim : Tendsto (fun θ => ENNReal.ofReal (sideDist κ r s θ)) (𝓝[>] (angDist ξ η))
          (𝓝 (ENNReal.ofReal (sideDist κ r s (angDist ξ η)))) := by
        refine (ENNReal.continuous_ofReal.comp ?_).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        exact continuous_const.sideDist continuous_const continuous_id κ
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hlt] with θ hθ
      obtain ⟨n, L, hL, hLθ⟩ := (C.isGlued_linkAtlas K x).exists_joined_of_lt
        ((angDist_lt_iff hθ.2.le).1 hθ.1)
      exact hC.edist_le (h.joined_of_link hr' hs' hy hz (hL.mono hLθ.le) hθ.2
        (by linarith [hadd θ, hr.2, hs.2]))
    · rw [heq, hpi]
      exact hC.edist_le
        ((h.joined_of_hasPolar hr' hy).symm.trans (h.joined_of_hasPolar hs' hz))
  · refine le_of_forall_gt fun c hc => ?_
    obtain ⟨n, ℓ, hℓ, hℓc⟩ := hC.edist_lt_iff.1 hc
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hℓc
    by_contra! hlt
    rcases h.joined_link hr' hs' hy hz hℓ (by linarith [hadd (angDist ξ η), hr.2, hs.2]) with
      ⟨θ, hθ, hle⟩ | hle
    · refine absurd (hlt.trans_le ((sideDist_le_sideDist hr.1.le hrπ hs.1.le hsπ
        (angDist_nonneg ξ η) (le_min ?_ (angDist_le_pi ξ η)) (min_le_right _ _)).trans hle))
        (lt_irrefl _)
      exact (ENNReal.ofReal_le_ofReal_iff hθ.nonneg).1 ((ofReal_angDist_le ξ η).trans
        ((C.isGlued_linkAtlas K x).edist_le hθ))
    · linarith [hadd (angDist ξ η)]

/-- The map to the cone over the link preserves the distances near `x`. -/
theorem edist_logMap (hy : edist x y < ENNReal.ofReal (ρ / 3))
    (hz : edist x z < ENNReal.ofReal (ρ / 3)) :
    edist (C.logMap K x ρ y) (C.logMap K x ρ z) = edist y z := by
  have hlt : ENNReal.ofReal (ρ / 3) ≤ ENNReal.ofReal ρ :=
    ENNReal.ofReal_le_ofReal (by linarith [h.pos])
  have key {z : P} (hz : edist x z < ENNReal.ofReal (ρ / 3)) (hne : x ≠ z) :
      ∃ r ∈ Ioo 0 (ρ / 3), r ∈ Ioo 0 ρ ∧ ∃ ξ, C.HasPolar K x r ξ z := by
    obtain ⟨r, hr, ξ, hξ⟩ := h.exists_hasPolar_of_edist_lt hC (hz.trans_le hlt) hne
    rw [h.edist_of_hasPolar hC hr hξ] at hz
    exact ⟨r, ⟨hr.1, (ENNReal.ofReal_lt_ofReal_iff'.1 hz).1⟩, hr, ξ, hξ⟩
  have hself {z : P} (hz : edist x z < ENNReal.ofReal (ρ / 3)) (hne : x ≠ z) :
      edist (KCone.apex : KCone κ (C.Link K x)) (C.logMap K x ρ z) = edist x z := by
    obtain ⟨r, -, hr, ξ, hξ⟩ := key hz hne
    rw [h.logMap_eq hr hξ, h.edist_of_hasPolar hC hr hξ, edist_dist, KCone.dist_apex_left,
      KCone.radius_mk hr.1.le (h.sqrt_mul_lt hr).le]
  by_cases hxy : x = y
  · subst hxy
    by_cases hxz : x = z
    · subst hxz
      simp
    · rw [h.logMap_self, hself hz hxz]
  by_cases hxz : x = z
  · subst hxz
    rw [h.logMap_self, edist_comm, hself hy hxy, edist_comm]
  obtain ⟨r, hr3, hr, ξ, hξ⟩ := key hy hxy
  obtain ⟨s, hs3, hs, η, hη⟩ := key hz hxz
  rw [h.edist_eq hC hr3 hs3 hξ hη, h.logMap_eq hr hξ, h.logMap_eq hs hη, edist_dist,
    KCone.dist_mk_mk hr.1.le (h.sqrt_mul_lt hr).le hs.1.le (h.sqrt_mul_lt hs).le]

/-- **Balls are balls in the cone over the link**: the map to the cone over the link sends the ball
of the radius `r ≤ ρ` about `x` onto the ball of the radius `r` about the apex. -/
theorem image_logMap_eball (hr : r ≤ ρ) :
    C.logMap K x ρ '' Metric.eball x (ENNReal.ofReal r) = Metric.ball KCone.apex r := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Metric.mem_eball'] at hy
    have h0 := (ENNReal.ofReal_pos.1 (zero_le.trans_lt hy))
    by_cases hxy : x = y
    · subst hxy
      rw [h.logMap_self]
      exact Metric.mem_ball_self h0
    · obtain ⟨s, hs, ξ, hξ⟩ :=
        h.exists_hasPolar_of_edist_lt hC (hy.trans_le (ENNReal.ofReal_le_ofReal hr)) hxy
      rw [h.edist_of_hasPolar hC hs hξ] at hy
      rw [h.logMap_eq hs hξ, Metric.mem_ball', KCone.dist_apex_left,
        KCone.radius_mk hs.1.le (h.sqrt_mul_lt hs).le]
      exact (ENNReal.ofReal_lt_ofReal_iff h0).1 hy
  · intro hp
    rw [Metric.mem_ball', KCone.dist_apex_left] at hp
    have h0 : 0 < r := (KCone.radius_nonneg p).trans_lt hp
    rcases KCone.eq_apex_or_eq_coapex_or_exists p with rfl | rfl | ⟨s, ξ, hs, hs', rfl⟩
    · exact ⟨x, by simpa using h0, h.logMap_self⟩
    · by_cases hκ : √κ = 0
      · refine ⟨x, by simpa using h0, ?_⟩
        rw [h.logMap_self, eq_comm, ← KCone.radius_eq_zero_iff, KCone.radius_coapex, hκ, div_zero]
      · rw [KCone.radius_coapex] at hp
        have h1 : 0 < π / √κ :=
          div_pos pi_pos (lt_of_le_of_ne (Real.sqrt_nonneg κ) (Ne.symm hκ))
        have := h.sqrt_mul_lt ⟨h1, hp.trans_le hr⟩
        rw [mul_div_cancel₀ _ hκ] at this
        exact absurd this (lt_irrefl _)
    · rw [KCone.radius_mk hs.le hs'.le] at hp
      have hsρ : s ∈ Ioo 0 ρ := ⟨hs, hp.trans_le hr⟩
      obtain ⟨y, hy⟩ := h.exists_hasPolar hsρ ξ
      refine ⟨y, ?_, h.logMap_eq hsρ hy⟩
      rw [Metric.mem_eball', h.edist_of_hasPolar hC hsρ hy]
      exact (ENNReal.ofReal_lt_ofReal_iff h0).2 hp

/-- The map to the cone over the link is a local isometry at `x`. -/
theorem isLocalIsometryAt_logMap : MetricCoverings.IsLocalIsometryAt (C.logMap K x ρ) x := by
  refine ⟨Metric.eball x (ENNReal.ofReal (ρ / 3)),
    Metric.eball_mem_nhds x (ENNReal.ofReal_pos.2 (by linarith [h.pos])), ?_, fun y hy z hz => ?_⟩
  · rw [h.image_logMap_eball hC (by linarith [h.pos])]
    exact Metric.isOpen_ball
  · rw [Metric.mem_eball'] at hy hz
    exact h.edist_logMap hC hy hz

end Distances

/-- **Balls are balls in the cone over the link** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Proposition 3.6.20; M. R. Bridson, A. Haefliger, *Metric Spaces of
Non-Positive Curvature*, 1999, Theorem I.7.16): if `ρ` is a cone radius at `x` and `r ≤ ρ / 3`, then
the ball of the radius `r` about `x` is isometric to the ball of the radius `r` about the apex of
the cone over the link. -/
noncomputable def ballEquiv [EMetricSpace P] (hC : C.IsGlued) (hr : r ≤ ρ / 3) :
    Metric.eball x (ENNReal.ofReal r) ≃ᵢ Metric.ball (KCone.apex : KCone κ (C.Link K x)) r :=
  have hsub : ∀ y : Metric.eball x (ENNReal.ofReal r), edist x y < ENNReal.ofReal (ρ / 3) :=
    fun y => (Metric.mem_eball'.1 y.2).trans_le (ENNReal.ofReal_le_ofReal hr)
  have himage := h.image_logMap_eball hC (r := r) (by linarith [h.pos])
  have hiso : Isometry fun y : Metric.eball x (ENNReal.ofReal r) =>
      (⟨C.logMap K x ρ y, himage.subset (mem_image_of_mem _ y.2)⟩ :
        Metric.ball (KCone.apex : KCone κ (C.Link K x)) r) :=
    fun y z => h.edist_logMap hC (hsub y) (hsub z)
  ⟨Equiv.ofBijective _ ⟨hiso.injective, fun ⟨p, hp⟩ => by
    obtain ⟨y, hy, rfl⟩ := himage.symm.subset hp
    exact ⟨⟨y, hy⟩, rfl⟩⟩, hiso⟩

end IsConeRadius

end TopComb.PolyhedralSpaces.CellAtlas
