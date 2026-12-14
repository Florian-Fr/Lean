module

public import UnitSphereFib.Lemma21

@[expose] public section

/-!
# Lemma 2.3: skew planes of linked fibers

For a unit `n`-sphere `S` with center `c` and subspace `W`, its **skew plane** `Q S` is the
affine `n`-plane `c + Wᗮ` (in `ℝ^{2n+1}`) through the center, orthogonal to the sphere's plane.
Two affine planes are **skew** if they are disjoint and their directions meet only in `0`.

* `UnitSphere.disjoint_skewPlane_of_isInterlaced`: the skew planes of interlaced unit spheres are
  disjoint. If `x` lay on both, then the points `p` (inside `S₁`) and `q` (outside `S₁`) of
  `S₂` in the plane `P₁` would satisfy, by Pythagoras about `c₂`,
  `‖p − x‖² = 1 + ‖c₂ − x‖² = ‖q − x‖²`, and by Pythagoras about `c₁`,
  `‖p − x‖² − ‖p − c₁‖² = ‖c₁ − x‖² = ‖q − x‖² − ‖q − c₁‖²`, so `‖p − c₁‖ = ‖q − c₁‖`.
  This is the paper's observation that both chords on `P₁ ∩ P₂` have the same midpoint.
* `UnitSphere.inf_orthogonal_eq_bot_of_isInterlaced`: for disjoint interlaced unit spheres in
  `ℝ^d`, `d ≤ 2n + 1`, the subspaces span `ℝ^d`, so the directions `W₁ᗮ`, `W₂ᗮ` meet in `0`.
* `lemma_2_3_skew`, `lemma_2_3_continuous`: in a fibration of `E ⊆ ℝ^{2n+1}`, `n ≥ 1`, by
  pairwise linked unit `n`-spheres, the skew planes of distinct fibers are skew, and the skew
  plane of the fiber through `p` depends continuously on `p` (its point `c(p)` and the
  orthogonal projection onto its direction are continuous on `E`).
-/

noncomputable section

open Set Module

namespace UnitSphereFib

variable {d n : ℕ}

/-- Two affine planes are **skew**: they are disjoint and their directions meet only in `0`. -/
def AreSkew (Q₁ Q₂ : AffineSubspace ℝ (Euc d)) : Prop :=
  Disjoint (Q₁ : Set (Euc d)) Q₂ ∧ Q₁.direction ⊓ Q₂.direction = ⊥

namespace UnitSphere

/-- The **skew plane** of the unit sphere `S`: the affine plane `c + Wᗮ` through the center of
`S`, orthogonal to the plane of `S`. -/
def skewPlane (S : UnitSphere d n) : AffineSubspace ℝ (Euc d) :=
  AffineSubspace.mk' S.center S.planeᗮ

theorem mem_skewPlane {S : UnitSphere d n} {x : Euc d} :
    x ∈ S.skewPlane ↔ x - S.center ∈ S.planeᗮ :=
  AffineSubspace.mem_mk'

@[simp]
theorem direction_skewPlane (S : UnitSphere d n) : S.skewPlane.direction = S.planeᗮ :=
  AffineSubspace.direction_mk' _ _

theorem center_mem_skewPlane (S : UnitSphere d n) : S.center ∈ S.skewPlane := by
  rw [mem_skewPlane, sub_self]; exact zero_mem _

/-- Pythagoras: for `y` in the plane of `S` and `x` in its skew plane,
`‖y − x‖² = ‖y − c‖² + ‖c − x‖²`. -/
theorem norm_sub_sq_of_mem_skewPlane (S : UnitSphere d n) {x y : Euc d}
    (hx : x ∈ S.skewPlane) (hy : y ∈ S.affinePlane) :
    ‖y - x‖ ^ 2 = ‖y - S.center‖ ^ 2 + ‖S.center - x‖ ^ 2 := by
  have hx' : S.center - x ∈ S.planeᗮ := by
    have := S.planeᗮ.neg_mem (mem_skewPlane.1 hx); rwa [neg_sub] at this
  have h0 : inner ℝ (y - S.center) (S.center - x) = 0 :=
    S.plane.inner_right_of_mem_orthogonal hy hx'
  rw [show y - x = (y - S.center) + (S.center - x) by abel, norm_add_sq_real, h0]
  ring

variable {S₁ S₂ : UnitSphere d n}

/-- The skew planes of interlaced unit spheres are disjoint. -/
theorem disjoint_skewPlane_of_isInterlaced (h : IsInterlaced S₁ S₂) :
    Disjoint (S₁.skewPlane : Set (Euc d)) S₂.skewPlane := by
  obtain ⟨⟨p, ⟨hp, hp₁, hpin⟩, -⟩, ⟨q, ⟨hq, hq₁, hqout⟩, -⟩⟩ := h
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hp2 := S₂.norm_sub_sq_of_mem_skewPlane hx₂ (S₂.carrier_subset_affinePlane hp)
  have hq2 := S₂.norm_sub_sq_of_mem_skewPlane hx₂ (S₂.carrier_subset_affinePlane hq)
  have hp1 := S₁.norm_sub_sq_of_mem_skewPlane hx₁ hp₁
  have hq1 := S₁.norm_sub_sq_of_mem_skewPlane hx₁ hq₁
  rw [hp.2] at hp2
  rw [hq.2] at hq2
  have : ‖p - S₁.center‖ ^ 2 = ‖q - S₁.center‖ ^ 2 := by linarith
  have h' := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  linarith

/-- For disjoint interlaced unit `n`-spheres in `ℝ^d`, `d ≤ 2n + 1`, the directions of the skew
planes meet only in `0`. -/
theorem inf_orthogonal_eq_bot_of_isInterlaced (hd : d ≤ 2 * n + 1)
    (hdisj : Disjoint S₁.carrier S₂.carrier) (h : IsInterlaced S₁ S₂) :
    S₁.planeᗮ ⊓ S₂.planeᗮ = ⊥ := by
  have htop : S₁.plane ⊔ S₂.plane = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_sup_eq_of_isInterlaced hdisj h, finrank_euclideanSpace_fin]
    exact (lemma_2_1_dim hd hdisj h).symm
  rw [Submodule.inf_orthogonal, htop, Submodule.top_orthogonal_eq_bot]

/-- The skew planes of disjoint interlaced unit `n`-spheres in `ℝ^d`, `d ≤ 2n + 1`, are skew. -/
theorem areSkew_skewPlane_of_isInterlaced (hd : d ≤ 2 * n + 1)
    (hdisj : Disjoint S₁.carrier S₂.carrier) (h : IsInterlaced S₁ S₂) :
    AreSkew S₁.skewPlane S₂.skewPlane := by
  refine ⟨disjoint_skewPlane_of_isInterlaced h, ?_⟩
  rw [direction_skewPlane, direction_skewPlane]
  exact inf_orthogonal_eq_bot_of_isInterlaced hd hdisj h

/-- The skew planes of linked unit `n`-spheres in `ℝ^d`, `n + 2 ≤ d ≤ 2n + 1`, are skew. -/
theorem areSkew_skewPlane_of_linked (h1 : n + 2 ≤ d) (h2 : d ≤ 2 * n + 1) (h : Linked S₁ S₂) :
    AreSkew S₁.skewPlane S₂.skewPlane :=
  areSkew_skewPlane_of_isInterlaced h2 h.1 ((lemma_2_1 h1 h2 h.1).1 h)

end UnitSphere

/-- **Lemma 2.3 of arXiv:2210.13981, skewness.** In a fibration of `E ⊆ ℝ^{2n+1}`, `n ≥ 1`, by
pairwise linked unit `n`-spheres, the skew planes `c + Wᗮ` of two distinct fibers are skew. -/
theorem lemma_2_3_skew {E : Set (Euc (2 * n + 1))}
    {F : Euc (2 * n + 1) → UnitSphere (2 * n + 1) n} (hn : 1 ≤ n)
    (hlink : ∀ p ∈ E, ∀ q ∈ E, F p ≠ F q → Linked (F p) (F q))
    {p q : Euc (2 * n + 1)} (hp : p ∈ E) (hq : q ∈ E) (hpq : F p ≠ F q) :
    AreSkew (F p).skewPlane (F q).skewPlane :=
  UnitSphere.areSkew_skewPlane_of_linked (by omega) le_rfl (hlink p hp q hq hpq)

/-- **Lemma 2.3 of arXiv:2210.13981, continuity.** In a unit `n`-sphere fibration of `E`, the skew
plane of the fiber through `p` depends continuously on `p`: its point `c(p)` and the orthogonal
projection onto its direction are continuous on `E`. -/
theorem lemma_2_3_continuous {E : Set (Euc d)} {F : Euc d → UnitSphere d n}
    (hF : IsFibration E n F) :
    ContinuousOn (fun p => (F p).center) E ∧
      ContinuousOn
        (fun p => ((F p).skewPlane.direction.starProjection : Euc d →L[ℝ] Euc d)) E := by
  refine ⟨hF.continuousOn_center, ?_⟩
  simp only [UnitSphere.direction_skewPlane, Submodule.starProjection_orthogonal]
  exact continuousOn_const.sub hF.continuousOn_proj

end UnitSphereFib
