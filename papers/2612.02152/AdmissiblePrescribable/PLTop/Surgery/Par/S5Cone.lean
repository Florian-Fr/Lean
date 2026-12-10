module

public import AdmissiblePrescribable.PLTop.Whitney.Choices
public import AdmissiblePrescribable.PLTop.PLVocab

@[expose] public section

/-!
# The cone of the body misses `G(b_G)` with the given apex (C1♭)

For `q = d − 2` the apex `c` is not re-chosen. The hypothesis used is `HalfOpen`: the half-open
segments from the apex to the Whitney circle, `lineMap c x t` with `t ∈ [0, 1)`, miss
`K = G(b_G)`. (This is stronger than `cone ∩ G(b_G) ⊆ G[v_X, v_Y]`, which does not suffice: an
apex `c` on `λ_G` satisfies it, but the body passes through `c ∈ G(b_G)`.)

* `coneOver_disjoint_of_halfOpen`: a set `B` made of points of `A ⊆ Λ` with `A ∩ K = ∅`, and of
  points `lineMap c x t`, `x ∈ Λ`, `t ∈ [0, 1)` (the original cone off the circle), spans a cone
  from `c` that misses `K`. Use it with `A = λ_F(0, 1)` and `B` = both polygons (the `α`-polygon
  lies on `λ_F`; the pushed `G`-curve must lie in the original cone).
* `exists_pos_dist_coneOver`: with `B`, `K` compact, the cone is at positive distance from `K`.
* `lineF_not_mem_G`: `λ_F(s) ∉ G(b_G)` for `s ∈ (0, 1)`, from the hypotheses of `SurgeryCone`.
-/

noncomputable section

open Set Filter Topology

namespace AdmissiblePrescribable

namespace S5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem lineMap_lineMap_apex (c x : E) (t s : ℝ) :
    AffineMap.lineMap c (AffineMap.lineMap c x t) s = AffineMap.lineMap c x (s * t) := by
  simp only [AffineMap.lineMap_apply_module']
  rw [add_sub_cancel_right, smul_smul]

/-- **The cone over good points misses `K`.** -/
theorem coneOver_disjoint_of_halfOpen (c : E) {Λ A K B : Set E}
    (hH : ∀ x ∈ Λ, ∀ t ∈ Ico (0 : ℝ) 1, AffineMap.lineMap c x t ∉ K) (hAΛ : A ⊆ Λ)
    (hAK : Disjoint A K)
    (hB : B ⊆ A ∪ {y | ∃ x ∈ Λ, ∃ t ∈ Ico (0 : ℝ) 1, y = AffineMap.lineMap c x t}) :
    Disjoint (coneOver c B) K := by
  rw [Set.disjoint_left]
  rintro w ⟨y, hy, s, hs, rfl⟩ hwK
  rcases hB hy with hyA | ⟨x, hx, t, ht, rfl⟩
  · rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · rw [AffineMap.lineMap_apply_one] at hwK
      exact Set.disjoint_left.1 hAK hyA hwK
    · exact hH y (hAΛ hyA) s ⟨hs.1, hs1⟩ hwK
  · rw [lineMap_lineMap_apex] at hwK
    refine hH x hx (s * t) ⟨mul_nonneg hs.1 ht.1, ?_⟩ hwK
    calc s * t ≤ 1 * t := mul_le_mul_of_nonneg_right hs.2 ht.1
      _ = t := one_mul t
      _ < 1 := ht.2

omit [NormedSpace ℝ E] in
/-- **Positive distance.** -/
theorem exists_pos_dist_of_disjoint {S K : Set E} (hS : IsCompact S) (hK : IsClosed K)
    (hSK : Disjoint S K) : ∃ δ > 0, ∀ y ∈ S, ∀ v ∈ K, δ ≤ dist y v := by
  obtain ⟨r, hr, h⟩ := Metric.exists_pos_forall_lt_edist hS hK hSK
  refine ⟨r, by exact_mod_cast hr, fun y hy v hv => ?_⟩
  have := h y hy v hv
  rw [edist_nndist, ENNReal.coe_lt_coe] at this
  exact le_of_lt (by exact_mod_cast this)

theorem exists_pos_dist_coneOver (c : E) {Λ A K B : Set E}
    (hH : ∀ x ∈ Λ, ∀ t ∈ Ico (0 : ℝ) 1, AffineMap.lineMap c x t ∉ K) (hAΛ : A ⊆ Λ)
    (hAK : Disjoint A K)
    (hB : B ⊆ A ∪ {y | ∃ x ∈ Λ, ∃ t ∈ Ico (0 : ℝ) 1, y = AffineMap.lineMap c x t})
    (hBc : IsCompact B) (hK : IsCompact K) :
    ∃ δ > 0, ∀ y ∈ coneOver c B, ∀ v ∈ K, δ ≤ dist y v :=
  exists_pos_dist_of_disjoint (isCompact_coneOver c hBc) hK.isClosed
    (coneOver_disjoint_of_halfOpen c hH hAΛ hAK hB)

/-- `HalfOpen` implies that the cone meets `K` only on its base: `coneOver c Λ ∩ K ⊆ Λ`. -/
theorem coneOver_inter_subset_of_halfOpen (c : E) {Λ K : Set E}
    (hH : ∀ x ∈ Λ, ∀ t ∈ Ico (0 : ℝ) 1, AffineMap.lineMap c x t ∉ K) :
    coneOver c Λ ∩ K ⊆ Λ := by
  rintro w ⟨⟨x, hx, t, ht, rfl⟩, hwK⟩
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [AffineMap.lineMap_apply_one]; exact hx
  · exact absurd hwK (hH x hx t ⟨ht.1, ht1⟩)

/-- **`λ_F` misses `G(b_G)` away from its ends.** -/
theorem lineF_not_mem_G {p q d : ℕ} {h : (Fin d → ℝ) → ℝ} {F : (Fin p → ℝ) → Fin d → ℝ}
    {G : (Fin q → ℝ) → Fin d → ℝ} {X Y : Fin d → ℝ} {uX uY : Fin p → ℝ} {vX vY : Fin q → ℝ}
    (huX : uX ∈ unitCube p) (huY : uY ∈ unitCube p)
    (hFX : F uX = X) (hFY : F uY = Y) (hGX : G vX = X) (hGY : G vY = Y) {ρ : ℝ}
    {AFX AFY : (Fin p → ℝ) →ᵃ[ℝ] Fin d → ℝ} {AGX AGY : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ}
    (hρ : 0 < ρ)
    (hFaX : ∀ u ∈ unitCube p, dist (F u) X < ρ → ∀ᶠ u' in 𝓝 u, F u' = AFX u')
    (hFaY : ∀ u ∈ unitCube p, dist (F u) Y < ρ → ∀ᶠ u' in 𝓝 u, F u' = AFY u')
    (hGaX : ∀ v ∈ unitCube q, dist (G v) X < ρ → ∀ᶠ v' in 𝓝 v, G v' = AGX v')
    (hGaY : ∀ v ∈ unitCube q, dist (G v) Y < ρ → ∀ᶠ v' in 𝓝 v, G v' = AGY v')
    (hvX : vX ∈ unitCube q) (hvY : vY ∈ unitCube q)
    (hmeet : ∀ u ∈ unitCube p, h (F u) ≤ 0 → ∀ v ∈ unitCube q, h (G v) ≤ 0 → F u = G v →
      dist (F u) X < ρ ∨ dist (F u) Y < ρ)
    (hlX : AFX.linear (uY - uX) ∉ LinearMap.range AGX.linear)
    (hlY : AFY.linear (uY - uX) ∉ LinearMap.range AGY.linear)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hh : h (F (AffineMap.lineMap uX uY s)) ≤ 0) :
    F (AffineMap.lineMap uX uY s) ∉ G '' {v | v ∈ unitCube q ∧ h (G v) ≤ 0} := by
  rintro ⟨v, ⟨hv, hhv⟩, hveq⟩
  set u := AffineMap.lineMap uX uY s
  have hu : u ∈ unitCube p := (convex_unitCube p).lineMap_mem huX huY ⟨hs.1.le, hs.2.le⟩
  have hself : ∀ {X' : Fin d → ℝ}, dist X' X' < ρ := by simpa using hρ
  rcases hmeet u hu hh v hv hhv hveq.symm with hd | hd
  · have h1 : F u = AFX u := (hFaX u hu hd).self_of_nhds
    have h2 : F uX = AFX uX := (hFaX uX huX (by rw [hFX]; exact hself)).self_of_nhds
    have h3 : G v = AGX v := (hGaX v hv (by rw [hveq]; exact hd)).self_of_nhds
    have h4 : G vX = AGX vX := (hGaX vX hvX (by rw [hGX]; exact hself)).self_of_nhds
    have key : s • AFX.linear (uY - uX) = AGX.linear (v - vX) := by
      have e1 : AFX.linear (u - uX) = AFX u - AFX uX := AFX.linear_apply_vsub u uX
      have e2 : AGX.linear (v - vX) = AGX v - AGX vX := AGX.linear_apply_vsub v vX
      have e3 : u - uX = s • (uY - uX) := AffineMap.lineMap_vsub_left uX uY s
      rw [e3, map_smul] at e1
      rw [e1, e2, ← h1, ← h2, ← h3, ← h4, hveq, hFX, hGX]
    refine hlX ⟨s⁻¹ • (v - vX), ?_⟩
    rw [map_smul, ← key, smul_smul, inv_mul_cancel₀ hs.1.ne', one_smul]
  · have h1 : F u = AFY u := (hFaY u hu hd).self_of_nhds
    have h2 : F uY = AFY uY := (hFaY uY huY (by rw [hFY]; exact hself)).self_of_nhds
    have h3 : G v = AGY v := (hGaY v hv (by rw [hveq]; exact hd)).self_of_nhds
    have h4 : G vY = AGY vY := (hGaY vY hvY (by rw [hGY]; exact hself)).self_of_nhds
    have key : (s - 1) • AFY.linear (uY - uX) = AGY.linear (v - vY) := by
      have e1 : AFY.linear (u - uY) = AFY u - AFY uY := AFY.linear_apply_vsub u uY
      have e2 : AGY.linear (v - vY) = AGY v - AGY vY := AGY.linear_apply_vsub v vY
      have e3 : u - uY = (1 - s) • (uX - uY) := AffineMap.lineMap_vsub_right uX uY s
      have e4 : (1 - s) • (uX - uY) = (s - 1) • (uY - uX) := by
        rw [← neg_sub uY uX, smul_neg, ← neg_smul, neg_sub]
      rw [e3, e4, map_smul] at e1
      rw [e1, e2, ← h1, ← h2, ← h3, ← h4, hveq, hFY, hGY]
    have hs1 : s - 1 ≠ 0 := by linarith [hs.2]
    refine hlY ⟨(s - 1)⁻¹ • (v - vY), ?_⟩
    rw [map_smul, ← key, smul_smul, inv_mul_cancel₀ hs1, one_smul]

/-- **The apex hypothesis, pointwise form.** The global form (`c` is in the range of no affine map
that agrees with `G` on a nonempty open subset of the cube) gives, at every point `v` of the cube
and every affine part `A` of `G` at `v`: `c − G v ∉ range A.linear`. -/
theorem apex_off_piece {q d : ℕ} {G : (Fin q → ℝ) → Fin d → ℝ} {c : Fin d → ℝ}
    (hG : ContinuousOn G (unitCube q))
    (hc : ∀ (A : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ) (U : Set (Fin q → ℝ)), IsOpen U → U.Nonempty →
      U ⊆ unitCube q → EqOn G A U → c ∉ Set.range A)
    {v : Fin q → ℝ} (hv : v ∈ unitCube q) (A : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ)
    (hA : ∀ U ∈ 𝓝 v, ∃ O : Set (Fin q → ℝ), IsOpen O ∧ O.Nonempty ∧ O ⊆ U ∩ unitCube q ∧
      EqOn G A O) :
    c - G v ∉ LinearMap.range A.linear := by
  -- `G v = A v`, by continuity
  have hGA : G v = A v := by
    set S := {w | w ∈ unitCube q ∧ G w = A w}
    have hvS : v ∈ closure S := by
      rw [mem_closure_iff_nhds]
      intro U hU
      obtain ⟨O, -, ⟨w, hw⟩, hOU, hOA⟩ := hA U hU
      exact ⟨w, (hOU hw).1, (hOU hw).2, hOA hw⟩
    have hcont : ContinuousWithinAt (fun w => G w - A w) S v :=
      ((hG v hv).sub (AffineMap.continuous_of_finiteDimensional A).continuousWithinAt).mono fun w hw => hw.1
    have h0 := hcont.mem_closure_image hvS
    have himg : (fun w => G w - A w) '' S ⊆ {0} := by
      rintro _ ⟨w, hw, rfl⟩; simp [hw.2]
    have := closure_mono himg h0
    rw [closure_singleton, mem_singleton_iff, sub_eq_zero] at this
    exact this
  rintro ⟨l, hl⟩
  obtain ⟨O, hOo, hOne, hOU, hOA⟩ := hA univ univ_mem
  refine hc A O hOo hOne (fun w hw => (hOU hw).2) hOA ⟨l + v, ?_⟩
  rw [show l + v = l +ᵥ v from rfl, A.map_vadd, hl, ← hGA, vadd_eq_add, sub_add_cancel]

/-- **Linear clearance survives a push toward the apex.** If the segments from `x` toward `c`
clear `K` linearly (`κ₀ θ ≤ dist (x + θ (c − x)) y`), then from the pushed point
`p = x + θ (c − x) + e`, `θ ∈ [0, 1]`, every point of the segment toward `c` is at distance
`≥ κ₀ θ − ‖e‖` from `K`. -/
theorem dist_of_clearance {c x e : E} {K : Set E} {κ₀ θ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hLC : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, κ₀ * θ ≤ dist (x + θ • (c - x)) y)
    (hθ : θ ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {y : E} (hy : y ∈ K) :
    κ₀ * θ - ‖e‖ ≤ dist (AffineMap.lineMap c (x + θ • (c - x) + e) t) y := by
  set θ'' := θ + (1 - t) * (1 - θ)
  have hθ'' : θ'' ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hθ.1, hθ.2, ht.1, ht.2], by nlinarith [hθ.1, hθ.2, ht.1, ht.2]⟩
  have heq : AffineMap.lineMap c (x + θ • (c - x) + e) t = (x + θ'' • (c - x)) + t • e := by
    rw [AffineMap.lineMap_apply_module']
    simp only [θ'']
    module
  have h1 := hLC θ'' hθ'' y hy
  have h2 : κ₀ * θ ≤ κ₀ * θ'' :=
    mul_le_mul_of_nonneg_left (by nlinarith [hθ.2, ht.2]) hκ₀
  have h3 : ‖t • e‖ ≤ ‖e‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  rw [heq]
  have h4 : dist (x + θ'' • (c - x)) y ≤ dist (x + θ'' • (c - x) + t • e) y + ‖t • e‖ := by
    calc dist (x + θ'' • (c - x)) y
        ≤ dist (x + θ'' • (c - x)) (x + θ'' • (c - x) + t • e) +
            dist (x + θ'' • (c - x) + t • e) y := dist_triangle _ _ _
      _ = _ := by rw [dist_comm, dist_eq_norm, add_sub_cancel_left, add_comm]
  linarith

/-- **The cone over pushed points is at positive distance from `K`.** Every point of `B` is
`x + θ (c − x) + e` with `x ∈ Λ`, `θ ∈ [0, 1]`, `‖e‖ ≤ κ₀ θ − m`, where the segments from `Λ`
toward `c` clear `K` linearly. -/
theorem coneOver_dist_of_clearance (c : E) {Λ K B : Set E} {κ₀ m : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hLC : ∀ x ∈ Λ, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, κ₀ * θ ≤ dist (x + θ • (c - x)) y)
    (hB : ∀ p ∈ B, ∃ x ∈ Λ, ∃ θ ∈ Icc (0 : ℝ) 1, ∃ e : E, ‖e‖ ≤ κ₀ * θ - m ∧
      p = x + θ • (c - x) + e) :
    ∀ z ∈ coneOver c B, ∀ y ∈ K, m ≤ dist z y := by
  rintro z ⟨p, hp, t, ht, rfl⟩ y hy
  obtain ⟨x, hx, θ, hθ, e, he, rfl⟩ := hB p hp
  have := dist_of_clearance (e := e) hκ₀ (hLC x hx) hθ ht hy
  linarith

end S5

end AdmissiblePrescribable
