module

public import AdmissiblePrescribable.PLTop.DisjData

@[expose] public section

/-!
# The invariants of the construction (Thm 6.1)

After step `i` (`0 ≤ i ≤ r - 2`) the map `g` satisfies `StepInv D i g`:
1. `g` is in general position and strong general position;
2. `g = f` on `|K|` off the cones `upCone σⱼ`, `j ≤ i`;
3. on every cell of dimension `(r-1)d`, the coincidences of `g`, their signs and their image points
   are those of `f`;
4. `g = f` on `σⱼ` near `xⱼ` and near `yⱼ`;
5. – 7. a ball `δ` (`BallInv`): an injective PL `δ : I^{qᵢ} → ℝ^d` with image in
   `⋂_{j ≤ i} g(relint σⱼ)`, through `X = δ(w_X)` and `Y = δ(w_Y)`, affine near `w_X`, `w_Y`; near
   every clean point of `δ(int I)` the set `⋂_{j ≤ i} g(relint σⱼ)` lies in `δ(I)`; and the signs
   `sigX i A_X = - sigY i A_Y ≠ 0`.

Consequences used by the steps: the preimages of `X`, `Y`; `g` equals the sheets of `f` near
`xⱼ`, `yⱼ`; preimages of points near `X` are near the `xⱼ`; transversality of the ball's sheet
with the next sheet of `f`.
-/

noncomputable section

open Set Filter Topology Module Finset

namespace AdmissiblePrescribable

namespace DisjData

variable {r d : ℕ} (D : DisjData r d)

/-- Invariants 5 – 7: the ball `δ` after step `i`. -/
structure BallInv (i : ℕ) (g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ)
    (δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ) (wX wY : Fin (D.qq i) → ℝ)
    (AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ) : Prop where
  pl : TauCeti.IsPiecewiseAffineOn δ (unitCube (D.qq i))
  inj : InjOn δ (unitCube (D.qq i))
  sub : ∀ j : Fin r, (j : ℕ) ≤ i → δ '' unitCube (D.qq i) ⊆ g '' openFace (D.σ j)
  wX_mem : wX ∈ interior (unitCube (D.qq i))
  wY_mem : wY ∈ interior (unitCube (D.qq i))
  δ_wX : δ wX = D.X
  δ_wY : δ wY = D.Y
  aff_wX : ∀ᶠ w in 𝓝 wX, δ w = AX w
  aff_wY : ∀ᶠ w in 𝓝 wY, δ w = AY w
  clean : ∀ z ∈ δ '' interior (unitCube (D.qq i)), D.IsClean i g z →
    ∀ᶠ z' in 𝓝 z, (∀ j : Fin r, (j : ℕ) ≤ i → z' ∈ g '' openFace (D.σ j)) →
      z' ∈ δ '' unitCube (D.qq i)
  sign_eq : D.sigX i AX = -D.sigY i AY
  sign_ne : D.sigX i AX ≠ 0

/-- The invariants after step `i`. -/
structure StepInv (i : ℕ) (g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ) : Prop where
  gp : IsGP D.K D.dd g
  sgp : IsStrongGP D.K g
  eq_off : ∀ p ∈ D.K.space, (∀ j : Fin r, (j : ℕ) ≤ i → p ∉ upCone (D.σ j)) → g p = D.f p
  top : ∀ ν, IsCell D.K D.dd ((r - 1) * d) ν →
    interPts g ν = interPts D.f ν ∧ ∀ z ∈ interPts g ν, localSign g ν z = localSign D.f ν z
  top_val : ∀ ν, IsCell D.K D.dd ((r - 1) * d) ν → ∀ z ∈ interPts g ν, ∀ k, g (z k) = D.f (z k)
  near_x : ∀ j, ∃ ε > 0, ∀ p ∈ face (D.σ j), dist p (D.x j) < ε → g p = D.f p
  near_y : ∀ j, ∃ ε > 0, ∀ p ∈ face (D.σ j), dist p (D.y j) < ε → g p = D.f p
  ball : ∃ (δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ) (wX wY : Fin (D.qq i) → ℝ)
    (AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ), D.BallInv i g δ wX wY AX AY

variable {D}

/-- If `g` is continuous on `|K|` and its preimages of `Z` in `|K|` are among the `wⱼ`, then the
points of `|K|` mapped near `Z` are near the `wⱼ`. -/
private theorem exists_near {N : ℕ} {K : Cx N} {g : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hg : ContinuousOn g K.space) {w : Fin r → Fin (N + 1) → ℝ} {Z : Fin d → ℝ}
    (hw : ∀ p ∈ K.space, g p = Z → ∃ j, p = w j) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ p ∈ K.space, dist (g p) Z < ρ → ∃ j, dist p (w j) < ε := by
  set S := K.space ∩ (⋃ j, Metric.ball (w j) ε)ᶜ
  have hSc : IsCompact S :=
    K.isCompact_space.inter_right (isOpen_iUnion fun _ => Metric.isOpen_ball).isClosed_compl
  have hmem : ∀ p ∈ K.space, (¬ ∃ j, dist p (w j) < ε) → p ∈ S := fun p hp hcon =>
    ⟨hp, fun hpB => hcon (by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hpB
      exact ⟨j, Metric.mem_ball.1 hj⟩)⟩
  have hne : ∀ p ∈ S, g p ≠ Z := by
    rintro p ⟨hpK, hpB⟩ hgp
    obtain ⟨j, rfl⟩ := hw p hpK hgp
    exact hpB (Set.mem_iUnion.2 ⟨j, Metric.mem_ball_self hε⟩)
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · refine ⟨1, one_pos, fun p hp _ => ?_⟩
    by_contra hcon
    have := hmem p hp hcon
    rw [hSe] at this
    exact this
  · have hcont : ContinuousOn (fun p => dist (g p) Z) S :=
      (continuous_id.dist continuous_const).comp_continuousOn (hg.mono Set.inter_subset_left)
    obtain ⟨p₀, hp₀, hmin⟩ := hSc.exists_isMinOn hSne hcont
    refine ⟨dist (g p₀) Z, dist_pos.2 (hne p₀ hp₀), fun p hp hpd => ?_⟩
    by_contra hcon
    exact absurd (isMinOn_iff.1 hmin p (hmem p hp hcon)) (not_le.2 hpd)

namespace StepInv

variable {i : ℕ} {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}

theorem continuousOn (h : D.StepInv i g) : ContinuousOn g D.K.space := h.gp.2.1

private theorem g_x' (h : D.StepInv i g) (j : Fin r) : g (D.x j) = D.X := by
  obtain ⟨ε, hε, hε'⟩ := h.near_x j
  rw [hε' _ (D.hx.1 j) (by rwa [dist_self]), D.f_x]

private theorem g_y' (h : D.StepInv i g) (j : Fin r) : g (D.y j) = D.Y := by
  obtain ⟨ε, hε, hε'⟩ := h.near_y j
  rw [hε' _ (D.hy.1 j) (by rwa [dist_self]), D.f_y]

theorem mem_interPts_x (h : D.StepInv i g) : D.x ∈ interPts g D.σ :=
  ⟨D.hx.1, fun j k => by rw [h.g_x', h.g_x']⟩

theorem mem_interPts_y (h : D.StepInv i g) : D.y ∈ interPts g D.σ :=
  ⟨D.hy.1, fun j k => by rw [h.g_y', h.g_y']⟩

theorem g_x (h : D.StepInv i g) (j : Fin r) : g (D.x j) = D.X := h.g_x' j

theorem g_y (h : D.StepInv i g) (j : Fin r) : g (D.y j) = D.Y := h.g_y' j

/-- The preimages of `X` are the `xⱼ`. -/
theorem eq_x_of_eq_X (h : D.StepInv i g) {p : Fin (D.N + 1) → ℝ} (hp : p ∈ D.K.space)
    (hgp : g p = D.X) : ∃ j, p = D.x j :=
  D.eq_x_of_eq_X h.sgp h.mem_interPts_x hp fun j => by rw [hgp, h.g_x]

theorem eq_y_of_eq_Y (h : D.StepInv i g) {p : Fin (D.N + 1) → ℝ} (hp : p ∈ D.K.space)
    (hgp : g p = D.Y) : ∃ j, p = D.y j :=
  D.eq_y_of_eq_Y h.sgp h.mem_interPts_y hp fun j => by rw [hgp, h.g_y]

/-- Near `xⱼ`, `g` is the sheet `AX j` on `σⱼ`. -/
theorem sheet_x (h : D.StepInv i g) (j : Fin r) :
    ∃ ε > 0, ∀ p ∈ face (D.σ j), dist p (D.x j) < ε → g p = D.AX j p := by
  obtain ⟨ε₁, hε₁, h₁⟩ := h.near_x j
  obtain ⟨ε₂, hε₂, h₂⟩ := D.AX_spec j
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun p hp hpd => ?_⟩
  rw [h₁ p hp (hpd.trans_le (min_le_left _ _)), h₂ p hp (hpd.trans_le (min_le_right _ _))]

theorem sheet_y (h : D.StepInv i g) (j : Fin r) :
    ∃ ε > 0, ∀ p ∈ face (D.σ j), dist p (D.y j) < ε → g p = D.AY j p := by
  obtain ⟨ε₁, hε₁, h₁⟩ := h.near_y j
  obtain ⟨ε₂, hε₂, h₂⟩ := D.AY_spec j
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun p hp hpd => ?_⟩
  rw [h₁ p hp (hpd.trans_le (min_le_left _ _)), h₂ p hp (hpd.trans_le (min_le_right _ _))]

/-- Points of `|K|` mapped near `X` are near the `xⱼ`. -/
theorem near_X (h : D.StepInv i g) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ p ∈ D.K.space, dist (g p) D.X < ρ → ∃ j, dist p (D.x j) < ε :=
  exists_near h.continuousOn (fun _ hp hgp => h.eq_x_of_eq_X hp hgp) hε

theorem near_Y (h : D.StepInv i g) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ p ∈ D.K.space, dist (g p) D.Y < ρ → ∃ j, dist p (D.y j) < ε :=
  exists_near h.continuousOn (fun _ hp hgp => h.eq_y_of_eq_Y hp hgp) hε

/-- The top-cell coincidences of `g` lie over finitely many points (those of `f`). -/
theorem finite_coincidence_images (h : D.StepInv i g) :
    {z : Fin d → ℝ | ∃ ν, IsCell D.K D.dd ((r - 1) * d) ν ∧
      ∃ w ∈ interPts g ν, ∃ k, g (w k) = z}.Finite := by
  have hfin : ∀ ν, IsCell D.K D.dd ((r - 1) * d) ν → (interPts g ν).Finite := fun ν hν => by
    rw [(h.top ν hν).1]
    exact (D.gp.2.2.2 ν hν).1
  refine ((Set.toFinite {ν : Fin r → Finset (Fin (D.N + 1)) |
    IsCell D.K D.dd ((r - 1) * d) ν}).biUnion fun ν hν =>
      (hfin ν hν).biUnion fun w _ => Set.finite_range fun k => g (w k)).subset ?_
  rintro z ⟨ν, hν, w, hw, k, rfl⟩
  exact Set.mem_iUnion₂.2 ⟨ν, hν, Set.mem_iUnion₂.2 ⟨w, hw, k, rfl⟩⟩

end StepInv

namespace BallInv

variable {i : ℕ} {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ} {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ}
  {wX wY : Fin (D.qq i) → ℝ} {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ}

private theorem sigY_ne (h : D.BallInv i g δ wX wY AX AY) : D.sigY i AY ≠ 0 := by
  intro h0
  apply h.sign_ne
  rw [h.sign_eq, h0, neg_zero]

/-- The ball's sheet at `X` is injective. -/
theorem injective_X (h : D.BallInv i g δ wX wY AX AY) : Function.Injective AX.linear :=
  sheetSign_ne_zero_injective h.sign_ne List.mem_cons_self

theorem injective_Y (h : D.BallInv i g δ wX wY AX AY) : Function.Injective AY.linear :=
  sheetSign_ne_zero_injective h.sigY_ne List.mem_cons_self

/-- `drop (i + 1)` of the list of the `r` sheets starts with sheet `i + 1`. -/
private theorem drop_ofFn {α : Type*} (F : Fin r → α) (hi : i + 1 < r) :
    (List.ofFn F).drop (i + 1) = F ⟨i + 1, hi⟩ :: (List.ofFn F).drop (i + 1 + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hi), List.getElem_ofFn]

/-- The ball's sheet at `X` is transverse to the next sheet of `f`. -/
theorem sup_X (h : D.BallInv i g δ wX wY AX AY) (hi : i + 1 < r) :
    LinearMap.range AX.linear ⊔ LinearMap.range (D.JX ⟨i + 1, hi⟩).2 = ⊤ := by
  have hs := h.sign_ne
  rw [sigX, drop_ofFn D.JX hi] at hs
  exact sheetSign_ne_zero_sup hs

theorem sup_Y (h : D.BallInv i g δ wX wY AX AY) (hi : i + 1 < r) :
    LinearMap.range AY.linear ⊔ LinearMap.range (D.JY ⟨i + 1, hi⟩).2 = ⊤ := by
  have hs := h.sigY_ne
  rw [sigY, drop_ofFn D.JY hi] at hs
  exact sheetSign_ne_zero_sup hs

/-- `w_X ≠ w_Y`. -/
theorem wX_ne_wY (h : D.BallInv i g δ wX wY AX AY) : wX ≠ wY := by
  intro hw
  apply D.X_ne_Y
  rw [← h.δ_wX, ← h.δ_wY, hw]

end BallInv

end DisjData

end AdmissiblePrescribable
