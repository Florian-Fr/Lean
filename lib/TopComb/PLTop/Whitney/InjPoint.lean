module

public import TopComb.PLTop.Whitney.InjCore

@[expose] public section

/-!
# The pointwise condition of the thin tube over the whole core

For the core of the injective Whitney move with the scale `InjParams`
(`PLTop/Whitney/InjSetup.lean`) and the frame `InjParams.frame`
(`PLTop/Whitney/InjCore.lean`), `InjParams.pointwise` proves the pointwise condition of
`injOn_railTube` (`PLTop/Whitney/RailTube.lean`) on the whole rectangle
`[-M/16, 1 + M/16] × [0, 3]`, given the generic conditions on the segment rail at the two
junctions and the condition in the open middle:

* `t ≤ t₃` and `t ≥ 1 - t₃`: the lifted planar core with the constant frames of `P₀`, `P₁`
  (`end_frameMap_eq_zero`, `PLTop/Whitney/CoreEnds.lean`; near `Y` with reversed slopes);
* `t₃ < t < 1 - t₃`, `σ ∈ [2, 3]`: the slab band (`slab_frameMap_eq_zero`), with the margin of the
  slab at mixtures of slopes (`margin_of_mix`, here `InjParams.slab_margin`) and the slopes of the
  slab rails (`InjParams.slab_slopes`);
* `t₃ < t < 1 - t₃`, `σ ≤ 2`: the hypothesis (from `exists_generic_mid`).
-/

noncomputable section

open Set Metric Matrix

namespace TopComb

namespace InjMove

/-- In the middle the `c`-rail is the segment rail. -/
theorem cRail_mid {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {A₀ A₂ : ℝ → V}
    {t₂ t₃ : ℝ} (h₂₃ : t₂ < t₃) (c' e' : V) {t : ℝ} (ht : t ∈ Icc t₃ (1 - t₃)) :
    cRail A₀ A₂ t₂ t₃ c' e' t = c' + (t - t₃) • e' := by
  unfold cRail
  split_ifs with h1 h2
  · have : t = t₃ := le_antisymm h1 ht.1
    subst this
    rw [liftW_of_ge h₂₃ le_rfl, one_smul, sub_self, zero_smul, add_zero]
    abel
  · rfl
  · exact absurd ht.2 h2

namespace InjParams

variable {d p' q : ℕ} {S : InjSetup d p' q} (P : InjParams S)

/-- The base of the lift near `X`. -/
def mX : Fin d → ℝ :=
  (1 / 2 : ℝ) • (S.α P.t₃ + (P.βs P.t₃ + depth P.κ P.μ P.t₃ • P.nf P.t₃))

/-- The base of the lift near `Y`. -/
def mY : Fin d → ℝ :=
  (1 / 2 : ℝ) • (S.α (1 - P.t₃) + (P.βs (1 - P.t₃) + depth P.κ P.μ (1 - P.t₃) • P.nf (1 - P.t₃)))

/-- The breakpoints of the partition. -/
def breaks (B : Finset ℝ) : Finset ℝ :=
  coreBreaks B P.κ P.μ P.t₂ P.t₃ ∪ {2 * P.t₃, 1 - 2 * P.t₃}

theorem mem_breaks (B : Finset ℝ) :
    P.κ + P.μ ∈ P.breaks B ∧ 1 - (P.κ + P.μ) ∈ P.breaks B ∧ P.t₂ ∈ P.breaks B ∧
      P.t₃ ∈ P.breaks B ∧ 1 - P.t₃ ∈ P.breaks B ∧ 1 - P.t₂ ∈ P.breaks B ∧
      2 * P.t₃ ∈ P.breaks B ∧ 1 - 2 * P.t₃ ∈ P.breaks B ∧ ∀ x ∈ B, x ∈ P.breaks B := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩ <;> simp_all [breaks, coreBreaks]

theorem liftW_of_mem {t₂ t₃ t : ℝ} (h : t₂ < t₃) (ht : t ∈ Icc t₂ t₃) :
    liftW t₂ t₃ t = (t - t₂) / (t₃ - t₂) := by
  rw [liftW, clamp_eq_ite h]
  split_ifs with h1 h2
  · rw [show t = t₂ by linarith [ht.1], sub_self, zero_div]
  · rfl
  · linarith [ht.2]

/-- The planar slopes near `X` (`dd` the slope of the depth). -/
def rX (dd : ℝ) (i : ℕ) : ℝ × ℝ :=
  if i = 0 then (0, -1) else if i = 1 then (1 / 2 : ℝ) • ((0, -1) + (1 - P.x₁, dd))
  else (1 - P.x₁, dd)

theorem planar_rX {dd : ℝ} (hd : dd ≤ 0) : PlanarSlopes (P.rX dd) := by
  refine ⟨by simp [rX], by simp [rX]; linarith [P.hx₁4], by simp [rX]; exact hd, by simp [rX],
    by simp [rX]⟩

/-- **The planar rails near `X` are affine on pieces.** -/
theorem globRail_piece_X {p₁ q₁ : ℝ} (hpq : p₁ ≤ q₁) (hq : q₁ ≤ 1 / 2)
    (hd : q₁ ≤ P.κ + P.μ ∨ (P.κ + P.μ ≤ p₁ ∧ q₁ ≤ 1 - (P.κ + P.μ))) {i : ℕ} (hi : i ≤ 3) :
    ∀ x ∈ Icc p₁ q₁, globRail P.s (depth P.κ P.μ) P.μ i x =
      globRail P.s (depth P.κ P.μ) P.μ i p₁ +
        (x - p₁) • ((1 : ℝ) • P.rX (if q₁ ≤ P.κ + P.μ then -1 else 0) i) := by
  intro x hx
  have hdep : depth P.κ P.μ x =
      depth P.κ P.μ p₁ + (x - p₁) * (if q₁ ≤ P.κ + P.μ then -1 else 0) := by
    split_ifs with h
    · rw [depth_of_le (hx.2.trans h), depth_of_le (hpq.trans h)]; ring
    · have h' := hd.resolve_left h
      rw [depth_mid (h'.1.trans hx.1) (hx.2.trans h'.2), depth_mid h'.1 (hpq.trans h'.2)]
      ring
  have hs : P.s x = P.s p₁ + (x - p₁) * (1 - P.x₁) := by unfold s; ring
  have hx2 : x ≤ 1 / 2 := hx.2.trans hq
  have hp2 : p₁ ≤ 1 / 2 := hpq.trans hq
  rw [one_smul]
  interval_cases i
  · simp only [globRail, endR, hx2, hp2, ↓reduceIte, rX]
    ext <;> simp
    ring1
  · simp only [globRail, endR, hx2, hp2, ↓reduceIte, rX, one_ne_zero, hs, hdep]
    (ext <;> simp) <;> (try split_ifs) <;> ring1
  · simp only [globRail, rX, hs, hdep]
    ext <;> simp
  · simp only [globRail, rX, hs, hdep]
    ext <;> simp
    ring

/-- The lift weight is affine on pieces avoiding `t₂`, `t₃`. -/
theorem liftW_piece {p₁ q₁ : ℝ} (hpq : p₁ ≤ q₁) (h2 : q₁ ≤ P.t₂ ∨ P.t₂ ≤ p₁)
    (h3 : q₁ ≤ P.t₃ ∨ P.t₃ ≤ p₁) :
    ∀ x ∈ Icc p₁ q₁, liftW P.t₂ P.t₃ x = liftW P.t₂ P.t₃ p₁ +
      (x - p₁) * ((1 : ℝ) * (if P.t₂ ≤ p₁ ∧ q₁ ≤ P.t₃ then 1 / (P.t₃ - P.t₂) else 0)) := by
  intro x hx
  have h23 := P.t₂_lt
  rw [one_mul]
  split_ifs with hc
  · rw [liftW_of_mem h23 ⟨hc.1.trans hx.1, hx.2.trans hc.2⟩,
      liftW_of_mem h23 ⟨hc.1, hpq.trans hc.2⟩]
    field_simp; ring
  · have : (q₁ ≤ P.t₂) ∨ (P.t₃ ≤ p₁) := by
      rcases h2 with h2 | h2
      · exact .inl h2
      · rcases h3 with h3 | h3
        · exact absurd ⟨h2, h3⟩ hc
        · exact .inr h3
    rcases this with h | h
    · rw [liftW_of_le h23 (hx.2.trans h), liftW_of_le h23 (hpq.trans h)]; ring
    · rw [liftW_of_ge h23 (h.trans hx.1), liftW_of_ge h23 h]; ring

/-- The planar slopes near `Y`, reversed (`dd` the slope of the depth). -/
def rY (dd : ℝ) (i : ℕ) : ℝ × ℝ :=
  if i = 0 then (0, -1) else if i = 1 then (1 / 2 : ℝ) • ((0, -1) + (1 - P.x₁, -dd))
  else (1 - P.x₁, -dd)

theorem planar_rY {dd : ℝ} (hd : 0 ≤ dd) : PlanarSlopes (P.rY dd) := by
  refine ⟨by simp [rY], by simp [rY]; linarith [P.hx₁4], by simp [rY]; exact hd, by simp [rY],
    by simp [rY]⟩

/-- **The mirrored planar rails near `Y` are affine on pieces**, with reversed slopes. -/
theorem globRail_piece_Y {p₁ q₁ : ℝ} (hpq : p₁ ≤ q₁) (hp : 1 / 2 < p₁)
    (hd : 1 - (P.κ + P.μ) ≤ p₁ ∨ (P.κ + P.μ ≤ p₁ ∧ q₁ ≤ 1 - (P.κ + P.μ))) {i : ℕ} (hi : i ≤ 3) :
    ∀ x ∈ Icc p₁ q₁, mir (globRail P.s (depth P.κ P.μ) P.μ i x) =
      mir (globRail P.s (depth P.κ P.μ) P.μ i p₁) +
        (x - p₁) • ((-1 : ℝ) • P.rY (if 1 - (P.κ + P.μ) ≤ p₁ then 1 else 0) i) := by
  intro x hx
  have hκμ : P.κ + P.μ ≤ 1 - (P.κ + P.μ) := by linarith [P.κμ_le, P.t₂_lt, P.t₃_lt]
  have hdep : depth P.κ P.μ x = depth P.κ P.μ p₁ +
      (x - p₁) * (if 1 - (P.κ + P.μ) ≤ p₁ then 1 else 0) := by
    split_ifs with h
    · rw [depth_of_ge hκμ (h.trans hx.1), depth_of_ge hκμ h]; ring
    · have h' := hd.resolve_left h
      rw [depth_mid (h'.1.trans hx.1) (hx.2.trans h'.2), depth_mid h'.1 (hpq.trans h'.2)]
      ring
  have hs : P.s x = P.s p₁ + (x - p₁) * (1 - P.x₁) := by unfold s; ring
  have hx2 : ¬ x ≤ 1 / 2 := by linarith [hx.1]
  have hp2 : ¬ p₁ ≤ 1 / 2 := by linarith
  interval_cases i
  · simp only [globRail, endR, hx2, hp2, ↓reduceIte, rY, mir_apply]
    ext <;> simp
  · simp only [globRail, endR, hx2, hp2, ↓reduceIte, rY, one_ne_zero, hs, hdep, mir_apply]
    (ext <;> simp) <;> (try split_ifs) <;> ring1
  · simp only [globRail, rY, hs, hdep, mir_apply]
    ext <;> simp
    ring
  · simp only [globRail, rY, hs, hdep, mir_apply]
    ext <;> simp <;> ring

/-- The reversed lift weight near `Y` is affine on pieces avoiding `1 - t₃`, `1 - t₂`. -/
theorem liftW_piece_Y {p₁ q₁ : ℝ} (hpq : p₁ ≤ q₁) (h2 : q₁ ≤ 1 - P.t₂ ∨ 1 - P.t₂ ≤ p₁)
    (h3 : q₁ ≤ 1 - P.t₃ ∨ 1 - P.t₃ ≤ p₁) :
    ∀ x ∈ Icc p₁ q₁, liftW P.t₂ P.t₃ (1 - x) = liftW P.t₂ P.t₃ (1 - p₁) +
      (x - p₁) * ((-1 : ℝ) * (if 1 - P.t₃ ≤ p₁ ∧ q₁ ≤ 1 - P.t₂ then 1 / (P.t₃ - P.t₂) else 0)) := by
  intro x hx
  have h23 := P.t₂_lt
  split_ifs with hc
  · rw [liftW_of_mem h23 ⟨by linarith [hx.2, hc.2], by linarith [hx.1, hc.1]⟩,
      liftW_of_mem h23 ⟨by linarith [hpq, hc.2], by linarith [hc.1]⟩]
    field_simp; ring
  · have : (1 - P.t₂ ≤ p₁) ∨ (q₁ ≤ 1 - P.t₃) := by
      rcases h3 with h3 | h3
      · exact .inr h3
      · rcases h2 with h2 | h2
        · exact absurd ⟨h3, h2⟩ hc
        · exact .inl h2
    rcases this with h | h
    · rw [liftW_of_le h23 (by linarith [hx.1]), liftW_of_le h23 (by linarith)]; ring
    · rw [liftW_of_ge h23 (by linarith [hx.2]), liftW_of_ge h23 (by linarith)]; ring

/-- **The slopes of the slab rails.** -/
theorem slab_slopes {B : Finset ℝ} (hβB : AffOff P.βs B P.a₀ P.b₀)
    (hnB : AffOff P.nf B P.a₀ P.b₀) {N : ℕ} {τ : ℕ → ℝ} (hτ : ∀ k < N, τ k < τ (k + 1))
    (hτI : ∀ k, τ k ∈ Icc P.a₀ P.b₀) (hcons : ∀ k < N, ∀ x ∈ P.breaks B, x ≤ τ k ∨ τ (k + 1) ≤ x)
    (π : (Fin d → ℝ) × (Fin d → ℝ)) {sl : ℕ → ℕ → Fin d → ℝ}
    (hA : ∀ k < N, ∀ i ≤ 3, ∀ x ∈ Icc (τ k) (τ (k + 1)),
      P.rails π i x = P.rails π i (τ k) + (x - τ k) • sl k i) :
    ∃ (Bs ns : ℕ → Fin d → ℝ) (ζ : ℕ → ℝ), ∀ k < N,
      (∀ x ∈ Icc (τ k) (τ (k + 1)), P.βs x = P.βs (τ k) + (x - τ k) • Bs k) ∧
      ‖ns k‖ ≤ S.L ∧
      (∀ t ∈ Icc (τ k) (τ (k + 1)), sl k 2 = Bs k + ζ k • P.nf t + depth P.κ P.μ t • ns k) ∧
      sl k 3 = sl k 2 + (2 * P.μ) • ns k ∧
      (P.κ + P.μ ≤ τ k → τ (k + 1) ≤ 1 - (P.κ + P.μ) → ζ k = 0) := by
  obtain ⟨hb1, hb2, -, -, -, -, hb7, hb8, hbB⟩ := P.mem_breaks B
  have hcB : ∀ k < N, ∀ x ∈ B, x ≤ τ k ∨ τ (k + 1) ≤ x := fun k hk x hx => hcons k hk x (hbB x hx)
  obtain ⟨Bs, hBs⟩ := hβB.exists_slopes hτ hτI hcB
  obtain ⟨ns, hns⟩ := hnB.exists_slopes hτ hτI hcB
  have hκμ : P.κ + P.μ ≤ 1 - (P.κ + P.μ) := by linarith [P.κμ_le, P.t₂_lt, P.t₃_lt]
  have h2t : P.κ + P.μ ≤ 2 * P.t₃ := by linarith [P.κμ_le, P.t₂_lt, P.t₃_pos]
  set ζ : ℕ → ℝ := fun k => if τ (k + 1) ≤ P.κ + P.μ then -1 else
    if 1 - (P.κ + P.μ) ≤ τ k then 1 else 0 with hζ
  refine ⟨Bs, ns, ζ, fun k hk => ?_⟩
  have hp := hτ k hk
  have hpI : ∀ x ∈ Icc (τ k) (τ (k + 1)), x ∈ Icc P.a₀ P.b₀ := fun x hx =>
    ⟨(hτI k).1.trans hx.1, hx.2.trans (hτI (k + 1)).2⟩
  have hdep : ∀ x ∈ Icc (τ k) (τ (k + 1)),
      depth P.κ P.μ x = depth P.κ P.μ (τ k) + (x - τ k) * ζ k := by
    intro x hx
    simp only [hζ]
    split_ifs with h1 h2
    · rw [depth_of_le (hx.2.trans h1), depth_of_le (hp.le.trans h1)]; ring
    · rw [depth_of_ge hκμ (h2.trans hx.1), depth_of_ge hκμ h2]; ring
    · have h1' := (hcons k hk _ hb1).resolve_right h1
      have h2' := (hcons k hk _ hb2).resolve_left h2
      rw [depth_mid (h1'.trans hx.1) (hx.2.trans h2'), depth_mid h1' (hp.le.trans h2')]; ring
  have hζn : ζ k = 0 ∨ ns k = 0 := by
    simp only [hζ]
    split_ifs with h1 h2
    · right
      refine slope_unique (s' := 0) (y₀ := P.nf (τ k)) hp (hns k hk) fun x hx => ?_
      rw [P.nfX ⟨(hpI x hx).1, hx.2.trans (h1.trans h2t)⟩,
        P.nfX ⟨(hτI k).1, hp.le.trans (h1.trans h2t)⟩, smul_zero, add_zero]
    · right
      have h2t' : 1 - 2 * P.t₃ ≤ 1 - (P.κ + P.μ) := by linarith
      refine slope_unique (s' := 0) (y₀ := P.nf (τ k)) hp (hns k hk) fun x hx => ?_
      rw [P.nfY ⟨h2t'.trans (h2.trans hx.1), (hpI x hx).2⟩,
        P.nfY ⟨h2t'.trans h2, (hτI k).2⟩, smul_zero, add_zero]
    · left; rfl
  have hnL : ‖ns k‖ ≤ S.L := by
    refine norm_slope_le_of_lip hp (hns k hk) ?_
    simp only [nf]
    refine (S.hNL _ _ _).trans ?_
    rw [norm_e₀, mul_one]
    exact mul_le_mul_of_nonneg_left (P.abs_s_sub_le _ _) S.hL
  obtain ⟨h2a, h2b⟩ := slab_rail_piece (f := P.βs) (m := P.nf) (z₂ := depth P.κ P.μ) hζn
    (hBs k hk) (hns k hk) hdep
  obtain ⟨h3a, -⟩ := slab_rail_piece (f := P.βs) (m := P.nf)
    (z₂ := fun x => depth P.κ P.μ x + 2 * P.μ) hζn (hBs k hk) (hns k hk)
    (fun x hx => by rw [hdep x hx]; ring)
  have e2 : sl k 2 = Bs k + ζ k • P.nf (τ k) + depth P.κ P.μ (τ k) • ns k :=
    slope_unique hp (hA k hk 2 (by norm_num)) fun x hx => h2a x hx
  have e3 : sl k 3 = Bs k + ζ k • P.nf (τ k) + (depth P.κ P.μ (τ k) + 2 * P.μ) • ns k :=
    slope_unique hp (hA k hk 3 (by norm_num)) fun x hx => h3a x hx
  refine ⟨hBs k hk, hnL, fun t ht => by rw [e2, h2b t ht], by rw [e3, e2]; module,
    fun h1 h2 => ?_⟩
  simp only [hζ, show ¬ (τ (k + 1) ≤ P.κ + P.μ) by linarith,
    show ¬ (1 - (P.κ + P.μ) ≤ τ k) by linarith, ↓reduceIte]

/-- **The margin of the slab at mixtures of slopes.** -/
theorem slab_margin {N : ℕ} {τ : ℕ → ℝ} {g : ℝ} (hg : 0 < g)
    (hgap : ∀ k < N, g ≤ τ (k + 1) - τ k) (hτI : ∀ k, τ k ∈ Icc P.a₀ P.b₀)
    {Bs : ℕ → Fin d → ℝ}
    (hBs : ∀ k < N, ∀ x ∈ Icc (τ k) (τ (k + 1)), P.βs x = P.βs (τ k) + (x - τ k) • Bs k)
    {k k' : ℕ} (hk : k < N) (hk' : k' < N) {t : ℝ} (ht : t ∈ Icc (τ k) (τ (k + 1)))
    (ht' : t ∈ Icc (τ k') (τ (k' + 1))) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (v : ℝ)
    (z : Fin (p' + 1) → ℝ) :
    |v| + ‖z‖ ≤ 3 * (S.CS + 1) * ‖v • (θ • Bs k + (1 - θ) • Bs k') + S.Nf (P.s t) *ᵥ z‖ := by
  have hω : 0 < 1 - P.x₁ := by linarith [P.hx₁4]
  have h := margin_of_mix (β := S.β) (Nf := S.Nf) S.hρS S.hCS S.hL S.hNL S.hsec
    (s₀ := P.x₁ / 2) hω hg hgap (fun t ht => ⟨(P.s_pos ((hτI 0).1.trans ht.1)).le,
      (P.s_lt (ht.2.trans (hτI N).2)).le⟩) hBs hk hk' ht ht' hθ v z
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hinv : (1 - P.x₁)⁻¹ ≤ 4 / 3 := by
    rw [inv_le_comm₀ hω (by norm_num)]; linarith [P.hx₁4]
  have : max 1 (1 - P.x₁)⁻¹ ≤ 4 / 3 := max_le (by norm_num) hinv
  have hCS := S.hCS
  nlinarith

theorem tau_eq_of_eq {N : ℕ} {τ : ℕ → ℝ} (hτ : ∀ k < N, τ k < τ (k + 1)) {k k' : ℕ}
    (hk : k ≤ N) (hk' : k' ≤ N) (h : τ k = τ k') : k = k' := by
  have mono : ∀ i j, i < j → j ≤ N → τ i < τ j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact hτ i (by omega)
    | succ m hm ih => exact (ih (by omega)).trans (hτ m (by omega))
  rcases lt_trichotomy k k' with h1 | h1 | h1
  · exact absurd h (mono k k' h1 hk').ne
  · exact h1
  · exact absurd h (mono k' k h1 hk).ne'

theorem mir_half (e w : ℝ × ℝ) : mir ((1 / 2 : ℝ) • (e + w)) = (1 / 2 : ℝ) • (mir e + mir w) := by
  simp only [mir_apply]; ext <;> simp <;> ring

set_option maxHeartbeats 1600000 in
/-- **The pointwise condition of the thin tube over the whole core.** See the module docstring. -/
theorem pointwise {B : Finset ℝ} (hβB : AffOff P.βs B P.a₀ P.b₀)
    (hnB : AffOff P.nf B P.a₀ P.b₀) {N : ℕ} {τ : ℕ → ℝ} {gap : ℝ} (hgap0 : 0 < gap)
    (hgap : ∀ k < N, gap ≤ τ (k + 1) - τ k) (hτI : ∀ k, τ k ∈ Icc P.a₀ P.b₀)
    (hcons : ∀ k < N, ∀ x ∈ P.breaks B, x ≤ τ k ∨ τ (k + 1) ≤ x)
    (π : (Fin d → ℝ) × (Fin d → ℝ)) {sl : ℕ → ℕ → Fin d → ℝ}
    (hA : ∀ k < N, ∀ i ≤ 3, ∀ x ∈ Icc (τ k) (τ (k + 1)),
      P.rails π i x = P.rails π i (τ k) + (x - τ k) • sl k i)
    (hEX : ∀ (a b r s : ℝ) (z : Fin p' → ℝ), a • (S.AG₀ *ᵥ S.u₀) + b • (S.P₀ *ᵥ e₀ p') +
      r • (π.1 - P.mX) + s • π.2 + tailFrame S.P₀ z = 0 → a = 0 ∧ b = 0 ∧ r = 0 ∧ s = 0 ∧ z = 0)
    (hEY : ∀ (a b r s : ℝ) (z : Fin p' → ℝ), a • (S.AG₁ *ᵥ S.u₁) + b • (S.P₁ *ᵥ e₀ p') +
      r • (π.1 + (1 - 2 * P.t₃) • π.2 - P.mY) + s • π.2 + tailFrame S.P₁ z = 0 →
        a = 0 ∧ b = 0 ∧ r = 0 ∧ s = 0 ∧ z = 0)
    (v : Fin p' → Fin d → ℝ)
    (hmid : ∀ k < N, ∀ k' < N, ∀ j : ℕ, j < 3 → ∀ j' : ℕ, j' < 3 → ¬ (j = 2 ∧ j' = 2) →
      ∀ t ∈ Icc (τ k) (τ (k + 1)) ∩ Icc (τ k') (τ (k' + 1)), t ∈ Ioo P.t₃ (1 - P.t₃) →
      ∀ σ ∈ Icc (j : ℝ) (j + 1) ∩ Icc (j' : ℝ) (j' + 1), ∀ θ ∈ Icc (0 : ℝ) 1,
      ∀ θ' ∈ Icc (0 : ℝ) 1, ∀ w z,
        frameMap (θ • railS 3 sl k σ + (1 - θ) • railS 3 sl k' σ)
          (θ' • railU (P.rails π) j t + (1 - θ') • railU (P.rails π) j' t)
          (P.frame v (t, σ)) w z = 0 → w = 0 ∧ z = 0) :
    ∀ k < N, ∀ k' < N, ∀ j : ℕ, j < 3 → ∀ j' : ℕ, j' < 3 →
      ∀ t ∈ Icc (τ k) (τ (k + 1)) ∩ Icc (τ k') (τ (k' + 1)),
      ∀ σ ∈ Icc (j : ℝ) (j + 1) ∩ Icc (j' : ℝ) (j' + 1), ∀ θ ∈ Icc (0 : ℝ) 1,
      ∀ θ' ∈ Icc (0 : ℝ) 1, ∀ w z,
        frameMap (θ • railS 3 sl k σ + (1 - θ) • railS 3 sl k' σ)
          (θ' • railU (P.rails π) j t + (1 - θ') • railU (P.rails π) j' t)
          (P.frame v (t, σ)) w z = 0 → w = 0 ∧ z = 0 := by
  intro k hk k' hk' j hj j' hj' t ht σ hσ θ hθ θ' hθ' w z h
  have hτ : ∀ k < N, τ k < τ (k + 1) := fun k hk => by linarith [hgap k hk]
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, -⟩ := P.mem_breaks B
  have hpI : ∀ κ, ∀ x ∈ Icc (τ κ) (τ (κ + 1)), x ∈ Icc P.a₀ P.b₀ := fun κ x hx =>
    ⟨(hτI κ).1.trans hx.1, hx.2.trans (hτI (κ + 1)).2⟩
  have ht0 := hpI k t ht.1
  have h23 := P.t₂_lt
  have h3 := P.t₃_lt
  have h3p := P.t₃_pos
  have h2p := P.t₂_pos
  have h3' : P.t₃ ≤ 1 / 16 := by unfold t₃; linarith [P.M_le_quarter]
  have hκμ := P.κμ_le
  have hκ := P.κ_pos
  have hμ := P.μ_pos
  have hs0 : ∀ x ∈ Icc P.a₀ P.b₀, 0 ≤ P.s x := fun x hx => (P.s_pos hx.1).le
  have hβs : ∀ x, P.βs x = S.β (P.s x) := fun _ => rfl
  have hnf : ∀ x, P.nf x = (fun y => S.Nf y *ᵥ e₀ p') (P.s x) := fun _ => rfl
  have htk : ∀ κ, κ = k ∨ κ = k' → κ < N ∧ t ∈ Icc (τ κ) (τ (κ + 1)) := by
    rintro κ (rfl | rfl)
    exacts [⟨hk, ht.1⟩, ⟨hk', ht.2⟩]
  rcases le_or_gt t P.t₃ with htX | htX
  · -- near `X`
    rw [P.frame_X ⟨ht0.1, htX⟩] at h
    have hpiece : ∀ κ, κ = k ∨ κ = k' → τ (κ + 1) ≤ 2 * P.t₃ ∧ (¬ P.t₃ ≤ τ κ → τ (κ + 1) ≤ P.t₃) :=
      by
      intro κ hκ'
      obtain ⟨hκN, htκ⟩ := htk κ hκ'
      have hp := hτ κ hκN
      refine ⟨?_, fun hs => (hcons κ hκN _ hb4).resolve_left hs⟩
      rcases (hcons κ hκN _ hb4) with h1 | h1
      · exact (hcons κ hκN _ hb7).resolve_left (by linarith [htκ.1])
      · linarith
    refine end_frameMap_eq_zero (A := P.rails π) hA (X := S.X) (g := S.AG₀ *ᵥ S.u₀)
      (n := S.P₀ *ᵥ e₀ p') (ν := π.1 - P.mX) (e₁ := π.2) (E := tailFrame S.P₀) hEX
      (R := globRail P.s (depth P.κ P.μ) P.μ) (lam := liftW P.t₂ P.t₃) hμ one_ne_zero
      (fun κ => P.rX (if τ (κ + 1) ≤ P.κ + P.μ then -1 else 0))
      (fun κ => if P.t₂ ≤ τ κ ∧ τ (κ + 1) ≤ P.t₃ then 1 / (P.t₃ - P.t₂) else 0)
      (fun κ => P.t₃ ≤ τ κ) hk hk' ht ?_ ?_ ?_ ?_ hj hj' hσ hθ hθ' h
    · intro κ hκ'
      obtain ⟨hκN, htκ⟩ := htk κ hκ'
      obtain ⟨hq2, hq1⟩ := hpiece κ hκ'
      have hp := hτ κ hκN
      have hI2 : ∀ x ∈ Icc (τ κ) (τ (κ + 1)), x ∈ Icc P.a₀ (2 * P.t₃) := fun x hx =>
        ⟨(hpI κ x hx).1, hx.2.trans hq2⟩
      refine ⟨hp, P.planar_rX (by split_ifs <;> norm_num), fun i hi hi' x hx => ?_,
        fun i hi => P.globRail_piece_X hp.le (by linarith) ?_ hi,
        P.liftW_piece hp.le (hcons κ hκN _ hb3).symm (hcons κ hκN _ hb4).symm, fun hs => ?_⟩
      · by_cases hs : P.t₃ ≤ τ κ
        · have hi1 : i ≠ 1 := hi'.resolve_right (not_not.2 hs)
          exact coreRail_eq_plane (by linarith) (fun x hx => hs0 x ⟨hx.1, hx.2.trans
            (by linarith [P.b₀_gt])⟩) (fun x hx => P.s_le_x₁ hx.2) hβs hnf
            (fun x hx => P.βX hx) (fun x hx => P.αX hx) _ _ _ _ (hI2 x hx) hi hi1
        · exact coreRail_eq_liftX (by linarith) (fun x hx => hs0 x ⟨hx.1, hx.2.trans
            (by linarith [P.b₀_gt])⟩) (fun x hx => P.s_le_x₁ (by linarith [hx.2])) hβs hnf
            (fun x hx => P.βX hx) (fun x hx => P.αX ⟨hx.1, by linarith [hx.2]⟩) _ _
            ⟨(hI2 x hx).1, hx.2.trans (hq1 hs)⟩ hi
      · rcases hcons κ hκN _ hb1 with h1 | h1
        · exact .inr ⟨h1, by linarith⟩
        · exact .inl h1
      · refine ⟨by simp [show ¬ (P.t₂ ≤ τ κ ∧ τ (κ + 1) ≤ P.t₃) from fun h => by linarith [h.2]],
          ?_⟩
        rw [one_smul]
        refine slope_unique (y₀ := π.1 + (τ κ - P.t₃) • π.2) hp (hA κ hκN 1 (by norm_num))
          fun x hx => ?_
        simp only [rails, coreRail]
        rw [cRail_mid h23 _ _ ⟨hs.trans hx.1, by linarith [hx.2]⟩]
        module
    · intro hs hs'
      exact tau_eq_of_eq hτ hk.le hk'.le (by linarith [ht.1.1, ht.2.1])
    · intro i hi
      exact coreRail_eq_liftX (by linarith) (fun x hx => hs0 x ⟨hx.1, hx.2.trans
        (by linarith [P.b₀_gt])⟩) (fun x hx => P.s_le_x₁ (by linarith [hx.2])) hβs hnf
        (fun x hx => P.βX hx) (fun x hx => P.αX ⟨hx.1, by linarith [hx.2]⟩) _ _ ⟨ht0.1, htX⟩ hi
    · have ht2 : t ≤ 1 / 2 := by linarith
      refine ⟨?_, ?_, by ext <;> simp [globRail], rfl⟩
      · simp only [globRail, endR, ht2, ↓reduceIte, Prod.fst_sub, sub_zero]
        exact P.s_pos ht0.1
      · simp only [globRail, endR, ht2, ↓reduceIte, Prod.snd_sub, sub_neg_eq_add]
        rw [depth_eq_max_lo (by linarith)]
        linarith [le_max_left (P.κ - t) (-P.μ)]
  rcases le_or_gt (1 - P.t₃) t with htY | htY
  · -- near `Y`
    rw [P.frame_Y ⟨htY, ht0.2⟩] at h
    have hpiece : ∀ κ, κ = k ∨ κ = k' → 1 - 2 * P.t₃ ≤ τ κ ∧
        (¬ τ (κ + 1) ≤ 1 - P.t₃ → 1 - P.t₃ ≤ τ κ) := by
      intro κ hκ'
      obtain ⟨hκN, htκ⟩ := htk κ hκ'
      have hp := hτ κ hκN
      refine ⟨?_, fun hs => (hcons κ hκN _ hb5).resolve_right hs⟩
      rcases (hcons κ hκN _ hb5) with h1 | h1
      · linarith
      · exact (hcons κ hκN _ hb8).resolve_right (by linarith [htκ.2])
    have hEY' : ∀ (a b r s : ℝ) (z : Fin p' → ℝ), a • (S.AG₁ *ᵥ S.u₁) + b • (S.P₁ *ᵥ e₀ p') +
        r • (π.1 + (1 - 2 * P.t₃) • π.2 - P.mY) + s • (-π.2) + tailFrame S.P₁ z = 0 →
          a = 0 ∧ b = 0 ∧ r = 0 ∧ s = 0 ∧ z = 0 := fun a b r s z h0 => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hEY a b r (-s) z (by rw [← h0, neg_smul, smul_neg])
      exact ⟨h1, h2, h3, neg_eq_zero.1 h4, h5⟩
    refine end_frameMap_eq_zero (A := P.rails π) hA (X := S.Y) (g := S.AG₁ *ᵥ S.u₁)
      (n := S.P₁ *ᵥ e₀ p') (ν := π.1 + (1 - 2 * P.t₃) • π.2 - P.mY) (e₁ := -π.2)
      (E := tailFrame S.P₁) hEY' (R := fun i t => mir (globRail P.s (depth P.κ P.μ) P.μ i t))
      (lam := fun t => liftW P.t₂ P.t₃ (1 - t)) hμ (by norm_num : (-1 : ℝ) ≠ 0)
      (fun κ => P.rY (if 1 - (P.κ + P.μ) ≤ τ κ then 1 else 0))
      (fun κ => if 1 - P.t₃ ≤ τ κ ∧ τ (κ + 1) ≤ 1 - P.t₂ then 1 / (P.t₃ - P.t₂) else 0)
      (fun κ => τ (κ + 1) ≤ 1 - P.t₃) hk hk' ht ?_ ?_ ?_ ?_ hj hj' hσ hθ hθ' h
    · intro κ hκ'
      obtain ⟨hκN, htκ⟩ := htk κ hκ'
      obtain ⟨hq2, hq1⟩ := hpiece κ hκ'
      have hp := hτ κ hκN
      have hI2 : ∀ x ∈ Icc (τ κ) (τ (κ + 1)), x ∈ Icc (1 - 2 * P.t₃) P.b₀ := fun x hx =>
        ⟨hq2.trans hx.1, (hpI κ x hx).2⟩
      refine ⟨hp, P.planar_rY (by split_ifs <;> norm_num), fun i hi hi' x hx => ?_,
        fun i hi => P.globRail_piece_Y hp.le (by linarith) ?_ hi,
        P.liftW_piece_Y hp.le (hcons κ hκN _ hb6).symm (hcons κ hκN _ hb5).symm, fun hs => ?_⟩
      · by_cases hs : τ (κ + 1) ≤ 1 - P.t₃
        · have hi1 : i ≠ 1 := hi'.resolve_right (not_not.2 hs)
          exact coreRail_eq_planeY (by linarith) (fun x hx => (P.s_lt hx.2).le)
            (fun x hx => P.s_ge hx.1) hβs hnf (fun x hx => P.βY hx) (fun x hx => P.αY hx)
            _ _ _ _ (hI2 x hx) hi hi1
        · exact coreRail_eq_liftY h23 h3 (fun x hx => (P.s_lt hx.2).le)
            (fun x hx => P.s_ge (by linarith [hx.1])) hβs hnf (fun x hx => P.βY hx)
            (fun x hx => P.αY ⟨by linarith [hx.1], hx.2⟩) _ _
            ⟨(hq1 hs).trans hx.1, (hI2 x hx).2⟩ hi
      · rcases hcons κ hκN _ hb2 with h1 | h1
        · exact .inl h1
        · exact .inr ⟨by linarith, h1⟩
      · refine ⟨ite_eq_right_iff.2 fun h => (by linarith [h.1] : False).elim, ?_⟩
        rw [neg_smul, one_smul, neg_neg]
        refine slope_unique (y₀ := π.1 + (τ κ - P.t₃) • π.2) hp (hA κ hκN 1 (by norm_num))
          fun x hx => ?_
        simp only [rails, coreRail]
        rw [cRail_mid h23 _ _ ⟨by linarith [hx.1, hI2 x hx], hx.2.trans hs⟩]
        module
    · intro hs hs'
      have := tau_eq_of_eq hτ (show k + 1 ≤ N by omega) (show k' + 1 ≤ N by omega)
        (by linarith [ht.1.2, ht.2.2])
      omega
    · intro i hi
      exact coreRail_eq_liftY h23 h3 (fun x hx => (P.s_lt hx.2).le)
        (fun x hx => P.s_ge (by linarith [hx.1])) hβs hnf (fun x hx => P.βY hx)
        (fun x hx => P.αY ⟨by linarith [hx.1], hx.2⟩) _ _ ⟨htY, ht0.2⟩ hi
    · have ht2 : ¬ t ≤ 1 / 2 := by linarith
      have hκμ' : P.κ + P.μ ≤ 1 - (P.κ + P.μ) := by linarith
      refine ⟨?_, ?_, ?_, mir_half _ _⟩
      · simp only [globRail, endR, ht2, ↓reduceIte, mir_apply, Prod.fst_sub]
        linarith [P.s_lt ht0.2]
      · simp only [globRail, endR, ht2, ↓reduceIte, mir_apply, Prod.snd_sub]
        rw [depth_eq_max_hi hκμ' (by linarith)]
        linarith [le_max_right (-P.μ) (t - (1 - P.κ))]
      · simp only [globRail, mir_apply]
        ext <;> simp
  -- the middle
  by_cases hjj : j = 2 ∧ j' = 2
  · obtain ⟨rfl, rfl⟩ := hjj
    have hσ2 : σ ∈ Icc (2 : ℝ) 3 := by
      have := hσ.1; norm_num at this; exact this
    have hfr : P.frame v (t, σ) = tailFrame (S.Nf (P.s t)) := by
      simp only [frame, P.Mb_two t hσ2.1, P.kap_two t hσ2.1, zero_smul, add_zero]
    rw [hfr] at h
    obtain ⟨Bs, ns, ζ, hsl⟩ := P.slab_slopes hβB hnB hτ hτI hcons π hA
    have hdep : |depth P.κ P.μ t| ≤ 3 * P.M / 16 := by
      calc |depth P.κ P.μ t| ≤ max (-P.a₀) (P.b₀ - 1) + P.κ + P.μ :=
            abs_depth_le hκ.le hμ.le P.a₀_neg.le ht0
        _ = 3 * P.M / 16 := by rw [P.max_ab]; unfold κ μ; ring
    refine slab_frameMap_eq_zero (A := P.rails π) (a := sl) (Nt := S.Nf (P.s t)) (t := t)
      (C := 3 * (S.CS + 1)) (L := S.L) (z₂ := depth P.κ P.μ t) (B := Bs) (n := ns)
      (ζ := ζ) hμ ?_ (fun κ hκ' => ?_) ?_ hσ2 hθ (fun v z => ?_) h
    · simp only [rails, coreRail, nf]; module
    · obtain ⟨hκN, htκ⟩ := htk κ hκ'
      obtain ⟨-, hn, h2, h3', -⟩ := hsl κ hκN
      exact ⟨h2 t htκ, h3', hn⟩
    · have hCS := S.hCS
      have hL := S.hL
      have hMs := P.hMs
      have hM := P.hM
      have e0 : |depth P.κ P.μ t| + 2 * P.μ ≤ P.M := by
        have : P.μ = P.M / 16 := rfl
        linarith
      have e1 : (|depth P.κ P.μ t| + 2 * P.μ) * S.L ≤ P.M * (S.L + 1) := by
        nlinarith [abs_nonneg (depth P.κ P.μ t)]
      nlinarith
    · exact P.slab_margin hgap0 hgap hτI (fun κ hκN => (hsl κ hκN).1) hk hk' ht.1 ht.2 hθ v z
  · exact hmid k hk k' hk' j hj j' hj' hjj t ht ⟨htX, htY⟩ σ hσ θ hθ θ' hθ' w z h

end InjParams

end InjMove

end TopComb
