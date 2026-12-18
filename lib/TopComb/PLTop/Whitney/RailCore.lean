module

public import TopComb.PLTop.Whitney.RailTube

@[expose] public section

/-!
# The rails of the core: planar ends and the slab band

The core of the injective Whitney move (`PLTop/Whitney/InjStatement.lean`) is the rail surface
(`railW`, `PLTop/Whitney/RailTube.lean`) of four rails: `A₀ = α` (the arc of `F`), `A₁` (the
`c`-rail) and the two slab rails `A₂ t = Ψ(s t, z₂ t e₀)`, `A₃ t = Ψ(s t, (z₂ t + 2μ) e₀)` of the
slab `Ψ(s, z) = β s + Nf s z` along `G` (`InjMove.exists_slab`, `PLTop/Whitney/Slab.lean`). This
file proves the pointwise condition of `injOn_railTube` in the two regions where it does not
depend on the `c`-rail, and the injectivity of the core near the ends.

* **Planar ends.** Near `X` the slab is the affine plane `Π(x, y) = X + x g + y n` (with a frame
  `E` complementary to it) and all rails lie in it: `A_i = Π ∘ R_i` with `R₀ t = (0, -t)`,
  `R₂ t = (s t, z t)`, `R₃ = R₂ + (0, 2μ)`, `R₁` the midpoint of `R₀` and `R₂`. If the slopes of
  `R₂` point into `{x > 0, y ≤ 0}` and `R₂ - R₀` into `{x > 0, y > 0}`, every mixture of
  one-sided derivatives has positive determinant (`det2_planar_pos`), so the frame map is
  injective (`planar_frameMap_eq_zero`); and the planar core is injective when `s` increases and
  `z` decreases (`injOn_planarCore`).
* **The slab band.** On `σ ∈ [2, 3]` the core is the slab itself. The frame map of a mixture
  `ω g + ζ Nf e₀ + r` of `t`-derivatives, the `σ`-derivative `κ Nf e₀` and the frame
  `w ↦ Nf (0, w)` is injective when `|v| + ‖z‖ ≤ C ‖v g + Nf z‖` and `C ‖r‖ < ω`
  (`slab_frame_eq_zero`). The margin at mixtures of one-sided slopes follows from the margin of
  short secants (`margin_of_mix`), since mixtures of one-sided slopes are short secants
  (`exists_secant_of_mix`).
-/

noncomputable section

open Set Metric Matrix

namespace TopComb

namespace InjMove

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-! ### Planar ends -/

/-- The determinant of two planar vectors. -/
def det2 (u w : ℝ × ℝ) : ℝ := u.1 * w.2 - u.2 * w.1

/-- The linear map `(x, y) ↦ x g + y n` of a plane. -/
def planeL (g n : V) : ℝ × ℝ →ₗ[ℝ] V :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight g + (LinearMap.snd ℝ ℝ ℝ).smulRight n

theorem planeL_apply (g n : V) (u : ℝ × ℝ) : planeL g n u = u.1 • g + u.2 • n := by
  simp [planeL]

/-- **Planar frame maps.** If `(a, b, z) ↦ a g + b n + E z` is injective, the frame map of two
planar vectors with nonzero determinant is injective. -/
theorem frameMap_planar {g n : V} {E : Z →L[ℝ] V}
    (hE : ∀ (a b : ℝ) (z : Z), a • g + b • n + E z = 0 → a = 0 ∧ b = 0 ∧ z = 0)
    {u w : ℝ × ℝ} (hdet : det2 u w ≠ 0) {v : ℝ × ℝ} {z : Z}
    (h : frameMap (planeL g n u) (planeL g n w) E v z = 0) : v = 0 ∧ z = 0 := by
  have e : frameMap (planeL g n u) (planeL g n w) E v z =
      (v.1 * u.1 + v.2 * w.1) • g + (v.1 * u.2 + v.2 * w.2) • n + E z := by
    simp only [frameMap, planeL_apply, smul_add, smul_smul, add_smul]; abel
  rw [e] at h
  obtain ⟨h1, h2, hz⟩ := hE _ _ _ h
  have hv1 : v.1 * det2 u w = 0 := by unfold det2; linear_combination w.2 * h1 - w.1 * h2
  have hv2 : v.2 * det2 u w = 0 := by unfold det2; linear_combination u.1 * h2 - u.2 * h1
  exact ⟨Prod.ext ((mul_eq_zero.1 hv1).resolve_right hdet)
    ((mul_eq_zero.1 hv2).resolve_right hdet), hz⟩

theorem mix_pos {x y θ : ℝ} (hx : 0 < x) (hy : 0 < y) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    0 < θ * x + (1 - θ) * y := by
  rcases eq_or_lt_of_le hθ.1 with h | h
  · rw [← h]; simpa using hy
  · nlinarith [mul_nonneg (sub_nonneg.2 hθ.2) hy.le]

theorem det2_pos {u w : ℝ × ℝ} (hu1 : 0 ≤ u.1) (hu2 : u.2 ≤ 0) (hw1 : 0 ≤ w.1) (hw2 : 0 < w.2)
    (h : 0 < u.1 ∨ (u.2 < 0 ∧ 0 < w.1)) : 0 < det2 u w := by
  unfold det2
  rcases h with h | ⟨h1, h2⟩
  · nlinarith [mul_nonneg (neg_nonneg.2 hu2) hw1]
  · nlinarith [mul_nonneg hu1 hw2.le]

/-- On a band the `t`-derivative of a rail surface mixes the slopes of its two rails. -/
theorem railS_band {n j : ℕ} (hj : j < n) (a : ℕ → ℕ → V) (k : ℕ) {σ : ℝ}
    (hσ : σ ∈ Icc (j : ℝ) (j + 1)) :
    railS n a k σ = a k j + (σ - j) • (a k (j + 1) - a k j) :=
  railW_band hj (fun i _ => a k i) 0 hσ

/-- The slopes of the planar rails on a piece: `r₀ = (0, -1)`, `r₂ = r₃` in `{x > 0, y ≤ 0}`,
`r₁` the midpoint of `r₀` and `r₂`. -/
def PlanarSlopes (r : ℕ → ℝ × ℝ) : Prop :=
  r 0 = (0, -1) ∧ 0 < (r 2).1 ∧ (r 2).2 ≤ 0 ∧ r 3 = r 2 ∧ r 1 = (1 / 2 : ℝ) • (r 0 + r 2)

/-- The planar rails at `t`: `R₂ - R₀` in `{x > 0, y > 0}`, `R₃ = R₂ + (0, 2μ)`, `R₁` the
midpoint of `R₀` and `R₂`. -/
def PlanarRails (R : ℕ → ℝ × ℝ) (μ : ℝ) : Prop :=
  0 < (R 2 - R 0).1 ∧ 0 < (R 2 - R 0).2 ∧ R 3 = R 2 + (0, 2 * μ) ∧
    R 1 = (1 / 2 : ℝ) • (R 0 + R 2)

theorem planar_slope {r : ℕ → ℕ → ℝ × ℝ} {k : ℕ} (hS : PlanarSlopes (r k)) {j : ℕ} (hj : j < 3)
    {σ : ℝ} (hσ : σ ∈ Icc (j : ℝ) (j + 1)) :
    0 ≤ (railS 3 r k σ).1 ∧ (railS 3 r k σ).2 ≤ 0 ∧ (0 < σ → 0 < (railS 3 r k σ).1) ∧
      (σ = 0 → (railS 3 r k σ).2 = -1) := by
  obtain ⟨h0, hx, hy, h3, h1⟩ := hS
  rw [railS_band hj r k hσ]
  obtain ⟨hσ1, hσ2⟩ := hσ
  interval_cases j
  · simp only [Nat.cast_zero, sub_zero, zero_add] at hσ1 hσ2 ⊢
    rw [h1, h0]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]
    refine ⟨by nlinarith, by nlinarith, fun h => by nlinarith, fun h => by subst h; ring⟩
  · simp only [Nat.cast_one] at hσ1 hσ2 ⊢
    rw [h1, h0]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]
    refine ⟨by nlinarith, by nlinarith, fun _ => by nlinarith, fun h => by linarith⟩
  · simp only [Nat.cast_ofNat] at hσ1 hσ2 ⊢
    rw [h3, sub_self, smul_zero, add_zero]
    exact ⟨hx.le, hy, fun _ => hx, fun h => by linarith⟩

theorem planar_diff {R : ℕ → ℝ × ℝ} {μ : ℝ} (hμ : 0 < μ) (hR : PlanarRails R μ) {j : ℕ}
    (hj : j < 3) :
    0 ≤ (R (j + 1) - R j).1 ∧ 0 < (R (j + 1) - R j).2 ∧ (j = 0 → 0 < (R (j + 1) - R j).1) := by
  obtain ⟨hx, hy, h3, h1⟩ := hR
  simp only [Prod.fst_sub, Prod.snd_sub] at hx hy
  interval_cases j
  · rw [h1]
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    refine ⟨by linarith, by linarith, fun _ => by linarith⟩
  · rw [h1]
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    refine ⟨by linarith, by linarith, fun h => absurd h one_ne_zero⟩
  · rw [h3]
    simp only [add_sub_cancel_left]
    refine ⟨le_rfl, by linarith, fun h => absurd h (by norm_num)⟩

/-- **The planar condition.** At a point of the planar region every mixture of one-sided
`t`-derivatives and every mixture of `σ`-derivatives have positive determinant. -/
theorem det2_planar_pos {r : ℕ → ℕ → ℝ × ℝ} {R : ℕ → ℝ × ℝ} {μ : ℝ} (hμ : 0 < μ) {k k' : ℕ}
    (hk : PlanarSlopes (r k)) (hk' : PlanarSlopes (r k')) (hR : PlanarRails R μ) {j j' : ℕ}
    (hj : j < 3) (hj' : j' < 3) {σ : ℝ} (hσ : σ ∈ Icc (j : ℝ) (j + 1) ∩ Icc (j' : ℝ) (j' + 1))
    {θ θ' : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hθ' : θ' ∈ Icc (0 : ℝ) 1) :
    0 < det2 (θ • railS 3 r k σ + (1 - θ) • railS 3 r k' σ)
      (θ' • (R (j + 1) - R j) + (1 - θ') • (R (j' + 1) - R j')) := by
  obtain ⟨a1, a2, a3, a4⟩ := planar_slope hk hj hσ.1
  obtain ⟨b1, b2, b3, b4⟩ := planar_slope hk' hj hσ.1
  obtain ⟨c1, c2, c3⟩ := planar_diff hμ hR hj
  obtain ⟨d1, d2, d3⟩ := planar_diff hμ hR hj'
  obtain ⟨hθ0, hθ1⟩ := hθ
  obtain ⟨hθ'0, hθ'1⟩ := hθ'
  have h1θ : 0 ≤ 1 - θ := by linarith
  have h1θ' : 0 ≤ 1 - θ' := by linarith
  refine det2_pos ?_ ?_ ?_ ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; positivity
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; positivity
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; exact mix_pos c2 d2 ⟨hθ'0, hθ'1⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rcases (hσ.1.1.trans' (Nat.cast_nonneg j)).lt_or_eq with hpos | h0
    · left; exact mix_pos (a3 hpos) (b3 hpos) ⟨hθ0, hθ1⟩
    · right
      have hj0 : j = 0 := by
        have h := hσ.1.1; rw [← h0] at h; exact Nat.le_zero.1 (by exact_mod_cast h)
      have hj0' : j' = 0 := by
        have h := hσ.2.1; rw [← h0] at h; exact Nat.le_zero.1 (by exact_mod_cast h)
      subst hj0 hj0'
      refine ⟨by rw [a4 h0.symm, b4 h0.symm]; linarith, by nlinarith [c3 rfl]⟩

theorem railS_map {n : ℕ} (L : ℝ × ℝ →ₗ[ℝ] V) (r : ℕ → ℕ → ℝ × ℝ) (k : ℕ) (σ : ℝ) :
    railS n (fun k i => L (r k i)) k σ = L (railS n r k σ) := by
  simp [railS, map_sum, map_smul]

theorem railU_affine (X : V) (L : ℝ × ℝ →ₗ[ℝ] V) (R : ℕ → ℝ → ℝ × ℝ) (j : ℕ) (t : ℝ) :
    railU (fun i t => X + L (R i t)) j t = L (railU R j t) := by
  simp [railU, map_sub]

/-- A point of `[0, n]` lies on some band `[j, j + 1]`, `j < n`. -/
theorem exists_band {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) n) :
    ∃ j < n, σ ∈ Icc (j : ℝ) (j + 1) := by
  obtain ⟨j, hj, h⟩ := exists_piece (τ := fun j : ℕ => (j : ℝ)) hn (by simpa using hσ)
  exact ⟨j, hj, by simpa using h⟩

/-- The rail surface of an affine image of planar rails. -/
theorem railW_affine {n : ℕ} (hn : 0 < n) (X : V) (L : ℝ × ℝ →ₗ[ℝ] V) (R : ℕ → ℝ → ℝ × ℝ)
    {b : ℝ × ℝ} (hb : b.2 ∈ Icc (0 : ℝ) n) :
    railW n (fun i t => X + L (R i t)) b = X + L (railW n R b) := by
  obtain ⟨j, hj, hσ⟩ := exists_band hn hb
  have e1 := railW_band hj (fun i t => X + L (R i t)) b.1 hσ
  have e2 := railW_band hj R b.1 hσ
  rw [show (b.1, b.2) = b from rfl] at e1 e2
  rw [e1, e2, railU_affine, railU, map_add, map_smul]
  abel

/-- **The planar condition**, in the form of `injOn_railTube`: for planar rails `A_i = Π ∘ R_i`,
`Π(x, y) = X + x g + y n`, with planar slopes on the pieces `k, k'` of `t`, the frame map of the
mixtures with a frame `E` complementary to the plane is injective. -/
theorem planar_frameMap_eq_zero {g n X : V} {E : Z →L[ℝ] V}
    (hE : ∀ (a b : ℝ) (z : Z), a • g + b • n + E z = 0 → a = 0 ∧ b = 0 ∧ z = 0)
    {r : ℕ → ℕ → ℝ × ℝ} {R : ℕ → ℝ → ℝ × ℝ} {μ : ℝ} (hμ : 0 < μ) {k k' : ℕ}
    (hk : PlanarSlopes (r k)) (hk' : PlanarSlopes (r k')) {t : ℝ}
    (hR : PlanarRails (fun i => R i t) μ) {j j' : ℕ} (hj : j < 3) (hj' : j' < 3) {σ : ℝ}
    (hσ : σ ∈ Icc (j : ℝ) (j + 1) ∩ Icc (j' : ℝ) (j' + 1)) {θ θ' : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hθ' : θ' ∈ Icc (0 : ℝ) 1) {v : ℝ × ℝ} {z : Z}
    (h : frameMap (θ • railS 3 (fun k i => planeL g n (r k i)) k σ +
        (1 - θ) • railS 3 (fun k i => planeL g n (r k i)) k' σ)
      (θ' • railU (fun i t => X + planeL g n (R i t)) j t +
        (1 - θ') • railU (fun i t => X + planeL g n (R i t)) j' t) E v z = 0) :
    v = 0 ∧ z = 0 := by
  rw [railS_map, railS_map, railU_affine, railU_affine, ← map_smul, ← map_smul, ← map_add,
    ← map_smul, ← map_smul, ← map_add] at h
  exact frameMap_planar hE (det2_planar_pos hμ hk hk' hR hj hj' hσ hθ hθ').ne' h

section Core

variable {R : ℕ → ℝ → ℝ × ℝ} {I : Set ℝ} {s z : ℝ → ℝ} {μ : ℝ}

/-- The planar core on the ruled part `σ ∈ [0, 2]`. -/
theorem planarCore_low (hR0 : ∀ t ∈ I, R 0 t = (0, -t)) (hR2 : ∀ t ∈ I, R 2 t = (s t, z t))
    (hR1 : ∀ t ∈ I, R 1 t = (1 / 2 : ℝ) • (R 0 t + R 2 t)) {t : ℝ} (ht : t ∈ I) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 2) :
    railW 3 R (t, σ) = ((σ / 2) * s t, -t + (σ / 2) * (z t + t)) := by
  rcases le_total σ 1 with h1 | h1
  · rw [railW_band (j := 0) (by norm_num) R t (by simpa using ⟨hσ.1, h1⟩), railU, hR1 t ht,
      hR0 t ht, hR2 t ht]
    ext <;> simp <;> ring
  · rw [railW_band (j := 1) (by norm_num) R t (by norm_num; exact ⟨h1, hσ.2⟩), railU,
      hR1 t ht, hR0 t ht, hR2 t ht]
    ext <;> simp <;> ring

/-- The planar core on the slab band `σ ∈ [2, 3]`. -/
theorem planarCore_high (hR2 : ∀ t ∈ I, R 2 t = (s t, z t))
    (hR3 : ∀ t ∈ I, R 3 t = (s t, z t + 2 * μ)) {t : ℝ} (ht : t ∈ I) {σ : ℝ}
    (hσ : σ ∈ Icc (2 : ℝ) 3) :
    railW 3 R (t, σ) = (s t, z t + 2 * μ * (σ - 2)) := by
  rw [railW_band (j := 2) (by norm_num) R t (by norm_num; exact hσ), railU, hR3 t ht, hR2 t ht]
  ext <;> simp; ring

/-- Two ruled segments `[R₀ t, R₂ t]` at `t < t'` do not meet. -/
theorem planarCore_key (hs : StrictMonoOn s I) (hs0 : ∀ t ∈ I, 0 < s t) (hz : AntitoneOn z I)
    (hzt : ∀ t ∈ I, 0 < z t + t) {t t' : ℝ} (ht : t ∈ I) (ht' : t' ∈ I) (htt : t < t')
    {l l' : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (he : l * s t = l' * s t') :
    -t' + l' * (z t' + t') < -t + l * (z t + t) := by
  have h1 := hs ht ht' htt
  have h2 := hz ht ht' htt.le
  have h3 := hzt t' ht'
  have h4 := hs0 t ht
  have h5 := hs0 t' ht'
  -- multiply by `s t'`
  suffices hD : 0 < s t' * (-t + l * (z t + t)) - s t' * (-t' + l' * (z t' + t')) by
    by_contra hc
    push Not at hc
    nlinarith
  have e : s t' * (-t + l * (z t + t)) - s t' * (-t' + l' * (z t' + t')) =
      (1 - l) * s t' * (t' - t) + l * (s t' * (z t + t') - s t * (z t' + t')) := by
    linear_combination (z t' + t') * he
  rw [e]
  have h6 : (s t' - s t) * (z t' + t') ≤ s t' * (z t + t') - s t * (z t' + t') := by nlinarith
  have h7 : 0 < (s t' - s t) * (z t' + t') := mul_pos (by linarith) h3
  rcases eq_or_lt_of_le hl.2 with hl1 | hl1
  · rw [hl1]; nlinarith
  · have : 0 < (1 - l) * s t' * (t' - t) := by
      have := sub_pos.2 hl1; have := sub_pos.2 htt; positivity
    nlinarith [hl.1]

/-- **The planar core is injective.** -/
theorem injOn_planarCore (hR0 : ∀ t ∈ I, R 0 t = (0, -t)) (hR2 : ∀ t ∈ I, R 2 t = (s t, z t))
    (hR3 : ∀ t ∈ I, R 3 t = (s t, z t + 2 * μ))
    (hR1 : ∀ t ∈ I, R 1 t = (1 / 2 : ℝ) • (R 0 t + R 2 t)) (hμ : 0 < μ)
    (hs : StrictMonoOn s I) (hs0 : ∀ t ∈ I, 0 < s t) (hz : AntitoneOn z I)
    (hzt : ∀ t ∈ I, 0 < z t + t) : InjOn (railW 3 R) (I ×ˢ Icc (0 : ℝ) 3) := by
  have key : ∀ {t t'}, t ∈ I → t' ∈ I → t < t' → ∀ {l l' : ℝ}, l ∈ Icc (0 : ℝ) 1 →
      l' ∈ Icc (0 : ℝ) 1 → l * s t = l' * s t' → -t' + l' * (z t' + t') < -t + l * (z t + t) :=
    fun {_ _} ht ht' htt {_ _} hl _ he => planarCore_key hs hs0 hz hzt ht ht' htt hl he
  have hl : ∀ σ ∈ Icc (0 : ℝ) 2, σ / 2 ∈ Icc (0 : ℝ) 1 := fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  -- a low point and a high point
  have mixed : ∀ t ∈ I, ∀ t' ∈ I, ∀ σ ∈ Icc (0 : ℝ) 2, ∀ σ' ∈ Icc (2 : ℝ) 3,
      railW 3 R (t, σ) = railW 3 R (t', σ') → t = t' ∧ σ = σ' := by
    intro t ht t' ht' σ hσ σ' hσ' he
    rw [planarCore_low hR0 hR2 hR1 ht hσ, planarCore_high hR2 hR3 ht' hσ', Prod.mk.injEq] at he
    obtain ⟨e1, e2⟩ := he
    have hst := hs0 t ht
    rcases lt_trichotomy t t' with h | h | h
    · have := hs ht ht' h
      have : σ / 2 * s t ≤ s t := mul_le_of_le_one_left hst.le (hl σ hσ).2
      linarith
    · subst h
      have hσ2 : σ / 2 = 1 := by
        have := mul_right_cancel₀ hst.ne' (e1.trans (one_mul _).symm); exact this
      have : σ = 2 := by linarith
      subst this
      refine ⟨rfl, ?_⟩
      have : 2 * μ * (σ' - 2) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · linarith
    · have := key ht' ht h (l := 1) (l' := σ / 2) ⟨zero_le_one, le_rfl⟩ (hl σ hσ)
        (by rw [one_mul]; exact e1.symm)
      have : 0 ≤ 2 * μ * (σ' - 2) := by nlinarith [hσ'.1]
      linarith
  rintro ⟨t, σ⟩ ⟨ht, hσ⟩ ⟨t', σ'⟩ ⟨ht', hσ'⟩ he
  simp only at ht hσ ht' hσ' he ⊢
  rcases le_total σ 2 with h1 | h1 <;> rcases le_total σ' 2 with h2 | h2
  · rw [planarCore_low hR0 hR2 hR1 ht ⟨hσ.1, h1⟩, planarCore_low hR0 hR2 hR1 ht' ⟨hσ'.1, h2⟩,
      Prod.mk.injEq] at he
    obtain ⟨e1, e2⟩ := he
    rcases lt_trichotomy t t' with h | h | h
    · exact absurd e2 (key ht ht' h (hl σ ⟨hσ.1, h1⟩) (hl σ' ⟨hσ'.1, h2⟩) e1).ne'
    · subst h
      have := mul_right_cancel₀ (hs0 t ht).ne' e1
      rw [Prod.mk.injEq]; exact ⟨rfl, by linarith⟩
    · exact absurd e2 (key ht' ht h (hl σ' ⟨hσ'.1, h2⟩) (hl σ ⟨hσ.1, h1⟩) e1.symm).ne
  · obtain ⟨rfl, rfl⟩ := mixed t ht t' ht' σ ⟨hσ.1, h1⟩ σ' ⟨h2, hσ'.2⟩ he; rfl
  · obtain ⟨rfl, rfl⟩ := mixed t' ht' t ht σ' ⟨hσ'.1, h2⟩ σ ⟨h1, hσ.2⟩ he.symm; rfl
  · rw [planarCore_high hR2 hR3 ht ⟨h1, hσ.2⟩, planarCore_high hR2 hR3 ht' ⟨h2, hσ'.2⟩,
      Prod.mk.injEq] at he
    obtain ⟨e1, e2⟩ := he
    have htt : t = t' := hs.injOn ht ht' e1
    subst htt
    have : 2 * μ * (σ - σ') = 0 := by linarith
    rw [Prod.mk.injEq]
    exact ⟨rfl, by rcases mul_eq_zero.1 this with h0 | h0 <;> linarith⟩

end Core

/-! ### The slab band -/

section Slab

variable {d p' : ℕ}

/-- `w ↦ (0, w)`. -/
def consZero (p' : ℕ) : (Fin p' → ℝ) →ₗ[ℝ] (Fin (p' + 1) → ℝ) where
  toFun w := Fin.cons 0 w
  map_add' w w' := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' r w := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- The frame of the slab: the last `p'` columns of `N`, `w ↦ N (0, w)`. -/
def tailFrame (N : Matrix (Fin d) (Fin (p' + 1)) ℝ) : (Fin p' → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap ((Matrix.toLin' N).comp (consZero p'))

theorem tailFrame_apply (N : Matrix (Fin d) (Fin (p' + 1)) ℝ) (w : Fin p' → ℝ) :
    tailFrame N w = N *ᵥ Fin.cons 0 w := rfl

theorem cons_eq_single_add (a : ℝ) (w : Fin p' → ℝ) :
    (Fin.cons a w : Fin (p' + 1) → ℝ) = a • Pi.single 0 1 + Fin.cons 0 w := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- **The slab condition.** If `|v| + ‖z‖ ≤ C ‖v g + N z‖`, `κ ≠ 0` and `C ‖r‖ < 1`, the frame
map of `g + ζ N e₀ + r`, `κ N e₀` and the last columns of `N` is injective. -/
theorem slab_frame_eq_zero {g : Fin d → ℝ} {N : Matrix (Fin d) (Fin (p' + 1)) ℝ} {C : ℝ}
    (hmar : ∀ (v : ℝ) (z : Fin (p' + 1) → ℝ), |v| + ‖z‖ ≤ C * ‖v • g + N *ᵥ z‖)
    {ζ κ : ℝ} (hκ : κ ≠ 0) {r : Fin d → ℝ} (hr : C * ‖r‖ < 1) {v : ℝ × ℝ} {w : Fin p' → ℝ}
    (h : frameMap (g + ζ • (N *ᵥ Pi.single 0 1) + r) (κ • (N *ᵥ Pi.single 0 1)) (tailFrame N) v w
      = 0) : v = 0 ∧ w = 0 := by
  set a := v.1 * ζ + v.2 * κ with ha
  have e : frameMap (g + ζ • (N *ᵥ Pi.single 0 1) + r) (κ • (N *ᵥ Pi.single 0 1)) (tailFrame N)
      v w = (v.1 • g + N *ᵥ Fin.cons a w) + v.1 • r := by
    rw [cons_eq_single_add, mulVec_add, mulVec_smul, frameMap, tailFrame_apply, ha]
    simp only [smul_add, smul_smul, add_smul]
    abel
  rw [e] at h
  have hm := hmar v.1 (Fin.cons a w)
  rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_smul, Real.norm_eq_abs] at hm
  have hv1 : v.1 = 0 := by
    by_contra hne
    have hpos : 0 < |v.1| := abs_pos.2 hne
    have : C * (|v.1| * ‖r‖) < |v.1| := by nlinarith
    nlinarith [norm_nonneg (Fin.cons a w : Fin (p' + 1) → ℝ)]
  rw [hv1, abs_zero, zero_mul, mul_zero, zero_add] at hm
  have hc : (Fin.cons a w : Fin (p' + 1) → ℝ) = 0 := norm_le_zero_iff.1 hm
  have ha0 : a = 0 := by simpa using congrFun hc 0
  have hw : w = 0 := by
    have := congrArg Fin.tail hc; rwa [Fin.tail_cons] at this
  rw [ha, hv1, zero_mul, zero_add] at ha0
  exact ⟨Prod.ext hv1 ((mul_eq_zero.1 ha0).resolve_right hκ), hw⟩

/-- **The slab band condition**, in the form of `injOn_railTube`: on `σ ∈ [2, 3]` the rails are
`A₂ t = β (s t) + z₂ e₀'` and `A₃ t = A₂ t + 2μ e₀'` with `e₀' = Nt e₀`, and their slopes on the
pieces `k, k'` of `t` are `B κ + ζ κ e₀' + z₂ n κ` and `… + 2μ n κ`. If the mixtures of the `B κ`
have the margin `C` against `Nt` and `C (|z₂| + 2μ) L < 1` (`‖n κ‖ ≤ L`), the frame map with the
frame `tailFrame Nt` is injective. -/
theorem slab_frameMap_eq_zero {A : ℕ → ℝ → Fin d → ℝ} {a : ℕ → ℕ → Fin d → ℝ}
    {Nt : Matrix (Fin d) (Fin (p' + 1)) ℝ} {t μ C L z₂ : ℝ} {k k' : ℕ} {B n : ℕ → Fin d → ℝ}
    {ζ : ℕ → ℝ} (hμ : 0 < μ)
    (hA : A 3 t - A 2 t = (2 * μ) • (Nt *ᵥ Pi.single 0 1))
    (ha : ∀ κ, κ = k ∨ κ = k' → a κ 2 = B κ + ζ κ • (Nt *ᵥ Pi.single 0 1) + z₂ • n κ ∧
      a κ 3 = a κ 2 + (2 * μ) • n κ ∧ ‖n κ‖ ≤ L)
    (hsmall : C * ((|z₂| + 2 * μ) * L) < 1) {σ θ θ' : ℝ} (hσ : σ ∈ Icc (2 : ℝ) 3)
    (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hmar : ∀ (v : ℝ) (z : Fin (p' + 1) → ℝ),
      |v| + ‖z‖ ≤ C * ‖v • (θ • B k + (1 - θ) • B k') + Nt *ᵥ z‖)
    {v : ℝ × ℝ} {w : Fin p' → ℝ}
    (h : frameMap (θ • railS 3 a k σ + (1 - θ) • railS 3 a k' σ)
      (θ' • railU A 2 t + (1 - θ') • railU A 2 t) (tailFrame Nt) v w = 0) : v = 0 ∧ w = 0 := by
  have hσ2 : σ ∈ Icc ((2 : ℕ) : ℝ) ((2 : ℕ) + 1) := by norm_num; exact hσ
  obtain ⟨hk2, hk3, hkL⟩ := ha k (.inl rfl)
  obtain ⟨hk2', hk3', hkL'⟩ := ha k' (.inr rfl)
  set e := Nt *ᵥ Pi.single 0 1 with he
  set q := z₂ + 2 * μ * (σ - 2) with hq
  have hS : ∀ κ, a κ 2 = B κ + ζ κ • e + z₂ • n κ → a κ 3 = a κ 2 + (2 * μ) • n κ →
      railS 3 a κ σ = B κ + ζ κ • e + q • n κ := by
    intro κ h2 h3
    rw [railS_band (by norm_num) a κ hσ2, h3, add_sub_cancel_left, h2, hq]
    simp only [Nat.cast_ofNat, smul_smul, add_smul]
    module
  rw [hS k hk2 hk3, hS k' hk2' hk3'] at h
  have hU : θ' • railU A 2 t + (1 - θ') • railU A 2 t = (2 * μ) • e := by
    rw [← add_smul, add_sub_cancel, one_smul, railU, hA]
  rw [hU] at h
  set r := q • (θ • n k + (1 - θ) • n k') with hr
  have e1 : θ • (B k + ζ k • e + q • n k) + (1 - θ) • (B k' + ζ k' • e + q • n k') =
      (θ • B k + (1 - θ) • B k') + (θ * ζ k + (1 - θ) * ζ k') • e + r := by
    rw [hr]; module
  rw [e1] at h
  refine slab_frame_eq_zero hmar (by positivity) ?_ h
  have hq' : |q| ≤ |z₂| + 2 * μ := by
    rw [hq]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_of_nonneg (by nlinarith [hσ.1])]
    nlinarith [hσ.2]
  have hnr : ‖θ • n k + (1 - θ) • n k'‖ ≤ L := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ.1, Real.norm_of_nonneg (sub_nonneg.2 hθ.2)]
    nlinarith [hθ.1, hθ.2]
  have hrb : ‖r‖ ≤ (|z₂| + 2 * μ) * L := by
    rw [hr, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hq' hnr (norm_nonneg _) (by positivity)
  have hC : 0 ≤ C := by
    have := hmar 0 (Pi.single 0 1)
    by_contra hneg
    push Not at hneg
    have h1 : (0 : ℝ) < ‖(Pi.single 0 1 : Fin (p' + 1) → ℝ)‖ :=
      norm_pos_iff.2 (by simp [Pi.single_eq_zero_iff])
    rw [abs_zero, zero_add] at this
    have := mul_nonpos_of_nonpos_of_nonneg hneg.le
      (norm_nonneg ((0 : ℝ) • (θ • B k + (1 - θ) • B k') + Nt *ᵥ Pi.single 0 1))
    linarith
  calc C * ‖r‖ ≤ C * ((|z₂| + 2 * μ) * L) := mul_le_mul_of_nonneg_left hrb hC
    _ < 1 := hsmall

end Slab

/-! ### Mixtures of one-sided slopes are short secants -/

section Mix

variable {τ : ℕ → ℝ} {N : ℕ} {g : ℝ}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Pieces meeting at a point are equal or adjacent. -/
theorem piece_adj (hg : 0 < g) (hgap : ∀ k < N, g ≤ τ (k + 1) - τ k) {k k' : ℕ} (hk' : k' < N)
    (hkk : k < k') {t : ℝ} (ht : t ∈ Icc (τ k) (τ (k + 1))) (ht' : t ∈ Icc (τ k') (τ (k' + 1))) :
    k' = k + 1 ∧ t = τ (k + 1) := by
  rcases eq_or_lt_of_le (show k + 1 ≤ k' by omega) with h | h
  · subst h; exact ⟨rfl, le_antisymm ht.2 ht'.1⟩
  · have h2 := tau_mono hgap hg (show k + 2 ≤ k' by omega) hk'.le
    have := hgap (k + 1) (by omega)
    linarith [ht.2, ht'.1]

/-- **Mixtures of one-sided slopes are short secants.** -/
theorem exists_secant_of_mix {f : ℝ → V} {S : ℕ → V} (hg : 0 < g)
    (hgap : ∀ k < N, g ≤ τ (k + 1) - τ k)
    (hf : ∀ k < N, ∀ x ∈ Icc (τ k) (τ (k + 1)), f x = f (τ k) + (x - τ k) • S k)
    {k k' : ℕ} (hk : k < N) (hk' : k' < N) {t : ℝ} (ht : t ∈ Icc (τ k) (τ (k + 1)))
    (ht' : t ∈ Icc (τ k') (τ (k' + 1))) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {h : ℝ} (hh : 0 < h)
    (hhg : 2 * h ≤ g) :
    ∃ t₁ t₂, t₁ ∈ Icc (τ 0) (τ N) ∧ t₂ ∈ Icc (τ 0) (τ N) ∧ t₂ - t₁ = h ∧ |t₁ - t| ≤ h ∧
      |t₂ - t| ≤ h ∧ f t₂ - f t₁ = h • (θ • S k + (1 - θ) • S k') := by
  have hR : ∀ κ < N, Icc (τ κ) (τ (κ + 1)) ⊆ Icc (τ 0) (τ N) := fun κ hκ x hx =>
    ⟨(tau_mono hgap hg (Nat.zero_le κ) hκ.le).trans hx.1,
      hx.2.trans (tau_mono hgap hg (by omega) le_rfl)⟩
  have hsec : ∀ κ < N, ∀ x ∈ Icc (τ κ) (τ (κ + 1)), ∀ y ∈ Icc (τ κ) (τ (κ + 1)),
      f y - f x = (y - x) • S κ := fun κ hκ x hx y hy => by
    rw [hf κ hκ x hx, hf κ hκ y hy, add_sub_add_left_eq_sub, ← sub_smul]
    congr 1; ring
  obtain ⟨hθ0, hθ1⟩ := hθ
  rcases lt_trichotomy k k' with hkk | rfl | hkk
  · obtain ⟨rfl, rfl⟩ := piece_adj hg hgap hk' hkk ht ht'
    have hg1 := hgap k hk
    have hg2 := hgap (k + 1) hk'
    have h1 : τ (k + 1) - θ * h ∈ Icc (τ k) (τ (k + 1)) := ⟨by nlinarith, by nlinarith⟩
    have h2 : τ (k + 1) + (1 - θ) * h ∈ Icc (τ (k + 1)) (τ (k + 1 + 1)) :=
      ⟨by nlinarith, by nlinarith⟩
    refine ⟨_, _, hR k hk h1, hR _ hk' h2, by ring, by
      rw [abs_le]; constructor <;> nlinarith, by rw [abs_le]; constructor <;> nlinarith, ?_⟩
    rw [show f (τ (k + 1) + (1 - θ) * h) - f (τ (k + 1) - θ * h) =
        (f (τ (k + 1) + (1 - θ) * h) - f (τ (k + 1))) + (f (τ (k + 1)) - f (τ (k + 1) - θ * h))
        by abel, hsec _ hk' _ ⟨le_rfl, by linarith⟩ _ h2, hsec k hk _ h1 _ ⟨by linarith, le_rfl⟩]
    simp only [smul_add, smul_smul]
    rw [add_comm]; congr 1 <;> congr 1 <;> ring
  · have hg1 := hgap k hk
    rcases le_total (t + h) (τ (k + 1)) with h1 | h1
    · refine ⟨t, t + h, hR k hk ht, hR k hk ⟨by linarith [ht.1], h1⟩, by ring, by simp [hh.le],
        by rw [add_sub_cancel_left, abs_of_pos hh], ?_⟩
      rw [hsec k hk _ ht _ ⟨by linarith [ht.1], h1⟩, ← add_smul, add_sub_cancel, one_smul]
      congr 1; ring
    · have h2 : t - h ∈ Icc (τ k) (τ (k + 1)) := ⟨by linarith, by linarith [ht.2]⟩
      refine ⟨t - h, t, hR k hk h2, hR k hk ht, by ring, by
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos hh], by simp [hh.le], ?_⟩
      rw [hsec k hk _ h2 _ ht, ← add_smul, add_sub_cancel, one_smul]
      congr 1; ring
  · obtain ⟨rfl, rfl⟩ := piece_adj hg hgap hk hkk ht' ht
    have hg1 := hgap k' hk'
    have hg2 := hgap (k' + 1) hk
    have h1 : τ (k' + 1) - (1 - θ) * h ∈ Icc (τ k') (τ (k' + 1)) := ⟨by nlinarith, by nlinarith⟩
    have h2 : τ (k' + 1) + θ * h ∈ Icc (τ (k' + 1)) (τ (k' + 1 + 1)) :=
      ⟨by nlinarith, by nlinarith⟩
    refine ⟨_, _, hR k' hk' h1, hR _ hk h2, by ring, by
      rw [abs_le]; constructor <;> nlinarith, by rw [abs_le]; constructor <;> nlinarith, ?_⟩
    rw [show f (τ (k' + 1) + θ * h) - f (τ (k' + 1) - (1 - θ) * h) =
        (f (τ (k' + 1) + θ * h) - f (τ (k' + 1))) + (f (τ (k' + 1)) - f (τ (k' + 1) - (1 - θ) * h))
        by abel, hsec _ hk _ ⟨le_rfl, by linarith⟩ _ h2, hsec k' hk' _ h1 _ ⟨by linarith, le_rfl⟩]
    simp only [smul_add, smul_smul]
    congr 1 <;> congr 1 <;> ring

/-- **Margins at mixtures of one-sided slopes.** If short secants of `β` have the margin `CS`
against `Nf` at their far end (`InjMove.exists_slab`), `Nf` is Lipschitz, and `β (s₀ + ω t)` is
affine with slope `B k` on the pieces, then every mixture of the slopes at `t` has the margin
`2 CS max 1 ω⁻¹` against `Nf (s₀ + ω t)`. -/
theorem margin_of_mix {d p : ℕ} {β : ℝ → Fin d → ℝ} {Nf : ℝ → Matrix (Fin d) (Fin p) ℝ}
    {ρS CS LN : ℝ} (hρS : 0 < ρS) (hCS : 0 ≤ CS) (hLN : 0 ≤ LN)
    (hNL : ∀ s s' z, ‖Nf s *ᵥ z - Nf s' *ᵥ z‖ ≤ LN * |s - s'| * ‖z‖)
    (hsec : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, |s - s'| < ρS → ∃ g' : Fin d → ℝ,
      β s' - β s = (s' - s) • g' ∧
        ∀ (v : ℝ) (z : Fin p → ℝ), |v| + ‖z‖ ≤ CS * ‖v • g' + Nf s' *ᵥ z‖)
    {s₀ ω : ℝ} (hω : 0 < ω) {B : ℕ → Fin d → ℝ} (hg : 0 < g)
    (hgap : ∀ k < N, g ≤ τ (k + 1) - τ k)
    (hsI : ∀ t ∈ Icc (τ 0) (τ N), s₀ + ω * t ∈ Icc (0 : ℝ) 1)
    (hB : ∀ k < N, ∀ x ∈ Icc (τ k) (τ (k + 1)),
      β (s₀ + ω * x) = β (s₀ + ω * τ k) + (x - τ k) • B k)
    {k k' : ℕ} (hk : k < N) (hk' : k' < N) {t : ℝ} (ht : t ∈ Icc (τ k) (τ (k + 1)))
    (ht' : t ∈ Icc (τ k') (τ (k' + 1))) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (v : ℝ)
    (z : Fin p → ℝ) :
    |v| + ‖z‖ ≤ 2 * CS * max 1 ω⁻¹ * ‖v • (θ • B k + (1 - θ) • B k') + Nf (s₀ + ω * t) *ᵥ z‖ := by
  set h := min (g / 2) (min (ρS / (2 * ω)) (1 / (2 * (CS * LN * ω + 1)))) with hhdef
  have hK : 0 < CS * LN * ω + 1 := by positivity
  have hh : 0 < h := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hhg : 2 * h ≤ g := by
    have := min_le_left (g / 2) (min (ρS / (2 * ω)) (1 / (2 * (CS * LN * ω + 1)))); linarith
  have hhρ : ω * h < ρS := by
    have h1 : h ≤ ρS / (2 * ω) := (min_le_right _ _).trans (min_le_left _ _)
    calc ω * h ≤ ω * (ρS / (2 * ω)) := by gcongr
      _ = ρS / 2 := by field_simp
      _ < ρS := by linarith
  have hhL : CS * (LN * (ω * h)) ≤ 1 / 2 := by
    have h1 : h ≤ 1 / (2 * (CS * LN * ω + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : h * (2 * (CS * LN * ω + 1)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_nonneg (mul_nonneg hCS hLN) hω.le]
  obtain ⟨t₁, t₂, ht₁, ht₂, h21, -, h2t, hf⟩ := exists_secant_of_mix (f := fun x => β (s₀ + ω * x))
    hg hgap hB hk hk' ht ht' hθ hh hhg
  have hs₁ := hsI t₁ ht₁
  have hs₂ := hsI t₂ ht₂
  obtain ⟨g', hg', hmar⟩ := hsec _ hs₁ _ hs₂ (by
    rw [show s₀ + ω * t₁ - (s₀ + ω * t₂) = -(ω * h) by rw [← h21]; ring, abs_neg,
      abs_of_pos (by positivity)]
    exact hhρ)
  -- the secant direction
  have hg'mix : ω • g' = θ • B k + (1 - θ) • B k' := by
    have e : (h : ℝ) • (ω • g') = h • (θ • B k + (1 - θ) • B k') := by
      rw [← hf]; show (h : ℝ) • (ω • g') = β (s₀ + ω * t₂) - β (s₀ + ω * t₁)
      rw [hg', smul_smul]
      congr 1; rw [← h21]; ring
    exact smul_right_injective _ hh.ne' e
  have hm := hmar (v * ω) z
  rw [mul_smul, hg'mix] at hm
  have hNz : ‖Nf (s₀ + ω * t₂) *ᵥ z - Nf (s₀ + ω * t) *ᵥ z‖ ≤ LN * (ω * h) * ‖z‖ := by
    refine (hNL _ _ z).trans ?_
    gcongr
    rw [show s₀ + ω * t₂ - (s₀ + ω * t) = ω * (t₂ - t) by ring, abs_mul, abs_of_pos hω]
    exact mul_le_mul_of_nonneg_left h2t hω.le
  set X := v • (θ • B k + (1 - θ) • B k') + Nf (s₀ + ω * t) *ᵥ z with hX
  have h3 : ‖v • (θ • B k + (1 - θ) • B k') + Nf (s₀ + ω * t₂) *ᵥ z‖ ≤
      ‖X‖ + LN * (ω * h) * ‖z‖ := by
    calc _ = ‖X + (Nf (s₀ + ω * t₂) *ᵥ z - Nf (s₀ + ω * t) *ᵥ z)‖ := by rw [hX]; congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl hNz)
  have h4 : |v * ω| + ‖z‖ ≤ CS * ‖X‖ + 1 / 2 * ‖z‖ := by
    calc |v * ω| + ‖z‖ ≤ CS * (‖X‖ + LN * (ω * h) * ‖z‖) :=
          hm.trans (mul_le_mul_of_nonneg_left h3 hCS)
      _ = CS * ‖X‖ + CS * (LN * (ω * h)) * ‖z‖ := by ring
      _ ≤ CS * ‖X‖ + 1 / 2 * ‖z‖ := by gcongr
  rw [abs_mul, abs_of_pos hω] at h4
  have hM1 : 1 ≤ max 1 ω⁻¹ := le_max_left _ _
  have hM2 : |v| ≤ max 1 ω⁻¹ * (|v| * ω) := by
    calc |v| = ω⁻¹ * (|v| * ω) := by field_simp
      _ ≤ max 1 ω⁻¹ * (|v| * ω) := by gcongr; exact le_max_right _ _
  have hz : ‖z‖ ≤ max 1 ω⁻¹ * ‖z‖ := le_mul_of_one_le_left (norm_nonneg _) hM1
  calc |v| + ‖z‖ ≤ max 1 ω⁻¹ * (|v| * ω + ‖z‖) := by nlinarith
    _ ≤ max 1 ω⁻¹ * (2 * (CS * ‖X‖)) := by
        gcongr
        nlinarith [norm_nonneg z, abs_nonneg v]
    _ = 2 * CS * max 1 ω⁻¹ * ‖X‖ := by ring

/-- **Slopes of the slab rails.** On a piece where `β ∘ s`, `m` (the first column of the frame
along the path) and the depth `z₂` are affine with slopes `B`, `n`, `ζ`, and `z₂` or `m` is
constant, the rail `β ∘ s + z₂ m` is affine with slope `B + ζ m(t) + z₂(t) n`, for every `t` of the
piece. -/
theorem slab_rail_piece {d : ℕ} {f m : ℝ → Fin d → ℝ} {z₂ : ℝ → ℝ} {a b ζ : ℝ}
    {B n : Fin d → ℝ} (hζn : ζ = 0 ∨ n = 0)
    (hf : ∀ x ∈ Icc a b, f x = f a + (x - a) • B) (hm : ∀ x ∈ Icc a b, m x = m a + (x - a) • n)
    (hz : ∀ x ∈ Icc a b, z₂ x = z₂ a + (x - a) * ζ) :
    (∀ x ∈ Icc a b, f x + z₂ x • m x = (f a + z₂ a • m a) + (x - a) • (B + ζ • m a + z₂ a • n)) ∧
      ∀ t ∈ Icc a b, B + ζ • m a + z₂ a • n = B + ζ • m t + z₂ t • n := by
  constructor
  · intro x hx
    rw [hf x hx, hm x hx, hz x hx]
    rcases hζn with rfl | rfl
    · simp only [mul_zero, add_zero, zero_smul]; module
    · simp only [smul_zero, add_zero]; module
  · intro t ht
    rw [hm t ht, hz t ht]
    rcases hζn with rfl | rfl
    · simp
    · simp

end Mix

end InjMove

end TopComb
