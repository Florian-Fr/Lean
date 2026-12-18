module

public import TopComb.PLTop.Whitney.RailCore

@[expose] public section

/-!
# The `c`-rail leaving the plane of the slab

Near the ends of the core of the injective Whitney move (`PLTop/Whitney/InjStatement.lean`) all
rails lie in the plane `Π(x, y) = X + x g + y n` of the slab (`PLTop/Whitney/RailCore.lean`). The
`c`-rail leaves the plane in a direction `ν` transverse to the plane and to the frame `E`:
`A₁ t = Π(R₁ t) + λ t ν`, the other rails stay planar. Then the core is the planar core lifted by
`tent (σ - 1) λ(t) ν` (`railW_lift`), so it is injective wherever the planar core is
(`injOn_liftCore`), and the pointwise condition of `injOn_railTube` reduces to the planar one
(`lift_frameMap_eq_zero`).
-/

noncomputable section

open Set Metric

namespace TopComb

namespace InjMove

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The lifted rails: `Π ∘ R i`, plus `λ t ν` on the rail `1`. -/
def liftRails (X g n ν : V) (R : ℕ → ℝ → ℝ × ℝ) (lam : ℝ → ℝ) (i : ℕ) (t : ℝ) : V :=
  X + planeL g n (R i t) + (if i = 1 then lam t else 0) • ν

/-- The slopes of the lifted rails. -/
def liftSlopes (g n ν : V) (r : ℕ → ℕ → ℝ × ℝ) (ℓ : ℕ → ℝ) (k i : ℕ) : V :=
  planeL g n (r k i) + (if i = 1 then ℓ k else 0) • ν

theorem sum_tent_eq_one {N : ℕ} {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) N) (hN : 0 < N) :
    ∑ i ∈ Finset.range (N + 1), tent (σ - i) = 1 := by
  obtain ⟨j, hj, hσj⟩ := exists_band hN hσ
  have := railW_band (V := ℝ) hj (fun _ _ => (1 : ℝ)) 0 hσj
  simp only [railW, railU, sub_self, smul_eq_mul, mul_one, mul_zero, add_zero] at this
  exact this

theorem sum_tent_ite {N : ℕ} (hN : 1 ≤ N) (σ c : ℝ) :
    ∑ i ∈ Finset.range (N + 1), tent (σ - i) * (if i = 1 then c else 0) = tent (σ - 1) * c := by
  rw [Finset.sum_eq_single 1]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- **The lifted core**: the planar core plus `tent (σ - 1) λ(t) ν`. -/
theorem railW_lift {N : ℕ} (hN : 1 ≤ N) (X g n ν : V) (R : ℕ → ℝ → ℝ × ℝ) (lam : ℝ → ℝ)
    {b : ℝ × ℝ} (hb : b.2 ∈ Icc (0 : ℝ) N) :
    railW N (liftRails X g n ν R lam) b =
      X + planeL g n (railW N R b) + (tent (b.2 - 1) * lam b.1) • ν := by
  simp only [railW, liftRails, smul_add, Finset.sum_add_distrib, map_sum, map_smul, smul_smul]
  rw [← Finset.sum_smul, ← Finset.sum_smul, sum_tent_eq_one hb (by omega), one_smul,
    sum_tent_ite hN]

theorem railS_lift {N : ℕ} (hN : 1 ≤ N) (g n ν : V) (r : ℕ → ℕ → ℝ × ℝ) (ℓ : ℕ → ℝ) (k : ℕ)
    (σ : ℝ) : railS N (liftSlopes g n ν r ℓ) k σ =
      planeL g n (railS N r k σ) + (tent (σ - 1) * ℓ k) • ν := by
  simp only [railS, liftSlopes, smul_add, Finset.sum_add_distrib, map_sum, map_smul, smul_smul]
  rw [← Finset.sum_smul, sum_tent_ite hN]

theorem railU_lift (X g n ν : V) (R : ℕ → ℝ → ℝ × ℝ) (lam : ℝ → ℝ) (j : ℕ) (t : ℝ) :
    railU (liftRails X g n ν R lam) j t = planeL g n (railU R j t) +
      ((if j + 1 = 1 then lam t else 0) - (if j = 1 then lam t else 0)) • ν := by
  simp only [railU, liftRails, map_sub, sub_smul]
  abel

/-- **The lifted core is injective** where the planar core is, if `ν` is transverse to the
plane. -/
theorem injOn_liftCore {N : ℕ} (hN : 1 ≤ N) {X g n ν : V}
    (hind : ∀ a b r : ℝ, a • g + b • n + r • ν = 0 → a = 0 ∧ b = 0)
    {R : ℕ → ℝ → ℝ × ℝ} {lam : ℝ → ℝ} {B : Set (ℝ × ℝ)} (hBN : ∀ b ∈ B, b.2 ∈ Icc (0 : ℝ) N)
    (hinj : InjOn (railW N R) B) : InjOn (railW N (liftRails X g n ν R lam)) B := by
  intro b hb b' hb' he
  rw [railW_lift hN X g n ν R lam (hBN b hb), railW_lift hN X g n ν R lam (hBN b' hb')] at he
  refine hinj hb hb' ?_
  have h0 : (railW N R b - railW N R b').1 • g + (railW N R b - railW N R b').2 • n +
      (tent (b.2 - 1) * lam b.1 - tent (b'.2 - 1) * lam b'.1) • ν = 0 := by
    have := sub_eq_zero.2 he
    rw [← this, ← planeL_apply, map_sub, sub_smul]
    abel
  obtain ⟨h1, h2⟩ := hind _ _ _ h0
  exact sub_eq_zero.1 (Prod.ext h1 h2)

/-- **The pointwise condition for the lifted core.** If `(a, b, r, z) ↦ a g + b n + r ν + E z` is
injective, the frame map of mixtures of lifted slopes and lifted `σ`-derivatives with the frame
`E` is injective wherever the planar condition holds (`det2_planar_pos`). -/
theorem lift_frameMap_eq_zero {X g n ν : V} {E : Z →L[ℝ] V}
    (hE : ∀ (a b r : ℝ) (z : Z), a • g + b • n + r • ν + E z = 0 → a = 0 ∧ b = 0 ∧ r = 0 ∧ z = 0)
    {r : ℕ → ℕ → ℝ × ℝ} {ℓ : ℕ → ℝ} {R : ℕ → ℝ → ℝ × ℝ} {lam : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    {k k' : ℕ} (hk : PlanarSlopes (r k)) (hk' : PlanarSlopes (r k')) {t : ℝ}
    (hR : PlanarRails (fun i => R i t) μ) {j j' : ℕ} (hj : j < 3) (hj' : j' < 3) {σ : ℝ}
    (hσ : σ ∈ Icc (j : ℝ) (j + 1) ∩ Icc (j' : ℝ) (j' + 1)) {θ θ' : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hθ' : θ' ∈ Icc (0 : ℝ) 1) {v : ℝ × ℝ} {z : Z}
    (h : frameMap (θ • railS 3 (liftSlopes g n ν r ℓ) k σ +
        (1 - θ) • railS 3 (liftSlopes g n ν r ℓ) k' σ)
      (θ' • railU (liftRails X g n ν R lam) j t +
        (1 - θ') • railU (liftRails X g n ν R lam) j' t) E v z = 0) :
    v = 0 ∧ z = 0 := by
  set E' : ℝ × Z →L[ℝ] V := (ContinuousLinearMap.fst ℝ ℝ Z).smulRight ν +
    E.comp (ContinuousLinearMap.snd ℝ ℝ Z) with hE'
  have hE'a : ∀ w : ℝ × Z, E' w = w.1 • ν + E w.2 := fun w => by simp [hE']
  have hE'inj : ∀ (a b : ℝ) (w : ℝ × Z), a • g + b • n + E' w = 0 → a = 0 ∧ b = 0 ∧ w = 0 := by
    intro a b w hw
    rw [hE'a, ← add_assoc] at hw
    obtain ⟨h1, h2, h3, h4⟩ := hE a b w.1 w.2 hw
    exact ⟨h1, h2, Prod.ext h3 h4⟩
  rw [railS_lift (by norm_num), railS_lift (by norm_num), railU_lift, railU_lift] at h
  set u := θ • railS 3 r k σ + (1 - θ) • railS 3 r k' σ with hu
  set w := θ' • railU R j t + (1 - θ') • railU R j' t with hw
  set α := θ * (tent (σ - 1) * ℓ k) + (1 - θ) * (tent (σ - 1) * ℓ k') with hα
  set β := θ' * ((if j + 1 = 1 then lam t else 0) - (if j = 1 then lam t else 0)) +
    (1 - θ') * ((if j' + 1 = 1 then lam t else 0) - (if j' = 1 then lam t else 0)) with hβ
  have e : frameMap (θ • (planeL g n (railS 3 r k σ) + (tent (σ - 1) * ℓ k) • ν) +
        (1 - θ) • (planeL g n (railS 3 r k' σ) + (tent (σ - 1) * ℓ k') • ν))
      (θ' • (planeL g n (railU R j t) +
        ((if j + 1 = 1 then lam t else 0) - (if j = 1 then lam t else 0)) • ν) +
        (1 - θ') • (planeL g n (railU R j' t) +
        ((if j' + 1 = 1 then lam t else 0) - (if j' = 1 then lam t else 0)) • ν)) E v z =
      frameMap (planeL g n u) (planeL g n w) E' v (v.1 * α + v.2 * β, z) := by
    simp only [frameMap, hE'a, hu, hw, hα, hβ, map_add, map_smul]
    module
  rw [e] at h
  obtain ⟨hv, hz⟩ := frameMap_planar hE'inj (det2_planar_pos hμ hk hk' hR hj hj' hσ hθ hθ').ne' h
  exact ⟨hv, congrArg Prod.snd hz⟩

end InjMove

end TopComb
