module

public import TopComb.PLTop.Whitney.RailMid
public import TopComb.PLTop.Whitney.RailLift
public import TopComb.PLTop.Whitney.RailPieces

@[expose] public section

/-!
# The pointwise condition at the ends of the core

Near its ends the core of the injective Whitney move (`PLTop/Whitney/InjStatement.lean`) is the
lifted planar core (`liftRails`, `PLTop/Whitney/RailLift.lean`), and at the junctions `t₃`,
`1 - t₃` the `c`-rail turns into the segment rail. `end_frameMap_eq_zero` proves the pointwise
condition of `injOn_railTube` (`PLTop/Whitney/RailTube.lean`) at a point `t` where the rails are
lifted planar rails, for any two pieces containing `t`: *lift pieces*, on which all rails are lifted
planar rails with planar slopes, and *segment pieces*, on which the rail `1` has instead the slope
of the segment rail. The slopes may be reversed (`sg = -1`): near `Y` the planar coordinates run
backwards in `t`. It reduces to `lift_frameMap_eq_zero` and `junction_frameMap_eq_zero`.
-/

noncomputable section

open Set Metric

namespace TopComb

namespace InjMove

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- An affine function on a nondegenerate interval has one slope. -/
theorem slope_unique {f : ℝ → V} {p q : ℝ} (hpq : p < q) {s s' y₀ : V}
    (h1 : ∀ x ∈ Icc p q, f x = f p + (x - p) • s) (h2 : ∀ x ∈ Icc p q, f x = y₀ + (x - p) • s') :
    s = s' :=
  slope_eq_of_local (t := p) (δ := q - p) (x₀ := p) hpq ⟨le_rfl, hpq.le⟩ (sub_pos.2 hpq) h1
    fun x hx _ => h2 x hx

theorem railS_smul {n : ℕ} (c : ℝ) (a : ℕ → ℕ → V) (k : ℕ) (σ : ℝ) :
    railS n (fun k i => c • a k i) k σ = c • railS n a k σ := by
  simp only [railS, Finset.smul_sum, smul_comm c]

theorem frameMap_smul_left (c : ℝ) (c₁ c₂ : V) (M : Z →L[ℝ] V) (v : ℝ × ℝ) (z : Z) :
    frameMap (c • c₁) c₂ M v z = frameMap c₁ c₂ M (c * v.1, v.2) z := by
  simp only [frameMap, smul_smul, mul_comm c]

/-- The lifted rails are affine where the planar rails and the lift weight are. -/
theorem liftRails_piece {X g n ν : V} {R : ℕ → ℝ → ℝ × ℝ} {lam : ℝ → ℝ} {p q sg : ℝ}
    {r : ℕ → ℝ × ℝ} {ℓ : ℝ} {i : ℕ}
    (hR : ∀ x ∈ Icc p q, R i x = R i p + (x - p) • (sg • r i))
    (hl : ∀ x ∈ Icc p q, lam x = lam p + (x - p) * (sg * ℓ)) :
    ∀ x ∈ Icc p q, liftRails X g n ν R lam i x =
      liftRails X g n ν R lam i p +
        (x - p) • (sg • liftSlopes g n ν (fun _ => r) (fun _ => ℓ) 0 i) := by
  intro x hx
  simp only [liftRails, liftSlopes, hR x hx, map_add, map_smul]
  split_ifs
  · rw [hl x hx]; module
  · module

/-- **The pointwise condition at the ends of the core.** See the module docstring. -/
theorem end_frameMap_eq_zero {A : ℕ → ℝ → V} {sl : ℕ → ℕ → V} {τ : ℕ → ℝ} {N : ℕ}
    (hA : ∀ k < N, ∀ i ≤ 3, ∀ x ∈ Icc (τ k) (τ (k + 1)), A i x = A i (τ k) + (x - τ k) • sl k i)
    {X g n ν e₁ : V} {E : Z →L[ℝ] V}
    (hE : ∀ (a b r s : ℝ) (z : Z), a • g + b • n + r • ν + s • e₁ + E z = 0 →
      a = 0 ∧ b = 0 ∧ r = 0 ∧ s = 0 ∧ z = 0)
    {R : ℕ → ℝ → ℝ × ℝ} {lam : ℝ → ℝ} {μ sg : ℝ} (hμ : 0 < μ) (hsg : sg ≠ 0)
    (r : ℕ → ℕ → ℝ × ℝ) (ℓ : ℕ → ℝ) (seg : ℕ → Prop)
    {k k' : ℕ} (hk : k < N) (hk' : k' < N) {t : ℝ}
    (ht : t ∈ Icc (τ k) (τ (k + 1)) ∩ Icc (τ k') (τ (k' + 1)))
    (hgood : ∀ κ, κ = k ∨ κ = k' → τ κ < τ (κ + 1) ∧ PlanarSlopes (r κ) ∧
      (∀ i ≤ 3, (i ≠ 1 ∨ ¬ seg κ) → ∀ x ∈ Icc (τ κ) (τ (κ + 1)),
        A i x = liftRails X g n ν R lam i x) ∧
      (∀ i ≤ 3, ∀ x ∈ Icc (τ κ) (τ (κ + 1)), R i x = R i (τ κ) + (x - τ κ) • (sg • r κ i)) ∧
      (∀ x ∈ Icc (τ κ) (τ (κ + 1)), lam x = lam (τ κ) + (x - τ κ) * (sg * ℓ κ)) ∧
      (seg κ → ℓ κ = 0 ∧ sl κ 1 = sg • e₁))
    (hss : seg k → seg k' → k = k')
    (hAt : ∀ i ≤ 3, A i t = liftRails X g n ν R lam i t)
    (hRt : PlanarRails (fun i => R i t) μ) {j j' : ℕ} (hj : j < 3) (hj' : j' < 3) {σ : ℝ}
    (hσ : σ ∈ Icc (j : ℝ) (j + 1) ∩ Icc (j' : ℝ) (j' + 1)) {θ θ' : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hθ' : θ' ∈ Icc (0 : ℝ) 1) {v : ℝ × ℝ} {z : Z}
    (h : frameMap (θ • railS 3 sl k σ + (1 - θ) • railS 3 sl k' σ)
      (θ' • railU A j t + (1 - θ') • railU A j' t) E v z = 0) : v = 0 ∧ z = 0 := by
  classical
  -- the slopes of the pieces
  set w : ℕ → V := fun κ => e₁ - planeL g n (r κ 1) with hw
  have hsl : ∀ κ, κ = k ∨ κ = k' → ∀ i ≤ 3,
      sl κ i = sg • (liftSlopes g n ν r ℓ κ i + (if i = 1 ∧ seg κ then (1 : ℝ) else 0) • w κ) := by
    intro κ hκ i hi
    obtain ⟨hp, -, hAl, hR, hl, hseg⟩ := hgood κ hκ
    by_cases hc : i = 1 ∧ seg κ
    · obtain ⟨rfl, hs⟩ := hc
      obtain ⟨hℓ, he⟩ := hseg hs
      simp only [he, hs, and_self, ↓reduceIte, one_smul, hw, liftSlopes, hℓ, zero_smul,
        add_zero, add_sub_cancel]
    · simp only [hc, ↓reduceIte, zero_smul, add_zero]
      have h1 := hA κ (by rcases hκ with rfl | rfl <;> assumption) i hi
      have h2 := liftRails_piece (X := X) (g := g) (n := n) (ν := ν) (r := r κ) (ℓ := ℓ κ)
        (hR i hi) hl
      have hAl' := hAl i hi (by
        rcases not_and_or.1 hc with h | h
        · exact .inl h
        · exact .inr h)
      refine slope_unique (y₀ := A i (τ κ)) hp h1 fun x hx => ?_
      rw [hAl' x hx, h2 x hx, hAl' _ ⟨le_rfl, hp.le⟩]
      rfl
  have hS : ∀ κ, κ = k ∨ κ = k' → railS 3 sl κ σ =
      sg • railS 3 (fun κ' i => liftSlopes g n ν r ℓ κ' i +
        (if i = 1 then (1 : ℝ) else 0) • (if seg κ then w κ else 0)) κ σ := by
    intro κ hκ
    rw [← railS_smul]
    simp only [railS]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hsl κ hκ i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    congr 2
    by_cases h1 : i = 1 <;> by_cases h2 : seg κ <;> simp [h1, h2]
  have hU : ∀ i, i < 3 → railU A i t = railU (liftRails X g n ν R lam) i t := fun i hi => by
    simp only [railU]; rw [hAt i hi.le, hAt (i + 1) (by omega)]
  rw [hS k (.inl rfl), hS k' (.inr rfl), hU j hj, hU j' hj', smul_smul, smul_smul,
    show θ * sg = sg * θ by ring, show (1 - θ) * sg = sg * (1 - θ) by ring, ← smul_smul,
    ← smul_smul, ← smul_add, frameMap_smul_left] at h
  -- the independence for the lift lemma
  have hE0 : ∀ (a b r' : ℝ) (z : Z), a • g + b • n + r' • ν + E z = 0 →
      a = 0 ∧ b = 0 ∧ r' = 0 ∧ z = 0 := fun a b r' z h0 => by
    obtain ⟨h1, h2, h3, -, h5⟩ := hE a b r' 0 z (by rw [zero_smul, add_zero]; exact h0)
    exact ⟨h1, h2, h3, h5⟩
  -- the independence for the junction lemma
  have hEw : ∀ κ, ∀ (a b r' s : ℝ) (z : Z), a • g + b • n + r' • ν + s • w κ + E z = 0 →
      a = 0 ∧ b = 0 ∧ r' = 0 ∧ s = 0 ∧ z = 0 := by
    intro κ a b r' s z h0
    have e : (a - s * (r κ 1).1) • g + (b - s * (r κ 1).2) • n + r' • ν + s • e₁ + E z = 0 := by
      rw [← h0]; simp only [hw, planeL_apply]; module
    obtain ⟨h1, h2, h3, h4, h5⟩ := hE _ _ _ _ _ e
    subst h4
    exact ⟨by linarith, by linarith, h3, rfl, h5⟩
  have hfin : (sg * v.1, v.2) = 0 ∧ z = 0 → v = 0 ∧ z = 0 := fun ⟨h1, h2⟩ => by
    obtain ⟨ha, hb⟩ := Prod.mk_eq_zero.1 h1
    exact ⟨Prod.ext ((mul_eq_zero.1 ha).resolve_left hsg) hb, h2⟩
  have hP : ∀ κ, κ = k ∨ κ = k' → PlanarSlopes (r κ) := fun κ hκ => (hgood κ hκ).2.1
  refine hfin ?_
  by_cases hs : seg k <;> by_cases hs' : seg k'
  · -- two segment pieces: one piece
    obtain rfl := hss hs hs'
    have e : θ • railS 3 (fun κ' i => liftSlopes g n ν r ℓ κ' i +
          (if i = 1 then (1 : ℝ) else 0) • (if seg k then w k else 0)) k σ +
        (1 - θ) • railS 3 (fun κ' i => liftSlopes g n ν r ℓ κ' i +
          (if i = 1 then (1 : ℝ) else 0) • (if seg k then w k else 0)) k σ =
        (0 : ℝ) • railS 3 (liftSlopes g n ν r ℓ) k σ + ((1 : ℝ) - 0) • railS 3 (fun κ' i =>
          liftSlopes g n ν r ℓ κ' i + (if i = 1 then (1 : ℝ) else 0) • w k) k σ := by
      simp only [hs, ↓reduceIte]
      rw [zero_smul, zero_add, sub_zero, one_smul, ← add_smul, show θ + (1 - θ) = 1 by ring,
        one_smul]
    rw [e] at h
    exact junction_frameMap_eq_zero (hEw k) hμ (hP k (.inl rfl)) (hP k (.inl rfl)) hRt hj hj'
      hσ ⟨le_rfl, zero_le_one⟩ hθ' h
  · -- `k` a segment piece, `k'` a lift piece
    have e : θ • railS 3 (fun κ' i => liftSlopes g n ν r ℓ κ' i +
          (if i = 1 then (1 : ℝ) else 0) • (if seg k then w k else 0)) k σ +
        (1 - θ) • railS 3 (fun κ' i => liftSlopes g n ν r ℓ κ' i +
          (if i = 1 then (1 : ℝ) else 0) • (if seg k' then w k' else 0)) k' σ =
        (1 - θ) • railS 3 (liftSlopes g n ν r ℓ) k' σ + (1 - (1 - θ)) • railS 3 (fun κ' i =>
          liftSlopes g n ν r ℓ κ' i + (if i = 1 then (1 : ℝ) else 0) • w k) k σ := by
      simp only [railS, hs, hs', ↓reduceIte, smul_zero, add_zero]
      rw [show 1 - (1 - θ) = θ by ring, add_comm]
    rw [e] at h
    exact junction_frameMap_eq_zero (hEw k) hμ (hP k' (.inr rfl)) (hP k (.inl rfl)) hRt hj hj'
      hσ ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ hθ' h
  · -- `k` a lift piece, `k'` a segment piece
    have e : θ • railS 3 (fun κ' i => liftSlopes g n ν r ℓ κ' i +
          (if i = 1 then (1 : ℝ) else 0) • (if seg k then w k else 0)) k σ +
        (1 - θ) • railS 3 (fun κ' i => liftSlopes g n ν r ℓ κ' i +
          (if i = 1 then (1 : ℝ) else 0) • (if seg k' then w k' else 0)) k' σ =
        θ • railS 3 (liftSlopes g n ν r ℓ) k σ + (1 - θ) • railS 3 (fun κ' i =>
          liftSlopes g n ν r ℓ κ' i + (if i = 1 then (1 : ℝ) else 0) • w k') k' σ := by
      simp only [railS, hs, hs', ↓reduceIte, smul_zero, add_zero]
    rw [e] at h
    exact junction_frameMap_eq_zero (hEw k') hμ (hP k (.inl rfl)) (hP k' (.inr rfl)) hRt hj hj'
      hσ hθ hθ' h
  · -- two lift pieces
    have e : ∀ κ, ¬ seg κ → railS 3 (fun κ' i => liftSlopes g n ν r ℓ κ' i +
          (if i = 1 then (1 : ℝ) else 0) • (if seg κ then w κ else 0)) κ σ =
        railS 3 (liftSlopes g n ν r ℓ) κ σ := fun κ hκ => by
      simp only [railS, hκ, ↓reduceIte, smul_zero, add_zero]
    rw [e k hs, e k' hs'] at h
    exact lift_frameMap_eq_zero (hE0) hμ (hP k (.inl rfl)) (hP k' (.inr rfl)) hRt hj hj' hσ hθ hθ' h

end InjMove

end TopComb
