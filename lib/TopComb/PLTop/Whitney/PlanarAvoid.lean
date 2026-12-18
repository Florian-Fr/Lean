module

public import TopComb.PLTop.Whitney.RailLift

@[expose] public section

/-!
# The core near the planar ends misses the sheets

Near `X` the core of the injective Whitney move (`PLTop/Whitney/InjStatement.lean`) is the lifted
planar core `X + Π(W(t, σ)) + tent(σ - 1) λ(t) ν` (`railW_lift`, `PLTop/Whitney/RailLift.lean`),
with `Π(x, y) = x g + y n` the plane of the slab and the frame `E = w ↦ P (0, w)`, the tail of the
end frame `P` of the slab (`n = P e₀`). The sheet of `F` near `X` is `X + range P`, the sheet of
`G` is `X + range A_G`, and `[P | A_G]` is invertible; `g = A_G u` is the direction of the slab
path. So the plane of the slab meets the `F`-sheet in the `n`-line and the `G`-sheet in the
`g`-line.

* `planeTube_eq_fsheet`: a point `X + Π(x, y) + l ν + E w` of the `F`-sheet has `x = 0`, `l = 0`
  (if `g`, `ν` and `range P` are independent), and is `X + P (y, w)`.
* `planeTube_eq_gsheet`: a point `X + Π(x, y) + E w` of the `G`-sheet has `y = 0`, `w = 0`;
  `planeLift_eq_gsheet`: a point `X + Π(x, y) + l ν` of the `G`-sheet has `y = 0`, `l = 0` (if
  `n`, `ν` and `range A_G` are independent).
* On the planar core (`injOn_planarCore`, `PLTop/Whitney/RailCore.lean`) the coordinate `x` is
  positive off the edge `σ = 0` (`planarCore_fst_pos`), and the coordinate `y` has a sign where
  the depth `z` has one (`planarCore_snd_neg`, `planarCore_snd_pos`).
* `liftCore_eq_fsheet`, `liftCore_eq_gsheet`: the lifted planar core meets the `F`-sheet only on
  the edge `σ = 0`, at the matching point `P (-t, w)` of the sheet, and the `G`-sheet only on the
  `g`-line of the plane, where the lift vanishes.
-/

noncomputable section

open Set Matrix

namespace TopComb

namespace InjMove

variable {d p' q : ℕ}

/-! ### The plane of the slab and the two sheets -/

theorem planeL_cons_add_tail (P : Matrix (Fin d) (Fin (p' + 1)) ℝ) (y : ℝ) (w : Fin p' → ℝ) :
    y • (P *ᵥ Pi.single 0 1) + tailFrame P w = P *ᵥ Fin.cons y w := by
  rw [tailFrame_apply, cons_eq_single_add y w, mulVec_add, mulVec_smul]

/-- **The plane meets the `F`-sheet in the `n`-line.** If `g`, `ν` and the columns of `P` are
independent, a point `X + x g + y n + l ν + E w` (`n = P e₀`, `E` the tail of `P`) of the sheet
`X + range P` has `x = 0`, `l = 0`, and it is `X + P (y, w)`. -/
theorem planeTube_eq_fsheet {P : Matrix (Fin d) (Fin (p' + 1)) ℝ} {g ν X : Fin d → ℝ}
    (hind : ∀ (a r : ℝ) (z : Fin (p' + 1) → ℝ), a • g + r • ν + P *ᵥ z = 0 →
      a = 0 ∧ r = 0 ∧ z = 0)
    {x y l : ℝ} {w : Fin p' → ℝ} {z : Fin (p' + 1) → ℝ}
    (h : X + planeL g (P *ᵥ Pi.single 0 1) (x, y) + l • ν + tailFrame P w = X + P *ᵥ z) :
    x = 0 ∧ l = 0 ∧ z = Fin.cons y w := by
  rw [planeL_apply] at h
  have e : x • g + l • ν + P *ᵥ (Fin.cons y w - z) = 0 := by
    rw [mulVec_sub, ← planeL_cons_add_tail]
    have h' := congrArg (fun u => u - X) h
    simp only [add_sub_cancel_left] at h'
    rw [← h']
    abel
  obtain ⟨hx, hl, hz⟩ := hind x l _ e
  exact ⟨hx, hl, (sub_eq_zero.1 hz).symm⟩

/-- **The plane meets the `G`-sheet in the `g`-line.** If `[P | A_G]` is injective and
`g = A_G u`, a point `X + x g + y n + E w` of the sheet `X + range A_G` has `y = 0`, `w = 0`. -/
theorem planeTube_eq_gsheet {P : Matrix (Fin d) (Fin (p' + 1)) ℝ} {AG : Matrix (Fin d) (Fin q) ℝ}
    (hPA : ∀ z v, P *ᵥ z + AG *ᵥ v = 0 → z = 0 ∧ v = 0) {u : Fin q → ℝ} {X : Fin d → ℝ}
    {x y : ℝ} {w : Fin p' → ℝ} {v : Fin q → ℝ}
    (h : X + planeL (AG *ᵥ u) (P *ᵥ Pi.single 0 1) (x, y) + tailFrame P w = X + AG *ᵥ v) :
    y = 0 ∧ w = 0 ∧ v = x • u := by
  rw [planeL_apply] at h
  have e : P *ᵥ Fin.cons y w + AG *ᵥ (x • u - v) = 0 := by
    rw [← planeL_cons_add_tail, mulVec_sub, mulVec_smul]
    have h' := congrArg (fun u => u - X) h
    simp only [add_sub_cancel_left] at h'
    rw [← h']
    abel
  obtain ⟨hz, hv⟩ := hPA _ _ e
  refine ⟨by simpa using congrFun hz 0, funext fun j => by simpa using congrFun hz j.succ,
    (sub_eq_zero.1 hv).symm⟩

/-- **The lifted plane meets the `G`-sheet in the `g`-line.** If `n`, `ν` and the columns of
`A_G` are independent and `g = A_G u`, a point `X + x g + y n + l ν` of the sheet `X + range A_G`
has `y = 0` and `l = 0`. -/
theorem planeLift_eq_gsheet {AG : Matrix (Fin d) (Fin q) ℝ} {n ν X : Fin d → ℝ}
    (hind : ∀ (b r : ℝ) (v : Fin q → ℝ), b • n + r • ν + AG *ᵥ v = 0 → b = 0 ∧ r = 0)
    {u : Fin q → ℝ} {x y l : ℝ} {v : Fin q → ℝ}
    (h : X + planeL (AG *ᵥ u) n (x, y) + l • ν = X + AG *ᵥ v) : y = 0 ∧ l = 0 := by
  rw [planeL_apply] at h
  refine hind y l (x • u - v) ?_
  rw [mulVec_sub, mulVec_smul]
  have h' := congrArg (fun u => u - X) h
  simp only [add_sub_cancel_left] at h'
  rw [← h']
  abel

/-! ### Coordinates of the planar core -/

section Core

variable {R : ℕ → ℝ → ℝ × ℝ} {I : Set ℝ} {s z : ℝ → ℝ} {μ : ℝ}

/-- Off the edge `σ = 0` the planar core has positive first coordinate. -/
theorem planarCore_fst_pos (hR0 : ∀ t ∈ I, R 0 t = (0, -t)) (hR2 : ∀ t ∈ I, R 2 t = (s t, z t))
    (hR3 : ∀ t ∈ I, R 3 t = (s t, z t + 2 * μ))
    (hR1 : ∀ t ∈ I, R 1 t = (1 / 2 : ℝ) • (R 0 t + R 2 t)) (hs0 : ∀ t ∈ I, 0 < s t)
    {t : ℝ} (ht : t ∈ I) {σ : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) 3) : 0 < (railW 3 R (t, σ)).1 := by
  rcases le_total σ 2 with h2 | h2
  · rw [planarCore_low hR0 hR2 hR1 ht ⟨hσ.1.le, h2⟩]
    have := hs0 t ht
    have := hσ.1
    positivity
  · rw [planarCore_high hR2 hR3 ht ⟨h2, hσ.2⟩]
    exact hs0 t ht

/-- On the ruled part, where `t > 0` and the depth is negative, the second coordinate of the
planar core is negative. -/
theorem planarCore_snd_neg (hR0 : ∀ t ∈ I, R 0 t = (0, -t)) (hR2 : ∀ t ∈ I, R 2 t = (s t, z t))
    (hR1 : ∀ t ∈ I, R 1 t = (1 / 2 : ℝ) • (R 0 t + R 2 t)) {t : ℝ} (ht : t ∈ I) (ht0 : 0 < t)
    (hz : z t < 0) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 2) : (railW 3 R (t, σ)).2 < 0 := by
  rw [planarCore_low hR0 hR2 hR1 ht hσ]
  simp only
  have hm : max (z t) (-t) < 0 := max_lt hz (by linarith)
  have h1 : σ / 2 * z t ≤ σ / 2 * max (z t) (-t) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith [hσ.1])
  have h2 : (1 - σ / 2) * (-t) ≤ (1 - σ / 2) * max (z t) (-t) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith [hσ.2])
  nlinarith

/-- Beyond `X` (`t ≤ 0`), where the depth is positive, the second coordinate of the planar core
is positive off the edge `σ = 0`. -/
theorem planarCore_snd_pos (hR0 : ∀ t ∈ I, R 0 t = (0, -t)) (hR2 : ∀ t ∈ I, R 2 t = (s t, z t))
    (hR3 : ∀ t ∈ I, R 3 t = (s t, z t + 2 * μ))
    (hR1 : ∀ t ∈ I, R 1 t = (1 / 2 : ℝ) • (R 0 t + R 2 t)) (hμ : 0 ≤ μ) {t : ℝ} (ht : t ∈ I)
    (ht0 : t ≤ 0) (hz : 0 < z t) {σ : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) 3) :
    0 < (railW 3 R (t, σ)).2 := by
  rcases le_total σ 2 with h2 | h2
  · rw [planarCore_low hR0 hR2 hR1 ht ⟨hσ.1.le, h2⟩]
    simp only
    nlinarith [hσ.1]
  · rw [planarCore_high hR2 hR3 ht ⟨h2, hσ.2⟩]
    simp only
    nlinarith

/-- The edge `σ = 0` of the planar core is `R₀`. -/
theorem planarCore_edge (hR0 : ∀ t ∈ I, R 0 t = (0, -t)) {t : ℝ} (ht : t ∈ I) :
    railW 3 R (t, 0) = (0, -t) := by
  have := railW_nat (n := 3) (j := 0) (by norm_num) R t
  rw [Nat.cast_zero] at this
  rw [this, hR0 t ht]

/-- **The lifted planar core meets the `F`-sheet only on the edge `σ = 0`**, at the matching
point `X + P (-t, w)` of the sheet. -/
theorem liftCore_eq_fsheet {P : Matrix (Fin d) (Fin (p' + 1)) ℝ} {g ν X : Fin d → ℝ}
    (hind : ∀ (a r : ℝ) (z : Fin (p' + 1) → ℝ), a • g + r • ν + P *ᵥ z = 0 →
      a = 0 ∧ r = 0 ∧ z = 0)
    (hR0 : ∀ t ∈ I, R 0 t = (0, -t)) (hR2 : ∀ t ∈ I, R 2 t = (s t, z t))
    (hR3 : ∀ t ∈ I, R 3 t = (s t, z t + 2 * μ))
    (hR1 : ∀ t ∈ I, R 1 t = (1 / 2 : ℝ) • (R 0 t + R 2 t)) (hs0 : ∀ t ∈ I, 0 < s t)
    {lam : ℝ → ℝ} {t σ : ℝ} (ht : t ∈ I) (hσ : σ ∈ Icc (0 : ℝ) 3) {w : Fin p' → ℝ}
    {y : Fin (p' + 1) → ℝ}
    (h : railW 3 (liftRails X g (P *ᵥ Pi.single 0 1) ν R lam) (t, σ) + tailFrame P w =
      X + P *ᵥ y) :
    σ = 0 ∧ y = Fin.cons (-t) w := by
  rw [railW_lift (by norm_num) X g _ ν R lam (by exact_mod_cast hσ)] at h
  rw [show railW 3 R (t, σ) = ((railW 3 R (t, σ)).1, (railW 3 R (t, σ)).2) from rfl] at h
  obtain ⟨hx, -, hy⟩ := planeTube_eq_fsheet hind h
  have hσ0 : σ = 0 := by
    by_contra hne
    exact (planarCore_fst_pos hR0 hR2 hR3 hR1 hs0 ht ⟨lt_of_le_of_ne hσ.1 (Ne.symm hne),
      hσ.2⟩).ne' hx
  subst hσ0
  refine ⟨rfl, ?_⟩
  rw [hy, planarCore_edge hR0 ht]

/-- **The lifted planar core meets the `G`-sheet only on the `g`-line of the plane**, where the
lift vanishes. -/
theorem liftCore_eq_gsheet {AG : Matrix (Fin d) (Fin q) ℝ} {n ν X : Fin d → ℝ}
    (hind : ∀ (b r : ℝ) (v : Fin q → ℝ), b • n + r • ν + AG *ᵥ v = 0 → b = 0 ∧ r = 0)
    {u : Fin q → ℝ} {lam : ℝ → ℝ} {t σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 3) {v : Fin q → ℝ}
    (h : railW 3 (liftRails X (AG *ᵥ u) n ν R lam) (t, σ) = X + AG *ᵥ v) :
    (railW 3 R (t, σ)).2 = 0 ∧ tent (σ - 1) * lam t = 0 := by
  rw [railW_lift (by norm_num) X _ n ν R lam (by exact_mod_cast hσ)] at h
  rw [show railW 3 R (t, σ) = ((railW 3 R (t, σ)).1, (railW 3 R (t, σ)).2) from rfl] at h
  exact planeLift_eq_gsheet hind h

end Core

end InjMove

end TopComb
