module

public import TopComb.CircleBoundaryIndex.OpenCollars
public import Mathlib.Topology.Homotopy.Basic

@[expose] public section

/-!
# Pushing along a collar

Let `c` be an open collar of `X` over `S` with the distance `f` from the end. A family of functions
`ρₛ : (0, ε) → (0, ε)` with `ρₛ(u) = u` for `u` near `ε` gives a homotopy of `X` that changes the
distance `f` by `ρₛ`.

* `TopComb.OpenCollar.reparamFun`, `TopComb.OpenCollar.exists_reparam`: this homotopy;
* `TopComb.OpenCollar.exists_push_out`: the collar can be pushed out of every compact set;
* `TopComb.OpenCollar.exists_push_in`: `X` can be pushed into the compact set `{f ≥ δ}`.
-/

noncomputable section

open Set Function Topology

namespace TopComb.OpenCollar

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]

/-- The map of `X` that changes the distance from the end by the function `ρₛ`. -/
def reparamFun (c : OpenCollar X S) (ρ : unitInterval → ℝ → ℝ) (p : unitInterval × X) : X := by
  classical
  exact if c.dist p.2 < c.size then c.param (ρ p.1 (c.dist p.2), c.proj p.2) else p.2

variable {c : OpenCollar X S} {ρ : unitInterval → ℝ → ℝ} {δ : ℝ}

theorem reparamFun_of_le (hρ : ∀ s u, δ ≤ u → ρ s u = u) (s : unitInterval) {x : X}
    (hx : δ ≤ c.dist x) : c.reparamFun ρ (s, x) = x := by
  classical
  rw [reparamFun]
  split_ifs with h
  · change c.param (ρ s (c.dist x), c.proj x) = x
    rw [hρ s _ hx, c.param_dist x h]
  · rfl

theorem dist_reparamFun (hδ : δ < c.size) (hρ : ∀ s u, δ ≤ u → ρ s u = u)
    (h₀ : ∀ s u, 0 < u → u < c.size → 0 < ρ s u ∧ ρ s u < c.size) (s : unitInterval) (x : X) :
    c.dist (c.reparamFun ρ (s, x)) = ρ s (c.dist x) := by
  classical
  by_cases hx : c.dist x < c.size
  · rw [reparamFun, ite_eq_left hx]
    exact c.dist_param _ _ (h₀ s _ (c.dist_pos x) hx).1 (h₀ s _ (c.dist_pos x) hx).2
  · have h : δ ≤ c.dist x := hδ.le.trans (not_lt.1 hx)
    rw [reparamFun_of_le hρ s h, hρ s _ h]

theorem continuous_reparamFun (hδ : δ < c.size)
    (hc : Continuous fun p : unitInterval × ℝ ↦ ρ p.1 p.2)
    (hρ : ∀ s u, δ ≤ u → ρ s u = u)
    (h₀ : ∀ s u, 0 < u → u < c.size → 0 < ρ s u ∧ ρ s u < c.size) :
    Continuous (c.reparamFun ρ) := by
  classical
  have hd : Continuous fun p : unitInterval × X ↦ c.dist p.2 :=
    c.continuous_dist.comp continuous_snd
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  rcases lt_or_ge (c.dist p.2) c.size with hp | hp
  · have hU : {p : unitInterval × X | c.dist p.2 < c.size} ∈ 𝓝 p :=
      (isOpen_lt hd continuous_const).mem_nhds hp
    have h1 : ContinuousOn (fun p : unitInterval × X ↦
        c.param (ρ p.1 (c.dist p.2), c.proj p.2)) {p | c.dist p.2 < c.size} := by
      refine c.continuousOn_param.comp ((hc.comp (continuous_fst.prodMk hd)).continuousOn.prodMk
        (c.continuousOn_proj.comp continuous_snd.continuousOn fun _ h ↦ h)) fun p h ↦ ?_
      exact h₀ p.1 _ (c.dist_pos p.2) h
    refine (h1.continuousAt hU).congr ?_
    filter_upwards [hU] with q hq
    rw [reparamFun, ite_eq_left hq]
  · have hU : {p : unitInterval × X | δ < c.dist p.2} ∈ 𝓝 p :=
      (isOpen_lt continuous_const hd).mem_nhds (hδ.trans_le hp)
    refine continuousAt_snd.congr ?_
    filter_upwards [hU] with q hq
    exact (reparamFun_of_le hρ q.1 (le_of_lt hq)).symm

/-- **Homotopies along the collar**: a family of functions `ρₛ` with `ρ₀(u) = u`, and `ρₛ(u) = u`
for `u ≥ δ`, `δ < ε`, that preserves the interval `(0, ε)`, gives a homotopy `H` of the
identity of `X` with `f(H(s, x)) = ρₛ(f(x))`. -/
theorem exists_reparam (hδ : δ < c.size) (hc : Continuous fun p : unitInterval × ℝ ↦ ρ p.1 p.2)
    (hρ : ∀ s u, δ ≤ u → ρ s u = u) (h₁ : ∀ u, ρ 0 u = u)
    (h₀ : ∀ s u, 0 < u → u < c.size → 0 < ρ s u ∧ ρ s u < c.size) :
    ∃ (g : C(X, X)) (H : (ContinuousMap.id X).Homotopy g),
      ∀ s x, c.dist (H (s, x)) = ρ s (c.dist x) := by
  classical
  have h2 := continuous_reparamFun hδ hc hρ h₀
  refine ⟨⟨fun x ↦ c.reparamFun ρ (1, x), h2.comp (by fun_prop)⟩,
    { toFun := c.reparamFun ρ
      continuous_toFun := h2
      map_zero_left := fun x ↦ ?_
      map_one_left := fun x ↦ rfl }, fun s x ↦ dist_reparamFun hδ hρ h₀ s x⟩
  by_cases hx : c.dist x < c.size
  · rw [reparamFun, ite_eq_left hx]
    change c.param (ρ 0 (c.dist x), c.proj x) = x
    rw [h₁, c.param_dist x hx]
  · rw [reparamFun, ite_eq_right hx]
    rfl

/-- **Pushing the collar outwards**: for `δ < ε` and `t > 0` there is a homotopy of `X` that does
not increase the distance from the end and moves `{f < δ}` into `{f < t}`. -/
theorem exists_push_out (c : OpenCollar X S) (hδ₀ : 0 < δ) (hδ : δ < c.size) {t : ℝ} (ht : 0 < t) :
    ∃ (g : C(X, X)) (H : (ContinuousMap.id X).Homotopy g),
      (∀ s x, c.dist (H (s, x)) ≤ c.dist x) ∧ ∀ x, c.dist x < δ → c.dist (g x) < t := by
  obtain ⟨δ', h1, h2⟩ := exists_between hδ
  let θ : ℝ → ℝ := fun u ↦ max 0 (min 1 ((δ' - u) / (δ' - δ)))
  have hθ₀ (u) : 0 ≤ θ u := le_max_left _ _
  have hθ₁ (u) : θ u ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hd : 0 < δ' - δ := sub_pos.2 h1
  let τ : ℝ := min 1 (t / δ)
  have hτ₀ : 0 < τ := lt_min one_pos (by positivity)
  have hτ₁ : τ ≤ 1 := min_le_left _ _
  have hf (s : unitInterval) (u : ℝ) : 0 ≤ (s : ℝ) * ((1 - τ) * θ u) ∧
      (s : ℝ) * ((1 - τ) * θ u) ≤ 1 - τ :=
    ⟨mul_nonneg s.2.1 (mul_nonneg (by linarith) (hθ₀ u)),
      (mul_le_of_le_one_left (mul_nonneg (by linarith) (hθ₀ u)) s.2.2).trans
        (mul_le_of_le_one_right (by linarith) (hθ₁ u))⟩
  have hle (s : unitInterval) {u : ℝ} (hu : 0 < u) : u * (1 - s * ((1 - τ) * θ u)) ≤ u :=
    mul_le_of_le_one_right hu.le (by linarith [(hf s u).1])
  obtain ⟨g, H, hH⟩ := exists_reparam (c := c) (δ := δ')
    (ρ := fun s u ↦ u * (1 - s * ((1 - τ) * θ u))) h2
    (by fun_prop) (fun s u hu ↦ by
      have : θ u = 0 := max_eq_left ((min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le))
      simp [this]) (fun u ↦ by simp)
    (fun s u hu hu' ↦ ⟨mul_pos hu (by linarith [(hf s u).2]), (hle s hu).trans_lt hu'⟩)
  refine ⟨g, H, fun s x ↦ (hH s x).trans_le (hle s (c.dist_pos x)), fun x hx ↦ ?_⟩
  have h3 := hH 1 x
  rw [H.apply_one] at h3
  have h4 : θ (c.dist x) = 1 := by
    have : 1 ≤ (δ' - c.dist x) / (δ' - δ) := (one_le_div hd).2 (by linarith)
    simp [θ, this]
  rw [h3, h4]
  calc c.dist x * (1 - ((1 : unitInterval) : ℝ) * ((1 - τ) * 1)) = c.dist x * τ := by simp
    _ < δ * τ := mul_lt_mul_of_pos_right hx hτ₀
    _ ≤ δ * (t / δ) := mul_le_mul_of_nonneg_left (min_le_right _ _) hδ₀.le
    _ = t := mul_div_cancel₀ t hδ₀.ne'

/-- **Pushing the collar inwards**: for `δ < ε` there is a homotopy of `X` that does not decrease
the distance from the end and moves `X` into the compact set `{f ≥ δ}`. -/
theorem exists_push_in (c : OpenCollar X S) (hδ : δ < c.size) :
    ∃ (g : C(X, X)) (H : (ContinuousMap.id X).Homotopy g),
      (∀ s x, c.dist x ≤ c.dist (H (s, x))) ∧ (∀ s x, δ ≤ c.dist x → c.dist (H (s, x)) = c.dist x) ∧
        ∀ x, δ ≤ c.dist (g x) := by
  have hle (s : unitInterval) (u : ℝ) : u ≤ (1 - (s : ℝ)) * u + s * max u δ := by
    nlinarith [s.2.1, le_max_left u δ, mul_le_mul_of_nonneg_left (le_max_left u δ) s.2.1]
  have hu (s : unitInterval) (u : ℝ) (h : δ ≤ u) : (1 - (s : ℝ)) * u + s * max u δ = u := by
    rw [max_eq_left h]
    ring
  obtain ⟨g, H, hH⟩ := exists_reparam (c := c) (δ := δ)
    (ρ := fun s u ↦ (1 - (s : ℝ)) * u + s * max u δ) hδ (by fun_prop) hu (fun u ↦ by simp)
    (fun s u h h' ↦ ⟨h.trans_le (hle s u), by
      have h1 := convex_Iio c.size (mem_Iio.2 h') (mem_Iio.2 (max_lt h' hδ))
        (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)
      simpa using h1⟩)
  refine ⟨g, H, fun s x ↦ (hle s _).trans_eq (hH s x).symm,
    fun s x hx ↦ (hH s x).trans (hu s _ hx), fun x ↦ ?_⟩
  have h3 := hH 1 x
  rw [H.apply_one] at h3
  rw [h3]
  simp

end TopComb.OpenCollar
