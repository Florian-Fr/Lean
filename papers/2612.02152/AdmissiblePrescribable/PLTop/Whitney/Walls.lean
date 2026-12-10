module

public import AdmissiblePrescribable.PLTop.PLVocab

@[expose] public section

/-!
# A PL map near a point off the codimension-2 skeleton (C2♭)

Let `G` be PL on `V`, with pieces `C i = {x | ∀ l, g i l x ≤ 0}` (convex polyhedra given by
affine inequalities) and `G = A i` on `V ∩ C i`. Call `v` *off the skeleton* if any two of the
functionals `g i l` that vanish at `v` have linearly dependent linear parts. Then near `v` the
zero sets through `v` are one hyperplane `{φ = 0}` (or none), and

`exists_two_piece`: on a small ball around `v ∈ interior V`, `G = A₁` on `{φ ≤ 0}` and `G = A₂`
on `{φ ≥ 0}`, for affine `A₁`, `A₂` and an affine `φ` with `φ v = 0`.

This is the local structure the push-off frame needs at a wall crossing of a generic path (the
path avoids the skeleton by `exists_two_segment_avoiding_indep`, since the skeleton has
codimension `≥ 2`). No cell complex is used: membership of a point of the ball in `C i` depends
only on the side of `{φ = 0}` it lies on.
-/

noncomputable section

open Set

namespace AdmissiblePrescribable

namespace Walls

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- An affine functional, expanded at `v`. -/
theorem aff_eq (f : E →ᵃ[ℝ] ℝ) (x v : E) : f x = f.linear (x - v) + f v := by
  have := f.linear_apply_vsub x v
  simp only [vsub_eq_sub] at this
  rw [this, sub_add_cancel]

/-- Two affine functionals vanishing at `v`, with nonzero and linearly dependent linear parts, are
proportional. -/
theorem exists_eq_smul_of_not_linearIndependent {f₁ f₂ : E →ᵃ[ℝ] ℝ} {v : E} (h₁ : f₁ v = 0)
    (h₂ : f₂ v = 0) (hl₁ : f₁.linear ≠ 0) (hl₂ : f₂.linear ≠ 0)
    (hdep : ¬ LinearIndependent ℝ ![f₁.linear, f₂.linear]) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x, f₂ x = c * f₁ x := by
  rw [LinearIndependent.pair_iff] at hdep
  simp only [not_forall, exists_prop] at hdep
  obtain ⟨s, t, hst, hne⟩ := hdep
  have ht : t ≠ 0 := by
    intro ht
    subst ht
    have hs : s ≠ 0 := fun hs => hne ⟨hs, rfl⟩
    apply hl₁
    have : s • f₁.linear = 0 := by simpa using hst
    exact (smul_eq_zero.1 this).resolve_left hs
  have hb : f₂.linear = (-s / t) • f₁.linear := by
    have : t • f₂.linear = -(s • f₁.linear) := eq_neg_of_add_eq_zero_right hst
    rw [div_eq_mul_inv, mul_comm, mul_smul, neg_smul, ← this, smul_smul, inv_mul_cancel₀ ht,
      one_smul]
  refine ⟨-s / t, fun hc => hl₂ (by rw [hb, hc, zero_smul]), fun x => ?_⟩
  have e₁ : f₁ x = f₁.linear (x - v) := by rw [aff_eq f₁ x v, h₁, add_zero]
  have e₂ : f₂ x = f₂.linear (x - v) := by rw [aff_eq f₂ x v, h₂, add_zero]
  rw [e₂, e₁, hb, LinearMap.smul_apply, smul_eq_mul]

/-- An affine functional that is nonzero at `v` keeps its sign on a ball around `v`. -/
theorem exists_ball_sign {f : E →ᴬ[ℝ] ℝ} {v : E} (hf : f v ≠ 0) :
    ∃ r > 0, ∀ x ∈ Metric.ball v r, (f v < 0 ↔ f x < 0) ∧ f x ≠ 0 := by
  have hcont : Continuous f := f.cont
  rcases lt_or_gt_of_ne hf with h | h
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt hcont continuous_const) v h
    exact ⟨r, hr, fun x hx => ⟨⟨fun _ => hball hx, fun _ => h⟩, (hball hx).ne⟩⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hcont) v h
    exact ⟨r, hr, fun x hx => ⟨⟨fun h' => absurd h' (not_lt.2 h.le),
      fun h' => absurd (hball hx) (not_lt.2 h'.le)⟩, (hball hx).ne'⟩⟩

variable {ι : Type*} [Finite ι] {m : ι → ℕ}

/-- **A PL map near a point off the codimension-2 skeleton is two affine maps on two closed
half-spaces.** -/
theorem exists_two_piece (g : ∀ i, Fin (m i) → E →ᴬ[ℝ] ℝ) (A : ι → E →ᴬ[ℝ] F) {G : E → F}
    {V : Set E} (hcov : V ⊆ ⋃ i, {x | ∀ l, g i l x ≤ 0})
    (hG : ∀ i, EqOn G (A i) (V ∩ {x | ∀ l, g i l x ≤ 0})) {v : E} (hv : v ∈ interior V)
    (hS : ∀ i l i' l', g i l v = 0 → g i' l' v = 0 →
      ¬ LinearIndependent ℝ ![(g i l : E →ᵃ[ℝ] ℝ).linear, (g i' l' : E →ᵃ[ℝ] ℝ).linear]) :
    ∃ r > 0, ∃ (φ : E →ᴬ[ℝ] ℝ) (A₁ A₂ : E →ᴬ[ℝ] F), φ v = 0 ∧
      ∀ x ∈ Metric.ball v r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x) := by
  classical
  have := Fintype.ofFinite ι
  -- the index set of all functionals
  set K := Σ i, Fin (m i)
  let gg : K → E →ᴬ[ℝ] ℝ := fun k => g k.1 k.2
  -- a radius on which every functional nonzero at `v` keeps its sign, inside `V`
  have hev : ∀ᶠ x in nhds v, x ∈ V ∧ ∀ k : K, gg k v ≠ 0 →
      (gg k v < 0 ↔ gg k x < 0) ∧ gg k x ≠ 0 := by
    refine (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.1 hv) fun x hx => hx).and
      (Filter.eventually_all.2 fun k => ?_)
    by_cases hk : gg k v = 0
    · exact Filter.Eventually.of_forall fun _ h => absurd hk h
    · obtain ⟨r, hr, h⟩ := exists_ball_sign hk
      exact (Metric.eventually_nhds_iff_ball.2 ⟨r, hr, h⟩).mono fun x hx _ => hx
  obtain ⟨r, hrpos, hrball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hballV : Metric.ball v r ⊆ V := fun x hx => (hrball x hx).1
  have hsign : ∀ k, gg k v ≠ 0 → ∀ x ∈ Metric.ball v r,
      (gg k v < 0 ↔ gg k x < 0) ∧ gg k x ≠ 0 := fun k hk x hx => (hrball x hx).2 k hk
  -- functionals vanishing at `v` with zero linear part vanish identically
  have hzero : ∀ k, gg k v = 0 → (gg k : E →ᵃ[ℝ] ℝ).linear = 0 → ∀ x, gg k x = 0 := by
    intro k hk hl x
    have : gg k x = (gg k : E →ᵃ[ℝ] ℝ).linear (x - v) + gg k v := aff_eq (gg k : E →ᵃ[ℝ] ℝ) x v
    rw [this, hl, hk, LinearMap.zero_apply, add_zero]
  by_cases hwall : ∃ k, gg k v = 0 ∧ (gg k : E →ᵃ[ℝ] ℝ).linear ≠ 0
  · obtain ⟨k₀, hk₀v, hk₀l⟩ := hwall
    set φ := gg k₀
    -- every functional through `v` is a multiple of `φ`
    have hprop : ∀ k, gg k v = 0 → (gg k : E →ᵃ[ℝ] ℝ).linear ≠ 0 →
        ∃ c : ℝ, c ≠ 0 ∧ ∀ x, gg k x = c * φ x := fun k hk hl =>
      exists_eq_smul_of_not_linearIndependent (f₁ := (φ : E →ᵃ[ℝ] ℝ)) (f₂ := gg k) hk₀v hk
        hk₀l hl (hS k₀.1 k₀.2 k.1 k.2 hk₀v hk)
    -- membership on a closed half-ball is decided by a pattern that holds on the open half
    have hside : ∀ (σ : ℝ), σ = 1 ∨ σ = -1 → ∃ A' : E →ᴬ[ℝ] F,
        ∀ x ∈ Metric.ball v r, 0 ≤ σ * φ x → G x = A' x := by
      intro σ hσ
      -- a point strictly on the `σ` side
      obtain ⟨w, hw⟩ : ∃ w, (φ : E →ᵃ[ℝ] ℝ).linear w ≠ 0 := by
        by_contra hcon
        simp only [not_exists, not_not] at hcon
        exact hk₀l (LinearMap.ext hcon)
      set s := σ * (φ : E →ᵃ[ℝ] ℝ).linear w
      have hs : s ≠ 0 := by
        rcases hσ with rfl | rfl <;> simp [s, hw]
      -- `x₀ = v + t • (s • w)` for small `t > 0`
      have hcontpath : Continuous fun t : ℝ => v + t • (s • w) := by fun_prop
      obtain ⟨t, ht, htball⟩ : ∃ t : ℝ, 0 < t ∧ v + t • (s • w) ∈ Metric.ball v r := by
        have : Filter.Tendsto (fun t : ℝ => v + t • (s • w)) (nhdsWithin 0 (Ioi 0))
            (nhds v) := by
          have := hcontpath.tendsto 0
          simp only [zero_smul, add_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        obtain ⟨t, ht1, ht2⟩ := ((this.eventually (Metric.ball_mem_nhds v hrpos)).and
          self_mem_nhdsWithin).exists
        exact ⟨t, ht2, ht1⟩
      set x₀ := v + t • (s • w)
      have hφx₀ : 0 < σ * φ x₀ := by
        have : φ x₀ = (φ : E →ᵃ[ℝ] ℝ).linear (x₀ - v) + φ v := aff_eq (φ : E →ᵃ[ℝ] ℝ) x₀ v
        rw [this, hk₀v, add_zero, show x₀ - v = t • (s • w) by simp [x₀]]
        simp only [map_smul, smul_eq_mul]
        have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
        have : σ * (t * (s * (φ : E →ᵃ[ℝ] ℝ).linear w)) = t * (s * s) := by
          simp only [s]
          ring
        rw [this]
        exact mul_pos ht (mul_self_pos.2 hs)
      -- the piece containing `x₀`
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (hballV htball))
      refine ⟨A i, fun x hx hσx => hG i ⟨hballV hx, fun l => ?_⟩⟩
      -- each inequality of `C i` at `x₀` transfers to `x`
      have hl := hi l
      set k : K := ⟨i, l⟩
      change gg k x ≤ 0
      change gg k x₀ ≤ 0 at hl
      by_cases hkv : gg k v = 0
      · by_cases hkl : (gg k : E →ᵃ[ℝ] ℝ).linear = 0
        · exact (hzero k hkv hkl x).le
        · obtain ⟨c, hc, hcx⟩ := hprop k hkv hkl
          rw [hcx] at hl ⊢
          -- `c * φ x₀ ≤ 0` with `σ φ x₀ > 0` gives `c σ < 0`... so `c * φ x ≤ 0`
          have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
          have hcσ : c * σ ≤ 0 := by
            by_contra hpos
            rw [not_le] at hpos
            have : 0 < (c * σ) * (σ * φ x₀) := mul_pos hpos hφx₀
            nlinarith [hσ2]
          have : c * φ x = (c * σ) * (σ * φ x) := by
            linear_combination (-(c * φ x)) * hσ2
          rw [this]
          exact mul_nonpos_of_nonpos_of_nonneg hcσ hσx
      · obtain ⟨hiff, -⟩ := hsign k hkv x₀ htball
        obtain ⟨hiff', hne'⟩ := hsign k hkv x hx
        have hlt : gg k x₀ < 0 := lt_of_le_of_ne hl (hsign k hkv x₀ htball).2
        exact (hiff'.1 (hiff.2 hlt)).le
    obtain ⟨A₁, hA₁⟩ := hside (-1) (Or.inr rfl)
    obtain ⟨A₂, hA₂⟩ := hside 1 (Or.inl rfl)
    refine ⟨r, hrpos, φ, A₁, A₂, hk₀v, fun x hx => ⟨fun h => hA₁ x hx (by linarith),
      fun h => hA₂ x hx (by linarith)⟩⟩
  · -- no wall through `v`: one piece on the whole ball
    simp only [not_exists, not_and, not_not] at hwall
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (interior_subset hv))
    have hall : ∀ x ∈ Metric.ball v r, G x = A i x := by
      intro x hx
      refine hG i ⟨hballV hx, fun l => ?_⟩
      set k : K := ⟨i, l⟩
      change gg k x ≤ 0
      have hl : gg k v ≤ 0 := hi l
      by_cases hkv : gg k v = 0
      · exact (hzero k hkv (hwall k hkv) x).le
      · have hlt : gg k v < 0 := lt_of_le_of_ne hl hkv
        exact ((hsign k hkv x hx).1.1 hlt).le
    exact ⟨r, hrpos, 0, A i, A i, rfl, fun x hx => ⟨fun _ => hall x hx, fun _ => hall x hx⟩⟩

end Walls

end AdmissiblePrescribable
