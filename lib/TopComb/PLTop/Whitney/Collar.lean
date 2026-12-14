module

public import TopComb.PLTop.PLVocab

@[expose] public section

/-!
# The pushed collar misses `G` (C2♭)

Let `G` be continuous and injective on a compact set `K`, and `γ` a path in `K` over a compact
parameter set `S`. Near each `γ(s₀)`, `G` is two affine maps `A₁`, `A₂` on the two sides of an
affine functional `φ` (`Walls.exists_two_piece`). At each `s`, `𝓜 s` is a bounded set of linear
maps `M : Z → F` (the frames of the push-off). Assume the frames near `s₀` are complementary to
every `L_λ = (1 - λ) A₁ + λ A₂`, `λ ∈ [0, 1]`.

`collar`: then there is `r₀ > 0` with `G(γ s) + M z ∉ G(K)` for `0 < ‖z‖ ≤ r₀`.
`collar_family` is the same statement for a continuous family `γ : X → E` of base points over a
compact subset of any topological space (the chart of C1♭ uses base points in a thin
neighbourhood of the path).

Two points on opposite sides of the wall differ under `G` by `L_λ` applied to their difference
(`sub_eq_of_two_piece`): split the segment at the wall.
-/

noncomputable section

open Set Filter Topology Metric

namespace TopComb

namespace Collar

variable {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The linear part `(1 - λ) A₁ + λ A₂` along the segment between two affine maps. -/
def linMix (A₁ A₂ : E →ᴬ[ℝ] F) (l : ℝ) : E →ₗ[ℝ] F :=
  (1 - l) • (A₁ : E →ᵃ[ℝ] F).linear + l • (A₂ : E →ᵃ[ℝ] F).linear

theorem aff_sub (A : E →ᴬ[ℝ] F) (x y : E) : A x - A y = (A : E →ᵃ[ℝ] F).linear (x - y) := by
  have := (A : E →ᵃ[ℝ] F).linear_apply_vsub x y
  simpa [vsub_eq_sub] using this.symm

/-- Across the wall, the difference of `G` is `L_λ` applied to the difference, some `λ ∈ [0, 1]`.
Here `x₁` is on the `A₁` side and `x₂` on the `A₂` side. -/
theorem sub_eq_of_cross {G : E → F} {c : E} {r : ℝ} {φ : E →ᴬ[ℝ] ℝ} {A₁ A₂ : E →ᴬ[ℝ] F}
    (hG : ∀ x ∈ ball c r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x))
    {x₁ x₂ : E} (h₁ : x₁ ∈ ball c r) (h₂ : x₂ ∈ ball c r) (hφ₁ : φ x₁ ≤ 0) (hφ₂ : 0 ≤ φ x₂) :
    ∃ l ∈ Icc (0 : ℝ) 1, G x₂ - G x₁ = linMix A₁ A₂ l (x₂ - x₁) := by
  set τ : ℝ := -φ x₁ / (φ x₂ - φ x₁) with hτ
  by_cases heq : φ x₂ - φ x₁ = 0
  · -- both on the wall
    have h0₁ : φ x₁ = 0 := by linarith
    have h0₂ : φ x₂ = 0 := by linarith
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [(hG x₂ h₂).1 h0₂.le, (hG x₁ h₁).1 hφ₁, aff_sub]
    simp [linMix]
  have hpos : 0 < φ x₂ - φ x₁ := lt_of_le_of_ne (by linarith) (Ne.symm heq)
  have hτ0 : 0 ≤ τ := div_nonneg (by linarith) hpos.le
  have hτ1 : τ ≤ 1 := (div_le_one hpos).2 (by linarith)
  set xs := AffineMap.lineMap x₁ x₂ τ with hxs
  have hφs : φ xs = 0 := by
    have : φ xs = AffineMap.lineMap (φ x₁) (φ x₂) τ :=
      (φ : E →ᵃ[ℝ] ℝ).apply_lineMap x₁ x₂ τ
    rw [this, AffineMap.lineMap_apply_ring', hτ, div_mul_cancel₀ _ heq]
    ring
  have hxs_mem : xs ∈ ball c r :=
    (convex_ball c r).lineMap_mem h₁ h₂ ⟨hτ0, hτ1⟩
  have hs₁ : G xs = A₁ xs := (hG xs hxs_mem).1 hφs.le
  have hs₂ : G xs = A₂ xs := (hG xs hxs_mem).2 hφs.ge
  refine ⟨1 - τ, ⟨by linarith, by linarith⟩, ?_⟩
  have e₁ : xs - x₁ = τ • (x₂ - x₁) := by
    rw [hxs, AffineMap.lineMap_apply_module']
    simp [smul_sub]
  have e₂ : x₂ - xs = (1 - τ) • (x₂ - x₁) := by
    rw [hxs, AffineMap.lineMap_apply_module']
    simp [smul_sub, sub_smul]
    abel
  calc G x₂ - G x₁ = (A₂ x₂ - A₂ xs) + (A₁ xs - A₁ x₁) := by
        rw [(hG x₂ h₂).2 hφ₂, (hG x₁ h₁).1 hφ₁, ← hs₁, hs₂]
        abel
    _ = linMix A₁ A₂ (1 - τ) (x₂ - x₁) := by
        rw [aff_sub, aff_sub, e₁, e₂]
        simp only [linMix, LinearMap.add_apply, LinearMap.smul_apply, map_smul]
        rw [sub_sub_cancel]
        abel

/-- For any two points of the ball, the difference of `G` is `L_λ` of the difference. -/
theorem sub_eq_of_two_piece {G : E → F} {c : E} {r : ℝ} {φ : E →ᴬ[ℝ] ℝ} {A₁ A₂ : E →ᴬ[ℝ] F}
    (hG : ∀ x ∈ ball c r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x))
    {x₁ x₂ : E} (h₁ : x₁ ∈ ball c r) (h₂ : x₂ ∈ ball c r) :
    ∃ l ∈ Icc (0 : ℝ) 1, G x₂ - G x₁ = linMix A₁ A₂ l (x₂ - x₁) := by
  rcases le_total (φ x₁) 0 with hφ₁ | hφ₁ <;> rcases le_total (φ x₂) 0 with hφ₂ | hφ₂
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [(hG x₂ h₂).1 hφ₂, (hG x₁ h₁).1 hφ₁, aff_sub]
    simp [linMix]
  · exact sub_eq_of_cross hG h₁ h₂ hφ₁ hφ₂
  · obtain ⟨l, hl, h⟩ := sub_eq_of_cross hG h₂ h₁ hφ₂ hφ₁
    refine ⟨l, hl, ?_⟩
    rw [← neg_sub, h, ← map_neg, neg_sub]
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [(hG x₂ h₂).2 hφ₂, (hG x₁ h₁).2 hφ₁, aff_sub]
    simp [linMix]

/-- A property of radii that is antitone and holds locally on a compact set holds uniformly. -/
theorem exists_pos_forall_of_compact {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsCompact S) {P : ℝ → X → Prop} (hP : ∀ r r' x, r' ≤ r → P r x → P r' x)
    (hloc : ∀ x ∈ S, ∃ r > 0, ∀ᶠ y in 𝓝[S] x, P r y) :
    ∃ r > 0, ∀ x ∈ S, P r x := by
  refine hS.induction_on (p := fun t => ∃ r > 0, ∀ x ∈ t, P r x) ⟨1, one_pos, by simp⟩
    (fun t t' htt' ⟨r, hr, h⟩ => ⟨r, hr, fun x hx => h x (htt' hx)⟩)
    (fun t t' ⟨r, hr, h⟩ ⟨r', hr', h'⟩ => ⟨min r r', lt_min hr hr', fun x hx => ?_⟩)
    (fun x hx => ?_)
  · rcases hx with hx | hx
    · exact hP r _ x (min_le_left _ _) (h x hx)
    · exact hP r' _ x (min_le_right _ _) (h' x hx)
  · obtain ⟨r, hr, hev⟩ := hloc x hx
    exact ⟨{y | P r y}, hev, r, hr, fun y hy => hy⟩

/-- **The pushed collar misses `G`, for a family of base points.** As `Collar.collar`, with the
base points `γ x` (`x` in a compact set `S` of any topological space) instead of `γ s`, `s ∈ ℝ`. -/
theorem collar_family {X : Type*} [TopologicalSpace X] {G : E → F} {K : Set E} (hK : IsCompact K)
    (hGc : ContinuousOn G K) (hinj : InjOn G K) {S : Set X} (hS : IsCompact S) {γ : X → E}
    (hγ : ContinuousOn γ S) (hγK : ∀ s ∈ S, γ s ∈ K) {𝓜 : X → Set (Z →L[ℝ] F)} {C : ℝ}
    (hC : ∀ s ∈ S, ∀ M ∈ 𝓜 s, ‖M‖ ≤ C)
    (hloc : ∀ s₀ ∈ S, ∃ r > 0, ∃ (φ : E →ᴬ[ℝ] ℝ) (A₁ A₂ : E →ᴬ[ℝ] F),
      (∀ x ∈ ball (γ s₀) r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x)) ∧
      ∀ᶠ s in 𝓝[S] s₀, ∀ M ∈ 𝓜 s, ∀ l ∈ Icc (0 : ℝ) 1, ∀ z w,
        M z + linMix A₁ A₂ l w = 0 → z = 0) :
    ∃ r₀ > 0, ∀ s ∈ S, ∀ M ∈ 𝓜 s, ∀ z, z ≠ 0 → ‖z‖ ≤ r₀ → ∀ v ∈ K, G v ≠ G (γ s) + M z := by
  refine exists_pos_forall_of_compact hS
    (P := fun r s => ∀ M ∈ 𝓜 s, ∀ z, z ≠ 0 → ‖z‖ ≤ r → ∀ v ∈ K, G v ≠ G (γ s) + M z)
    (fun r r' s hr' h M hM z hz hzr => h M hM z hz (hzr.trans hr')) ?_
  intro s₀ hs₀
  obtain ⟨r, hr, φ, A₁, A₂, hG, hev⟩ := hloc s₀ hs₀
  -- `G` of the part of `K` outside `ball (γ s₀) (r / 2)` stays away from `G (γ s₀)`
  set K' := K ∩ (ball (γ s₀) (r / 2))ᶜ
  have hK' : IsCompact (G '' K') :=
    (hK.inter_right isOpen_ball.isClosed_compl).image_of_continuousOn
      (hGc.mono inter_subset_left)
  have hnot : G (γ s₀) ∉ G '' K' := by
    rintro ⟨v, ⟨hvK, hvb⟩, hv⟩
    rw [hinj hvK (hγK s₀ hs₀) hv] at hvb
    exact hvb (mem_ball_self (by linarith))
  obtain ⟨η, hη, hηK⟩ : ∃ η > 0, ∀ v ∈ K', η ≤ dist (G v) (G (γ s₀)) := by
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hK'.isClosed.isOpen_compl _ hnot
    refine ⟨η, hη, fun v hv => not_lt.1 fun hlt => hball (mem_ball.2 hlt) ⟨v, hv, rfl⟩⟩
  have hGγ : ContinuousOn (fun s => G (γ s)) S := hGc.comp hγ fun s hs => hγK s hs
  set D := max C 0 + 1 with hD
  have hC0 : 0 ≤ D := by positivity
  have hCD : C ≤ D := by rw [hD]; linarith [le_max_left C 0]
  refine ⟨η / (2 * D + 1), div_pos hη (by linarith), ?_⟩
  have h1 : ∀ᶠ s in 𝓝[S] s₀, dist (G (γ s)) (G (γ s₀)) < η / 2 :=
    (hGγ s₀ hs₀).eventually (ball_mem_nhds _ (by linarith))
  have h2 : ∀ᶠ s in 𝓝[S] s₀, dist (γ s) (γ s₀) < r :=
    (hγ s₀ hs₀).eventually (ball_mem_nhds _ hr)
  filter_upwards [hev, h1, h2, self_mem_nhdsWithin] with s hsM hs1 hs2 hsS
  intro M hM z hz hzr v hvK hv
  -- `v` is close to `γ s₀`
  have hMz : ‖M z‖ < η / 2 := by
    have hden : 0 < 2 * D + 1 := by linarith
    calc ‖M z‖ ≤ ‖M‖ * ‖z‖ := M.le_opNorm z
      _ ≤ D * (η / (2 * D + 1)) :=
          mul_le_mul (by linarith [hC s hsS M hM]) hzr (norm_nonneg _) hC0
      _ < η / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ hden two_pos]
          nlinarith
  have hvb : v ∈ ball (γ s₀) (r / 2) := by
    by_contra hvb
    have := hηK v ⟨hvK, hvb⟩
    have : dist (G v) (G (γ s₀)) < η := by
      rw [hv]
      calc dist (G (γ s) + M z) (G (γ s₀)) ≤ dist (G (γ s) + M z) (G (γ s)) +
            dist (G (γ s)) (G (γ s₀)) := dist_triangle _ _ _
        _ < η / 2 + η / 2 := by
            rw [dist_eq_norm, add_sub_cancel_left]
            exact add_lt_add hMz hs1
        _ = η := by ring
    linarith
  have hv' : v ∈ ball (γ s₀) r := ball_subset_ball (by linarith) hvb
  obtain ⟨l, hl, hdiff⟩ := sub_eq_of_two_piece hG hv' (mem_ball.2 hs2)
  apply hz
  refine hsM M hM l hl z (γ s - v) ?_
  rw [← hdiff, hv]
  abel

/-- **The pushed collar misses `G`.** The case of `collar_family` for a path. -/
theorem collar {G : E → F} {K : Set E} (hK : IsCompact K) (hGc : ContinuousOn G K)
    (hinj : InjOn G K) {S : Set ℝ} (hS : IsCompact S) {γ : ℝ → E} (hγ : ContinuousOn γ S)
    (hγK : ∀ s ∈ S, γ s ∈ K) {𝓜 : ℝ → Set (Z →L[ℝ] F)} {C : ℝ}
    (hC : ∀ s ∈ S, ∀ M ∈ 𝓜 s, ‖M‖ ≤ C)
    (hloc : ∀ s₀ ∈ S, ∃ r > 0, ∃ (φ : E →ᴬ[ℝ] ℝ) (A₁ A₂ : E →ᴬ[ℝ] F),
      (∀ x ∈ ball (γ s₀) r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x)) ∧
      ∀ᶠ s in 𝓝[S] s₀, ∀ M ∈ 𝓜 s, ∀ l ∈ Icc (0 : ℝ) 1, ∀ z w,
        M z + linMix A₁ A₂ l w = 0 → z = 0) :
    ∃ r₀ > 0, ∀ s ∈ S, ∀ M ∈ 𝓜 s, ∀ z, z ≠ 0 → ‖z‖ ≤ r₀ → ∀ v ∈ K, G v ≠ G (γ s) + M z :=
  collar_family hK hGc hinj hS hγ hγK hC hloc

end Collar

end TopComb
