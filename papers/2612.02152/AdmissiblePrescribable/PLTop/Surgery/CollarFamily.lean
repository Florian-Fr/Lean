module

public import AdmissiblePrescribable.PLTop.Whitney.Collar

@[expose] public section

/-!
# The collar for a family of base points (C1♭)

`Collar.collar` (`Whitney/Collar.lean`) pushes off from base points `γ s` on a path. The
chart `Ξ(w, n) = G(w) + Disp(σ(w), n)` of C1♭ uses base points `w` in a thin neighbourhood of
the path (the U-turn and its shift). `collar_family` is the same statement and proof, with the
path replaced by a continuous family `γ : X → E` over a compact subset of any topological space.
-/

noncomputable section

open Set Filter Topology Metric

namespace AdmissiblePrescribable

namespace Collar

variable {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **The pushed collar misses `G`, for a family of base points.** As `Collar.collar`, with the
base points `b x` (`x` in a compact set `S` of any topological space) instead of `γ s`, `s ∈ ℝ`. -/
theorem collar_family {X : Type*} [TopologicalSpace X] {G : E → F} {K : Set E} (hK : IsCompact K) (hGc : ContinuousOn G K)
    (hinj : InjOn G K) {S : Set X} (hS : IsCompact S) {γ : X → E} (hγ : ContinuousOn γ S)
    (hγK : ∀ s ∈ S, γ s ∈ K) {𝓜 : X → Set (Z →L[ℝ] F)} {C : ℝ}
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

end Collar

end AdmissiblePrescribable
