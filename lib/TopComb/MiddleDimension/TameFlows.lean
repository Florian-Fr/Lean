module

public import DifferentialGeometry.Analysis.ODE.Flow.Velocity
public import DifferentialGeometry.Topology.Morse.Strip.Defs

@[expose] public section

/-!
# Tame strips from flows

A strip of a smooth function `f` is tame if there is a smooth flow along which `f` decreases at a
rate in `[0, 1]`, and at the rate `1` at the points of the strip, outside of a compact set
(`TopComb.MiddleDimension.tameStrip_of_flow`).
-/

noncomputable section

open Set Function Topology Manifold
open DifferentialGeometry.Topology

open scoped ContDiff Manifold

namespace TopComb.MiddleDimension

/-- **Tame strips from flows.** -/
theorem tameStrip_of_flow {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [IsManifold I ∞ M] {G : ℝ × M → M}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ G) (h₀ : ∀ x, G (0, x) = x)
    (h₁ : ∀ s t x, G (s + t, x) = G (s, G (t, x))) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {a b : ℝ} {K : Set M} (hK : IsCompact K) (hK' : IsClosed K)
    (h : ∀ x ∉ K, ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ (f x ∈ Icc a b → c = 1) ∧
      ∀ s, f (G (s, x)) = f x - c * s) : TameStrip I f a b := by
  let V : (x : M) → TangentSpace I x := fun x ↦
    mfderiv 𝓘(ℝ, ℝ) I (fun r ↦ G (r, x)) 0 ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
  have hV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ fun x ↦ (⟨x, V x⟩ : TangentBundle I M) :=
    contMDiffOn_univ.1 (DifferentialGeometry.Analysis.ODE.contMDiffOn_velocity isOpen_univ
      hG.contMDiffOn isOpen_univ (fun _ _ ↦ mem_univ _) (fun x _ ↦ h₀ x) fun _ _ ↦ rfl)
  have hγ (x : M) : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun r ↦ G (r, x) :=
    hG.comp (contMDiff_id.prodMk contMDiff_const)
  have hc (x : M) : IsMIntegralCurve (fun r ↦ G (r, x)) V := by
    intro t
    have h2 : (fun r ↦ G (r, x)) = (fun r ↦ G (r, G (t, x))) ∘ fun r ↦ r - t := funext fun r ↦ by
      change G (r, x) = G (r - t, G (t, x))
      rw [← h₁, sub_add_cancel]
    have h3 := ((hγ (G (t, x))).mdifferentiable (by simp) ((fun r : ℝ ↦ r - t) t)).hasMFDerivAt
    have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ ↦ r - t) t (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id t).sub_const t).hasMFDerivAt
    have h5 := HasMFDerivAt.comp (f := fun r : ℝ ↦ r - t) t h3 h4
    rw [← h2] at h5
    refine h5.congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
    have h6 (s₀ : ℝ) (hs : s₀ = 0) (r : ℝ) :
        (mfderiv 𝓘(ℝ, ℝ) I (fun r ↦ G (r, G (t, x))) s₀ r : E) =
          r • (mfderiv 𝓘(ℝ, ℝ) I (fun r ↦ G (r, G (t, x))) 0 (1 : ℝ) : E) := by
      subst hs
      have h7 := (mfderiv 𝓘(ℝ, ℝ) I (fun r ↦ G (r, G (t, x))) 0).map_smul r (1 : ℝ)
      refine Eq.trans (congrArg _ ?_) h7
      exact (mul_one r).symm
    exact h6 _ (sub_self t) r
  refine ⟨V, K, hV, fun x ↦ ⟨_, h₀ x, hc x⟩, hK, hK', fun x hx ↦ ?_⟩
  obtain ⟨c, h0, h1, h2, h3⟩ := h x hx
  have key : (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x)) = -c := by
    have h4 := HasMFDerivAt.comp (f := fun r ↦ G (r, x)) (0 : ℝ)
      (hf.mdifferentiable (by simp) (G (0, x))).hasMFDerivAt
      ((hγ x).mdifferentiable (by simp) 0).hasMFDerivAt
    have h5 : HasDerivAt (fun r ↦ f (G (r, x))) (-c) 0 := by
      have h6 : (fun r ↦ f (G (r, x))) = fun r ↦ f x - c * r := funext h3
      rw [h6]
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_sub (f x)
    have h7 : (mfderiv I 𝓘(ℝ, ℝ) f (G (0, x)) (V x : E) : ℝ) = -c :=
      (DFunLike.congr_fun (hasMFDerivAt_unique h4 h5.hasFDerivAt.hasMFDerivAt) (1 : ℝ)).trans
        (one_mul (-c))
    have h8 (y : M) (hy : y = x) : (mfderiv I 𝓘(ℝ, ℝ) f y (V x : E) : ℝ) =
        (mfderiv I 𝓘(ℝ, ℝ) f x (V x : E) : ℝ) := by
      rw [hy]
    exact (h8 _ (h₀ x)).symm.trans h7
  rw [key]
  exact ⟨⟨neg_le_neg h1, neg_nonpos.2 h0⟩, fun hx' ↦ by rw [h2 hx']⟩

end TopComb.MiddleDimension
