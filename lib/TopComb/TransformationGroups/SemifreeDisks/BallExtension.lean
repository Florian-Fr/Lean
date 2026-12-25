module

public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.HalfSpaceExtension
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth extension from the closed ball

A function on `P × X` that is smooth on `P × D` for the closed unit ball `D` of a Euclidean space
`X`, up to the boundary, agrees on `P × D` with a smooth function on `P × X`
(`exists_contDiff_extension_closedBall`). Near a boundary point the extension across a half space is
used in polar coordinates; the local extensions are joined by a partition of unity.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Manifold
open scoped ContDiff

namespace TopComb.SemifreeDisks

variable {P X F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The extension near a boundary point. -/
theorem exists_local_extension_closedBall {f : P × X → F}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ closedBall 0 1)) (u : P) {x : X} (hx : ‖x‖ = 1) :
    ∃ O ∈ 𝓝 (u, x), ∃ g : P × X → F, ContDiffOn ℝ ∞ g O ∧
      ∀ p ∈ O, p.2 ∈ closedBall (0 : X) 1 → g p = f p := by
  -- Polar coordinates.
  let G : (P × X) × ℝ → F := fun p ↦ f (p.1.1, ((1 - p.2) * ‖p.1.2‖⁻¹) • p.1.2)
  let U : Set ((P × X) × ℝ) := {p | p.1.2 ≠ 0 ∧ p.2 < 1}
  have hU : IsOpen U :=
    (isOpen_ne_fun (f := fun p : (P × X) × ℝ ↦ p.1.2) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun p : (P × X) × ℝ ↦ p.2) (by fun_prop) continuous_const)
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hG : ContDiffOn ℝ ∞ G (U ∩ univ ×ˢ Ici 0) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : (P × X) × ℝ ↦ ‖p.1.2‖) (U ∩ univ ×ˢ Ici 0) :=
      ((contDiff_snd.comp contDiff_fst).contDiffOn).norm ℝ fun p hp ↦ hp.1.1
    refine hf.comp ((contDiff_fst.comp contDiff_fst).contDiffOn.prodMk
      (((contDiff_const.sub contDiff_snd).contDiffOn.mul (h1.inv fun p hp ↦
        norm_ne_zero_iff.2 hp.1.1)).smul (contDiff_snd.comp contDiff_fst).contDiffOn))
      fun p hp ↦ ⟨mem_univ _, ?_⟩
    have h2 : 0 ≤ p.2 := hp.2.2
    have h3 : p.2 < 1 := hp.1.2
    rw [mem_closedBall_zero_iff, norm_smul, norm_mul, norm_inv, norm_norm,
      inv_mul_cancel_right₀ (norm_ne_zero_iff.2 hp.1.1), Real.norm_of_nonneg (by linarith)]
    linarith
  obtain ⟨V, hV, hxV, hVU, g, hg, hgG⟩ :=
    DifferentialGeometry.Analysis.exists_contDiffOn_extension_across_halfSpace_boundary hU
      (show ((u, x), (0 : ℝ)) ∈ U from ⟨hx0, one_pos⟩) hG
  let c : P × X → (P × X) × ℝ := fun p ↦ (p, 1 - ‖p.2‖)
  have hc : Continuous c := by fun_prop
  refine ⟨c ⁻¹' V, (hV.preimage hc).mem_nhds ?_, fun p ↦ g (c p), hg.comp ?_ fun p hp ↦ hp,
    fun p hp hp' ↦ ?_⟩
  · change ((u, x), 1 - ‖x‖) ∈ V
    rwa [hx, sub_self]
  · exact contDiffOn_id.prodMk (contDiffOn_const.sub
      (contDiffOn_snd.norm ℝ fun p hp ↦ (hVU hp).1))
  · have hp0 : p.2 ≠ 0 := (hVU hp).1
    refine (hgG ⟨hp, mem_univ _, sub_nonneg.2 (mem_closedBall_zero_iff.1 hp')⟩).trans ?_
    change f (p.1, ((1 - (1 - ‖p.2‖)) * ‖p.2‖⁻¹) • p.2) = f p
    rw [sub_sub_cancel, mul_inv_cancel₀ (norm_ne_zero_iff.2 hp0), one_smul]

/-- **Smooth extension from the closed ball**, with parameters. -/
theorem exists_contDiff_extension_closedBall {f : P × X → F}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ closedBall 0 1)) :
    ∃ g : P × X → F, ContDiff ℝ ∞ g ∧ ∀ u, ∀ x ∈ closedBall (0 : X) 1, g (u, x) = f (u, x) := by
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, P × X) (n := ⊤)
    (t := fun p : P × X ↦ {v : F | p.2 ∈ closedBall (0 : X) 1 → v = f p})
    (fun p v hv w hw a b _ _ hab hp ↦ by
      rw [hv hp, hw hp, ← add_smul, hab, one_smul]) fun p ↦ by
    rcases lt_trichotomy ‖p.2‖ 1 with h | h | h
    · refine ⟨univ ×ˢ ball 0 1, (isOpen_univ.prod isOpen_ball).mem_nhds
        ⟨mem_univ _, mem_ball_zero_iff.2 h⟩, f, ?_, fun _ _ _ ↦ rfl⟩
      exact (hf.mono (prod_mono_right ball_subset_closedBall)).contMDiffOn
    · obtain ⟨O, hO, g, hg, hgf⟩ := exists_local_extension_closedBall hf p.1 h
      exact ⟨O, hO, g, hg.contMDiffOn, hgf⟩
    · refine ⟨{p | 1 < ‖p.2‖}, (isOpen_lt continuous_const (by fun_prop)).mem_nhds h, fun _ ↦ 0,
        contMDiffOn_const, fun p (hp : 1 < ‖p.2‖) hp' ↦ ?_⟩
      exact absurd (mem_closedBall_zero_iff.1 hp') (not_le.2 hp)
  exact ⟨g, contMDiff_iff_contDiff.1 g.contMDiff, fun u x hx ↦ hg (u, x) hx⟩

end TopComb.SemifreeDisks
