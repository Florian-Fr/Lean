module

public import TauCeti.Geometry.Manifold.MFDeriv.LocalInjectivity
public import TauCeti.Geometry.Manifold.Sard.EqualDimension
public import TopComb.IndexClasses.KoszulBundles

@[expose] public section

/-!
# Finite fibres of maps into a projective space

By the theorem of Sard, a differentiable map from a compact manifold of dimension `2N` into `ℂPᴺ`
has a finite fibre over the line of `(1, c)` for some `c ∈ ℂᴺ`
(`TopComb.IndexClasses.exists_finite_fibre`).
-/

noncomputable section

open Set Function Topology Module Filter Manifold
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.Geometry TauCeti

open scoped ContDiff Manifold InnerProductSpace

namespace TopComb.IndexClasses

variable {N : ℕ}

/-- The affine coordinates of a line, from the projection onto the line. -/
def affineCoord (A : Op (N + 1)) (i : Fin N) : ℂ := A (bas 0) i.succ / A (bas 0) 0

theorem lineProj_center (c : Fin N → ℂ) : lineProj (N + 1) (center c) (bas 0) 0 ≠ 0 ∧
    affineCoord (lineProj (N + 1) (center c)) = c := by
  obtain ⟨u, h, hu, hL⟩ := exists_unit (center c)
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ h _).1 hL.symm
  have h₀ : u 0 = a := by rw [← ha]; exact mul_one _
  have h₁ (i : Fin N) : u i.succ = a * c i := by rw [← ha]; rfl
  have ha₀ : a ≠ 0 := by rintro rfl; exact h (ha.symm.trans (zero_smul _ _))
  have h₂ (i) : lineProj (N + 1) (center c) (bas 0) i = ⟪u, bas 0⟫_ℂ * u i := by
    rw [hL, lineProj_mk hu]
    rfl
  have h₃ : ⟪u, bas 0⟫_ℂ ≠ 0 := by
    rw [EuclideanSpace.inner_single_right, h₀]
    simpa using ha₀
  have h₄ : lineProj (N + 1) (center c) (bas 0) 0 ≠ 0 := by
    rw [h₂, h₀]
    exact mul_ne_zero h₃ ha₀
  refine ⟨h₄, funext fun i ↦ ?_⟩
  rw [affineCoord, div_eq_iff h₄, h₂, h₂, h₁, h₀]
  ring

theorem differentiableAt_affineCoord {A : Op (N + 1)} (h : A (bas 0) 0 ≠ 0) :
    DifferentiableAt ℝ (affineCoord : Op (N + 1) → Fin N → ℂ) A := by
  have h₁ (i : Fin (N + 1)) : DifferentiableAt ℝ (fun A : Op (N + 1) ↦ A (bas 0) i) A :=
    (((EuclideanSpace.proj i : ComplexEuclidean (N + 1) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.apply ℂ _ (bas 0))).restrictScalars ℝ).differentiableAt
  refine differentiableAt_pi.2 fun i ↦ ?_
  simp only [affineCoord, div_eq_mul_inv]
  exact (h₁ i.succ).mul ((h₁ 0).inv h)

variable {F H M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M]
  [CompactSpace M] [IsManifold I 1 M]

/-- **A finite fibre.** Let `f` be a map from a compact manifold of dimension `2N` to `ℂPᴺ` such
that the projection onto the line `f(z)` is a differentiable function of `z`. There is a `c ∈ ℂᴺ`
such that the fibre of `f` over the line of `(1, c)` is finite. -/
theorem exists_finite_fibre (hd : finrank ℝ F = N * 2) {f : M → ComplexLines (N + 1)}
    (hf : Continuous f) (hf' : MDifferentiable I 𝓘(ℝ, Op (N + 1)) fun z ↦ lineProj (N + 1) (f z)) :
    ∃ c : Fin N → ℂ, {z | f z = center c}.Finite := by
  let _ : MeasurableSpace (Fin N → ℂ) := borel _
  have : BorelSpace (Fin N → ℂ) := ⟨rfl⟩
  let h (z : M) : Fin N → ℂ := affineCoord (lineProj (N + 1) (f z))
  have hdim : finrank ℝ F = finrank ℝ (Fin N → ℂ) := by
    rw [hd, finrank_pi_fintype]
    simp
  have hh (z) (hz : lineProj (N + 1) (f z) (bas 0) 0 ≠ 0) : 
      MDifferentiableAt I 𝓘(ℝ, Fin N → ℂ) h z :=
    (differentiableAt_affineCoord hz).mdifferentiableAt.comp z (hf' z)
  have hs := isNullSet_image_of_not_isRegularPoint (I := I) (J := 𝓘(ℝ, Fin N → ℂ)) (f := h)
    (s := {z | lineProj (N + 1) (f z) (bas 0) 0 ≠ 0 ∧ ¬IsRegularPoint I 𝓘(ℝ, Fin N → ℂ) h z}) hdim
    (fun z hz ↦ hh z hz.1) fun z hz ↦ hz.2
  obtain ⟨c, hc⟩ := hs.dense_compl.nonempty
  refine ⟨c, ?_⟩
  have hcl : IsClosed {z | f z = center c} := isClosed_singleton.preimage hf
  refine hcl.isCompact.finite (IsDiscrete.of_nhdsWithin fun z hz ↦ ?_)
  have h₀ : lineProj (N + 1) (f z) (bas 0) 0 ≠ 0 := by
    rw [show f z = _ from hz]
    exact (lineProj_center c).1
  have h₁ : h z = c := by
    change affineCoord (lineProj (N + 1) (f z)) = c
    rw [show f z = _ from hz]
    exact (lineProj_center c).2
  have h₂ : IsRegularPoint I 𝓘(ℝ, Fin N → ℂ) h z := by
    by_contra h₂
    exact hc ⟨z, ⟨h₀, h₂⟩, h₁⟩
  have h₃ := eventually_ne_of_mfderiv_injective ((isRegularPoint_iff_injective_mfderiv hdim).1 h₂)
  obtain ⟨t, ht, hxt⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h₃
  refine le_pure_iff.2 (mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨t, ht, fun w hw ↦ ?_⟩)
  by_contra hwz
  refine hxt ⟨hw.1, hwz⟩ (Eq.trans ?_ h₁.symm)
  change affineCoord (lineProj (N + 1) (f w)) = c
  rw [show f w = _ from hw.2]
  exact (lineProj_center c).2

end TopComb.IndexClasses
