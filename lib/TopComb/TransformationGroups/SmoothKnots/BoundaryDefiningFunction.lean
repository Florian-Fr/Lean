module

public import TauCeti.Geometry.Manifold.Boundary.TransitionNormal
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Defining functions of the boundary

* `TopComb.exists_boundaryDefiningFunction`: on a compact smooth manifold with boundary `X` there
  is a smooth function `f ≥ 0` that vanishes exactly on `∂X` and has a nonzero differential there.
-/

@[expose] public section

noncomputable section

open Set Function Manifold Topology TauCeti

open scoped ContDiff Manifold

namespace TopComb

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]

/-- **Defining functions of the boundary** exist on compact manifolds with boundary. -/
theorem exists_boundaryDefiningFunction :
    ∃ f : X → ℝ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, f x = 0 ↔ (𝓡∂ (m + 1)).IsBoundaryPoint x) ∧
      ∀ x, f x = 0 → ∃ u : EuclideanSpace ℝ (Fin (m + 1)),
        (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x u : ℝ) ≠ 0 := by
  classical
  let I := 𝓡∂ (m + 1)
  let U : X → Set X := fun x ↦ (chartAt (EuclideanHalfSpace (m + 1)) x).source
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover U fun x _ ↦ chart_source_mem_nhds _ x
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i : t ↦ U i) (fun i ↦ (chartAt _ (i : X)).open_source) (by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht.2 hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  let g : t → X → ℝ := fun i x ↦ extChartAt I (i : X) x 0
  let pr : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hgs : ∀ i : t, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (g i) (U i) := fun i ↦
    pr.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt (I := I) (x := (i : X)))
  have hg0 : ∀ (i : t) x, 0 ≤ g i x := fun i x ↦
    (chartAt (EuclideanHalfSpace (m + 1)) (i : X) x).2
  have hgb : ∀ (i : t), ∀ x ∈ U i, g i x = 0 ↔ I.IsBoundaryPoint x := fun i x hx ↦
    (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff hx).symm
  let f : X → ℝ := fun x ↦ ∑ i, ρ i x * g i x
  have hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x ↦ ρ i x * g i x := fun i ↦
    ρ.contMDiff_smul fun x hx ↦ (hgs i).contMDiffAt ((chartAt _ (i : X)).open_source.mem_nhds
      (hρ i hx))
  have hsum : ∀ x, ∑ i, ρ i x = 1 := fun x ↦ by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ x)
  have hex : ∀ x, ∃ i, 0 < ρ i x := fun x ↦ ρ.exists_pos_of_mem (mem_univ x)
  have hmem : ∀ i x, ρ i x ≠ 0 → x ∈ U i := fun i x h ↦ hρ i (subset_closure h)
  refine ⟨f, contMDiff_finsetSum fun i _ ↦ hf i, fun x ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (ρ.nonneg i x) (hg0 i x), fun x ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun x hx ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hex x
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (ρ.nonneg i x) (hg0 i x)).1 h i (Finset.mem_univ i)
    exact (hgb i x (hmem i x hi.ne')).1 ((mul_eq_zero.1 h1).resolve_left hi.ne')
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : ρ i x = 0
    · rw [h1, zero_mul]
    · rw [(hgb i x (hmem i x h1)).2 h, mul_zero]
  · have hxb : I.IsBoundaryPoint x := by
      obtain ⟨i, hi⟩ := hex x
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (ρ.nonneg i x) (hg0 i x)).1 hx i (Finset.mem_univ i)
      exact (hgb i x (hmem i x hi.ne')).1 ((mul_eq_zero.1 h1).resolve_left hi.ne')
    let e : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
    let D : t → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := fun i ↦ mfderiv I 𝓘(ℝ, ℝ) (g i) x
    -- The differentials of the local functions are positive on the same vector.
    have hd : ∀ i : t, x ∈ U i → 0 < D i e := by
      intro i hi
      have h1 : x ∈ (extChartAt I (i : X)).source := by rwa [extChartAt_source]
      have : IsManifold I 1 X := .of_le (n := ∞) (by simp)
      obtain ⟨a, ha, h2⟩ := tangentCoordChange_normal_pos hxb (mem_extChartAt_source x) h1
      have h3 : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
          (extChartAt I (i : X)) x :=
        (contMDiffAt_extChartAt' (n := 1) hi).mdifferentiableAt (by simp)
      have h4 : mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (extChartAt I (i : X)) x =
          tangentCoordChange I x i x := by
        rw [mfderiv, ite_eq_left h3, tangentCoordChange_def]
        rfl
      have h5 : D i e =
          pr (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (extChartAt I (i : X)) x e) := by
        have h6 := pr.hasMFDerivAt.comp x h3.hasMFDerivAt
        exact congrArg (fun D : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ ↦ D e) h6.mfderiv
      rw [h5, h4]
      exact lt_of_lt_of_eq (by simpa [e] using ha) (h2 e).symm
    have h1 : ∀ i, HasMFDerivAt I 𝓘(ℝ, ℝ) (⇑(ρ i) * g i) x (ρ i x • D i) := by
      intro i
      by_cases hi : x ∈ tsupport (ρ i)
      · let R : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) (ρ i) x
        have h2 : HasMFDerivAt I 𝓘(ℝ, ℝ) (ρ i) x R :=
          ((ρ i).contMDiff.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
        have h3 : HasMFDerivAt I 𝓘(ℝ, ℝ) (g i) x (D i) :=
          (((hgs i).contMDiffAt ((chartAt _ (i : X)).open_source.mem_nhds
            (hρ i hi))).mdifferentiableAt (by simp)).hasMFDerivAt
        have h4 : ρ i x • D i + g i x • R = ρ i x • D i := by
          rw [(hgb i x (hρ i hi)).2 hxb, zero_smul, add_zero]
        exact h4 ▸ h2.mul h3
      · have h2 : ρ i x = 0 := by
          by_contra h
          exact hi (subset_closure h)
        rw [h2, zero_smul]
        refine (hasMFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hi] with y hy
        simp [hy]
    let S : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := ∑ i, ρ i x • D i
    have h2 : HasMFDerivAt I 𝓘(ℝ, ℝ) f x S := by
      have h3 := HasMFDerivAt.sum (t := Finset.univ) fun i _ ↦ h1 i
      have h4 : f = ∑ i, (⇑(ρ i) * g i) := by
        ext y
        simp [f]
      rw [h4]
      exact h3
    refine ⟨e, ?_⟩
    have h3 : S e = ∑ i, ρ i x * D i e := by
      simp [S]
    rw [h2.mfderiv]
    change S e ≠ 0
    rw [h3]
    refine ne_of_gt ?_
    obtain ⟨i, hi⟩ := hex x
    refine Finset.sum_pos' (fun j _ ↦ ?_)
      ⟨i, Finset.mem_univ i, mul_pos hi (hd i (hmem i x hi.ne'))⟩
    by_cases h4 : ρ j x = 0
    · rw [h4, zero_mul]
    · exact mul_nonneg (ρ.nonneg j x) (hd j (hmem j x h4)).le

end TopComb
