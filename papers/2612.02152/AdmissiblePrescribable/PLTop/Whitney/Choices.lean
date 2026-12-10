module

public import AdmissiblePrescribable.PLTop.Whitney.Band
public import AdmissiblePrescribable.PLTop.Whitney.Path

@[expose] public section

/-!
# Analytic lemmas for the choices of C2♭

Thickenings of compact sets inside open sets, uniform continuity, compactness of cones, PL-ness of
the two-segment path and of polygons, and the bound of the frame displacement.
-/

noncomputable section

open Set Metric

namespace AdmissiblePrescribable

theorem exists_thick {E : Type*} [PseudoMetricSpace E] {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) : ∃ δ > 0, ∀ w, ∀ z ∈ K, dist w z < δ → w ∈ U := by
  obtain ⟨δ, hδ, h⟩ := hK.exists_thickening_subset_open hU hKU
  exact ⟨δ, hδ, fun w z hz hwz => h (mem_thickening_iff.2 ⟨z, hz, hwz⟩)⟩

theorem exists_unif {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] {S : Set E}
    {f : E → F} (hS : IsCompact S) (hf : ContinuousOn f S) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S, dist x y < δ → dist (f x) (f y) < ε :=
  Metric.uniformContinuousOn_iff.1 (hS.uniformContinuousOn_of_continuous hf) ε hε

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coneOver_eq_image (c : E) (Λ : Set E) :
    coneOver c Λ = (fun x : E × ℝ => AffineMap.lineMap c x.1 x.2) '' (Λ ×ˢ Icc 0 1) := by
  ext w
  constructor
  · rintro ⟨z, hz, t, ht, rfl⟩; exact ⟨(z, t), ⟨hz, ht⟩, rfl⟩
  · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩; exact ⟨z, hz, t, ht, rfl⟩

theorem isCompact_coneOver (c : E) {Λ : Set E} (hΛ : IsCompact Λ) : IsCompact (coneOver c Λ) := by
  rw [coneOver_eq_image]
  refine (hΛ.prod isCompact_Icc).image ?_
  simp only [AffineMap.lineMap_apply_module']
  fun_prop

theorem dist_lineMap_le {c c' w w' : E} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    dist (AffineMap.lineMap c w r) (AffineMap.lineMap c' w' r) ≤ dist c c' + dist w w' := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, AffineMap.lineMap_apply_module,
    AffineMap.lineMap_apply_module]
  calc ‖(1 - r) • c + r • w - ((1 - r) • c' + r • w')‖
      = ‖(1 - r) • (c - c') + r • (w - w')‖ := by congr 1; module
    _ ≤ (1 - r) * ‖c - c'‖ + r * ‖w - w'‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hr.2]),
          Real.norm_of_nonneg hr.1]
    _ ≤ ‖c - c'‖ + ‖w - w'‖ := by
        nlinarith [norm_nonneg (c - c'), norm_nonneg (w - w'), hr.1, hr.2]

theorem isPL_apexPath {n : ℕ} (a c b : Fin n → ℝ) :
    TauCeti.IsPiecewiseAffineOn (apexPath a c b) univ := by
  have hs : TauCeti.IsPiecewiseAffineOn (fun s : ℝ => s) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap univ
  have h1 : TauCeti.IsPiecewiseAffineOn (fun s : ℝ => AffineMap.lineMap a c (2 * s)) univ :=
    ((Box.pl_const_mul hs 2).smul_const (c - a)).vadd (TauCeti.isPiecewiseAffineOn_vconst a _)
      |>.congr fun s _ => by simp [AffineMap.lineMap_apply_module']
  have h2 : TauCeti.IsPiecewiseAffineOn (fun s : ℝ => AffineMap.lineMap c b (2 * s - 1)) univ :=
    (((Box.pl_const_mul hs 2).sub (TauCeti.isPiecewiseAffineOn_const 1 _)).smul_const
      (b - c)).vadd (TauCeti.isPiecewiseAffineOn_vconst c _)
      |>.congr fun s _ => by simp [AffineMap.lineMap_apply_module']
  have := TauCeti.IsPiecewiseAffineOn.glue_le (φ := fun s : ℝ => s - 1 / 2) isPolyhedron_univ
    (hs.sub (TauCeti.isPiecewiseAffineOn_const _ _)) (h1.mono (subset_univ _))
    (h2.mono (subset_univ _)) fun s _ hs0 => by
      have : s = 1 / 2 := by linarith
      subst this
      norm_num
  refine this.congr fun s _ => ?_
  simp only [apexPath, sub_nonpos]

theorem isPL_polygon (N : ℕ) (b : ℕ → ℝ) (P : ℕ → E) :
    TauCeti.IsPiecewiseAffineOn (polygon N b P) univ :=
  ((isPL_coneRect N b P 0).comp ((TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap univ).prodMk
      (TauCeti.isPiecewiseAffineOn_const 0 _)) (mapsTo_univ _ _)).congr
    fun t _ => (coneRect_zero N b P 0 t).symm

/-- The frame displacement is bounded. -/
theorem Steps.exists_disp_bound {d p : ℕ} (S : Steps d p) (hab : ∀ k, S.a k < S.b k) :
    ∃ C, 0 ≤ C ∧ ∀ s z, (∀ i, |z i| ≤ 1) → ‖S.disp s z‖ ≤ C * ‖z‖ := by
  obtain ⟨C, hC, hb⟩ := S.exists_bound
  refine ⟨C, hC, fun s z hz => ?_⟩
  obtain ⟨M, ⟨μ, hμ, -, -, rfl⟩, heq⟩ := S.disp_mem hab s hz
  rw [heq]
  exact hb μ hμ z

end AdmissiblePrescribable
