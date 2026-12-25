module

public import TopComb.TransformationGroups.HalfDiskKnots.Slices

/-!
# The part over the flat part of the half disk

Let `W ⊆ B` be properly flat in the half disk `D₊^{k+4}` and let `S` be a family of Gram matrices
over `(D₊^{k+4}, B, W)` whose invariants are `±1`. The restriction of `S` to the flat part
`D^{k+3}` is a family over `(D^{k+3}, S^{k+2}, ∂W)`
(`TopComb.IsProperlyFlat.isGramFamily_flatIncl`), its space has linear slices at all points
(`TopComb.IsProperlyFlat.exists_isLinearSlice_flatIncl`), and `W(S)` has linear boundary slices at
all points over the flat part (`TopComb.IsProperlyFlat.exists_isLinearBoundarySlice`).

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
  Section VI.7, p. 336.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace MulAction Matrix Module Metric TauCeti

namespace TopComb

open AlexanderDuality UpperBall

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

theorem snocPt_initPt_of_eq_zero {m : ℕ} {x : EuclideanSpace ℝ (Fin (m + 1))}
    (h : x (Fin.last m) = 0) : snocPt (initPt x) 0 = x := by
  conv_rhs => rw [← snocPt_initPt x, h]

namespace IsProperlyFlat

variable {k : ℕ}

/-- The collar of the sphere `S^{k+2}` in the disk `D^{k+3}`. -/
abbrev flatBallCollar (k : ℕ) : BoundaryCollar
    (sphere (0 : EuclideanSpace ℝ (Fin (k + 1 + 2))) 1)
    (closedBall (0 : EuclideanSpace ℝ (Fin (k + 1 + 2))) 1) :=
  closedBallCollar _

/-- **The boundary** `∂W = W ∩ S^{k+2}` as a subset of the sphere `S^{k+2} = ∂B`. -/
def rim (W : Set (UpperBall (k + 1 + 2))) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1 + 2))) 1) :=
  {b | flatIncl _ ((flatBallCollar k).bottom b) ∈ W}

variable {W : Set (UpperBall (k + 1 + 2))} (hW : IsProperlyFlat k W)
  {S : C(UpperBall (k + 1 + 2), gramCone)}

include hW

theorem isClosed_rim : IsClosed (rim W) :=
  hW.isClosed.preimage ((flatIncl _).continuous.comp (flatBallCollar k).bottom.continuous)

theorem mem_image_flatBallCollar {y : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1 + 2))) 1} :
    y ∈ (flatBallCollar k).bottom '' rim W ↔ flatIncl _ y ∈ W := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact hb
  · intro h
    obtain ⟨b, rfl⟩ := mem_range_closedBallCollar.2 (flatIncl_mem_cap.1 (hW.subset_cap h))
    exact ⟨b, h, rfl⟩

/-- **The restriction to the flat part** of a family over the half disk. -/
theorem isGramFamily_flatIncl (h : IsGramFamily (cap _) W S) :
    IsGramFamily (range (flatBallCollar k).bottom) ((flatBallCollar k).bottom '' rim W)
      (S.comp (flatIncl _)) :=
  h.comap _ (fun _ => hW.mem_image_flatBallCollar) fun _ =>
    mem_range_closedBallCollar.trans flatIncl_mem_cap.symm

/-! ### Charts at the points of `∂W` -/

section Rim

variable {φ : C((EuclideanSpace ℝ (Fin k) × Ici (0 : ℝ)) × ℂ, cap (k + 1 + 2))}
  (hφ : IsOpenEmbedding φ)
  (hφf : ∀ p, (φ p : UpperBall _) ∈ flat (k + 1 + 2) ↔ (p.1.2 : ℝ) = 0)

omit hW

/-- The restriction of a chart at a point of `∂W` to the sphere `S^{k+2}`. -/
def rimChart (φ : C((EuclideanSpace ℝ (Fin k) × Ici (0 : ℝ)) × ℂ, cap (k + 1 + 2)))
    (hφf : ∀ p, (φ p : UpperBall _) ∈ flat (k + 1 + 2) ↔ (p.1.2 : ℝ) = 0) :
    C(EuclideanSpace ℝ (Fin k) × ℂ, sphere (0 : EuclideanSpace ℝ (Fin (k + 1 + 2))) 1) :=
  ⟨fun p => ⟨initPt (φ ((p.1, zeroPt), p.2)).1.1, by
    have h₁ := snocPt_initPt_of_eq_zero ((hφf ((p.1, zeroPt), p.2)).2 rfl)
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
    have h₂ := norm_snocPt_sq (initPt (φ ((p.1, zeroPt), p.2)).1.1) 0
    rw [h₁, mem_cap.1 (φ ((p.1, zeroPt), p.2)).2, zero_pow two_ne_zero, add_zero, one_pow] at h₂
    exact h₂.symm⟩, by
      have : Continuous fun p : EuclideanSpace ℝ (Fin k) × ℂ => φ ((p.1, zeroPt), p.2) := by
        fun_prop
      exact (continuous_initPt.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp this))).subtype_mk _⟩

theorem flatIncl_rimChart (p : EuclideanSpace ℝ (Fin k) × ℂ) :
    flatIncl _ ((flatBallCollar k).bottom (rimChart φ hφf p)) = (φ ((p.1, zeroPt), p.2)).1 := by
  refine Subtype.ext ?_
  rw [coe_flatIncl, closedBallCollar_bottom]
  exact snocPt_initPt_of_eq_zero ((hφf ((p.1, zeroPt), p.2)).2 rfl)

include hφ in
theorem isOpenEmbedding_rimChart : IsOpenEmbedding (rimChart φ hφf) := by
  refine Continuous.isOpenEmbedding_of_injective (E := EuclideanSpace ℝ (Fin k) × ℂ)
    (F := EuclideanSpace ℝ (Fin (k + 1 + 1))) (rimChart φ hφf).continuous (fun p q h => ?_)
    (by simp)
  have h₁ : flatIncl _ ((flatBallCollar k).bottom (rimChart φ hφf p)) =
      flatIncl _ ((flatBallCollar k).bottom (rimChart φ hφf q)) := by rw [h]
  rw [flatIncl_rimChart, flatIncl_rimChart] at h₁
  have h₂ := hφ.injective (Subtype.ext h₁)
  exact Prod.ext (congrArg (fun r => r.1.1) h₂) (Prod.ext_iff.1 h₂).2

variable (hφW : ∀ p, (φ p : UpperBall _) ∈ W ↔ p.2 = 0)

include hφW in
theorem rimChart_mem_rim (p) : rimChart φ hφf p ∈ rim W ↔ p.2 = 0 := by
  change flatIncl _ _ ∈ W ↔ _
  rw [flatIncl_rimChart]
  exact hφW _

/-- **The product chart** `((u, q), t) ↦ (1 - s/4) φ((u, t), w)` of the half disk at a point of
`∂W`, where `(w, s)` is the point of `ℂ × [0, 2)` of the Gram matrix `q`. -/
def rimProductChart (φ : C((EuclideanSpace ℝ (Fin k) × Ici (0 : ℝ)) × ℂ, cap (k + 1 + 2))) :
    C((EuclideanSpace ℝ (Fin k) × gramCone) × Ici (0 : ℝ), UpperBall (k + 1 + 2)) :=
  ⟨fun p => (capCollar _).openCollar (φ ((p.1.1, p.2), (gramConeHomeomorph p.1.2).1),
    (gramConeHomeomorph p.1.2).2), by fun_prop⟩

include hφ in
theorem isOpenEmbedding_rimProductChart : IsOpenEmbedding (rimProductChart φ) := by
  let e : (EuclideanSpace ℝ (Fin k) × gramCone) × Ici (0 : ℝ) ≃ₜ
      ((EuclideanSpace ℝ (Fin k) × Ici (0 : ℝ)) × ℂ) × HalfOpen :=
    { toFun := fun p => (((p.1.1, p.2), (gramConeHomeomorph p.1.2).1), (gramConeHomeomorph p.1.2).2)
      invFun := fun p => ((p.1.1.1, gramConeHomeomorph.symm (p.1.2, p.2)), p.1.1.2)
      left_inv := fun p => Prod.ext (Prod.ext rfl (gramConeHomeomorph.symm_apply_apply _)) rfl
      right_inv := fun p => by
        have h := gramConeHomeomorph.apply_symm_apply (p.1.2, p.2)
        exact Prod.ext (Prod.ext rfl (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (capCollar _).isOpenEmbedding_openCollar.comp ((hφ.prodMap .id).comp e.isOpenEmbedding)

include hφf in
theorem rimProductChart_mem_flat (p) : rimProductChart φ p ∈ flat _ ↔ (p.2 : ℝ) = 0 := by
  have h : (1 - ((gramConeHomeomorph p.1.2).2.1 : ℝ) / 4) ≠ 0 := by
    linarith [(gramConeHomeomorph p.1.2).2.1.2.2]
  refine Iff.trans ?_ (hφf ((p.1.1, p.2), (gramConeHomeomorph p.1.2).1))
  change (1 - ((gramConeHomeomorph p.1.2).2.1 : ℝ) / 4) * _ = 0 ↔ _
  rw [mul_eq_zero, or_iff_right h]
  exact Iff.rfl

theorem rimProductChart_mem_cap (p) :
    rimProductChart φ p ∈ cap _ ↔ ‖p.1.2.1.2‖ = p.1.2.1.1 := by
  rw [← range_capCollar_bottom]
  exact (capCollar _).openCollar_mem_range.trans (gramConeHomeomorph_snd_eq_zero _)

theorem rimProductChart_eq (p) (h : ‖p.1.2.1.2‖ = p.1.2.1.1) :
    rimProductChart φ p = (φ ((p.1.1, p.2), p.1.2.1.2)).1 :=
  ((capCollar _).openCollar_eq_bottom ((gramConeHomeomorph_snd_eq_zero _).2 h)).trans
    (capCollar_bottom _)

include hφW hW in
theorem rimProductChart_mem (p) : rimProductChart φ p ∈ W ↔ p.1.2.1 = 0 := by
  constructor
  · intro h
    have h₁ := (rimProductChart_mem_cap p).1 (hW.subset_cap h)
    rw [rimProductChart_eq p h₁, hφW] at h
    refine Prod.ext (h₁.symm.trans ?_) h
    rw [show p.1.2.1.2 = 0 from h, norm_zero]
    rfl
  · intro h
    rw [rimProductChart_eq p (by rw [h]; exact norm_zero), hφW]
    exact congrArg Prod.snd h

end Rim

/-! ### Slices -/

section Slices

variable [ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) (double W)]
  (oB : HomologicalOrientation (DoubleSphere (k + 1 + 2)) (EuclideanSpace ℝ (Fin (k + 1 + 2)))
    (k + 1 + 2))
  (oA : HomologicalOrientation (double W) (EuclideanSpace ℝ (Fin (k + 1))) (k + 1))
  {n : ℕ} (hn : 2 ≤ n)

/-- The angle on a small circle around `∂W` in `S^{k+2}` has degree `±1` if the invariants of the
double are `±1`. -/
theorem isUnit_circleDegree_rimChart (h : IsGramFamily (cap _) W S)
    (hu : ∀ a, IsUnit (hW.doubleDegree oB oA h a))
    {φ : C((EuclideanSpace ℝ (Fin k) × Ici (0 : ℝ)) × ℂ, cap (k + 1 + 2))}
    (hφ : IsOpenEmbedding φ) (hφW : ∀ p, (φ p : UpperBall _) ∈ W ↔ p.2 = 0)
    (hφf : ∀ p, (φ p : UpperBall _) ∈ flat (k + 1 + 2) ↔ (p.1.2 : ℝ) = 0) :
    IsUnit (((flatBallCollar k).knotAngle hW.isClosed_rim (hW.isGramFamily_flatIncl h)).comp
      (linkingCircle hW.isClosed_rim (rimChart φ hφf) (rimChart_mem_rim hφf hφW)
        0)).circleDegree := by
  have heA := doubledChart_mem_double hφf hφW
  obtain ⟨u, hu'⟩ := (ballDoubleCollar k).exists_unit_knotDegree_eq hW.isClosed_double oB oA
    (isOpenEmbedding_of_injective (injective_doubledChart hφf hφ.injective)) heA
    (a := ⟨_, (heA (0, 0)).2 rfl⟩) rfl
  have h₁ := hu ⟨_, (heA (0, 0)).2 rfl⟩
  rw [doubleDegree, hu', Units.isUnit_units_mul] at h₁
  convert h₁ using 2
  ext z
  refine (coe_gramAngle (hW.isGramFamily_flatIncl h) _).trans
    (Eq.trans ?_ (coe_gramAngle (hW.isGramFamily_double h) _).symm)
  have h₃ : halfPt (0 : EuclideanSpace ℝ (Fin (k + 1))) = (0, zeroPt) :=
    Prod.ext rfl (Subtype.ext (abs_zero (α := ℝ)))
  have h₂ : flatIncl _ ((flatBallCollar k).bottom (rimChart φ hφf (0, z))) =
      foldBall _ ((ballDoubleCollar k).bottom (doubledChart φ hφf (0, z))) := by
    rw [flatIncl_rimChart, foldBall_bottom, foldSphere_doubledChart, h₃]
  exact congrArg (fun x => (S x).1.2 / ((S x).1.1 : ℂ)) h₂

/-- **The part over the flat part is locally smooth**: if the invariants are `±1`, then the space of
the restriction of the family to `D^{k+3}` has linear slices at all points. -/
theorem exists_isLinearSlice_flatIncl (h : IsGramFamily (cap _) W S)
    (hu : ∀ a, IsUnit (hW.doubleDegree oB oA h a)) (p : GramSpace hn (S.comp (flatIncl _))) :
    ∃ F : Set (GramSpace hn (S.comp (flatIncl _))),
      IsLinearSlice (orthogonalGroup (Fin n) ℝ) p F := by
  have h' := hW.isGramFamily_flatIncl h
  have hA := hW.isClosed_rim
  by_cases hB : Pullback.fst _ p ∈ range (flatBallCollar k).bottom
  · obtain ⟨b, hb⟩ := hB
    by_cases hbA : b ∈ rim W
    · obtain ⟨φ, hφ, hφW, hφf, hφa⟩ := hW.boundary _ hbA (flatIncl_mem_flat _)
      refine (flatBallCollar k).exists_isLinearSlice_flat hn hA h' (isOpenEmbedding_rimChart hφ hφf)
        (rimChart_mem_rim hφf hφW) (hW.isUnit_circleDegree_rimChart oB oA h hu hφ hφW hφf) p ?_
      rw [← hb]
      refine isEmbedding_flatIncl.injective ?_
      rw [flatIncl_rimChart]
      exact hφa.symm
    · obtain ⟨f, hf, hfb⟩ := exists_chart_at (E := EuclideanSpace ℝ (Fin (k + 1 + 1)))
        (F := EuclideanSpace ℝ (Fin k) × ℂ) (M := complOpens hA) (by simp) ⟨b, hbA⟩ (0, 1)
      refine (flatBallCollar k).exists_isLinearSlice_boundary hn h'
        (e := ⟨fun q => (f q : sphere _ _), continuous_subtype_val.comp f.continuous⟩)
        (hA.isOpen_compl.isOpenEmbedding_subtypeVal.comp hf) (fun q => (f q).2) p ?_
      rw [← hb]
      exact congrArg (fun q : complOpens hA => (flatBallCollar k).bottom q) hfb.symm
  · have : Nonempty ↥(range (flatBallCollar k).bottom)ᶜ := ⟨⟨_, hB⟩⟩
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin (k + 1 + 2))) ↥(range (flatBallCollar k).bottom)ᶜ :=
      (isOpenEmbedding_interior_closedBallCollar _).singletonChartedSpace
    obtain ⟨f, hf, hfb⟩ := exists_chart_at (E := EuclideanSpace ℝ (Fin (k + 1 + 2)))
      (F := EuclideanSpace ℝ (Fin k) × ℝ × ℂ) (M := ↥(range (flatBallCollar k).bottom)ᶜ)
      (by simp) ⟨_, hB⟩ (0, 1, 0)
    exact (flatBallCollar k).exists_isLinearSlice_interior hn h'
      (f := ⟨fun q => (f q : closedBall _ _), continuous_subtype_val.comp f.continuous⟩)
      ((flatBallCollar k).isClosed_range_bottom.isOpen_compl.isOpenEmbedding_subtypeVal.comp hf)
      (fun q => (f q).2) p (congrArg Subtype.val hfb.symm)

/-- **Linear boundary slices over the flat part**: if the invariants are `±1`, then `W(S)` has
linear boundary slices at all points over the flat part. -/
theorem exists_isLinearBoundarySlice (h : IsGramFamily (cap _) W S)
    (hu : ∀ a, IsUnit (hW.doubleDegree oB oA h a)) (p : GramSpace hn S)
    (hp : Pullback.fst _ p ∈ flat _) :
    ∃ F : Set (GramSpace hn S), IsLinearBoundarySlice (orthogonalGroup (Fin n) ℝ)
      {q | Pullback.fst _ q ∈ flat _} p F := by
  by_cases hpW : Pullback.fst _ p ∈ W
  · obtain ⟨φ, hφ, hφW, hφf, hφa⟩ := hW.boundary _ hpW hp
    let q₀ : gramCone := ⟨0, norm_zero.le⟩
    have hc (q : (EuclideanSpace ℝ (Fin k) × gramCone) × Ici (0 : ℝ)) :
        rimProductChart φ q ∈ cap _ ↔ rimProductChart φ (q.1, zeroPt) ∈ cap _ :=
      (rimProductChart_mem_cap q).trans (rimProductChart_mem_cap (q.1, zeroPt)).symm
    have hw (q : (EuclideanSpace ℝ (Fin k) × gramCone) × Ici (0 : ℝ)) :
        rimProductChart φ q ∈ W ↔ rimProductChart φ (q.1, zeroPt) ∈ W :=
      (rimProductChart_mem hW hφW q).trans (rimProductChart_mem hW hφW (q.1, zeroPt)).symm
    have h₀ : rimProductChart φ ((0, q₀), zeroPt) = Pullback.fst _ p :=
      (rimProductChart_eq ((0, q₀), zeroPt) norm_zero).trans hφa
    exact exists_isLinearBoundarySlice_of_chart hn hW.isClosed hW.subset_cap h
      (isOpenEmbedding_rimProductChart hφ) (rimProductChart_mem_flat hφf) hc hw (p₀ := (0, q₀))
      (fun q _ => hW.exists_isLinearSlice_flatIncl oB oA hn h hu q) p h₀.symm
  · rw [← range_flatIncl] at hp
    obtain ⟨y, hy⟩ := hp
    exact exists_isLinearBoundarySlice_of_notMem hn hW.isClosed hW.subset_cap h (y₀ := y)
      (hy ▸ hpW) (fun q _ => hW.exists_isLinearSlice_flatIncl oB oA hn h hu q) p hy.symm

end Slices

end IsProperlyFlat

end TopComb
