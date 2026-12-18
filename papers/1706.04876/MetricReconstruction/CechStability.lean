module

public import MetricReconstruction.RipsRealizationInterleaving

@[expose] public section

/-!
# Interleaving stability of Čech persistence

The complex whose faces admit a common center in closed balls is an auxiliary
filtration on the nonnegative scales. Witnesses for its faces transfer along
a correspondence. The weak realization and metric thickening comparisons use
the same center after moving the vertices and increasing the ball radius.
-/

noncomputable section

open CategoryTheory AlgebraicTopology AbstractSimplicialComplex TopComb Metric
open scoped NNReal ENNReal

namespace MetricReconstruction

universe u v w

/-- The auxiliary Čech filtration defined using closed balls instead of closures
of open balls. It contains every vertex at scale zero. -/
def cechClosedBallFiltration (X : Type u) [MetricSpace X] (r : ℝ≥0) :
    AbstractSimplicialComplex X where
  faces := {σ | σ.Nonempty ∧ ∃ z : X, ∀ x ∈ σ, dist z x ≤ r}
  isRelLowerSet_faces := fun _ ⟨hσ, z, hz⟩ =>
    ⟨hσ, fun _ hτσ hτ => ⟨hτ, z, fun x hx => hz x (hτσ hx)⟩⟩
  singleton_mem x := ⟨Finset.singleton_nonempty x, x, by simp⟩

@[simp] theorem mem_cechClosedBallFiltration {X : Type u} [MetricSpace X]
    {r : ℝ≥0} {σ : Finset X} :
    σ ∈ cechClosedBallFiltration X r ↔ σ.Nonempty ∧ ∃ z : X, ∀ x ∈ σ, dist z x ≤ r :=
  Iff.rfl

theorem monotone_cechClosedBallFiltration (X : Type u) [MetricSpace X] :
    Monotone (cechClosedBallFiltration X) := by
  intro _ _ hrs σ hσ
  obtain ⟨hne, z, hz⟩ := mem_cechClosedBallFiltration.mp hσ
  exact mem_cechClosedBallFiltration.mpr ⟨hne, z, fun x hx =>
    (hz x hx).trans (NNReal.coe_le_coe.mpr hrs)⟩

/-- A common Čech center remains a center when nearby vertices are adjoined
and the scale is increased by their maximum displacement. -/
theorem cechClosedBall_union_mem_of_near {X : Type u} [MetricSpace X] [DecidableEq X]
    {σ τ : Finset X} {r ε : ℝ≥0} (hσ : σ ∈ cechClosedBallFiltration X r)
    (hnear : ∀ a ∈ τ, ∃ x ∈ σ, dist a x ≤ ε) :
    τ ∪ σ ∈ cechClosedBallFiltration X (r + ε) := by
  obtain ⟨hne, z, hz⟩ := mem_cechClosedBallFiltration.mp hσ
  refine mem_cechClosedBallFiltration.mpr ⟨hne.mono Finset.subset_union_right, z, fun a ha => ?_⟩
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨x, hx, hax⟩ := hnear a ha
    rw [NNReal.coe_add]
    exact (dist_triangle z x a).trans (add_le_add (hz x hx) (by rwa [dist_comm]))
  · exact (hz a ha).trans (NNReal.coe_le_coe.mpr (le_add_of_nonneg_right zero_le))

private theorem cechClosedBall_admitsNearbyFaceEnlargement (X : Type u) [MetricSpace X] :
    AdmitsNearbyFaceEnlargement (cechClosedBallFiltration X) := by
  intro decEq
  let := decEq
  intro r ε σ τ hσ hnear
  apply monotone_cechClosedBallFiltration X (show r + ε ≤ r + (ε + ε) by
    gcongr; exact le_add_of_nonneg_right zero_le)
  exact cechClosedBall_union_mem_of_near hσ hnear

private theorem cechClosedBall_shift_image {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    [DecidableEq Y] {δ : ℝ≥0} {f : X → Y}
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y + δ)
    (r : ℝ≥0) (σ : Finset X) (hσ : σ ∈ cechClosedBallFiltration X r) :
    σ.image f ∈ cechClosedBallFiltration Y (r + δ) := by
  obtain ⟨hne, z, hz⟩ := mem_cechClosedBallFiltration.mp hσ
  refine mem_cechClosedBallFiltration.mpr ⟨hne.image _, f z, fun a ha => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  rw [NNReal.coe_add]
  exact (hf z x).trans (add_le_add_left (hz x hx) _)

private theorem cechClosedBall_doubleShift_union {X : Type u} [MetricSpace X] [DecidableEq X]
    {δ : ℝ≥0} {f : X → X} (hf : ∀ x, dist (f x) x ≤ δ)
    (r : ℝ≥0) (σ : Finset X) (hσ : σ ∈ cechClosedBallFiltration X r) :
    σ.image f ∪ σ ∈ cechClosedBallFiltration X (r + δ + δ) := by
  apply monotone_cechClosedBallFiltration X (le_add_of_nonneg_right zero_le)
  exact cechClosedBall_union_mem_of_near hσ
    (fun a ha => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; exact ⟨x, hx, hf x⟩)

variable (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C]
  [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ)

/-- Distortion at most `δ` produces a `δ`-interleaving of ordinary closed-ball Čech homology. -/
theorem cechClosedBall_interleaving_of_edistortion_le {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    {S : Set (X × Y)} (hS : IsCorrespondence S) {δ : ℝ≥0}
    (hδ : edistortion S ≤ (δ : ℝ≥0∞)) :
    Nonempty (PaperLib.CategoryTheory.Interleaving
      (realizationFunctor _ (monotone_cechClosedBallFiltration X) ⋙
        (singularHomologyFunctor C i).obj R)
      (realizationFunctor _ (monotone_cechClosedBallFiltration Y) ⋙
        (singularHomologyFunctor C i).obj R) (show 0 ≤ δ from zero_le)) := by
  classical
  have hb {x x' : X} {y y' : Y} (hx : (x, y) ∈ S) (hx' : (x', y') ∈ S) :
      |dist x x' - dist y y'| ≤ (δ : ℝ) := by
    apply (ENNReal.ofReal_le_ofReal_iff NNReal.zero_le_coe).mp
    rw [← ENNReal.coe_nnreal_eq, ← Real.dist_eq, ← edist_dist]
    exact (edist_dist_le_edistortion hx hx').trans hδ
  choose f hf using hS.exists_right
  choose g hg using hS.exists_left
  have hfx (x y : X) : dist (f x) (f y) ≤ dist x y + δ := by
    linarith [(abs_le.mp (hb (hf x) (hf y))).1]
  have hgy (x y : Y) : dist (g x) (g y) ≤ dist x y + δ := by
    linarith [(abs_le.mp (hb (hg x) (hg y))).2]
  have hgf (x : X) : dist ((g ∘ f) x) x ≤ δ := by
    simpa only [Function.comp_apply, dist_self, sub_zero, abs_of_nonneg dist_nonneg] using
      hb (hg (f x)) (hf x)
  have hfg (y : Y) : dist ((f ∘ g) y) y ≤ δ := by
    simpa only [Function.comp_apply, dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] using
      hb (hf (g y)) (hg y)
  exact ⟨interleavingOfVertexMaps (monotone_cechClosedBallFiltration X)
    (monotone_cechClosedBallFiltration Y) δ f g (cechClosedBall_shift_image hfx)
    (cechClosedBall_shift_image hgy) (cechClosedBall_doubleShift_union hgf)
    (cechClosedBall_doubleShift_union hfg) C R i⟩

/-- Ordinary closed-ball Čech persistence is interleaving-stable on arbitrary metric spaces. -/
theorem cechClosedBall_realization_interleavingDist_le
    (X Y : Type u) [MetricSpace X] [MetricSpace Y] :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (realizationFunctor _ (monotone_cechClosedBallFiltration X) ⋙
        (singularHomologyFunctor C i).obj R)
      (realizationFunctor _ (monotone_cechClosedBallFiltration Y) ⋙
        (singularHomologyFunctor C i).obj R) ≤ 2 * correspondenceEGHDist X Y := by
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := exists_between h
  have ha₀ : a ≠ ⊤ := ha'.ne_top
  have hδ : 2 * correspondenceEGHDist X Y < (a.toNNReal : ℝ≥0∞) := by
    rwa [ENNReal.coe_toNNReal ha₀]
  have hinf : (⨅ (S : Set (X × Y)) (_ : IsCorrespondence S), edistortion S) <
      (a.toNNReal : ℝ≥0∞) := by
    rwa [correspondenceEGHDist_def, mul_comm,
      ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top] at hδ
  rw [iInf_lt_iff] at hinf
  obtain ⟨S, hS⟩ := hinf
  rw [iInf_lt_iff] at hS
  obtain ⟨hc, hd⟩ := hS
  obtain ⟨I⟩ := cechClosedBall_interleaving_of_edistortion_le C R i hc hd.le
  have hle := PaperLib.CategoryTheory.interleavingDist_le_of_interleaving
    (σ := AddMonoidHom.id NNReal) (hσ := monotone_id) (δ := a.toNNReal) I
  exact ha'.not_ge (hle.trans (ENNReal.coe_toNNReal ha₀).le)

/-- Ordinary and metric closed-ball Čech homology have zero interleaving distance. -/
theorem cechClosedBall_realization_thickening_interleavingDist_eq_zero
    (X : Type u) [MetricSpace X] :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (realizationFunctor _ (monotone_cechClosedBallFiltration X) ⋙
        (singularHomologyFunctor C i).obj R)
      (thickeningFunctor _ (monotone_cechClosedBallFiltration X) ⋙
        (singularHomologyFunctor C i).obj R) = 0 :=
  realization_thickening_interleavingDist_eq_zero_of_nearbyFaceEnlargement _
    (monotone_cechClosedBallFiltration X) (cechClosedBall_admitsNearbyFaceEnlargement X) C R i

/-- Closed-ball Čech metric thickenings satisfy the correspondence Gromov–Hausdorff
interleaving bound on arbitrary metric spaces. -/
theorem cechClosedBall_thickening_interleavingDist_le
    (X Y : Type u) [MetricSpace X] [MetricSpace Y] :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (thickeningFunctor _ (monotone_cechClosedBallFiltration X) ⋙
        (singularHomologyFunctor C i).obj R)
      (thickeningFunctor _ (monotone_cechClosedBallFiltration Y) ⋙
        (singularHomologyFunctor C i).obj R) ≤ 2 * correspondenceEGHDist X Y := by
  let H := (singularHomologyFunctor C i).obj R
  let F (Z : Type u) [MetricSpace Z] : NNReal ⥤ C :=
    realizationFunctor _ (monotone_cechClosedBallFiltration Z) ⋙ H
  let G (Z : Type u) [MetricSpace Z] : NNReal ⥤ C :=
    thickeningFunctor _ (monotone_cechClosedBallFiltration Z) ⋙ H
  let d : (NNReal ⥤ C) → (NNReal ⥤ C) → ℝ≥0∞ :=
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
  have htri (a b c : NNReal ⥤ C) : d a c ≤ d a b + d b c :=
    PaperLib.CategoryTheory.interleavingDist_triangle (AddMonoidHom.id NNReal) monotone_id a b c
  have hx : d (G X) (F X) = 0 := by
    dsimp only [d]
    rw [PaperLib.CategoryTheory.interleavingDist_comm]
    exact cechClosedBall_realization_thickening_interleavingDist_eq_zero C R i X
  have hy : d (F Y) (G Y) = 0 :=
    cechClosedBall_realization_thickening_interleavingDist_eq_zero C R i Y
  change d (G X) (G Y) ≤ _
  calc
    d (G X) (G Y) ≤ d (G X) (F X) + (d (F X) (F Y) + d (F Y) (G Y)) :=
      (htri (G X) (F X) (G Y)).trans (add_le_add le_rfl (htri (F X) (F Y) (G Y)))
    _ = d (F X) (F Y) := by rw [hx, hy, add_zero, zero_add]
    _ ≤ _ := cechClosedBall_realization_interleavingDist_le C R i X Y

end MetricReconstruction
