module

public import MetricReconstruction.Stability
public import TopComb.MetricThickening.PowerDiameter

import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

@[expose] public section

/-!
# Stability of strict power-diameter Rips thickenings

Correspondences give scale-shifting pushforwards. On finite metric spaces the chosen
maps are automatically Lipschitz, so the pushforwards are continuous for Wasserstein
distance of order one. Interpolating to the composites gives homotopies inside the
double shift by the coupling estimate for power diameter.
-/

noncomputable section

open Metric Set TopComb CategoryTheory AlgebraicTopology GromovHausdorff
open scoped NNReal ENNReal ContinuousMap

namespace MetricReconstruction

universe u v w

/-- The strict Rips thickening for power diameter, with the subspace topology
from finite probabilities. -/
abbrev PowerRips (X : Type u) [MetricSpace X] (p : ℝ) (r : ℝ≥0) :=
  {μ : FiniteProbability X // FiniteProbability.powerDiameter p μ < r}

/-- At scale zero the strict filtration is empty, even on nonempty spaces. -/
theorem powerRips_isEmpty_zero (X : Type u) [MetricSpace X] (p : ℝ) :
    IsEmpty (PowerRips X p 0) :=
  ⟨fun μ => (FiniteProbability.powerDiameter_nonneg p μ.1).not_gt μ.2⟩

/-- For nonempty spaces the strict filtration is nonempty exactly at positive scales. -/
theorem powerRips_nonempty_iff (X : Type u) [MetricSpace X] [Nonempty X]
    {p : ℝ} (hp : 1 ≤ p) (r : ℝ≥0) : Nonempty (PowerRips X p r) ↔ 0 < r := by
  constructor
  · rintro ⟨μ⟩
    exact NNReal.coe_lt_coe.mp ((FiniteProbability.powerDiameter_nonneg p μ.1).trans_lt μ.2)
  · intro hr
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨⟨FiniteProbability.dirac x, (FiniteProbability.powerDiameter_dirac hp x).trans_lt
      (NNReal.coe_lt_coe.mpr hr)⟩⟩

/-- The filtration by strict power-diameter sublevels. -/
def powerRipsFunctor (X : Type u) [MetricSpace X] (p : ℝ) : ℝ≥0 ⥤ TopCat.{u} where
  obj r := TopCat.of (PowerRips X p r)
  map {_ _} i := TopCat.ofHom
    ⟨fun μ => ⟨μ.1, μ.2.trans_le (NNReal.coe_le_coe.mpr (leOfHom i))⟩,
      continuous_subtype_val.subtype_mk _⟩
  map_id _ := TopCat.hom_ext (ContinuousMap.ext fun _ => rfl)
  map_comp _ _ := TopCat.hom_ext (ContinuousMap.ext fun _ => rfl)

variable {X Y : Type u} [MetricSpace X] [MetricSpace Y]

private theorem continuous_map_of_finite [Finite X] (f : X → Y) :
    Continuous (FiniteProbability.map f) := by
  obtain ⟨c, hc⟩ := (Set.finite_range
    (fun a : X × X => dist (f a.1) (f a.2) / dist a.1 a.2)).bddAbove
  have hL : LipschitzWith c.toNNReal f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    by_cases h : x = y
    · simp [h]
    · apply (div_le_iff₀ (dist_pos.mpr h)).mp
      exact (show dist (f x) (f y) / dist x y ≤ c from hc ⟨(x, y), rfl⟩).trans
        (Real.le_coe_toNNReal c)
  exact (FiniteProbability.lipschitzWith_map_of_lipschitzWith hL).continuous

variable [Finite X] [Finite Y] {p : ℝ} {δ : ℝ≥0}

private def powerRipsMap (hp : 1 ≤ p) (f : X → Y)
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y + δ) (r : ℝ≥0) :
    C(PowerRips X p r, PowerRips Y p (r + δ)) where
  toFun μ := ⟨FiniteProbability.map f μ.1,
    (FiniteProbability.powerDiameter_map_le hp δ.2 f hf μ.1).trans_lt (add_lt_add_left μ.2 _)⟩
  continuous_toFun := ((continuous_map_of_finite f).comp continuous_subtype_val).subtype_mk _

private def powerRipsNatTrans (hp : 1 ≤ p) (f : X → Y)
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y + δ) :
    powerRipsFunctor X p ⟶
      PaperLib.CategoryTheory.Preorder.shiftFunctor δ ⋙ powerRipsFunctor Y p where
  app r := TopCat.ofHom (powerRipsMap hp f hf r)
  naturality _ _ _ := TopCat.hom_ext (ContinuousMap.ext fun _ => rfl)

private theorem le_twoShift (r δ : ℝ≥0) : r ≤ r + δ + δ :=
  (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)

private theorem powerRips_homotopy (hp : 1 ≤ p) (f : X → Y) (g : Y → X)
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y + δ)
    (hg : ∀ x y, dist (g x) (g y) ≤ dist x y + δ)
    (hgf : ∀ x, dist x ((g ∘ f) x) ≤ δ) (r : ℝ≥0) :
    ((powerRipsMap hp g hg (r + δ)).comp (powerRipsMap hp f hf r)).Homotopic
      ((powerRipsFunctor X p).map (homOfLE (le_twoShift r δ))).hom := by
  apply ContinuousMap.Homotopic.symm
  have h (z : unitInterval × PowerRips X p r) :
      FiniteProbability.powerDiameter p
        (FiniteProbability.mix z.1 z.2.1 (FiniteProbability.map (g ∘ f) z.2.1)) <
        ((r + δ + δ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_add, NNReal.coe_add, add_assoc]
    exact (FiniteProbability.powerDiameter_mix_map_le hp δ.2 (g ∘ f) hgf z.2.1 z.1).trans_lt
      (add_lt_add_left z.2.2 _)
  have hc : Continuous (fun z : unitInterval × PowerRips X p r => z.2.1) :=
    continuous_subtype_val.comp continuous_snd
  exact ⟨{
    toFun := fun z => ⟨_, h z⟩
    continuous_toFun := (FiniteProbability.continuous_mix.comp
      (continuous_fst.prodMk (hc.prodMk ((continuous_map_of_finite (g ∘ f)).comp hc)))).subtype_mk _
    map_zero_left := fun _ => Subtype.ext (FiniteProbability.mix_zero _ _)
    map_one_left := fun μ => Subtype.ext ((FiniteProbability.mix_one _ _).trans
      (FiniteProbability.map_map f g μ.1).symm) }⟩

variable (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C]
  [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ)

/-- A correspondence of distortion at most δ gives a δ-interleaving on homology. -/
theorem powerRips_interleaving_of_edistortion_le (hp : 1 ≤ p)
    {S : Set (X × Y)} (hS : IsCorrespondence S) (hδ : edistortion S ≤ (δ : ENNReal)) :
    Nonempty (PaperLib.CategoryTheory.Interleaving
      (powerRipsFunctor X p ⋙ (singularHomologyFunctor C i).obj R)
      (powerRipsFunctor Y p ⋙ (singularHomologyFunctor C i).obj R)
      (show 0 ≤ δ from zero_le)) := by
  classical
  have hb {x x' : X} {y y' : Y} (h₁ : (x, y) ∈ S) (h₂ : (x', y') ∈ S) :
      |dist x x' - dist y y'| ≤ (δ : ℝ) := by
    apply (ENNReal.ofReal_le_ofReal_iff NNReal.zero_le_coe).mp
    rw [← ENNReal.coe_nnreal_eq, ← Real.dist_eq, ← edist_dist]
    exact (edist_dist_le_edistortion h₁ h₂).trans hδ
  choose f hf using hS.exists_right
  choose g hg using hS.exists_left
  have hfx (x y : X) : dist (f x) (f y) ≤ dist x y + δ := by
    linarith [(abs_le.mp (hb (hf x) (hf y))).1]
  have hgy (x y : Y) : dist (g x) (g y) ≤ dist x y + δ := by
    linarith [(abs_le.mp (hb (hg x) (hg y))).2]
  have hgf (x : X) : dist x ((g ∘ f) x) ≤ δ := by
    simpa using (abs_le.mp (hb (hf x) (hg (f x)))).2
  have hfg (y : Y) : dist y ((f ∘ g) y) ≤ δ := by
    simpa using (abs_le.mp (hb (hg y) (hf (g y)))).1
  refine ⟨PaperLib.CategoryTheory.Interleaving.ofNatTransPair (show 0 ≤ δ from zero_le)
    (Functor.whiskerRight (powerRipsNatTrans hp f hfx) _)
    (Functor.whiskerRight (powerRipsNatTrans hp g hgy) _) ?_ ?_⟩
  · intro r
    let H := (singularHomologyFunctor C i).obj R
    change H.map (TopCat.ofHom (powerRipsMap hp f hfx r)) ≫
      H.map (TopCat.ofHom (powerRipsMap hp g hgy (r + δ))) = _
    rw [← H.map_comp]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (powerRips_homotopy hp f g hfx hgy hgf r).some R i
  · intro r
    let H := (singularHomologyFunctor C i).obj R
    change H.map (TopCat.ofHom (powerRipsMap hp g hgy r)) ≫
      H.map (TopCat.ofHom (powerRipsMap hp f hfx (r + δ))) = _
    rw [← H.map_comp]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (powerRips_homotopy hp g f hgy hfx hfg r).some R i

/-- Strict shifts above twice the correspondence distance suffice, with no
assumption that an optimal correspondence exists. -/
theorem powerRips_interleaving_of_correspondenceEGHDist_lt (hp : 1 ≤ p)
    (hδ : 2 * correspondenceEGHDist X Y < (δ : ENNReal)) :
    Nonempty (PaperLib.CategoryTheory.Interleaving
      (powerRipsFunctor X p ⋙ (singularHomologyFunctor C i).obj R)
      (powerRipsFunctor Y p ⋙ (singularHomologyFunctor C i).obj R)
      (show 0 ≤ δ from zero_le)) := by
  have hinf : (⨅ (S : Set (X × Y)) (_ : IsCorrespondence S), edistortion S) <
      (δ : ENNReal) := by
    rwa [correspondenceEGHDist_def, mul_comm,
      ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top] at hδ
  rw [iInf_lt_iff] at hinf
  obtain ⟨S, hS⟩ := hinf
  rw [iInf_lt_iff] at hS
  obtain ⟨hc, hd⟩ := hS
  exact powerRips_interleaving_of_edistortion_le C R i hp hc hd.le

/-- Interleaving distance bound for finite metric spaces, allowing the empty space. -/
theorem powerRips_interleavingDist_le (hp : 1 ≤ p) :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (powerRipsFunctor X p ⋙ (singularHomologyFunctor C i).obj R)
      (powerRipsFunctor Y p ⋙ (singularHomologyFunctor C i).obj R) ≤
        2 * correspondenceEGHDist X Y := by
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := exists_between h
  have ha₀ : a ≠ ⊤ := ha'.ne_top
  have hδ : 2 * correspondenceEGHDist X Y < (a.toNNReal : ENNReal) := by
    rwa [ENNReal.coe_toNNReal ha₀]
  obtain ⟨I⟩ := powerRips_interleaving_of_correspondenceEGHDist_lt C R i hp hδ
  have hle := PaperLib.CategoryTheory.interleavingDist_le_of_interleaving
    (σ := AddMonoidHom.id NNReal) (hσ := monotone_id) (δ := a.toNNReal) I
  exact (not_le_of_gt ha') (hle.trans (ENNReal.coe_toNNReal ha₀).le)

/-- Finite-space Rips part of the displayed stability inequalities in §5.1 of
Adams–Mémoli–Moy–Wang (arXiv:2109.15061), for every real exponent at least one. -/
theorem powerRips_interleavingDist_le_ghDist [Nonempty X] [Nonempty Y] (hp : 1 ≤ p) :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (powerRipsFunctor X p ⋙ (singularHomologyFunctor C i).obj R)
      (powerRipsFunctor Y p ⋙ (singularHomologyFunctor C i).obj R) ≤
        ENNReal.ofReal (2 * ghDist X Y) := by
  simpa only [correspondenceEGHDist_eq_ofReal_ghDist, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat] using powerRips_interleavingDist_le (X := X) (Y := Y) C R i hp

end MetricReconstruction
