module

public import MetricReconstruction.Persistence
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import PaperLib.AlgebraicTopology.PersistentHomology.Interleaving

import Mathlib.CategoryTheory.Whiskering

@[expose] public section

/-!
# Interleavings of Rips persistent homology

Fixed selections of a correspondence of distortion at most `δ` give maps between
Rips filtrations shifted by `δ`. Each composite is contiguous to the inclusion shifted
twice. Naturality and singular homology invariance under contiguity give the
interleaving identities. For finite spaces, the comparison of Corollary 6.10
transports the interleaving to the metric thickenings.
-/

noncomputable section

open CategoryTheory TopComb AbstractSimplicialComplex AlgebraicTopology
open PreAbstractSimplicialComplex (SimplicialMap AreContiguous)
open Metric

universe u v w

namespace MetricReconstruction

private theorem le_doubleShift (r δ : NNReal) : r ≤ r + δ + δ := by
  have hδ : 0 ≤ δ := zero_le
  exact (le_add_of_nonneg_right hδ).trans (le_add_of_nonneg_right hδ)

section VertexMaps

variable {X Y : Type u} [DecidableEq X] [DecidableEq Y]
  {K : NNReal → AbstractSimplicialComplex X} (hK : Monotone K)
  {L : NNReal → AbstractSimplicialComplex Y} (hL : Monotone L)

/-- A fixed vertex map that shifts faces induces a natural map of realizations. -/
private def shiftedRealizationMap (δ : NNReal) (f : X → Y)
    (hf : ∀ r σ, σ ∈ K r → σ.image f ∈ L (r + δ)) :
    realizationFunctor K hK ⟶ PaperLib.CategoryTheory.Preorder.shiftFunctor δ ⋙ realizationFunctor L hL where
  app r := TopCat.ofHom
    (⟨f, fun σ hσ => hf r σ hσ⟩ :
      SimplicialMap (K r).toPreAbstractSimplicialComplex
        (L (r + δ)).toPreAbstractSimplicialComplex).realizationMap
  naturality r s a := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    change Realization (K r) at x
    apply Subtype.ext
    have hk : K r ≤ K s := hK (leOfHom a)
    have hl : L (r + δ) ≤ L (s + δ) := hL (add_le_add_left (leOfHom a) δ)
    let fr : SimplicialMap (K r).toPreAbstractSimplicialComplex
        (L (r + δ)).toPreAbstractSimplicialComplex := ⟨f, fun σ hσ => hf r σ hσ⟩
    let fs : SimplicialMap (K s).toPreAbstractSimplicialComplex
        (L (s + δ)).toPreAbstractSimplicialComplex := ⟨f, fun σ hσ => hf s σ hσ⟩
    change (fs.realizationMap (AbstractSimplicialComplex.realizationMap hk x)).1 =
      (AbstractSimplicialComplex.realizationMap hl (fr.realizationMap x)).1
    calc
      _ = Finsupp.mapDomain fs x.1 := by
        rw [SimplicialMap.realizationMap_val, AbstractSimplicialComplex.realizationMap_val]
      _ = Finsupp.mapDomain fr x.1 := rfl
      _ = _ := by
        rw [AbstractSimplicialComplex.realizationMap_val, SimplicialMap.realizationMap_val]

private theorem homologyComposite (δ : NNReal) (f : X → Y) (g : Y → X)
    (hf : ∀ r σ, σ ∈ K r → σ.image f ∈ L (r + δ))
    (hg : ∀ r σ, σ ∈ L r → σ.image g ∈ K (r + δ))
    (hcomp : ∀ r σ, σ ∈ K r →
      σ.image (g ∘ f) ∪ σ ∈ K (r + δ + δ))
    (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ) (r : NNReal) :
    let H := (singularHomologyFunctor C i).obj R
    H.map ((shiftedRealizationMap hK hL δ f hf).app r) ≫
      H.map ((shiftedRealizationMap hL hK δ g hg).app (r + δ)) =
      H.map ((realizationFunctor K hK).map (homOfLE (le_doubleShift r δ))) := by
  dsimp only
  let r' := r + δ
  let r'' := r' + δ
  let f' : SimplicialMap (K r).toPreAbstractSimplicialComplex
      (L r').toPreAbstractSimplicialComplex := ⟨f, fun σ hσ => hf r σ hσ⟩
  let g' : SimplicialMap (L r').toPreAbstractSimplicialComplex
      (K r'').toPreAbstractSimplicialComplex := ⟨g, fun σ hσ => hg r' σ hσ⟩
  let j := SimplicialMap.inclusion (hK (le_doubleShift r δ))
  have hcont : AreContiguous (g'.comp f') j := by
    intro σ hσ
    have he : σ.image (g'.comp f') ∪ σ.image j = σ.image (g ∘ f) ∪ σ := by
      simp [f', g', j, PreAbstractSimplicialComplex.SimplicialMap.coe_comp]
    rw [he]
    exact hcomp r σ hσ
  let H := (singularHomologyFunctor C i).obj R
  change H.map (TopCat.ofHom f'.realizationMap) ≫ H.map (TopCat.ofHom g'.realizationMap) =
    H.map ((realizationFunctor K hK).map (homOfLE (le_doubleShift r δ)))
  have hj : TopCat.ofHom j.realizationMap =
      (realizationFunctor K hK).map (homOfLE (le_doubleShift r δ)) := by
    exact TopCat.hom_ext (ContinuousMap.ext fun x ↦
      congrFun (SimplicialMap.realizationMap_inclusion (hK (le_doubleShift r δ))) x)
  rw [← H.map_comp, ← hj]
  change H.map (TopCat.ofHom (g'.realizationMap.comp f'.realizationMap)) =
    H.map (TopCat.ofHom j.realizationMap)
  rw [← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp]
  exact singularHomologyMap_realizationMap_eq_of_areContiguous C R i hcont

/-- Fixed selections with contiguous composites give an interleaving of persistent homology. -/
@[no_expose] def interleavingOfVertexMaps (δ : NNReal) (f : X → Y) (g : Y → X)
    (hf : ∀ r σ, σ ∈ K r → σ.image f ∈ L (r + δ))
    (hg : ∀ r σ, σ ∈ L r → σ.image g ∈ K (r + δ))
    (hgf : ∀ r σ, σ ∈ K r →
      σ.image (g ∘ f) ∪ σ ∈ K (r + δ + δ))
    (hfg : ∀ r σ, σ ∈ L r →
      σ.image (f ∘ g) ∪ σ ∈ L (r + δ + δ))
    (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ) :
    PaperLib.CategoryTheory.Interleaving
      (realizationFunctor K hK ⋙ (singularHomologyFunctor C i).obj R)
      (realizationFunctor L hL ⋙ (singularHomologyFunctor C i).obj R) (show 0 ≤ δ from zero_le) :=
  PaperLib.CategoryTheory.Interleaving.ofNatTransPair (show 0 ≤ δ from zero_le)
    (Functor.whiskerRight (shiftedRealizationMap hK hL δ f hf) _)
    (Functor.whiskerRight (shiftedRealizationMap hL hK δ g hg) _)
    (homologyComposite hK hL δ f g hf hg hgf C R i)
    (homologyComposite hL hK δ g f hg hf hfg C R i)

end VertexMaps

section Rips

variable {X Y : Type u} [MetricSpace X] [MetricSpace Y]

private theorem rips_shift_image [DecidableEq Y] {δ : NNReal} {f : X → Y}
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y + δ)
    (r : NNReal) (σ : Finset X) (hσ : σ ∈ vietorisRipsLeFiltration X r) :
    σ.image f ∈ vietorisRipsLeFiltration Y (r + δ) := by
  refine ⟨hσ.1.image _, ?_⟩
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  exact (hf x y).trans (add_le_add_left (hσ.2 _ hx _ hy) _)

private theorem rips_doubleShift_union [DecidableEq X] {δ : NNReal} {g : X → X}
    (hgg : ∀ x y, dist (g x) (g y) ≤ dist x y + δ + δ)
    (hgid : ∀ x y, dist (g x) y ≤ dist x y + δ + δ)
    (r : NNReal) (σ : Finset X) (hσ : σ ∈ vietorisRipsLeFiltration X r) :
    σ.image g ∪ σ ∈ vietorisRipsLeFiltration X (r + δ + δ) := by
  refine ⟨hσ.1.mono Finset.subset_union_right, ?_⟩
  intro a ha b hb
  rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact (hgg x y).trans (add_le_add_left (add_le_add_left (hσ.2 _ hx _ hy) _) _)
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact (hgid x b).trans (add_le_add_left (add_le_add_left (hσ.2 _ hx _ hb) _) _)
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    rw [dist_comm]
    exact (hgid y a).trans (add_le_add_left (add_le_add_left (hσ.2 _ hy _ ha) _) _)
  · exact (hσ.2 _ ha _ hb).trans (NNReal.coe_le_coe.mpr (le_doubleShift r δ))

/-- A correspondence of distortion at most `δ` gives a `δ`-interleaving of closed
Vietoris–Rips persistent singular homology. -/
theorem vietorisRipsLe_interleaving_of_edistortion_le
    {S : Set (X × Y)} (hS : IsCorrespondence S) {δ : NNReal}
    (hδ : edistortion S ≤ (δ : ENNReal))
    (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ) :
    Nonempty (PaperLib.CategoryTheory.Interleaving
      (realizationFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
        (singularHomologyFunctor C i).obj R)
      (realizationFunctor _ (monotone_vietorisRipsLeFiltration Y) ⋙
        (singularHomologyFunctor C i).obj R) (show 0 ≤ δ from zero_le)) := by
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
  refine ⟨interleavingOfVertexMaps (monotone_vietorisRipsLeFiltration X)
    (monotone_vietorisRipsLeFiltration Y) δ f g
    (fun r σ => rips_shift_image hfx r σ) (fun r σ => rips_shift_image hgy r σ) ?_ ?_ C R i⟩
  · refine fun r σ => rips_doubleShift_union (g := g ∘ f) ?_ ?_ r σ
    · intro x y
      exact (hgy (f x) (f y)).trans (add_le_add_left (hfx x y) _)
    · intro x y
      change dist (g (f x)) y ≤ dist x y + δ + δ
      linarith [(abs_le.mp (hb (hg (f x)) (hf y))).2, hfx x y]
  · refine fun r σ => rips_doubleShift_union (g := f ∘ g) ?_ ?_ r σ
    · intro x y
      exact (hfx (g x) (g y)).trans (add_le_add_left (hgy x y) _)
    · intro x y
      change dist (f (g x)) y ≤ dist x y + δ + δ
      linarith [(abs_le.mp (hb (hf (g x)) (hg y))).1, hgy x y]

/-- A shift strictly above twice the correspondence Gromov–Hausdorff distance gives an
interleaving of closed Vietoris–Rips persistent homology. -/
theorem vietorisRipsLe_interleaving_of_correspondenceEGHDist_lt {δ : NNReal}
    (hδ : 2 * correspondenceEGHDist X Y < (δ : ENNReal))
    (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ) :
    Nonempty (PaperLib.CategoryTheory.Interleaving
      (realizationFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
        (singularHomologyFunctor C i).obj R)
      (realizationFunctor _ (monotone_vietorisRipsLeFiltration Y) ⋙
        (singularHomologyFunctor C i).obj R) (show 0 ≤ δ from zero_le)) := by
  have hinf : (⨅ (S : Set (X × Y)) (_ : IsCorrespondence S), edistortion S) <
      (δ : ENNReal) := by
    rwa [correspondenceEGHDist_def, mul_comm,
      ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top] at hδ
  rw [iInf_lt_iff] at hinf
  obtain ⟨S, hS⟩ := hinf
  rw [iInf_lt_iff] at hS
  obtain ⟨hc, hd⟩ := hS
  exact vietorisRipsLe_interleaving_of_edistortion_le hc hd.le C R i

/-- For finite metric spaces the Vietoris–Rips metric thickenings have interleaved persistent
homology at every shift strictly above twice the correspondence Gromov–Hausdorff distance. -/
theorem vietorisRipsLe_thickening_interleaving_of_correspondenceEGHDist_lt
    [Finite X] [Finite Y] {δ : NNReal}
    (hδ : 2 * correspondenceEGHDist X Y < (δ : ENNReal))
    (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ) :
    Nonempty (PaperLib.CategoryTheory.Interleaving
      (thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
        (singularHomologyFunctor C i).obj R)
      (thickeningFunctor _ (monotone_vietorisRipsLeFiltration Y) ⋙
        (singularHomologyFunctor C i).obj R) (show 0 ≤ δ from zero_le)) := by
  obtain ⟨h⟩ := vietorisRipsLe_interleaving_of_correspondenceEGHDist_lt hδ C R i
  let eX := persistentHomologyIso _ (monotone_vietorisRipsLeFiltration X) C R i
  let eY := persistentHomologyIso _ (monotone_vietorisRipsLeFiltration Y) C R i
  let I := ((PaperLib.CategoryTheory.Interleaving.ofIso eX.symm).trans h).trans
    (PaperLib.CategoryTheory.Interleaving.ofIso eY)
  exact ⟨PaperLib.CategoryTheory.Interleaving.mono (show 0 + δ + 0 ≤ δ by simp) I⟩
/-- Interleaving-distance stability for closed Vietoris–Rips metric thickenings of finite
metric spaces, the interleaving bound underlying Corollary 6.13 of arXiv:1706.04876. -/
theorem vietorisRipsLe_thickening_interleavingDist_le [Finite X] [Finite Y]
    (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ) :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
        (singularHomologyFunctor C i).obj R)
      (thickeningFunctor _ (monotone_vietorisRipsLeFiltration Y) ⋙
        (singularHomologyFunctor C i).obj R) ≤ 2 * correspondenceEGHDist X Y := by
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := exists_between h
  have ha₀ : a ≠ ⊤ := ha'.ne_top
  have hδ : 2 * correspondenceEGHDist X Y < (a.toNNReal : ENNReal) := by
    rwa [ENNReal.coe_toNNReal ha₀]
  obtain ⟨I⟩ := vietorisRipsLe_thickening_interleaving_of_correspondenceEGHDist_lt hδ C R i
  have hle := PaperLib.CategoryTheory.interleavingDist_le_of_interleaving
    (σ := AddMonoidHom.id NNReal) (hσ := monotone_id) (δ := a.toNNReal) I
  exact (not_le_of_gt ha') (hle.trans (ENNReal.coe_toNNReal ha₀).le)

end Rips
end MetricReconstruction
