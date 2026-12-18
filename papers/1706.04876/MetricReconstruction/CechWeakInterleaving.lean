module

public import MetricReconstruction.CechBallInterleaving

@[expose] public section

/-!
# Open and closed weak Čech realizations

The weak realization of a complex that may omit vertices is the subspace of
the full weak simplex whose supports are faces of that complex. Inclusions
with a positive shift compare the two Čech conventions to the closed-ball
filtration. At positive scales the subspace realization agrees with the
ordinary weak realization.
-/

noncomputable section

open CategoryTheory AlgebraicTopology AbstractSimplicialComplex TopComb Metric
open scoped NNReal ENNReal

namespace MetricReconstruction

universe u v w

variable {X : Type u} [MetricSpace X]

/-- The weak realization in the full simplex, allowing a complex with no vertices. -/
abbrev PreAbstractWeakRealization {A : Type u} (K : PreAbstractSimplicialComplex A) :=
  {x : Realization (⊤ : AbstractSimplicialComplex A) // x.1.support ∈ K}

/-- An abstract realization agrees with its support subspace in the full simplex. -/
def realizationPreAbstractHomeomorph {A : Type u} (K : AbstractSimplicialComplex A) :
    Realization K ≃ₜ PreAbstractWeakRealization K.toPreAbstractSimplicialComplex := by
  classical
  let f (x : PreAbstractWeakRealization K.toPreAbstractSimplicialComplex) : Realization K :=
    ⟨x.1.1, mem_realization_iff.mpr ⟨x.1.1.support, x.2, by
      rw [Finset.coe_image]
      exact mem_standardSimplex_iff.mpr ⟨x.1.nonneg _, x.1.sum_eq_one _, le_rfl⟩⟩⟩
  have hmem (x : Realization K) :
      (realizationMap (show K ≤ ⊤ from le_top) x).1.support ∈ K.toPreAbstractSimplicialComplex := by
    rw [realizationMap_val]
    exact K.support_mem x
  refine {
    toFun := fun x => ⟨realizationMap le_top x, hmem x⟩
    invFun := f
    left_inv := fun x => Subtype.ext (realizationMap_val le_top x)
    right_inv := fun x => Subtype.ext (Subtype.ext (realizationMap_val le_top _))
    continuous_toFun := (continuous_realizationMap le_top).subtype_mk hmem
    continuous_invFun := ?_ }
  apply (isClosedEmbedding_realizationMap (show K ≤ ⊤ from le_top)).isEmbedding.isInducing.continuous_iff.mpr
  refine continuous_subtype_val.congr fun x => ?_
  apply Subtype.ext
  exact (realizationMap_val (show K ≤ ⊤ from le_top) (f x)).symm

/-- The weak realization filtration of a family of pre-abstract simplicial complexes. -/
def preAbstractRealizationFunctor {P : Type*} [Preorder P]
    (K : P → PreAbstractSimplicialComplex X) (hK : Monotone K) : P ⥤ TopCat.{u} where
  obj r := TopCat.of (PreAbstractWeakRealization (K r))
  map {_ _} f := TopCat.ofHom ⟨fun x => ⟨x.1, hK (leOfHom f) x.2⟩,
    continuous_subtype_val.subtype_mk _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The ordinary weak Čech filtration formed with open balls, empty at scale zero. -/
def cechLtRealizationFunctor (X : Type u) [MetricSpace X] : ℝ≥0 ⥤ TopCat.{u} :=
  preAbstractRealizationFunctor _ (monotone_cechLt_preFiltration X)

/-- The ordinary weak Čech filtration formed with closures of open balls, empty at scale zero. -/
def cechLeRealizationFunctor (X : Type u) [MetricSpace X] : ℝ≥0 ⥤ TopCat.{u} :=
  preAbstractRealizationFunctor _ (monotone_cechLe_preFiltration X)

private theorem cechBallConvention_realization_interleaving
    {K : ℝ≥0 → PreAbstractSimplicialComplex X} (hK : Monotone K)
    (hSub : ∀ r, K r ≤ (cechClosedBallFiltration X r).toPreAbstractSimplicialComplex)
    (hSup : ∀ {r s}, r < s → (cechClosedBallFiltration X r).toPreAbstractSimplicialComplex ≤ K s)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    Nonempty (PaperLib.CategoryTheory.Interleaving (preAbstractRealizationFunctor K hK)
      (realizationFunctor _ (monotone_cechClosedBallFiltration X)) hδ.le) := by
  let A := cechClosedBallFiltration X
  let k : Monotone A := monotone_cechClosedBallFiltration X
  let e (r : ℝ≥0) := realizationPreAbstractHomeomorph (A r)
  let φ (r : ℝ≥0) : C(PreAbstractWeakRealization (K r), Realization (A (r + δ))) :=
    ⟨fun x => (e (r + δ)).symm ⟨x.1, k (le_add_of_nonneg_right hδ.le : r ≤ r + δ) (hSub r x.2)⟩,
      (e (r + δ)).symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  let ψ (r : ℝ≥0) : C(Realization (A r), PreAbstractWeakRealization (K (r + δ))) :=
    ⟨fun x => ⟨(e r x).1, hSup (lt_add_of_pos_right r hδ) (e r x).2⟩,
      (continuous_subtype_val.comp (e r).continuous).subtype_mk _⟩
  have hφ (r : ℝ≥0) (x : PreAbstractWeakRealization (K r)) : (φ r x).1 = x.1.1 := rfl
  have hψ (r : ℝ≥0) (x : Realization (A r)) : (ψ r x).1.1 = x.1 :=
    realizationMap_val _ _
  refine ⟨{ φ := fun r => TopCat.ofHom (φ r)
            ψ := fun r => TopCat.ofHom (ψ r)
            naturality_φ := ?_, naturality_ψ := ?_, φ_ψ := ?_, ψ_φ := ?_ }⟩
  · intro p q h
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    change (φ q ⟨x.1, hK h x.2⟩).1 =
      (realizationMap (k (add_le_add_left h δ)) (φ p x)).1
    exact (hφ q _).trans ((realizationMap_val _ _).trans (hφ p x)).symm
  · intro p q h
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    change (ψ q (realizationMap (k h) x)).1.1 = (ψ p x).1.1
    exact (hψ q _).trans ((realizationMap_val _ _).trans (hψ p x).symm)
  · intro r
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    change (ψ (r + δ) (φ r x)).1.1 = x.1.1
    exact (hψ (r + δ) _).trans (hφ r x)
  · intro r
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    change (φ (r + δ) (ψ r x)).1 = (realizationMap (k
      ((le_add_of_nonneg_right hδ.le : r ≤ r + δ).trans (le_add_of_nonneg_right hδ.le))) x).1
    exact (hφ (r + δ) _).trans ((hψ r x).trans (realizationMap_val _ _).symm)

/-- The open and closed-ball weak Čech filtrations are interleaved at every positive shift. -/
theorem cechLtClosedBall_realization_interleaving {δ : ℝ≥0} (hδ : 0 < δ) :
    Nonempty (PaperLib.CategoryTheory.Interleaving (cechLtRealizationFunctor X)
      (realizationFunctor _ (monotone_cechClosedBallFiltration X)) hδ.le) :=
  cechBallConvention_realization_interleaving (monotone_cechLt_preFiltration X)
    (fun r => cechLt_le_cechLe.trans (cechLe_le_cechClosedBallFiltration X r))
    (cechClosedBallFiltration_le_cechLt X) hδ

/-- The closure-of-open-ball and closed-ball weak Čech filtrations are interleaved
at every positive shift. -/
theorem cechLeClosedBall_realization_interleaving {δ : ℝ≥0} (hδ : 0 < δ) :
    Nonempty (PaperLib.CategoryTheory.Interleaving (cechLeRealizationFunctor X)
      (realizationFunctor _ (monotone_cechClosedBallFiltration X)) hδ.le) :=
  cechBallConvention_realization_interleaving (monotone_cechLe_preFiltration X)
    (cechLe_le_cechClosedBallFiltration X)
    (fun hrs => (cechClosedBallFiltration_le_cechLt X hrs).trans cechLt_le_cechLe) hδ

variable (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C]
  [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ)

private theorem cechBallConvention_realization_interleavingDist_eq_zero
    {F : ℝ≥0 ⥤ TopCat.{u}} (hF : ∀ δ : ℝ≥0, ∀ hδ : 0 < δ,
      Nonempty (PaperLib.CategoryTheory.Interleaving F
        (realizationFunctor _ (monotone_cechClosedBallFiltration X)) hδ.le)) :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (F ⋙ (singularHomologyFunctor C i).obj R)
      (realizationFunctor _ (monotone_cechClosedBallFiltration X) ⋙
        (singularHomologyFunctor C i).obj R) = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) zero_le
  obtain ⟨I⟩ := hF δ hδ
  simpa only [zero_add] using PaperLib.CategoryTheory.interleavingDist_le_of_interleaving
    (σ := AddMonoidHom.id NNReal) (hσ := monotone_id)
    (I.whiskerRight ((singularHomologyFunctor C i).obj R))

/-- The open-ball and closed-ball weak Čech homology filtrations have zero interleaving distance. -/
theorem cechLtClosedBall_realization_interleavingDist_eq_zero (X : Type u) [MetricSpace X] :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (cechLtRealizationFunctor X ⋙ (singularHomologyFunctor C i).obj R)
      (realizationFunctor _ (monotone_cechClosedBallFiltration X) ⋙
        (singularHomologyFunctor C i).obj R) = 0 :=
  cechBallConvention_realization_interleavingDist_eq_zero C R i
    (fun _ => cechLtClosedBall_realization_interleaving)

/-- The weak Čech homology using closures has zero interleaving distance to closed-ball Čech homology. -/
theorem cechLeClosedBall_realization_interleavingDist_eq_zero (X : Type u) [MetricSpace X] :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (cechLeRealizationFunctor X ⋙ (singularHomologyFunctor C i).obj R)
      (realizationFunctor _ (monotone_cechClosedBallFiltration X) ⋙
        (singularHomologyFunctor C i).obj R) = 0 :=
  cechBallConvention_realization_interleavingDist_eq_zero C R i
    (fun _ => cechLeClosedBall_realization_interleaving)

/-- At positive scales the open weak filtration realizes the paper's open Čech complex. -/
def cechLtRealizationAtPos (X : Type u) [MetricSpace X] {r : ℝ≥0} (hr : 0 < r) :
    (cechLtRealizationFunctor X).obj r ≃ₜ Realization (cechLtComplex X (NNReal.coe_pos.mpr hr)) :=
  (realizationPreAbstractHomeomorph (cechLtComplex X (NNReal.coe_pos.mpr hr))).symm

/-- At positive scales the closed weak filtration realizes the paper's closure-of-ball Čech
complex. -/
def cechLeRealizationAtPos (X : Type u) [MetricSpace X] {r : ℝ≥0} (hr : 0 < r) :
    (cechLeRealizationFunctor X).obj r ≃ₜ Realization (cechLeComplex X (NNReal.coe_pos.mpr hr)) :=
  (realizationPreAbstractHomeomorph (cechLeComplex X (NNReal.coe_pos.mpr hr))).symm

private abbrev homologyDistForCech (F G : ℝ≥0 ⥤ TopCat.{u}) :=
  PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
    (F ⋙ (singularHomologyFunctor C i).obj R) (G ⋙ (singularHomologyFunctor C i).obj R)

private theorem homologyDistForCech_le_of_close (F G A B : ℝ≥0 ⥤ TopCat.{u})
    (hF : homologyDistForCech C R i F A = 0) (hG : homologyDistForCech C R i G B = 0) :
    homologyDistForCech C R i F G ≤ homologyDistForCech C R i A B := by
  let H := (singularHomologyFunctor C i).obj R
  let d := homologyDistForCech C R i
  have htri (U V W : ℝ≥0 ⥤ TopCat.{u}) : d U W ≤ d U V + d V W :=
    PaperLib.CategoryTheory.interleavingDist_triangle (AddMonoidHom.id NNReal) monotone_id
      (U ⋙ H) (V ⋙ H) (W ⋙ H)
  have hG' : d B G = 0 := by
    unfold d homologyDistForCech
    rw [PaperLib.CategoryTheory.interleavingDist_comm]
    exact hG
  calc
    d F G ≤ d F A + (d A B + d B G) :=
      (htri F A G).trans (add_le_add le_rfl (htri A B G))
    _ = d A B := by
      change d F A = 0 at hF
      rw [hF, hG', zero_add, add_zero]

/-- Open weak Čech homology is interleaving-stable on arbitrary metric spaces. -/
theorem cechLt_realization_interleavingDist_le (X Y : Type u) [MetricSpace X] [MetricSpace Y] :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (cechLtRealizationFunctor X ⋙ (singularHomologyFunctor C i).obj R)
      (cechLtRealizationFunctor Y ⋙ (singularHomologyFunctor C i).obj R) ≤
        2 * correspondenceEGHDist X Y :=
  (homologyDistForCech_le_of_close C R i _ _ _ _
    (cechLtClosedBall_realization_interleavingDist_eq_zero C R i X)
    (cechLtClosedBall_realization_interleavingDist_eq_zero C R i Y)).trans
      (cechClosedBall_realization_interleavingDist_le C R i X Y)

/-- Closed weak Čech homology, using closures of open balls, is interleaving-stable
on arbitrary metric spaces. -/
theorem cechLe_realization_interleavingDist_le (X Y : Type u) [MetricSpace X] [MetricSpace Y] :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (cechLeRealizationFunctor X ⋙ (singularHomologyFunctor C i).obj R)
      (cechLeRealizationFunctor Y ⋙ (singularHomologyFunctor C i).obj R) ≤
        2 * correspondenceEGHDist X Y :=
  (homologyDistForCech_le_of_close C R i _ _ _ _
    (cechLeClosedBall_realization_interleavingDist_eq_zero C R i X)
    (cechLeClosedBall_realization_interleavingDist_eq_zero C R i Y)).trans
      (cechClosedBall_realization_interleavingDist_le C R i X Y)

/-- The open weak and metric Čech homology filtrations have zero interleaving distance. -/
theorem cechLt_realization_thickening_interleavingDist_eq_zero (X : Type u) [MetricSpace X] :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (cechLtRealizationFunctor X ⋙ (singularHomologyFunctor C i).obj R)
      (cechLtThickeningFunctor X ⋙ (singularHomologyFunctor C i).obj R) = 0 := by
  have h := homologyDistForCech_le_of_close C R i _ _ _ _
    (cechLtClosedBall_realization_interleavingDist_eq_zero C R i X)
    (cechLtClosedBall_thickening_interleavingDist_eq_zero C R i X)
  have hzero : homologyDistForCech C R i (realizationFunctor _ (monotone_cechClosedBallFiltration X))
      (thickeningFunctor _ (monotone_cechClosedBallFiltration X)) = 0 :=
    cechClosedBall_realization_thickening_interleavingDist_eq_zero C R i X
  exact le_antisymm (h.trans hzero.le) zero_le

/-- The closed weak and metric Čech homology filtrations have zero interleaving distance. -/
theorem cechLe_realization_thickening_interleavingDist_eq_zero (X : Type u) [MetricSpace X] :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (cechLeRealizationFunctor X ⋙ (singularHomologyFunctor C i).obj R)
      (cechLeThickeningFunctor X ⋙ (singularHomologyFunctor C i).obj R) = 0 := by
  have h := homologyDistForCech_le_of_close C R i _ _ _ _
    (cechLeClosedBall_realization_interleavingDist_eq_zero C R i X)
    (cechLeClosedBall_thickening_interleavingDist_eq_zero C R i X)
  have hzero : homologyDistForCech C R i (realizationFunctor _ (monotone_cechClosedBallFiltration X))
      (thickeningFunctor _ (monotone_cechClosedBallFiltration X)) = 0 :=
    cechClosedBall_realization_thickening_interleavingDist_eq_zero C R i X
  exact le_antisymm (h.trans hzero.le) zero_le

end MetricReconstruction
