module

public import MetricReconstruction.RipsOpenBottleneck
public import MetricReconstruction.PersistenceEssentialFinite

import MetricReconstruction.CrushingExamples
import TauCeti.AlgebraicTopology.Singular.Contractible

public section

/-!
# Open Rips barcodes in every degree

At positive scales, the open filtration is indexed by the strict critical-scale
floor of the closed filtration. At scale zero its homology is zero in every
degree. The right-closed intervals of the open barcode implement both rules,
including when a bar is born at zero or has no finite death.
-/

noncomputable section

open CategoryTheory PaperLib.CategoryTheory TopComb AlgebraicTopology Metric
open scoped NNReal ENNReal

namespace MetricReconstruction

universe u

private abbrev PositiveRipsScale := {r : ℝ≥0 // 0 < r}

private def positiveRipsScaleInclusion : PositiveRipsScale ⥤ ℝ≥0 :=
  (show Monotone (Subtype.val : PositiveRipsScale → ℝ≥0) from fun _ _ h => h).functor

private def iso_of_positive_scales {k : Type u} [Field k] {V W : ℝ≥0 ⥤ ModuleCat.{u} k}
    (e : positiveRipsScaleInclusion ⋙ V ≅ positiveRipsScaleInclusion ⋙ W)
    (hV : Limits.IsZero (V.obj 0)) (hW : Limits.IsZero (W.obj 0)) : V ≅ W := by
  let e₀ := hV.isoZero ≪≫ hW.isoZero.symm
  let e' (t : ℝ≥0) : V.obj t ≅ W.obj t :=
    if ht : t = 0 then ht ▸ e₀ else e.app ⟨t, pos_iff_ne_zero.mpr ht⟩
  refine NatIso.ofComponents e' ?_
  intro s t f
  by_cases hs : s = 0
  · subst s
    exact hV.eq_of_src _ _
  · have ht : t ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr hs).trans_le (leOfHom f))
    let s' : PositiveRipsScale := ⟨s, pos_iff_ne_zero.mpr hs⟩
    let t' : PositiveRipsScale := ⟨t, pos_iff_ne_zero.mpr ht⟩
    have hst : s' ≤ t' := leOfHom f
    have he (r : ℝ≥0) (hr : r ≠ 0) : e' r = e.app ⟨r, pos_iff_ne_zero.mpr hr⟩ := by
      exact dite_eq_right hr
    rw [he t ht, he s hs]
    exact e.hom.naturality (homOfLE hst)

private theorem isZero_openRipsThickeningPersistence_at_zero
    (X : Type u) [MetricSpace X] (k : Type u) [Field k] (i : ℕ) :
    Limits.IsZero ((openRipsThickeningPersistence X k i).obj 0) := by
  let Y := (vietorisRipsLtThickeningFunctor X).obj 0
  have : IsEmpty Y := vietorisRipsLtThickeningFunctor_zero_isEmpty X
  cases i with
  | zero => exact TauCeti.isZero_singularHomologyFunctor_zero_of_isEmpty (ModuleCat.of k k) Y
  | succ i =>
    exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} k) (i + 1) (ModuleCat.of k k) Y (Nat.succ_ne_zero i)

private theorem isZero_rightClosedBarModule_at_zero {ι : Type} {k : Type u} [Field k]
    (bars : ι → PersistenceBar) : Limits.IsZero ((rightClosedBarModule k bars).obj 0) := by
  have : IsEmpty (RightClosedBarAliveIndex bars 0) :=
    ⟨fun j => not_lt_zero j.property.1⟩
  exact ModuleCat.isZero_iff_subsingleton.mpr (by
    change Subsingleton (RightClosedBarAliveIndex bars 0 →₀ k)
    infer_instance)

private theorem indexedBar_alive_strictScaleFloor_iff
    (X : Type u) [MetricSpace X] [Finite X]
    {a b : Fin (vietorisRipsCriticalScales X).card} (hab : a ≤ b) {r : ℝ≥0} (hr : 0 < r) :
    (vietorisRipsIndexedBar X hab).Alive (vietorisRipsStrictScaleFloor X r) ↔
      (vietorisRipsIndexedBar X hab).RightClosedAlive r := by
  simp only [PersistenceBar.Alive, PersistenceBar.RightClosedAlive, vietorisRipsIndexedBar]
  refine and_congr ?_ ?_
  · rw [le_vietorisRipsStrictScaleFloor_iff X (vietorisRipsCriticalScaleIndex X a).property]
    exact ⟨fun h => h.elim (fun he => he.symm ▸ hr) id, Or.inr⟩
  · split_ifs with hd
    · let e := vietorisRipsCriticalScaleIndex X
      have hcrit := (e ⟨b.val + 1, hd⟩).property
      have hpos : 0 < (e ⟨b.val + 1, hd⟩ : ℝ≥0) := zero_le.trans_lt
        (e.strictMono (show a < ⟨b.val + 1, hd⟩ from Nat.lt_succ_of_le hab))
      rw [ENNReal.coe_lt_coe, ENNReal.coe_le_coe, ← not_le,
        le_vietorisRipsStrictScaleFloor_iff X hcrit, or_iff_right hpos.ne', not_lt]
    · simp

/-- Finite open Rips thickenings in every homological degree have exact right-closed
barcodes. The closed filtration is represented by the same endpoints interpreted with
closed births and open deaths. -/
theorem vietorisRipsLt_thickening_existsRightClosedBarcode
    (X : Type u) [MetricSpace X] [Finite X] (k : Type u) [Field k] (i : ℕ) :
    ∃ (A : Type) (_ : Finite A) (bars : A → PersistenceBar),
      Nonempty (rightClosedBarModule k bars ≅ openRipsThickeningPersistence X k i) ∧
      Nonempty (barModule k bars ≅ closedRipsThickeningPersistence X k i) := by
  obtain ⟨A, hA, bars, hends, ⟨e⟩⟩ := vietorisRipsLe_thickening_existsBarcode X k i
  let J := positiveRipsScaleInclusion
  let F := vietorisRipsStrictScaleFloorFunctor X
  let H := (singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)
  let f := Functor.whiskerLeft J (Functor.whiskerRight
    (vietorisRipsLtThickeningToStrictScaleFloor X) H)
  have : ∀ r, IsIso (f.app r) := by
    intro r
    have := isIso_vietorisRipsLtThickeningToStrictScaleFloor_app X r.property
    change IsIso (H.map ((vietorisRipsLtThickeningToStrictScaleFloor X).app r.val))
    infer_instance
  have : IsIso f := NatIso.isIso_of_isIso_app f
  have halive (r : PositiveRipsScale) (j : A) :
      (bars j).Alive ((J ⋙ F).obj r) ↔ (bars j).RightClosedAlive (J.obj r) := by
    obtain ⟨a, b, hab, hj⟩ := hends j
    rw [hj]
    exact indexedBar_alive_strictScaleFloor_iff X hab r.property
  let q := barModuleIso_rightClosedBarModule_of_alive_iff k (J ⋙ F) J bars halive
  have epos : J ⋙ openRipsThickeningPersistence X k i ≅ J ⋙ rightClosedBarModule k bars :=
    asIso f ≪≫ Functor.isoWhiskerLeft J (Functor.associator _ _ _) ≪≫
      (Functor.associator J F _).symm ≪≫ Functor.isoWhiskerLeft (J ⋙ F) e.symm ≪≫ q
  refine ⟨A, hA, bars, ⟨?_⟩, ⟨e⟩⟩
  exact iso_of_positive_scales epos.symm (isZero_rightClosedBarModule_at_zero bars)
    (isZero_openRipsThickeningPersistence_at_zero X k i)

open scoped Classical in
private theorem card_infinite_deaths_closedRips_degreeZero
    (X : Type u) [MetricSpace X] [Finite X] [Nonempty X] (k : Type u) [Field k]
    {A : Type} [Finite A] (bars : A → PersistenceBar)
    (e : barModule k bars ≅ closedRipsThickeningPersistence X k 0) :
    Nat.card {a : A // (bars a).death = ⊤} = 1 := by
  let := Fintype.ofFinite A
  let bound (a : A) := max (bars a).birth (bars a).death.toNNReal
  let D : ℝ≥0 := ⟨diam (Set.univ : Set X), diam_nonneg⟩
  let r := max D (Finset.univ.sup bound)
  have hb (a : A) : bound a ≤ r :=
    (Finset.le_sup (f := bound) (Finset.mem_univ a)).trans (le_max_right _ _)
  have halive (a : A) : (bars a).Alive r ↔ (bars a).death = ⊤ := by
    refine ⟨fun h => ?_, fun hd => ⟨(le_max_left _ _).trans (hb a), hd ▸ ENNReal.coe_lt_top⟩⟩
    by_contra! hd
    have hle : (bars a).death.toNNReal ≤ r := (le_max_right _ _).trans (hb a)
    have hlt := h.2
    rw [← ENNReal.coe_toNNReal hd] at hlt
    exact (ENNReal.coe_le_coe.mpr hle).not_gt hlt
  let Z := TopCat.of (ComplexThickening (vietorisRipsLe X (r : ℝ)))
  let : ContractibleSpace Z := contractibleSpace_of_forall_mem _ (Classical.arbitrary X)
    fun σ hσ => ⟨hσ, fun x _ y _ =>
      (dist_le_diam_of_mem Set.finite_univ.isBounded (Set.mem_univ x) (Set.mem_univ y)).trans
        (NNReal.coe_le_coe.mpr (le_max_left D (Finset.univ.sup bound)))⟩
  have h₀ : Module.finrank k ((closedRipsThickeningPersistence X k 0).obj r) = 1 := by
    change Module.finrank k (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj
      (ModuleCat.of k k)).obj Z) = 1
    rw [ModuleCat.finrank_singularHomology_of_contractibleSpace, ite_eq_left rfl, Module.finrank_self]
  let := Fintype.ofFinite (BarAliveIndex bars r)
  have hdim := (e.app r).toLinearEquiv.finrank_eq.trans h₀
  change Module.finrank k (BarAliveIndex bars r →₀ k) = 1 at hdim
  rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card,
    Nat.card_congr (Equiv.subtypeEquivRight halive)] at hdim
  exact hdim

/-- A finite nonempty open Rips filtration has a degree-zero barcode with exactly
one essential bar. -/
theorem vietorisRipsLt_thickening_existsRightClosedBarcode_degreeZero
    (X : Type u) [MetricSpace X] [Finite X] [Nonempty X] (k : Type u) [Field k] :
    ∃ (A : Type) (_ : Finite A) (bars : A → PersistenceBar),
      Nonempty (rightClosedBarModule k bars ≅ openRipsThickeningPersistence X k 0) ∧
      Nat.card {a : A // (bars a).death = ⊤} = 1 := by
  obtain ⟨A, hA, bars, eopen, ⟨eclosed⟩⟩ := vietorisRipsLt_thickening_existsRightClosedBarcode X k 0
  exact ⟨A, hA, bars, eopen, card_infinite_deaths_closedRips_degreeZero X k bars eclosed⟩

private theorem rightClosedBarModule_interleavingDist_eq_zero_of_iso
    {A : Type} {k : Type u} [Field k] (bars : A → PersistenceBar) {V : ℝ≥0 ⥤ ModuleCat.{u} k}
    (e : rightClosedBarModule k bars ≅ V) :
    interleavingDist (AddMonoidHom.id NNReal) monotone_id (barModule k bars) V = 0 := by
  apply le_antisymm _ zero_le
  refine (interleavingDist_triangle _ _ _ (rightClosedBarModule k bars) _).trans ?_
  rw [barModule_rightClosedBarModule_interleavingDist_eq_zero k bars,
    interleavingDist_eq_zero_of_iso _ _ e, add_zero]

/-- Finite right-closed barcodes representing open Rips thickenings in any degree
satisfy the bottleneck bound, including when they contain essential bars. -/
theorem vietorisRipsLt_thickening_bottleneckDistance_le_with_essential
    {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    (k : Type u) [Field k] (i : ℕ) {A B : Type} [Finite A] [Finite B]
    (barsA : A → PersistenceBar) (barsB : B → PersistenceBar)
    (eA : rightClosedBarModule k barsA ≅ openRipsThickeningPersistence X k i)
    (eB : rightClosedBarModule k barsB ≅ openRipsThickeningPersistence Y k i) :
    persistenceBottleneckDistance barsA barsB ≤ 2 * correspondenceEGHDist X Y := by
  let d := interleavingDist (AddMonoidHom.id NNReal) monotone_id (C := ModuleCat.{u} k)
  let V := openRipsThickeningPersistence X k i
  let W := openRipsThickeningPersistence Y k i
  have hA : d (barModule k barsA) V = 0 := rightClosedBarModule_interleavingDist_eq_zero_of_iso barsA eA
  have hB : d W (barModule k barsB) = 0 :=
    (interleavingDist_comm _ _ _ _).trans (rightClosedBarModule_interleavingDist_eq_zero_of_iso barsB eB)
  calc
    _ ≤ d (barModule k barsA) (barModule k barsB) :=
      persistenceBottleneckDistance_le_interleavingDist_with_essential barsA barsB k
    _ ≤ d (barModule k barsA) V + d V (barModule k barsB) :=
      interleavingDist_triangle _ _ _ _ _
    _ ≤ d (barModule k barsA) V + (d V W + d W (barModule k barsB)) :=
      add_le_add le_rfl (interleavingDist_triangle _ _ _ _ _)
    _ = d V W := by rw [hA, hB, add_zero, zero_add]
    _ ≤ _ := vietorisRipsLt_thickening_interleavingDist_le_of_metricSpace
      (ModuleCat.{u} k) (ModuleCat.of k k) i X Y

/-- The open Vietoris–Rips bottleneck bound for finite metric spaces in every degree,
with exact right-closed barcodes allowing infinite deaths. -/
theorem corollary_6_13_finite_open
    (X Y : Type u) [MetricSpace X] [MetricSpace Y] [Finite X] [Finite Y]
    (k : Type u) [Field k] (i : ℕ) :
    ∃ (A B : Type) (_ : Finite A) (_ : Finite B) (barsA : A → PersistenceBar)
      (barsB : B → PersistenceBar),
      Nonempty (rightClosedBarModule k barsA ≅ openRipsThickeningPersistence X k i) ∧
      Nonempty (rightClosedBarModule k barsB ≅ openRipsThickeningPersistence Y k i) ∧
      persistenceBottleneckDistance barsA barsB ≤ 2 * correspondenceEGHDist X Y := by
  obtain ⟨A, hA, barsA, ⟨eA⟩, _⟩ := vietorisRipsLt_thickening_existsRightClosedBarcode X k i
  obtain ⟨B, hB, barsB, ⟨eB⟩, _⟩ := vietorisRipsLt_thickening_existsRightClosedBarcode Y k i
  exact ⟨A, B, hA, hB, barsA, barsB, ⟨eA⟩, ⟨eB⟩,
    vietorisRipsLt_thickening_bottleneckDistance_le_with_essential k i barsA barsB eA eB⟩

end MetricReconstruction
