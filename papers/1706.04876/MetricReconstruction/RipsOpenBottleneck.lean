module

public import MetricReconstruction.PersistenceRipsBarcode
public import MetricReconstruction.RipsOpenBottleneckInterval
public import MetricReconstruction.RipsTamePersistence

public section

/-!
# Bottleneck stability of finite open Vietoris–Rips thickenings

At a positive scale, the open filtration on a finite space has the same faces
as the closed filtration at the greatest critical distance strictly below that
scale. At zero, positive-degree homology vanishes in both filtrations. The
pullback of the closed barcode uses open births and closed deaths.
-/

noncomputable section

open CategoryTheory TopComb AlgebraicTopology Metric
open scoped ENNReal NNReal

namespace MetricReconstruction

universe u

section StrictFloor

variable (X : Type u) [MetricSpace X] [Finite X]

/-- At positive scales, the greatest critical distance strictly below the
scale. At zero the value is zero. -/
@[expose] def vietorisRipsStrictScaleFloor (r : ℝ≥0) : ℝ≥0 :=
  (insert 0 ((vietorisRipsCriticalScales X).filter (· < r))).max'
    ⟨0, Finset.mem_insert_self _ _⟩

private theorem strictScaleFloor_mem_insert (r : ℝ≥0) :
    vietorisRipsStrictScaleFloor X r ∈ insert 0 ((vietorisRipsCriticalScales X).filter (· < r)) :=
  Finset.max'_mem _ _

theorem le_vietorisRipsStrictScaleFloor_iff {s r : ℝ≥0}
    (hs : s ∈ vietorisRipsCriticalScales X) :
    s ≤ vietorisRipsStrictScaleFloor X r ↔ s = 0 ∨ s < r := by
  constructor
  · intro h
    rcases Finset.mem_insert.mp (strictScaleFloor_mem_insert X r) with he | he
    · exact Or.inl (le_antisymm (he ▸ h) zero_le)
    · exact Or.inr (h.trans_lt (Finset.mem_filter.mp he).2)
  · intro h
    rcases h with rfl | h
    · exact zero_le
    · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hs, h⟩))

@[simp] theorem vietorisRipsStrictScaleFloor_zero : vietorisRipsStrictScaleFloor X 0 = 0 := by
  have h := Finset.mem_insert.mp (strictScaleFloor_mem_insert X 0)
  exact h.resolve_right (fun hz => not_lt_zero ((Finset.mem_filter.mp hz).2))

theorem vietorisRipsStrictScaleFloor_mem (r : ℝ≥0) :
    vietorisRipsStrictScaleFloor X r ∈ vietorisRipsCriticalScales X := by
  rcases Finset.mem_insert.mp (strictScaleFloor_mem_insert X r) with he | he
  · rw [he]
    exact zero_mem_vietorisRipsCriticalScales X
  · exact (Finset.mem_filter.mp he).1

theorem vietorisRipsStrictScaleFloor_lt {r : ℝ≥0} (hr : 0 < r) :
    vietorisRipsStrictScaleFloor X r < r := by
  rcases (le_vietorisRipsStrictScaleFloor_iff X (vietorisRipsStrictScaleFloor_mem X r)).mp le_rfl
    with he | he
  · rwa [he]
  · exact he

/-- The strict critical-scale floor acts as a monotone reindexing of persistence. -/
@[expose] def vietorisRipsStrictScaleFloorFunctor : ℝ≥0 ⥤ ℝ≥0 :=
  (show Monotone (vietorisRipsStrictScaleFloor X) from fun s _ h =>
    (le_vietorisRipsStrictScaleFloor_iff X (vietorisRipsStrictScaleFloor_mem X s)).mpr <|
      ((le_vietorisRipsStrictScaleFloor_iff X (vietorisRipsStrictScaleFloor_mem X s)).mp
        (le_refl (vietorisRipsStrictScaleFloor X s))).imp_right (·.trans_le h)).functor

theorem vietorisRipsLt_le_vietorisRipsLe_strictScaleFloor (r : ℝ≥0) :
    vietorisRipsLt X r ≤ vietorisRipsLe X (vietorisRipsStrictScaleFloor X r : ℝ) := by
  intro σ hσ
  refine ⟨hσ.1, fun x hx y hy => ?_⟩
  have hxy : nndist x y < r := NNReal.coe_lt_coe.mp (hσ.2 x hx y hy)
  have h := (le_vietorisRipsStrictScaleFloor_iff X
    (nndist_mem_vietorisRipsCriticalScales X x y)).mpr (Or.inr hxy)
  exact NNReal.coe_le_coe.mpr h

/-- At a positive scale, the open Rips faces are the closed faces at the strict floor. -/
theorem vietorisRipsLt_eq_vietorisRipsLe_strictScaleFloor {r : ℝ≥0} (hr : 0 < r) :
    vietorisRipsLt X r = vietorisRipsLe X (vietorisRipsStrictScaleFloor X r : ℝ) := by
  apply SetLike.ext
  intro σ
  exact ⟨fun hσ => vietorisRipsLt_le_vietorisRipsLe_strictScaleFloor X r hσ,
    fun hσ => ⟨hσ.1, fun x hx y hy => (hσ.2 x hx y hy).trans_lt
      (NNReal.coe_lt_coe.mpr (vietorisRipsStrictScaleFloor_lt X hr))⟩⟩

/-- Inclusion into the closed thickening at the strict critical-scale floor. -/
def vietorisRipsLtThickeningToStrictScaleFloor :
    vietorisRipsLtThickeningFunctor X ⟶ vietorisRipsStrictScaleFloorFunctor X ⋙
      thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) where
  app r := TopCat.ofHom ⟨fun μ => ⟨μ.1,
    vietorisRipsLt_le_vietorisRipsLe_strictScaleFloor X r μ.2⟩,
    continuous_subtype_val.subtype_mk _⟩
  naturality _ _ _ := rfl

/-- The strict-floor comparison is a homeomorphism at every positive scale. -/
theorem isIso_vietorisRipsLtThickeningToStrictScaleFloor_app {r : ℝ≥0} (hr : 0 < r) :
    IsIso ((vietorisRipsLtThickeningToStrictScaleFloor X).app r) := by
  let h := vietorisRipsLt_eq_vietorisRipsLe_strictScaleFloor X hr
  let g : ((vietorisRipsStrictScaleFloorFunctor X ⋙
      thickeningFunctor _ (monotone_vietorisRipsLeFiltration X)).obj r) ⟶
      (vietorisRipsLtThickeningFunctor X).obj r :=
    TopCat.ofHom ⟨fun μ => ⟨μ.1, h.symm ▸ μ.2⟩, continuous_subtype_val.subtype_mk _⟩
  exact ⟨g, rfl, rfl⟩

private theorem isZero_positive_closedRipsThickeningPersistence_zero
    (k : Type u) [Field k] (i : ℕ) :
    Limits.IsZero ((closedRipsThickeningPersistence X k (i + 1)).obj 0) := by
  let Y := ComplexThickening (vietorisRipsLe X 0)
  let : Finite Y := Finite.of_equiv X (TopComb.vietorisRipsLeZeroIsometryEquiv (X := X)).toEquiv
  exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{u} k) (i + 1) (ModuleCat.of k k) (TopCat.of Y) (Nat.succ_ne_zero i)

/-- Positive-degree open Rips persistence is closed persistence pulled back along
the strict floor. -/
def openRipsThickeningPersistenceIso_strictScaleFloor (k : Type u) [Field k] (i : ℕ) :
    openRipsThickeningPersistence X k (i + 1) ≅
      vietorisRipsStrictScaleFloorFunctor X ⋙ closedRipsThickeningPersistence X k (i + 1) := by
  let H := (singularHomologyFunctor (ModuleCat.{u} k) (i + 1)).obj (ModuleCat.of k k)
  let f := Functor.whiskerRight (vietorisRipsLtThickeningToStrictScaleFloor X) H
  haveI : ∀ r, IsIso (f.app r) := by
    intro r
    by_cases hr : r = 0
    · subst r
      let Y := (vietorisRipsLtThickeningFunctor X).obj 0
      let : IsEmpty Y := vietorisRipsLtThickeningFunctor_zero_isEmpty X
      have hY : Limits.IsZero (H.obj Y) :=
        isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
          (ModuleCat.{u} k) (i + 1) (ModuleCat.of k k) Y (Nat.succ_ne_zero i)
      have hZ : Limits.IsZero ((vietorisRipsStrictScaleFloorFunctor X ⋙
          closedRipsThickeningPersistence X k (i + 1)).obj 0) := by
        change Limits.IsZero ((closedRipsThickeningPersistence X k (i + 1)).obj
          (vietorisRipsStrictScaleFloor X 0))
        rw [vietorisRipsStrictScaleFloor_zero]
        exact isZero_positive_closedRipsThickeningPersistence_zero X k i
      exact hY.isIso hZ (f.app 0)
    · have := isIso_vietorisRipsLtThickeningToStrictScaleFloor_app X (pos_iff_ne_zero.mpr hr)
      change IsIso (H.map ((vietorisRipsLtThickeningToStrictScaleFloor X).app r))
      infer_instance
  letI : IsIso f := NatIso.isIso_of_isIso_app f
  exact asIso f ≪≫ Functor.associator _ _ _

private theorem bar_not_alive_of_isZero {ι : Type*}
    {k : Type u} [Field k] (bars : ι → PersistenceBar) {t : ℝ≥0}
    (hz : Limits.IsZero ((barModule k bars).obj t)) (j : ι) : ¬ (bars j).Alive t := by
  intro hj
  let a : BarAliveIndex bars t := ⟨j, hj⟩
  have hsub : Subsingleton (BarAliveIndex bars t →₀ k) :=
    ModuleCat.isZero_iff_subsingleton.mp hz
  have he := congrArg (fun f : BarAliveIndex bars t →₀ k => f a)
    (hsub.elim (Finsupp.single a 1) 0)
  simp at he

private theorem alive_strictScaleFloor_iff {b : PersistenceBar}
    (hb : 0 < b.birth) (hbcrit : b.birth ∈ vietorisRipsCriticalScales X)
    (hd : b.death ≠ ⊤) (hdcrit : b.death.toNNReal ∈ vietorisRipsCriticalScales X)
    (r : ℝ≥0) : b.Alive (vietorisRipsStrictScaleFloor X r) ↔ b.RightClosedAlive r := by
  have hpos : 0 < b.death.toNNReal := by
    apply ENNReal.coe_lt_coe.mp
    rw [ENNReal.coe_zero, ENNReal.coe_toNNReal hd]
    exact (zero_le : (0 : ℝ≥0∞) ≤ (b.birth : ℝ≥0∞)).trans_lt b.birth_lt_death
  unfold PersistenceBar.Alive PersistenceBar.RightClosedAlive
  rw [le_vietorisRipsStrictScaleFloor_iff X hbcrit, or_iff_right hb.ne',
    ← ENNReal.coe_toNNReal hd, ENNReal.coe_lt_coe, ENNReal.coe_le_coe]
  refine and_congr_right (fun _ => ?_)
  rw [← not_le, le_vietorisRipsStrictScaleFloor_iff X hdcrit, or_iff_right hpos.ne', not_lt]

/-- A finite nonempty metric space has a positive-degree open Rips barcode
with open births and closed deaths. The same endpoints with closed births and
open deaths represent the corresponding closed Rips persistence module. -/
theorem vietorisRipsLt_thickening_existsRightClosedBarcode_finiteDeaths [Nonempty X]
    (k : Type u) [Field k] (i : ℕ) :
    ∃ (A : Type) (_ : Finite A) (bars : A → PersistenceBar),
      (∀ a, (bars a).death ≠ ⊤) ∧
      Nonempty (rightClosedBarModule k bars ≅ openRipsThickeningPersistence X k (i + 1)) ∧
      Nonempty (barModule k bars ≅ closedRipsThickeningPersistence X k (i + 1)) := by
  obtain ⟨A, hA, bars, hends, ⟨e⟩⟩ := vietorisRipsLe_thickening_existsBarcode X k (i + 1)
  have hborn (j : A) : 0 < (bars j).birth := by
    apply pos_of_ne_zero
    intro hj
    have hz := (isZero_positive_closedRipsThickeningPersistence_zero X k i).of_iso (e.app 0)
    apply bar_not_alive_of_isZero bars hz j
    rw [PersistenceBar.Alive, hj]
    exact ⟨le_rfl, by simpa only [hj] using (bars j).birth_lt_death⟩
  have hdeath (j : A) : (bars j).death ≠ ⊤ := by
    intro hj
    let D : ℝ≥0 := ⟨diam (Set.univ : Set X), diam_nonneg⟩
    let t := max D (bars j).birth
    have hz := (isZero_closedRipsThickeningPersistence_of_diam_le
      (X := X) Set.finite_univ.isBounded k (Nat.succ_ne_zero i)
      (NNReal.coe_le_coe.mpr (le_max_left D (bars j).birth))).of_iso (e.app t)
    exact bar_not_alive_of_isZero bars hz j ⟨le_max_right _ _, hj ▸ ENNReal.coe_lt_top⟩
  have halive (r : ℝ≥0) (j : A) :
      (bars j).Alive ((vietorisRipsStrictScaleFloorFunctor X).obj r) ↔ (bars j).RightClosedAlive r := by
    apply alive_strictScaleFloor_iff X (hborn j) _ (hdeath j) _ r
    · obtain ⟨a, b, hab, hj⟩ := hends j
      rw [hj]
      exact (vietorisRipsCriticalScaleIndex X a).property
    · obtain ⟨a, b, hab, hj⟩ := hends j
      rw [hj]
      change (if h : b.val + 1 < (vietorisRipsCriticalScales X).card then
          ((vietorisRipsCriticalScaleIndex X ⟨b.val + 1, h⟩ : ℝ≥0) : ℝ≥0∞) else ⊤).toNNReal ∈ _
      split_ifs with h
      · rw [ENNReal.toNNReal_coe]
        exact (vietorisRipsCriticalScaleIndex X ⟨b.val + 1, h⟩).property
      · exact zero_mem_vietorisRipsCriticalScales X
  let q := barModuleIso_rightClosedBarModule k (vietorisRipsStrictScaleFloorFunctor X) bars halive
  exact ⟨A, hA, bars, hdeath, ⟨q.symm ≪≫ Functor.isoWhiskerLeft
    (vietorisRipsStrictScaleFloorFunctor X) e ≪≫
    (openRipsThickeningPersistenceIso_strictScaleFloor X k i).symm⟩, ⟨e⟩⟩

end StrictFloor

section Bottleneck

open PaperLib.CategoryTheory

variable {X Y : Type u} [MetricSpace X] [MetricSpace Y]

/-- Finite right-closed barcodes with finite deaths representing open Rips thickenings
satisfy the bottleneck bound by twice the extended Gromov–Hausdorff distance. -/
theorem vietorisRipsLt_thickening_bottleneckDistance_le
    (k : Type u) [Field k] (i : ℕ) {A B : Type} [Finite A] [Finite B]
    (barsA : A → PersistenceBar) (barsB : B → PersistenceBar)
    (hA : ∀ a, (barsA a).death ≠ ⊤) (hB : ∀ b, (barsB b).death ≠ ⊤)
    (eA : rightClosedBarModule k barsA ≅ openRipsThickeningPersistence X k i)
    (eB : rightClosedBarModule k barsB ≅ openRipsThickeningPersistence Y k i) :
    persistenceBottleneckDistance barsA barsB ≤ 2 * correspondenceEGHDist X Y := by
  let d := interleavingDist (AddMonoidHom.id NNReal) monotone_id (C := ModuleCat.{u} k)
  let V := openRipsThickeningPersistence X k i
  let W := openRipsThickeningPersistence Y k i
  have hzero {ι : Type} (bars : ι → PersistenceBar) {U : ℝ≥0 ⥤ ModuleCat.{u} k}
      (e : rightClosedBarModule k bars ≅ U) : d (barModule k bars) U = 0 := by
    refine le_antisymm (le_trans (interleavingDist_triangle _ _ _ (rightClosedBarModule k bars) _) ?_)
      zero_le
    change d (barModule k bars) (rightClosedBarModule k bars) +
      d (rightClosedBarModule k bars) U ≤ 0
    dsimp only [d]
    rw [barModule_rightClosedBarModule_interleavingDist_eq_zero k bars,
      interleavingDist_eq_zero_of_iso _ _ e, add_zero]
  have hzeroB : d W (barModule k barsB) = 0 :=
    (interleavingDist_comm _ _ _ _).trans (hzero barsB eB)
  calc
    _ ≤ d (barModule k barsA) (barModule k barsB) :=
      persistenceBottleneckDistance_le_interleavingDist barsA barsB hA hB k
    _ ≤ d (barModule k barsA) V + d V (barModule k barsB) :=
      interleavingDist_triangle _ _ _ _ _
    _ ≤ d (barModule k barsA) V + (d V W + d W (barModule k barsB)) :=
      add_le_add le_rfl (interleavingDist_triangle _ _ _ _ _)
    _ = d V W := by rw [hzero barsA eA, hzeroB, add_zero, zero_add]
    _ ≤ _ := vietorisRipsLt_thickening_interleavingDist_le_of_metricSpace
      (ModuleCat.{u} k) (ModuleCat.of k k) i X Y

/-- The positive-degree bottleneck bound for finite nonempty open Rips thickenings,
with exact right-closed barcode representations. -/
theorem corollary_6_13_finite_open_positiveDegree [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (k : Type u) [Field k] (i : ℕ) :
    ∃ (A B : Type) (_ : Finite A) (_ : Finite B) (barsA : A → PersistenceBar)
      (barsB : B → PersistenceBar),
      Nonempty (rightClosedBarModule k barsA ≅ openRipsThickeningPersistence X k (i + 1)) ∧
      Nonempty (rightClosedBarModule k barsB ≅ openRipsThickeningPersistence Y k (i + 1)) ∧
      persistenceBottleneckDistance barsA barsB ≤ 2 * correspondenceEGHDist X Y := by
  obtain ⟨A, hA, barsA, hdA, ⟨eA⟩, _⟩ :=
    vietorisRipsLt_thickening_existsRightClosedBarcode_finiteDeaths X k i
  obtain ⟨B, hB, barsB, hdB, ⟨eB⟩, _⟩ :=
    vietorisRipsLt_thickening_existsRightClosedBarcode_finiteDeaths Y k i
  exact ⟨A, B, hA, hB, barsA, barsB, ⟨eA⟩, ⟨eB⟩,
    vietorisRipsLt_thickening_bottleneckDistance_le k (i + 1) barsA barsB hdA hdB eA eB⟩

end Bottleneck

end MetricReconstruction
