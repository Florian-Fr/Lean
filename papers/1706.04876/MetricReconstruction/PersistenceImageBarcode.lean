module

public import MetricReconstruction.PersistenceDecomposition
public import MetricReconstruction.PersistenceStability

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Barcodes of images of finite barcode modules

A common grid contains the finite endpoints of both barcodes. Between grid
points each structure map of both modules, and hence of their image, is an
isomorphism. Decompose the image on the grid and pull its barcode back to the
original scale axis.
-/

noncomputable section

open CategoryTheory Finsupp
open scoped NNReal ENNReal Classical

namespace MetricReconstruction

universe v

private theorem imageMap_isIso {P : Type*} [Preorder P] {k : Type v} [Field k]
    {V W : P ⥤ ModuleCat.{v} k} (f : V ⟶ W) {a b : P} (h : a ⟶ b)
    [IsIso (V.map h)] [IsIso (W.map h)] : IsIso ((persistenceImage f).map h) := by
  let eV := (asIso (V.map h)).toLinearEquiv
  let eW := (asIso (W.map h)).toLinearEquiv
  apply (ConcreteCategory.isIso_iff_bijective _).2
  change Function.Bijective ((persistenceImage f).map h).hom
  constructor
  · intro x y he
    exact Subtype.ext (eW.injective (congrArg Subtype.val he))
  · intro y
    obtain ⟨z, hz⟩ := y.property
    refine ⟨⟨(f.app a).hom (eV.symm z), eV.symm z, rfl⟩, ?_⟩
    apply Subtype.ext
    change (W.map h).hom ((f.app a).hom (eV.symm z)) = y.val
    have he := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.naturality h)) (eV.symm z)
    change (f.app b).hom (eV (eV.symm z)) = _ at he
    rw [eV.apply_symm_apply] at he
    exact he.symm.trans hz

private theorem barMap_isIso_of_alive_iff {k : Type v} [Field k] {A : Type}
    (bars : A → PersistenceBar) {s t : ℝ≥0} (hst : s ≤ t)
    (h : ∀ i, (bars i).Alive s ↔ (bars i).Alive t) :
    IsIso ((barModule k bars).map (homOfLE hst)) := by
  let e := Finsupp.domLCongr (R := k) (M := k) (Equiv.subtypeEquivRight h)
  let e' : (barModule k bars).obj s ≅ (barModule k bars).obj t := e.toModuleIso
  have he : (barModule k bars).map (homOfLE hst) = e'.hom := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro i r
    change barTransition k bars s t (Finsupp.single i r) = e (Finsupp.single i r)
    rw [barTransition_single, dite_eq_left ((h i.val).mp i.property)]
    dsimp only [e]
    rw [Finsupp.domLCongr_single]
    rfl
  rw [he]
  infer_instance

private def scaleFloor (D : Finset ℝ≥0) (h0 : 0 ∈ D) (t : ℝ≥0) : ↥D :=
  ⟨(D.filter (· ≤ t)).max' ⟨0, Finset.mem_filter.mpr ⟨h0, zero_le⟩⟩,
    (Finset.mem_filter.mp (Finset.max'_mem _ _)).1⟩

private theorem scaleFloor_le (D : Finset ℝ≥0) (h0 : 0 ∈ D) (t : ℝ≥0) :
    (scaleFloor D h0 t : ℝ≥0) ≤ t := by
  change (D.filter (fun s : ℝ≥0 => s ≤ t)).max'
    ⟨0, Finset.mem_filter.mpr ⟨h0, zero_le⟩⟩ ≤ t
  exact (Finset.mem_filter.mp (Finset.max'_mem (D.filter (fun s : ℝ≥0 => s ≤ t)) _)).2

private theorem le_scaleFloor {D : Finset ℝ≥0} (h0 : 0 ∈ D) {s t : ℝ≥0} (hs : s ∈ D) (hst : s ≤ t) :
    s ≤ (scaleFloor D h0 t : ℝ≥0) :=
  Finset.le_max' (D.filter (· ≤ t)) s (Finset.mem_filter.mpr ⟨hs, hst⟩)

private def scaleIndex (D : Finset ℝ≥0) : Fin D.card ≃o ↥D := D.orderIsoOfFin rfl

private def finiteScaleIndex (D : Finset ℝ≥0) (h0 : 0 ∈ D) : ℝ≥0 ⥤ Fin D.card :=
  ((scaleIndex D).symm.monotone.comp (show Monotone (scaleFloor D h0) from
    fun s _ h => le_scaleFloor h0 (scaleFloor D h0 s).property ((scaleFloor_le D h0 s).trans h))).functor

private def scaleAt (D : Finset ℝ≥0) : Fin D.card ⥤ ℝ≥0 :=
  (show Monotone (fun t => (scaleIndex D t : ℝ≥0)) from (scaleIndex D).monotone).functor

private theorem scaleAt_index (D : Finset ℝ≥0) (h0 : 0 ∈ D) (t : ℝ≥0) :
    (scaleAt D).obj ((finiteScaleIndex D h0).obj t) = (scaleFloor D h0 t : ℝ≥0) :=
  congrArg Subtype.val ((scaleIndex D).apply_symm_apply (scaleFloor D h0 t))

private theorem scaleAt_le_iff (D : Finset ℝ≥0) (h0 : 0 ∈ D) (a : Fin D.card) (t : ℝ≥0) :
    (scaleAt D).obj a ≤ t ↔ a ≤ (finiteScaleIndex D h0).obj t := by
  change (scaleIndex D a : ℝ≥0) ≤ t ↔ a ≤ (scaleIndex D).symm (scaleFloor D h0 t)
  rw [← (scaleIndex D).le_iff_le, (scaleIndex D).apply_symm_apply]
  exact ⟨le_scaleFloor h0 (scaleIndex D a).property,
    fun h => (show (scaleIndex D a : ℝ≥0) ≤ scaleFloor D h0 t from h).trans (scaleFloor_le D h0 t)⟩

private def scaleBar {D : Finset ℝ≥0} {a b : Fin D.card} (hab : a ≤ b) : PersistenceBar where
  birth := (scaleAt D).obj a
  death := if h : b.val + 1 < D.card then ((scaleAt D).obj ⟨b.val + 1, h⟩ : ℝ≥0∞) else ⊤
  birth_lt_death := by
    split_ifs with hb
    · exact ENNReal.coe_lt_coe.mpr ((scaleIndex D).strictMono
        (show a < ⟨b.val + 1, hb⟩ from Nat.lt_succ_of_le hab))
    · exact ENNReal.coe_lt_top

private theorem scaleBar_alive {D : Finset ℝ≥0} (h0 : 0 ∈ D) {a b : Fin D.card}
    (hab : a ≤ b) (t : ℝ≥0) :
    (scaleBar hab).Alive t ↔ a ≤ (finiteScaleIndex D h0).obj t ∧ (finiteScaleIndex D h0).obj t ≤ b := by
  change _ ∧ (_ : ℝ≥0∞) < _ ↔ _
  unfold scaleBar
  simp only [scaleAt_le_iff D h0]
  split_ifs with hb
  · rw [ENNReal.coe_lt_coe, ← not_le, scaleAt_le_iff D h0]
    exact and_congr_right fun _ => by
      change ¬ b.val + 1 ≤ ((finiteScaleIndex D h0).obj t).val ↔
        ((finiteScaleIndex D h0).obj t).val ≤ b.val
      omega
  · exact and_congr_right fun _ =>
      ⟨fun _ => Fin.le_def.mpr (by have := ((finiteScaleIndex D h0).obj t).isLt; omega),
        fun _ => ENNReal.coe_lt_top⟩

private theorem alive_scaleFloor_iff {D : Finset ℝ≥0} (h0 : 0 ∈ D) {bar : PersistenceBar}
    (hBirth : bar.birth ∈ D) (hDeath : bar.death.toNNReal ∈ D) (t : ℝ≥0) :
    bar.Alive (scaleFloor D h0 t : ℝ≥0) ↔ bar.Alive t := by
  unfold PersistenceBar.Alive
  apply and_congr
  · exact ⟨fun h => h.trans (scaleFloor_le D h0 t), le_scaleFloor h0 hBirth⟩
  · by_cases hd : bar.death = ⊤
    · rw [hd]
      exact iff_of_true ENNReal.coe_lt_top ENNReal.coe_lt_top
    · rw [← ENNReal.coe_toNNReal hd, ENNReal.coe_lt_coe, ENNReal.coe_lt_coe]
      exact ⟨fun h => lt_of_not_ge fun ht => h.not_ge (le_scaleFloor h0 hDeath ht),
        fun h => (scaleFloor_le D h0 t).trans_lt h⟩

/-- The image of a map between finite barcode modules is itself a finite barcode
module. A grid containing the original finite endpoints suffices to recover it. -/
theorem persistenceImage_existsBarcode {k : Type v} [Field k] {A B : Type} [Finite A] [Finite B]
    {barsA : A → PersistenceBar} {barsB : B → PersistenceBar}
    (f : barModule k barsA ⟶ barModule k barsB) :
    ∃ (J : Type) (_ : Finite J) (bars : J → PersistenceBar),
      Nonempty (barModule k bars ≅ persistenceImage f) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let D := insert 0 (((Finset.univ.image fun a => (barsA a).birth) ∪
      (Finset.univ.image fun a => (barsA a).death.toNNReal)) ∪
    ((Finset.univ.image fun b => (barsB b).birth) ∪
      (Finset.univ.image fun b => (barsB b).death.toNNReal)))
  let h0 : 0 ∈ D := Finset.mem_insert_self _ _
  let π := finiteScaleIndex D h0
  let σ := scaleAt D
  let M := persistenceImage f
  let V := σ ⋙ M
  let hfloor (t : ℝ≥0) : σ.obj (π.obj t) ≤ t := (scaleAt_index D h0 t).trans_le (scaleFloor_le D h0 t)
  have hA (t : ℝ≥0) (j : A) : (barsA j).Alive (σ.obj (π.obj t)) ↔ (barsA j).Alive t := by
    rw [scaleAt_index]
    apply alive_scaleFloor_iff
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
  have hB (t : ℝ≥0) (j : B) : (barsB j).Alive (σ.obj (π.obj t)) ↔ (barsB j).Alive t := by
    rw [scaleAt_index]
    apply alive_scaleFloor_iff
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
  have hiso (t : ℝ≥0) : IsIso (M.map (homOfLE (hfloor t))) := by
    have := barMap_isIso_of_alive_iff (k := k) barsA (hfloor t) (hA t)
    have := barMap_isIso_of_alive_iff (k := k) barsB (hfloor t) (hB t)
    exact imageMap_isIso f _
  let eM : π ⋙ V ≅ M := NatIso.ofComponents
    (fun t => asIso (M.map (homOfLE (hfloor t)))) (by
      intro s t f
      change M.map _ ≫ M.map _ = M.map _ ≫ M.map _
      rw [← M.map_comp, ← M.map_comp]
      rfl)
  have (i : Fin D.card) : Module.Finite k (V.obj i) :=
    persistenceImage_obj_finite f (σ.obj i)
  obtain ⟨J, hJ, discrete, hend, ⟨e⟩⟩ := finitePersistence_existsBarcode V
  choose a b hab hb using hend
  let bars : J → PersistenceBar := fun j => scaleBar (hab j)
  have h (r : ℝ≥0) (j : J) :
      (discrete j).Alive ((π ⋙ finitePersistenceGrid D.card).obj r) ↔ (bars j).Alive r := by
    change (discrete j).Alive ((finitePersistenceGrid D.card).obj (π.obj r)) ↔ (scaleBar (hab j)).Alive r
    rw [hb j, finitePersistenceBar_alive, scaleBar_alive h0]
  let q := barModuleIso_of_alive_iff k (π ⋙ finitePersistenceGrid D.card) (𝟭 ℝ≥0) discrete bars h
  exact ⟨J, hJ, bars, ⟨(Functor.leftUnitor _).symm ≪≫ q.symm ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft π e ≪≫ eM⟩⟩

/-- An injection into a finite barcode with finite deaths cannot have an
essential bar in its source. -/
theorem persistenceBar_ne_top_of_injective_barModule {k : Type v} [Field k] {A B : Type} [Finite B]
    {barsA : A → PersistenceBar} {barsB : B → PersistenceBar}
    (f : barModule k barsA ⟶ barModule k barsB) (hf : ∀ r, Function.Injective (f.app r).hom)
    (hB : ∀ b, (barsB b).death ≠ ⊤) (a : A) : (barsA a).death ≠ ⊤ := by
  intro he
  let := Fintype.ofFinite B
  let D := insert (barsA a).birth (Finset.univ.image fun b => (barsB b).death.toNNReal)
  let hD : D.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  let t := D.max' hD
  have hA : (barsA a).Alive t := ⟨Finset.le_max' D _ (Finset.mem_insert_self _ _),
    he ▸ ENNReal.coe_lt_top⟩
  have hempty : IsEmpty (BarAliveIndex barsB t) := ⟨fun b => by
    have hd : (barsB b.val).death.toNNReal ≤ t := Finset.le_max' D _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    exact b.property.2.not_ge (by rw [← ENNReal.coe_toNNReal (hB b.val), ENNReal.coe_le_coe]; exact hd)⟩
  have hz : (f.app t).hom (Finsupp.single ⟨a, hA⟩ 1) = (f.app t).hom 0 := by
    change _ = (_ : BarAliveIndex barsB t →₀ k)
    exact Subsingleton.elim _ _
  exact (Finsupp.single_ne_zero.mpr one_ne_zero) (hf t hz)

end MetricReconstruction
