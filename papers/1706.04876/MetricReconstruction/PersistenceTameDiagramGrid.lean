module

public import MetricReconstruction.PersistenceTameDiagram
public import MetricReconstruction.PersistenceDecomposition
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Basic.NNReal.Basic

public section

/-!
# Finite barcode approximations of q-tame persistence

Sampling a persistence module on a uniform grid and keeping each sampled
value until the next grid point gives an interleaved module. If the module
vanishes from some scale onward, the grid can be capped at a zero stage.
Sampling the image of a positive shift of a q-tame module then gives a
finite barcode approximation.
-/

noncomputable section

open CategoryTheory PaperLib.CategoryTheory CategoryTheory.Limits
open scoped NNReal ENNReal

namespace MetricReconstruction

variable {k : Type*} [Field k]

private def gridFloorIndex (δ t : ℝ≥0) : ℕ :=
  Nat.floor (t / δ)

private theorem gridFloorIndex_mono (δ : ℝ≥0) : Monotone (gridFloorIndex δ) :=
  fun _ _ h => Nat.floor_mono (div_le_div_of_nonneg_right h zero_le)

/-- Round a nonnegative parameter down to a multiple of the grid spacing. -/
def persistenceUniformGridFloor (δ : ℝ≥0) : ℝ≥0 ⥤ ℝ≥0 :=
  (show Monotone (fun t => (gridFloorIndex δ t : ℝ≥0) * δ) from fun _ _ h =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (gridFloorIndex_mono δ h)) zero_le).functor

private theorem gridFloor_le {δ : ℝ≥0} (hδ : 0 < δ) (t : ℝ≥0) :
    (persistenceUniformGridFloor δ).obj t ≤ t :=
  (le_div_iff₀ hδ).mp (Nat.floor_le (zero_le : 0 ≤ t / δ))

@[simp] theorem persistenceUniformGridFloor_obj_mul {δ : ℝ≥0} (hδ : 0 < δ) (n : ℕ) :
    (persistenceUniformGridFloor δ).obj ((n : ℝ≥0) * δ) = (n : ℝ≥0) * δ := by
  change (gridFloorIndex δ ((n : ℝ≥0) * δ) : ℝ≥0) * δ = (n : ℝ≥0) * δ
  rw [gridFloorIndex, mul_div_cancel_right₀ _ hδ.ne', Nat.floor_natCast]

private theorem le_gridFloor_add {δ : ℝ≥0} (hδ : 0 < δ) (t : ℝ≥0) :
    t ≤ (persistenceUniformGridFloor δ).obj (t + δ) := by
  have hn : gridFloorIndex δ t + 1 ≤ gridFloorIndex δ (t + δ) := by
    apply Nat.le_floor
    rw [Nat.cast_add, Nat.cast_one, add_div, div_self hδ.ne']
    exact add_le_add_left (Nat.floor_le (zero_le : 0 ≤ t / δ)) 1
  apply (div_le_iff₀ hδ).mp
  apply (Nat.lt_floor_add_one (t / δ)).le.trans
  exact_mod_cast hn

/-- The left-constant interpolation on a uniform grid is interleaved with
the original module at the grid spacing. -/
def persistenceUniformGridInterleaving (V : ℝ≥0 ⥤ ModuleCat k)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    Interleaving V (persistenceUniformGridFloor δ ⋙ V) (zero_le : 0 ≤ δ) where
  φ t := V.map (homOfLE (le_gridFloor_add hδ t))
  ψ t := V.map (homOfLE ((gridFloor_le hδ t).trans (le_add_of_nonneg_right zero_le)))
  naturality_φ _ := by simp only [Functor.comp_map, ← V.map_comp]; rfl
  naturality_ψ _ := by simp only [Functor.comp_map, ← V.map_comp]; rfl
  φ_ψ _ := by simp only [← V.map_comp]; rfl
  ψ_φ _ := by simp only [Functor.comp_map, ← V.map_comp]; rfl

private def cappedGridIndex (δ : ℝ≥0) (n : ℕ) : ℝ≥0 ⥤ Fin (n + 1) :=
  (show Monotone (fun t : ℝ≥0 =>
    (⟨min (gridFloorIndex δ t) n, lt_of_le_of_lt (min_le_right _ _) (Nat.lt_succ_self _)⟩ :
      Fin (n + 1))) from fun _ _ h =>
      min_le_min (gridFloorIndex_mono δ h) le_rfl).functor

private def uniformGridScale (δ : ℝ≥0) (n : ℕ) : Fin (n + 1) ⥤ ℝ≥0 :=
  (show Monotone (fun i : Fin (n + 1) => (i.val : ℝ≥0) * δ) from fun _ _ h =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) zero_le).functor

private theorem cappedGridScale_le (δ : ℝ≥0) (n : ℕ) (t : ℝ≥0) :
    (uniformGridScale δ n).obj ((cappedGridIndex δ n).obj t) ≤
      (persistenceUniformGridFloor δ).obj t :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) zero_le

private def cappedGridIso (V : ℝ≥0 ⥤ ModuleCat k) (δ : ℝ≥0) (n : ℕ)
    (hz : ∀ t : ℝ≥0, (n : ℝ≥0) * δ ≤ t → IsZero (V.obj t)) :
    cappedGridIndex δ n ⋙ (uniformGridScale δ n ⋙ V) ≅ persistenceUniformGridFloor δ ⋙ V := by
  have hiso (t : ℝ≥0) : IsIso (V.map (homOfLE (cappedGridScale_le δ n t))) := by
    let m := gridFloorIndex δ t
    change IsIso (V.map (homOfLE (show ((min m n : ℕ) : ℝ≥0) * δ ≤
      (m : ℝ≥0) * δ from cappedGridScale_le δ n t)))
    by_cases hm : m ≤ n
    · have he : ((min m n : ℕ) : ℝ≥0) * δ = (m : ℝ≥0) * δ := by rw [min_eq_left hm]
      have aux (s t : ℝ≥0) (e : s = t) (h : s ≤ t) : IsIso (V.map (homOfLE h)) := by
        subst t
        rw [show homOfLE h = 𝟙 s from Subsingleton.elim _ _, V.map_id]
        infer_instance
      exact aux _ _ he _
    · have hn := le_of_not_ge hm
      have hmin : (n : ℝ≥0) * δ ≤ ((min m n : ℕ) : ℝ≥0) * δ := by rw [min_eq_right hn]
      exact isIso_of_source_target_iso_zero _
        ((hz _ hmin).isoZero)
        ((hz _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) zero_le)).isoZero)
  exact NatIso.ofComponents
    (fun t => asIso (V.map (homOfLE (cappedGridScale_le δ n t)))) (by
      intro s t f
      simp only [Functor.comp_map, asIso_hom, ← V.map_comp]
      rfl)

private def metricGridBar {n : ℕ} {δ : ℝ≥0} (hδ : 0 < δ) (a b : Fin (n + 1))
    (hab : a ≤ b) : PersistenceBar where
  birth := (a.val : ℝ≥0) * δ
  death := (((b.val + 1 : ℕ) : ℝ≥0) * δ : ℝ≥0)
  birth_lt_death := ENNReal.coe_lt_coe.mpr
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_of_le hab)) hδ)

private theorem metricGridBar_alive {n : ℕ} {δ : ℝ≥0} (hδ : 0 < δ)
    (a b : Fin (n + 1)) (hab : a ≤ b) (hb : b.val < n) (t : ℝ≥0) :
    (metricGridBar hδ a b hab).Alive t ↔
      a ≤ (cappedGridIndex δ n).obj t ∧ (cappedGridIndex δ n).obj t ≤ b := by
  let m := gridFloorIndex δ t
  change (a.val : ℝ≥0) * δ ≤ t ∧
    (t : ℝ≥0∞) < (((b.val + 1 : ℕ) : ℝ≥0) * δ : ℝ≥0) ↔
      a.val ≤ min m n ∧ min m n ≤ b.val
  rw [ENNReal.coe_lt_coe, ← le_div_iff₀ hδ, ← div_lt_iff₀ hδ,
    ← Nat.le_floor_iff zero_le, ← Nat.floor_lt zero_le]
  change a.val ≤ m ∧ m < b.val + 1 ↔ a.val ≤ min m n ∧ min m n ≤ b.val
  have ha : a.val ≤ n := Nat.le_of_lt_succ a.isLt
  omega

private theorem grid_barcodes_dead_at_cap {n : ℕ} (V : Fin (n + 1) ⥤ ModuleCat k)
    {J : Type} (bars : J → PersistenceBar)
    (e : finitePersistenceGrid (n + 1) ⋙ barModule k bars ≅ V)
    (hz : IsZero (V.obj (Fin.last n))) (j : J)
    {a b : Fin (n + 1)} (hab : a ≤ b) (hb : bars j = finitePersistenceBar a b hab) :
    b.val < n := by
  by_contra! hn
  have h_alive : (bars j).Alive ((finitePersistenceGrid (n + 1)).obj (Fin.last n)) := by
    rw [hb, finitePersistenceBar_alive]
    exact ⟨show a.val ≤ n from Nat.le_of_lt_succ a.isLt, hn⟩
  have hzero := hz.of_iso (e.app (Fin.last n))
  have hsub := ModuleCat.isZero_iff_subsingleton.mp hzero
  let q := (⟨j, h_alive⟩ : BarAliveIndex bars _)
  exact Finsupp.single_ne_zero.mpr (one_ne_zero (α := k))
    (hsub.elim (Finsupp.single q 1) 0)

private theorem uniformGrid_exists_barcode (V : ℝ≥0 ⥤ ModuleCat k)
    [∀ t, Module.Finite k (V.obj t)] {δ : ℝ≥0} (hδ : 0 < δ) (n : ℕ)
    (hz : ∀ t : ℝ≥0, (n : ℝ≥0) * δ ≤ t → IsZero (V.obj t)) :
    ∃ (J : Type) (_ : Finite J) (bars : J → PersistenceBar),
      (∀ j, ∃ i e : ℕ, i < e ∧ (bars j).birth = i * δ ∧
        (bars j).death = ((e * δ : ℝ≥0) : ℝ≥0∞)) ∧
      Nonempty (barModule k bars ≅ persistenceUniformGridFloor δ ⋙ V) := by
  let G := uniformGridScale δ n ⋙ V
  have (i : Fin (n + 1)) : Module.Finite k (G.obj i) := inferInstanceAs
    (Module.Finite k (V.obj ((uniformGridScale δ n).obj i)))
  obtain ⟨J, hJ, discrete, hend, ⟨e⟩⟩ := finitePersistence_existsBarcode G
  choose a b hab hb using hend
  have hb' (j : J) : (b j).val < n :=
    grid_barcodes_dead_at_cap G discrete e (hz _ le_rfl) j (hab j) (hb j)
  let bars : J → PersistenceBar := fun j => metricGridBar hδ (a j) (b j) (hab j)
  let π := cappedGridIndex δ n
  have h (r : ℝ≥0) (j : J) :
      (discrete j).Alive ((π ⋙ finitePersistenceGrid (n + 1)).obj r) ↔ (bars j).Alive r := by
    change (discrete j).Alive ((finitePersistenceGrid (n + 1)).obj (π.obj r)) ↔
      (metricGridBar hδ (a j) (b j) (hab j)).Alive r
    rw [hb j, finitePersistenceBar_alive, metricGridBar_alive hδ _ _ _ (hb' j)]
  let q := barModuleIso_of_alive_iff k (π ⋙ finitePersistenceGrid (n + 1)) (𝟭 ℝ≥0)
    discrete bars h
  exact ⟨J, hJ, bars, fun j => ⟨(a j).val, (b j).val + 1,
      Nat.lt_succ_of_le (hab j), rfl, rfl⟩,
    ⟨(Functor.leftUnitor _).symm ≪≫ q.symm ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft π e ≪≫ cappedGridIso V δ n hz⟩⟩

/-- The grid sampling of the positive shift image of an eventually zero q-tame
module has a finite barcode with endpoints on the sampling grid. -/
theorem IsQTamePersistenceModule.exists_shiftImage_gridBarcode
    {V : ℝ≥0 ⥤ ModuleCat k} (hV : IsQTamePersistenceModule V)
    {L : ℝ≥0} (hz : ∀ t : ℝ≥0, L ≤ t → IsZero (V.obj t))
    {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ (J : Type) (_ : Finite J) (bars : J → PersistenceBar),
      (∀ j, ∃ i e : ℕ, i < e ∧ (bars j).birth = i * δ ∧
        (bars j).death = ((e * δ : ℝ≥0) : ℝ≥0∞)) ∧
      Nonempty (barModule k bars ≅ persistenceUniformGridFloor δ ⋙ persistenceShiftImage V δ) := by
  let W := persistenceShiftImage V δ
  have (t : ℝ≥0) : Module.Finite k (W.obj t) := hV.finite_shiftImage_obj hδ t
  let n := Nat.ceil (L / δ)
  have hn : L ≤ (n : ℝ≥0) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hW (t : ℝ≥0) (ht : (n : ℝ≥0) * δ ≤ t) : IsZero (W.obj t) := by
    have hzero := ModuleCat.isZero_iff_subsingleton.mp
      (hz (t + δ) (hn.trans (ht.trans (le_add_of_nonneg_right zero_le))))
    apply ModuleCat.isZero_iff_subsingleton.mpr
    exact Subsingleton.intro fun x y => Subtype.ext (hzero.elim x.val y.val)
  exact uniformGrid_exists_barcode W hδ n hW

/-- A q-tame module which vanishes past a finite scale can be interleaved
with a finite barcode of finite deaths at any prescribed positive shift. -/
theorem IsQTamePersistenceModule.exists_interleaving_finiteBarcode
    {V : ℝ≥0 ⥤ ModuleCat k} (hV : IsQTamePersistenceModule V)
    {L : ℝ≥0} (hz : ∀ t : ℝ≥0, L ≤ t → IsZero (V.obj t))
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (J : Type) (_ : Finite J) (bars : J → PersistenceBar),
      (∀ j, (bars j).death ≠ ⊤) ∧
      Nonempty (Interleaving V (barModule k bars) (zero_le : 0 ≤ ε)) := by
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hδ₂ : δ + δ + 0 = ε := by dsimp [δ]; ring
  obtain ⟨J, hJ, bars, hends, ⟨e⟩⟩ := hV.exists_shiftImage_gridBarcode hz hδ
  let I := ((persistenceShiftImageInterleaving V δ).trans
    (persistenceUniformGridInterleaving (persistenceShiftImage V δ) hδ)).trans (Interleaving.ofIso e.symm)
  have hfin (j : J) : (bars j).death ≠ ⊤ := by
    obtain ⟨_, _, _, _, hd⟩ := hends j
    rw [hd]
    exact ENNReal.coe_ne_top
  exact ⟨J, hJ, bars, hfin, ⟨I.mono hδ₂.le⟩⟩

end MetricReconstruction
