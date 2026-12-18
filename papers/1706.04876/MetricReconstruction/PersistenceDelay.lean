module

public import MetricReconstruction.PersistenceStability
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Basic.ENNReal.Operations

/-!
# Translating the barcodes of an interleaving

Translating the source intervals to the right makes the forward map of an
interleaving a map with no shift in its indices. Below the translation scale
the translated source is zero. The two interleaving identities bound the
lifetime of the kernel and the time until a target vector enters the image.
-/

public section

noncomputable section

open CategoryTheory PaperLib.CategoryTheory
open scoped NNReal ENNReal

universe u

namespace MetricReconstruction

@[simp] theorem PersistenceBar.delay_alive_add (b : PersistenceBar) (δ t : ℝ≥0) :
    (b.delay δ).Alive (t + δ) ↔ b.Alive t := by
  unfold PersistenceBar.Alive PersistenceBar.delay
  simp only [ENNReal.coe_add, add_le_add_iff_right]
  exact and_congr_right fun _ => ⟨fun h => lt_of_not_ge fun h' =>
    h.not_ge (add_le_add_left h' _), ENNReal.add_lt_add_right ENNReal.coe_ne_top⟩

/-- A barcode translated by `δ`, observed at `t + δ`, identifies with the original
barcode observed at `t`. -/
def barModuleDelayIso (k : Type*) [Field k] {A : Type u} (bars : A → PersistenceBar) (δ : ℝ≥0) :
    Preorder.shiftFunctor δ ⋙ barModule k (fun j => (bars j).delay δ) ≅ barModule k bars :=
  barModuleIso_of_alive_iff k (Preorder.shiftFunctor δ) (𝟭 ℝ≥0) _ _
    (fun t j => (bars j).delay_alive_add δ t) ≪≫ Functor.leftUnitor _

section Map

variable {k : Type*} [Field k] {A : Type u} {bars : A → PersistenceBar}
  {W : ℝ≥0 ⥤ ModuleCat k} {δ : ℝ≥0}

/-- The components of a forward shifted map on the translated interval sum. -/
private def delayBarApp (f : barModule k bars ⟶ Preorder.shiftFunctor δ ⋙ W) (t : ℝ≥0) :
    (barModule k (fun j => (bars j).delay δ)).obj t ⟶ W.obj t :=
  if h : δ ≤ t then
    eqToHom (congrArg (barModule k (fun j => (bars j).delay δ)).obj (tsub_add_cancel_of_le h).symm) ≫
      (barModuleDelayIso k bars δ).hom.app (t - δ) ≫ f.app (t - δ) ≫
      eqToHom (congrArg W.obj (tsub_add_cancel_of_le h))
  else 0

private theorem delayBarApp_add (f : barModule k bars ⟶ Preorder.shiftFunctor δ ⋙ W) (t : ℝ≥0) :
    delayBarApp f (t + δ) = (barModuleDelayIso k bars δ).hom.app t ≫ f.app t := by
  let D := barModule k (fun j => (bars j).delay δ)
  have h (s : ℝ≥0) (hs : s = t) :
      eqToHom (congrArg D.obj (congrArg (· + δ) hs).symm) ≫
        (barModuleDelayIso k bars δ).hom.app s ≫ f.app s ≫
        eqToHom (congrArg W.obj (congrArg (· + δ) hs)) =
      (barModuleDelayIso k bars δ).hom.app t ≫ f.app t := by
    subst s
    exact (Category.id_comp _).trans (congrArg ((barModuleDelayIso k bars δ).hom.app t ≫ ·)
      (Category.comp_id (f.app t)))
  rw [delayBarApp, dite_eq_left (le_add_left le_rfl)]
  exact h (t + δ - δ) (add_tsub_cancel_right _ _)

private theorem delayBarModule_zero (t : ℝ≥0) (ht : t < δ)
    (x : (barModule k (fun j => (bars j).delay δ)).obj t) : x = 0 := by
  apply Finsupp.ext
  intro j
  have hj : (bars j.val).birth + δ ≤ t := j.property.1
  exact (ht.not_ge ((le_add_left le_rfl : δ ≤ (bars j.val).birth + δ).trans hj)).elim

/-- A map from a barcode to a shifted persistence module induces an unshifted map
from the translated barcode to the original target. -/
def delayBarModuleNatTrans (f : barModule k bars ⟶ Preorder.shiftFunctor δ ⋙ W) :
    barModule k (fun j => (bars j).delay δ) ⟶ W where
  app := delayBarApp f
  naturality s t h := by
    by_cases hs : δ ≤ s
    · have ht := hs.trans h.le
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + δ := ⟨s - δ, (tsub_add_cancel_of_le hs).symm⟩
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + δ := ⟨t - δ, (tsub_add_cancel_of_le ht).symm⟩
      have hst : s' ≤ t' := le_of_add_le_add_right h.le
      let g := homOfLE hst
      have h₀ : h = (Preorder.shiftFunctor δ).map g := Subsingleton.elim _ _
      rw [h₀, delayBarApp_add, delayBarApp_add]
      change (Preorder.shiftFunctor δ ⋙ _).map g ≫
          ((barModuleDelayIso k bars δ).hom.app t' ≫ f.app t') =
        ((barModuleDelayIso k bars δ).hom.app s' ≫ f.app s') ≫ (Preorder.shiftFunctor δ ⋙ W).map g
      rw [← Category.assoc,
        (barModuleDelayIso k bars δ).hom.naturality g, Category.assoc, f.naturality g,
        ← Category.assoc]
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rw [delayBarModule_zero s (lt_of_not_ge hs) x, map_zero, map_zero]

@[simp] theorem delayBarModuleNatTrans_app_add
    (f : barModule k bars ⟶ Preorder.shiftFunctor δ ⋙ W) (t : ℝ≥0) :
    (delayBarModuleNatTrans f).app (t + δ) =
      (barModuleDelayIso k bars δ).hom.app t ≫ f.app t :=
  delayBarApp_add f t

end Map

section Interleaving

variable {k : Type*} [Field k] {A : Type u} {bars : A → PersistenceBar}
  {W : ℝ≥0 ⥤ ModuleCat k} {δ : ℝ≥0}

local notation "M" => barModule k bars
local notation "D" => barModule k (fun j => PersistenceBar.delay (bars j) δ)

/-- The kernel of the forward map on the translated barcode is killed by the
structure maps of length `2δ`. -/
theorem delayBarModuleNatTrans_interleaving_kernel
    (I : Interleaving M W (show 0 ≤ δ from zero_le)) (t : ℝ≥0) (x : (D).obj t)
    (hx : ((delayBarModuleNatTrans I.φNatTrans).app t).hom x = 0) :
    ((D).map (homOfLE (le_add_right le_rfl : t ≤ t + (δ + δ)))).hom x = 0 := by
  by_cases ht : δ ≤ t
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + δ := ⟨t - δ, (tsub_add_cancel_of_le ht).symm⟩
    let e := barModuleDelayIso k bars δ
    rw [delayBarModuleNatTrans_app_add] at hx
    change (I.φ s).hom ((e.hom.app s).hom x) = 0 at hx
    let h : s ≤ s + δ + δ := (le_add_right le_rfl).trans (le_add_right le_rfl)
    have hzero := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (I.φ_ψ s)) ((e.hom.app s).hom x)
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, hx, map_zero] at hzero
    have hnat := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (e.hom.naturality (homOfLE h))) x
    have hkill : ((D).map (homOfLE (add_le_add_left h δ))).hom x = 0 := by
      apply (ModuleCat.mono_iff_injective (e.hom.app (s + δ + δ))).mp inferInstance
      change (e.hom.app (s + δ + δ)).hom (((Preorder.shiftFunctor δ ⋙ D).map (homOfLE h)).hom x) =
        (e.hom.app (s + δ + δ)).hom 0
      exact hnat.trans (hzero.symm.trans (map_zero _).symm)
    have h₂ (r : ℝ≥0) (hr : s + δ ≤ r) (he : s + δ + δ + δ = r) :
        ((D).map (homOfLE hr)).hom x = 0 := by
      subst r
      exact hkill
    exact h₂ _ _ (add_assoc (s + δ) δ δ)
  · rw [delayBarModule_zero t (lt_of_not_ge ht) x, map_zero]

/-- Every target vector of the forward map on the translated barcode enters its
image after a shift of length `2δ`. -/
theorem delayBarModuleNatTrans_interleaving_lift
    (I : Interleaving M W (show 0 ≤ δ from zero_le)) (t : ℝ≥0) (y : W.obj t) :
    ∃ z : (D).obj (t + (δ + δ)),
      ((delayBarModuleNatTrans I.φNatTrans).app (t + (δ + δ))).hom z =
        (W.map (homOfLE (le_add_right le_rfl : t ≤ t + (δ + δ)))).hom y := by
  let e := barModuleDelayIso k bars δ
  let h : t ≤ t + δ + δ := (le_add_right le_rfl).trans (le_add_right le_rfl)
  have hlift : ∃ z : (D).obj (t + δ + δ),
      ((delayBarModuleNatTrans I.φNatTrans).app (t + δ + δ)).hom z =
        (W.map (homOfLE h)).hom y := by
    refine ⟨(e.inv.app (t + δ)).hom ((I.ψ t).hom y), ?_⟩
    rw [delayBarModuleNatTrans_app_add]
    change (I.φ (t + δ)).hom ((e.hom.app (t + δ)).hom
      ((e.inv.app (t + δ)).hom ((I.ψ t).hom y))) = _
    have hid (x : (M).obj (t + δ)) :
        (e.hom.app (t + δ)).hom ((e.inv.app (t + δ)).hom x) = x := by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] using
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e.inv_hom_id_app (t + δ))) x
    rw [hid]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (I.ψ_φ t)) y
  have h₂ (r : ℝ≥0) (hr : t ≤ r) (he : t + δ + δ = r) :
      ∃ z : (D).obj r, ((delayBarModuleNatTrans I.φNatTrans).app r).hom z =
        (W.map (homOfLE hr)).hom y := by
    subst r
    exact hlift
  exact h₂ _ _ (add_assoc t δ δ)

end Interleaving

end MetricReconstruction
