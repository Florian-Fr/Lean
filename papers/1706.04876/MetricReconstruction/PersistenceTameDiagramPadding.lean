module

public import MetricReconstruction.PersistenceTameDiagramPointsRecovery

@[expose] public section

/-!
# Padding a persistence module at zero

Shifting the original module one unit to the right and assigning the zero
module to each smaller scale makes birth zero an interior diagram coordinate.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory
open scoped NNReal ENNReal ZeroObject

namespace MetricReconstruction

universe u v

variable {k : Type u} [Field k]

private def padAtZeroObj (V : ℝ≥0 ⥤ ModuleCat.{v} k) (s : ℝ≥0) : ModuleCat.{v} k :=
  if 1 ≤ s then V.obj (s - 1) else 0

private theorem padAtZeroObj_of_le (V : ℝ≥0 ⥤ ModuleCat.{v} k) {s : ℝ≥0} (hs : 1 ≤ s) :
    padAtZeroObj V s = V.obj (s - 1) := ite_eq_left hs

private theorem padAtZeroObj_of_lt (V : ℝ≥0 ⥤ ModuleCat.{v} k) {s : ℝ≥0} (hs : s < 1) :
    padAtZeroObj V s = 0 := ite_eq_right hs.not_ge

private def padAtZeroMap (V : ℝ≥0 ⥤ ModuleCat.{v} k) {s t : ℝ≥0} (h : s ≤ t) :
    padAtZeroObj V s ⟶ padAtZeroObj V t :=
  if hs : 1 ≤ s then
    eqToHom (padAtZeroObj_of_le V hs) ≫
      V.map (homOfLE (tsub_le_tsub_right h 1)) ≫
      eqToHom (padAtZeroObj_of_le V (hs.trans h)).symm
  else 0

/-- A persistence module padded by zero on `[0,1)` and translated one unit to the right. -/
@[no_expose] def persistencePadAtZero (V : ℝ≥0 ⥤ ModuleCat.{v} k) : ℝ≥0 ⥤ ModuleCat.{v} k where
  obj := padAtZeroObj V
  map f := padAtZeroMap V (leOfHom f)
  map_id s := by
    by_cases hs : 1 ≤ s
    · simp [padAtZeroMap, hs]
    · have hz : IsZero (padAtZeroObj V s) := by
        rw [padAtZeroObj_of_lt V (lt_of_not_ge hs)]
        exact isZero_zero _
      exact hz.eq_of_src _ _
  map_comp f g := by
    rename_i s t u
    by_cases hs : 1 ≤ s
    · have ht := hs.trans (leOfHom f)
      simp only [padAtZeroMap, dite_eq_left hs, dite_eq_left ht, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (V.map _) (V.map _), ← V.map_comp]
      rfl
    · simp [padAtZeroMap, hs]

/-- The padded module vanishes at every scale below one. -/
theorem isZero_persistencePadAtZero_obj (V : ℝ≥0 ⥤ ModuleCat.{v} k) {s : ℝ≥0} (hs : s < 1) :
    IsZero ((persistencePadAtZero V).obj s) := by
  change IsZero (padAtZeroObj V s)
  rw [padAtZeroObj_of_lt V hs]
  exact isZero_zero _

/-- Eventual vanishing persists after translating the cutoff by one. -/
theorem isZero_persistencePadAtZero_obj_of_eventuallyZero (V : ℝ≥0 ⥤ ModuleCat.{v} k)
    {L : ℝ≥0} (hV : ∀ t : ℝ≥0, L ≤ t → IsZero (V.obj t))
    {s : ℝ≥0} (hs : L + 1 ≤ s) : IsZero ((persistencePadAtZero V).obj s) := by
  have hOne : 1 ≤ s := (le_add_of_nonneg_left zero_le).trans hs
  change IsZero (padAtZeroObj V s)
  rw [padAtZeroObj_of_le V hOne]
  apply hV
  apply le_of_add_le_add_right (a := 1)
  rwa [tsub_add_cancel_of_le hOne]

/-- Every rank with source below the padding cutoff vanishes. -/
theorem persistenceRank_padAtZero_of_lt (V : ℝ≥0 ⥤ ModuleCat.{v} k) {s t : ℝ≥0}
    (hst : s ≤ t) (hs : s < 1) : persistenceRank (persistencePadAtZero V) hst = 0 := by
  have hm : (persistencePadAtZero V).map (homOfLE hst) = 0 :=
    (isZero_persistencePadAtZero_obj V hs).eq_of_src _ _
  rw [persistenceRank, hm, ModuleCat.hom_zero, LinearMap.range_zero]
  exact finrank_bot k _

private theorem rank_range_eqToHom_comp {A B C D : ModuleCat.{v} k} (e : A = B) (e' : C = D)
    (f : B ⟶ C) :
    Module.finrank k (eqToHom e ≫ f ≫ eqToHom e').hom.range =
      Module.finrank k f.hom.range := by
  subst A D
  have he : eqToHom (rfl : B = B) ≫ f ≫ eqToHom (rfl : C = C) = f := by
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg (fun g : B ⟶ C => Module.finrank k g.hom.range) he

/-- Above the cutoff, ranks in the padded module are the translated original ranks. -/
theorem persistenceRank_padAtZero_of_le (V : ℝ≥0 ⥤ ModuleCat.{v} k) {s t : ℝ≥0}
    (hst : s ≤ t) (hs : 1 ≤ s) :
    persistenceRank (persistencePadAtZero V) hst =
      persistenceRank V (tsub_le_tsub_right hst 1) := by
  unfold persistenceRank
  change Module.finrank k (padAtZeroMap V hst).hom.range = _
  rw [padAtZeroMap, dite_eq_left hs, rank_range_eqToHom_comp]

private theorem persistenceRank_congr (V : ℝ≥0 ⥤ ModuleCat.{v} k) {s s' t t' : ℝ≥0}
    (es : s = s') (et : t = t') (h : s ≤ t) (h' : s' ≤ t') :
    persistenceRank V h = persistenceRank V h' := by
  subst s' t'
  rfl

/-- Translating both rank coordinates back by one recovers the original rank. -/
theorem persistenceRank_padAtZero_add_one (V : ℝ≥0 ⥤ ModuleCat.{v} k) {s t : ℝ≥0}
    (hst : s ≤ t) :
    persistenceRank (persistencePadAtZero V) (add_le_add_left hst 1) =
      persistenceRank V hst := by
  rw [persistenceRank_padAtZero_of_le V _ (le_add_of_nonneg_left zero_le)]
  exact persistenceRank_congr V (add_tsub_cancel_right s 1) (add_tsub_cancel_right t 1) _ _

private theorem finite_range_eqToHom_comp {A B C D : ModuleCat.{v} k} (e : A = B) (e' : C = D)
    (f : B ⟶ C) (hf : Module.Finite k f.hom.range) :
    Module.Finite k (eqToHom e ≫ f ≫ eqToHom e').hom.range := by
  subst A D
  have he : eqToHom (rfl : B = B) ≫ f ≫ eqToHom (rfl : C = C) = f := by
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact he.symm ▸ hf

/-- Padding preserves q-tameness. -/
theorem IsQTamePersistenceModule.padAtZero {V : ℝ≥0 ⥤ ModuleCat.{v} k}
    (hV : IsQTamePersistenceModule V) : IsQTamePersistenceModule (persistencePadAtZero V) := by
  intro s t hst
  by_cases hs : 1 ≤ s
  · change Module.Finite k (padAtZeroMap V hst.le).hom.range
    rw [padAtZeroMap, dite_eq_left hs]
    exact finite_range_eqToHom_comp _ _ _ (hV (tsub_lt_tsub_right_of_le hs hst))
  · have hm : (persistencePadAtZero V).map (homOfLE hst.le) = 0 :=
      (isZero_persistencePadAtZero_obj V (lt_of_not_ge hs)).eq_of_src _ _
    rw [hm, ModuleCat.hom_zero, LinearMap.range_zero]
    infer_instance


private def liftPadAtZeroHom {V W : ℝ≥0 ⥤ ModuleCat.{v} k} {s t x y : ℝ≥0}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (es : s - 1 = x) (et : t - 1 = y)
    (f : V.obj x ⟶ W.obj y) : padAtZeroObj V s ⟶ padAtZeroObj W t :=
  eqToHom ((padAtZeroObj_of_le V hs).trans (congrArg V.obj es)) ≫ f ≫
    eqToHom ((padAtZeroObj_of_le W ht).trans (congrArg W.obj et)).symm

private theorem liftPadAtZeroHom_comp {V W U : ℝ≥0 ⥤ ModuleCat.{v} k}
    {s t r x y z : ℝ≥0} (hs : 1 ≤ s) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (es : s - 1 = x) (et : t - 1 = y) (er : r - 1 = z)
    (f : V.obj x ⟶ W.obj y) (g : W.obj y ⟶ U.obj z) :
    liftPadAtZeroHom hs ht es et f ≫ liftPadAtZeroHom ht hr et er g =
      liftPadAtZeroHom hs hr es er (f ≫ g) := by
  simp only [liftPadAtZeroHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private theorem padAtZeroMap_eq_lift {V : ℝ≥0 ⥤ ModuleCat.{v} k} {s t x y : ℝ≥0}
    (h : s ≤ t) (hs : 1 ≤ s) (es : s - 1 = x) (et : t - 1 = y) (hxy : x ≤ y) :
    padAtZeroMap V h = liftPadAtZeroHom hs (hs.trans h) es et (V.map (homOfLE hxy)) := by
  subst x y
  rw [padAtZeroMap, dite_eq_left hs]
  rfl

private theorem padAtZeroScale_add {s δ : ℝ≥0} (hs : 1 ≤ s) :
    s + δ - 1 = (s - 1) + δ :=
  (tsub_add_eq_add_tsub hs).symm

private def padAtZeroShiftApp {V W : ℝ≥0 ⥤ ModuleCat.{v} k} {δ : ℝ≥0}
    (f : ∀ x : ℝ≥0, V.obj x ⟶ W.obj (x + δ)) (s : ℝ≥0) :
    padAtZeroObj V s ⟶ padAtZeroObj W (s + δ) :=
  if hs : 1 ≤ s then
    liftPadAtZeroHom hs (hs.trans le_self_add) rfl (padAtZeroScale_add hs) (f (s - 1))
  else 0

private theorem padAtZeroShiftApp_eq_lift {V W : ℝ≥0 ⥤ ModuleCat.{v} k} {δ s x : ℝ≥0}
    (f : ∀ x : ℝ≥0, V.obj x ⟶ W.obj (x + δ)) (hs : 1 ≤ s) (e : s - 1 = x) :
    padAtZeroShiftApp f s =
      liftPadAtZeroHom hs (hs.trans le_self_add) e
        ((padAtZeroScale_add hs).trans (congrArg (· + δ) e)) (f x) := by
  subst x
  rw [padAtZeroShiftApp, dite_eq_left hs]

private theorem padAtZeroShiftApp_natural {V W : ℝ≥0 ⥤ ModuleCat.{v} k} {δ s t : ℝ≥0}
    (f : ∀ x : ℝ≥0, V.obj x ⟶ W.obj (x + δ))
    (hf : ∀ {x y : ℝ≥0} (h : x ≤ y), V.map (homOfLE h) ≫ f y =
      f x ≫ W.map (homOfLE (add_le_add_left h δ))) (h : s ≤ t) :
    padAtZeroMap V h ≫ padAtZeroShiftApp f t =
      padAtZeroShiftApp f s ≫ padAtZeroMap W (add_le_add_left h δ) := by
  by_cases hs : 1 ≤ s
  · have ht := hs.trans h
    have hsδ : 1 ≤ s + δ := hs.trans le_self_add
    have hxy := tsub_le_tsub_right h (1 : ℝ≥0)
    rw [padAtZeroMap_eq_lift h hs rfl rfl hxy, padAtZeroShiftApp_eq_lift f ht rfl,
      padAtZeroShiftApp_eq_lift f hs rfl,
      padAtZeroMap_eq_lift _ hsδ (padAtZeroScale_add hs) (padAtZeroScale_add ht)
        (add_le_add_left hxy δ),
      liftPadAtZeroHom_comp, liftPadAtZeroHom_comp, hf hxy]
  · simp [padAtZeroMap, padAtZeroShiftApp, hs]

private theorem padAtZeroShiftApp_comp {V W : ℝ≥0 ⥤ ModuleCat.{v} k} {δ s : ℝ≥0}
    (f : ∀ x : ℝ≥0, V.obj x ⟶ W.obj (x + δ))
    (g : ∀ x : ℝ≥0, W.obj x ⟶ V.obj (x + δ))
    (hfg : ∀ x : ℝ≥0, f x ≫ g (x + δ) =
      V.map (homOfLE (le_self_add.trans le_self_add : x ≤ x + δ + δ))) :
    padAtZeroShiftApp f s ≫ padAtZeroShiftApp g (s + δ) =
      padAtZeroMap V (le_self_add.trans le_self_add : s ≤ s + δ + δ) := by
  by_cases hs : 1 ≤ s
  · have hsδ : 1 ≤ s + δ := hs.trans le_self_add
    let e₁ : s + δ - 1 = (s - 1) + δ := padAtZeroScale_add hs
    let e₂ : s + δ + δ - 1 = (s - 1) + δ + δ :=
      (padAtZeroScale_add hsδ).trans (congrArg (· + δ) e₁)
    rw [padAtZeroShiftApp_eq_lift f hs rfl, padAtZeroShiftApp_eq_lift g hsδ e₁,
      padAtZeroMap_eq_lift _ hs rfl e₂ (le_self_add.trans le_self_add), liftPadAtZeroHom_comp, hfg]
  · simp [padAtZeroShiftApp, padAtZeroMap, hs]

/-- A persistence interleaving extends across the initial zero padding with the same size. -/
@[no_expose] def persistencePadAtZeroInterleaving {V W : ℝ≥0 ⥤ ModuleCat.{v} k}
    {δ : ℝ≥0} (I : Interleaving V W (zero_le : 0 ≤ δ)) :
    Interleaving (persistencePadAtZero V) (persistencePadAtZero W) (zero_le : 0 ≤ δ) where
  φ := padAtZeroShiftApp I.φ
  ψ := padAtZeroShiftApp I.ψ
  naturality_φ h := padAtZeroShiftApp_natural I.φ I.naturality_φ h
  naturality_ψ h := padAtZeroShiftApp_natural I.ψ I.naturality_ψ h
  φ_ψ _ := padAtZeroShiftApp_comp I.φ I.ψ I.φ_ψ
  ψ_φ _ := padAtZeroShiftApp_comp I.ψ I.φ I.ψ_φ

end MetricReconstruction
