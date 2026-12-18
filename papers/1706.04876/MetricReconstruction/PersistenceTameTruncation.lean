module

public import MetricReconstruction.PersistenceTameFiniteDiagram

@[expose] public section

/-!
# Upper truncation of q-tame persistence modules

Truncating at a common scale respects interleavings. Diagram labels whose death
lies strictly below the cutoff are identified by unchanged rectangle counts.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory
open scoped NNReal ENNReal ZeroObject

namespace MetricReconstruction

universe u v

variable {k : Type u} [Field k]

private def truncateAtObj (V : ℝ≥0 ⥤ ModuleCat.{v} k) (T s : ℝ≥0) : ModuleCat.{v} k :=
  if s < T then V.obj s else 0

private theorem truncateAtObj_of_lt (V : ℝ≥0 ⥤ ModuleCat.{v} k) {T s : ℝ≥0} (h : s < T) :
    truncateAtObj V T s = V.obj s := ite_eq_left h

private theorem truncateAtObj_of_le (V : ℝ≥0 ⥤ ModuleCat.{v} k) {T s : ℝ≥0} (h : T ≤ s) :
    truncateAtObj V T s = 0 := ite_eq_right h.not_gt

private def liftTruncateAtHom {V W : ℝ≥0 ⥤ ModuleCat.{v} k} {T s t : ℝ≥0}
    (hs : s < T) (ht : t < T) (f : V.obj s ⟶ W.obj t) :
    truncateAtObj V T s ⟶ truncateAtObj W T t :=
  eqToHom (truncateAtObj_of_lt V hs) ≫ f ≫ eqToHom (truncateAtObj_of_lt W ht).symm

private theorem liftTruncateAtHom_comp {V W U : ℝ≥0 ⥤ ModuleCat.{v} k} {T s t w : ℝ≥0}
    (hs : s < T) (ht : t < T) (hw : w < T) (f : V.obj s ⟶ W.obj t) (g : W.obj t ⟶ U.obj w) :
    liftTruncateAtHom hs ht f ≫ liftTruncateAtHom ht hw g =
      liftTruncateAtHom hs hw (f ≫ g) := by
  simp only [liftTruncateAtHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private def truncateAtMap (V : ℝ≥0 ⥤ ModuleCat.{v} k) (T : ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) :
    truncateAtObj V T s ⟶ truncateAtObj V T t :=
  if ht : t < T then liftTruncateAtHom (hst.trans_lt ht) ht (V.map (homOfLE hst)) else 0

/-- Retain a persistence module strictly below the cutoff and make it zero at
and above the cutoff. -/
@[no_expose] def persistenceTruncateAt (V : ℝ≥0 ⥤ ModuleCat.{v} k) (T : ℝ≥0) :
    ℝ≥0 ⥤ ModuleCat.{v} k where
  obj := truncateAtObj V T
  map f := truncateAtMap V T (leOfHom f)
  map_id s := by
    by_cases hs : s < T
    · simp [truncateAtMap, liftTruncateAtHom, hs]
    · have hz : IsZero (truncateAtObj V T s) := by
        rw [truncateAtObj_of_le V (le_of_not_gt hs)]
        exact isZero_zero _
      exact hz.eq_of_tgt _ _
  map_comp f g := by
    rename_i s t w
    by_cases hw : w < T
    · have ht := (leOfHom g).trans_lt hw
      simp only [truncateAtMap, dite_eq_left ht, dite_eq_left hw, liftTruncateAtHom_comp,
        ← V.map_comp]
      rfl
    · simp [truncateAtMap, hw]

/-- The truncated module vanishes at and above the cutoff. -/
theorem isZero_persistenceTruncateAt_obj (V : ℝ≥0 ⥤ ModuleCat.{v} k) {T t : ℝ≥0} (h : T ≤ t) :
    IsZero ((persistenceTruncateAt V T).obj t) := by
  change IsZero (truncateAtObj V T t)
  rw [truncateAtObj_of_le V h]
  exact isZero_zero _

private theorem linMap_rank_eqToHom {A B C D : ModuleCat.{v} k} (e : A = B) (e' : C = D)
    (f : B ⟶ C) :
    Module.finrank k (eqToHom e ≫ f ≫ eqToHom e').hom.range =
      Module.finrank k f.hom.range := by
  subst A D
  have he : eqToHom (rfl : B = B) ≫ f ≫ eqToHom (rfl : C = C) = f := by
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg (fun g : B ⟶ C => Module.finrank k g.hom.range) he

/-- Truncation preserves the rank of a map whose target lies below the cutoff. -/
theorem persistenceRank_truncateAt_of_lt (V : ℝ≥0 ⥤ ModuleCat.{v} k) {T s t : ℝ≥0}
    (hst : s ≤ t) (ht : t < T) :
    persistenceRank (persistenceTruncateAt V T) hst = persistenceRank V hst := by
  unfold persistenceRank
  change Module.finrank k (truncateAtMap V T hst).hom.range = _
  rw [truncateAtMap, dite_eq_left ht, liftTruncateAtHom, linMap_rank_eqToHom]

private theorem finite_range_eqToHom {A B C D : ModuleCat.{v} k} (e : A = B) (e' : C = D)
    (f : B ⟶ C) (hf : Module.Finite k f.hom.range) :
    Module.Finite k (eqToHom e ≫ f ≫ eqToHom e').hom.range := by
  subst A D
  have he : eqToHom (rfl : B = B) ≫ f ≫ eqToHom (rfl : C = C) = f := by
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact he.symm ▸ hf

/-- Upper truncation preserves q-tameness. -/
theorem IsQTamePersistenceModule.truncateAt {V : ℝ≥0 ⥤ ModuleCat.{v} k}
    (hV : IsQTamePersistenceModule V) (T : ℝ≥0) :
    IsQTamePersistenceModule (persistenceTruncateAt V T) := by
  intro s t hst
  change Module.Finite k (truncateAtMap V T hst.le).hom.range
  by_cases ht : t < T
  · rw [truncateAtMap, dite_eq_left ht, liftTruncateAtHom]
    exact finite_range_eqToHom _ _ _ (hV hst)
  · rw [truncateAtMap, dite_eq_right ht, ModuleCat.hom_zero, LinearMap.range_zero]
    infer_instance

private def truncateAtShiftApp {V W : ℝ≥0 ⥤ ModuleCat.{v} k} {δ : ℝ≥0}
    (f : ∀ x : ℝ≥0, V.obj x ⟶ W.obj (x + δ)) (T s : ℝ≥0) :
    truncateAtObj V T s ⟶ truncateAtObj W T (s + δ) :=
  if hs : s + δ < T then liftTruncateAtHom (le_self_add.trans_lt hs) hs (f s) else 0

private theorem truncateAtShiftApp_natural {V W : ℝ≥0 ⥤ ModuleCat.{v} k} {δ s t : ℝ≥0}
    (f : ∀ x : ℝ≥0, V.obj x ⟶ W.obj (x + δ))
    (hf : ∀ {x y : ℝ≥0} (h : x ≤ y), V.map (homOfLE h) ≫ f y =
      f x ≫ W.map (homOfLE (add_le_add_left h δ))) (T : ℝ≥0) (h : s ≤ t) :
    truncateAtMap V T h ≫ truncateAtShiftApp f T t =
      truncateAtShiftApp f T s ≫ truncateAtMap W T (add_le_add_left h δ) := by
  by_cases ht : t + δ < T
  · have hs := (add_le_add_left h δ).trans_lt ht
    have ht' : t < T := le_self_add.trans_lt ht
    simp only [truncateAtMap, truncateAtShiftApp, dite_eq_left ht, dite_eq_left hs,
      dite_eq_left ht', liftTruncateAtHom_comp, hf h]
  · simp [truncateAtMap, truncateAtShiftApp, ht]

private theorem truncateAtShiftApp_comp {V W : ℝ≥0 ⥤ ModuleCat.{v} k} {δ s : ℝ≥0}
    (f : ∀ x : ℝ≥0, V.obj x ⟶ W.obj (x + δ))
    (g : ∀ x : ℝ≥0, W.obj x ⟶ V.obj (x + δ))
    (hfg : ∀ x : ℝ≥0, f x ≫ g (x + δ) =
      V.map (homOfLE (le_self_add.trans le_self_add : x ≤ x + δ + δ))) (T : ℝ≥0) :
    truncateAtShiftApp f T s ≫ truncateAtShiftApp g T (s + δ) =
      truncateAtMap V T (le_self_add.trans le_self_add : s ≤ s + δ + δ) := by
  by_cases ht : s + δ + δ < T
  · have hs : s + δ < T := le_self_add.trans_lt ht
    simp only [truncateAtShiftApp, truncateAtMap, dite_eq_left ht, dite_eq_left hs,
      liftTruncateAtHom_comp, hfg]
  · simp [truncateAtMap, truncateAtShiftApp, ht]

/-- Applying the same upper cutoff to both modules preserves an interleaving
at its original size. -/
@[no_expose] def persistenceTruncateAtInterleaving {V W : ℝ≥0 ⥤ ModuleCat.{v} k}
    {δ : ℝ≥0} (I : Interleaving V W (zero_le : 0 ≤ δ)) (T : ℝ≥0) :
    Interleaving (persistenceTruncateAt V T) (persistenceTruncateAt W T) (zero_le : 0 ≤ δ) where
  φ := truncateAtShiftApp I.φ T
  ψ := truncateAtShiftApp I.ψ T
  naturality_φ h := truncateAtShiftApp_natural I.φ I.naturality_φ T h
  naturality_ψ h := truncateAtShiftApp_natural I.ψ I.naturality_ψ T h
  φ_ψ _ := truncateAtShiftApp_comp I.φ I.ψ I.φ_ψ T
  ψ_φ _ := truncateAtShiftApp_comp I.ψ I.φ I.ψ_φ T


private theorem persistenceRank_padAtZero_truncateAt_of_lt (V : ℝ≥0 ⥤ ModuleCat.{v} k)
    {T s t : ℝ≥0} (hst : s ≤ t) (ht : t < T + 1) :
    persistenceRank (persistencePadAtZero (persistenceTruncateAt V T)) hst =
      persistenceRank (persistencePadAtZero V) hst := by
  by_cases hs : 1 ≤ s
  · have ht' : t - 1 < T := by
      have hh : (t - 1) + 1 < T + 1 := by rwa [tsub_add_cancel_of_le (hs.trans hst)]
      exact lt_of_add_lt_add_right hh
    rw [persistenceRank_padAtZero_of_le _ hst hs, persistenceRank_padAtZero_of_le _ hst hs,
      persistenceRank_truncateAt_of_lt V _ ht']
  · rw [persistenceRank_padAtZero_of_lt _ hst (lt_of_not_ge hs),
      persistenceRank_padAtZero_of_lt _ hst (lt_of_not_ge hs)]

private theorem count_padAtZero_truncateAt_of_lt (V : ℝ≥0 ⥤ ModuleCat.{v} k)
    {T : ℝ≥0} (R : PersistenceDiagramRectangle) (hR : R.top < T + 1) :
    R.count (persistencePadAtZero (persistenceTruncateAt V T)) =
      R.count (persistencePadAtZero V) := by
  unfold PersistenceDiagramRectangle.count persistenceRectangleCount
  rw [persistenceRank_padAtZero_truncateAt_of_lt V R.right_lt_bottom.le
      (R.bottom_le_top.trans_lt hR),
    persistenceRank_padAtZero_truncateAt_of_lt V
      ((R.left_le_right.trans R.right_lt_bottom.le).trans R.bottom_le_top) hR,
    persistenceRank_padAtZero_truncateAt_of_lt V (R.left_le_right.trans R.right_lt_bottom.le)
      (R.bottom_le_top.trans_lt hR),
    persistenceRank_padAtZero_truncateAt_of_lt V (R.right_lt_bottom.le.trans R.bottom_le_top) hR]

private theorem persistencePointMultiplicity_padAtZero_truncateAt_of_lt
    {V : ℝ≥0 ⥤ ModuleCat.{v} k} (hV : IsQTamePersistenceModule V)
    {T : ℝ≥0} {p : ℝ≥0 × ℝ≥0} (hp : p.2 < T + 1) :
    persistencePointMultiplicity (persistencePadAtZero (persistenceTruncateAt V T)) p =
      persistencePointMultiplicity (persistencePadAtZero V) p := by
  let U := persistencePadAtZero V
  let W := persistencePadAtZero (persistenceTruncateAt V T)
  by_cases h : 0 < p.1 ∧ p.1 < p.2
  · obtain ⟨b, hb, hb'⟩ := exists_between h.2
    obtain ⟨c, hc, hc'⟩ := exists_between hb'
    obtain ⟨d, hd, hd'⟩ := exists_between hp
    let R : PersistenceDiagramRectangle :=
      ⟨0, b, c, d, zero_le, hc, hc'.le.trans hd.le⟩
    have hR : R.Contains p := ⟨h.1, hb, hc', hd⟩
    apply le_antisymm
    · obtain ⟨S, hS, he, _, _, _, ht⟩ :=
        exists_nested_count_eq_persistencePointMultiplicity U hV.padAtZero hR
      have hn := persistencePointMultiplicity_le_count W hS
      change persistencePointMultiplicity W p ≤ S.count
        (persistencePadAtZero (persistenceTruncateAt V T)) at hn
      rwa [count_padAtZero_truncateAt_of_lt V S (ht.trans_lt hd'), he] at hn
    · obtain ⟨S, hS, he, _, _, _, ht⟩ :=
        exists_nested_count_eq_persistencePointMultiplicity W (hV.truncateAt T).padAtZero hR
      have hn := persistencePointMultiplicity_le_count U hS
      change persistencePointMultiplicity U p ≤ S.count (persistencePadAtZero V) at hn
      rwa [← count_padAtZero_truncateAt_of_lt V S (ht.trans_lt hd'), he] at hn
  · have hz (Z : ℝ≥0 ⥤ ModuleCat.{v} k) : persistencePointMultiplicity Z p = 0 :=
      Nat.eq_zero_of_not_pos fun hpos => h (persistencePointMultiplicity_pos_imp Z hpos)
    rw [hz, hz]

/-- The finite-death multiplicity strictly below the truncation cutoff is preserved. -/
theorem persistenceFinitePointMultiplicity_truncateAt_of_lt {V : ℝ≥0 ⥤ ModuleCat.{v} k}
    (hV : IsQTamePersistenceModule V) {T : ℝ≥0} {p : ℝ≥0 × ℝ≥0} (hp : p.2 < T) :
    persistenceFinitePointMultiplicity (persistenceTruncateAt V T) p =
      persistenceFinitePointMultiplicity V p :=
  persistencePointMultiplicity_padAtZero_truncateAt_of_lt hV (add_lt_add_left hp 1)

private theorem shifted_death_lt {V : ℝ≥0 ⥤ ModuleCat.{v} k} {T : ℝ≥0}
    {j : PersistenceFiniteDiagramLabel V} (hj : (persistenceFiniteDiagramBar V j).death < (T : ℝ≥0∞)) :
    j.1.val.2 < T + 1 := by
  rw [← (persistenceFiniteDiagramPoint_add_one V j).2]
  rw [persistenceFiniteDiagramBar_death, ENNReal.coe_lt_coe] at hj
  exact add_lt_add_left hj 1

private def truncateAtLabelForward (V : ℝ≥0 ⥤ ModuleCat.{v} k) (hV : IsQTamePersistenceModule V)
    (T : ℝ≥0) (j : {j : PersistenceFiniteDiagramLabel V //
      (persistenceFiniteDiagramBar V j).death < (T : ℝ≥0∞)}) :
    {l : PersistenceFiniteDiagramLabel (persistenceTruncateAt V T) //
      (persistenceFiniteDiagramBar (persistenceTruncateAt V T) l).death < (T : ℝ≥0∞)} := by
  let e := persistencePointMultiplicity_padAtZero_truncateAt_of_lt hV (shifted_death_lt j.2)
  have he := j.1.1.property
  let l : PersistenceFiniteDiagramLabel (persistenceTruncateAt V T) :=
    ⟨⟨j.1.1.val, e.symm ▸ he⟩, Fin.cast e.symm j.1.2⟩
  exact ⟨l, by simpa only [persistenceFiniteDiagramBar_death, persistenceFiniteDiagramPoint, l]
    using j.2⟩

private def truncateAtLabelBackward (V : ℝ≥0 ⥤ ModuleCat.{v} k) (hV : IsQTamePersistenceModule V)
    (T : ℝ≥0) (l : {l : PersistenceFiniteDiagramLabel (persistenceTruncateAt V T) //
      (persistenceFiniteDiagramBar (persistenceTruncateAt V T) l).death < (T : ℝ≥0∞)}) :
    {j : PersistenceFiniteDiagramLabel V //
      (persistenceFiniteDiagramBar V j).death < (T : ℝ≥0∞)} := by
  let e := persistencePointMultiplicity_padAtZero_truncateAt_of_lt hV (shifted_death_lt l.2)
  have he := l.1.1.property
  let j : PersistenceFiniteDiagramLabel V :=
    ⟨⟨l.1.1.val, e ▸ he⟩, Fin.cast e l.1.2⟩
  exact ⟨j, by simpa only [persistenceFiniteDiagramBar_death, persistenceFiniteDiagramPoint, j]
    using l.2⟩

/-- The labels strictly below the cutoff correspond bijectively, with the same
birth, death and multiplicity index. -/
@[no_expose] def persistenceFiniteDiagramLabelTruncateAtEquiv
    (V : ℝ≥0 ⥤ ModuleCat.{v} k) (hV : IsQTamePersistenceModule V) (T : ℝ≥0) :
    {j : PersistenceFiniteDiagramLabel V //
      (persistenceFiniteDiagramBar V j).death < (T : ℝ≥0∞)} ≃
    {l : PersistenceFiniteDiagramLabel (persistenceTruncateAt V T) //
      (persistenceFiniteDiagramBar (persistenceTruncateAt V T) l).death < (T : ℝ≥0∞)} where
  toFun := truncateAtLabelForward V hV T
  invFun := truncateAtLabelBackward V hV T
  left_inv j := by
    apply Subtype.ext
    exact Sigma.ext rfl (Fin.heq_ext_iff rfl |>.mpr rfl)
  right_inv l := by
    apply Subtype.ext
    exact Sigma.ext rfl (Fin.heq_ext_iff rfl |>.mpr rfl)

/-- The label correspondence below the cutoff preserves both bar endpoints. -/
theorem persistenceFiniteDiagramLabelTruncateAtEquiv_bar
    (V : ℝ≥0 ⥤ ModuleCat.{v} k) (hV : IsQTamePersistenceModule V) (T : ℝ≥0)
    (j : {j : PersistenceFiniteDiagramLabel V //
      (persistenceFiniteDiagramBar V j).death < (T : ℝ≥0∞)}) :
    persistenceFiniteDiagramBar (persistenceTruncateAt V T)
      ((persistenceFiniteDiagramLabelTruncateAtEquiv V hV T) j).val =
      persistenceFiniteDiagramBar V j.val := by
  have h (a b : PersistenceBar) (hb : a.birth = b.birth) (hd : a.death = b.death) : a = b := by
    cases a
    cases b
    congr
  apply h
  · simp only [persistenceFiniteDiagramBar_birth]
    rfl
  · simp only [persistenceFiniteDiagramBar_death]
    rfl


/-- The inverse label correspondence below the cutoff also preserves the bar. -/
theorem persistenceFiniteDiagramLabelTruncateAtEquiv_symm_bar
    (V : ℝ≥0 ⥤ ModuleCat.{v} k) (hV : IsQTamePersistenceModule V) (T : ℝ≥0)
    (j : {j : PersistenceFiniteDiagramLabel (persistenceTruncateAt V T) //
      (persistenceFiniteDiagramBar (persistenceTruncateAt V T) j).death < (T : ℝ≥0∞)}) :
    persistenceFiniteDiagramBar V ((persistenceFiniteDiagramLabelTruncateAtEquiv V hV T).symm j).val =
      persistenceFiniteDiagramBar (persistenceTruncateAt V T) j.val := by
  simpa only [Equiv.apply_symm_apply] using
    (persistenceFiniteDiagramLabelTruncateAtEquiv_bar V hV T
      ((persistenceFiniteDiagramLabelTruncateAtEquiv V hV T).symm j)).symm

end MetricReconstruction
