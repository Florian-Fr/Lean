module

public import MetricReconstruction.PersistenceBottleneck

public section

/-!
# Finite barcode matching with essential deaths

A common finite cutoff preserves an interleaving. It can be placed high enough
that any bar capped there must match another capped bar. Restoring those deaths
to infinity recovers a matching of the original barcodes.
-/

noncomputable section

open CategoryTheory PaperLib.CategoryTheory
open scoped NNReal ENNReal

namespace MetricReconstruction

variable {k : Type*} [Field k] {A B : Type}

/-- Cap the death of a bar at a finite scale strictly after its birth. -/
def PersistenceBar.capDeath (b : PersistenceBar) {L : ℝ≥0} (h : b.birth < L) : PersistenceBar :=
  ⟨b.birth, min b.death (L : ℝ≥0∞), lt_min b.birth_lt_death (ENNReal.coe_lt_coe.mpr h)⟩

private theorem capDeath_alive_iff (b : PersistenceBar) {L t : ℝ≥0} (h : b.birth < L) :
    (b.capDeath h).Alive t ↔ b.Alive t ∧ t < L := by
  simp [PersistenceBar.capDeath, PersistenceBar.Alive, lt_min_iff, and_assoc]

private def barModuleCapIsoAt (bars : A → PersistenceBar) {L : ℝ≥0}
    (h : ∀ a, (bars a).birth < L) {t : ℝ≥0} (ht : t < L) :
    (barModule k bars).obj t ≅ (barModule k (fun a => (bars a).capDeath (h a))).obj t :=
  (Finsupp.domLCongr (R := k) (M := k) (Equiv.subtypeEquivRight
    (fun a => ((capDeath_alive_iff (bars a) (h a)).trans (and_iff_left ht)).symm))).toModuleIso

@[reassoc]
private theorem barModuleCapIsoAt_hom_naturality (bars : A → PersistenceBar) {L : ℝ≥0}
    (h : ∀ a, (bars a).birth < L) {s t : ℝ≥0} (hst : s ≤ t) (ht : t < L) :
    (barModule k bars).map (homOfLE hst) ≫ (barModuleCapIsoAt bars h ht).hom =
      (barModuleCapIsoAt bars h (hst.trans_lt ht)).hom ≫
        (barModule k (fun a => (bars a).capDeath (h a))).map (homOfLE hst) := by
  let caps := fun a => (bars a).capDeath (h a)
  let e (r : ℝ≥0) (hr : r < L) : BarAliveIndex bars r ≃ BarAliveIndex caps r :=
    Equiv.subtypeEquivRight
      (fun a => ((capDeath_alive_iff (bars a) (h a)).trans (and_iff_left hr)).symm)
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro a z
  change Finsupp.domLCongr (R := k) (M := k) (e t ht)
      (barTransition k bars s t (Finsupp.single a z)) =
    barTransition k caps s t (Finsupp.domLCongr (R := k) (M := k)
      (e s (hst.trans_lt ht)) (Finsupp.single a z))
  rw [Finsupp.domLCongr_single, barTransition_single, barTransition_single]
  by_cases ha : (bars a.val).Alive t
  · have hc : (caps (e s (hst.trans_lt ht) a).val).Alive t :=
      (capDeath_alive_iff (bars a.val) (h a.val)).mpr ⟨ha, ht⟩
    rw [dite_eq_left ha, dite_eq_left hc, Finsupp.domLCongr_single]
    rfl
  · have hc : ¬ (caps (e s (hst.trans_lt ht) a).val).Alive t := fun h' =>
      ha ((capDeath_alive_iff (bars a.val) (h a.val)).mp h').1
    rw [dite_eq_right ha, dite_eq_right hc, map_zero]

@[reassoc]
private theorem barModuleCapIsoAt_inv_naturality (bars : A → PersistenceBar) {L : ℝ≥0}
    (h : ∀ a, (bars a).birth < L) {s t : ℝ≥0} (hst : s ≤ t) (ht : t < L) :
    (barModule k (fun a => (bars a).capDeath (h a))).map (homOfLE hst) ≫
        (barModuleCapIsoAt bars h ht).inv =
      (barModuleCapIsoAt bars h (hst.trans_lt ht)).inv ≫ (barModule k bars).map (homOfLE hst) := by
  apply (cancel_mono (barModuleCapIsoAt bars h ht).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    barModuleCapIsoAt_hom_naturality, Iso.inv_hom_id_assoc]

private theorem isZero_barModule_capDeath (bars : A → PersistenceBar) {L : ℝ≥0}
    (h : ∀ a, (bars a).birth < L) {t : ℝ≥0} (ht : L ≤ t) :
    Limits.IsZero ((barModule k (fun a => (bars a).capDeath (h a))).obj t) := by
  have : IsEmpty (BarAliveIndex (fun a => (bars a).capDeath (h a)) t) :=
    ⟨fun a => ht.not_gt ((capDeath_alive_iff (bars a.val) (h a.val)).mp a.property).2⟩
  exact ModuleCat.isZero_iff_subsingleton.mpr (by
    change Subsingleton (BarAliveIndex (fun a => (bars a).capDeath (h a)) t →₀ k)
    infer_instance)

open scoped Classical in
private def cappedShiftComponent {barsA : A → PersistenceBar} {barsB : B → PersistenceBar}
    {δ L : ℝ≥0} (hA : ∀ a, (barsA a).birth < L) (hB : ∀ b, (barsB b).birth < L)
    (φ : ∀ t, (barModule k barsA).obj t ⟶ (barModule k barsB).obj (t + δ)) (t : ℝ≥0) :
    (barModule k (fun a => (barsA a).capDeath (hA a))).obj t ⟶
      (barModule k (fun b => (barsB b).capDeath (hB b))).obj (t + δ) :=
  if ht : t + δ < L then
    (barModuleCapIsoAt barsA hA ((le_self_add : t ≤ t + δ).trans_lt ht)).inv ≫
      φ t ≫ (barModuleCapIsoAt barsB hB ht).hom
  else 0

private theorem cappedShiftComponent_naturality
    {barsA : A → PersistenceBar} {barsB : B → PersistenceBar} {δ L : ℝ≥0}
    (hA : ∀ a, (barsA a).birth < L) (hB : ∀ b, (barsB b).birth < L)
    (φ : ∀ t, (barModule k barsA).obj t ⟶ (barModule k barsB).obj (t + δ))
    (hn : ∀ {s t : ℝ≥0} (hst : s ≤ t),
      (barModule k barsA).map (homOfLE hst) ≫ φ t = φ s ≫
        (barModule k barsB).map (homOfLE (add_le_add_left hst δ)))
    {s t : ℝ≥0} (hst : s ≤ t) :
    (barModule k (fun a => (barsA a).capDeath (hA a))).map (homOfLE hst) ≫
        cappedShiftComponent hA hB φ t =
      cappedShiftComponent hA hB φ s ≫
        (barModule k (fun b => (barsB b).capDeath (hB b))).map
          (homOfLE (add_le_add_left hst δ)) := by
  by_cases ht : t + δ < L
  · have hs : s + δ < L := (add_le_add_left hst δ).trans_lt ht
    simp only [cappedShiftComponent, dite_eq_left hs, dite_eq_left ht, Category.assoc]
    rw [barModuleCapIsoAt_inv_naturality_assoc, ← Category.assoc _ (φ t), hn hst,
      Category.assoc, barModuleCapIsoAt_hom_naturality]
  · exact (isZero_barModule_capDeath barsB hB (le_of_not_gt ht)).eq_of_tgt _ _

private theorem cappedShiftComponent_comp
    {barsA : A → PersistenceBar} {barsB : B → PersistenceBar} {δ L : ℝ≥0}
    (hA : ∀ a, (barsA a).birth < L) (hB : ∀ b, (barsB b).birth < L)
    (φ : ∀ t, (barModule k barsA).obj t ⟶ (barModule k barsB).obj (t + δ))
    (ψ : ∀ t, (barModule k barsB).obj t ⟶ (barModule k barsA).obj (t + δ))
    (hcomp : ∀ t, φ t ≫ ψ (t + δ) = (barModule k barsA).map
      (homOfLE ((le_self_add : t ≤ t + δ).trans (le_self_add : t + δ ≤ t + δ + δ))))
    (t : ℝ≥0) :
    cappedShiftComponent hA hB φ t ≫ cappedShiftComponent hB hA ψ (t + δ) =
      (barModule k (fun a => (barsA a).capDeath (hA a))).map
        (homOfLE ((le_self_add : t ≤ t + δ).trans (le_self_add : t + δ ≤ t + δ + δ))) := by
  by_cases ht : t + δ + δ < L
  · have hs : t + δ < L := (le_self_add : t + δ ≤ t + δ + δ).trans_lt ht
    simp only [cappedShiftComponent, dite_eq_left hs, dite_eq_left ht, Category.assoc,
      Iso.hom_inv_id_assoc]
    rw [← Category.assoc _ (ψ (t + δ)), hcomp, barModuleCapIsoAt_hom_naturality, Iso.inv_hom_id_assoc]
  · exact (isZero_barModule_capDeath barsA hA (le_of_not_gt ht)).eq_of_tgt _ _

/-- Capping both interval sums at a common finite death scale preserves interleaving. -/
theorem nonempty_interleaving_barModule_capDeath
    {barsA : A → PersistenceBar} {barsB : B → PersistenceBar} {δ L : ℝ≥0}
    (I : Interleaving (barModule k barsA) (barModule k barsB) (zero_le : 0 ≤ δ))
    (hA : ∀ a, (barsA a).birth < L) (hB : ∀ b, (barsB b).birth < L) :
    Nonempty (Interleaving (barModule k (fun a => (barsA a).capDeath (hA a)))
      (barModule k (fun b => (barsB b).capDeath (hB b))) (zero_le : 0 ≤ δ)) :=
  ⟨{ φ := cappedShiftComponent hA hB I.φ
     ψ := cappedShiftComponent hB hA I.ψ
     naturality_φ := cappedShiftComponent_naturality hA hB I.φ I.naturality_φ
     naturality_ψ := cappedShiftComponent_naturality hB hA I.ψ I.naturality_ψ
     φ_ψ := cappedShiftComponent_comp hA hB I.φ I.ψ I.φ_ψ
     ψ_φ := cappedShiftComponent_comp hB hA I.ψ I.φ I.ψ_φ }⟩

private theorem capDeath_death_eq_of_death_add_lt {b : PersistenceBar} {δ L : ℝ≥0}
    (h : b.birth < L) (hL : b.death + (δ : ℝ≥0∞) < (L : ℝ≥0∞)) :
    (b.capDeath h).death = b.death :=
  min_eq_left ((le_self_add : b.death ≤ b.death + (δ : ℝ≥0∞)).trans hL.le)

private theorem capDeath_death_bound_forces_top {a b : PersistenceBar} {δ L : ℝ≥0}
    (ha : a.birth < L) (hb : b.birth < L) (htop : a.death = ⊤)
    (hL : b.death ≠ ⊤ → b.death + (δ : ℝ≥0∞) < (L : ℝ≥0∞))
    (hm : (a.capDeath ha).death ≤ (b.capDeath hb).death + (δ : ℝ≥0∞)) :
    b.death = ⊤ := by
  by_contra hne
  have he : (a.capDeath ha).death = (L : ℝ≥0∞) := by simp [PersistenceBar.capDeath, htop]
  rw [he, capDeath_death_eq_of_death_add_lt hb (hL hne)] at hm
  exact (hL hne).not_ge hm

private theorem capDeath_diagonal_bound {a : PersistenceBar} {δ L : ℝ≥0}
    (ha : a.birth < L) (hb : a.birth + (δ + δ) < L)
    (hL : a.death ≠ ⊤ → a.death + (δ : ℝ≥0∞) < (L : ℝ≥0∞))
    (hm : (a.capDeath ha).death ≤ ((a.birth + (δ + δ) : ℝ≥0) : ℝ≥0∞)) :
    a.death ≤ ((a.birth + (δ + δ) : ℝ≥0) : ℝ≥0∞) := by
  by_cases ht : a.death = ⊤
  · have he : (a.capDeath ha).death = (L : ℝ≥0∞) := by simp [PersistenceBar.capDeath, ht]
    rw [he] at hm
    exact ((ENNReal.coe_lt_coe.mpr hb).not_ge hm).elim
  · rwa [capDeath_death_eq_of_death_add_lt ha (hL ht)] at hm

private theorem exists_capDeath_cutoff [Finite A] (bars : A → PersistenceBar) (δ : ℝ≥0) :
    ∃ L : ℝ≥0, ∀ a, (bars a).birth + (δ + δ) < L ∧
      ((bars a).death ≠ ⊤ → (bars a).death + (δ : ℝ≥0∞) < (L : ℝ≥0∞)) := by
  classical
  let := Fintype.ofFinite A
  let bound (a : A) := max ((bars a).birth + (δ + δ)) ((bars a).death.toNNReal + δ)
  let M := Finset.univ.sup bound
  refine ⟨M + 1, fun a => ?_⟩
  have h : bound a < M + 1 :=
    (Finset.le_sup (f := bound) (Finset.mem_univ a)).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  refine ⟨(le_max_left _ _).trans_lt h, fun hd => ?_⟩
  rw [← ENNReal.coe_toNNReal hd, ← ENNReal.coe_add, ENNReal.coe_lt_coe]
  exact (le_max_right _ _).trans_lt h

/-- An interleaving between finite barcode modules gives a matching at its shift,
allowing essential intervals on both sides. -/
theorem nonempty_persistencePartialMatching_of_interleaving_with_essential
    [Finite A] [Finite B] (barsA : A → PersistenceBar) (barsB : B → PersistenceBar) {δ : ℝ≥0}
    (I : Interleaving (barModule k barsA) (barModule k barsB) (zero_le : 0 ≤ δ)) :
    Nonempty (PersistencePartialMatching barsA barsB δ) := by
  obtain ⟨L₀, h₀⟩ := exists_capDeath_cutoff barsA δ
  obtain ⟨L₁, h₁⟩ := exists_capDeath_cutoff barsB δ
  let L := max L₀ L₁
  have hbA (a : A) : (barsA a).birth + (δ + δ) < L :=
    (h₀ a).1.trans_le (le_max_left _ _)
  have hbB (b : B) : (barsB b).birth + (δ + δ) < L :=
    (h₁ b).1.trans_le (le_max_right _ _)
  have hdA (a : A) (ha : (barsA a).death ≠ ⊤) :
      (barsA a).death + (δ : ℝ≥0∞) < (L : ℝ≥0∞) :=
    ((h₀ a).2 ha).trans_le (ENNReal.coe_le_coe.mpr (le_max_left _ _))
  have hdB (b : B) (hb : (barsB b).death ≠ ⊤) :
      (barsB b).death + (δ : ℝ≥0∞) < (L : ℝ≥0∞) :=
    ((h₁ b).2 hb).trans_le (ENNReal.coe_le_coe.mpr (le_max_right _ _))
  let hA (a : A) : (barsA a).birth < L := le_self_add.trans_lt (hbA a)
  let hB (b : B) : (barsB b).birth < L := le_self_add.trans_lt (hbB b)
  let capsA (a : A) := (barsA a).capDeath (hA a)
  let capsB (b : B) := (barsB b).capDeath (hB b)
  obtain ⟨J⟩ := nonempty_interleaving_barModule_capDeath I hA hB
  obtain ⟨m⟩ := nonempty_persistencePartialMatching_of_interleaving capsA capsB J
    (fun a => ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
    (fun b => ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
  refine ⟨{
    pairs := m.pairs
    leftUnique := m.leftUnique
    rightUnique := m.rightUnique
    birthBounds := m.birthBounds
    deathBounds := ?_
    leftDiagonal := fun a ha => capDeath_diagonal_bound (hA a) (hbA a) (hdA a) (m.leftDiagonal a ha)
    rightDiagonal := fun b hb => capDeath_diagonal_bound (hB b) (hbB b) (hdB b) (m.rightDiagonal b hb)
  }⟩
  intro a b hab
  have hm := m.deathBounds hab
  have htop : (barsA a).death = ⊤ ↔ (barsB b).death = ⊤ :=
    ⟨fun ha => capDeath_death_bound_forces_top (hA a) (hB b) ha (hdB b) hm.1,
      fun hb => capDeath_death_bound_forces_top (hB b) (hA a) hb (hdA a) hm.2⟩
  by_cases ha : (barsA a).death = ⊤
  · simp [ha, htop.mp ha]
  · have hb : (barsB b).death ≠ ⊤ := mt htop.mpr ha
    change (capsA a).death ≤ (capsB b).death + (δ : ℝ≥0∞) ∧
      (capsB b).death ≤ (capsA a).death + (δ : ℝ≥0∞) at hm
    simpa only [capsA, capsB, capDeath_death_eq_of_death_add_lt (hA a) (hdA a ha),
      capDeath_death_eq_of_death_add_lt (hB b) (hdB b hb)] using hm

/-- For finite barcodes, including their essential bars, the bottleneck distance is
bounded by the interleaving distance. -/
theorem persistenceBottleneckDistance_le_interleavingDist_with_essential
    [Finite A] [Finite B] (barsA : A → PersistenceBar) (barsB : B → PersistenceBar)
    (k : Type*) [Field k] :
    persistenceBottleneckDistance barsA barsB ≤
      interleavingDist (AddMonoidHom.id NNReal) monotone_id (barModule k barsA) (barModule k barsB) := by
  rw [interleavingDist_def]
  apply le_sInf
  rintro _ ⟨δ, ⟨I⟩, rfl⟩
  exact persistenceBottleneckDistance_le_of_matching
    (nonempty_persistencePartialMatching_of_interleaving_with_essential barsA barsB I).some

end MetricReconstruction
