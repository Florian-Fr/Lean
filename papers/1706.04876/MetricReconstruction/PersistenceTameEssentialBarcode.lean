module

public import MetricReconstruction.PersistenceDecoratedBarcode
public import MetricReconstruction.PersistenceTameEssentialDecorations

@[expose] public section

/-!
# Essential endpoint recovery for decorated interval sums

In an interval sum, the essential rank at a source counts the essential intervals
born by that source. Q-tameness lets the target pass all finite deaths seen from
the source. The left and right limits of the essential rank recover the strict
and inclusive birth prefixes, so the decorated multiplicities recover the two
kinds of essential births at each scale.
-/

noncomputable section

open CategoryTheory
open scoped NNReal ENNReal Classical

namespace MetricReconstruction

variable {k : Type*} [Field k] {ι : Type*}

/-- The rank-level essential bar as a decorated interval. An infinite death is
left open. -/
def persistenceDecoratedEssentialBar (V : ℝ≥0 ⥤ ModuleCat k)
    (j : PersistenceEssentialLabel V) : DecoratedPersistenceBar where
  toPersistenceBar := persistenceEssentialBar V j
  birthClosed := decide (persistenceEssentialBirthSide V j = .before)
  deathClosed := false

@[simp] theorem persistenceDecoratedEssentialBar_birthSide (V : ℝ≥0 ⥤ ModuleCat k)
    (j : PersistenceEssentialLabel V) :
    (persistenceDecoratedEssentialBar V j).birthSide = persistenceEssentialBirthSide V j := by
  cases h : persistenceEssentialBirthSide V j <;>
    simp [persistenceDecoratedEssentialBar, DecoratedPersistenceBar.birthSide, h]

theorem persistenceDecoratedEssentialBar_alive_iff (V : ℝ≥0 ⥤ ModuleCat k)
    (j : PersistenceEssentialLabel V) (s : ℝ≥0) :
    (persistenceDecoratedEssentialBar V j).Alive s ↔ persistenceEssentialAlive V j s := by
  simp [persistenceDecoratedEssentialBar, persistenceEssentialBar, DecoratedPersistenceBar.Alive,
    DecoratedPersistenceBar.BornBy, DecoratedPersistenceBar.DiesAfter, persistenceEssentialAlive,
    ENNReal.coe_lt_top]

/-- The interval sum of the decorated essential diagram has structure-map rank
equal to the essential rank at the source scale. -/
theorem persistenceRank_decoratedEssentialBarModule (V : ℝ≥0 ⥤ ModuleCat k)
    (hV : IsQTamePersistenceModule V) {s t : ℝ≥0} (hst : s ≤ t) :
    persistenceRank (decoratedBarModule k (persistenceDecoratedEssentialBar V)) hst =
      persistenceEssentialRank V s := by
  rw [persistenceRank_decoratedBarModule]
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun j => ?_)).trans
    (card_persistenceEssentialLabels_alive V hV s)
  simp [persistenceDecoratedEssentialBar, persistenceEssentialBar, DecoratedPersistenceBar.BornBy,
    DecoratedPersistenceBar.DiesAfter, persistenceEssentialAlive, ENNReal.coe_lt_top]

section Recovery

variable (k : Type*) [Field k] (bars : ι → DecoratedPersistenceBar)

private def essentialBornBy (s : ℝ≥0) : Set ι :=
  {i | (bars i).death = ⊤ ∧ (bars i).BornBy s}

private def essentialBirthLT (s : ℝ≥0) : Set ι :=
  {i | (bars i).death = ⊤ ∧ (bars i).birth < s}

private def essentialBirthLE (s : ℝ≥0) : Set ι :=
  {i | (bars i).death = ⊤ ∧ (bars i).birth ≤ s}

private theorem finite_essentialBirthLE (hV : IsQTamePersistenceModule (decoratedBarModule k bars))
    (s : ℝ≥0) : (essentialBirthLE bars s).Finite := by
  have hst : s < s + 1 := lt_add_of_pos_right _ zero_lt_one
  have htt : s + 1 < s + 1 + 1 := lt_add_of_pos_right _ zero_lt_one
  let C := {i | (bars i).BornBy (s + 1) ∧ (bars i).DiesAfter (s + 1 + 1)}
  have hfin : Finite C := (isQTame_decoratedBarModule_iff k bars).mp hV _ _ htt
  exact (Set.finite_coe_iff.mp hfin).subset fun _ ⟨hd, hb⟩ =>
    ⟨Or.inl (hb.trans_lt hst), Or.inl (hd ▸ ENNReal.coe_lt_top)⟩

/-- The essential rank of a q-tame decorated interval sum counts the essential
labels already born at the source scale. -/
theorem persistenceEssentialRank_decoratedBarModule
    (hV : IsQTamePersistenceModule (decoratedBarModule k bars)) (s : ℝ≥0) :
    persistenceEssentialRank (decoratedBarModule k bars) s =
      Nat.card {i : ι // (bars i).death = ⊤ ∧ (bars i).BornBy s} := by
  obtain ⟨t, hst, ht⟩ := hV.exists_persistenceRank_eq_essentialRank s
  let I := {i : ι // (bars i).BornBy s ∧ (bars i).DiesAfter t}
  have : Finite I := (isQTame_decoratedBarModule_iff k bars).mp hV s t hst
  let := Fintype.ofFinite I
  let D := Finset.univ.sup fun i : I => (bars i.val).death.toNNReal
  let u := max t (D + 1)
  have htu : t ≤ u := le_max_left _ _
  rw [← ht u htu, persistenceRank_decoratedBarModule k bars]
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun i => ?_
  constructor
  · rintro ⟨hb, hu⟩
    refine ⟨?_, hb⟩
    by_contra hd
    let i' : I := ⟨i, hb, hu.anti htu⟩
    have hD : (bars i).death.toNNReal ≤ D :=
      Finset.le_sup (f := fun j : I => (bars j.val).death.toNNReal) (Finset.mem_univ i')
    have hdu : (bars i).death.toNNReal < u :=
      (hD.trans_lt (lt_add_of_pos_right _ zero_lt_one)).trans_le (le_max_right _ _)
    apply (ENNReal.coe_lt_coe.mpr hdu).not_ge
    rw [ENNReal.coe_toNNReal hd]
    exact hu.le_death
  · rintro ⟨hd, hb⟩
    exact ⟨hb, Or.inl (hd ▸ ENNReal.coe_lt_top)⟩

private theorem essentialRank_eq_essentialBornBy_ncard
    (hV : IsQTamePersistenceModule (decoratedBarModule k bars)) (s : ℝ≥0) :
    persistenceEssentialRank (decoratedBarModule k bars) s = (essentialBornBy bars s).ncard :=
  (persistenceEssentialRank_decoratedBarModule k bars hV s).trans
    (Nat.card_coe_set_eq (essentialBornBy bars s))

private theorem essentialBirthLeftRank_decoratedBarModule
    (hV : IsQTamePersistenceModule (decoratedBarModule k bars)) (s : ℝ≥0) :
    persistenceEssentialBirthLeftRank (decoratedBarModule k bars) s = (essentialBirthLT bars s).ncard := by
  by_cases hs : s = 0
  · subst s
    simp [essentialBirthLT]
  let V := decoratedBarModule k bars
  let S := essentialBirthLT bars s
  have hS : S.Finite := (finite_essentialBirthLE k bars hV s).subset fun _ h => ⟨h.1, h.2.le⟩
  let b := hS.toFinset.sup fun i => (bars i).birth
  have hbs : b < s := (Finset.sup_lt_iff (pos_iff_ne_zero.mpr hs)).mpr fun i hi =>
    (hS.mem_toFinset.mp hi).2
  obtain ⟨r, hbr, hrs⟩ := exists_between hbs
  have he : essentialBornBy bars r = S := by
    ext i
    exact ⟨fun h => ⟨h.1, h.2.birth_le.trans_lt hrs⟩, fun h =>
      ⟨h.1, Or.inl ((Finset.le_sup (f := fun i => (bars i).birth)
        (hS.mem_toFinset.mpr h)).trans_lt hbr)⟩⟩
  have hbound : S.ncard ∈ upperBounds
      (insert 0 {n | ∃ t : ℝ≥0, t < s ∧ persistenceEssentialRank V t = n}) := by
    rintro n (hn | ⟨t, hts, rfl⟩)
    · exact hn.symm ▸ Nat.zero_le _
    · rw [essentialRank_eq_essentialBornBy_ncard k bars hV]
      exact Set.ncard_le_ncard (fun _ h => ⟨h.1, h.2.birth_le.trans_lt hts⟩) hS
  refine le_antisymm (csSup_le (Set.insert_nonempty _ _) hbound) ?_
  apply le_csSup ⟨S.ncard, hbound⟩
  refine Set.mem_insert_of_mem _ ⟨r, hrs, ?_⟩
  rw [essentialRank_eq_essentialBornBy_ncard k bars hV, he]

private theorem essentialBirthRightRank_decoratedBarModule
    (hV : IsQTamePersistenceModule (decoratedBarModule k bars)) (s : ℝ≥0) :
    persistenceEssentialBirthRightRank (decoratedBarModule k bars) s = (essentialBirthLE bars s).ncard := by
  let V := decoratedBarModule k bars
  let F := {i | (bars i).death = ⊤ ∧ s < (bars i).birth ∧ (bars i).birth ≤ s + 1}
  have hF : F.Finite := (finite_essentialBirthLE k bars hV (s + 1)).subset fun _ h => ⟨h.1, h.2.2⟩
  let T := insert (s + 1) (hF.toFinset.image fun i => (bars i).birth)
  let hT : T.Nonempty := ⟨s + 1, Finset.mem_insert_self _ _⟩
  let b := T.min' hT
  have hsb : s < b := by
    change s < T.min' hT
    rcases Finset.mem_insert.mp (T.min'_mem hT) with he | hmem
    · exact he ▸ lt_add_of_pos_right s zero_lt_one
    · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hmem
      exact he ▸ (hF.mem_toFinset.mp hi).2.1
  obtain ⟨r, hsr, hrb⟩ := exists_between hsb
  have hr₁ : r < s + 1 := hrb.trans_le (T.min'_le _ (Finset.mem_insert_self _ _))
  have hEq : essentialBornBy bars r = essentialBirthLE bars s := by
    ext i
    refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, Or.inl (h.2.trans_lt hsr)⟩⟩
    by_contra! hi
    have hb := T.min'_le (bars i).birth (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, hF.mem_toFinset.mpr ⟨h.1, hi, h.2.birth_le.trans hr₁.le⟩, rfl⟩))
    exact hrb.not_ge (hb.trans h.2.birth_le)
  apply le_antisymm
  · exact (persistenceEssentialBirthRightRank_le V hsr).trans_eq
      ((essentialRank_eq_essentialBornBy_ncard k bars hV r).trans (congrArg Set.ncard hEq))
  · have hne : {n | ∃ t : ℝ≥0, s < t ∧ persistenceEssentialRank V t = n}.Nonempty :=
      ⟨_, r, hsr, rfl⟩
    obtain ⟨t, hst, ht⟩ := Nat.sInf_mem hne
    change persistenceEssentialRank V t = persistenceEssentialBirthRightRank V s at ht
    rw [← ht, essentialRank_eq_essentialBornBy_ncard k bars hV]
    have hfinite : (essentialBornBy bars t).Finite :=
      (finite_essentialBirthLE k bars hV t).subset fun _ h => ⟨h.1, h.2.birth_le⟩
    exact Set.ncard_le_ncard (fun _ h => ⟨h.1, Or.inl (h.2.trans_lt hst)⟩) hfinite

/-- For a q-tame interval sum, the essential multiplicity at a decorated birth
counts exactly the original essential labels with that birth and side. -/
theorem persistenceEssentialDecoratedMultiplicity_decoratedBarModule
    (hV : IsQTamePersistenceModule (decoratedBarModule k bars))
    (s : ℝ≥0) (side : PersistenceEndpointSide) :
    persistenceEssentialDecoratedMultiplicity (decoratedBarModule k bars) s side =
      Nat.card {i : ι // (bars i).death = ⊤ ∧ (bars i).birth = s ∧ (bars i).birthSide = side} := by
  have hLT : essentialBirthLT bars s ⊆ essentialBornBy bars s := fun _ h => ⟨h.1, Or.inl h.2⟩
  have hLE : essentialBornBy bars s ⊆ essentialBirthLE bars s := fun _ h => ⟨h.1, h.2.birth_le⟩
  have hfin := finite_essentialBirthLE k bars hV s
  let Y := {i | (bars i).death = ⊤ ∧ (bars i).birth = s ∧ (bars i).birthSide = side}
  change _ = Nat.card Y
  rw [Nat.card_coe_set_eq Y]
  cases side with
  | before =>
    simp only [persistenceEssentialDecoratedMultiplicity, essentialRank_eq_essentialBornBy_ncard k bars hV,
      essentialBirthLeftRank_decoratedBarModule k bars hV]
    rw [← Set.ncard_sdiff' hLT (hfin.subset hLE)]
    congr 1
    ext i
    change ((bars i).death = ⊤ ∧ (bars i).BornBy s) ∧
        ¬ ((bars i).death = ⊤ ∧ (bars i).birth < s) ↔ _
    simp only [Y, DecoratedPersistenceBar.BornBy, DecoratedPersistenceBar.birthSide_eq_before,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hd, hlt | he⟩, hn⟩
      · exact (hn ⟨hd, hlt⟩).elim
      · exact ⟨hd, he⟩
    · rintro ⟨hd, he, hc⟩
      exact ⟨⟨hd, Or.inr ⟨he, hc⟩⟩, fun h => h.2.ne he⟩
  | after =>
    simp only [persistenceEssentialDecoratedMultiplicity, essentialRank_eq_essentialBornBy_ncard k bars hV,
      essentialBirthRightRank_decoratedBarModule k bars hV]
    rw [← Set.ncard_sdiff' hLE hfin]
    congr 1
    ext i
    change ((bars i).death = ⊤ ∧ (bars i).birth ≤ s) ∧
        ¬ ((bars i).death = ⊤ ∧ (bars i).BornBy s) ↔ _
    simp only [Y, DecoratedPersistenceBar.BornBy, DecoratedPersistenceBar.birthSide_eq_after,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hd, h⟩, hn⟩
      have he := h.eq_or_lt.resolve_right fun hlt => hn ⟨hd, Or.inl hlt⟩
      exact ⟨hd, he, Bool.eq_false_iff.mpr fun hc => hn ⟨hd, Or.inr ⟨he, hc⟩⟩⟩
    · rintro ⟨hd, he, hc⟩
      refine ⟨⟨hd, he.le⟩, ?_⟩
      rintro ⟨_, hlt | ⟨_, ht⟩⟩
      · exact hlt.ne he
      · exact Bool.noConfusion (hc.symm.trans ht)

/-- The canonical essential labels of a q-tame decorated interval sum correspond
bijectively to its essential interval labels, preserving each birth and its side. -/
theorem exists_persistenceEssentialLabel_equiv_of_decoratedBarModule
    (hV : IsQTamePersistenceModule (decoratedBarModule k bars)) :
    ∃ e : PersistenceEssentialLabel (decoratedBarModule k bars) ≃ {i : ι // (bars i).death = ⊤},
      ∀ j, (bars (e j).val).birth = persistenceEssentialBirth (decoratedBarModule k bars) j ∧
        (bars (e j).val).birthSide = persistenceEssentialBirthSide (decoratedBarModule k bars) j := by
  let V := decoratedBarModule k bars
  let A := PersistenceEssentialLabel V
  let B := {i : ι // (bars i).death = ⊤}
  let f (a : A) := (persistenceEssentialBirth V a, persistenceEssentialBirthSide V a)
  let g (b : B) := ((bars b.val).birth, (bars b.val).birthSide)
  let fiber (p : ℝ≥0 × PersistenceEndpointSide) : {a // f a = p} ≃ {b // g b = p} := by
    let U := {a : A | persistenceEssentialBirth V a = p.1 ∧ persistenceEssentialBirthSide V a = p.2}
    let W := {b : ι | (bars b).death = ⊤ ∧ (bars b).birth = p.1 ∧ (bars b).birthSide = p.2}
    let eU : {a // f a = p} ≃ U := Equiv.subtypeEquivRight fun a =>
      ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩
    let eW : {b // g b = p} ≃ W :=
      { toFun := fun b => ⟨b.val.val, b.val.property,
          congrArg Prod.fst b.property, congrArg Prod.snd b.property⟩
        invFun := fun b => ⟨⟨b.val, b.property.1⟩, Prod.ext b.property.2.1 b.property.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hU : U.Finite := (finite_persistenceEssentialLabels_le V hV p.1).subset fun _ h => h.1.le
    have hW : W.Finite := (finite_essentialBirthLE k bars hV p.1).subset fun _ h => ⟨h.1, h.2.1.le⟩
    have : Finite U := hU.to_subtype
    have : Finite W := hW.to_subtype
    let := Fintype.ofFinite U
    let := Fintype.ofFinite W
    have hcard : Nat.card U = Nat.card W :=
      (card_persistenceEssentialLabels_eq_birthSide V hV p.1 p.2).trans
        (persistenceEssentialDecoratedMultiplicity_decoratedBarModule k bars hV p.1 p.2)
    exact eU.trans ((Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hcard)).trans eW.symm)
  exact ⟨Equiv.ofFiberEquiv fiber, fun j =>
    ⟨congrArg Prod.fst (Equiv.ofFiberEquiv_map fiber j),
      congrArg Prod.snd (Equiv.ofFiberEquiv_map fiber j)⟩⟩

/-- A decorated interval sum representing a q-tame module has the same essential
birth labels and decorations as the module's canonical essential diagram. -/
theorem exists_persistenceEssentialLabel_equiv_of_iso_decoratedBarModule
    {V : ℝ≥0 ⥤ ModuleCat k} (e : V ≅ decoratedBarModule k bars)
    (hV : IsQTamePersistenceModule V) (hBars : IsQTamePersistenceModule (decoratedBarModule k bars)) :
    ∃ f : PersistenceEssentialLabel V ≃ {i : ι // (bars i).death = ⊤},
      ∀ j, (bars (f j).val).birth = persistenceEssentialBirth V j ∧
        (bars (f j).val).birthSide = persistenceEssentialBirthSide V j := by
  obtain ⟨f, hf⟩ := exists_persistenceEssentialLabel_equiv_of_iso e hV hBars
  obtain ⟨g, hg⟩ := exists_persistenceEssentialLabel_equiv_of_decoratedBarModule k bars hBars
  exact ⟨f.trans g, fun j => ⟨(hg (f j)).1.trans (hf j).1, (hg (f j)).2.trans (hf j).2⟩⟩

end Recovery

end MetricReconstruction
