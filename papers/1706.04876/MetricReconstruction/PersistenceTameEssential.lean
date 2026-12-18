module

public import MetricReconstruction.PersistenceTameDiagram

@[expose] public section

/-!
# Essential bars of q-tame persistence modules

For each source scale, q-tameness makes the ranks to later targets stabilize.
The essential bars are indexed by the integer levels reached by this stabilized
rank. The birth of a bar is the infimum of scales at which its level is reached.
-/

noncomputable section

open CategoryTheory PaperLib.CategoryTheory
open scoped NNReal ENNReal

namespace MetricReconstruction

variable {k : Type*} [Field k] (V : ℝ≥0 ⥤ ModuleCat k)

/-- The least rank of a structure map from a fixed source to a strictly later target. -/
def persistenceEssentialRank (s : ℝ≥0) : ℕ :=
  sInf {n | ∃ (t : ℝ≥0) (hst : s < t), persistenceRank V hst.le = n}

theorem persistenceEssentialRank_le_rank {s t : ℝ≥0} (h : s < t) :
    persistenceEssentialRank V s ≤ persistenceRank V h.le :=
  Nat.sInf_le ⟨t, h, rfl⟩

/-- For a fixed source in a q-tame module, its rank to later targets stabilizes. -/
theorem IsQTamePersistenceModule.exists_persistenceRank_eq_essentialRank
    {V : ℝ≥0 ⥤ ModuleCat k} (hV : IsQTamePersistenceModule V) (s : ℝ≥0) :
    ∃ t : ℝ≥0, ∃ hst : s < t, ∀ u : ℝ≥0, ∀ htu : t ≤ u,
      persistenceRank V (hst.le.trans htu) = persistenceEssentialRank V s := by
  have h : {n | ∃ (t : ℝ≥0) (hst : s < t), persistenceRank V hst.le = n}.Nonempty :=
    ⟨_, s + 1, lt_add_of_pos_right _ zero_lt_one, rfl⟩
  obtain ⟨t, hst, ht⟩ := Nat.sInf_mem h
  change persistenceRank V hst.le = persistenceEssentialRank V s at ht
  refine ⟨t, hst, fun u htu => le_antisymm ?_ (persistenceEssentialRank_le_rank V (hst.trans_le htu))⟩
  rw [← ht, persistenceRank, persistenceRank, ← homOfLE_comp hst.le htu, V.map_comp,
    ModuleCat.hom_comp, LinearMap.range_comp]
  have := hV hst
  exact Submodule.finrank_map_le _ _

/-- More essential classes may be seen when the source scale increases. -/
theorem IsQTamePersistenceModule.monotone_persistenceEssentialRank
    {V : ℝ≥0 ⥤ ModuleCat k} (hV : IsQTamePersistenceModule V) :
    Monotone (persistenceEssentialRank V) := by
  intro a b hab
  obtain ⟨t, hbt, ht⟩ := hV.exists_persistenceRank_eq_essentialRank b
  have hf := hV hbt
  rw [← ht t le_rfl]
  refine (persistenceEssentialRank_le_rank V (hab.trans_lt hbt)).trans ?_
  rw [persistenceRank, persistenceRank, ← homOfLE_comp hab hbt.le, V.map_comp, ModuleCat.hom_comp]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

/-- Eventual vanishing leaves no essential classes. -/
theorem persistenceEssentialRank_eq_zero_of_eventually_isZero
    (hV : ∃ L : ℝ≥0, ∀ t : ℝ≥0, L ≤ t → Limits.IsZero (V.obj t)) (s : ℝ≥0) :
    persistenceEssentialRank V s = 0 := by
  obtain ⟨L, hL⟩ := hV
  let t := max L (s + 1)
  have hst : s < t := (lt_add_of_pos_right s zero_lt_one).trans_le (le_max_right _ _)
  have hz : V.map (homOfLE hst.le) = 0 := (hL t (le_max_left _ _)).eq_of_tgt _ _
  have hr : persistenceRank V hst.le = 0 := by
    rw [persistenceRank, hz, ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot]
  exact Nat.eq_zero_of_le_zero ((persistenceEssentialRank_le_rank V hst).trans_eq hr)

/-- An interleaving bounds the number of essential classes seen at shifted sources. -/
theorem persistenceEssentialRank_le_of_interleaving
    {V W : ℝ≥0 ⥤ ModuleCat k} {δ : ℝ≥0}
    (I : Interleaving V W (zero_le : 0 ≤ δ)) (hW : IsQTamePersistenceModule W) (s : ℝ≥0) :
    persistenceEssentialRank V s ≤ persistenceEssentialRank W (s + δ) := by
  obtain ⟨t, hst, ht⟩ := hW.exists_persistenceRank_eq_essentialRank (s + δ)
  have hδ : (0 : ℝ≥0) ≤ δ := zero_le
  have hss : s ≤ s + δ := le_add_of_nonneg_right hδ
  have htt : t ≤ t + δ := le_add_of_nonneg_right hδ
  have := hW hst
  calc
    _ ≤ persistenceRank V (hss.trans (hst.le.trans htt)) :=
      persistenceEssentialRank_le_rank V ((hss.trans_lt hst).trans_le htt)
    _ ≤ persistenceRank W hst.le := persistenceRank_le_of_interleaving_of_finiteRange I hst.le
    _ = _ := ht t le_rfl

/-- The number of essential labels whose birth is at or below a scale, including
labels that appear just to its right. -/
def persistenceEssentialBirthRightRank (s : ℝ≥0) : ℕ :=
  sInf {n | ∃ t : ℝ≥0, s < t ∧ persistenceEssentialRank V t = n}

/-- The left limit of the essential rank. At zero it is zero. -/
def persistenceEssentialBirthLeftRank (s : ℝ≥0) : ℕ :=
  sSup (insert 0 {n | ∃ t : ℝ≥0, t < s ∧ persistenceEssentialRank V t = n})

/-- The undecorated essential multiplicity at a birth scale. -/
def persistenceEssentialMultiplicity (s : ℝ≥0) : ℕ :=
  persistenceEssentialBirthRightRank V s - persistenceEssentialBirthLeftRank V s

theorem persistenceEssentialBirthRightRank_le {s t : ℝ≥0} (hst : s < t) :
    persistenceEssentialBirthRightRank V s ≤ persistenceEssentialRank V t :=
  Nat.sInf_le ⟨t, hst, rfl⟩

private theorem lt_essentialBirthRightRank_iff {s : ℝ≥0} {n : ℕ} :
    n < persistenceEssentialBirthRightRank V s ↔
      ∀ t : ℝ≥0, s < t → n < persistenceEssentialRank V t := by
  refine ⟨fun h _ ht => h.trans_le (persistenceEssentialBirthRightRank_le V ht), fun h => ?_⟩
  have hne : {m | ∃ t : ℝ≥0, s < t ∧ persistenceEssentialRank V t = m}.Nonempty :=
    ⟨_, s + 1, lt_add_of_pos_right _ zero_lt_one, rfl⟩
  obtain ⟨t, ht, he⟩ := Nat.sInf_mem hne
  change persistenceEssentialRank V t = persistenceEssentialBirthRightRank V s at he
  exact he ▸ h t ht

private theorem essentialBirthLeftRank_bddAbove (hV : IsQTamePersistenceModule V) (s : ℝ≥0) :
    BddAbove (insert 0 {n | ∃ t : ℝ≥0, t < s ∧ persistenceEssentialRank V t = n}) := by
  refine ⟨persistenceEssentialRank V s, fun n hn => ?_⟩
  rcases hn with h | ⟨t, ht, rfl⟩
  · subst n
    exact zero_le
  · exact hV.monotone_persistenceEssentialRank ht.le

private theorem lt_essentialBirthLeftRank_iff (hV : IsQTamePersistenceModule V)
    {s : ℝ≥0} {n : ℕ} :
    n < persistenceEssentialBirthLeftRank V s ↔
      ∃ t : ℝ≥0, t < s ∧ n < persistenceEssentialRank V t := by
  constructor
  · intro h
    have hm := Nat.sSup_mem (Set.insert_nonempty (0 : ℕ) _)
      (essentialBirthLeftRank_bddAbove V hV s)
    change persistenceEssentialBirthLeftRank V s ∈
      insert 0 {m | ∃ t : ℝ≥0, t < s ∧ persistenceEssentialRank V t = m} at hm
    rcases hm with he | ⟨t, ht, he⟩
    · exact (Nat.not_lt_zero _ (he ▸ h)).elim
    · exact ⟨t, ht, he.symm ▸ h⟩
  · rintro ⟨t, ht, hn⟩
    exact hn.trans_le (le_csSup (essentialBirthLeftRank_bddAbove V hV s)
      (Set.mem_insert_of_mem _ ⟨t, ht, rfl⟩))

theorem persistenceEssentialBirthLeftRank_le_rightRank (hV : IsQTamePersistenceModule V)
    (s : ℝ≥0) :
    persistenceEssentialBirthLeftRank V s ≤ persistenceEssentialBirthRightRank V s := by
  by_contra! h
  obtain ⟨t, ht, hlt⟩ := (lt_essentialBirthLeftRank_iff V hV).mp h
  refine (lt_irrefl (persistenceEssentialBirthRightRank V s)) ?_
  refine (lt_essentialBirthRightRank_iff V).mpr fun u hu => ?_
  exact hlt.trans_le (hV.monotone_persistenceEssentialRank (ht.trans hu).le)

/-- One label for each integer level attained by the essential rank. -/
abbrev PersistenceEssentialLabel := {n : ℕ // ∃ t : ℝ≥0, n < persistenceEssentialRank V t}

/-- The first birth threshold for an essential rank level. -/
def persistenceEssentialBirth (j : PersistenceEssentialLabel V) : ℝ≥0 :=
  sInf {t : ℝ≥0 | j.val < persistenceEssentialRank V t}

/-- The essential bar associated with an attained essential rank level. -/
def persistenceEssentialBar (j : PersistenceEssentialLabel V) : PersistenceBar :=
  ⟨persistenceEssentialBirth V j, ⊤, ENNReal.coe_lt_top⟩

theorem persistenceEssentialBirth_le_iff (hV : IsQTamePersistenceModule V)
    (j : PersistenceEssentialLabel V) (s : ℝ≥0) :
    persistenceEssentialBirth V j ≤ s ↔ j.val < persistenceEssentialBirthRightRank V s := by
  rw [lt_essentialBirthRightRank_iff]
  constructor
  · intro h t ht
    have hn : {u : ℝ≥0 | j.val < persistenceEssentialRank V u}.Nonempty := j.property
    obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt hn (h.trans_lt ht)
    exact hu.trans_le (hV.monotone_persistenceEssentialRank hut.le)
  · intro h
    by_contra! hn
    obtain ⟨t, ht, hj⟩ := exists_between hn
    exact hj.not_ge (csInf_le (OrderBot.bddBelow _) (h t ht))

theorem persistenceEssentialBirth_lt_iff (hV : IsQTamePersistenceModule V)
    (j : PersistenceEssentialLabel V) (s : ℝ≥0) :
    persistenceEssentialBirth V j < s ↔ j.val < persistenceEssentialBirthLeftRank V s := by
  rw [lt_essentialBirthLeftRank_iff V hV]
  exact ⟨fun h => by
    have hn : {u : ℝ≥0 | j.val < persistenceEssentialRank V u}.Nonempty := j.property
    obtain ⟨t, ht, hts⟩ := exists_lt_of_csInf_lt hn h
    exact ⟨t, hts, ht⟩,
    fun ⟨t, hts, ht⟩ => (csInf_le (OrderBot.bddBelow _) ht).trans_lt hts⟩

/-- Bounded-birth essential labels enumerate exactly the levels below the right limit. -/
def persistenceEssentialLabelsLEEquiv (hV : IsQTamePersistenceModule V) (s : ℝ≥0) :
    {j : PersistenceEssentialLabel V // (persistenceEssentialBar V j).birth ≤ s} ≃
      Fin (persistenceEssentialBirthRightRank V s) where
  toFun j := ⟨j.val.val, (persistenceEssentialBirth_le_iff V hV j.val s).mp j.property⟩
  invFun j := by
    have h : s < s + 1 := lt_add_of_pos_right _ zero_lt_one
    let i : PersistenceEssentialLabel V :=
      ⟨j.val, s + 1, j.isLt.trans_le (persistenceEssentialBirthRightRank_le V h)⟩
    exact ⟨i, (persistenceEssentialBirth_le_iff V hV i s).mpr j.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A bounded birth window contains only finitely many essential labels. -/
theorem finite_persistenceEssentialLabels_le (hV : IsQTamePersistenceModule V) (s : ℝ≥0) :
    {j : PersistenceEssentialLabel V | (persistenceEssentialBar V j).birth ≤ s}.Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv _ (persistenceEssentialLabelsLEEquiv V hV s).symm)

/-- The essential diagram has the expected number of labels with birth at or below a scale. -/
theorem card_persistenceEssentialLabels_le (hV : IsQTamePersistenceModule V) (s : ℝ≥0) :
    Nat.card {j : PersistenceEssentialLabel V // (persistenceEssentialBar V j).birth ≤ s} =
      persistenceEssentialBirthRightRank V s :=
  (Nat.card_congr (persistenceEssentialLabelsLEEquiv V hV s)).trans (Nat.card_fin _)

/-- The number of essential labels born at a scale equals its essential multiplicity. -/
theorem card_persistenceEssentialLabels_eq (hV : IsQTamePersistenceModule V) (s : ℝ≥0) :
    Nat.card {j : PersistenceEssentialLabel V // (persistenceEssentialBar V j).birth = s} =
      persistenceEssentialMultiplicity V s := by
  let L := persistenceEssentialBirthLeftRank V s
  let R := persistenceEssentialBirthRightRank V s
  have hleft (j : PersistenceEssentialLabel V) (hj : persistenceEssentialBirth V j = s) :
      L ≤ j.val := le_of_not_gt fun h =>
    ((persistenceEssentialBirth_lt_iff V hV j s).mpr h).ne hj
  have hright (j : PersistenceEssentialLabel V) (hj : persistenceEssentialBirth V j = s) :
      j.val < R := (persistenceEssentialBirth_le_iff V hV j s).mp hj.le
  let e : {j : PersistenceEssentialLabel V // (persistenceEssentialBar V j).birth = s} ≃
      Fin (R - L) :=
    { toFun := fun j => ⟨j.val.val - L, by
        have hl := hleft j.val j.property
        have hr := hright j.val j.property
        omega⟩
      invFun := fun i => by
        have hi : i.val < R - L := i.isLt
        have hr : L + i.val < R := by omega
        have ht : s < s + 1 := lt_add_of_pos_right _ zero_lt_one
        let j : PersistenceEssentialLabel V :=
          ⟨L + i.val, s + 1, hr.trans_le (persistenceEssentialBirthRightRank_le V ht)⟩
        refine ⟨j, le_antisymm ((persistenceEssentialBirth_le_iff V hV j s).mpr hr) ?_⟩
        apply le_of_not_gt
        exact (Nat.not_lt_of_ge (Nat.le_add_right L i.val)) ∘
          (persistenceEssentialBirth_lt_iff V hV j s).mp
      left_inv := fun j => by
        apply Subtype.ext
        apply Subtype.ext
        have hl := hleft j.val j.property
        change L + (j.val.val - L) = j.val.val
        omega
      right_inv := fun i => by
        apply Fin.ext
        change L + i.val - L = i.val
        omega }
  exact (Nat.card_congr e).trans (Nat.card_fin _)

/-- An eventually zero module has an empty essential diagram. -/
theorem isEmpty_persistenceEssentialLabel_of_eventually_isZero
    (hV : ∃ L : ℝ≥0, ∀ t : ℝ≥0, L ≤ t → Limits.IsZero (V.obj t)) :
    IsEmpty (PersistenceEssentialLabel V) := by
  refine ⟨fun j => ?_⟩
  obtain ⟨s, hs⟩ := j.property
  rw [persistenceEssentialRank_eq_zero_of_eventually_isZero V hV] at hs
  exact Nat.not_lt_zero _ hs

end MetricReconstruction
