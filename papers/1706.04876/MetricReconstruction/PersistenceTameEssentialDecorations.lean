module

public import MetricReconstruction.PersistenceEndpointSide
public import MetricReconstruction.PersistenceTameEssential

@[expose] public section

/-!
# Endpoint decorations of essential persistence bars

A level of the stabilized rank has a closed birth when the level is already
attained at its birth scale. The essential diagram then recovers the stabilized
rank exactly, including at jump scales. The two decorations at a birth split
the jump at the rank value taken there.
-/

noncomputable section

open CategoryTheory PaperLib.CategoryTheory
open scoped NNReal ENNReal

namespace MetricReconstruction

variable {k : Type*} [Field k] (V : ℝ≥0 ⥤ ModuleCat k)

/-- The essential rank at a scale is at least its left limit. -/
theorem persistenceEssentialBirthLeftRank_le_rank (hV : IsQTamePersistenceModule V) (s : ℝ≥0) :
    persistenceEssentialBirthLeftRank V s ≤ persistenceEssentialRank V s := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro n (he | ⟨t, ht, rfl⟩)
  · exact he.symm ▸ Nat.zero_le _
  · exact hV.monotone_persistenceEssentialRank ht.le

/-- The essential rank at a scale is at most its right limit. -/
theorem persistenceEssentialRank_le_birthRightRank (hV : IsQTamePersistenceModule V) (s : ℝ≥0) :
    persistenceEssentialRank V s ≤ persistenceEssentialBirthRightRank V s := by
  have hne : {n | ∃ t : ℝ≥0, s < t ∧ persistenceEssentialRank V t = n}.Nonempty :=
    ⟨_, s + 1, lt_add_of_pos_right _ zero_lt_one, rfl⟩
  obtain ⟨t, ht, he⟩ := Nat.sInf_mem hne
  change persistenceEssentialRank V t = persistenceEssentialBirthRightRank V s at he
  exact (hV.monotone_persistenceEssentialRank ht.le).trans_eq he

@[simp] theorem persistenceEssentialBirthLeftRank_zero :
    persistenceEssentialBirthLeftRank V 0 = 0 := by
  simp [persistenceEssentialBirthLeftRank]

open scoped Classical in
/-- A birth is closed when its essential rank level is attained at the birth scale.
The side before is closed and after is open. -/
def persistenceEssentialBirthSide (j : PersistenceEssentialLabel V) : PersistenceEndpointSide :=
  if j.val < persistenceEssentialRank V (persistenceEssentialBirth V j) then .before else .after

theorem persistenceEssentialBirthSide_eq_before_iff (j : PersistenceEssentialLabel V) :
    persistenceEssentialBirthSide V j = .before ↔
      j.val < persistenceEssentialRank V (persistenceEssentialBirth V j) := by
  unfold persistenceEssentialBirthSide
  split <;> simp_all

theorem persistenceEssentialBirthSide_eq_after_iff (j : PersistenceEssentialLabel V) :
    persistenceEssentialBirthSide V j = .after ↔
      persistenceEssentialRank V (persistenceEssentialBirth V j) ≤ j.val := by
  unfold persistenceEssentialBirthSide
  split <;> simp_all [not_le]

/-- Whether an essential label is present at a scale with its birth decoration. -/
def persistenceEssentialAlive (j : PersistenceEssentialLabel V) (s : ℝ≥0) : Prop :=
  persistenceEssentialBirth V j < s ∨
    persistenceEssentialBirth V j = s ∧ persistenceEssentialBirthSide V j = .before

/-- An essential bar is alive exactly where its rank level is attained. -/
theorem persistenceEssentialAlive_iff_rank (hV : IsQTamePersistenceModule V)
    (j : PersistenceEssentialLabel V) (s : ℝ≥0) :
    persistenceEssentialAlive V j s ↔ j.val < persistenceEssentialRank V s := by
  constructor
  · rintro (h | ⟨he, hd⟩)
    · exact ((persistenceEssentialBirth_lt_iff V hV j s).mp h).trans_le
        (persistenceEssentialBirthLeftRank_le_rank V hV s)
    · simpa only [he] using (persistenceEssentialBirthSide_eq_before_iff V j).mp hd
  · intro h
    have hb : persistenceEssentialBirth V j ≤ s :=
      csInf_le (OrderBot.bddBelow _) h
    rcases hb.eq_or_lt with he | hs
    · exact Or.inr ⟨he, (persistenceEssentialBirthSide_eq_before_iff V j).mpr (he.symm ▸ h)⟩
    · exact Or.inl hs

/-- The decorated essential labels alive at a scale enumerate the attained rank levels. -/
def persistenceEssentialLabelsAliveEquiv (hV : IsQTamePersistenceModule V) (s : ℝ≥0) :
    {j : PersistenceEssentialLabel V // persistenceEssentialAlive V j s} ≃
      Fin (persistenceEssentialRank V s) where
  toFun j := ⟨j.val.val, (persistenceEssentialAlive_iff_rank V hV j.val s).mp j.property⟩
  invFun i :=
    ⟨⟨i.val, s, i.isLt⟩, (persistenceEssentialAlive_iff_rank V hV ⟨i.val, s, i.isLt⟩ s).mpr i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decorated essential labels recover the stabilized rank at every scale. -/
theorem card_persistenceEssentialLabels_alive (hV : IsQTamePersistenceModule V) (s : ℝ≥0) :
    Nat.card {j : PersistenceEssentialLabel V // persistenceEssentialAlive V j s} =
      persistenceEssentialRank V s :=
  (Nat.card_congr (persistenceEssentialLabelsAliveEquiv V hV s)).trans (Nat.card_fin _)

/-- Multiplicities with closed and open births split the jump of the stabilized rank. -/
def persistenceEssentialDecoratedMultiplicity (s : ℝ≥0) : PersistenceEndpointSide → ℕ
  | .before => persistenceEssentialRank V s - persistenceEssentialBirthLeftRank V s
  | .after => persistenceEssentialBirthRightRank V s - persistenceEssentialRank V s

/-- Forgetting the birth decoration sums the two essential multiplicities. -/
theorem persistenceEssentialDecoratedMultiplicity_add (hV : IsQTamePersistenceModule V) (s : ℝ≥0) :
    persistenceEssentialDecoratedMultiplicity V s .before +
      persistenceEssentialDecoratedMultiplicity V s .after = persistenceEssentialMultiplicity V s := by
  have hL := persistenceEssentialBirthLeftRank_le_rank V hV s
  have hR := persistenceEssentialRank_le_birthRightRank V hV s
  simp only [persistenceEssentialDecoratedMultiplicity, persistenceEssentialMultiplicity]
  omega

/-- Essential labels at a specified birth occupy a consecutive range of rank levels. -/
theorem persistenceEssentialBirth_eq_iff (hV : IsQTamePersistenceModule V)
    (j : PersistenceEssentialLabel V) (s : ℝ≥0) :
    persistenceEssentialBirth V j = s ↔
      persistenceEssentialBirthLeftRank V s ≤ j.val ∧
        j.val < persistenceEssentialBirthRightRank V s := by
  rw [le_antisymm_iff, persistenceEssentialBirth_le_iff V hV,
    ← not_lt (a := persistenceEssentialBirth V j),
    persistenceEssentialBirth_lt_iff V hV, not_lt, and_comm]

private theorem card_persistenceEssentialLabels_eq_sub_of_levels
    {s : ℝ≥0} {L R : ℕ} (hR : R ≤ persistenceEssentialBirthRightRank V s)
    (p : PersistenceEssentialLabel V → Prop)
    (hp : ∀ j, p j ↔ L ≤ j.val ∧ j.val < R) :
    Nat.card {j : PersistenceEssentialLabel V // p j} = R - L := by
  let e : {j : PersistenceEssentialLabel V // p j} ≃ Fin (R - L) :=
    { toFun := fun j => ⟨j.val.val - L, by
        obtain ⟨hl, hr⟩ := (hp j.val).mp j.property
        omega⟩
      invFun := fun i => by
        have hi : i.val < R - L := i.isLt
        have hr : L + i.val < R := by omega
        have ht : s < s + 1 := lt_add_of_pos_right _ zero_lt_one
        let j : PersistenceEssentialLabel V :=
          ⟨L + i.val, s + 1, (hr.trans_le hR).trans_le (persistenceEssentialBirthRightRank_le V ht)⟩
        exact ⟨j, (hp j).mpr ⟨Nat.le_add_right _ _, hr⟩⟩
      left_inv := fun j => by
        apply Subtype.ext
        apply Subtype.ext
        have hl := ((hp j.val).mp j.property).1
        change L + (j.val.val - L) = j.val.val
        omega
      right_inv := fun i => by
        apply Fin.ext
        change L + i.val - L = i.val
        omega }
  exact (Nat.card_congr e).trans (Nat.card_fin _)

/-- The number of essential births strictly before a scale equals the left-limit rank. -/
theorem card_persistenceEssentialLabels_birth_lt (hV : IsQTamePersistenceModule V) (s : ℝ≥0) :
    Nat.card {j : PersistenceEssentialLabel V // persistenceEssentialBirth V j < s} =
      persistenceEssentialBirthLeftRank V s := by
  simpa only [Nat.sub_zero] using card_persistenceEssentialLabels_eq_sub_of_levels V
    (L := 0) (persistenceEssentialBirthLeftRank_le_rightRank V hV s) _
    (fun j => (persistenceEssentialBirth_lt_iff V hV j s).trans (by simp))

/-- An endpoint's decorated essential multiplicity counts the labels with that
birth scale and decoration. -/
theorem card_persistenceEssentialLabels_eq_birthSide (hV : IsQTamePersistenceModule V)
    (s : ℝ≥0) (side : PersistenceEndpointSide) :
    Nat.card {j : PersistenceEssentialLabel V //
      persistenceEssentialBirth V j = s ∧ persistenceEssentialBirthSide V j = side} =
      persistenceEssentialDecoratedMultiplicity V s side := by
  have hL := persistenceEssentialBirthLeftRank_le_rank V hV s
  have hR := persistenceEssentialRank_le_birthRightRank V hV s
  cases side with
  | before =>
    apply card_persistenceEssentialLabels_eq_sub_of_levels V hR _ ?_
    intro j
    rw [persistenceEssentialBirthSide_eq_before_iff]
    constructor
    · rintro ⟨he, h⟩
      exact ⟨((persistenceEssentialBirth_eq_iff V hV j s).mp he).1, he ▸ h⟩
    · rintro ⟨h, hr⟩
      have he := (persistenceEssentialBirth_eq_iff V hV j s).mpr ⟨h, hr.trans_le hR⟩
      exact ⟨he, he.symm ▸ hr⟩
  | after =>
    apply card_persistenceEssentialLabels_eq_sub_of_levels V (s := s) le_rfl _ ?_
    intro j
    rw [persistenceEssentialBirthSide_eq_after_iff]
    constructor
    · rintro ⟨he, h⟩
      exact ⟨he ▸ h, ((persistenceEssentialBirth_eq_iff V hV j s).mp he).2⟩
    · rintro ⟨h, hr⟩
      have he := (persistenceEssentialBirth_eq_iff V hV j s).mpr ⟨hL.trans h, hr⟩
      exact ⟨he, he.symm ▸ h⟩

/-- Naturally isomorphic q-tame modules have equal stabilized ranks. -/
theorem persistenceEssentialRank_eq_of_iso {V W : ℝ≥0 ⥤ ModuleCat k}
    (e : V ≅ W) (hV : IsQTamePersistenceModule V) (hW : IsQTamePersistenceModule W) :
    persistenceEssentialRank V = persistenceEssentialRank W := by
  funext s
  apply le_antisymm
  · simpa only [add_zero] using persistenceEssentialRank_le_of_interleaving (Interleaving.ofIso e) hW s
  · simpa only [add_zero] using persistenceEssentialRank_le_of_interleaving (Interleaving.ofIso e.symm) hV s

/-- Natural isomorphisms preserve the decorated essential multiplicities. -/
theorem persistenceEssentialDecoratedMultiplicity_eq_of_iso {V W : ℝ≥0 ⥤ ModuleCat k}
    (e : V ≅ W) (hV : IsQTamePersistenceModule V) (hW : IsQTamePersistenceModule W)
    (s : ℝ≥0) (side : PersistenceEndpointSide) :
    persistenceEssentialDecoratedMultiplicity V s side = persistenceEssentialDecoratedMultiplicity W s side := by
  have h := persistenceEssentialRank_eq_of_iso e hV hW
  cases side <;> simp only [persistenceEssentialDecoratedMultiplicity,
    persistenceEssentialBirthLeftRank, persistenceEssentialBirthRightRank, h]

/-- A natural isomorphism of q-tame modules induces a bijection of their essential
labels preserving their births and sides. -/
theorem exists_persistenceEssentialLabel_equiv_of_iso {V W : ℝ≥0 ⥤ ModuleCat k}
    (e : V ≅ W) (hV : IsQTamePersistenceModule V) (hW : IsQTamePersistenceModule W) :
    ∃ f : PersistenceEssentialLabel V ≃ PersistenceEssentialLabel W,
      ∀ j, persistenceEssentialBirth W (f j) = persistenceEssentialBirth V j ∧
        persistenceEssentialBirthSide W (f j) = persistenceEssentialBirthSide V j := by
  have h := persistenceEssentialRank_eq_of_iso e hV hW
  let f : PersistenceEssentialLabel V ≃ PersistenceEssentialLabel W :=
    Equiv.subtypeEquivRight fun n => by rw [h]
  have hb (j : PersistenceEssentialLabel V) : persistenceEssentialBirth W (f j) = persistenceEssentialBirth V j := by
    exact (congrArg (fun R : ℝ≥0 → ℕ => sInf {t | j.val < R t}) h).symm
  refine ⟨f, fun j => ⟨hb j, ?_⟩⟩
  change (if j.val < persistenceEssentialRank W (persistenceEssentialBirth W (f j))
    then PersistenceEndpointSide.before else .after) = persistenceEssentialBirthSide V j
  rw [hb, persistenceEssentialBirthSide]
  exact congrArg (fun n : ℕ => if j.val < n then PersistenceEndpointSide.before else .after)
    (congrFun h (persistenceEssentialBirth V j)).symm

end MetricReconstruction
