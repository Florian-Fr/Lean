module

public import MetricReconstruction.PersistenceTameDiagramPadding
public import MetricReconstruction.PersistenceTameMatching

@[expose] public section

/-!
# The finite-death diagram of a q-tame persistence module

Padding represents birth zero by a positive birth in the interior diagram.
The original diagram coordinates are recovered by subtracting the padding length.
-/

noncomputable section

open CategoryTheory
open scoped NNReal ENNReal BigOperators

namespace MetricReconstruction

variable {k : Type*} [Field k] (V : ℝ≥0 ⥤ ModuleCat k)

private theorem one_le_birth_of_pos_persistencePointMultiplicity_padAtZero {p : ℝ≥0 × ℝ≥0}
    (hp : 0 < persistencePointMultiplicity (persistencePadAtZero V) p) : 1 ≤ p.1 := by
  by_contra! h
  obtain ⟨h₀, hpd⟩ := persistencePointMultiplicity_pos_imp (persistencePadAtZero V) hp
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_min h hpd)
  obtain ⟨c, hc, hc'⟩ := exists_between (hb'.trans_le (min_le_right _ _))
  have hd : p.2 < p.2 + 1 := lt_add_of_pos_right _ (by norm_num)
  let R : PersistenceDiagramRectangle := ⟨0, b, c, p.2 + 1, zero_le, hc, hc'.le.trans hd.le⟩
  have hlt : b < 1 := hb'.trans_le (min_le_left _ _)
  have hcount : R.count (persistencePadAtZero V) = 0 := by
    unfold PersistenceDiagramRectangle.count persistenceRectangleCount
    rw [persistenceRank_padAtZero_of_lt V _ hlt, persistenceRank_padAtZero_of_lt V _ (by norm_num),
      persistenceRank_padAtZero_of_lt V _ (by norm_num), persistenceRank_padAtZero_of_lt V _ hlt]
    rfl
  have hle := persistencePointMultiplicity_le_count (persistencePadAtZero V)
    (show R.Contains p from ⟨h₀, hb, hc', hd⟩)
  omega

/-- Labels of all finite-death points, including points born at zero, with
one label for each unit of multiplicity. -/
abbrev PersistenceFiniteDiagramLabel :=
  PersistenceInteriorDiagramLabel (persistencePadAtZero V)

/-- The multiplicity at finite coordinates, including birth zero. -/
def persistenceFinitePointMultiplicity (p : ℝ≥0 × ℝ≥0) : ℕ :=
  persistencePointMultiplicity (persistencePadAtZero V) (p.1 + 1, p.2 + 1)

/-- The birth and death coordinates of a finite diagram label. -/
def persistenceFiniteDiagramPoint (j : PersistenceFiniteDiagramLabel V) : ℝ≥0 × ℝ≥0 :=
  (j.1.val.1 - 1, j.1.val.2 - 1)

private theorem finiteDiagram_shifted_birth_le_death (j : PersistenceFiniteDiagramLabel V) :
    j.1.val.1 < j.1.val.2 :=
  (persistencePointMultiplicity_pos_imp (persistencePadAtZero V) j.1.property).2

private theorem finiteDiagram_shifted_birth_ge_one (j : PersistenceFiniteDiagramLabel V) :
    1 ≤ j.1.val.1 :=
  one_le_birth_of_pos_persistencePointMultiplicity_padAtZero V j.1.property

theorem persistenceFiniteDiagramPoint_add_one (j : PersistenceFiniteDiagramLabel V) :
    ((persistenceFiniteDiagramPoint V j).1 + 1 = j.1.val.1) ∧
      ((persistenceFiniteDiagramPoint V j).2 + 1 = j.1.val.2) := by
  exact ⟨tsub_add_cancel_of_le (finiteDiagram_shifted_birth_ge_one V j),
    tsub_add_cancel_of_le ((finiteDiagram_shifted_birth_ge_one V j).trans
      (finiteDiagram_shifted_birth_le_death V j).le)⟩

/-- The bar represented by a finite diagram label. -/
@[no_expose] def persistenceFiniteDiagramBar (j : PersistenceFiniteDiagramLabel V) : PersistenceBar :=
  ⟨(persistenceFiniteDiagramPoint V j).1, (persistenceFiniteDiagramPoint V j).2,
    ENNReal.coe_lt_coe.mpr (tsub_lt_tsub_right_of_le (finiteDiagram_shifted_birth_ge_one V j)
      (finiteDiagram_shifted_birth_le_death V j))⟩

@[simp]
theorem persistenceFiniteDiagramBar_birth (j : PersistenceFiniteDiagramLabel V) :
    (persistenceFiniteDiagramBar V j).birth = (persistenceFiniteDiagramPoint V j).1 := by
  unfold persistenceFiniteDiagramBar
  rfl

@[simp]
theorem persistenceFiniteDiagramBar_death (j : PersistenceFiniteDiagramLabel V) :
    (persistenceFiniteDiagramBar V j).death = (persistenceFiniteDiagramPoint V j).2 := by
  unfold persistenceFiniteDiagramBar
  rfl

/-- The finite-death diagram is locally finite away from the diagonal. -/
theorem persistenceFiniteDiagramBar_locallyFinite (hV : IsQTamePersistenceModule V) :
    PersistenceFamilyLocallyFinite (persistenceFiniteDiagramBar V) := by
  constructor
  · intro b d η hη
    apply (finite_persistenceInteriorDiagramLabels_in_window
      (persistencePadAtZero V) hV.padAtZero (b + 1) (d + 1) hη).subset
    intro j hj
    obtain ⟨hb, hd⟩ := persistenceFiniteDiagramPoint_add_one V j
    obtain ⟨hj₁, hj₂, hj₃⟩ := hj
    change j.1.val.1 ≤ b + 1 ∧ (j.1.val.2 : ℝ≥0∞) ≤ (d + 1 : ℝ≥0) ∧
      ((j.1.val.1 + η : ℝ≥0) : ℝ≥0∞) ≤ (j.1.val.2 : ℝ≥0∞)
    rw [← hb, ← hd, ENNReal.coe_le_coe, ENNReal.coe_le_coe, add_right_comm _ 1 η]
    exact ⟨add_le_add_left hj₁ 1, add_le_add_left (ENNReal.coe_le_coe.mp hj₂) 1,
      add_le_add_left (ENNReal.coe_le_coe.mp hj₃) 1⟩
  · intro b
    exact Set.finite_empty.subset fun _ h => (ENNReal.coe_ne_top h.2).elim

private theorem finiteDiagramBar_isLongAt_iff_padAtZero (j : PersistenceFiniteDiagramLabel V)
    (δ : ℝ≥0) :
    (persistenceFiniteDiagramBar V j).IsLongAt δ ↔
      (persistenceInteriorDiagramBar (persistencePadAtZero V) j).IsLongAt δ := by
  obtain ⟨hb, hd⟩ := persistenceFiniteDiagramPoint_add_one V j
  simp only [PersistenceBar.IsLongAt, persistenceFiniteDiagramBar_birth,
    persistenceFiniteDiagramBar_death, persistenceInteriorDiagramBar, ENNReal.coe_lt_coe]
  rw [← hb, ← hd, add_right_comm _ 1 (δ + δ), add_lt_add_iff_right]

private theorem finiteDiagramBar_canMatchAt_iff_padAtZero (W : ℝ≥0 ⥤ ModuleCat k)
    (j : PersistenceFiniteDiagramLabel V) (l : PersistenceFiniteDiagramLabel W) (δ : ℝ≥0) :
    (persistenceFiniteDiagramBar V j).CanMatchAt (persistenceFiniteDiagramBar W l) δ ↔
      (persistenceInteriorDiagramBar (persistencePadAtZero V) j).CanMatchAt
        (persistenceInteriorDiagramBar (persistencePadAtZero W) l) δ := by
  obtain ⟨hb, hd⟩ := persistenceFiniteDiagramPoint_add_one V j
  obtain ⟨hb', hd'⟩ := persistenceFiniteDiagramPoint_add_one W l
  simp only [PersistenceBar.CanMatchAt, persistenceFiniteDiagramBar_birth,
    persistenceFiniteDiagramBar_death, persistenceInteriorDiagramBar, ← ENNReal.coe_add,
    ENNReal.coe_le_coe]
  rw [← hb, ← hd, ← hb', ← hd']
  simp only [add_right_comm _ 1 δ, add_le_add_iff_right]

/-- Removing the common initial padding preserves the cost of a partial matching. -/
@[no_expose] def persistenceFiniteDiagramMatching_of_padAtZero (W : ℝ≥0 ⥤ ModuleCat k) {δ : ℝ≥0}
    (m : PersistencePartialMatching (persistenceInteriorDiagramBar (persistencePadAtZero V))
      (persistenceInteriorDiagramBar (persistencePadAtZero W)) δ) :
    PersistencePartialMatching (persistenceFiniteDiagramBar V) (persistenceFiniteDiagramBar W) δ where
  pairs := m.pairs
  leftUnique := m.leftUnique
  rightUnique := m.rightUnique
  birthBounds h := ((finiteDiagramBar_canMatchAt_iff_padAtZero V W _ _ δ).mpr
    ⟨m.birthBounds h, m.deathBounds h⟩).1
  deathBounds h := ((finiteDiagramBar_canMatchAt_iff_padAtZero V W _ _ δ).mpr
    ⟨m.birthBounds h, m.deathBounds h⟩).2
  leftDiagonal j hj := not_lt.mp fun h => (m.leftDiagonal j hj).not_gt
    ((finiteDiagramBar_isLongAt_iff_padAtZero V j δ).mp h)
  rightDiagonal j hj := not_lt.mp fun h => (m.rightDiagonal j hj).not_gt
    ((finiteDiagramBar_isLongAt_iff_padAtZero W j δ).mp h)

namespace PersistenceDiagramRectangle

private def translateOne (R : PersistenceDiagramRectangle) : PersistenceDiagramRectangle :=
  ⟨R.left + 1, R.right + 1, R.bottom + 1, R.top + 1, add_le_add_left R.left_le_right 1,
    add_lt_add_left R.right_lt_bottom 1, add_le_add_left R.bottom_le_top 1⟩

private theorem count_translateOne (R : PersistenceDiagramRectangle) :
    R.translateOne.count (persistencePadAtZero V) = R.count V := by
  unfold count persistenceRectangleCount
  change ((persistenceRank _ (add_le_add_left R.right_lt_bottom.le 1) : ℤ) +
    persistenceRank _ (add_le_add_left ((R.left_le_right.trans R.right_lt_bottom.le).trans
      R.bottom_le_top) 1) -
    persistenceRank _ (add_le_add_left (R.left_le_right.trans R.right_lt_bottom.le) 1) -
    persistenceRank _ (add_le_add_left (R.right_lt_bottom.le.trans R.bottom_le_top) 1)).toNat = _
  rw [persistenceRank_padAtZero_add_one V R.right_lt_bottom.le,
    persistenceRank_padAtZero_add_one V ((R.left_le_right.trans R.right_lt_bottom.le).trans
      R.bottom_le_top),
    persistenceRank_padAtZero_add_one V (R.left_le_right.trans R.right_lt_bottom.le),
    persistenceRank_padAtZero_add_one V (R.right_lt_bottom.le.trans R.bottom_le_top)]

/-- At positive birth, the full finite diagram agrees with the original interior
point multiplicity. -/
theorem persistenceFinitePointMultiplicity_eq_of_pos (hV : IsQTamePersistenceModule V)
    {p : ℝ≥0 × ℝ≥0} (hb : 0 < p.1) (hbd : p.1 < p.2) :
    persistenceFinitePointMultiplicity V p = persistencePointMultiplicity V p := by
  obtain ⟨b, hb₁, hb₂⟩ := exists_between hbd
  obtain ⟨c, hc₁, hc₂⟩ := exists_between hb₂
  have hd : p.2 < p.2 + 1 := lt_add_of_pos_right _ (by norm_num)
  obtain ⟨R, hR, hRm⟩ := exists_count_eq_persistencePointMultiplicity V
    (show ∃ R : PersistenceDiagramRectangle, R.Contains p from ⟨⟨0, b, c, p.2 + 1, zero_le, hc₁, hc₂.le.trans hd.le⟩,
      hb, hb₁, hc₂, hd⟩)
  let q : ℝ≥0 × ℝ≥0 := (p.1 + 1, p.2 + 1)
  have hq : R.translateOne.Contains q :=
    ⟨add_lt_add_left hR.1 1, add_lt_add_left hR.2.1 1, add_lt_add_left hR.2.2.1 1,
      add_lt_add_left hR.2.2.2 1⟩
  change persistencePointMultiplicity (persistencePadAtZero V) q = persistencePointMultiplicity V p
  apply le_antisymm
  · have hle := persistencePointMultiplicity_le_count (persistencePadAtZero V) hq
    rwa [count_translateOne, hRm] at hle
  · obtain ⟨S, hS, hSm, hSl, _, _, _⟩ := exists_nested_count_eq_persistencePointMultiplicity
      (persistencePadAtZero V) hV.padAtZero hq
    have hl : 1 ≤ S.left := (le_add_of_nonneg_left zero_le : 1 ≤ R.left + 1).trans hSl
    have hr := hl.trans S.left_le_right
    have hc := hr.trans S.right_lt_bottom.le
    have ht := hc.trans S.bottom_le_top
    let T : PersistenceDiagramRectangle :=
      ⟨S.left - 1, S.right - 1, S.bottom - 1, S.top - 1,
        tsub_le_tsub_right S.left_le_right 1, tsub_lt_tsub_right_of_le hr S.right_lt_bottom,
        tsub_le_tsub_right S.bottom_le_top 1⟩
    have hTS : T.translateOne = S := by
      cases S
      simp only [T, translateOne, PersistenceDiagramRectangle.mk.injEq]
      exact ⟨tsub_add_cancel_of_le hl, tsub_add_cancel_of_le hr, tsub_add_cancel_of_le hc,
        tsub_add_cancel_of_le ht⟩
    have hT : T.Contains p := by
      have h₁ := tsub_lt_tsub_right_of_le hl hS.1
      have h₂ := tsub_lt_tsub_right_of_le (le_add_of_nonneg_left (zero_le : 0 ≤ p.1)) hS.2.1
      have h₃ := tsub_lt_tsub_right_of_le hc hS.2.2.1
      have h₄ := tsub_lt_tsub_right_of_le (le_add_of_nonneg_left (zero_le : 0 ≤ p.2)) hS.2.2.2
      have hw := And.intro h₁ (And.intro h₂ (And.intro h₃ h₄))
      simpa only [Contains, T, add_tsub_cancel_right, q] using hw
    have hcount := count_translateOne V T
    rw [hTS, hSm] at hcount
    rw [hcount]
    exact persistencePointMultiplicity_le_count V hT

/-- The count with first birth cell `[0,b]` and death range `(c,d]`. -/
def persistenceRectangleCountFromZero {b c d : ℝ≥0} (hbc : b < c) (hcd : c ≤ d) : ℕ :=
  persistenceRank V hbc.le - persistenceRank V (hbc.le.trans hcd)

private def translateFromZero {b c d : ℝ≥0} (hbc : b < c) (hcd : c ≤ d) :
    PersistenceDiagramRectangle :=
  ⟨1 / 2, b + 1, c + 1, d + 1, (by norm_num : (1 / 2 : ℝ≥0) ≤ 1).trans
    (le_add_of_nonneg_left zero_le), add_lt_add_left hbc 1, add_le_add_left hcd 1⟩

private theorem count_translateFromZero {b c d : ℝ≥0} (hbc : b < c) (hcd : c ≤ d) :
    (translateFromZero hbc hcd).count (persistencePadAtZero V) =
      persistenceRectangleCountFromZero V hbc hcd := by
  unfold count persistenceRectangleCount persistenceRectangleCountFromZero
  have ha (t : ℝ≥0) : (1 / 2 : ℝ≥0) ≤ t + 1 :=
    (by norm_num : (1 / 2 : ℝ≥0) ≤ 1).trans (le_add_of_nonneg_left zero_le)
  change ((persistenceRank (persistencePadAtZero V) (add_le_add_left hbc.le 1) : ℤ) +
    persistenceRank (persistencePadAtZero V) (ha d) - persistenceRank (persistencePadAtZero V) (ha c) -
    persistenceRank (persistencePadAtZero V) (add_le_add_left (hbc.le.trans hcd) 1)).toNat = _
  rw [persistenceRank_padAtZero_add_one V hbc.le,
    persistenceRank_padAtZero_of_lt V (ha d) (by norm_num),
    persistenceRank_padAtZero_of_lt V (ha c) (by norm_num),
    persistenceRank_padAtZero_add_one V (hbc.le.trans hcd)]
  omega

private theorem count_toFromZero (R : PersistenceDiagramRectangle)
    (hl : R.left < 1) (hr : 1 ≤ R.right) :
    R.count (persistencePadAtZero V) =
      persistenceRectangleCountFromZero V (tsub_lt_tsub_right_of_le hr R.right_lt_bottom)
        (tsub_le_tsub_right R.bottom_le_top 1) := by
  unfold count persistenceRectangleCount persistenceRectangleCountFromZero
  rw [persistenceRank_padAtZero_of_le V R.right_lt_bottom.le hr,
    persistenceRank_padAtZero_of_lt V ((R.left_le_right.trans R.right_lt_bottom.le).trans
      R.bottom_le_top) hl,
    persistenceRank_padAtZero_of_lt V (R.left_le_right.trans R.right_lt_bottom.le) hl,
    persistenceRank_padAtZero_of_le V (R.right_lt_bottom.le.trans R.bottom_le_top) hr]
  omega

/-- Birth-zero multiplicity is the least rank count of a separated first birth cell
containing the endpoint in the interior of its death range. -/
theorem isLeast_persistenceFinitePointMultiplicity_birth_zero {t : ℝ≥0} (ht : 0 < t) :
    IsLeast {n : ℕ | ∃ (b c d : ℝ≥0) (hbc : b < c) (hcd : c ≤ d),
      0 < b ∧ c < t ∧ t < d ∧ persistenceRectangleCountFromZero V hbc hcd = n}
      (persistenceFinitePointMultiplicity V (0, t)) := by
  let p : ℝ≥0 × ℝ≥0 := (1, t + 1)
  have hpt : p.1 < p.2 := by exact lt_add_of_pos_left 1 ht
  obtain ⟨b, hb, hb'⟩ := exists_between hpt
  obtain ⟨c, hc, hc'⟩ := exists_between hb'
  have hd : p.2 < p.2 + 1 := lt_add_of_pos_right _ (by norm_num)
  let R : PersistenceDiagramRectangle := ⟨1 / 2, b, c, p.2 + 1,
    (by norm_num : (1 / 2 : ℝ≥0) ≤ 1).trans hb.le, hc, hc'.le.trans hd.le⟩
  obtain ⟨S, hS, he⟩ := exists_count_eq_persistencePointMultiplicity (persistencePadAtZero V)
    (show ∃ R : PersistenceDiagramRectangle, R.Contains p from ⟨R, by norm_num [R, p], hb, hc', hd⟩)
  constructor
  · refine ⟨S.right - 1, S.bottom - 1, S.top - 1,
      tsub_lt_tsub_right_of_le hS.2.1.le S.right_lt_bottom,
      tsub_le_tsub_right S.bottom_le_top 1, tsub_pos_of_lt hS.2.1, ?_, ?_, ?_⟩
    · have hleft := tsub_lt_tsub_right_of_le
        (hS.2.1.le.trans S.right_lt_bottom.le) hS.2.2.1
      simpa [p] using hleft
    · have hright := tsub_lt_tsub_right_of_le (le_add_of_nonneg_left (zero_le : 0 ≤ t))
        hS.2.2.2
      simpa [p] using hright
    · rw [← count_toFromZero V S hS.1 hS.2.1.le]
      simpa only [persistenceFinitePointMultiplicity, Prod.fst, Prod.snd, zero_add, p] using he
  · rintro n ⟨b', c', d', hbc, hcd, hb₀, hct, htd, rfl⟩
    let T := translateFromZero hbc hcd
    have hT : T.Contains p := ⟨by norm_num [T, translateFromZero, p],
      lt_add_of_pos_left 1 hb₀, add_lt_add_left hct 1, add_lt_add_left htd 1⟩
    have hle := persistencePointMultiplicity_le_count (persistencePadAtZero V) hT
    rw [show T.count (persistencePadAtZero V) = _ from count_translateFromZero V hbc hcd] at hle
    simpa only [persistenceFinitePointMultiplicity, Prod.fst, Prod.snd, zero_add, p] using hle

private theorem count_eq_card_paddedLabels (hV : IsQTamePersistenceModule V)
    (R : PersistenceDiagramRectangle) (hl : 0 < R.left)
    (hb : ∀ j : PersistenceFiniteDiagramLabel V, j.1.val ∈ R.closedRectangle →
      R.Contains j.1.val) :
    R.count (persistencePadAtZero V) =
      Nat.card {j : PersistenceFiniteDiagramLabel V // j.1.val ∈ R.closedRectangle} := by
  let W := persistencePadAtZero V
  let S := R.pointSupport W
  let hS : S.Finite := R.finite_pointSupport hV.padAtZero hl
  let e : {j : PersistenceFiniteDiagramLabel V // j.1.val ∈ R.closedRectangle} ≃
      (Σ p : S, Fin (persistencePointMultiplicity W p.val)) :=
    { toFun j := ⟨⟨j.1.1.val, j.2, j.1.1.property⟩, j.1.2⟩
      invFun j := ⟨⟨⟨j.1.val, j.1.property.2⟩, j.2⟩, j.1.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let := hS.fintype
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [Nat.card_fin]
  have h := R.count_eq_sum_persistencePointMultiplicity hV.padAtZero hl
    (by intro p hp; exact hb ⟨⟨p, hp.2⟩, ⟨0, hp.2⟩⟩ hp.1)
  rw [h]
  exact Finset.sum_subtype hS.toFinset (fun _ => hS.mem_toFinset) (persistencePointMultiplicity W)

/-- A separated rectangle whose boundary avoids diagram points counts its finite diagram labels. -/
theorem count_eq_card_persistenceFiniteDiagramLabels (hV : IsQTamePersistenceModule V)
    (R : PersistenceDiagramRectangle)
    (hborder : ∀ j : PersistenceFiniteDiagramLabel V,
      persistenceFiniteDiagramPoint V j ∈ R.closedRectangle →
      R.Contains (persistenceFiniteDiagramPoint V j)) :
    R.count V =
      Nat.card {j : PersistenceFiniteDiagramLabel V //
        persistenceFiniteDiagramPoint V j ∈ R.closedRectangle} := by
  have hle (j : PersistenceFiniteDiagramLabel V) :
      j.1.val ∈ R.translateOne.closedRectangle ↔
        persistenceFiniteDiagramPoint V j ∈ R.closedRectangle := by
    obtain ⟨hb, hd⟩ := persistenceFiniteDiagramPoint_add_one V j
    change (R.left + 1 ≤ j.1.val.1 ∧ j.1.val.1 ≤ R.right + 1) ∧
      R.bottom + 1 ≤ j.1.val.2 ∧ j.1.val.2 ≤ R.top + 1 ↔
      (R.left ≤ (persistenceFiniteDiagramPoint V j).1 ∧
        (persistenceFiniteDiagramPoint V j).1 ≤ R.right) ∧
      R.bottom ≤ (persistenceFiniteDiagramPoint V j).2 ∧
        (persistenceFiniteDiagramPoint V j).2 ≤ R.top
    rw [← hb, ← hd]
    simp [add_le_add_iff_right]
  have hcount := count_eq_card_paddedLabels V hV R.translateOne
    (zero_lt_one.trans_le (le_add_of_nonneg_left zero_le)) (by
      intro j hj
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hborder j ((hle j).mp hj)
      obtain ⟨hb, hd⟩ := persistenceFiniteDiagramPoint_add_one V j
      change R.left + 1 < j.1.val.1 ∧ j.1.val.1 < R.right + 1 ∧
        R.bottom + 1 < j.1.val.2 ∧ j.1.val.2 < R.top + 1
      rw [← hb, ← hd]
      exact ⟨add_lt_add_left h₁ 1, add_lt_add_left h₂ 1, add_lt_add_left h₃ 1,
        add_lt_add_left h₄ 1⟩)
  rw [count_translateOne] at hcount
  exact hcount.trans (Nat.card_congr (Equiv.subtypeEquivRight hle))

/-- The first birth cell counts finite diagram points born at or above zero.
The upper birth edge and both death edges are assumed to avoid diagram points. -/
theorem countFromZero_eq_card_persistenceFiniteDiagramLabels
    (hV : IsQTamePersistenceModule V) {b c d : ℝ≥0} (hbc : b < c) (hcd : c ≤ d)
    (hborder : ∀ j : PersistenceFiniteDiagramLabel V,
      (persistenceFiniteDiagramPoint V j).1 ≤ b → c ≤ (persistenceFiniteDiagramPoint V j).2 →
      (persistenceFiniteDiagramPoint V j).2 ≤ d →
      (persistenceFiniteDiagramPoint V j).1 < b ∧ c < (persistenceFiniteDiagramPoint V j).2 ∧
        (persistenceFiniteDiagramPoint V j).2 < d) :
    persistenceRectangleCountFromZero V hbc hcd =
      Nat.card {j : PersistenceFiniteDiagramLabel V //
        (persistenceFiniteDiagramPoint V j).1 ≤ b ∧ c ≤ (persistenceFiniteDiagramPoint V j).2 ∧
          (persistenceFiniteDiagramPoint V j).2 ≤ d} := by
  let R := translateFromZero hbc hcd
  have hle (j : PersistenceFiniteDiagramLabel V) :
      j.1.val ∈ R.closedRectangle ↔
        (persistenceFiniteDiagramPoint V j).1 ≤ b ∧ c ≤ (persistenceFiniteDiagramPoint V j).2 ∧
          (persistenceFiniteDiagramPoint V j).2 ≤ d := by
    obtain ⟨hb, hd⟩ := persistenceFiniteDiagramPoint_add_one V j
    have hleft : (1 / 2 : ℝ≥0) ≤ j.1.val.1 :=
      (by norm_num : (1 / 2 : ℝ≥0) ≤ 1).trans (finiteDiagram_shifted_birth_ge_one V j)
    change ((1 / 2 : ℝ≥0) ≤ j.1.val.1 ∧ j.1.val.1 ≤ b + 1) ∧
      c + 1 ≤ j.1.val.2 ∧ j.1.val.2 ≤ d + 1 ↔ _
    simp only [hleft, true_and]
    rw [← hb, ← hd]
    simp [add_le_add_iff_right]
  have hcount := count_eq_card_paddedLabels V hV R (by norm_num [R, translateFromZero]) (by
    intro j hj
    obtain ⟨h₁, h₂, h₃⟩ := (hle j).mp hj
    obtain ⟨h₁', h₂', h₃'⟩ := hborder j h₁ h₂ h₃
    obtain ⟨hb, hd⟩ := persistenceFiniteDiagramPoint_add_one V j
    have hleft : (1 / 2 : ℝ≥0) < j.1.val.1 :=
      (by norm_num : (1 / 2 : ℝ≥0) < 1).trans_le (finiteDiagram_shifted_birth_ge_one V j)
    change (1 / 2 : ℝ≥0) < j.1.val.1 ∧ j.1.val.1 < b + 1 ∧
      c + 1 < j.1.val.2 ∧ j.1.val.2 < d + 1
    refine ⟨hleft, ?_⟩
    rw [← hb, ← hd]
    exact ⟨add_lt_add_left h₁' 1, add_lt_add_left h₂' 1, add_lt_add_left h₃' 1⟩)
  change (translateFromZero hbc hcd).count _ = _ at hcount
  rw [count_translateFromZero] at hcount
  exact hcount.trans (Nat.card_congr (Equiv.subtypeEquivRight hle))

end PersistenceDiagramRectangle
end MetricReconstruction
