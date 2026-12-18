module

public import MetricReconstruction.PersistenceTameGridCount
public import MetricReconstruction.PersistenceTameMatchingComposition

import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

/-!
# Matching finite grid samples to the canonical persistence diagram
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Set
open scoped NNReal ENNReal BigOperators

namespace MetricReconstruction

variable {k : Type*} [Field k] {V : ℝ≥0 ⥤ ModuleCat k}

/-- A clean grid has no positive-multiplicity point on a grid line. -/
def PersistenceDiagramGridClean (V : ℝ≥0 ⥤ ModuleCat k) (δ : ℝ≥0) : Prop :=
  ∀ p : ℝ≥0 × ℝ≥0, 0 < persistencePointMultiplicity V p →
    ∀ n : ℕ, p.1 ≠ n * δ ∧ p.2 ≠ n * δ

private theorem countable_persistencePointSupport (hV : IsQTamePersistenceModule V) :
    {p | 0 < persistencePointMultiplicity V p}.Countable := by
  let W (B D n : ℕ) := {p : ℝ≥0 × ℝ≥0 | p.1 ≤ (B : ℝ≥0) ∧ p.2 ≤ (D : ℝ≥0) ∧
    p.1 + 1 / (n + 1 : ℕ) ≤ p.2 ∧ 0 < persistencePointMultiplicity V p}
  have hW (B D n : ℕ) : (W B D n).Finite :=
    finite_positive_persistencePointMultiplicity_in_window V hV B D (by positivity)
  refine (countable_iUnion (fun B => countable_iUnion (fun D => countable_iUnion (fun n =>
    (hW B D n).countable)))).mono ?_
  intro p hp
  have hlt := (persistencePointMultiplicity_pos_imp V hp).2
  have hdiff : 0 < p.2 - p.1 := tsub_pos_of_lt hlt
  obtain ⟨B, hB⟩ := exists_nat_gt p.1
  obtain ⟨D, hD⟩ := exists_nat_gt p.2
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (p.2 - p.1))
  have hn' : 1 / (p.2 - p.1) ≤ (n + 1 : ℕ) :=
    hn.le.trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hn'' : 1 / ((n + 1 : ℕ) : ℝ≥0) ≤ p.2 - p.1 :=
    (div_le_iff₀ (by positivity)).mpr (by
      rw [mul_comm]
      exact (div_le_iff₀ hdiff).mp hn')
  exact mem_iUnion.mpr ⟨B, mem_iUnion.mpr ⟨D, mem_iUnion.mpr ⟨n, hB.le, hD.le,
    (add_le_add le_rfl hn'').trans_eq (add_tsub_cancel_of_le hlt.le), hp⟩⟩⟩

/-- There are clean grids of arbitrarily small positive spacing. -/
theorem exists_persistenceDiagramGridClean_lt (hV : IsQTamePersistenceModule V)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ < ε ∧ PersistenceDiagramGridClean V δ := by
  let S := {p | 0 < persistencePointMultiplicity V p}
  let f (n : ℕ) (p : ℝ≥0 × ℝ≥0) : ℝ := (p.1 : ℝ) / (n + 1 : ℕ)
  let g (n : ℕ) (p : ℝ≥0 × ℝ≥0) : ℝ := (p.2 : ℝ) / (n + 1 : ℕ)
  let bad := ⋃ n : ℕ, f n '' S ∪ g n '' S
  have hS : S.Countable := countable_persistencePointSupport hV
  have hbad : bad.Countable := countable_iUnion fun n => (hS.image (f n)).union (hS.image (g n))
  have hnot : ¬ Ioo (0 : ℝ) ε ⊆ bad := fun h =>
    (NNReal.coe_pos.mpr hε).not_ge (Cardinal.Real.Ioo_countable_iff.mp (hbad.mono h))
  obtain ⟨δ, hδε, hδbad⟩ := not_subset.mp hnot
  let d : ℝ≥0 := ⟨δ, hδε.1.le⟩
  refine ⟨d, NNReal.coe_pos.mp hδε.1, NNReal.coe_lt_coe.mp hδε.2, ?_⟩
  intro p hp n
  by_cases hn : n = 0
  · subst n
    have hpos := persistencePointMultiplicity_pos_imp V hp
    simp only [Nat.cast_zero, zero_mul]
    exact ⟨hpos.1.ne', (hpos.1.trans hpos.2).ne'⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    refine ⟨?_, ?_⟩
    · intro he
      apply hδbad
      refine mem_iUnion.mpr ⟨m, Or.inl ⟨p, hp, ?_⟩⟩
      change (p.1 : ℝ) / (m + 1 : ℕ) = (d : ℝ)
      rw [he, NNReal.coe_mul, NNReal.coe_natCast, mul_comm]
      exact mul_div_cancel_right₀ _ (by positivity)
    · intro he
      apply hδbad
      refine mem_iUnion.mpr ⟨m, Or.inr ⟨p, hp, ?_⟩⟩
      change (p.2 : ℝ) / (m + 1 : ℕ) = (d : ℝ)
      rw [he, NNReal.coe_mul, NNReal.coe_natCast, mul_comm]
      exact mul_div_cancel_right₀ _ (by positivity)

namespace PersistenceDiagramRectangle

private def labelsEquiv {R : PersistenceDiagramRectangle} {s : Finset (ℝ≥0 × ℝ≥0)}
    (hs : ∀ p, p ∈ s ↔ p ∈ R.pointSupport V)
    (hborder : ∀ p ∈ R.pointSupport V, R.Contains p) :
    {a : PersistenceInteriorDiagramLabel V // R.Contains a.1.val} ≃
      Σ p : s, Fin (persistencePointMultiplicity V p.val) where
  toFun a := ⟨⟨a.val.1.val, (hs _).mpr
    ⟨⟨⟨a.property.1.le, a.property.2.1.le⟩, a.property.2.2.1.le, a.property.2.2.2.le⟩,
      a.val.1.property⟩⟩, a.val.2⟩
  invFun a := ⟨⟨⟨a.1.val, ((hs _).mp a.1.property).2⟩, a.2⟩,
    hborder _ ((hs _).mp a.1.property)⟩
  left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

/-- The count of a separated rectangle with positive left edge and no
positive multiplicity on its boundary is the number of its canonical labels. -/
theorem count_eq_natCard_interiorLabels (R : PersistenceDiagramRectangle)
    (hV : IsQTamePersistenceModule V) (hleft : 0 < R.left)
    (hborder : ∀ p ∈ R.pointSupport V, R.Contains p) :
    R.count V = Nat.card {a : PersistenceInteriorDiagramLabel V // R.Contains a.1.val} := by
  classical
  let e := labelsEquiv (fun _ => (R.finite_pointSupport hV hleft).mem_toFinset) hborder
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [Nat.card_fin, Finset.sum_coe_sort]
  exact R.count_eq_sum_persistencePointMultiplicity hV hleft hborder

theorem finite_interiorLabels (R : PersistenceDiagramRectangle)
    (hV : IsQTamePersistenceModule V) (hleft : 0 < R.left)
    (hborder : ∀ p ∈ R.pointSupport V, R.Contains p) :
    Finite {a : PersistenceInteriorDiagramLabel V // R.Contains a.1.val} := by
  classical
  let e := labelsEquiv (fun _ => (R.finite_pointSupport hV hleft).mem_toFinset) hborder
  exact Finite.of_injective e e.injective

end PersistenceDiagramRectangle

private theorem gridPoint_succ (δ : ℝ≥0) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ≥0) * δ = (n : ℝ≥0) * δ + δ := by push_cast; ring

private theorem gridFloor_eq {δ x : ℝ≥0} (hδ : 0 < δ) {n : ℕ}
    (h₁ : (n : ℝ≥0) * δ ≤ x) (h₂ : x < (n + 1 : ℕ) * δ) : Nat.floor (x / δ) = n :=
  (Nat.le_of_lt_succ ((Nat.floor_lt zero_le).mpr ((div_lt_iff₀ hδ).mpr h₂))).antisymm
    (Nat.le_floor ((le_div_iff₀ hδ).mpr h₁))

private theorem in_grid_bin {δ x : ℝ≥0} (hδ : 0 < δ) :
    ((Nat.floor (x / δ) : ℕ) : ℝ≥0) * δ ≤ x ∧
      x < (Nat.floor (x / δ) + 1 : ℕ) * δ :=
  ⟨(le_div_iff₀ hδ).mp (Nat.floor_le zero_le), (div_lt_iff₀ hδ).mp
    (by simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (x / δ))⟩

private abbrev GridCellIndex := {p : ℕ × ℕ // 0 < p.1 ∧ p.1 < p.2}

private def gridCell {δ : ℝ≥0} (hδ : 0 < δ) (p : GridCellIndex) : PersistenceDiagramRectangle :=
  persistenceShiftImageGridCell hδ p.val.1 p.val.2 p.property.2

private theorem gridCell_clean {δ : ℝ≥0} (hδ : 0 < δ)
    (hc : PersistenceDiagramGridClean V δ) (p : GridCellIndex) :
    ∀ x ∈ (gridCell hδ p).pointSupport V, (gridCell hδ p).Contains x := by
  rintro x ⟨⟨⟨hl, hr⟩, hb, ht⟩, hx⟩
  exact ⟨lt_of_le_of_ne hl (hc x hx p.val.1).1.symm,
    lt_of_le_of_ne hr (hc x hx (p.val.1 + 1)).1,
    lt_of_le_of_ne hb (hc x hx (p.val.2 + 1)).2.symm,
    lt_of_le_of_ne ht (hc x hx (p.val.2 + 2)).2⟩

private theorem gridCell_injective {δ : ℝ≥0} (hδ : 0 < δ) {p q : GridCellIndex}
    {x : ℝ≥0 × ℝ≥0} (hp : (gridCell hδ p).Contains x) (hq : (gridCell hδ q).Contains x) : p = q := by
  apply Subtype.ext
  exact Prod.ext ((gridFloor_eq hδ hp.1.le hp.2.1).symm.trans (gridFloor_eq hδ hq.1.le hq.2.1))
    (Nat.succ_inj.mp ((gridFloor_eq hδ hp.2.2.1.le hp.2.2.2).symm.trans
      (gridFloor_eq hδ hq.2.2.1.le hq.2.2.2)))

private theorem exists_gridCell_of_long {δ : ℝ≥0} (hδ : 0 < δ)
    (hc : PersistenceDiagramGridClean V δ) (a : PersistenceInteriorDiagramLabel V)
    (hmin : δ ≤ a.1.val.1) (hlong : (persistenceInteriorDiagramBar V a).IsLongAt δ) :
    ∃ p : GridCellIndex, (gridCell hδ p).Contains a.1.val := by
  let i := Nat.floor (a.1.val.1 / δ)
  let d := Nat.floor (a.1.val.2 / δ)
  have hb := in_grid_bin (x := a.1.val.1) hδ
  have hd := in_grid_bin (x := a.1.val.2) hδ
  have hi : 0 < i := by
    by_contra! hn
    have hz : i = 0 := Nat.eq_zero_of_le_zero hn
    exact (not_lt_of_ge hmin) (by simpa [← show i = Nat.floor (a.1.val.1 / δ) from rfl, hz] using hb.2)
  have hlength : a.1.val.1 + (δ + δ) < a.1.val.2 := ENNReal.coe_lt_coe.mp hlong
  have hid : i + 2 ≤ d := by
    apply Nat.le_floor
    apply (le_div_iff₀ hδ).mpr
    calc
      ((i + 2 : ℕ) : ℝ≥0) * δ = (i : ℝ≥0) * δ + (δ + δ) := by push_cast; ring
      _ ≤ a.1.val.1 + (δ + δ) := add_le_add hb.1 le_rfl
      _ ≤ a.1.val.2 := hlength.le
  have hde : d - 1 + 1 = d := by omega
  let p : GridCellIndex := ⟨(i, d - 1), hi, by omega⟩
  refine ⟨p, lt_of_le_of_ne hb.1 (hc a.1.val a.1.property i).1.symm, hb.2, ?_, ?_⟩
  · change ((d - 1 + 1 : ℕ) : ℝ≥0) * δ < a.1.val.2
    rw [hde]
    exact lt_of_le_of_ne hd.1 (hc a.1.val a.1.property d).2.symm
  · change a.1.val.2 < (d - 1 + 2 : ℕ) * δ
    rw [show d - 1 + 2 = d + 1 by omega]
    exact hd.2

/-- On a clean grid, the diagram labels in each separated cell match the
sampled bars indexed by that cell. Long canonical bars belong to such cells. -/
theorem nonempty_persistencePartialMatching_interiorDiagram_gridBarcode
    (hV : IsQTamePersistenceModule V) {J : Type*} [Finite J]
    (bars : J → PersistenceBar) {δ : ℝ≥0} (hδ : 0 < δ) (hc : PersistenceDiagramGridClean V δ)
    (hmin : ∀ a : PersistenceInteriorDiagramLabel V, δ ≤ a.1.val.1)
    (birth death : J → ℕ) (hb : ∀ j, (bars j).birth = (birth j : ℝ≥0) * δ)
    (hd : ∀ j, (bars j).death = (((death j : ℕ) : ℝ≥0) * δ : ℝ≥0))
    (hbirth : ∀ j, 1 < birth j) (hpos : ∀ j, birth j < death j)
    (e : barModule k bars ≅ persistenceUniformGridFloor δ ⋙ persistenceShiftImage V δ) :
    Nonempty (PersistencePartialMatching (persistenceInteriorDiagramBar V) bars δ) := by
  classical
  let A (p : GridCellIndex) := {a : PersistenceInteriorDiagramLabel V // (gridCell hδ p).Contains a.1.val}
  let B (p : GridCellIndex) := {b : J // birth b = p.val.1 + 1 ∧ death b = p.val.2 + 1}
  have he (p : GridCellIndex) : Nonempty (A p ≃ B p) := by
    have hl : 0 < (gridCell hδ p).left := mul_pos (Nat.cast_pos.mpr p.property.1) hδ
    have hbdr := gridCell_clean hδ hc p
    let _ : Finite (A p) := (gridCell hδ p).finite_interiorLabels hV hl hbdr
    exact Finite.card_eq.mp (((gridCell hδ p).count_eq_natCard_interiorLabels hV hl hbdr).symm.trans
      (persistenceShiftImageGridCell_count_eq_natCard hV bars hδ birth death hb hd e
        p.val.1 p.val.2 p.property.2))
  let f (p : GridCellIndex) := (he p).some
  let pairs (a : PersistenceInteriorDiagramLabel V) (b : J) : Prop :=
    ∃ (p : GridCellIndex) (ha : (gridCell hδ p).Contains a.1.val), (f p ⟨a, ha⟩).val = b
  have pairBounds {a b} (h : pairs a b) : (persistenceInteriorDiagramBar V a).CanMatchAt (bars b) δ := by
    obtain ⟨p, ha, rfl⟩ := h
    have hb' := (f p ⟨a, ha⟩).property.1
    have hd' := (f p ⟨a, ha⟩).property.2
    refine ⟨?_, ?_⟩
    · change a.1.val.1 ≤ (bars (f p ⟨a, ha⟩).val).birth + δ ∧
        (bars (f p ⟨a, ha⟩).val).birth ≤ a.1.val.1 + δ
      rw [hb, hb']
      exact ⟨ha.2.1.le.trans le_self_add, (gridPoint_succ δ p.val.1).trans_le (add_le_add ha.1.le le_rfl)⟩
    · change (a.1.val.2 : ℝ≥0∞) ≤ (bars (f p ⟨a, ha⟩).val).death + δ ∧
        (bars (f p ⟨a, ha⟩).val).death ≤ (a.1.val.2 : ℝ≥0∞) + δ
      simp only [hd, hd', ← ENNReal.coe_add, ENNReal.coe_le_coe]
      exact ⟨ha.2.2.2.le.trans_eq (gridPoint_succ δ (p.val.2 + 1)),
        ha.2.2.1.le.trans le_self_add⟩
  refine ⟨{
    pairs := pairs
    leftUnique := ?_
    rightUnique := ?_
    birthBounds := fun h => (pairBounds h).1
    deathBounds := fun h => (pairBounds h).2
    leftDiagonal := ?_
    rightDiagonal := ?_
  }⟩
  · rintro a a' b ⟨p, ha, he₁⟩ ⟨q, ha', he₂⟩
    have hp := (f p ⟨a, ha⟩).property
    have hq := (f q ⟨a', ha'⟩).property
    rw [he₁] at hp
    rw [he₂] at hq
    have hpq : p = q := Subtype.ext (Prod.ext (Nat.succ_inj.mp (hp.1.symm.trans hq.1))
      (Nat.succ_inj.mp (hp.2.symm.trans hq.2)))
    subst q
    exact congrArg Subtype.val ((f p).injective (Subtype.ext (he₁.trans he₂.symm)))
  · rintro a b b' ⟨p, ha, he₁⟩ ⟨q, ha', he₂⟩
    have hpq := gridCell_injective hδ ha ha'
    subst q
    exact he₁.symm.trans he₂
  · intro a hn
    apply le_of_not_gt
    intro hlong
    obtain ⟨p, ha⟩ := exists_gridCell_of_long hδ hc a (hmin a) hlong
    exact hn ⟨(f p ⟨a, ha⟩).val, p, ha, rfl⟩
  · intro b hn
    let p : GridCellIndex := ⟨(birth b - 1, death b - 1), by
      have h₁ := hbirth b
      have h₂ := hpos b
      dsimp
      omega⟩
    have hbp : birth b = p.val.1 + 1 ∧ death b = p.val.2 + 1 := by
      have h₁ := hbirth b
      have h₂ := hpos b
      dsimp [p]
      omega
    let a := (f p).symm ⟨b, hbp⟩
    exact (hn ⟨a.val, p, a.property, congrArg Subtype.val ((f p).apply_symm_apply ⟨b, hbp⟩)⟩).elim

end MetricReconstruction
