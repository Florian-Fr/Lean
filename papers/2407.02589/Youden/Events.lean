module
public import Youden.Defs
@[expose] public section
noncomputable section
namespace Youden
open MeasureTheory Set
open scoped ENNReal

theorem measurableSet_above_eq {n : ℕ} (A : Finset (Fin n)) :
    MeasurableSet {z : Fin n → ℝ | above z = A} := by
  classical
  have hm : Measurable (fun z : Fin n → ℝ => (∑ j, z j) / n) :=
    (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i).div_const _
  have he (i : Fin n) : MeasurableSet {z : Fin n → ℝ | i ∈ above z} := by
    simpa [above] using measurableSet_lt hm (measurable_pi_apply i)
  have eq : {z : Fin n → ℝ | above z = A} =
      ⋂ i, if i ∈ A then {z | i ∈ above z} else {z | i ∈ above z}ᶜ := by
    ext z
    rw [mem_iInter]
    constructor
    · intro h i
      change above z = A at h
      by_cases hi : i ∈ A <;> simp [hi, h]
    · intro h
      apply Finset.ext
      intro i
      specialize h i
      by_cases hi : i ∈ A <;> simpa [hi] using h
  rw [eq]
  apply MeasurableSet.iInter
  intro i
  split
  · exact he i
  · exact (he i).compl

theorem measurableSet_card_above (n k : ℕ) : MeasurableSet {z : Fin n → ℝ | (above z).card = k} := by
  classical
  have eq : {z : Fin n → ℝ | (above z).card = k} =
      ⋃ A : {A : Finset (Fin n) // A.card = k}, {z | above z = A.val} := by
    ext z
    exact ⟨fun hz => mem_iUnion.mpr ⟨⟨above z,hz⟩,rfl⟩, fun hz => by
      obtain ⟨A,hA⟩ := mem_iUnion.mp hz
      exact (congrArg Finset.card hA).trans A.property⟩
  rw [eq]
  exact MeasurableSet.iUnion fun A => measurableSet_above_eq A.val

/-- The two cardinalities are distinct unless the partition is balanced. -/
theorem measure_min_card {n k : ℕ} (hk : 2*k < n) :
    gaussSamples n {z | min (above z).card (n-(above z).card) = k} =
      youden n k + youden n (n-k) := by
  let E (j : ℕ) := {z : Fin n → ℝ | (above z).card = j}
  have eq : {z : Fin n → ℝ | min (above z).card (n-(above z).card) = k} = E k ∪ E (n-k) := by
    ext z
    have hcard := (above z).card_le_univ
    simp only [Fintype.card_fin] at hcard
    change min _ _ = k ↔ _ = k ∨ _ = n-k
    omega
  have disj : Disjoint (E k) (E (n-k)) := by
    apply Set.disjoint_left.mpr
    intro z h₁ h₂
    change (above z).card = k at h₁
    change (above z).card = n-k at h₂
    omega
  rw [eq, measure_union disj (measurableSet_card_above n _)]
  rfl

theorem measure_min_card_mid {n k : ℕ} (hk : 2*k = n) :
    gaussSamples n {z | min (above z).card (n-(above z).card) = k} = youden n k := by
  apply congrArg (gaussSamples n)
  ext z
  change min (above z).card (n - (above z).card) = k ↔ (above z).card = k
  have hcard := (above z).card_le_univ
  simp only [Fintype.card_fin] at hcard
  omega

end Youden
