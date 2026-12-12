module
public import Youden.Events
@[expose] public section
noncomputable section
namespace Youden
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

/-- Coordinate relabeling preserves the law of the set above the sample mean. -/
theorem singleton_mass_eq {n : ℕ} (i j : Fin n) :
    (gaussSamples n).real {z | above z = {i}} = (gaussSamples n).real {z | above z = {j}} := by
  classical
  let e := Equiv.swap i j
  let T := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e
  have hp : MeasurePreserving T (gaussSamples n) (gaussSamples n) :=
    measurePreserving_piCongrLeft (fun _ => gaussianReal 0 1) e
  have coord (z : Fin n → ℝ) (l : Fin n) : T z (e l) = z l :=
    MeasurableEquiv.piCongrLeft_apply_apply _ _ _
  have mean (z : Fin n → ℝ) : ∑ l, T z l = ∑ l, z l := by
    rw [← Equiv.sum_comp e (T z)]
    simp only [coord]
  have mem (z : Fin n → ℝ) (l : Fin n) : e l ∈ above (T z) ↔ l ∈ above z := by
    simp only [above, Finset.mem_filter, Finset.mem_univ, true_and, mean, coord]
  have pre : T ⁻¹' {z | above z = {j}} = {z | above z = {i}} := by
    ext z
    change above (T z) = {j} ↔ above z = {i}
    have he : e i = j := Equiv.swap_apply_left _ _
    constructor
    · intro h
      ext l
      rw [← mem, h]
      simp [← he]
    · intro h
      ext l
      obtain ⟨a, rfl⟩ := e.surjective l
      rw [mem, h]
      simp [← he]
  exact congrArg ENNReal.toReal (pre ▸ hp.measure_preimage (measurableSet_above_eq {j}).nullMeasurableSet)

theorem one_above_mass {n : ℕ} (j : Fin n) :
    (youden n 1).toReal = n * (gaussSamples n).real {z | above z = {j}} := by
  classical
  have : IsProbabilityMeasure (gaussSamples n) := by unfold gaussSamples; infer_instance
  let S (i : Fin n) := {z : Fin n → ℝ | above z = {i}}
  have eq : {z : Fin n → ℝ | (above z).card = 1} = ⋃ i, S i := by
    ext z
    rw [mem_iUnion]; exact Finset.card_eq_one
  have disj : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    exact hij (Finset.singleton_injective (hi.symm.trans hj))
  change (gaussSamples n).real _ = _
  rw [eq, measureReal_iUnion_fintype disj (fun i => measurableSet_above_eq {i})]
  calc
    _ = ∑ _i : Fin n, (gaussSamples n).real (S j) :=
      Finset.sum_congr rfl fun i _ => singleton_mass_eq i j
    _ = _ := by simp [S]

theorem one_above_integral_event (d : ℕ)
    (hnt : ∀ᵐ z ∂gaussSamples (d+2), ∀ i, z i ≠ (∑ j, z j) / ((d+2:ℕ):ℝ)) :
    (youden (d+2) 1).toReal = ((d+2:ℕ):ℝ) * (gaussSamples (d+2)).real
      {z | ∀ i : Fin (d+1), z i.castSucc < (∑ j, z j) / ((d+2:ℕ):ℝ)} := by
  rw [one_above_mass (Fin.last (d+1))]
  congr 1
  apply measureReal_congr
  filter_upwards [hnt] with z hz
  let m := (∑ j, z j) / ((d+2:ℕ):ℝ)
  have spec (i) : i ∈ above z ↔ m < z i := by simp only [above, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  constructor
  · intro h i
    have hn : ¬ m < z i.castSucc := fun ht => i.castSucc_ne_last (Finset.mem_singleton.mp (h ▸ (spec _).mpr ht))
    exact lt_of_le_of_ne (le_of_not_gt hn) (hz _)
  · intro h
    have pos : m < z (Fin.last (d+1)) := by
      by_contra! neg
      have lower (i) : z i < m := Fin.lastCases (lt_of_le_of_ne neg (hz _)) h i
      have bad := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty (fun i _ => lower i)
      have hd : ((d+2:ℕ) : ℝ) ≠ 0 := by positivity
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at bad
      change (∑ i, z i) < ((d+2:ℕ):ℝ)*((∑ i, z i)/((d+2:ℕ):ℝ)) at bad
      field_simp at bad
      exact lt_irrefl _ bad
    ext i
    induction i using Fin.lastCases with
    | last => simp [spec, pos]
    | cast i => simp only [spec, Finset.mem_singleton, i.castSucc_ne_last, iff_false, not_lt]; exact (h i).le

end Youden
