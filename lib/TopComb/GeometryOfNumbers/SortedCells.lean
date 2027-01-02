module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.MeasureTheory.Group.Arithmetic
public import TopComb.GeometryOfNumbers.CoordinateShaking

/-!
# Cells of nonincreasing vectors

Let `ι` be finite and linearly ordered. The nonincreasing vectors in `ℝ^ι` are divided into cells by
rounding the coordinates up or down: the cell of a nonincreasing integer vector `q` consists of the
nonincreasing vectors `u` whose rounded coordinates are `q`. The permutations of the coordinates
that fix `q` move the cell to sets that cover the unit cube of `q` and overlap in null sets. So the
volume of the cell is `1 / |Stab q|`, where `|Stab q|` is the number of these permutations.

* `sortedCell r q`: the cell of `q` for the rounding function `r : ℝ → ℤ`;
* `stabCard q`: the number of permutations of `ι` that fix `q`;
* `volume_sortedCell_mul_stabCard`: **the volume of a cell**;
* `exists_antitone_comp_perm`, `comp_perm_eq_of_antitone`: nonincreasing rearrangements.
-/

@[expose] public section

open Set Function MeasureTheory
open scoped ENNReal

namespace TopComb.GeometryOfNumbers

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-! ### Nonincreasing rearrangements -/

/-- Every vector has a nonincreasing rearrangement. -/
theorem exists_antitone_comp_perm {α : Type*} [LinearOrder α] (u : ι → α) :
    ∃ σ : Equiv.Perm ι, Antitone (u ∘ σ) := by
  let e : Fin (Fintype.card ι) ≃o ι := Fintype.orderIsoFinOfCardEq ι rfl
  refine ⟨(e.symm.toEquiv.trans (Tuple.sortDesc (u ∘ e))).trans e.toEquiv, fun i j hij => ?_⟩
  exact Tuple.antitone_sortDesc (u ∘ e) (e.symm.monotone hij)

/-- Two nonincreasing rearrangements of the same vector are equal. -/
theorem comp_perm_eq_of_antitone {α : Type*} [LinearOrder α] {u : ι → α} {σ τ : Equiv.Perm ι}
    (hσ : Antitone (u ∘ σ)) (hτ : Antitone (u ∘ τ)) : u ∘ σ = u ∘ τ := by
  let e : Fin (Fintype.card ι) ≃o ι := Fintype.orderIsoFinOfCardEq ι rfl
  let c (σ : Equiv.Perm ι) : Equiv.Perm (Fin (Fintype.card ι)) :=
    (e.toEquiv.trans σ).trans e.symm.toEquiv
  have h1 (σ : Equiv.Perm ι) : (u ∘ e) ∘ c σ = (u ∘ σ) ∘ e := by
    ext k; simp [c]
  have h2 : (u ∘ e) ∘ c σ = (u ∘ e) ∘ c τ := by
    refine Tuple.unique_antitone ?_ ?_
    · rw [h1]; exact hσ.comp_monotone e.monotone
    · rw [h1]; exact hτ.comp_monotone e.monotone
  rw [h1, h1] at h2
  ext i
  simpa using congrFun h2 (e.symm i)

/-! ### Cells -/

/-- The cell of the integer vector `q`: the nonincreasing vectors `u` with `r (u i) = q i`, where
`r` is a rounding function. -/
def sortedCell (r : ℝ → ℤ) (q : ι → ℤ) : Set (ι → ℝ) := {u | Antitone u ∧ ∀ i, r (u i) = q i}

/-- The number of permutations of the coordinates that fix `q`. -/
def stabCard (q : ι → ℤ) : ℕ := Fintype.card {σ : Equiv.Perm ι // q ∘ σ = q}

theorem stabCard_pos (q : ι → ℤ) : 0 < stabCard q :=
  Fintype.card_pos_iff.2 ⟨⟨1, rfl⟩⟩

/-- If two coordinates of `q` are equal, then at least two permutations fix `q`. -/
theorem two_le_stabCard {q : ι → ℤ} {i j : ι} (hij : i ≠ j) (h : q i = q j) : 2 ≤ stabCard q := by
  rw [stabCard]
  refine Fintype.one_lt_card_iff.2 ⟨⟨1, rfl⟩, ⟨Equiv.swap i j, ?_⟩, fun h1 => hij ?_⟩
  · ext k
    by_cases hi : k = i
    · simp [hi, h]
    · by_cases hj : k = j
      · simp [hj, h]
      · simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  · have h2 := congrArg (fun σ : {σ : Equiv.Perm ι // q ∘ σ = q} => (σ : Equiv.Perm ι) i) h1
    simpa using h2

theorem measurableSet_sortedCell {r : ℝ → ℤ} (hr : Measurable r) (q : ι → ℤ) :
    MeasurableSet (sortedCell r q) := by
  have h1 : IsClosed {u : ι → ℝ | Antitone u} := by
    simp only [Antitone, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply j) (continuous_apply i)
  have h2 : MeasurableSet {u : ι → ℝ | ∀ i, r (u i) = q i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (hr.comp (measurable_pi_apply i)) (measurableSet_singleton (q i))
  exact h1.measurableSet.inter h2

omit [Fintype ι] in
theorem disjoint_sortedCell (r : ℝ → ℤ) {q q' : ι → ℤ} (h : q ≠ q') :
    Disjoint (sortedCell r q) (sortedCell r q') :=
  disjoint_left.2 fun _ hu hu' => h (funext fun i => (hu.2 i).symm.trans (hu'.2 i))

/-- The vectors with two equal coordinates form a null set. -/
theorem volume_setOf_not_injective {ι : Type*} [Fintype ι] :
    volume {u : ι → ℝ | ¬ Injective u} = 0 := by
  classical
  have h1 : {u : ι → ℝ | ¬ Injective u} ⊆ ⋃ i, ⋃ j, ⋃ _ : i ≠ j, {u : ι → ℝ | u i = u j} := by
    intro u hu
    simp only [Injective, not_forall, Set.mem_ofPred_eq] at hu
    obtain ⟨i, j, hij, hne⟩ := hu
    simp only [mem_iUnion]
    exact ⟨i, j, hne, hij⟩
  refine measure_mono_null h1 (measure_iUnion_null fun i => measure_iUnion_null fun j =>
    measure_iUnion_null fun hij => ?_)
  have h2 : MeasurableSet {u : ι → ℝ | u i = u j} :=
    measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
  refine le_antisymm ?_ zero_le
  refine (volume_le_of_fibers h2 MeasurableSet.empty i fun x => ?_).trans_eq measure_empty
  have h3 : coordFiber i {u : ι → ℝ | u i = u j} x ⊆ {x j} := fun t ht => by
    simpa [coordFiber, hij.symm] using ht
  rw [measure_mono_null h3 (measure_singleton _)]
  exact zero_le

/-- **The volume of a cell.** For a monotone rounding function `r` whose level sets have measure `1`
and a nonincreasing integer vector `q`, the volume of the cell of `q` times the number of
permutations that fix `q` is `1`. -/
theorem volume_sortedCell_mul_stabCard {r : ℝ → ℤ} (hr : Monotone r)
    (hr1 : ∀ k, volume (r ⁻¹' {k}) = 1) {q : ι → ℤ} (hq : Antitone q) :
    volume (sortedCell r q) * stabCard q = 1 := by
  set G := {σ : Equiv.Perm ι // q ∘ σ = q}
  let T (σ : G) : Set (ι → ℝ) := {u | u ∘ (σ : Equiv.Perm ι) ∈ sortedCell r q}
  have hmeas : MeasurableSet (sortedCell r q) := measurableSet_sortedCell hr.measurable q
  have hpres (σ : Equiv.Perm ι) : MeasurePreserving (fun u : ι → ℝ => u ∘ σ) volume volume :=
    volume_preserving_arrowCongr' σ.symm (MeasurableEquiv.refl ℝ) (.id _)
  have hT (σ : G) : volume (T σ) = volume (sortedCell r q) :=
    (hpres σ).measure_preimage hmeas.nullMeasurableSet
  have hTm (σ : G) : MeasurableSet (T σ) := (hpres σ).measurable hmeas
  let Q : Set (ι → ℝ) := Set.univ.pi fun i => r ⁻¹' {q i}
  have hQ : volume Q = 1 := by rw [volume_pi_pi]; simp [hr1]
  have hsub (σ : G) : T σ ⊆ Q := fun u hu i _ => by
    have h1 := hu.2 ((σ : Equiv.Perm ι).symm i)
    have h2 := congrFun σ.2 ((σ : Equiv.Perm ι).symm i)
    simp only [comp_apply, Equiv.apply_symm_apply] at h1 h2
    rw [mem_preimage, h1, mem_singleton_iff, h2]
  have hcov : Q ⊆ ⋃ σ, T σ := fun u hu => by
    obtain ⟨σ, hσ⟩ := exists_antitone_comp_perm u
    have h1 : r ∘ u = q := funext fun i => hu i trivial
    have h2 : q ∘ σ = q := by
      have h3 : Antitone (q ∘ σ) := by rw [← h1]; exact hr.comp_antitone hσ
      exact comp_perm_eq_of_antitone (σ := σ) (τ := 1) h3 hq
    refine mem_iUnion.2 ⟨⟨σ, h2⟩, hσ, fun i => ?_⟩
    have h3 := congrFun h1 (σ i)
    have h4 := congrFun h2 i
    exact h3.trans h4
  have hdisj : Pairwise (AEDisjoint volume on T) := fun σ τ hne => by
    refine measure_mono_null (fun u hu => ?_) volume_setOf_not_injective
    intro hinj
    have h1 := comp_perm_eq_of_antitone hu.1.1 hu.2.1
    exact hne (Subtype.ext (Equiv.ext fun i => hinj (congrFun h1 i)))
  have h1 : volume (⋃ σ, T σ) = volume (sortedCell r q) * stabCard q := by
    rw [measure_iUnion₀ hdisj fun σ => (hTm σ).nullMeasurableSet, tsum_fintype]
    simp only [hT, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_comm]; rfl
  rw [← h1, ← hQ]
  exact (measure_mono (iUnion_subset hsub)).antisymm (measure_mono hcov)

theorem volume_real_sortedCell {r : ℝ → ℤ} (hr : Monotone r)
    (hr1 : ∀ k, volume (r ⁻¹' {k}) = 1) {q : ι → ℤ} (hq : Antitone q) :
    volume.real (sortedCell r q) = (stabCard q : ℝ)⁻¹ := by
  have h := congrArg ENNReal.toReal (volume_sortedCell_mul_stabCard hr hr1 hq)
  rw [ENNReal.toReal_mul] at h
  exact eq_inv_of_mul_eq_one_left (by simpa [Measure.real] using h)

/-- The volume of a cell for rounding up. -/
theorem volume_real_sortedCell_ceil {q : ι → ℤ} (hq : Antitone q) :
    volume.real (sortedCell Int.ceil q) = (stabCard q : ℝ)⁻¹ :=
  volume_real_sortedCell Int.ceil_mono (fun k => by rw [Int.preimage_ceil_singleton]; simp) hq

/-- The volume of a cell for rounding down. -/
theorem volume_real_sortedCell_floor {q : ι → ℤ} (hq : Antitone q) :
    volume.real (sortedCell Int.floor q) = (stabCard q : ℝ)⁻¹ :=
  volume_real_sortedCell Int.floor_mono (fun k => by rw [Int.preimage_floor_singleton]; simp) hq

/-- The number of permutations that fix `q` is the product of the factorials of the numbers of
equal coordinates. -/
theorem stabCard_eq_prod (q : ι → ℤ) :
    stabCard q = ∏ k ∈ Finset.univ.image q, (Fintype.card {i // q i = k}).factorial :=
  DomMulAct.stabilizer_card' q

end TopComb.GeometryOfNumbers
