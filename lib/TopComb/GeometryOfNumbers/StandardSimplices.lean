module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import TopComb.GeometryOfNumbers.AxialSimplices
public import TopComb.GeometryOfNumbers.SectionVolumeBounds

/-!
# Multiples of the standard simplex

The simplex `{x ≥ 0 | ∑ i, x i ≤ m}` in `ℝ^ι` with the vertices `0` and `m e_i`.

* `cornerSimplex ι m`, `convexHull_eq_cornerSimplex`: the simplex and its vertices;
* `isAntiBlocking_cornerSimplex`, `intercept_cornerSimplex`: it is an anti-blocking body with all
  intercepts equal to `m`;
* `volume_real_cornerSimplex`: **the volume** `m ^ n / n!`;
* `ncard_integerPoints_cornerSimplex`: **the number of integer points** `(m + n).choose n`;
* `ncard_integerPoints_cornerSimplex_eq`: this number is the volume times `∏ i, (1 + i / m)`.

## References

* J. Wang, F. Xue, *Bounds for lattice points in terms of volume and successive minima*
  (arXiv:2610.41125), proof of Lemma 6.1.
-/

@[expose] public section

open Finset Function MeasureTheory
open scoped Pointwise

namespace TopComb.GeometryOfNumbers

variable {ι : Type*} [Fintype ι] {m : ℝ}

/-- The simplex `{x ≥ 0 | ∑ i, x i ≤ m}`. -/
def cornerSimplex (ι : Type*) [Fintype ι] (m : ℝ) : Set (ι → ℝ) := {x | 0 ≤ x ∧ ∑ i, x i ≤ m}

theorem cornerSimplex_eq_axialSimplex (hm : 0 < m) :
    cornerSimplex ι m = axialSimplex fun _ => m := by
  ext x
  change _ ∧ _ ↔ _ ∧ _
  rw [← sum_div, div_le_one hm]

theorem isAntiBlocking_cornerSimplex (hm : 0 < m) : IsAntiBlocking (cornerSimplex ι m) := by
  rw [cornerSimplex_eq_axialSimplex hm]; exact isAntiBlocking_axialSimplex fun _ => hm

theorem intercept_cornerSimplex [DecidableEq ι] (hm : 0 < m) (i : ι) :
    intercept (cornerSimplex ι m) i = m := by
  rw [cornerSimplex_eq_axialSimplex hm]; exact intercept_axialSimplex (fun _ => hm) i

/-- The simplex is the convex hull of `0` and the points `m e_i`. -/
theorem convexHull_eq_cornerSimplex [DecidableEq ι] (hm : 0 < m) :
    convexHull ℝ (insert 0 (Set.range fun i : ι => Pi.single i m)) = cornerSimplex ι m := by
  rw [cornerSimplex_eq_axialSimplex hm]; exact convexHull_eq_axialSimplex fun _ => hm

/-- The stabilizer of a constant vector consists of all permutations. -/
theorem stabCard_const [LinearOrder ι] (k : ℤ) :
    stabCard (fun _ : ι => k) = (Fintype.card ι).factorial := by
  rw [stabCard, ← Fintype.card_perm]
  exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)

private theorem volume_cornerSimplex_one [LinearOrder ι] :
    volume (cornerSimplex ι 1) ≤ ENNReal.ofReal ((Fintype.card ι).factorial : ℝ)⁻¹ := by
  have h1 : tailSum '' cornerSimplex ι 1 ⊆
      sortedCell Int.ceil (fun _ : ι => 1) ∪ ⋃ i, {u : ι → ℝ | u i = 0} := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : ∃ i, tailSum x i = 0
    · exact Or.inr (Set.mem_iUnion.2 h)
    · push Not at h
      refine Or.inl ⟨antitone_tailSum hx.1, fun i => Int.ceil_eq_iff.2 ⟨?_, ?_⟩⟩
      · have h2 : 0 ≤ tailSum x i := sum_nonneg fun j _ => hx.1 j
        simpa using lt_of_le_of_ne h2 (h i).symm
      · refine le_trans ?_ (hx.2.trans (by simp))
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => hx.1 j
  have h2 : volume (⋃ i, {u : ι → ℝ | u i = 0}) = 0 :=
    measure_iUnion_null fun i => Measure.pi_hyperplane (fun _ => volume) i 0
  rw [← volume_tailSum_image]
  refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
  rw [h2, add_zero]
  have h3 := volume_real_sortedCell_ceil (q := fun _ : ι => (1 : ℤ)) antitone_const
  rw [stabCard_const] at h3
  rw [← h3]
  refine (ENNReal.ofReal_toReal ?_).ge
  have h4 := volume_sortedCell_mul_stabCard (ι := ι) Int.ceil_mono
    (fun k => by rw [Int.preimage_ceil_singleton]; simp) (q := fun _ => 1) antitone_const
  intro h5
  rw [h5, ENNReal.top_mul (by exact_mod_cast (stabCard_pos _).ne')] at h4
  exact ENNReal.top_ne_one h4

/-- **The volume of the simplex** is `m ^ n / n!`. -/
theorem volume_real_cornerSimplex (hm : 0 < m) :
    volume.real (cornerSimplex ι m) = m ^ Fintype.card ι / (Fintype.card ι).factorial := by
  classical
  have h := isAntiBlocking_cornerSimplex (ι := ι) hm
  have hf : (0 : ℝ) < (Fintype.card ι).factorial := by
    exact_mod_cast (Fintype.card ι).factorial_pos
  refine le_antisymm ?_ ?_
  · let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
    have h1 : cornerSimplex ι m = m • cornerSimplex ι 1 := by
      ext x
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hm.ne']
      have h2 : (0 ≤ x ↔ 0 ≤ m⁻¹ • x) := by
        refine ⟨fun hx => smul_nonneg (inv_nonneg.2 hm.le) hx, fun hx => ?_⟩
        have := smul_nonneg hm.le hx
        rwa [smul_inv_smul₀ hm.ne'] at this
      refine and_congr h2 ?_
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
      rw [inv_mul_le_one₀ hm]
    have h2 : volume (cornerSimplex ι m) ≤
        ENNReal.ofReal (m ^ Fintype.card ι / (Fintype.card ι).factorial) := by
      rw [h1, Measure.addHaar_smul, Module.finrank_fintype_fun_eq_card,
        abs_of_nonneg (by positivity), div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]
      gcongr
      exact volume_cornerSimplex_one
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2
  · have h1 := h.sectionVolume_mul_prod_le ∅
    rw [sectionVolume_empty h.zero_mem] at h1
    simp only [card_empty, Nat.factorial_zero, Nat.cast_one, mul_one, compl_empty, one_mul,
      intercept_cornerSimplex hm, prod_const, card_univ] at h1
    rw [div_le_iff₀ hf, mul_comm]
    exact h1

/-- **The number of integer points** of the simplex. -/
theorem ncard_integerPoints_cornerSimplex (ι : Type*) [Fintype ι] (m : ℕ) :
    (integerPoints (cornerSimplex ι m)).ncard =
      (m + Fintype.card ι).choose (Fintype.card ι) := by
  classical
  let F := finsuppAntidiag (univ : Finset (Option ι)) m
  let g : (Option ι →₀ ℕ) → ι → ℤ := fun f i => f (some i)
  have hF (f : Option ι →₀ ℕ) : f ∈ F ↔ f none + ∑ i, f (some i) = m := by
    simp [F, mem_finsuppAntidiag]
  have h1 : integerPoints (cornerSimplex ι m) = g '' F := by
    ext z
    constructor
    · rintro ⟨h2, h3⟩
      have h4 (i : ι) : 0 ≤ z i := by
        have : (0 : ℝ) ≤ z i := h2 i
        exact_mod_cast this
      have h5 : ∑ i, (z i).toNat ≤ m := by
        have h6 : ∑ i, z i ≤ m := by
          have h7 : ((∑ i, z i : ℤ) : ℝ) ≤ ((m : ℤ) : ℝ) := by push_cast; exact h3
          exact_mod_cast h7
        zify
        rwa [sum_congr rfl fun i _ => Int.toNat_of_nonneg (h4 i)]
      refine ⟨Finsupp.equivFunOnFinite.symm fun o => o.elim (m - ∑ i, (z i).toNat) fun i =>
        (z i).toNat, (hF _).2 ?_, ?_⟩
      · simpa using Nat.sub_add_cancel h5
      · ext i
        simpa [g] using h4 i
    · rintro ⟨f, hf, rfl⟩
      have h2 := (hF f).1 hf
      refine ⟨fun i => ?_, ?_⟩
      · change (0 : ℝ) ≤ ((f (some i) : ℤ) : ℝ)
        positivity
      · change ∑ i, ((f (some i) : ℤ) : ℝ) ≤ m
        rw [← h2]; push_cast
        linarith [(Nat.cast_nonneg (f none) : (0 : ℝ) ≤ f none)]
  have h2 : Set.InjOn g F := fun f hf f' hf' h => by
    have h3 (i : ι) : f (some i) = f' (some i) := by
      have := congrFun h i
      simpa [g] using this
    have h4 := (hF f).1 hf
    have h5 := (hF f').1 hf'
    rw [sum_congr rfl fun i _ => h3 i] at h4
    ext o
    cases o with
    | none => omega
    | some i => exact h3 i
  rw [h1, h2.ncard_image, Set.ncard_coe_finset]
  simp only [F]
  rw [card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_option, add_right_comm,
    Nat.add_sub_cancel, add_comm, Nat.choose_symm_add]

/-- The number of integer points of the simplex is the volume times `∏ i, (1 + i / m)`. -/
theorem ncard_integerPoints_cornerSimplex_eq (n : ℕ) {m : ℕ} (hm : 0 < m) :
    ((integerPoints (cornerSimplex (Fin n) m)).ncard : ℝ) =
      volume.real (cornerSimplex (Fin n) m) * ∏ i : Fin n, (1 + (i + 1) / (m : ℝ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ((m + n).choose n * n.factorial : ℝ) = ∏ i : Fin n, ((m : ℝ) + (i + 1)) := by
    rw [Fin.prod_univ_eq_prod_range (fun i => (m : ℝ) + (i + 1)) n]
    have h2 : (m + n).choose n * n.factorial = ∏ i ∈ range n, (m + (i + 1)) := by
      rw [mul_comm, ← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
      exact prod_congr rfl fun i _ => by ring
    exact_mod_cast h2
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [ncard_integerPoints_cornerSimplex, volume_real_cornerSimplex hm', Fintype.card_fin,
    div_mul_eq_mul_div, eq_div_iff hf, h1]
  have h3 : (m : ℝ) ^ n = ∏ _i : Fin n, (m : ℝ) := by simp
  rw [h3, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  field_simp

end TopComb.GeometryOfNumbers
