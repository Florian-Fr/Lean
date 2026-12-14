module

public import TopComb.FairDivision.Surjectivity
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Weighted matchings with a secret choice

A matrix with `m` probability rows and uniform column mass `m / (m+1)`
has a positive matching after any one column is deleted. The strict Hall
inequality comes from comparing the mass of any collection of rows with
the mass that its columns can carry.
-/

-- This package follows the paper's set-valued standard simplex convention.
-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false

noncomputable section

open Set
open scoped BigOperators

namespace TopComb.FairDivision

/-- Uniform column mass makes every nonempty collection of rows use more
columns than its own cardinality. -/
theorem card_lt_positive_columns {m : ℕ} (a : Fin m → Fin (m + 1) → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (hrow : ∀ i, ∑ j, a i j = 1)
    (hcol : ∀ j, ∑ i, a i j = (m : ℝ) / ((m : ℝ) + 1))
    (s : Finset (Fin m)) (hs : s.Nonempty) :
    s.card < (s.biUnion fun i => Finset.univ.filter (fun j => 0 < a i j)).card := by
  classical
  let L := s.biUnion fun i => Finset.univ.filter (fun j => 0 < a i j)
  have hzero (i : Fin m) (hi : i ∈ s) (j : Fin (m + 1)) (hj : j ∉ L) : a i j = 0 := by
    apply le_antisymm ?_ (ha i j)
    by_contra h
    have hp : 0 < a i j := lt_of_not_ge h
    exact hj (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩)
  have hrowL (i : Fin m) (hi : i ∈ s) : ∑ j ∈ L, a i j = 1 := by
    calc
      _ = ∑ j, a i j := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        exact hzero i hi j hj
      _ = 1 := hrow i
  have hmass : (s.card : ℝ) ≤ (L.card : ℝ) * ((m : ℝ) / ((m : ℝ) + 1)) := by
    calc
      (s.card : ℝ) = ∑ i ∈ s, ∑ j ∈ L, a i j := by
        calc
          _ = ∑ i ∈ s, (1 : ℝ) := by simp
          _ = _ := Finset.sum_congr rfl (fun i hi => (hrowL i hi).symm)
      _ = ∑ j ∈ L, ∑ i ∈ s, a i j := Finset.sum_comm
      _ ≤ ∑ j ∈ L, ∑ i, a i j := by
        apply Finset.sum_le_sum
        intro j _
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => ha i j)
      _ = (L.card : ℝ) * ((m : ℝ) / ((m : ℝ) + 1)) := by simp only [hcol, Finset.sum_const, nsmul_eq_mul]
  change s.card < L.card
  by_contra h
  have hcard : (L.card : ℝ) ≤ s.card := by exact_mod_cast (not_lt.mp h)
  have hpos : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hm1 : 0 < (m : ℝ) + 1 := by positivity
  rw [← mul_div_assoc] at hmass
  have hmass' := (le_div_iff₀ hm1).mp hmass
  nlinarith [mul_le_mul_of_nonneg_right hcard hm]

/-- A uniform rectangular stochastic matrix has a positive perfect matching
after any specified column is removed. This includes the empty row type. -/
theorem matching_of_row_col_sums {m : ℕ} (a : Fin m → Fin (m + 1) → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (hrow : ∀ i, ∑ j, a i j = 1)
    (hcol : ∀ j, ∑ i, a i j = (m : ℝ) / ((m : ℝ) + 1))
    (j₀ : Fin (m + 1)) :
    ∃ σ : Fin m ≃ {j // j ≠ j₀}, ∀ i, 0 < a i (σ i) := by
  classical
  let t (i : Fin m) := (Finset.univ.filter (fun j => 0 < a i j)).erase j₀
  have hHall : ∀ s : Finset (Fin m), s.card ≤ (s.biUnion t).card := by
    intro s
    by_cases hs : s.Nonempty
    · have hstrict := card_lt_positive_columns a ha hrow hcol s hs
      have herase := Finset.pred_card_le_card_erase
        (s := s.biUnion fun i => Finset.univ.filter (fun j => 0 < a i j)) (a := j₀)
      rw [Finset.erase_biUnion] at herase
      exact (Nat.le_sub_one_of_lt hstrict).trans herase
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty, Nat.zero_le]
  obtain ⟨g, hginj, hg⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  let g' : Fin m → {j // j ≠ j₀} := fun i => ⟨g i, (Finset.mem_erase.mp (hg i)).1⟩
  have hg'inj : Function.Injective g' := by
    intro i j hij
    exact hginj (congrArg Subtype.val hij)
  have hcard : Fintype.card (Fin m) = Fintype.card {j : Fin (m + 1) // j ≠ j₀} := by
    simp [Ne, Fintype.card_subtype_compl]
  let σ := Equiv.ofBijective g' ((Fintype.bijective_iff_injective_and_card g').mpr ⟨hg'inj, hcard⟩)
  refine ⟨σ, fun i => ?_⟩
  exact (Finset.mem_filter.mp (Finset.mem_erase.mp (hg i)).2).2

/-- Continuous nonnegative preference weights admit a positive matching
after every possible secret choice. Admissibility permits a fixed relabeling
of the simplex coordinates, which is needed for rental and dual KKM covers. -/
theorem weighted_matching (m : ℕ) (π : Equiv.Perm (Fin (m + 1)))
    (w : Fin m → Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ)
    (hcont : ∀ i j, ContinuousOn (w i j) (stdSimplex ℝ (Fin (m + 1))))
    (hnonneg : ∀ i j x, x ∈ stdSimplex ℝ (Fin (m + 1)) → 0 ≤ w i j x)
    (hadm : ∀ i x, x ∈ stdSimplex ℝ (Fin (m + 1)) →
      ∃ j, 0 < w i j x ∧ 0 < x (π.symm j)) :
    ∃ x ∈ stdSimplex ℝ (Fin (m + 1)), ∀ j₀ : Fin (m + 1),
      ∃ σ : Fin m ≃ {j // j ≠ j₀}, ∀ i, 0 < w i (σ i) x := by
  classical
  by_cases hm : m = 0
  · subst m
    refine ⟨barycenter _, barycenter_mem, fun j₀ => ?_⟩
    let σ : Fin 0 ≃ {j : Fin 1 // j ≠ j₀} := Fintype.equivOfCardEq (by
      simp [Ne, Fintype.card_subtype_compl])
    exact ⟨σ, fun i => Fin.elim0 i⟩
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  let a (i : Fin m) (j : Fin (m + 1)) (x : Fin (m + 1) → ℝ) :=
    w i j x * x (π.symm j)
  let d (i : Fin m) (x : Fin (m + 1) → ℝ) := ∑ j, a i j x
  let q (i : Fin m) (j : Fin (m + 1)) (x : Fin (m + 1) → ℝ) := a i j x / d i x
  have ha0 (i j) (x) (hx : x ∈ stdSimplex ℝ (Fin (m + 1))) : 0 ≤ a i j x :=
    mul_nonneg (hnonneg i j x hx) (hx.1 _)
  have hdpos (i) (x) (hx : x ∈ stdSimplex ℝ (Fin (m + 1))) : 0 < d i x := by
    obtain ⟨j, hwj, hxj⟩ := hadm i x hx
    exact Finset.sum_pos' (fun k _ => ha0 i k x hx)
      ⟨j, Finset.mem_univ _, mul_pos hwj hxj⟩
  have hq0 (i j) (x) (hx : x ∈ stdSimplex ℝ (Fin (m + 1))) : 0 ≤ q i j x :=
    div_nonneg (ha0 i j x hx) (hdpos i x hx).le
  have hqsum (i) (x) (hx : x ∈ stdSimplex ℝ (Fin (m + 1))) : ∑ j, q i j x = 1 := by
    change (∑ j, a i j x / d i x) = 1
    rw [← Finset.sum_div]
    exact div_self (hdpos i x hx).ne'
  have hacont (i j) : ContinuousOn (a i j) (stdSimplex ℝ (Fin (m + 1))) :=
    (hcont i j).mul (continuous_apply (π.symm j)).continuousOn
  have hdcont (i) : ContinuousOn (d i) (stdSimplex ℝ (Fin (m + 1))) :=
    continuousOn_finsetSum _ (fun j _ => hacont i j)
  have hqcont (i j) : ContinuousOn (q i j) (stdSimplex ℝ (Fin (m + 1))) :=
    (hacont i j).div (hdcont i) (fun x hx => (hdpos i x hx).ne')
  let g (x : Fin (m + 1) → ℝ) (k : Fin (m + 1)) := (∑ i, q i (π k) x) / m
  have hgcont : ContinuousOn g (stdSimplex ℝ (Fin (m + 1))) := by
    apply continuousOn_pi.mpr
    intro k
    exact (continuousOn_finsetSum _ (fun i _ => hqcont i (π k))).div_const _
  have hgmap : MapsTo g (stdSimplex ℝ (Fin (m + 1))) (stdSimplex ℝ (Fin (m + 1))) := by
    intro x hx
    constructor
    · intro k
      exact div_nonneg (Finset.sum_nonneg (fun i _ => hq0 i (π k) x hx)) hmpos.le
    · change (∑ k, (∑ i, q i (π k) x) / (m : ℝ)) = 1
      rw [← Finset.sum_div, Finset.sum_comm]
      have hperm (i : Fin m) : (∑ k, q i (π k) x) = 1 := by
        exact (Equiv.sum_comp π (fun j => q i j x)).trans (hqsum i x hx)
      simp only [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact div_self hmpos.ne'
  have hgface : ∀ x ∈ stdSimplex ℝ (Fin (m + 1)), ∀ k, x k = 0 → g x k = 0 := by
    intro x _ k hk
    simp [g, q, a, hk]
  obtain ⟨x, hx, hgb⟩ := simplex_surjective hgcont hgmap hgface (barycenter_mem (ι := Fin (m + 1)))
  have hcol (j : Fin (m + 1)) : ∑ i, q i j x = (m : ℝ) / ((m : ℝ) + 1) := by
    have hj := congrFun hgb (π.symm j)
    change (∑ i, q i (π (π.symm j)) x) / (m : ℝ) = (Fintype.card (Fin (m + 1)) : ℝ)⁻¹ at hj
    simp only [Equiv.apply_symm_apply, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hj
    have heq := (div_eq_iff hmpos.ne').mp hj
    rw [heq]
    ring
  refine ⟨x, hx, fun j₀ => ?_⟩
  obtain ⟨σ, hσ⟩ := matching_of_row_col_sums (fun i j => q i j x)
    (fun i j => hq0 i j x hx) (fun i => hqsum i x hx) hcol j₀
  refine ⟨σ, fun i => ?_⟩
  have hp : 0 < a i (σ i) x := (div_pos_iff_of_pos_right (hdpos i x hx)).mp (hσ i)
  exact pos_of_mul_pos_left hp (hx.1 _)

end TopComb.FairDivision
