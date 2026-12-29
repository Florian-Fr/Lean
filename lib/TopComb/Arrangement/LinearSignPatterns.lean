module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The number of strict sign patterns of linear functionals

Let `v_1, …, v_s` be vectors in a real vector space `V` of dimension `d`. A linear functional that
vanishes at none of these vectors gives a pattern of `s` signs. Equivalently, the patterns are the
regions into which the dual space is divided by the `s` hyperplanes `{φ | φ (v_i) = 0}`.

* `card_linearSignPatterns_insertNth`: the number of patterns satisfies a deletion and contraction
  recursion.
* `card_linearSignPatterns_le`: there are at most `2 ∑_{i < d} C(s - 1, i)` patterns.
* `card_linearSignPatterns_eq_iff`: equality holds if and only if any at most `d` of the vectors
  are linearly independent.

## References

* J. Steiner, *Einige Gesetze über die Theilung der Ebene und des Raumes*, J. Reine Angew. Math. 1
  (1826), 349–364.
* L. Schläfli, *Theorie der vielfachen Kontinuität*, 1852.
* J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*, Monatsh. Math. 73 (1969), 7–30.
-/

@[expose] public section

open Finset Module

namespace TopComb

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}

/-- The sign `1` for `true` and the sign `-1` for `false`. -/
def patternSign (b : Bool) : ℝ := if b then 1 else -1

/-- The word `u` is the sign pattern of a linear functional at the vectors `v i`: the functional is
positive at `v i` if `u i` is true, and negative if `u i` is false. -/
def IsLinearSignPattern (v : ι → V) (u : ι → Bool) : Prop :=
  ∃ φ : V →ₗ[ℝ] ℝ, ∀ i, 0 < patternSign (u i) * φ (v i)

/-- The strict sign patterns of linear functionals at a finite family of vectors. -/
noncomputable def linearSignPatterns [Fintype ι] [DecidableEq ι] (v : ι → V) :
    Finset (ι → Bool) :=
  haveI := Classical.decPred (IsLinearSignPattern v)
  univ.filter (IsLinearSignPattern v)

theorem mem_linearSignPatterns [Fintype ι] [DecidableEq ι] {v : ι → V} {u : ι → Bool} :
    u ∈ linearSignPatterns v ↔ IsLinearSignPattern v u := by
  simp [linearSignPatterns]

/-- Any at most `d` of the vectors are linearly independent. -/
def IsLinearGeneralPosition (d : ℕ) (v : ι → V) : Prop :=
  ∀ T : Finset ι, #T ≤ d → LinearIndepOn ℝ v (T : Set ι)

/-- A strict sign pattern does not change for a small change of the functional. -/
theorem IsLinearSignPattern.exists_perturbation [Finite ι] {v : ι → V} {u : ι → Bool}
    {φ : V →ₗ[ℝ] ℝ}
    (hφ : ∀ i, 0 < patternSign (u i) * φ (v i)) (g : V →ₗ[ℝ] ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, 0 < patternSign (u i) * (φ + ε • g) (v i) ∧
      0 < patternSign (u i) * (φ - ε • g) (v i) := by
  have h : ∀ᶠ ε : ℝ in nhds 0, ∀ i, 0 < patternSign (u i) * (φ + ε • g) (v i) ∧
      0 < patternSign (u i) * (φ - ε • g) (v i) := by
    refine Filter.eventually_all.2 fun i ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Filter.Eventually.and ?_ ?_
    · have hc : Continuous fun ε : ℝ ↦ patternSign (u i) * (φ (v i) + ε * g (v i)) := by fun_prop
      exact hc.continuousAt.eventually_mem (Ioi_mem_nhds (by simpa using hφ i))
    · have hc : Continuous fun ε : ℝ ↦ patternSign (u i) * (φ (v i) - ε * g (v i)) := by fun_prop
      exact hc.continuousAt.eventually_mem (Ioi_mem_nhds (by simpa using hφ i))
  obtain ⟨ε, h1, h2⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))).exists
  exact ⟨ε, h2, h1⟩

variable {s d : ℕ}

theorem isLinearSignPattern_insertNth {v : Fin (s + 1) → V} {j : Fin (s + 1)} {b : Bool}
    {u : Fin s → Bool} : IsLinearSignPattern v (j.insertNth b u : Fin (s + 1) → Bool) ↔
      ∃ φ : V →ₗ[ℝ] ℝ, 0 < patternSign b * φ (v j) ∧
        ∀ i, 0 < patternSign (u i) * φ (v (j.succAbove i)) := by
  refine exists_congr fun φ ↦ ?_
  rw [Fin.forall_iff_succAbove j]
  simp

/-- **Deletion and contraction**: the number of strict sign patterns at `v_0, …, v_s` is the number
of patterns without the vector `v_j ≠ 0` plus the number of patterns after projection from `v_j`. -/
theorem card_linearSignPatterns_insertNth (v : Fin (s + 1) → V) (j : Fin (s + 1)) (hj : v j ≠ 0) :
    #(linearSignPatterns v) = #(linearSignPatterns fun i ↦ v (j.succAbove i)) +
      #(linearSignPatterns fun i ↦ (ℝ ∙ v j).mkQ (v (j.succAbove i))) := by
  classical
  let A (b : Bool) : Finset (Fin s → Bool) :=
    univ.filter fun u ↦ IsLinearSignPattern v (j.insertNth b u : Fin (s + 1) → Bool)
  have h1 : #(linearSignPatterns v) = #(A true) + #(A false) := by
    have h2 : #(linearSignPatterns v) =
        #((univ : Finset (Bool × (Fin s → Bool))).filter fun p ↦
          IsLinearSignPattern v (j.insertNth p.1 p.2 : Fin (s + 1) → Bool)) := by
      symm
      refine card_equiv (Fin.insertNthEquiv (fun _ ↦ Bool) j) fun p ↦ ?_
      simp [mem_linearSignPatterns]
    rw [h2, ← univ_product_univ, card_filter, sum_product, Fintype.sum_bool, ← card_filter,
      ← card_filter]
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) (fun _ : Unit ↦ v j)
    fun _ ↦ hj
  replace hg : g (v j) ≠ 0 := hg ()
  have h3 : A true ∪ A false = linearSignPatterns fun i ↦ v (j.succAbove i) := by
    ext u
    simp only [A, mem_union, mem_filter, mem_univ, true_and, mem_linearSignPatterns,
      isLinearSignPattern_insertNth]
    constructor
    · rintro (⟨φ, -, h⟩ | ⟨φ, -, h⟩) <;> exact ⟨φ, h⟩
    · rintro ⟨φ, h⟩
      rcases lt_trichotomy (φ (v j)) 0 with h0 | h0 | h0
      · exact .inr ⟨φ, by simpa [patternSign] using h0, h⟩
      · obtain ⟨ε, hε, h⟩ := IsLinearSignPattern.exists_perturbation h ((g (v j)) • g)
        refine .inl ⟨φ + ε • (g (v j)) • g, ?_, fun i ↦ (h i).1⟩
        have : 0 < ε * (g (v j) * g (v j)) := mul_pos hε (mul_self_pos.2 hg)
        simpa [patternSign, h0] using this
      · exact .inl ⟨φ, by simpa [patternSign] using h0, h⟩
  have h4 : A true ∩ A false =
      linearSignPatterns fun i ↦ (ℝ ∙ v j).mkQ (v (j.succAbove i)) := by
    ext u
    simp only [A, mem_inter, mem_filter, mem_univ, true_and, mem_linearSignPatterns,
      isLinearSignPattern_insertNth]
    constructor
    · rintro ⟨⟨φ, h0, h⟩, ⟨φ', h0', h'⟩⟩
      replace h0 : 0 < φ (v j) := by simpa [patternSign] using h0
      replace h0' : 0 < -φ' (v j) := by simpa [patternSign] using h0'
      let ψ : V →ₗ[ℝ] ℝ := (-φ' (v j)) • φ + (φ (v j)) • φ'
      have hψ : ℝ ∙ v j ≤ ψ.ker := by
        rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
        simp only [ψ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        ring
      refine ⟨(ℝ ∙ v j).liftQ ψ hψ, fun i ↦ ?_⟩
      simp only [Submodule.mkQ_apply, Submodule.liftQ_apply, ψ, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]
      have h5 := mul_pos h0' (h i)
      have h6 := mul_pos h0 (h' i)
      linarith
    · rintro ⟨φ, h⟩
      obtain ⟨ε, hε, h⟩ := IsLinearSignPattern.exists_perturbation (v := fun i ↦ v (j.succAbove i))
        (φ := φ ∘ₗ (ℝ ∙ v j).mkQ) h ((g (v j)) • g)
      have hpos : 0 < ε * (g (v j) * g (v j)) := mul_pos hε (mul_self_pos.2 hg)
      have hz : (ℝ ∙ v j).mkQ (v j) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_span_singleton_self _
      refine ⟨⟨_, ?_, fun i ↦ (h i).1⟩, ⟨_, ?_, fun i ↦ (h i).2⟩⟩
      · simpa only [LinearMap.add_apply, LinearMap.comp_apply, hz, map_zero, zero_add, patternSign,
          ite_true, one_mul, LinearMap.smul_apply, smul_eq_mul] using hpos
      · simp only [LinearMap.sub_apply, LinearMap.comp_apply, hz, map_zero, zero_sub, patternSign,
          LinearMap.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false]
        linarith
  rw [h1, ← card_union_add_card_inter, h3, h4]

/-- There is no strict sign pattern if one of the vectors is zero. -/
theorem linearSignPatterns_eq_empty [Fintype ι] [DecidableEq ι] {v : ι → V} {j : ι}
    (hj : v j = 0) : linearSignPatterns v = ∅ := by
  refine eq_empty_of_forall_notMem fun u hu ↦ ?_
  obtain ⟨φ, hφ⟩ := mem_linearSignPatterns.1 hu
  simpa [hj] using hφ j

/-- General position is inherited by subfamilies. -/
theorem IsLinearGeneralPosition.comp {κ : Type*} {v : ι → V} (h : IsLinearGeneralPosition d v)
    {f : κ → ι} (hf : Function.Injective f) : IsLinearGeneralPosition d fun i ↦ v (f i) := by
  classical
  intro T hT
  have h1 := h (T.image f) (card_image_le.trans hT)
  rw [coe_image] at h1
  exact h1.comp_of_image hf.injOn

/-- General position is inherited by the projection from one of the vectors. -/
theorem IsLinearGeneralPosition.mkQ {v : Fin (s + 1) → V} (h : IsLinearGeneralPosition (d + 1) v)
    (j : Fin (s + 1)) :
    IsLinearGeneralPosition d fun i ↦ (ℝ ∙ v j).mkQ (v (j.succAbove i)) := by
  classical
  intro T hT
  rw [linearIndepOn_finset_iff]
  intro f hf i hi
  have h1 : (ℝ ∙ v j).mkQ (∑ i ∈ T, f i • v (j.succAbove i)) = 0 := by
    rw [map_sum]
    simpa only [map_smul] using hf
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  have h2 := h (insert j (T.map j.succAboveEmb)) ((card_insert_le _ _).trans (by simpa using hT))
  have h3 := linearIndepOn_finset_iff.1 h2 (j.insertNth (-c) f : Fin (s + 1) → ℝ) (by
    rw [sum_insert (by simp [Fin.succAbove_ne]), sum_map]
    simp only [Fin.insertNth_apply_same, Fin.coe_succAboveEmb, Fin.insertNth_apply_succAbove]
    rw [← hc, neg_smul, neg_add_cancel]) (j.succAbove i)
    (mem_insert_of_mem (mem_map_of_mem j.succAboveEmb hi))
  simpa using h3

/-- If the vectors are not in general position, then there is an index such that the family without
this vector or the projection from this vector is not in general position. -/
theorem exists_not_isLinearGeneralPosition {v : Fin (s + 1) → V} (hv : ∀ i, v i ≠ 0)
    (h : ¬ IsLinearGeneralPosition (d + 1) v) :
    ∃ j, ¬ IsLinearGeneralPosition (d + 1) (fun i ↦ v (j.succAbove i)) ∨
      ¬ IsLinearGeneralPosition d fun i ↦ (ℝ ∙ v j).mkQ (v (j.succAbove i)) := by
  classical
  simp only [IsLinearGeneralPosition, not_forall] at h
  obtain ⟨T, hT, h⟩ := h
  by_cases hTu : T = univ
  · subst hTu
    rw [linearIndepOn_finset_iff] at h
    push Not at h
    obtain ⟨f, hf, i, -, hi⟩ := h
    obtain ⟨j, hji⟩ : ∃ j, j ≠ i := by
      by_contra! hall
      have : univ = ({i} : Finset (Fin (s + 1))) := by
        ext j
        simp [hall j]
      rw [this, sum_singleton] at hf
      exact (smul_ne_zero hi (hv i)) hf
    refine ⟨j, .inr fun hgen ↦ hi ?_⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji.symm
    refine linearIndepOn_finset_iff.1 (hgen univ (by simpa using hT))
      (fun i ↦ f (j.succAbove i)) ?_ k (mem_univ k)
    have h1 := congrArg (ℝ ∙ v j).mkQ hf
    rw [Fin.sum_univ_succAbove _ j, map_add, map_smul, map_sum, map_zero] at h1
    have h2 : (ℝ ∙ v j).mkQ (v j) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_span_singleton_self _
    rw [h2, smul_zero, zero_add] at h1
    simpa only [map_smul] using h1
  · obtain ⟨j, hj⟩ : ∃ j, j ∉ T := by
      by_contra! hall
      exact hTu (eq_univ_of_forall hall)
    refine ⟨j, .inl fun hgen ↦ h ?_⟩
    have h1 := hgen (univ.filter fun i ↦ j.succAbove i ∈ T) (by
      rw [← card_map j.succAboveEmb]
      refine (card_le_card fun i hi ↦ ?_).trans hT
      obtain ⟨k, hk, rfl⟩ := mem_map.1 hi
      exact (mem_filter.1 hk).2)
    refine (LinearIndepOn.image_of_comp j.succAbove v h1).mono fun i hi ↦ ?_
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (x := i) (y := j) fun h ↦ hj (h ▸ hi)
    exact ⟨k, by simpa using hi, rfl⟩

/-- The sums of binomial coefficients satisfy the recursion of the number of patterns. -/
theorem two_mul_sum_range_choose_succ (s d : ℕ) :
    2 * ∑ i ∈ range (d + 1), (s + 1).choose i =
      2 * ∑ i ∈ range (d + 1), s.choose i + 2 * ∑ i ∈ range d, s.choose i := by
  rw [sum_range_succ', sum_range_succ' _ d]
  simp only [Nat.choose_succ_succ, sum_add_distrib, Nat.choose_zero_right]
  ring

universe u in
/-- The bound for the number of patterns together with the case of equality, by induction. -/
theorem card_linearSignPatterns_aux (s : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (d : ℕ)
      (v : Fin (s + 1) → V), finrank ℝ V ≤ d →
      #(linearSignPatterns v) ≤ 2 * ∑ i ∈ range d, s.choose i ∧
        (#(linearSignPatterns v) = 2 * ∑ i ∈ range d, s.choose i ↔
          IsLinearGeneralPosition d v) := by
  induction s with
  | zero =>
    intro V _ _ _ d v hd
    have h1 : ∑ i ∈ range (d - 1 + 1), Nat.choose 0 i = 1 := by
      rw [sum_range_succ', sum_eq_zero fun i _ ↦ Nat.choose_eq_zero_of_lt (Nat.succ_pos i)]
      simp
    by_cases h0 : v 0 = 0
    · rw [linearSignPatterns_eq_empty h0, card_empty]
      obtain rfl | hd0 := Nat.eq_zero_or_pos d
      · exact ⟨Nat.zero_le _, by simp [IsLinearGeneralPosition]⟩
      · rw [Nat.sub_add_cancel hd0] at h1
        rw [h1]
        refine ⟨Nat.zero_le _, by lia, fun h ↦ absurd h0 ?_⟩
        exact (h {0} (by rw [card_singleton]; exact hd0)).ne_zero (by simp)
    · have hd0 : 0 < d := by
        by_contra! hd0
        have : Subsingleton V := (finrank_zero_iff (R := ℝ)).1 (by lia)
        exact h0 (Subsingleton.elim _ _)
      rw [Nat.sub_add_cancel hd0] at h1
      have h2 : ∀ {W : Type u} [AddCommGroup W] [Module ℝ W] (w : Fin 0 → W),
          #(linearSignPatterns w) = 1 := by
        intro W _ _ w
        have : linearSignPatterns w = univ := by
          refine eq_univ_of_forall fun u ↦ mem_linearSignPatterns.2 ⟨0, fun i ↦ i.elim0⟩
        rw [this]
        simp
      rw [card_linearSignPatterns_insertNth v 0 h0, h2, h2, h1]
      refine ⟨le_rfl, fun _ ↦ ?_, fun _ ↦ rfl⟩
      by_contra hgen
      obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by lia⟩
      obtain ⟨j, h | h⟩ := exists_not_isLinearGeneralPosition
        (fun i ↦ by rwa [Fin.fin_one_eq_zero i]) hgen
      · exact h fun T _ ↦ by simp [Subsingleton.elim T ∅]
      · exact h fun T _ ↦ by simp [Subsingleton.elim T ∅]
  | succ s ih =>
    intro V _ _ _ d v hd
    obtain rfl | hd0 := Nat.eq_zero_or_pos d
    · have : Subsingleton V := (finrank_zero_iff (R := ℝ)).1 (by lia)
      rw [linearSignPatterns_eq_empty (Subsingleton.elim (v 0) 0)]
      simp [IsLinearGeneralPosition]
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by lia⟩
    by_cases h0 : ∃ j, v j = 0
    · obtain ⟨j, hj⟩ := h0
      rw [linearSignPatterns_eq_empty hj, card_empty, sum_range_succ']
      refine ⟨Nat.zero_le _, by simp, fun h ↦ absurd hj ?_⟩
      exact (h {j} (by simp)).ne_zero (by simp)
    push Not at h0
    have hq : ∀ j, finrank ℝ (V ⧸ ℝ ∙ v j) ≤ d := fun j ↦ by
      have h1 := (ℝ ∙ v j).finrank_quotient_add_finrank
      rw [finrank_span_singleton (h0 j)] at h1
      lia
    have h1 := fun j ↦ ih V (d + 1) (fun i ↦ v ((j : Fin (s + 1 + 1)).succAbove i)) hd
    have h2 := fun j ↦ ih (V ⧸ ℝ ∙ v j) d (fun i ↦ (ℝ ∙ v j).mkQ (v (j.succAbove i))) (hq j)
    have h3 := fun j ↦ card_linearSignPatterns_insertNth v j (h0 j)
    rw [two_mul_sum_range_choose_succ]
    refine ⟨(h3 0).trans_le (add_le_add (h1 0).1 (h2 0).1), fun h ↦ ?_, fun h ↦ ?_⟩
    · by_contra hgen
      obtain ⟨j, hj⟩ := exists_not_isLinearGeneralPosition h0 hgen
      have h4 := h1 j
      have h5 := h2 j
      rw [h3 j] at h
      rcases hj with hj | hj
      · exact hj (h4.2.1 (by lia))
      · exact hj (h5.2.1 (by lia))
    · rw [h3 0, (h1 0).2.2 (h.comp (Fin.succAbove_right_injective)), (h2 0).2.2 (h.mkQ 0)]

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The number of patterns does not depend on the names of the indices. -/
theorem card_linearSignPatterns_comp {κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (v : ι → V) (e : κ ≃ ι) :
    #(linearSignPatterns fun i ↦ v (e i)) = #(linearSignPatterns v) := by
  refine card_equiv (e.arrowCongr (Equiv.refl Bool)) fun u ↦ ?_
  rw [mem_linearSignPatterns, mem_linearSignPatterns]
  refine exists_congr fun φ ↦ ?_
  rw [← e.forall_congr_right]
  simp

/-- **The number of regions of hyperplanes through the origin** (J. Eckhoff, *Der Satz von Radon in
konvexen Produktstrukturen II*, Hilfssatz 2): the linear functionals on a real vector space of
dimension at most `d` have at most `2 ∑_{i < d} C(s - 1, i)` strict sign patterns at `s ≥ 1`
vectors. -/
theorem card_linearSignPatterns_le [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hd : finrank ℝ V ≤ d) (v : ι → V) :
    #(linearSignPatterns v) ≤ 2 * ∑ i ∈ range d, (Fintype.card ι - 1).choose i := by
  let e : Fin (Fintype.card ι - 1 + 1) ≃ ι :=
    (finCongr (Nat.sub_add_cancel Fintype.card_pos)).trans (Fintype.equivFin ι).symm
  rw [← card_linearSignPatterns_comp v e]
  exact (card_linearSignPatterns_aux _ V d _ hd).1

/-- **Hyperplanes in general position** (J. Eckhoff, *Der Satz von Radon in konvexen
Produktstrukturen II*, Hilfssatz 2): the linear functionals on a real vector space of dimension at
most `d` have exactly `2 ∑_{i < d} C(s - 1, i)` strict sign patterns at `s ≥ 1` vectors if and only
if any at most `d` of the vectors are linearly independent. -/
theorem card_linearSignPatterns_eq_iff [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hd : finrank ℝ V ≤ d) (v : ι → V) :
    #(linearSignPatterns v) = 2 * ∑ i ∈ range d, (Fintype.card ι - 1).choose i ↔
      IsLinearGeneralPosition d v := by
  let e : Fin (Fintype.card ι - 1 + 1) ≃ ι :=
    (finCongr (Nat.sub_add_cancel Fintype.card_pos)).trans (Fintype.equivFin ι).symm
  rw [← card_linearSignPatterns_comp v e, (card_linearSignPatterns_aux _ V d _ hd).2]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp e.injective⟩
  simpa using h.comp e.symm.injective

end TopComb
