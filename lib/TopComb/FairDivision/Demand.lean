module

public import TopComb.FairDivision.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section

/-!
# Demand sets on the price simplex

Closed, nonempty demand with the miserly boundary condition forces every free room to be
acceptable (`free_mem_demand`). The cyclic rotation of the rooms turns that boundary condition
into the support condition of the matching theorems, and a matching that avoids an arbitrary
room completes to a permutation (`exists_perm_of_secretive`).

First needed for arXiv:1702.07325 (Frick, Houston-Edwards, Meunier, *Achieving rental harmony
with a secretive roommate*); moved here from its package `papers/1702.07325`.
-/

-- Mathlib's set-valued standard simplex, as in the rest of `TopComb.FairDivision`.
-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false

noncomputable section

open Set Filter
open scoped BigOperators Topology

namespace TopComb.FairDivision

/-- A nonempty proper set of rooms cannot be invariant under one cyclic
rotation of all rooms. -/
theorem exists_finRotate_exit {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin n))
    (hS : S.Nonempty) (hproper : S ≠ Finset.univ) :
    ∃ k ∈ S, finRotate n k ∉ S := by
  classical
  by_contra! hstay
  obtain ⟨a, ha⟩ := hS
  have horbit : ∀ r : ℕ, (finRotate n ^ r) a ∈ S := by
    intro r
    induction r with
    | zero => simpa using ha
    | succ r ih =>
        simpa only [pow_succ', Equiv.Perm.mul_apply] using hstay _ ih
  have hmove (k : Fin n) : finRotate n k ≠ k := by
    rw [← Equiv.Perm.mem_support, support_finRotate_of_le hn]
    exact Finset.mem_univ k
  apply hproper
  ext b
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨r, hr⟩ := (isCycle_finRotate_of_le hn).exists_pow_eq (hmove a) (hmove b)
  rw [← hr]
  exact horbit r

/-- Some room has positive price because the total rent is one. -/
theorem exists_pos_coordinate {n : ℕ} {p : Fin (n + 1) → ℝ}
    (hp : p ∈ stdSimplex ℝ (Fin (n + 1))) : ∃ k, 0 < p k := by
  by_contra! h
  have hz : ∀ k, p k = 0 := fun k => le_antisymm (h k) (hp.1 k)
  have hs := hp.2
  simp only [hz, Finset.sum_const_zero] at hs
  norm_num at hs

/-- On the boundary, a cyclicly adjacent pair consists of a positively
priced room followed by a free room. -/
theorem exists_pos_rotate_zero {m : ℕ} (hm : 0 < m) {p : Fin (m + 1) → ℝ}
    (hp : p ∈ stdSimplex ℝ (Fin (m + 1))) (hfree : ∃ j, p j = 0) :
    ∃ k, 0 < p k ∧ p (finRotate (m + 1) k) = 0 := by
  classical
  let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun k => 0 < p k)
  have hS : S.Nonempty := by
    obtain ⟨k, hk⟩ := exists_pos_coordinate hp
    exact ⟨k, by simp [S, hk]⟩
  have hproper : S ≠ Finset.univ := by
    obtain ⟨j, hj⟩ := hfree
    intro he
    have hmem : j ∈ S := he ▸ Finset.mem_univ j
    simp [S, hj] at hmem
  obtain ⟨k, hk, hnext⟩ := exists_finRotate_exit (by omega) S hS hproper
  refine ⟨k, (Finset.mem_filter.mp hk).2, ?_⟩
  have hnonpos : p (finRotate (m + 1) k) ≤ 0 := by
    simpa [S] using hnext
  exact le_antisymm hnonpos (hp.1 _)

/-- Every free room is acceptable under nonempty closed miserly demand.
The result includes price vectors with several free rooms. -/
theorem free_mem_demand {m : ℕ}
    (D : (Fin (m + 1) → ℝ) → Set (Fin (m + 1)))
    (hne : ∀ p ∈ stdSimplex ℝ (Fin (m + 1)), (D p).Nonempty)
    (hclosed : ∀ j, IsClosed {p | p ∈ stdSimplex ℝ (Fin (m + 1)) ∧ j ∈ D p})
    (hmiserly : ∀ p ∈ stdSimplex ℝ (Fin (m + 1)), ∀ j, p j = 0 →
      ∀ k ∈ D p, p k = 0)
    {p : Fin (m + 1) → ℝ} (hp : p ∈ stdSimplex ℝ (Fin (m + 1)))
    {j : Fin (m + 1)} (hpj : p j = 0) : j ∈ D p := by
  classical
  by_cases hm : m = 0
  · subst m
    have hj : j = 0 := by ext; omega
    have hp0 : p 0 = 0 := by simpa [hj] using hpj
    have hs : p 0 = 1 := by simpa using hp.2
    linarith
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  let u : Fin (m + 1) → ℝ :=
    fun k => (m : ℝ)⁻¹ * (1 - if k = j then 1 else 0)
  have huj : u j = 0 := by simp [u]
  have huk (k : Fin (m + 1)) (hkj : k ≠ j) : 0 < u k := by
    simpa [u, hkj] using inv_pos.mpr hmpos
  have hu : u ∈ stdSimplex ℝ (Fin (m + 1)) := by
    constructor
    · intro k
      by_cases hkj : k = j
      · simp [u, hkj]
      · exact (huk k hkj).le
    · change (∑ k, (m : ℝ)⁻¹ * (1 - if k = j then 1 else 0)) = 1
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp [hmpos.ne']
  have hpath : Continuous (fun t : ℝ => (1 - t) • p + t • u) := by fun_prop
  have hmem : Ioc (0 : ℝ) 1 ⊆
      (fun t : ℝ => (1 - t) • p + t • u) ⁻¹'
        {q | q ∈ stdSimplex ℝ (Fin (m + 1)) ∧ j ∈ D q} := by
    intro t ht
    have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hq : (1 - t) • p + t • u ∈ stdSimplex ℝ (Fin (m + 1)) :=
      convex_stdSimplex ℝ _ hp hu ht0 ht.1.le (by ring)
    obtain ⟨k, hk⟩ := hne _ hq
    have hqj : ((1 - t) • p + t • u) j = 0 := by simp [hpj, huj]
    have hqk := hmiserly _ hq j hqj k hk
    have hkj : k = j := by
      by_contra hkj
      have hpos : 0 < ((1 - t) • p + t • u) k :=
        add_pos_of_nonneg_of_pos (mul_nonneg ht0 (hp.1 k)) (mul_pos ht.1 (huk k hkj))
      exact hpos.ne' hqk
    exact ⟨hq, hkj ▸ hk⟩
  have hzero : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by
    rw [closure_Ioc (by norm_num : (0 : ℝ) ≠ 1)]
    simp
  have hz := (closure_minimal hmem ((hclosed j).preimage hpath)) hzero
  simpa using hz.2

/-- Complete a matching after the last player chooses the missing room. -/
theorem exists_perm_of_secretive {m : ℕ}
    (D : Fin (m + 1) → Set (Fin (m + 1)))
    (hlast : (D (Fin.last m)).Nonempty)
    (hsecret : ∀ j₀ : Fin (m + 1),
      ∃ σ : Fin m ≃ {j // j ≠ j₀}, ∀ i, (σ i : Fin (m + 1)) ∈ D i.castSucc) :
    ∃ τ : Equiv.Perm (Fin (m + 1)), ∀ i, τ i ∈ D i := by
  obtain ⟨j₀, hj₀⟩ := hlast
  obtain ⟨σ, hσ⟩ := hsecret j₀
  let f : Fin (m + 1) → Fin (m + 1) :=
    Fin.lastCases j₀ (fun i => (σ i : Fin (m + 1)))
  have hf : Function.Injective f := by
    intro i k hik
    cases i using Fin.lastCases with
    | last =>
        cases k using Fin.lastCases with
        | last => rfl
        | cast k =>
            exact False.elim ((σ k).property (by simpa [f] using hik.symm))
    | cast i =>
        cases k using Fin.lastCases with
        | last =>
            exact False.elim ((σ i).property (by simpa [f] using hik))
        | cast k =>
            congr 1
            exact σ.injective (Subtype.ext (by simpa [f] using hik))
  refine ⟨Equiv.ofBijective f hf.bijective_of_finite, ?_⟩
  intro i
  cases i using Fin.lastCases with
  | last => simpa [f] using hj₀
  | cast i => simpa [f] using hσ i

end TopComb.FairDivision
