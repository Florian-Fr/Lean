module

public import TopComb.Kneser.Complex
public import TopComb.Kneser.Family

@[expose] public section

/-!
# Kneser colorings and odd constraint maps on deleted joins

A coloring of the Kneser graph of the nonfaces of a complex gives an odd map on the deleted
join of its ambient simplex. At a zero, the two join weights are equal and both supports belong
to the complex. This is the constraint map of Lemma 4.2 of arXiv:2010.11996, with target
dimension one greater than the number of colors.

The constraints are polynomials: sum the coordinate monomials corresponding to the forbidden
sets in each color class. On nonnegative vectors their vanishing means that the support
contains no set from that class. Intersecting color classes cannot occur simultaneously in two
disjoint supports. Lemma 4.4 of arXiv:1607.01003 (`TopComb.exists_kgConstraint`) also turns a
coloring into a constraint map; the polynomials here are evaluated on the two rows of a
deleted-join point directly and need no normalization by the join weights.
-/

noncomputable section

open Finset

namespace TopComb.Embedding

/-- A polynomial detects whether the support contains a forbidden set. -/
def nonfacePolynomial {n : ℕ} (F : Set (Finset (Fin n))) (x : Fin n → ℝ) : ℝ :=
  ∑ s ∈ F.toFinite.toFinset, ∏ v ∈ s, x v

theorem continuous_nonfacePolynomial {n : ℕ} (F : Set (Finset (Fin n))) :
    Continuous (nonfacePolynomial F) := by
  unfold nonfacePolynomial
  fun_prop

theorem nonfacePolynomial_eq_zero_iff {n : ℕ} (F : Set (Finset (Fin n)))
    (x : Fin n → ℝ) (hx : ∀ v, 0 ≤ x v) :
    nonfacePolynomial F x = 0 ↔ ∀ s ∈ F, ¬ s ⊆ supp x := by
  classical
  rw [nonfacePolynomial, sum_eq_zero_iff_of_nonneg
    (fun s _ => prod_nonneg (fun v _ => hx v))]
  constructor
  · intro h s hs hsub
    have hzero := h s (F.toFinite.mem_toFinset.mpr hs)
    exact (prod_ne_zero_iff.mpr (fun v hv => mem_supp.mp (hsub hv))) hzero
  · intro h s hs
    by_contra hn
    apply h s (F.toFinite.mem_toFinset.mp hs)
    intro v hv
    exact mem_supp.mpr ((prod_ne_zero_iff.mp hn) v hv)

theorem nonfacePolynomial_eq_zero_of_intersecting {n : ℕ}
    {F : Set (Finset (Fin n))} (hF : F.Intersecting) {x y : Fin n → ℝ}
    (hx : ∀ v, 0 ≤ x v) (hy : ∀ v, 0 ≤ y v) (hdisj : Disjoint (supp x) (supp y))
    (heq : nonfacePolynomial F x = nonfacePolynomial F y) :
    nonfacePolynomial F x = 0 ∧ nonfacePolynomial F y = 0 := by
  have hzero : nonfacePolynomial F x = 0 := by
    by_contra hn
    have hn' : nonfacePolynomial F y ≠ 0 := heq ▸ hn
    have hnx := (nonfacePolynomial_eq_zero_iff F x hx).not.mp hn
    have hny := (nonfacePolynomial_eq_zero_iff F y hy).not.mp hn'
    push Not at hnx hny
    obtain ⟨s, hs, hsub⟩ := hnx
    obtain ⟨t, ht, hsub'⟩ := hny
    exact hF hs ht (hdisj.mono hsub hsub')
  exact ⟨hzero, heq ▸ hzero⟩

/-- Interchange of the two factors of the deleted join. -/
def deletedJoinSwap {N : ℕ} : C(↥(J 2 N), ↥(J 2 N)) :=
  ⟨fun z => ⟨tupAct (Equiv.swap (0 : Fin 2) 1) z.val,
    tupAct_mem_J (Equiv.swap (0 : Fin 2) 1) z.property⟩, by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      exact (continuous_apply ((Equiv.swap (0 : Fin 2) 1).symm i)).comp
        continuous_subtype_val⟩

@[simp] theorem deletedJoinSwap_zero {N : ℕ} (z : ↥(J 2 N)) :
    (deletedJoinSwap z).val 0 = z.val 1 := by simp [deletedJoinSwap, tupAct]

@[simp] theorem deletedJoinSwap_one {N : ℕ} (z : ↥(J 2 N)) :
    (deletedJoinSwap z).val 1 = z.val 0 := by simp [deletedJoinSwap, tupAct]

/-- An odd constraint map with one coordinate for the join weights and one per color class.
Lemma 4.2 of arXiv:2010.11996, with its intended target `ℝ^(c+1)`. -/
theorem exists_constraint_map {N c : ℕ} (K : Cx N)
    (hc : (kneserGraph K.nonfaces).Colorable c) :
    ∃ Ψ : C(↥(J 2 N), EuclideanSpace ℝ (Fin (c+1))),
      (∀ z, Ψ (deletedJoinSwap z) = -Ψ z) ∧
      ∀ z, Ψ z = 0 → tw z.val 0 = 1/2 ∧ tw z.val 1 = 1/2 ∧
        (2 : ℝ) • z.val 0 ∈ K.space ∧ (2 : ℝ) • z.val 1 ∈ K.space := by
  classical
  have hne : ∅ ∉ K.nonfaces := fun h => Finset.not_nonempty_empty h.1
  obtain ⟨C, hC, cover⟩ := (colorable_iff_intersecting_cover hne).mp hc
  let coords (z : ↥(J 2 N)) : Fin (c+1) → ℝ := Fin.cons (tw z.val 0 - tw z.val 1)
    (fun i => nonfacePolynomial (C i) (z.val 0) - nonfacePolynomial (C i) (z.val 1))
  have hcoords : Continuous coords := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (((continuous_apply 0).comp continuous_tw).comp continuous_subtype_val).sub
        (((continuous_apply 1).comp continuous_tw).comp continuous_subtype_val)
    · exact ((continuous_nonfacePolynomial (C j)).comp
        ((continuous_apply 0).comp continuous_subtype_val)).sub
        ((continuous_nonfacePolynomial (C j)).comp
          ((continuous_apply 1).comp continuous_subtype_val))
  let Ψ : C(↥(J 2 N), EuclideanSpace ℝ (Fin (c+1))) :=
    ⟨fun z => WithLp.toLp 2 (coords z), (PiLp.continuous_toLp 2 _).comp hcoords⟩
  refine ⟨Ψ, ?_, ?_⟩
  · intro z
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Ψ, coords, tw, sub_eq_add_neg, add_comm]
    · simp [Ψ, coords, sub_eq_add_neg, add_comm]
  · intro z hz
    have hweights : tw z.val 0 = tw z.val 1 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin (c+1)) => v 0) hz
      exact sub_eq_zero.mp h
    have hsum : tw z.val 0 + tw z.val 1 = 1 := by
      simpa only [Fin.sum_univ_two] using sum_tw z.property
    have h0 : tw z.val 0 = 1/2 := by linarith
    have h1 : tw z.val 1 = 1/2 := by linarith
    have hsimplex (i : Fin 2) : (2 : ℝ) • z.val i ∈ Simplex N := by
      refine ⟨fun v => mul_nonneg (by norm_num) (z.property.1 i v), ?_⟩
      change (∑ v, 2 * z.val i v) = 1
      rw [← mul_sum]
      change 2 * tw z.val i = 1
      fin_cases i
      · change 2 * tw z.val 0 = 1
        rw [h0]
        norm_num
      · change 2 * tw z.val 1 = 1
        rw [h1]
        norm_num
    have hdisj : Disjoint (supp (z.val 0)) (supp (z.val 1)) :=
      z.property.2.2 0 1 (by decide)
    have hpolys (j : Fin c) : nonfacePolynomial (C j) (z.val 0) = 0 ∧
        nonfacePolynomial (C j) (z.val 1) = 0 := by
      apply nonfacePolynomial_eq_zero_of_intersecting (hC j)
        (z.property.1 0) (z.property.1 1) hdisj
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin (c+1)) => v j.succ) hz
      exact sub_eq_zero.mp h
    have hgood (i : Fin 2) : supp ((2 : ℝ) • z.val i) ∈ K.faces := by
      have hsi : (supp ((2 : ℝ) • z.val i)).Nonempty :=
        supp_nonempty_of_mem_Simplex (hsimplex i)
      by_contra hn
      have hnf : supp ((2 : ℝ) • z.val i) ∈ K.nonfaces := ⟨hsi, hn⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (cover ▸ hnf)
      have hpoly : nonfacePolynomial (C j) (z.val i) = 0 := by
        fin_cases i
        · exact (hpolys j).1
        · exact (hpolys j).2
      apply (nonfacePolynomial_eq_zero_iff (C j) (z.val i) (z.property.1 i)).mp hpoly _ hj
      rw [supp_smul (by norm_num)]
    exact ⟨h0, h1, ⟨(hsimplex 0).1, (hsimplex 0).2, hgood 0⟩,
      ⟨(hsimplex 1).1, (hsimplex 1).2, hgood 1⟩⟩

end TopComb.Embedding
