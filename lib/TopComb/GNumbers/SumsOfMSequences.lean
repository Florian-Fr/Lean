module

public import Mathlib.Order.Prod.Lex.Basic
public import TopComb.GTheorem.MSequence

/-!
# Sums of M-sequences and graded modules generated in degree zero

* `TopComb.GNumbers.exists_isMSequence_sum_eq_finrank`: **the Hilbert function of a graded module
  generated in degree zero is a sum of M-sequences.** Let `N` be a submodule of the free module
  `K[x]^κ`. There are sequences `g_u`, `u ∈ κ`, each of them zero or an M-sequence, such that the
  image of the vectors of homogeneous polynomials of degree `i` in the quotient by `N` has dimension
  `∑ u, g_u(i)`.
* `TopComb.GNumbers.isMSequence_sum`: **a sum of M-sequences whose first entry is replaced by `1` is
  an M-sequence.**

These are two of the implications in Theorem 6.4 of arXiv:2604.16905. The first one is proved with
standard monomials of the free module, ordered lexicographically with the position first. For the
second one, two order ideals of monomials in disjoint sets of variables are united.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open MvPolynomial Module TopComb.GTheorem

namespace TopComb.GNumbers

/-! ### Sums -/

/-- The union of two order ideals of monomials in disjoint sets of variables: if `a` and `b` are
M-sequences, then `(1, a_1 + b_1, a_2 + b_2, …)` is an M-sequence. -/
theorem isMSequence_add {a b : ℕ → ℕ} (ha : IsMSequence a) (hb : IsMSequence b) :
    IsMSequence fun i => if i = 0 then 1 else a i + b i := by
  obtain ⟨r, M, hM, hM0, ha⟩ := ha
  obtain ⟨r', M', hM', hM0', hb⟩ := hb
  let E : (Fin r →₀ ℕ) → (Fin r ⊕ Fin r' →₀ ℕ) := Finsupp.embDomain Function.Embedding.inl
  let E' : (Fin r' →₀ ℕ) → (Fin r ⊕ Fin r' →₀ ℕ) := Finsupp.embDomain Function.Embedding.inr
  have hE : Function.Injective E := Finsupp.embDomain_injective _
  have hE' : Function.Injective E' := Finsupp.embDomain_injective _
  have hl : ∀ m v, E m (Sum.inl v) = m v := fun m v =>
    Finsupp.embDomain_apply_self Function.Embedding.inl m v
  have hr : ∀ m v, E m (Sum.inr v) = 0 := fun m v =>
    Finsupp.embDomain_of_notMem_range _ m _ (by rintro ⟨x, hx⟩; exact absurd hx (by simp))
  have hl' : ∀ m v, E' m (Sum.inl v) = 0 := fun m v =>
    Finsupp.embDomain_of_notMem_range _ m _ (by rintro ⟨x, hx⟩; exact absurd hx (by simp))
  have hr' : ∀ m v, E' m (Sum.inr v) = m v := fun m v =>
    Finsupp.embDomain_apply_self Function.Embedding.inr m v
  have hdeg : ∀ m, (E m).degree = m.degree := fun m => by
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_sum_type]
    simp only [hl, hr, Finset.sum_const_zero, add_zero]
  have hdeg' : ∀ m, (E' m).degree = m.degree := fun m => by
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_sum_type]
    simp only [hl', hr', Finset.sum_const_zero, zero_add]
  have hfin : ∀ (n i : ℕ) (S : Set (Fin n →₀ ℕ)), {m ∈ S | m.degree = i}.Finite := fun n i S =>
    (Finsupp.finite_of_degree_le i).subset fun m hm => hm.2.le
  have hsep : ∀ (n i : ℕ) (S : Set (Fin n →₀ ℕ)) (F : (Fin n →₀ ℕ) → (Fin r ⊕ Fin r' →₀ ℕ)),
      (∀ m, (F m).degree = m.degree) →
      {m ∈ F '' S | m.degree = i} = F '' {m ∈ S | m.degree = i} := fun n i S F hF => by
    ext m
    constructor
    · rintro ⟨⟨m, h1, rfl⟩, h2⟩
      exact ⟨m, ⟨h1, (hF m).symm.trans h2⟩, rfl⟩
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨m, h1, rfl⟩, (hF m).trans h2⟩
  have hE0 : E 0 = 0 := Finsupp.embDomain_zero _
  refine isMSequence_of_finite (M := E '' M ∪ E' '' M') ?_ (Or.inl ⟨0, hM0, hE0⟩) fun i => ?_
  · refine IsLowerSet.union ?_ ?_
    · rintro _ m' hm ⟨m, h1, rfl⟩
      refine ⟨m'.comapDomain Sum.inl Sum.inl_injective.injOn, hM (fun v => ?_) h1, ?_⟩
      · rw [Finsupp.comapDomain_apply, ← hl m v]
        exact hm _
      · ext (v | v)
        · rw [hl, Finsupp.comapDomain_apply]
        · have := hm (Sum.inr v)
          rw [hr] at this ⊢
          omega
    · rintro _ m' hm ⟨m, h1, rfl⟩
      refine ⟨m'.comapDomain Sum.inr Sum.inr_injective.injOn, hM' (fun v => ?_) h1, ?_⟩
      · rw [Finsupp.comapDomain_apply, ← hr' m v]
        exact hm _
      · ext (v | v)
        · have := hm (Sum.inl v)
          rw [hl'] at this ⊢
          omega
        · rw [hr', Finsupp.comapDomain_apply]
  · split_ifs with hi
    · subst hi
      refine Set.ncard_eq_one.mpr ⟨0, Set.ext fun m => ⟨fun hm =>
        (Finsupp.degree_eq_zero_iff m).mp hm.2, ?_⟩⟩
      rintro rfl
      exact ⟨Or.inl ⟨0, hM0, hE0⟩, map_zero _⟩
    · have h1 : {m ∈ E '' M ∪ E' '' M' | m.degree = i} =
          E '' {m ∈ M | m.degree = i} ∪ E' '' {m ∈ M' | m.degree = i} := by
        rw [← hsep _ i M E hdeg, ← hsep _ i M' E' hdeg']
        exact Set.ext fun m => or_and_right
      rw [h1, Set.ncard_union_eq ?_ ((hfin _ _ _).image _) ((hfin _ _ _).image _),
        Set.ncard_image_of_injective _ hE, Set.ncard_image_of_injective _ hE', ha, hb]
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨m, h1, rfl⟩ ⟨m', h2, h3⟩
      refine hi (h1.2.symm.trans ((Finsupp.degree_eq_zero_iff m).mpr (Finsupp.ext fun v => ?_)))
      rw [← hl, ← h3, hl', Finsupp.zero_apply]

/-- **A sum of M-sequences whose first entry is replaced by `1` is an M-sequence**, for a sum with
at least one term. This is an implication of Theorem 6.4 of arXiv:2604.16905. -/
theorem isMSequence_sum {κ : Type*} {S : Finset κ} (hS : S.Nonempty) {g : κ → ℕ → ℕ}
    (hg : ∀ u ∈ S, IsMSequence (g u)) :
    IsMSequence fun i => if i = 0 then 1 else ∑ u ∈ S, g u i := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton u =>
    have h1 := hg u (Finset.mem_singleton_self u)
    refine (funext fun i => ?_ : (fun i => _) = g u) ▸ h1
    split_ifs with hi
    · rw [hi, h1.zero]
    · rw [Finset.sum_singleton]
  | cons u S hu hS ih =>
    have h1 := isMSequence_add (hg u (Finset.mem_cons_self u S))
      (ih fun w hw => hg w (Finset.mem_cons_of_mem hw))
    refine (funext fun i => ?_ : (fun i => _) = _) ▸ h1
    split_ifs with hi
    · rfl
    · rw [Finset.sum_cons]

/-! ### Graded modules generated in degree zero -/

section Modules

variable {κ ι K : Type*} [Field K]

variable (κ ι K) in
/-- The vectors of homogeneous polynomials of degree `i`: the part of degree `i` of the free module
`K[x]^κ` with all generators in degree zero. -/
noncomputable def freePiece (i : ℕ) : Submodule K (κ → MvPolynomial ι K) :=
  Submodule.pi Set.univ fun _ => homogeneousSubmodule ι K i

theorem mem_freePiece {i : ℕ} {f : κ → MvPolynomial ι K} :
    f ∈ freePiece κ ι K i ↔ ∀ u, (f u).IsHomogeneous i :=
  ⟨fun h u => h u (Set.mem_univ u), fun h u _ => h u⟩

variable [LinearOrder κ] [LinearOrder ι]

/-- The monomial `x^m` in the position `u` of the free module. -/
noncomputable def positionMonomial (x : κ ×ₗ Lex (ι →₀ ℕ)) : κ → MvPolynomial ι K :=
  Pi.single (ofLex x).1 (monomial (ofLex (ofLex x).2) 1)

/-- The monomials `x^m` whose copy in the position `u` is not, modulo `N`, a linear combination of
smaller monomials of the same degree. The monomials of the free module are ordered by the position
and then lexicographically. -/
def standardMonomialsAt (N : Submodule (MvPolynomial ι K) (κ → MvPolynomial ι K)) (u : κ) :
    Set (ι →₀ ℕ) :=
  {m | positionMonomial (toLex (u, toLex m)) ∉ N.restrictScalars K ⊔
    Submodule.span K (positionMonomial '' {y : κ ×ₗ Lex (ι →₀ ℕ) |
      (ofLex (ofLex y).2).degree = m.degree ∧ y < toLex (u, toLex m)})}

theorem isLowerSet_standardMonomialsAt (N : Submodule (MvPolynomial ι K) (κ → MvPolynomial ι K))
    (u : κ) : IsLowerSet (standardMonomialsAt N u) := by
  intro m m' hm hmem hm'
  refine hmem ?_
  obtain ⟨c, rfl⟩ := exists_add_of_le hm
  -- Multiply the representation of the smaller monomial by the monomial `c`.
  let T : (κ → MvPolynomial ι K) →ₗ[K] (κ → MvPolynomial ι K) :=
    ((LinearMap.lsmul (MvPolynomial ι K) (κ → MvPolynomial ι K)) (monomial c 1)).restrictScalars K
  have hT : ∀ (w : κ) (n : ι →₀ ℕ), positionMonomial (K := K) (toLex (w, toLex (n + c))) =
      T (positionMonomial (toLex (w, toLex n))) := fun w n => by
    change Pi.single w (monomial (n + c) 1) = (monomial c (1 : K)) • Pi.single w (monomial n 1)
    rw [← Pi.single_smul, smul_eq_mul, monomial_mul_monomial, mul_one, add_comm]
  rw [hT]
  have h2 : (N.restrictScalars K ⊔ Submodule.span K (positionMonomial ''
      {y : κ ×ₗ Lex (ι →₀ ℕ) | (ofLex (ofLex y).2).degree = m'.degree ∧
        y < toLex (u, toLex m')})).map T ≤
      N.restrictScalars K ⊔ Submodule.span K (positionMonomial ''
        {y : κ ×ₗ Lex (ι →₀ ℕ) | (ofLex (ofLex y).2).degree = (m' + c).degree ∧
          y < toLex (u, toLex (m' + c))}) := by
    rw [Submodule.map_sup, Submodule.map_span]
    refine sup_le_sup ?_ (Submodule.span_mono ?_)
    · rintro _ ⟨p, hp, rfl⟩
      exact N.smul_mem _ hp
    · rintro _ ⟨_, ⟨y, ⟨h3, h4⟩, rfl⟩, rfl⟩
      refine ⟨toLex ((ofLex y).1, toLex (ofLex (ofLex y).2 + c)), ⟨?_, ?_⟩, hT _ _⟩
      · change (ofLex (ofLex y).2 + c).degree = _
        rw [map_add, map_add, h3]
      · rw [Prod.Lex.lt_iff] at h4 ⊢
        refine h4.imp id fun h => ⟨h.1, ?_⟩
        change toLex (ofLex (ofLex y).2 + c) < toLex (m' + c)
        rw [toLex_add, toLex_add]
        exact add_lt_add_left h.2 _
  exact h2 ⟨_, hm', rfl⟩

variable [Fintype κ] [Finite ι]

/-- The dimension of the part of degree `i` of a graded module generated in degree zero is the
number of standard monomials of degree `i` in all positions. -/
theorem sum_ncard_standardMonomialsAt (N : Submodule (MvPolynomial ι K) (κ → MvPolynomial ι K))
    (i : ℕ) : ∑ u, {m ∈ standardMonomialsAt N u | m.degree = i}.ncard =
      finrank K ((freePiece κ ι K i).map (N.restrictScalars K).mkQ) := by
  have := Fintype.ofFinite ι
  let S := {x : κ ×ₗ Lex (ι →₀ ℕ) // (ofLex (ofLex x).2).degree = i}
  have hfinset : {m : ι →₀ ℕ | m.degree = i}.Finite :=
    (Finsupp.finite_of_degree_le i).subset fun m hm => le_of_eq hm
  have hfin : Finite S := by
    have := hfinset.to_subtype
    let f : S → κ × {m : ι →₀ ℕ | m.degree = i} := fun x =>
      ((ofLex x.1).1, ⟨ofLex (ofLex x.1).2, x.2⟩)
    refine Finite.of_injective f fun a b h => Subtype.ext (ofLex.injective (Prod.ext ?_ ?_))
    · exact congrArg (fun y => y.1) h
    · exact ofLex.injective (congrArg (fun y => (y.2 : ι →₀ ℕ)) h)
  let v : S → (κ → MvPolynomial ι K) := fun x => positionMonomial x.1
  have hspan : freePiece κ ι K i = Submodule.span K (v '' Set.univ) := by
    refine le_antisymm (fun f hf => ?_) (Submodule.span_le.mpr ?_)
    · rw [← Finset.univ_sum_single f]
      refine Submodule.sum_mem _ fun u _ => ?_
      have hu := mem_freePiece.mp hf u
      have h1 : (Pi.single u (f u) : κ → MvPolynomial ι K) =
          LinearMap.single K (fun _ => MvPolynomial ι K) u (f u) := rfl
      rw [h1, (f u).as_sum, map_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      have h2 : (monomial m ((f u).coeff m) : MvPolynomial ι K) =
          (f u).coeff m • monomial m 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      have h3 : m.degree = i := by
        by_contra hne
        exact mem_support_iff.mp hm (hu.coeff_eq_zero hne)
      rw [h2, map_smul]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨toLex (u, toLex m), h3⟩, Set.mem_univ _, rfl⟩)
    · rintro _ ⟨x, -, rfl⟩
      refine mem_freePiece.mpr fun w => ?_
      by_cases hw : w = (ofLex x.1).1
      · subst hw
        change (Pi.single _ _ : κ → MvPolynomial ι K) _ |>.IsHomogeneous i
        rw [Pi.single_eq_same]
        exact isHomogeneous_monomial 1 x.2
      · change (Pi.single _ _ : κ → MvPolynomial ι K) _ |>.IsHomogeneous i
        rw [Pi.single_eq_of_ne hw]
        exact isHomogeneous_zero _ _ _
  rw [hspan, AlgebraicShifting.finrank_map_mkQ_span_eq_ncard isLowerSet_univ, Set.inter_univ]
  have key : ∀ x : S, positionMonomial (K := K) '' {y : κ ×ₗ Lex (ι →₀ ℕ) |
      (ofLex (ofLex y).2).degree = (ofLex (ofLex x.1).2).degree ∧ y < x.1} = v '' {y | y < x} := by
    intro x
    ext p
    constructor
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨y, h1.trans x.2⟩, h2, rfl⟩
    · rintro ⟨y, h1, rfl⟩
      exact ⟨y.1, ⟨y.2.trans x.2.symm, h1⟩, rfl⟩
  have hmem : ∀ x : S, x ∈ AlgebraicShifting.greedySet v (N.restrictScalars K) ↔
      ofLex (ofLex x.1).2 ∈ standardMonomialsAt N (ofLex x.1).1 := fun x => by
    rw [AlgebraicShifting.mem_greedySet, ← key]
    rfl
  have hfin' : ∀ u, Finite {m ∈ standardMonomialsAt N u | m.degree = i} := fun u =>
    (hfinset.subset (Set.sep_subset_ofPred _ _)).to_subtype
  have h1 : Nat.card (Σ u, {m ∈ standardMonomialsAt N u | m.degree = i}) =
      ∑ u, {m ∈ standardMonomialsAt N u | m.degree = i}.ncard := Nat.card_sigma
  rw [← h1, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun y => ⟨⟨toLex (y.1, toLex y.2.1), y.2.2.2⟩, (hmem _).mpr y.2.2.1⟩
      invFun := fun x => ⟨(ofLex x.1.1).1, ofLex (ofLex x.1.1).2, (hmem _).mp x.2, x.1.2⟩
      left_inv := fun y => rfl
      right_inv := fun x => rfl }

end Modules

/-- **The Hilbert function of a graded module generated in degree zero is a sum of M-sequences.**
Let `N` be a submodule of the free module `K[x]^κ`, for finite sets of variables and of positions.
There are sequences `g_u`, `u ∈ κ`, each of them zero or an M-sequence, such that for every `i` the
image of the vectors of homogeneous polynomials of degree `i` in the quotient by `N` has dimension
`∑ u, g_u(i)`. This is an implication of Theorem 6.4 of arXiv:2604.16905. -/
theorem exists_isMSequence_sum_eq_finrank {κ ι K : Type*} [Fintype κ] [Finite ι] [Field K]
    (N : Submodule (MvPolynomial ι K) (κ → MvPolynomial ι K)) :
    ∃ g : κ → ℕ → ℕ, (∀ u, g u = 0 ∨ IsMSequence (g u)) ∧
      ∀ i, ∑ u, g u i = finrank K ((freePiece κ ι K i).map (N.restrictScalars K).mkQ) := by
  have := Fintype.ofFinite ι
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let _ : LinearOrder κ := LinearOrder.lift' (Fintype.equivFin κ) (Fintype.equivFin κ).injective
  refine ⟨fun u i => {m ∈ standardMonomialsAt N u | m.degree = i}.ncard, fun u => ?_,
    sum_ncard_standardMonomialsAt N⟩
  have hlow := isLowerSet_standardMonomialsAt N u
  by_cases h0 : 0 ∈ standardMonomialsAt N u
  · exact Or.inr (isMSequence_of_finite hlow h0 fun i => rfl)
  · refine Or.inl (funext fun i => ?_)
    refine (congrArg Set.ncard (Set.eq_empty_of_forall_notMem fun m hm => h0 ?_)).trans
      (Set.ncard_empty _)
    exact hlow (fun _ => Nat.zero_le _) hm.1

end TopComb.GNumbers
