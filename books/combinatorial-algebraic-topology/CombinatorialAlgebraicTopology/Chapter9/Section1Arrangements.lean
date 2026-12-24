module

public import CombinatorialAlgebraicTopology.Chapter9.Section1Posets
public import TopComb.Arrangement.Regions
public import TopComb.Trisp.OfComplex

/-!
# Chapter 9, Section 1: the cohomology of the complement of a subspace arrangement

D. N. Kozlov, *Combinatorial Algebraic Topology*, Subsection 9.1.2, p. 132: Theorem 9.6, the formula
of Goresky and MacPherson for the cohomology of the complement of a subspace arrangement, with the
display (9.1), Proposition 9.7 on the sums of the Betti numbers, and the text after it on real
hyperplane arrangements and the braid arrangement.

A subspace arrangement is a family `A : Fin n → Submodule k (Fin d → k)` with
`IsLinearSubspaceArrangement A`, where `k` is the field of the real or of the complex numbers
(`RCLike k`); its complement is `arrangementComplement A`, and its intersection lattice, ordered by
reverse inclusion, is `IntersectionLattice A` with the least element `⊥`, that is, `k^d`.

* `H̃ⁱ(M; N)` is `augCellCohomology R N (TopCat.toSSet.obj (TopCat.of M)) i`, the cohomology of the
  augmented cochain complex of the singular simplices, with coefficients in a module `N` over a ring
  `R`; see `theorem_9_6_reducedCohomology`.
* `H̃_j(Δ(0̂, x); N)` is `augCellHomology R N (nerve (Set.Ioo ⊥ x)) j` for `j ∈ ℤ`, the homology of
  the augmented chain complex of the order complex of the open interval. In degree `-1` it is `N`
  for the empty interval; see `theorem_9_6_reducedHomology`.
* `codim_ℝ(x)` is `realCodim A x`, the dimension over `ℝ` of `k^d / x`.
* Betti numbers are `TauCeti.bettiNumber R M i`, the ranks of the singular homology modules, and
  the sums over all degrees are the finite sums `∑ᶠ i`.
-/

@[expose] public section

open CategoryTheory Module Set TauCeti TauCeti.AbstractSimplicialComplex TopComb
open scoped DirectSum Nat Simplicial

namespace CombinatorialAlgebraicTopology

/-! ### Theorem 9.6: reduced homology and cohomology -/

/-- **Theorem 9.6** (p. 132), the groups on the left side. For a space `Y`, the reduced cohomology
`H̃ⁱ(Y; N)` is the singular cohomology for `i ≥ 1`, and `H⁰(Y; N) ≅ H̃⁰(Y; N) ⊕ N` for a nonempty
space. -/
theorem theorem_9_6_reducedCohomology (R : Type) [CommRing R] (N : Type) [AddCommGroup N]
    [Module R N] (Y : Type) [TopologicalSpace Y] :
    (∀ i : ℕ, Nonempty (augCellCohomology R N (TopCat.toSSet.obj (TopCat.of Y)) (i + 1) ≃ₗ[R]
      (TopCat.of Y).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R N) (i + 1))) ∧
    (Nonempty Y → Nonempty ((TopCat.of Y).singularCohomology (ModuleCat.of R R) R
      (ModuleCat.of R N) 0 ≃ₗ[R]
        augCellCohomology R N (TopCat.toSSet.obj (TopCat.of Y)) 0 × N)) :=
  ⟨nonempty_reducedCohomology_succ_equiv R N (TopCat.of Y),
    fun h => nonempty_reducedCohomology_zero_equiv R N (TopCat.of Y) (h := h)⟩

/-- **Theorem 9.6** (p. 132), the groups on the right side. The reduced homology `H̃_j(Δ(P); N)` of
the order complex of a partially ordered set `P`: it is `N` for `P = ∅` and `j = -1`, and zero for
`P = ∅` and `j ≠ -1`. For `P ≠ ∅` it vanishes for `j < 0`, one has `H₀(Δ(P); N) ≅ H̃₀(Δ(P); N) ⊕ N`,
and in positive degrees it is the singular homology of the geometric realization. -/
theorem theorem_9_6_reducedHomology (R : Type) [Ring R] (N : Type) [AddCommGroup N] [Module R N]
    (P : Type) [PartialOrder P] :
    (IsEmpty P → Nonempty (augCellHomology R N (nerve P) (-1) ≃ₗ[R] N) ∧
      ∀ j ≠ -1, Subsingleton (augCellHomology R N (nerve P) j)) ∧
    (Nonempty P → (∀ j < 0, Subsingleton (augCellHomology R N (nerve P) j)) ∧
      Nonempty (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) 0).obj
        (ModuleCat.of R N)).obj (TopCat.of (orderComplex P).Realization) ≃ₗ[R]
          augCellHomology R N (nerve P) 0 × N) ∧
      ∀ j : ℕ, Nonempty (augCellHomology R N (nerve P) (j + 1) ≃ₗ[R]
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) (j + 1)).obj
          (ModuleCat.of R N)).obj (TopCat.of (orderComplex P).Realization))) := by
  let e (j : ℕ) := (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) j).obj
    (ModuleCat.of R N)).mapIso (TopCat.isoOfHomeo (X := SSet.toTop.obj (nerve P))
      (Y := TopCat.of (orderComplex P).Realization)
        (posetNerveRealizationHomeomorph P))).toLinearEquiv
  constructor
  · intro h
    have h' : IsEmpty ((nerve P) _⦋0⦌) := ⟨fun s => h.false (s.obj 0)⟩
    exact ⟨nonempty_augCellHomology_neg_one_equiv R N _,
      fun j hj => subsingleton_augCellHomology_of_isEmpty R N _ hj⟩
  · intro h
    have h' : Nonempty ((nerve P) _⦋0⦌) := h.map nerveEquiv.symm
    refine ⟨fun j hj => ?_, ?_, fun j => ?_⟩
    · rcases (show j ≤ -1 by lia).lt_or_eq with hj | rfl
      · exact subsingleton_augCellHomology_of_lt R N _ hj
      · exact subsingleton_augCellHomology_neg_one R N _
    · obtain ⟨f⟩ := nonempty_augCellHomology_zero_equiv R N (nerve P)
      exact ⟨(e 0).symm ≪≫ₗ f⟩
    · obtain ⟨f⟩ := nonempty_augCellHomology_succ_equiv R N (nerve P) j
      exact ⟨f ≪≫ₗ e (j + 1)⟩

/-! ### Theorem 9.6: the formula -/

section Formula

variable {k : Type} [RCLike k] {n d : ℕ} (A : Fin n → Submodule k (Fin d → k))

/-- **Theorem 9.6** (p. 132), the codimension: `codim_ℝ(x)` is the dimension of `k^d / x` over the
real numbers, that is, the codimension over `k` for `k = ℝ`, and twice the codimension over `k` for
`k = ℂ`. -/
theorem theorem_9_6_codim (x : IntersectionLattice A) :
    realCodim A x = finrank ℝ k * finrank k ((Fin d → k) ⧸ x.toSubmodule) ∧
      finrank ℝ ℝ = 1 ∧ finrank ℝ ℂ = 2 :=
  ⟨(finrank_mul_finrank ℝ k _).symm, finrank_self ℝ, Complex.finrank_real_complex⟩

/-- **Theorem 9.6** (p. 132), display (9.1), the formula of Goresky and MacPherson: for a real or
complex subspace arrangement `A` with the intersection lattice `L_A` and for all `i ≥ 0`,
`H̃ⁱ(M_A) ≅ ⨁_{x ∈ L_A, x > 0̂} H̃_{codim_ℝ(x) - i - 2}(Δ(0̂, x))`,
with coefficients in every module `N` over a ring `R`, for example in `ℤ`. -/
theorem theorem_9_6 (hA : IsLinearSubspaceArrangement A) (R : Type) [Ring R] (N : Type)
    [AddCommGroup N] [Module R N] (i : ℕ) :
    Nonempty (augCellCohomology R N (TopCat.toSSet.obj (TopCat.of (arrangementComplement A)))
      i ≃ₗ[R] ⨁ x : {x : IntersectionLattice A // x ≠ ⊥},
        augCellHomology R N (nerve (Ioo ⊥ x.1)) ((realCodim A x.1 : ℤ) - i - 2)) := by
  classical
  have := Fintype.ofFinite {x : IntersectionLattice A // x ≠ ⊥}
  obtain ⟨e⟩ := nonempty_reducedCohomology_arrangementComplement_equiv A hA R N i
  exact ⟨e ≪≫ₗ (DirectSum.linearEquivFunOnFintype R _
    fun x : {x : IntersectionLattice A // x ≠ ⊥} =>
      augCellHomology R N (nerve (Ioo ⊥ x.1)) ((realCodim A x.1 : ℤ) - i - 2)).symm⟩

/-- **Theorem 9.6** (p. 132) for the singular cohomology with coefficients in a module over a
commutative ring: in positive degrees it is the direct sum of the display (9.1), and in degree `0`
there is one further summand `N`, if no member of the arrangement is the whole space. -/
theorem theorem_9_6_singular (hA : IsLinearSubspaceArrangement A) (R : Type) [CommRing R] (N : Type)
    [AddCommGroup N] [Module R N] :
    (∀ i : ℕ, 0 < i → Nonempty ((TopCat.of (arrangementComplement A)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R N) i ≃ₗ[R]
        ⨁ x : {x : IntersectionLattice A // x ≠ ⊥},
          augCellHomology R N (nerve (Ioo ⊥ x.1)) ((realCodim A x.1 : ℤ) - i - 2))) ∧
    ((∀ j, A j ≠ ⊤) → Nonempty ((TopCat.of (arrangementComplement A)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R N) 0 ≃ₗ[R]
        (⨁ x : {x : IntersectionLattice A // x ≠ ⊥},
          augCellHomology R N (nerve (Ioo ⊥ x.1)) ((realCodim A x.1 : ℤ) - (0 : ℕ) - 2)) × N)) := by
  constructor
  · intro i hi
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hi
    rw [zero_add]
    obtain ⟨e⟩ := theorem_9_6 A hA R N (i + 1)
    obtain ⟨f⟩ := (theorem_9_6_reducedCohomology R N (arrangementComplement A)).1 i
    exact ⟨f.symm ≪≫ₗ e⟩
  · intro h
    obtain ⟨e⟩ := theorem_9_6 A hA R N 0
    obtain ⟨f⟩ := (theorem_9_6_reducedCohomology R N (arrangementComplement A)).2
      (nonempty_arrangementComplement A h)
    exact ⟨f ≪≫ₗ e.prodCongr (LinearEquiv.refl R N)⟩

/-- The form of Theorem 9.6 (p. 132) for the integral singular homology, for an arrangement without
the whole space as a member: `H_i(M_A; ℤ)` is the product over `x > 0̂` of the reduced cohomology
groups `H̃^{codim_ℝ(x) - i - 2}(Δ(0̂, x); ℤ)`, with one further factor `ℤ` for `i = 0`. -/
theorem theorem_9_6_homology (h : ∀ j, A j ≠ ⊤) :
    (∀ i : ℕ, 0 < i → Nonempty (AlexanderDuality.singularHomology (ModuleCat.of ℤ ℤ) i
      (TopCat.of (arrangementComplement A)) ≃+
        ∀ x : {x : IntersectionLattice A // x ≠ ⊥},
          augCellCohomology ℤ ℤ (nerve (Ioo ⊥ x.1)) ((realCodim A x.1 : ℤ) - i - 2))) ∧
    Nonempty (AlexanderDuality.singularHomology (ModuleCat.of ℤ ℤ) 0
      (TopCat.of (arrangementComplement A)) ≃+
        ℤ × ∀ x : {x : IntersectionLattice A // x ≠ ⊥},
          augCellCohomology ℤ ℤ (nerve (Ioo ⊥ x.1)) ((realCodim A x.1 : ℤ) - (0 : ℕ) - 2)) :=
  ⟨fun _ hi => nonempty_homology_arrangementComplement_equiv A h hi,
    nonempty_homology_zero_arrangementComplement_equiv A h⟩

/-! ### Theorem 9.6: special arrangements -/

/-- Theorem 9.6 (p. 132) for an arrangement with the member `k^d`: it is the only member, the
complement is empty, the intersection lattice has only the element `0̂`, and both sides of the
display (9.1) are zero for `i ≥ 0`. -/
theorem theorem_9_6_whole (hA : IsLinearSubspaceArrangement A) {j : Fin n} (hj : A j = ⊤) :
    (∀ i, i = j) ∧ arrangementComplement A = ∅ ∧ (∀ x : IntersectionLattice A, x = ⊥) ∧
      ∀ (R : Type) [Ring R] (N : Type) [AddCommGroup N] [Module R N] (i : ℕ), Subsingleton
        (augCellCohomology R N (TopCat.toSSet.obj (TopCat.of (arrangementComplement A))) i) := by
  have hι : ∀ i, i = j := fun i => by_contra fun hi => hA j i (Ne.symm hi) (hj ▸ le_top)
  have h : ∀ x : IntersectionLattice A, x = ⊥ := fun x => by
    refine IntersectionLattice.toSubmodule_injective ?_
    obtain ⟨I, hI⟩ := (OrderDual.ofDual x).2
    rw [IntersectionLattice.toSubmodule_bot]
    refine hI.symm.trans (top_le_iff.1 (le_iInf₂ fun i _ => ?_))
    rw [hι i, hj]
  refine ⟨hι, eq_empty_of_forall_notMem fun v hv =>
    mem_arrangementComplement.1 hv j (hj ▸ Submodule.mem_top), h, fun R _ N _ _ i => ?_⟩
  obtain ⟨e⟩ := nonempty_reducedCohomology_arrangementComplement_equiv A hA R N i
  have : IsEmpty {x : IntersectionLattice A // x ≠ ⊥} := ⟨fun x => x.2 (h x.1)⟩
  exact e.injective.subsingleton

/-- Theorem 9.6 (p. 132) for the empty arrangement: the complement is `k^d`, the intersection
lattice has only the element `0̂`, and both sides of the display (9.1) are zero for `i ≥ 0`.
For `d = 0` the complement is a point. -/
theorem theorem_9_6_empty (hn : n = 0) :
    arrangementComplement A = univ ∧ (∀ x : IntersectionLattice A, x = ⊥) ∧
      ∀ (R : Type) [Ring R] (N : Type) [AddCommGroup N] [Module R N] (i : ℕ), Subsingleton
        (augCellCohomology R N (TopCat.toSSet.obj (TopCat.of (arrangementComplement A))) i) := by
  subst hn
  have h : ∀ x : IntersectionLattice A, x = ⊥ := fun x => by
    refine IntersectionLattice.toSubmodule_injective ?_
    obtain ⟨I, hI⟩ := (OrderDual.ofDual x).2
    rw [IntersectionLattice.toSubmodule_bot]
    exact hI.symm.trans (top_le_iff.1 (le_iInf₂ fun i _ => i.elim0))
  refine ⟨eq_univ_of_forall fun v => mem_arrangementComplement.2 fun i => i.elim0, h,
    fun R _ N _ _ i => ?_⟩
  obtain ⟨e⟩ := nonempty_reducedCohomology_arrangementComplement_equiv A
    (fun i => i.elim0) R N i
  have : IsEmpty {x : IntersectionLattice A // x ≠ ⊥} := ⟨fun x => x.2 (h x.1)⟩
  exact e.injective.subsingleton

/-- Theorem 9.6 (p. 132) for the arrangement with the origin of `k^d` as its only member, for
`d ≥ 1`: the only element `x > 0̂` of the intersection lattice is the origin, its interval `(0̂, x)`
is empty, and `H̃ⁱ(k^d ∖ {0}; N)` is `N` for `i = dim_ℝ(k^d) - 1` and zero for the other `i ≥ 0`. -/
theorem theorem_9_6_origin (hd : 0 < d) (R : Type) [Ring R] (N : Type) [AddCommGroup N]
    [Module R N] (i : ℕ) :
    (i + 1 = finrank ℝ (Fin d → k) → Nonempty (augCellCohomology R N (TopCat.toSSet.obj (TopCat.of
      (arrangementComplement fun _ : Fin 1 => (⊥ : Submodule k (Fin d → k))))) i ≃ₗ[R] N)) ∧
    (i + 1 ≠ finrank ℝ (Fin d → k) → Subsingleton (augCellCohomology R N (TopCat.toSSet.obj
      (TopCat.of (arrangementComplement fun _ : Fin 1 => (⊥ : Submodule k (Fin d → k))))) i)) := by
  let B : Fin 1 → Submodule k (Fin d → k) := fun _ => ⊥
  have h₀ : ∀ x : IntersectionLattice B, x ≠ ⊥ → x.toSubmodule = ⊥ := fun x hx => by
    obtain ⟨I, hI⟩ := (OrderDual.ofDual x).2
    rcases I.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · refine absurd (IntersectionLattice.toSubmodule_injective ?_) hx
      rw [IntersectionLattice.toSubmodule_bot]
      exact hI.symm.trans (by simp)
    · exact hI.symm.trans (le_bot_iff.1 (iInf₂_le j hj))
  have : Nontrivial (Submodule k (Fin d → k)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  let x₀ : {x : IntersectionLattice B // x ≠ ⊥} :=
    ⟨IntersectionLattice.mk ⊥ (apply_mem_intersections (A := B) 0), fun h => by
      have h' := congrArg IntersectionLattice.toSubmodule h
      rw [IntersectionLattice.toSubmodule_bot] at h'
      exact bot_ne_top h'⟩
  let _ : Unique {x : IntersectionLattice B // x ≠ ⊥} := ⟨⟨x₀⟩, fun x =>
    Subtype.ext (IntersectionLattice.toSubmodule_injective
      ((h₀ x.1 x.2).trans (h₀ x₀.1 x₀.2).symm))⟩
  have hc : realCodim B x₀.1 = finrank ℝ (Fin d → k) :=
    (Submodule.quotEquivOfEqBot ((⊥ : Submodule k (Fin d → k)).restrictScalars ℝ)
      (Submodule.restrictScalars_bot ℝ k _)).finrank_eq
  have he : IsEmpty (Ioo ⊥ x₀.1) := ⟨fun y => y.2.2.ne (IntersectionLattice.toSubmodule_injective
    ((h₀ y.1 (ne_bot_of_gt y.2.1)).trans (h₀ x₀.1 x₀.2).symm))⟩
  obtain ⟨e⟩ := nonempty_reducedCohomology_arrangementComplement_equiv B
    (fun i j hij => absurd (Subsingleton.elim i j) hij) R N i
  let e' := e ≪≫ₗ LinearEquiv.piUnique R (fun x : {x : IntersectionLattice B // x ≠ ⊥} =>
    augCellHomology R N (nerve (Ioo ⊥ x.1)) ((realCodim B x.1 : ℤ) - i - 2))
  obtain ⟨⟨f⟩, hf⟩ := (theorem_9_6_reducedHomology R N (Ioo ⊥ x₀.1)).1 he
  constructor
  · intro hi
    exact ⟨e' ≪≫ₗ augCellHomologyCongr R N _ (by
      change (realCodim B x₀.1 : ℤ) - i - 2 = -1
      rw [hc]
      lia) ≪≫ₗ f⟩
  · intro hi
    have := hf ((realCodim B x₀.1 : ℤ) - i - 2) (by rw [hc]; lia)
    exact e'.injective.subsingleton

end Formula

/-! ### Proposition 9.7 -/

/-- The sum of the Betti numbers in Proposition 9.7 (p. 132), for a real or complex arrangement
without the whole space as a member: only finitely many Betti numbers of the complement over a field
`F` are different from zero, and their sum is `1 + ∑_{x > 0̂} ∑_j dim H̃_j(Δ(0̂, x); F)`. -/
theorem proposition_9_7_sum {k : Type} [RCLike k] {n d : ℕ} (A : Fin n → Submodule k (Fin d → k))
    [Fintype {x : IntersectionLattice A // x ≠ ⊥}] (h : ∀ i, A i ≠ ⊤) (F : Type) [Field F] :
    (Function.support fun i => bettiNumber F (arrangementComplement A) i).Finite ∧
      ∑ᶠ i, bettiNumber F (arrangementComplement A) i = 1 +
        ∑ x : {x : IntersectionLattice A // x ≠ ⊥},
          ∑ᶠ j : ℤ, finrank F (augCellHomology F F (nerve (Ioo ⊥ x.1)) j) :=
  finsum_bettiNumber_arrangementComplement A F h

/-- **Proposition 9.7** (p. 132): for a real subspace arrangement, the sum of the Betti numbers of
its complement is equal to the sum of the Betti numbers of the complement of its complexification,
for the Betti numbers over every field and for the ranks of the integral homology groups. -/
theorem proposition_9_7 {n d : ℕ} (A : Fin n → Submodule ℝ (Fin d → ℝ)) :
    (∀ (F : Type) [Field F], ∑ᶠ i, bettiNumber F (arrangementComplement A) i =
      ∑ᶠ i, bettiNumber F (arrangementComplement fun j => complexify (A j)) i) ∧
    ∑ᶠ i, bettiNumber ℤ (arrangementComplement A) i =
      ∑ᶠ i, bettiNumber ℤ (arrangementComplement fun j => complexify (A j)) i :=
  ⟨fun F _ => finsum_bettiNumber_complexify A F, finsum_bettiNumber_int_complexify A⟩

/-- **The text after Proposition 9.7** (p. 132): the pieces into which the hyperplanes of a real
hyperplane arrangement cut the space, that is, the components of the complement, are finite in
number, and they are convex and open, so they are contractible. -/
theorem proposition_9_7_pieces {n d : ℕ} (A : Fin n → Submodule ℝ (Fin d → ℝ))
    (hA : ∀ i, IsCoatom (A i)) :
    Finite (ConnectedComponents (arrangementComplement A)) ∧ ∀ x : arrangementComplement A,
      Convex ℝ (Subtype.val '' connectedComponent x) ∧
        IsOpen (Subtype.val '' connectedComponent x : Set (Fin d → ℝ)) ∧
          ContractibleSpace (connectedComponent x) :=
  ⟨finite_connectedComponents_arrangementComplement hA,
    connectedComponent_arrangementComplement hA⟩

/-- **The text after Proposition 9.7** (p. 132): for a real hyperplane arrangement, the sum of the
nonreduced Betti numbers of the complement of its complexification is the number of the pieces, for
the Betti numbers over every field and for the ranks of the integral homology groups. -/
theorem proposition_9_7_hyperplanes {n d : ℕ} (A : Fin n → Submodule ℝ (Fin d → ℝ))
    (hA : ∀ i, IsCoatom (A i)) :
    (∀ (F : Type) [Field F],
      ∑ᶠ i, bettiNumber F (arrangementComplement fun j => complexify (A j)) i =
        Nat.card (ConnectedComponents (arrangementComplement A))) ∧
    ∑ᶠ i, bettiNumber ℤ (arrangementComplement fun j => complexify (A j)) i =
      Nat.card (ConnectedComponents (arrangementComplement A)) :=
  ⟨fun F _ => finsum_bettiNumber_complexify_eq_natCard hA F,
    finsum_bettiNumber_int_complexify_eq_natCard hA⟩

/-- **The text after Proposition 9.7** (p. 132): the real braid arrangement cuts `ℝ^d` into `d!`
pieces, and the sum of the Betti numbers of the complement of the complex braid arrangement is `d!`.
The pieces correspond to the orderings of the coordinates by `definition_9_5_braidPieces`. -/
theorem proposition_9_7_braid (d : ℕ) :
    Nat.card (ConnectedComponents (arrangementComplement (braidArrangement ℝ (Fin d)))) = d ! ∧
      (∀ (F : Type) [Field F],
        ∑ᶠ i, bettiNumber F (arrangementComplement (braidArrangement ℂ (Fin d))) i = d !) ∧
      ∑ᶠ i, bettiNumber ℤ (arrangementComplement (braidArrangement ℂ (Fin d))) i = d ! :=
  ⟨natCard_connectedComponents_braidComplement d,
    fun F _ => finsum_bettiNumber_braidArrangement d F, finsum_bettiNumber_int_braidArrangement d⟩

end CombinatorialAlgebraicTopology
