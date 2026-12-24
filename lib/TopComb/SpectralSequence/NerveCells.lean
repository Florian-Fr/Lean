module

public import TopComb.AcyclicCat.HallTheorem
public import TopComb.SpectralSequence.CellHomology
public import TopComb.SpectralSequence.CellRanks

/-!
# Spectral sequences converging to the cohomology of the nerve of a finite acyclic category

* `TopComb.finite_nerve_of_isAcyclicCat`: the nerve of a finite acyclic category has finitely many
  nondegenerate simplices.
* `TopComb.cellConvergence`: for a cell filtration of a simplicial set `X`, the spectral sequence of
  the cellular cochains converges to the cohomology of `X`.
* `TopComb.bigradedEulerChar_page_of_convergence`: if `X` has finitely many cells, then the pages of
  a spectral sequence that converges to the cohomology of `X` have the Euler characteristic of
  `X`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Module Opposite Simplicial SSet

universe u v w

namespace TopComb

/-- **The nerve of a finite acyclic category** has finitely many nondegenerate simplices. -/
theorem finite_nerve_of_isAcyclicCat (C : Type u) [Category.{v} C] [IsAcyclicCat C] [Finite C]
    [∀ x y : C, Finite (x ⟶ y)] : (nerve C).Finite := by
  have : (nerve C).HasDimensionLT (Nat.card C) := ⟨fun n hn ↦ by
    refine Set.eq_univ_of_forall fun s ↦ ?_
    by_contra hs
    have := AcyclicCat.lt_card_of_nonDegenerate
      ⟨s, (mem_nonDegenerate_iff_notMem_degenerate _ _).2 hs⟩
    lia⟩
  exact finite_of_hasDimensionLT _ (Nat.card C) fun i _ ↦ inferInstance

section Convergence

variable (R : Type w) [Ring R] (X : SSet.{u})

/-- The cohomology `H^d(X; R)` of the cellular cochains of a simplicial set, for `d ∈ ℤ`; it is zero
for `d < 0`. -/
abbrev cellCohomology (d : ℤ) : ModuleCat.{max u w} R :=
  ((cellCochains R R X ⊥).extend ComplexShape.embeddingUpNat).homology d

/-- `H^n(X; R)`, `n ∈ ℕ`, is the cohomology of the complex of cellular cochains in degree `n`. -/
def cellCohomologyNatEquiv (n : ℕ) :
    cellCohomology R X n ≃ₗ[R] (cellCochains R R X ⊥).homology n :=
  homologyExtendEquiv ComplexShape.embeddingUpNat (cellCochains R R X ⊥) rfl

theorem subsingleton_cellCohomology_of_neg {d : ℤ} (hd : d < 0) :
    Subsingleton (cellCohomology R X d) :=
  subsingleton_extend_homology ComplexShape.embeddingUpNat (cellCochains R R X ⊥) fun i hi ↦ by
    change (i : ℤ) = d at hi
    lia

variable {X}

/-- **The spectral sequence of a finite cell filtration** `X = X_b ⊇ ⋯ ⊇ X_a`, `X_{a-1} = ∅`,
converges to the cohomology of `X`. -/
def cellConvergence {F : ℤ →o X.Subcomplex} {a b : ℤ} (ha : F (a - 1) = ⊥) (hb : F b = ⊤) :
    SpectralSequence.Convergence (cellFiltration R R F).spectralSequence
      (fun d ↦ cellCohomology R X d) a b :=
  (isFiniteBetween_cellFiltration R R ha hb).convergence

theorem finite_cellPage [IsNoetherianRing R] [X.Finite] (F : ℤ →o X.Subcomplex) (r : ℤ)
    (hr : 0 ≤ r) (i : ℤ × ℤ) :
    Module.Finite R (((cellFiltration R R F).spectralSequence.page r hr).X i) :=
  (cellFiltration R R F).finite_page r hr i (finite_extend_cellCochains_X X R _)

variable [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{max u w} R]

/-- **The Euler characteristic of a page.** Let `X` be a simplicial set with finitely many
nondegenerate simplices. If a spectral sequence converges to the cohomology of `X`, then for every
page with finitely generated entries, only finitely many of which have positive rank, the sum of all
`(-1)^{p+q} rk E_n^{p,q}` is the alternating sum of the numbers of cells of `X`. -/
theorem bigradedEulerChar_page_of_convergence [X.Finite] {r₀ : ℤ}
    {E : CohomologicalSpectralSequence (ModuleCat.{max u w} R) r₀} {a b : ℤ}
    (h : SpectralSequence.Convergence E (fun d ↦ cellCohomology R X d) a b) (n : ℤ) (hn : r₀ ≤ n)
    (hE : ∀ i, Module.Finite R ((E.page n hn).X i))
    (hE' : (GradedObject.finrankSupport (E.page n hn).X).Finite) :
    SpectralSequence.bigradedEulerChar (E.page n hn).X =
      ∑ᶠ m : ℕ, ((m : ℤ).negOnePow : ℤ) * Nat.card (X.nonDegenerate m) :=
  (h.bigradedEulerChar_eq n hn hE hE').trans
    ((finsum_negOnePow_extend_homology ComplexShape.embeddingUpNat (cellCochains R R X ⊥)).trans
      (finsum_finrank_cellCochains_homology R))

end Convergence

end TopComb
