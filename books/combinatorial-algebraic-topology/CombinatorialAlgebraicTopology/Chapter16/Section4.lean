module

public import Mathlib.LinearAlgebra.Dimension.Localization
public import TopComb.SpectralSequence.NerveCells

/-!
# Chapter 16, Section 4: spectral sequences and nerves of acyclic categories

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 16.4, pp. 283–288.

This file contains Proposition 16.6 and the statement on the Euler characteristics of the tableaux
from the proof of Proposition 16.5.

Let `C` be a finite acyclic category: `[IsAcyclicCat C] [Finite C]`, with finite sets of morphisms.
The space `Δ(C)` is given by the nerve `nerve C`, with the nondegenerate simplices as cells. Its
cohomology `H^d(Δ(C); R)`, `d ∈ ℤ`, is `cellCohomology R (nerve C) d`, the cohomology of the
cochains on the cells, and `β_d(Δ(C))` is the rank of this module. The coefficients `R` are a
Noetherian ring with the rank–nullity property, for example a field or `ℤ`. A spectral sequence `E`
that converges to `H^*(Δ(C))` is given with the data `h : SpectralSequence.Convergence E H a b`: a
filtration `H^d = F^a H^d ⊇ ⋯ ⊇ F^{b+1} H^d = 0` and isomorphisms of the stable entries `E_∞^{p,q}`
with `F^p H^{p+q} / F^{p+1} H^{p+q}`. The spectral sequence of a cell filtration of `Δ(C)` is of
this form (`cell_filtration_converges`). The sum of the `rk E_n^{p,q}` over all `p + q = d` is
`SpectralSequence.diagonalRank (E.page n).X d`, and the sum of all `(-1)^{p+q} rk E_n^{p,q}` is
`SpectralSequence.bigradedEulerChar (E.page n).X`.
-/

@[expose] public section

open TopComb TopComb.SpectralSequence CategoryTheory HomologicalComplex Module Simplicial Opposite

namespace CombinatorialAlgebraicTopology

universe u v w

variable (R : Type w) [Ring R] (C : Type u) [Category.{v} C] [IsAcyclicCat C] [Finite C]
  [∀ x y : C, Finite (x ⟶ y)]

/-- The sums of this section: the ranks of the entries on the diagonal `p + q = d`, and the Euler
characteristic `χ(E_n^{*,*})` of a tableau (p. 286). -/
theorem rank_sums (X : GradedObject (ℤ × ℤ) (ModuleCat.{v} R)) :
    (∀ d, diagonalRank X d = ∑ᶠ p : ℤ, finrank R (X (p, d - p))) ∧
      bigradedEulerChar X =
        ∑ᶠ i : ℤ × ℤ, ((i.1 + i.2).negOnePow : ℤ) * finrank R (X i) :=
  ⟨fun _ ↦ rfl, rfl⟩

/-- **Cell filtrations of `Δ(C)`**: for subcomplexes `Δ(C) = Xₜ ⊇ ⋯ ⊇ X₀`, `X₋₁ = ∅`, the spectral
sequence of Section 16.2 converges to `H^*(Δ(C))`, and over a Noetherian ring all entries are
finitely generated. -/
theorem cell_filtration_converges [IsNoetherianRing R] {F : ℤ →o (nerve C).Subcomplex} {t : ℤ}
    (h₀ : F (-1) = ⊥) (ht : F t = ⊤) :
    Nonempty (Convergence (cellFiltration R R F).spectralSequence
      (fun d ↦ cellCohomology R (nerve C) d) 0 t) ∧
    ∀ (n : ℤ) (hn : 0 ≤ n) (i : ℤ × ℤ),
      Module.Finite R (((cellFiltration R R F).spectralSequence.page n).X i) :=
  have := finite_nerve_of_isAcyclicCat C
  ⟨⟨cellConvergence R (a := 0) h₀ ht⟩, fun n hn i ↦ finite_cellPage R F n hn i⟩

/-- **Fact** (p. 286). If `G` is an abelian group and `H` is a subgroup of `G`, then
`rk G = rk H + rk (G/H)`; this holds for the ranks as cardinal numbers. -/
theorem rank_fact (G : Type u) [AddCommGroup G] (H : AddSubgroup G) :
    Module.rank ℤ G = Module.rank ℤ H + Module.rank ℤ (G ⧸ H) :=
  ((add_comm _ _).trans (Submodule.rank_quotient_add_rank (AddSubgroup.toIntSubmodule H))).symm

variable {C}
variable {E : CohomologicalSpectralSequence (ModuleCat.{max u v w} R) 0} {a b : ℤ}
  (h : Convergence E (fun d ↦ cellCohomology R (nerve C) d) a b) (n : ℤ) (hn : 0 ≤ n)

include h in
omit [IsAcyclicCat C] [Finite C] [∀ x y : C, Finite (x ⟶ y)] in
/-- **Proposition 16.6**, vanishing (p. 286): if for some `n` one has `E_n^{p,q} = 0` for all `p`,
`q` with `p + q = d`, then `H^d(Δ(C)) = 0`. This holds for every ring `R`. For the homology see
`proposition_16_6_homology`. -/
theorem proposition_16_6_vanishing (d : ℤ)
    (hE : ∀ p q, p + q = d → Subsingleton ((E.page n).X (p, q))) :
    Subsingleton (cellCohomology R (nerve C) d) :=
  h.subsingleton n hn d hE

section Ranks

variable [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{max u v w} R]
  (hE : ∀ i, Module.Finite R ((E.page n).X i))

include h hE

omit [IsAcyclicCat C] [Finite C] [∀ x y : C, Finite (x ⟶ y)] in
/-- The proof of Proposition 16.6 (pp. 286–287): the ranks of the entries do not increase from one
tableau to the next, `rk E_{n+1}^{p,q} ≤ rk E_n^{p,q}`, and there are numbers `e_d ≥ 0` with
`∑_{p+q=d} rk E_n^{p,q} = β_d + e_d + e_{d-1}` for all `d`. -/
theorem proposition_16_6_ranks :
    (∀ i, finrank R ((E.page (n + 1)).X i) ≤ finrank R ((E.page n).X i)) ∧
    ∃ e : ℤ → ℕ, ∀ d, diagonalRank (E.page n).X d =
      finrank R (cellCohomology R (nerve C) d) + e d + e (d - 1) :=
  ⟨fun i ↦ finrank_page_le E i n hn (hE i) (n + 1) (by lia),
    h.exists_diagonalRank_eq n hn hE⟩

omit [IsAcyclicCat C] [Finite C] [∀ x y : C, Finite (x ⟶ y)] in
/-- **Proposition 16.6**, display (16.18) (p. 286): `β_d(Δ(C)) ≤ ∑_{p+q=d} rk E_n^{p,q}` for all `d`
and `n`. -/
theorem display_16_18 (d : ℤ) :
    finrank R (cellCohomology R (nerve C) d) ≤ diagonalRank (E.page n).X d :=
  h.finrank_le n hn hE d

omit [IsAcyclicCat C] [Finite C] [∀ x y : C, Finite (x ⟶ y)] in
/-- **Proposition 16.6**, display (16.19) (p. 286): for all `d` and `n`, the number
`β_d(Δ(C)) - β_{d-1}(Δ(C)) - β_{d+1}(Δ(C))` is at least
`∑_{p+q=d} rk E_n^{p,q} - ∑_{p+q=d-1} rk E_n^{p,q} - ∑_{p+q=d+1} rk E_n^{p,q}`. -/
theorem display_16_19 (d : ℤ) :
    (diagonalRank (E.page n).X d : ℤ) - diagonalRank (E.page n).X (d - 1) -
        diagonalRank (E.page n).X (d + 1) ≤
      (finrank R (cellCohomology R (nerve C) d) : ℤ) -
        finrank R (cellCohomology R (nerve C) (d - 1)) -
          finrank R (cellCohomology R (nerve C) (d + 1)) :=
  h.le_finrank_sub n hn hE d

/-- **The Euler characteristic of a tableau** (proof of Proposition 16.5, p. 286):
`χ(E_n^{*,*}) = χ(Δ(C))` for every `n`, where `χ(Δ(C))` is the alternating sum of the numbers of the
nondegenerate simplices of the nerve. The tableau is supposed to have only finitely many entries of
positive rank, so that `χ(E_n^{*,*})` is defined. -/
theorem euler_characteristic_tableau
    (hE' : (GradedObject.finrankSupport (E.page n).X).Finite) :
    bigradedEulerChar (E.page n).X =
      ∑ᶠ m : ℕ, ((m : ℤ).negOnePow : ℤ) * Nat.card ((nerve C).nonDegenerate m) :=
  have := finite_nerve_of_isAcyclicCat C
  bigradedEulerChar_page_of_convergence R h n hn hE hE'

end Ranks

omit [IsAcyclicCat C] [Finite C] [∀ x y : C, Finite (x ⟶ y)] in
/-- **Proposition 16.6** for the homology (p. 286), with coefficients in a field `k`: if for some
`n` one has `E_n^{p,q} = 0` for all `p`, `q` with `p + q = d`, then `H_d(Δ(C)) = 0`. Moreover the
numbers `β_d(Δ(C))` are the dimensions of the homology groups `H_d(Δ(C))`. -/
theorem proposition_16_6_homology (k : Type (max u v)) [Field k]
    {E : CohomologicalSpectralSequence (ModuleCat.{max u v} k) 0} {a b : ℤ}
    (h : Convergence E (fun d ↦ cellCohomology k (nerve C) d) a b) (n : ℤ) (hn : 0 ≤ n) (d : ℕ) :
    ((∀ p q, p + q = (d : ℤ) → Subsingleton ((E.page n).X (p, q))) →
      Subsingleton ((nerve C).homology (ModuleCat.of k k) d : ModuleCat.{max u v} k)) ∧
    finrank k (cellCohomology k (nerve C) d) =
      finrank k ((nerve C).homology (ModuleCat.of k k) d : ModuleCat.{max u v} k) := by
  refine ⟨fun hE ↦ ?_, ?_⟩
  · have := h.subsingleton n hn d hE
    exact (subsingleton_cellCochains_homology_iff k (nerve C) d).1
      (cellCohomologyNatEquiv k (nerve C) d).symm.injective.subsingleton
  · exact (cellCohomologyNatEquiv k (nerve C) d).finrank_eq.trans
      (finrank_cellCochains_homology k (nerve C) d)

end CombinatorialAlgebraicTopology
