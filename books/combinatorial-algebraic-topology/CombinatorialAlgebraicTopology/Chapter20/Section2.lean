module

public import TopComb.HomPlus.HomSpectralSequence

/-!
# Chapter 20, Section 2: the filtration by the support and its spectral sequence

D. N. Kozlov, *Combinatorial Algebraic Topology*, Subsection 20.2.1, pp. 354–356.

The graphs `T` and `G` are finite and may have loops; the vertices are linearly ordered. The
coefficients are a module `M` over a commutative ring `R`; the case of the book is `M = R`. The
cochains of `Hom₊(T, G)` in degree `n` are the functions on the simplices of dimension `n`, that is,
on the functions `η` with `∑ |η x| = n + 1`, and the simplices are oriented by the lexicographic
order of the vertices `(x, y)`. The cochains of `Hom(T, G)` are the cellular cochains for the
standard orientation of the products of simplices. The filtration `F^p C^n` is `suppFiltration`, and
`homPlusSS T.Adj G.Adj M` is the filtration of the complex extended by zero to the degrees in `ℤ`.
`SuppSets V p` is the set of the subsets `S` of `V` with `p + 1` elements, and `relOn T.Adj S` is
the adjacency relation of the induced subgraph `T[S]`.
-/

@[expose] public section

open Finset CategoryTheory
open TopComb TopComb.HomComplex TopComb.JoinComplex

namespace CombinatorialAlgebraicTopology

variable {V W : Type} [Fintype V] [LinearOrder V] [LinearOrder W] {R : Type} [CommRing R]

/-- The cochains of `Hom₊(T, G)` (p. 354) compute the singular cohomology of the geometric
realization, for graphs `T` without loops, for which all pairs `(x, y)` are vertices. -/
theorem homPlus_cohomology [Fintype W] (T : LoopGraph V) (G : LoopGraph W) [Std.Irrefl T.Adj]
    (M : ModuleCat.{0} R) (n : ℕ) :
    Nonempty (Postnikov.H (homPlusComplex T.Adj G.Adj).Realization M n ≅
      (cochainComplex R (homPlusCells T.Adj G.Adj) M).homology n) :=
  ⟨homPlusCohomologyIso T.Adj G.Adj M n⟩

/-- **Display (20.2)** (p. 354): `F^p C^n` consists of the cochains that are supported on the
simplices `η` whose support has at least `p + 1` elements. -/
theorem display_20_2 {T : LoopGraph V} {G : LoopGraph W} {M : ModuleCat.{0} R} (p n : ℕ)
    (f : (homPlusCells T.Adj G.Adj).Cell n → M) :
    f ∈ suppFiltration R (homPlusCells T.Adj G.Adj) M p n ↔
      ∀ η : (homPlusCells T.Adj G.Adj).Cell n, f η ≠ 0 → p + 1 ≤ #(supp η.1) := by
  refine mem_suppFiltration.trans (forall_congr' fun η => ?_)
  rw [Nat.cast_le, ← not_imp_not, not_le]
  rfl

/-- The filtration (p. 354): `C = F^0 ⊇ F^1 ⊇ ⋯ ⊇ F^{|V(T)|} = 0`, and the coboundary maps `F^p` to
itself. -/
theorem display_20_2_chain (T : LoopGraph V) (G : LoopGraph W) (M : ModuleCat.{0} R) (n : ℕ) :
    suppFiltration R (homPlusCells T.Adj G.Adj) M 0 n = ⊤ ∧
      suppFiltration R (homPlusCells T.Adj G.Adj) M (Fintype.card V) n = ⊥ ∧
      (∀ p : ℤ, suppFiltration R (homPlusCells T.Adj G.Adj) M (p + 1) n ≤
        suppFiltration R (homPlusCells T.Adj G.Adj) M p n) ∧
      ∀ (p : ℤ), ∀ f ∈ suppFiltration R (homPlusCells T.Adj G.Adj) M p n,
        (cochainComplex R (homPlusCells T.Adj G.Adj) M).d n (n + 1) f ∈
          suppFiltration R (homPlusCells T.Adj G.Adj) M p (n + 1) :=
  ⟨suppFiltration_eq_top le_rfl n, suppFiltration_eq_bot le_rfl n,
    fun p => suppFiltration_anti (by omega) n, fun p f hf => d_mem_suppFiltration p n (n + 1) f hf⟩

/-- **Proposition 20.10**, display (20.3) (p. 355): `F^p / F^{p+1}` is the direct sum of the
complexes `C^*(Hom(T[S], G))[-p]` over the sets `S` with `p + 1` elements. In degree `q + p` this is
an isomorphism from `F^p C^{q+p} / F^{p+1} C^{q+p}` onto the product of the modules
`C^q(Hom(T[S], G))`; the isomorphisms for all `q` commute with the coboundaries, without a change of
signs; and `F^p C^n = 0` in the degrees `n < p`. The isomorphism restricts a cochain to the
simplices with support `S` and multiplies its value at `η` by the sign `(-1)^{c(η)}` of Subsection
20.6.1. -/
theorem proposition_20_10 (T : LoopGraph V) (G : LoopGraph W) (M : ModuleCat.{0} R) (p : ℕ) :
    (∃ e : ∀ q : ℕ, (suppFiltration R (homPlusCells T.Adj G.Adj) M p (q + p) ⧸
          (suppFiltration R (homPlusCells T.Adj G.Adj) M (p + 1) (q + p)).submoduleOf
            (suppFiltration R (homPlusCells T.Adj G.Adj) M p (q + p))) ≃ₗ[R]
        ∀ S : SuppSets V p, (homCells (relOn T.Adj S.1) G.Adj).Cell q → M,
      (∀ (q : ℕ) (f : suppFiltration R (homPlusCells T.Adj G.Adj) M p (q + p))
          (f' : suppFiltration R (homPlusCells T.Adj G.Adj) M p (q + 1 + p)),
        (cochainComplex R (homPlusCells T.Adj G.Adj) M).d (q + p) (q + 1 + p) f.1 = f'.1 →
          ∀ S, e (q + 1) (Submodule.Quotient.mk f') S =
            ProductComplex.cellCoboundary R (homCells (relOn T.Adj S.1) G.Adj) M q
              (e q (Submodule.Quotient.mk f) S)) ∧
      ∀ (q : ℕ) (f : suppFiltration R (homPlusCells T.Adj G.Adj) M p (q + p)) (S : SuppSets V p)
        (η : (homCells (relOn T.Adj S.1) G.Adj).Cell q)
        (η' : (homPlusCells T.Adj G.Adj).Cell (q + p)),
        η'.1 = zeroExt S.1 (fun v => (η.1 v).1) →
          e q (Submodule.Quotient.mk f) S η = (-1 : ℤ) ^ evenCard (fun v => (η.1 v).1) •
            (f.1 : (homPlusCells T.Adj G.Adj).Cell (q + p) → M) η') ∧
    ∀ n < p, suppFiltration R (homPlusCells T.Adj G.Adj) M p n = ⊥ :=
  ⟨⟨fun q => homPlusGrEquiv T.Adj G.Adj M p q, fun _ f f' h S => homPlusGrEquiv_coboundary f f' h S,
    fun _ f S η η' h => homPlusGrEquiv_mk f S η η' h⟩,
    fun _ hn => suppFiltration_eq_bot_of_lt (by exact_mod_cast hn)⟩

/-- **Proposition 20.10**, display (20.4) (p. 355): `E₀^{p,q}` is the direct sum of the modules
`C^q(Hom(T[S], G))` over the sets `S` with `p + 1` elements. -/
theorem display_20_4 (T : LoopGraph V) (G : LoopGraph W) (M : ModuleCat.{0} R) (p q : ℕ) :
    Nonempty (((homPlusSS T.Adj G.Adj M).spectralSequence.page 0).X ((p : ℤ), (q : ℤ)) ≃ₗ[R]
      ∀ S : SuppSets V p, (homCells (relOn T.Adj S.1) G.Adj).Cell q → M) :=
  ⟨homPlusZerothPageEquiv T.Adj G.Adj M p q⟩

/-- **Proposition 20.10**, display (20.5) (p. 355): `E₁^{p,q}` is the direct sum of the cohomology
modules `H^q(Hom(T[S], G))` over the sets `S` with `p + 1` elements. The other entries, those with
`p < 0`, `p ≥ |V(T)|` or `q < 0`, are zero. -/
theorem display_20_5 [Fintype W] (T : LoopGraph V) (G : LoopGraph W) (M : ModuleCat.{0} R) :
    (∀ p q : ℕ,
      Nonempty (((homPlusSS T.Adj G.Adj M).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)) ≃ₗ[R]
        ∀ S : SuppSets V p, Postnikov.H (HomSp (relOn T.Adj S.1) G.Adj) M q)) ∧
    ∀ a b : ℤ, a < 0 ∨ (Fintype.card V : ℤ) ≤ a ∨ b < 0 →
      Subsingleton (((homPlusSS T.Adj G.Adj M).spectralSequence.page 1).X (a, b)) :=
  ⟨fun p q => ⟨homPlusFirstPageEquiv T.Adj G.Adj M p q⟩,
    fun _ _ h => subsingleton_page_suppSS zero_le_one h⟩

/-- **The first differential with signs.** The isomorphisms of display (20.5) can be chosen such
that `d₁` maps a family `ξ` to the family with the component
`∑_{v ∈ S} (-1)^{|{u ∈ S | u < v}| + p + q + 1} i_v^*(ξ_{S ∖ v})` for the set `S`, where `i_v^*` is
induced by the restriction of homomorphisms from `T[S]` to `T[S ∖ v]`. -/
theorem display_20_6_signs [Fintype W] (T : LoopGraph V) (G : LoopGraph W) (M : ModuleCat.{0} R) :
    ∃ e : ∀ p q : ℕ,
      ((homPlusSS T.Adj G.Adj M).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)) ≃ₗ[R]
        ∀ S : SuppSets V p, Postnikov.H (HomSp (relOn T.Adj S.1) G.Adj) M q,
      ∀ (p q : ℕ) (ξ : ((homPlusSS T.Adj G.Adj M).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)))
        (S : SuppSets V (p + 1)),
        e (p + 1) q (((homPlusSS T.Adj G.Adj M).spectralSequence.page 1).d ((p : ℤ), (q : ℤ))
            (((p + 1 : ℕ) : ℤ), (q : ℤ)) ξ) S =
          ∑ v : S.1, (-1 : ℤ) ^ (#{u : S.1 | u < v} + p + q + 1) •
            Postnikov.pull (HomSp.comap (s := G.Adj) (relOnIncl T.Adj (S.erase_subset v))) M q
              (e p q ξ (S.erase v)) :=
  ⟨fun p q => homPlusFirstPageEquiv T.Adj G.Adj M p q, fun _ _ ξ S => homPlusFirstPageEquiv_d ξ S⟩

/-- **Display (20.6)** (p. 356). For the coefficients `𝔽₂`, or any ring of characteristic `2`, the
differential `d₁` maps `σ ∈ H^q(Hom(T[S], G))` to the sum of the elements `i^*(σ)` over `x ∉ S`,
where `i^*` is induced by the restriction from `T[S ∪ {x}]` to `T[S]`. In terms of the components of
an element `ξ` of `E₁^{p,q}`: the component of `d₁(ξ)` for a set `S` with `p + 2` elements is the
sum of the elements `i^*(ξ_{S ∖ v})` over `v ∈ S`. -/
theorem display_20_6 [Fintype W] [CharP R 2] (T : LoopGraph V) (G : LoopGraph W)
    (M : ModuleCat.{0} R) :
    ∃ e : ∀ p q : ℕ,
      ((homPlusSS T.Adj G.Adj M).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)) ≃ₗ[R]
        ∀ S : SuppSets V p, Postnikov.H (HomSp (relOn T.Adj S.1) G.Adj) M q,
      ∀ (p q : ℕ) (ξ : ((homPlusSS T.Adj G.Adj M).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)))
        (S : SuppSets V (p + 1)),
        e (p + 1) q (((homPlusSS T.Adj G.Adj M).spectralSequence.page 1).d ((p : ℤ), (q : ℤ))
            (((p + 1 : ℕ) : ℤ), (q : ℤ)) ξ) S =
          ∑ v : S.1,
            Postnikov.pull (HomSp.comap (s := G.Adj) (relOnIncl T.Adj (S.erase_subset v))) M q
              (e p q ξ (S.erase v)) :=
  ⟨fun p q => homPlusFirstPageEquiv T.Adj G.Adj M p q,
    fun _ _ ξ S => homPlusFirstPageEquiv_d_of_charTwo ξ S⟩

/-- **Convergence** (p. 355): for `k ≥ |V(T)|` and `p < k` the entry `E_k^{p,q}` is the graded piece
`F^p H^{p+q} / F^{p+1} H^{p+q}` of the filtration of the cohomology of `Hom₊(T, G)`. -/
theorem spectralSequence_convergence (T : LoopGraph V) (G : LoopGraph W) (M : ModuleCat.{0} R)
    (p q : ℕ) (k : ℤ) (hk₀ : 0 ≤ k) (hk : (Fintype.card V : ℤ) ≤ k) (hp : (p : ℤ) < k) :
    Nonempty (((homPlusSS T.Adj G.Adj M).spectralSequence.page k hk₀).X ((p : ℤ), (q : ℤ)) ≃ₗ[R]
      ((homPlusSS T.Adj G.Adj M).homologySub p (p + q) ⧸
        ((homPlusSS T.Adj G.Adj M).homologySub (p + 1) (p + q)).submoduleOf
          ((homPlusSS T.Adj G.Adj M).homologySub p (p + q)))) :=
  ⟨homPlusConvergence T.Adj G.Adj M p q k hk₀ hk hp⟩

/-- The limit of the spectral sequence (p. 355) is the singular cohomology of `Hom₊(T, G)`, for
graphs `T` without loops. -/
theorem spectralSequence_limit [Fintype W] (T : LoopGraph V) (G : LoopGraph W) [Std.Irrefl T.Adj]
    (M : ModuleCat.{0} R) (n : ℕ) :
    Nonempty (((cochainComplex R (homPlusCells T.Adj G.Adj) M).extend
        ComplexShape.embeddingUpNat).homology (n : ℤ) ≃ₗ[R]
      Postnikov.H (homPlusComplex T.Adj G.Adj).Realization M n) :=
  ⟨homPlusAbutmentEquiv T.Adj G.Adj M n⟩

end CombinatorialAlgebraicTopology
