module

public import TopComb.HomPlus.HomSpectralSequence

/-!
# Chapter 20, Section 6: the cochains of `Hom₊(T, G)` with full support

D. N. Kozlov, *Combinatorial Algebraic Topology*, Subsection 20.6.1, pp. 369–370.

The graphs `T` and `G` are finite and may have loops; `V = V(T)` is not empty and linearly ordered,
and so is `W = V(G)`. The simplices of `Hom₊(T, G)` are oriented by the lexicographic order of the
vertices `(x, y)`, the cells of `Hom(T, G)` have the standard orientation of products of simplices.
The complex `C̃^*` of the cochains of `Hom₊(T, G)` that are supported on the simplices with support
`V` is `fullCochains`. The coefficients are a module `M` over a commutative ring `R`; the case of
the book is `M = R`.
-/

@[expose] public section

open Finset CategoryTheory
open TopComb TopComb.HomComplex TopComb.JoinComplex

namespace CombinatorialAlgebraicTopology

variable {V W : Type} [Fintype V] [LinearOrder V] [LinearOrder W] {R : Type} [CommRing R]

/-- **The coboundary of `Hom₊(T, G)`** for the lexicographic order of the vertices (p. 369): the
incidence number of a simplex `η` and its facet opposite to the vertex `(v, w)` is `(-1)^j`, where
`j` is the number of the vertices of `η` before `(v, w)`. -/
theorem homPlus_coboundary {T : LoopGraph V} {G : LoopGraph W} {M : ModuleCat.{0} R} {n : ℕ}
    (f : (homPlusCells T.Adj G.Adj).Cell n → M) (η : (homPlusCells T.Adj G.Adj).Cell (n + 1)) :
    ((cochainComplex R (homPlusCells T.Adj G.Adj) M).d n (n + 1) f :
        (homPlusCells T.Adj G.Adj).Cell (n + 1) → M) η =
      ∑ v, ∑ w ∈ η.1 v,
        (-1 : ℤ) ^ #{p ∈ lexGraph η.1 | p < toLex (v, w)} • valueAt f (eraseAt η.1 v w) := by
  refine (congrFun (cochainComplex_d_apply f) η).trans ((coboundary_apply f η).trans ?_)
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by rw [joinSign, joinExponent_eq]

/-- **The complex `C̃^*`** (p. 369): the cochains of `Hom₊(T, G)` that vanish on the simplices whose
support is not `V(T)` form a subcomplex, which is the last nonzero step `F^{|V(T)| - 1}` of the
filtration by the support. -/
theorem fullCochains_eq_suppFiltration (T : LoopGraph V) (G : LoopGraph W) (M : ModuleCat.{0} R)
    (n : ℕ) : relCochains R (homPlusCells T.Adj G.Adj) M (properSupport V W) n =
      suppFiltration R (homPlusCells T.Adj G.Adj) M (Fintype.card V - 1) n := by
  rw [properSupport_eq_suppLE]
  rfl

/-- **Display (20.16)** (p. 369): the complex `X^* = C̃^*[|V(T)| - 1]`, for `|V(T)| = k + 1`. The
module in degree `i` consists of the cochains in degree `i + k` that vanish on the simplices whose
support is not `V(T)`, and the coboundaries are those of `Hom₊(T, G)`, without a change of signs. -/
noncomputable abbrev display_20_16 (T : LoopGraph V) (G : LoopGraph W) (M : ModuleCat.{0} R)
    (k : ℕ) : CochainComplex (ModuleCat.{0} R) ℕ :=
  (fullCochains R (homPlusCells T.Adj G.Adj) M).restriction (shiftEmbedding k)

omit [LinearOrder W] in
/-- **The number `c(η)`** (p. 369): for the vertices `1, …, m` of `T` it is the sum of the numbers
`|η(i)|` over the even `i`. In `Fin m` the vertex `i` is the element with the value `i - 1`. -/
theorem evenCard_fin {m : ℕ} (η : Fin m → Finset W) :
    evenCard η = ∑ i : Fin m with Even (i.val + 1), #(η i) := by
  refine sum_congr (filter_congr fun i _ => ?_) fun _ _ => rfl
  rw [show ({u | u < i} : Finset (Fin m)) = Iio i from by ext; simp, Fin.card_Iio]

/-- **Proposition 20.26** (pp. 369–370). The map `ρ*` that sends the simplex `η₊` of `Hom₊(T, G)`
with support `V(T)` to `(-1)^{c(η)} η`, where `η` is the corresponding cell of `Hom(T, G)`, is an
isomorphism from the complex `X^*` onto the cochain complex of `Hom(T, G)`. In terms of the values
of the cochains: `ρ*(f)(η) = (-1)^{c(η)} f(η₊)`. -/
theorem proposition_20_26 (T : LoopGraph V) (G : LoopGraph W) (M : ModuleCat.{0} R) {k : ℕ}
    (hk : Fintype.card V = k + 1) :
    ∃ ρ : display_20_16 T G M k ≅ HomSp.cochains T.Adj G.Adj M,
      ∀ (i : ℕ) (f : relCochains R (homPlusCells T.Adj G.Adj) M (properSupport V W) (i + k))
        (η : (homCells T.Adj G.Adj).Cell i) (η' : (homPlusCells T.Adj G.Adj).Cell (i + k)),
        η'.1 = (fun v => (η.1 v).1) →
          (ρ.hom.f i f : (homCells T.Adj G.Adj).Cell i → M) η =
            (-1 : ℤ) ^ evenCard η'.1 • f.1 η' := by
  refine ⟨rhoIso R (homPlusCells T.Adj G.Adj) M hk, fun i f η η' h => ?_⟩
  obtain ⟨η', h'⟩ := η'
  obtain rfl : η' = _ := h
  exact rhoIso_hom_f_apply hk f η

/-- The consequence of **Proposition 20.26** for the cohomology (p. 370):
`H^{i + |V(T)| - 1}(C̃^*)` is the singular cohomology `H^i(Hom(T, G); M)`. -/
theorem proposition_20_26_cohomology [Fintype W] (T : LoopGraph V) (G : LoopGraph W)
    (M : ModuleCat.{0} R) {k : ℕ} (hk : Fintype.card V = k + 1) (i : ℕ) :
    Nonempty ((fullCochains R (homPlusCells T.Adj G.Adj) M).homology (i + k) ≃ₗ[R]
      Postnikov.H (HomSp T.Adj G.Adj) M i) :=
  ⟨fullHomologyEquiv R (homPlusCells T.Adj G.Adj) M i hk ≪≫ₗ
    (HomSp.cohomologyIso T.Adj G.Adj M i).symm.toLinearEquiv⟩

end CombinatorialAlgebraicTopology
