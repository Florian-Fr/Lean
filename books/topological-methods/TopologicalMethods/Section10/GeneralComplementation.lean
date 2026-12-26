module

public import TopComb.LatticeComplements.GeneralFormula

/-!
# Section 10: the homotopy complementation formula without the antichain condition

A. Björner, *Topological methods*, the last remark before Section 11, p. 1853. In Theorem 10.15 (ii)
the complements of `z` form an antichain, and `L̄` is a wedge of suspensions that are indexed by the
complements. The remark refers to Björner (1994b) for a more general version without this
condition, in which the wedge is replaced by a quotient space of a wedge that is indexed by the
pairs `x ≤ y` of complements. The chapter does not define the summands and the identifications. The
statements here use the following ones.

Let `z` be an element of a bounded lattice `L`, different from `0` and `1`, let `Co(z)` be the set
of its complements, and `N = L̄ \ Co(z)`. This poset is contractible by Theorem 10.15 (i).

* For complements `x ≤ y` of `z`, `complementPiece z x y` is the set that consists of the interval
  `[x, y]` and of the elements of `N` that are smaller than `x` or greater than `y`. Its elements
  between `x` and `y` are complements of `z`.
* The summand `Piece Δ[N] Δ[complementPiece z x y]` is the realization of the order complex of this
  set with all points of `Δ(N)` identified to a base point. If there are no such points, then a base
  point is added. The summand is homotopy equivalent to the suspension of the join of the order
  complexes of `N_{< x}` and `N_{> y}`.
* `GluedWedge` is the quotient of the wedge of these spaces in which the points of different
  summands that are the same point of `Δ(L̄)` are identified.

If `Co(z)` is an antichain, then the pairs are the pairs `(y, y)`, nothing is identified, and
`N_{< y}` and `N_{> y}` are the open intervals `(0, y)` and `(y, 1)`: this is Theorem 10.15 (ii).

The version for posets is stated for a poset `P` and a subset `U` such that `P \ U` is
contractible.
-/

public section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb.Nerve
open TauCeti.AbstractSimplicialComplex TopComb.LatticeComplements
open scoped ContinuousMap

namespace TopologicalMethods

/-- The order complex of a set of elements of a poset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

section Lattice

variable {L : Type*} [Lattice L] [BoundedOrder L] {z : L}

/-- **The homotopy complementation theorem without the antichain condition** (p. 1853): let `z` be
an element of a bounded lattice, different from `0` and `1`. Then `L̄` is homotopy equivalent to a
quotient space of a wedge that is indexed by the pairs `x ≤ y` of complements of `z`. The summands
and the identifications are described at the beginning of the file. -/
theorem section_10_general_complementation (h0 : z ≠ ⊥) (h1 : z ≠ ⊤) :
    Nonempty (Poly Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤}] ≃ₕ
      GluedWedge Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl z y}]
        fun p : {p : L × L // IsCompl z p.1 ∧ IsCompl z p.2 ∧ p.1 ≤ p.2} =>
          Δ[complementPiece z p.1.1 p.1.2]) :=
  nonempty_homotopyEquiv_complementPieces h0 h1

/-- **The summands** (p. 1853): the summand of the pair `x ≤ y` of complements of `z` is homotopy
equivalent to the suspension of the join of the order complexes of the open intervals `(0, x)` and
`(y, 1)` without the complements of `z`. -/
theorem section_10_general_complementation_summand [DecidableEq L] (h0 : z ≠ ⊥) (h1 : z ≠ ⊤)
    {x y : L} (hx : IsCompl z x) (hy : IsCompl z y) (hxy : x ≤ y) :
    Nonempty (Piece Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl z y}] Δ[complementPiece z x y] ≃ₕ
      Poly (suspension ((Δ[Ioo ⊥ x \ {w | IsCompl z w}]).join
        Δ[Ioo y ⊤ \ {w | IsCompl z w}]))) :=
  nonempty_homotopyEquiv_complementPiece h0 h1 hx hy hxy

/-- **The case of an antichain** (p. 1853): if the complements of `z` form an antichain, then no two
different points of the wedge are identified. -/
theorem section_10_general_complementation_antichain (h0 : z ≠ ⊥) (h1 : z ≠ ⊤)
    (hanti : IsAntichain (· ≤ ·) {y | IsCompl z y}) :
    Nonempty (GluedWedge Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl z y}]
        (fun p : {p : L × L // IsCompl z p.1 ∧ IsCompl z p.2 ∧ p.1 ≤ p.2} =>
          Δ[complementPiece z p.1.1 p.1.2]) ≃ₜ
      PieceWedge Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl z y}]
        fun p : {p : L × L // IsCompl z p.1 ∧ IsCompl z p.2 ∧ p.1 ≤ p.2} =>
          Δ[complementPiece z p.1.1 p.1.2]) :=
  nonempty_homeomorph_complementWedge_of_isAntichain h0 h1 hanti

/-- **The summands in the case of an antichain** (p. 1853): if the complements of `z` form an
antichain, then the pairs `x ≤ y` are the pairs `(y, y)`, and the summand of `(y, y)` is homotopy
equivalent to the suspension of the join of the order complexes of `(0, y)` and `(y, 1)`, as in
Theorem 10.15 (ii). -/
theorem section_10_general_complementation_antichain_summand [DecidableEq L] (h0 : z ≠ ⊥)
    (h1 : z ≠ ⊤) (hanti : IsAntichain (· ≤ ·) {y | IsCompl z y}) {x y : L} (hx : IsCompl z x)
    (hy : IsCompl z y) (hxy : x ≤ y) :
    x = y ∧ Nonempty (Piece Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl z y}]
      Δ[complementPiece z y y] ≃ₕ Poly (suspension ((Δ[Ioo ⊥ y]).join Δ[Ioo y ⊤]))) := by
  have key := nonempty_homotopyEquiv_complementPiece h0 h1 hy hy le_rfl
  rw [(Ioo_diff_isCompl_of_isAntichain hanti hy).1,
    (Ioo_diff_isCompl_of_isAntichain hanti hy).2] at key
  exact ⟨hanti.eq hx hy hxy, key⟩

end Lattice

section Poset

variable {P : Type*} [PartialOrder P] {U : Set P}

/-- **The version for posets** (p. 1853): let `U` be a set of elements of a poset `P` such that
`N = P \ U` is contractible. Then `P` is homotopy equivalent to the quotient of a wedge that is
indexed by the pairs `x ≤ y` in `U`. The summand of `x ≤ y` is the realization of the order complex
of `intervalPiece univ U x y`, that is, of the interval `[x, y]` and the elements of `N` that are
smaller than `x` or greater than `y`, with all points of `Δ(N)` identified to a base point. The
points of different summands that are the same point of `Δ(P)` are identified. -/
theorem section_10_general_complementation_poset
    (hcontr : ContractibleSpace (Poly Δ[(univ : Set P) \ U])) :
    Nonempty (Poly Δ[(univ : Set P)] ≃ₕ GluedWedge Δ[(univ : Set P) \ U]
      fun p : {p : P × P // p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≤ p.2} =>
        Δ[intervalPiece univ U p.1.1 p.1.2]) :=
  nonempty_homotopyEquiv_intervalPieces hcontr

/-- **The summands for posets** (p. 1853): the summand of `x ≤ y` is homotopy equivalent to the
suspension of the order complex of all `w ∈ P \ U` with `w < x`, `x < w < y` or `y < w`. -/
theorem section_10_general_complementation_poset_summand [DecidableEq P] {x y : P} (hx : x ∈ U)
    (hy : y ∈ U) (hxy : x ≤ y) :
    Nonempty (Piece Δ[(univ : Set P) \ U] Δ[intervalPiece univ U x y] ≃ₕ
      Poly (suspension Δ[{w ∈ (univ : Set P) \ U | w < x ∨ w ∈ Ioo x y ∨ y < w}])) :=
  nonempty_homotopyEquiv_intervalPiece (mem_univ x) hx hy hxy

end Poset

end TopologicalMethods
