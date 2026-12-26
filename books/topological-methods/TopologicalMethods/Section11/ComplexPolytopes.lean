module

public import TopComb.ComplexPolytopes.Overview

/-!
# Section 11: face lattices of regular complex polytopes

A. Björner, *Topological methods*, item 11.10 (ii), p. 1857: the Cohen–Macaulay property of the face
lattices of regular complex polytopes, a theorem of P. Orlik. The chapter does not define regular
complex polytopes. Here they are finite families of affine subspaces of a complex inner product
space, as in Section 9 of A. R. Miller, *Reflection arrangements and ribbon representations*,
arXiv:1108.1429. With this definition the statement is true for the polytopes of dimension at most
two, for the two infinite families of generalized cubes and generalized cross polytopes, and for the
real convex polytopes. It does not extend to all star polytopes. For the proofs see
`TopComb.ComplexPolytopes`.
-/

@[expose] public section

open Convex Module PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb
  TopComb.ComplexPolytopes

namespace TopologicalMethods

/-! ### The definition -/

section Definition

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {P : Set (AffineSubspace ℂ V)}

/-- **11.10 (ii)** (p. 1857), the definition of a complex polytope, where `affineRank F` is
`dim F + 1`, and `0` for the empty set: a finite family of affine subspaces that contains the empty
set and `V`. The Hasse diagram of the faces strictly between two faces whose dimensions differ by at
least three is connected. Between two faces whose dimensions differ by at least two there are at
least two faces of each dimension in between. -/
theorem item_11_10_ii_isComplexPolytope_iff :
    IsComplexPolytope P ↔ P.Finite ∧ ⊥ ∈ P ∧ ⊤ ∈ P ∧
      (∀ F ∈ P, ∀ G ∈ P, F < G → affineRank F + 3 ≤ affineRank G →
        (SimpleGraph.hasse {H : AffineSubspace ℂ V // H ∈ P ∧ F < H ∧ H < G}).Connected) ∧
      ∀ F ∈ P, ∀ G ∈ P, F < G → ∀ k, affineRank F < k → k < affineRank G →
        ∃ H ∈ P, ∃ H' ∈ P, H ≠ H' ∧ (F < H ∧ H < G ∧ affineRank H = k) ∧
          (F < H' ∧ H' < G ∧ affineRank H' = k) :=
  ⟨fun h => ⟨h.finite, h.bot_mem, h.top_mem, h.connected, h.exists_two⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

/-- **11.10 (ii)** (p. 1857), the definition of a regular complex polytope: the unitary affine maps
of the space that permute the faces are transitive on the flags. The flags are the maximal chains of
faces. -/
theorem item_11_10_ii_isRegularComplexPolytope_iff :
    IsRegularComplexPolytope P ↔ IsComplexPolytope P ∧ ∀ Φ Ψ,
      (Φ ⊆ P ∧ IsChain (· ≤ ·) Φ ∧ ∀ Φ' ⊆ P, IsChain (· ≤ ·) Φ' → Φ ⊆ Φ' → Φ = Φ') →
      (Ψ ⊆ P ∧ IsChain (· ≤ ·) Ψ ∧ ∀ Φ' ⊆ P, IsChain (· ≤ ·) Φ' → Ψ ⊆ Φ' → Ψ = Φ') →
        ∃ g : V ≃ᵃⁱ[ℂ] V, (AffineSubspace.map g.toAffineEquiv.toAffineMap) '' P = P ∧
          (AffineSubspace.map g.toAffineEquiv.toAffineMap) '' Φ = Ψ :=
  Iff.rfl

variable [FiniteDimensional ℂ V]

/-- **11.10 (ii)** (p. 1857), dimension at most two: the order complex of the proper faces of a
complex polytope is homotopy-CM. The polytope need not be regular. -/
theorem item_11_10_ii_dimension_two
    [DecidableEq {F : AffineSubspace ℂ V // F ∈ P ∧ F ≠ ⊥ ∧ F ≠ ⊤}] (hP : IsComplexPolytope P)
    (h : finrank ℂ V ≤ 2) : IsHomotopyCohenMacaulay (orderComplex
      {F : AffineSubspace ℂ V // F ∈ P ∧ F ≠ ⊥ ∧ F ≠ ⊤}).toPreAbstractSimplicialComplex :=
  hP.isHomotopyCohenMacaulay_of_finrank_le_two h

end Definition

/-! ### The generalized cubes and cross polytopes -/

section Families

variable (n m : ℕ) [NeZero m] [Fact (1 < m)]

/-- **11.10 (ii)** (p. 1857), the generalized cubes `γ_n^m`: the subspaces of `ℂ^n` given by
prescribing `m`-th roots of unity for some of the coordinates, and the empty set, form a regular
complex polytope. -/
theorem item_11_10_ii_generalizedCube_regular :
    IsRegularComplexPolytope (generalizedCube n m) :=
  isRegularComplexPolytope_generalizedCube n m

/-- **11.10 (ii)** (p. 1857) for the generalized cubes: the order complex of the proper faces is
homotopy-CM. -/
theorem item_11_10_ii_generalizedCube
    [DecidableEq {F // F ∈ generalizedCube n m ∧ F ≠ ⊥ ∧ F ≠ ⊤}] :
    IsHomotopyCohenMacaulay (orderComplex
      {F // F ∈ generalizedCube n m ∧ F ≠ ⊥ ∧ F ≠ ⊤}).toPreAbstractSimplicialComplex :=
  isHomotopyCohenMacaulay_generalizedCube n m

/-- **11.10 (ii)** (p. 1857), the generalized cross polytopes `β_n^m`: the affine spans of the sets
of the points `ζ_i • e_i`, `i ∈ I`, with `m`-th roots of unity `ζ_i`, and the whole space, form a
regular complex polytope in `ℂ^n`. -/
theorem item_11_10_ii_generalizedCrossPolytope_regular :
    IsRegularComplexPolytope (generalizedCrossPolytope n m) :=
  isRegularComplexPolytope_generalizedCrossPolytope n m

/-- **11.10 (ii)** (p. 1857) for the generalized cross polytopes: the order complex of the proper
faces is homotopy-CM. -/
theorem item_11_10_ii_generalizedCrossPolytope
    [DecidableEq {F // F ∈ generalizedCrossPolytope n m ∧ F ≠ ⊥ ∧ F ≠ ⊤}] :
    IsHomotopyCohenMacaulay (orderComplex
      {F // F ∈ generalizedCrossPolytope n m ∧ F ≠ ⊥ ∧ F ≠ ⊤}).toPreAbstractSimplicialComplex :=
  isHomotopyCohenMacaulay_generalizedCrossPolytope n m

end Families

/-! ### The real regular polytopes -/

section Real

variable {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}

/-- **11.10 (ii)** (p. 1857), the real regular polytopes: the complexifications of the affine spans
of the faces of a full-dimensional regular convex polytope form a regular complex polytope. -/
theorem item_11_10_ii_realPolytope_regular (hP : IsRegularPolytope P)
    (hd : IsFullDimensional P) : IsRegularComplexPolytope (complexification P) :=
  isRegularComplexPolytope_complexification hP hd

/-- **11.10 (ii)** (p. 1857), the poset of the faces of the complexification of a convex polytope is
the face lattice of the polytope. -/
theorem item_11_10_ii_realPolytope_faceLattice :
    Nonempty (TopComb.Polytopes.FaceLattice P ≃o complexification P) :=
  ⟨complexificationIso P⟩

/-- **11.10 (ii)** (p. 1857) for the real polytopes: the order complex of the proper faces is
homotopy-CM. The polytope need not be regular. -/
theorem item_11_10_ii_realPolytope [DecidableEq {F // F ∈ complexification P ∧ F ≠ ⊥ ∧ F ≠ ⊤}]
    (hP : IsPolytope P) (hd : IsFullDimensional P) :
    IsHomotopyCohenMacaulay (orderComplex
      {F // F ∈ complexification P ∧ F ≠ ⊥ ∧ F ≠ ⊤}).toPreAbstractSimplicialComplex :=
  isHomotopyCohenMacaulay_complexification hP hd

end Real

/-! ### A star polytope -/

/-- **11.10 (ii)** (p. 1857): the great dodecahedron, a star polytope with the vertices and the
edges of the icosahedron, is a regular complex polytope. -/
theorem item_11_10_ii_greatDodecahedron_regular : IsRegularComplexPolytope greatDodecahedron :=
  isRegularComplexPolytope_greatDodecahedron

/-- **11.10 (ii)** (p. 1857), the limits of the statement: the order complex of the proper faces of
the great dodecahedron is not CM over any nontrivial commutative ring. -/
theorem item_11_10_ii_greatDodecahedron
    [DecidableEq {F // F ∈ greatDodecahedron ∧ F ≠ ⊥ ∧ F ≠ ⊤}] (R : Type*) [CommRing R]
    [Nontrivial R] : ¬ IsCohenMacaulay R (orderComplex
      {F // F ∈ greatDodecahedron ∧ F ≠ ⊥ ∧ F ≠ ⊤}).toPreAbstractSimplicialComplex :=
  not_isCohenMacaulay_greatDodecahedron R

/-- **11.10 (ii)** (p. 1857): the poset of the faces of the great dodecahedron is not a lattice. -/
theorem item_11_10_ii_greatDodecahedron_not_lattice :
    ∃ F G : greatDodecahedron, ¬ ∃ H, IsLUB {F, G} H :=
  greatDodecahedron_not_exists_isLUB

end TopologicalMethods
