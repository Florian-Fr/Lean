module

public import TopComb.Buildings.Shelling
public import TopComb.CellShelling.Polytopes
public import TopComb.CohenMacaulay.Matroid
public import TopComb.ComplexClasses.ConstructibleSpheres
public import TopComb.ComplexClasses.SemimodularLattices
public import TopComb.FaceNumbers.PolytopeShelling
public import TopComb.SubgroupComplexes.SolvableCohenMacaulay

/-!
# Section 11: examples of shellable and Cohen–Macaulay complexes

A. Björner, *Topological methods*, item 11.10, p. 1857.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti TauCeti.AbstractSimplicialComplex TopComb
  TopComb.ComplexClasses

namespace TopologicalMethods

/-! ### Polytopes and spheres -/

/-- **11.10** (i) (p. 1857), the theorem of Bruggesser and Mani: the boundary complex of a
simplicial polytope of dimension `d + 1` is shellable of dimension `d`. -/
theorem item_11_10_i {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} {d : ℕ} (hP : Convex.IsPolytope P)
    (hsimp : Polytope.IsSimplicial P) (hd : Module.finrank ℝ (vectorSpan ℝ P) = d + 1) :
    (Polytope.boundaryComplex P).IsShellable d :=
  FaceNumbers.isShellable_boundaryComplex hP hsimp hd

section Spheres

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **11.10** (ii) (p. 1857), the first implication: a constructible triangulation of the `d`-sphere
is a PL sphere. -/
theorem item_11_10_ii_constructible_PL [Finite ι] {n : ℕ} (hK : IsConstructible K n)
    (e : Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    IsCombinatorialSphere K d :=
  isCombinatorialSphere_of_homeomorph_sphere hK e

/-- **11.10** (ii) (p. 1857), the second implication: PL spheres are homotopy-CM. -/
theorem item_11_10_ii_PL_homotopyCM (h : IsCombinatorialSphere K d) : IsHomotopyCohenMacaulay K :=
  isHomotopyCohenMacaulay_of_isCombinatorialSphere h

end Spheres

/-! ### Matroids -/

section Matroids

variable {α : Type*} (M : Matroid α) [M.Finite]

/-- **11.10** (iii) (p. 1857): the complex of the independent sets of a finite matroid `M` is
constructible. Its dimension is the rank of `M` minus one. -/
theorem item_11_10_iii_constructible : ∃ n, IsConstructible (matroidComplex M) n := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (M.eRank_ne_top_iff.2 inferInstance)
  cases n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [matroidComplex_eq_bot_iff.2 hn.symm]
    exact .bot
  | succ d =>
    have hd : M.eRank = d + 1 := by simpa using hn.symm
    exact ⟨d + 1, IsShellable.isConstructible (isShellable_matroidComplex hd)
      (matroidComplex_ne_bot hd)⟩

/-- **11.10** (iii) (p. 1857), the theorem of Provan and Billera: the complex of the independent
sets of a finite matroid is vertex-decomposable. -/
theorem item_11_10_iii_vertexDecomposable [DecidableEq α] :
    IsVertexDecomposable (matroidComplex M) :=
  isVertexDecomposable_matroidComplex M

end Matroids

/-! ### Semimodular lattices -/

section Lattices

universe u

variable (L : Type u) [Lattice L] [IsUpperModularLattice L] [BoundedOrder L] [Finite L] {d : ℕ}

/-- **11.10** (iv) (p. 1857): finite semimodular lattices are shellable. Let the rank of `L` be
`d + 2`; the order complex of the proper part `L ∖ {0̂, 1̂}` is shellable of dimension `d`.
Geometric lattices and modular lattices are semimodular. -/
theorem item_11_10_iv_shellable (hd : Order.height (⊤ : L) = (d + 2 : ℕ)) :
    (orderComplex {x : L // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex.IsShellable d :=
  isShellable_orderComplex_of_isUpperModularLattice L hd

/-- **11.10** (iv) (p. 1857), the theorem of Folkman: finite semimodular lattices are CM, over every
commutative ring, and homotopy-CM. The statement is for the proper part. -/
theorem item_11_10_iv_cohenMacaulay [DecidableEq L] (hd : Order.height (⊤ : L) = (d + 2 : ℕ)) :
    IsHomotopyCohenMacaulay
        (orderComplex {x : L // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex ∧
      ∀ (R : Type*) [CommRing R], IsCohenMacaulay R
        (orderComplex {x : L // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex :=
  ⟨isHomotopyCohenMacaulay_orderComplex_of_isUpperModularLattice L hd,
    fun _ _ => isCohenMacaulay_orderComplex_of_isUpperModularLattice L hd⟩

end Lattices

/-! ### Buildings -/

section Buildings

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {C : Type*}
  (b : Building cs C) [Fintype B] [Finite C] {n : ℕ}

/-- **11.10** (v) (p. 1857): buildings of rank `n + 1` are shellable of dimension `n`. The statement
is for buildings with finitely many chambers. -/
theorem item_11_10_v_shellable (hB : Fintype.card B = n + 1) : b.complex.IsShellable n :=
  b.isShellable_complex hB

/-- **11.10** (v) (p. 1857), the theorem of Solomon and Tits: buildings are CM, over every
commutative ring, and homotopy-CM. The statement is for buildings with finitely many chambers. -/
theorem item_11_10_v_cohenMacaulay [DecidableEq (ChamberSystem.Vertex fun i => b.residue {i}ᶜ)]
    (hB : Fintype.card B = n + 1) :
    IsHomotopyCohenMacaulay b.complex.toPreAbstractSimplicialComplex ∧
      ∀ (R : Type*) [CommRing R], IsCohenMacaulay R b.complex.toPreAbstractSimplicialComplex :=
  have h := (AbstractSimplicialComplex.isShellable_def _ _).1 (b.isShellable_complex hB)
  ⟨isHomotopyCohenMacaulay_of_isShellable h, fun _ _ => isCohenMacaulay_of_isShellable h⟩

end Buildings

/-! ### Elementary abelian subgroups -/

/-- **11.10** (vi) (p. 1857), the theorem of Quillen: the poset of the nontrivial elementary abelian
`p`-subgroups of a finite group `G` is homotopy-CM in this case: `G` is solvable and has a normal
subgroup `N` whose order is prime to `p`, such that `G/N` is a nontrivial elementary abelian
`p`-group. -/
theorem item_11_10_vi {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    {N : Subgroup G} [N.Normal] (hN : ¬ p ∣ Nat.card N)
    (hcomm : ∀ g h : G, g * h * g⁻¹ * h⁻¹ ∈ N) (hpow : ∀ g : G, g ^ p ∈ N) {r : ℕ}
    (hr : N.index = p ^ (r + 1)) [DecidableEq (ElementaryPSubgroupPoset p G)] :
    IsHomotopyCohenMacaulay
      (orderComplex (ElementaryPSubgroupPoset p G)).toPreAbstractSimplicialComplex :=
  SubgroupComplexes.isHomotopyCohenMacaulay_elementaryPSubgroupPoset hN hcomm hpow hr

end TopologicalMethods
