module

public import TopComb.Shelling.BooleanLattice
public import TopComb.Shelling.Cohomology
public import TopComb.Shelling.EulerCharacteristic
import Mathlib.Data.Fintype.Powerset

/-!
# Chapter 12, Section 1: shellability

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 12.1, pp. 211–215.

A generalized simplicial complex is a `TopComb.GeneralizedComplex V`. Its nonempty simplices are the
elements of the poset `K.Cell`, and `K.vert σ` is the set of the vertices of `σ`, so
`dim σ = |K.vert σ| - 1`. The empty simplex is not an element of `K.Cell` and is treated separately.
The results on shellings are proved in the library for a poset of simplices with sets of vertices, a
`TopComb.FaceLabeling`; here `K.faceLabeling`. This includes

* abstract simplicial complexes `K`, with `TopComb.faceLabeling K`; for these shellings are also
  described by families of finite sets (`TopComb.IsNonpureShellingOrder`);
* nonsingular simplicial sets `X`, in particular nerves of acyclic categories, with
  `TopComb.nFaceLabeling X`.

Shellings are nonpure: the maximal simplices may have different dimensions. The index set of a
shelling is `Fin t`, or an arbitrary finite linear order.
-/

@[expose] public section

open TopComb TopComb.FaceLabeling TauCeti.SetLike TauCeti.AbstractSimplicialComplex CategoryTheory
  SSet Opposite
open scoped ContinuousMap Simplicial

namespace CombinatorialAlgebraicTopology

universe u v w

variable {V : Type u} {K : GeneralizedComplex V}

/-! ### 12.1.1 The basics -/

/-- **Definition 12.1** (p. 211). The list `F₀, …, F_{t-1}` of simplices of a finite generalized
simplicial complex is a shelling order if it contains each maximal simplex exactly once and, for
every `j > 0`, the intersection of `F_j` with the union of the earlier simplices is pure of
dimension `dim F_j - 1`: each of its maximal simplices has one vertex less than `F_j`. Here
`attaching F j` is the set of the nonempty simplices of the intersection; if it is empty, the
intersection is `{∅}`, of dimension `-1`, so `F_j` has to be a vertex. -/
theorem definition_12_1 [Finite K.Cell] {t : ℕ} {F : Fin t → K.Cell} :
    K.faceLabeling.IsShelling F ↔
      (Function.Injective F ∧ ∀ σ, IsMax σ ↔ ∃ j, F j = σ) ∧ ∀ j, (∃ i, i < j) →
        ((attaching F j).Nonempty ∨ (K.vert (F j)).card = 1) ∧
          ∀ σ, Maximal (· ∈ attaching F j) σ → (K.vert σ).card + 1 = (K.vert (F j)).card := by
  rw [injective_and_isMax_iff]
  constructor
  · intro hF
    refine ⟨⟨hF.eq_of_le, hF.exists_le⟩, fun j ⟨i, hij⟩ =>
      ⟨(hF.nonempty_attaching hij).symm, fun σ hσ => ?_⟩⟩
    obtain ⟨τ, hτ, hστ, h⟩ := hF.pure hσ.1
    obtain rfl := hστ.antisymm (hσ.2 hτ hστ)
    exact h
  · rintro ⟨⟨h₁, h₂⟩, h⟩
    refine ⟨h₁, h₂, fun i j hij => (h j ⟨i, hij⟩).1.symm, fun j σ hσ => ?_⟩
    obtain ⟨τ, hστ, hτ⟩ := Finite.exists_le_maximal hσ
    obtain ⟨-, i, hi, -⟩ := hσ
    exact ⟨τ, hτ.1, hστ, (h j ⟨i, hi⟩).2 τ hτ⟩

/-- **Definition 12.1** (p. 211). A complex is shellable if its maximal simplices have a shelling
order. A shelling with an arbitrary finite linear order as index set suffices. -/
theorem definition_12_1_shellable : (K.faceLabeling.IsShellable ↔
      ∃ (t : ℕ) (F : Fin t → K.Cell), K.faceLabeling.IsShelling F) ∧
    ∀ (I : Type w) [LinearOrder I] [Finite I] (F : I → K.Cell),
      K.faceLabeling.IsShelling F → K.faceLabeling.IsShellable :=
  ⟨Iff.rfl, fun _ _ _ _ hF => hF.isShellable⟩

/-- **Definition 12.1** for abstract simplicial complexes: shellability as a generalized simplicial
complex, and shellability in terms of families of finite sets, are the same. -/
theorem definition_12_1_abstract {L : AbstractSimplicialComplex V} :
    (GeneralizedComplex.ofComplex L).faceLabeling.IsShellable ↔
      IsNonpureShellable L.toPreAbstractSimplicialComplex :=
  isShellable_ofComplex_iff

/-- Comparison of **Definition 12.1** with the pure notion: an abstract simplicial complex has a
shelling by facets of dimension `d`, in the sense of `PreAbstractSimplicialComplex.IsShellable`, if
and only if it is shellable and pure of dimension `d`. -/
theorem definition_12_1_pure {L : PreAbstractSimplicialComplex V} {d : ℕ} :
    L.IsShellable d ↔ IsNonpureShellable L ∧ L.IsPure d :=
  isShellable_iff_isNonpureShellable

/-- The spanning simplices (p. 212). In the library a simplex `F j` of a list is spanning if, for
each vertex, the opposite face lies in an earlier simplex. For a shelling this says that `F j` is
not the first simplex and that all its proper faces lie in earlier simplices: it is glued along its
entire boundary. -/
theorem definition_12_1_spanning {t : ℕ} {F : Fin t → K.Cell} (hF : K.faceLabeling.IsShelling F)
    {j : Fin t} : K.faceLabeling.IsSpanning F j ↔
      (∃ i, i < j) ∧ ∀ σ < F j, ∃ i < j, σ ≤ F i :=
  hF.isSpanning_iff

/-- **Proposition 12.2** (p. 212). Let `F₀, …, F_{t-1}` be the list of the maximal simplices. It is
a shelling order if and only if the following holds: whenever `σ` is a simplex in `F_i ∩ F_j` with
`i < j` and `dim σ ≤ dim F_j - 2`, there are `k < j` and a simplex `τ` in `F_k ∩ F_j` that contains
`σ` as a proper subsimplex. The first condition is the case `σ = ∅`. -/
theorem proposition_12_2 [Finite K.Cell] {t : ℕ} {F : Fin t → K.Cell}
    (hF : Function.Injective F ∧ ∀ σ, IsMax σ ↔ ∃ j, F j = σ) : K.faceLabeling.IsShelling F ↔
      (∀ i j, i < j → 2 ≤ (K.vert (F j)).card → ∃ k < j, ∃ τ, τ ≤ F k ∧ τ ≤ F j) ∧
      ∀ i j, i < j → ∀ σ, σ ≤ F i → σ ≤ F j → (K.vert σ).card + 2 ≤ (K.vert (F j)).card →
        ∃ k < j, ∃ τ, τ ≤ F k ∧ τ ≤ F j ∧ σ < τ := by
  obtain ⟨h₁, h₂⟩ := injective_and_isMax_iff.mp hF
  exact isShelling_iff.trans ⟨fun h => h.2.2, fun h => ⟨h₁, h₂, h⟩⟩

/-- After **Proposition 12.2** (p. 212). The simplex `τ` can be chosen as `F_j ∖ {x}` for a vertex
`x` of `F_j` that is not in `σ`: every face of `F_j` without the vertex `x` is a face of `F_k`. -/
theorem proposition_12_2_opposite_face {t : ℕ} {F : Fin t → K.Cell}
    (hF : K.faceLabeling.IsShelling F) {i j : Fin t} (hij : i < j) :
    (∃ k < j, ∃ x ∈ K.vert (F j), ∀ τ ≤ F j, x ∉ K.vert τ → τ ≤ F k) ∧
      ∀ σ ≤ F j, σ ≤ F i → ∃ k < j, ∃ x ∈ K.vert (F j), x ∉ K.vert σ ∧
        ∀ τ ≤ F j, x ∉ K.vert τ → τ ≤ F k :=
  have h := (isShelling_iff_exists_opposite.mp hF).2.2
  ⟨h.1 hij, h.2 hij⟩

/-- After **Proposition 12.2** (p. 212). For the facets `F₀, …, F_{t-1}` of an abstract simplicial
complex the condition is: for `i < j` there is `k < j` with `|F_j ∖ F_k| = 1` and
`F_i ∩ F_j ⊆ F_k ∩ F_j`. -/
theorem proposition_12_2_abstract [DecidableEq V] {L : PreAbstractSimplicialComplex V} {t : ℕ}
    {F : Fin t → Finset V} (hL : ∀ σ, σ ∈ L ↔ σ.Nonempty ∧ ∃ j, σ ⊆ F j)
    (hne : ∀ j, (F j).Nonempty) (hF : ∀ i j, F i ⊆ F j → i = j) :
    (faceLabeling L).IsShelling (fun j => ⟨F j, (hL _).mpr ⟨hne j, j, Finset.Subset.rfl⟩⟩) ↔
      ∀ i j, i < j → ∃ k < j, (F j \ F k).card = 1 ∧ F i ∩ F j ⊆ F k ∩ F j := by
  rw [← isNonpureShellingOrder_iff_isShelling hL hne, isNonpureShellingOrder_iff_inter]
  exact ⟨fun h => h.2.2, fun h => ⟨hne, hF, h⟩⟩

/-- After **Proposition 12.2** (p. 212). The spanning simplices may be glued at any later point: if
the simplices of a shelling are rearranged by `e` such that no simplex that is not spanning is moved
behind a later one, the result is a shelling with the same spanning simplices. -/
theorem proposition_12_2_rearrangement {t : ℕ} {F : Fin t → K.Cell}
    (hF : K.faceLabeling.IsShelling F) (e : Equiv.Perm (Fin t))
    (he : ∀ a b, e a < e b → ¬ K.faceLabeling.IsSpanning F (e a) → a < b) :
    K.faceLabeling.IsShelling (F ∘ e) ∧
      ∀ b, K.faceLabeling.IsSpanning (F ∘ e) b ↔ K.faceLabeling.IsSpanning F (e b) := by
  obtain ⟨h₁, h₂⟩ := hF.comp_equiv e he
  exact ⟨h₁, fun b => by rw [IsSpanning, h₂]; rfl⟩

/-- After **Proposition 12.2** (p. 212). The spanning simplices may be assumed to be the tail of the
shelling order. -/
theorem proposition_12_2_spanning_last {t : ℕ} {F : Fin t → K.Cell}
    (hF : K.faceLabeling.IsShelling F) : ∃ e : Equiv.Perm (Fin t),
      K.faceLabeling.IsShelling (F ∘ e) ∧
      (∀ b, K.faceLabeling.IsSpanning (F ∘ e) b ↔ K.faceLabeling.IsSpanning F (e b)) ∧
      ∀ a b, ¬ K.faceLabeling.IsSpanning F (e a) → K.faceLabeling.IsSpanning F (e b) → a < b :=
  let ⟨e, h₁, h₂, h₃, _⟩ := hF.exists_spanning_last
  ⟨e, h₁, h₂, h₃⟩

/-- **Theorem 12.3(1)** (p. 213), first part, for the space of a generalized simplicial complex with
ordered vertices as a CW complex. Let `F` be a shelling. The subcomplex of the cells that are not
spanning simplices collapses to each vertex `c` of the first simplex; the subcomplex consists of the
points outside the open cells of the spanning simplices. -/
theorem theorem_12_3_1 [LinearOrder V] {t : ℕ} {F : Fin t → K.Cell}
    (hF : K.faceLabeling.IsShelling F) {j₀ : Fin t} (h₀ : ∀ i, j₀ ≤ i) {c : K.Cell} (hc : c ≤ F j₀)
    (hc' : (K.vert c).card = 1) :
    ∃ D E : Topology.CWComplex.Subcomplex (Set.univ : Set |K.gluing.toSSet|),
      (D : Set |K.gluing.toSSet|) = Set.univ \ ⋃ σ ∈ K.faceLabeling.spanning F,
        (K.cellOrderIsoCellPoset σ).openCell ∧
      CellPoset.cells E = {K.cellOrderIsoCellPoset c} ∧ CellPoset.CollapsesTo D E :=
  let ⟨E, hE, h⟩ := hF.collapsesTo_vertex K.cellOrderIsoCellPoset h₀ hc hc'
  ⟨_, E, hF.coe_nonspanningSubcomplex _, hE, h⟩

/-- **Theorem 12.3(1)** (p. 213), for the geometric realization `K.Space`: the union of the closed
simplices that are not spanning is contractible. -/
theorem theorem_12_3_1_contractible {t : ℕ} [Nonempty (Fin t)] {F : Fin t → K.Cell}
    (hF : K.faceLabeling.IsShelling F) :
    ContractibleSpace (⋃ σ ∈ (K.faceLabeling.spanning F)ᶜ,
      Set.range (GeneralizedComplex.cellPoint σ) : Set K.Space) :=
  hF.contractibleSpace_nonspanning_space

/-- **Theorem 12.3(1)** (p. 213) for abstract simplicial complexes: the subcomplex of the faces that
are not spanning simplices is collapsible, in the sense of elementary simplicial collapses. -/
theorem theorem_12_3_1_abstract {L : PreAbstractSimplicialComplex V} {t : ℕ} [Nonempty (Fin t)]
    {F : Fin t → Face L} (hF : (faceLabeling L).IsShelling F) :
    ∃ D : PreAbstractSimplicialComplex V, (∀ σ, σ ∈ D ↔
      ∃ h : σ ∈ L, ⟨σ, h⟩ ∉ (faceLabeling L).spanning F) ∧ D.Collapsible :=
  ⟨nonspanningComplex hF, fun _ => Iff.rfl, collapsible_nonspanningComplex hF⟩

/-- **Theorem 12.3(1)** (p. 213), second part. Each simplex `F_j` of a shelling that is not the
first one and not spanning is glued over a cone: there is a vertex `a` of `F_j` in the intersection
of `F_j` with the earlier simplices such that with each simplex `σ` the intersection contains the
simplex with the vertices of `σ` and `a`. By `proposition_12_2_spanning_last` the simplices that are
not spanning may be assumed to come first. -/
theorem theorem_12_3_1_cones [DecidableEq V] {t : ℕ} {F : Fin t → K.Cell}
    (hF : K.faceLabeling.IsShelling F) {i j : Fin t} (hij : i < j)
    (hj : ¬ K.faceLabeling.IsSpanning F j) : ∃ a ∈ K.vert (F j),
      (∃ τ ∈ attaching F j, K.vert τ = {a}) ∧
        ∀ σ ∈ attaching F j, ∃ τ ∈ attaching F j, σ ≤ τ ∧ K.vert τ = insert a (K.vert σ) := by
  rw [isSpanning_iff_subset, Finset.not_subset] at hj
  obtain ⟨a, ha, haR⟩ := hj
  exact ⟨a, ha, hF.exists_vert_eq_singleton hij ha haR, fun σ hσ =>
    hF.exists_faceOn_insert ha haR hσ⟩

/-- **Theorem 12.3(2)**, display (12.1) (p. 213). The space of a nonempty generalized simplicial
complex with a shelling is homotopy equivalent to the wedge of the spheres `S^{dim σ}` for the
spanning simplices `σ`. -/
theorem theorem_12_3_2 {t : ℕ} [Nonempty (Fin t)] {F : Fin t → K.Cell}
    (hF : K.faceLabeling.IsShelling F) : Nonempty (K.Space ≃ₕ
      TopCat.sphereWedge.{u} fun σ : K.faceLabeling.spanning F => (K.vert σ.1).card - 1) :=
  hF.nonempty_homotopyEquiv_sphereWedge_space

/-- **Theorem 12.3(2)** (p. 213) for abstract simplicial complexes. -/
theorem theorem_12_3_2_abstract {L : PreAbstractSimplicialComplex V} {t : ℕ} [Nonempty (Fin t)]
    {F : Fin t → Face L} (hF : (faceLabeling L).IsShelling F) : Nonempty (Nerve.Poly L ≃ₕ
      TopCat.sphereWedge.{u} fun σ : (faceLabeling L).spanning F => σ.1.1.card - 1) :=
  hF.nonempty_homotopyEquiv_sphereWedge_poly

/-- **Theorem 12.3(3)** (p. 213). The reduced simplicial cohomology of a nonempty generalized
simplicial complex with ordered vertices and a shelling is free: in degree `n` the classes of the
elementary cochains `σ*`, for the spanning simplices `σ` of dimension `n`, are a basis. The value of
`σ*` is `1` at `σ` and `0` at the other simplices. The coefficients are in a ring `R`, for instance
`ℤ`. -/
theorem theorem_12_3_3 [LinearOrder V] (R : Type w) [Ring R] {t : ℕ} [Nonempty (Fin t)]
    {F : Fin t → K.Cell} (hF : K.faceLabeling.IsShelling F) (n : ℕ) :
    ∃ b : Module.Basis {σ : K.CellOfDim n // σ.1 ∈ K.faceLabeling.spanning F} R
        (reducedCellCohomology R R K.gluing.toSSet n),
      ∀ σ, ∃ h, b σ = (pointClasses R R K.gluing.toSSet n).mkQ (cellClass R R K.gluing.toSSet n
        ⟨elementaryCochain R (GluingData.ofSimplex (GeneralizedComplex.ofCell σ.1)), h⟩) :=
  ⟨hF.complexCohomologyBasis R n, hF.complexCohomologyBasis_apply R n⟩

/-- **Theorem 12.3(3)** (p. 213), first part. The simplicial cohomology of a nonempty shellable
complex is free in all degrees. -/
theorem theorem_12_3_3_free [LinearOrder V] (R : Type w) [Ring R] {t : ℕ} [Nonempty (Fin t)]
    {F : Fin t → K.Cell} (hF : K.faceLabeling.IsShelling F) (n : ℕ) :
    Module.Free R ((cellCochains R R K.gluing.toSSet ⊥).homology n) :=
  hF.free_complexCohomology R n

/-- **Theorem 12.3(3)** (p. 213), first part, for singular cohomology. The singular cohomology of
the geometric realization `|X|` of a nonsingular simplicial set `X` with a shelling is free in all
degrees. For a generalized simplicial complex `K` with ordered vertices and `X = K.gluing.toSSet`,
the space `|X|` is homeomorphic to `K.Space`. -/
theorem theorem_12_3_3_singular {X : SSet.{u}} [X.Nonsingular] (R : Type u) [CommRing R] {t : ℕ}
    [Nonempty (Fin t)] {F : Fin t → X.N} (hF : (nFaceLabeling X).IsShelling F) (n : ℕ) :
    Module.Free R (|X|.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) n) :=
  hF.free_singularCohomology R n

/-- **Theorem 12.3(3)** (p. 213) for the nerve of an acyclic category, or any nonsingular simplicial
set `X`, and for coefficients in a ring `R`. -/
theorem theorem_12_3_3_nerve {X : SSet.{u}} [X.Nonsingular] (R : Type w) [Ring R] {t : ℕ}
    [Nonempty (Fin t)] {F : Fin t → X.N} (hF : (nFaceLabeling X).IsShelling F) (n : ℕ) :
    ∃ b : Module.Basis {σ : X.nonDegenerate n // N.mk σ.1 σ.2 ∈ (nFaceLabeling X).spanning F} R
        (reducedCellCohomology R R X n),
      ∀ σ, ∃ h, b σ = (pointClasses R R X n).mkQ
        (cellClass R R X n ⟨elementaryCochain R σ.1.1, h⟩) :=
  ⟨hF.spanningCohomologyBasis R n, fun σ =>
    ⟨hF.elementaryCochain_mem R σ, hF.spanningCohomologyBasis_apply R n σ⟩⟩

/-- The remarks after **Theorem 12.3** (p. 213). If all maximal simplices have dimension `d`, the
reduced cohomology vanishes in the degrees `n ≠ d`. -/
theorem theorem_12_3_pure {X : SSet.{u}} [X.Nonsingular] {t : ℕ} [Nonempty (Fin t)]
    {F : Fin t → X.N} (hF : (nFaceLabeling X).IsShelling F) {d : ℕ} (hd : ∀ j, (F j).dim = d)
    {n : ℕ} (hn : n ≠ d) : Subsingleton (reducedCellCohomology ℤ ℤ X n) :=
  hF.subsingleton_reducedCellCohomology ℤ ℤ fun j h => hn (h.symm.trans (hd j))

/-- The remarks after **Theorem 12.3** (p. 213). For a shellable complex the reduced Euler
characteristic is the sum of `(-1)^{dim σ}` over the spanning simplices; if the complex is pure of
dimension `d`, their number is `(-1)^d` times the reduced Euler characteristic. -/
theorem theorem_12_3_eulerChar {L : PreAbstractSimplicialComplex V} {t : ℕ} [Nonempty (Fin t)]
    {F : Fin t → Face L} (hF : (faceLabeling L).IsShelling F) :
    L.reducedEulerChar = ∑ᶠ σ ∈ (faceLabeling L).spanning F, (-1 : ℤ) ^ (σ.1.card + 1) ∧
      ∀ d : ℕ, (∀ j, (F j).1.card = d + 1) →
        (((faceLabeling L).spanning F).ncard : ℤ) = (-1) ^ d * L.reducedEulerChar :=
  ⟨hF.reducedEulerChar_eq, fun _ hd => hF.ncard_spanning hd⟩

/-- The remarks after **Theorem 12.3** (p. 213). Let `P` be a finite poset with `0̂ ≠ 1̂` and let
the order complex of `P ∖ {0̂, 1̂}` be nonempty and shellable. Then the value `μ_P(0̂, 1̂)` of the
Möbius function is the sum of `(-1)^{dim σ}` over the spanning simplices. -/
theorem theorem_12_3_moebius {P : Type u} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]
    [BoundedOrder P] [Nontrivial P] {t : ℕ} [Nonempty (Fin t)]
    {F : Fin t → Face (orderComplex {x : P // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex}
    (hF : (faceLabeling _).IsShelling F) : IncidenceAlgebra.mu ℤ (⊥ : P) ⊤ =
      ∑ᶠ σ ∈ (faceLabeling _).spanning F, (-1 : ℤ) ^ (σ.1.card + 1) :=
  hF.mu_bot_top_eq

/-- **Remark 12.4** (p. 213). A shelling gives an acyclic matching on the set of the simplices whose
critical simplices are the spanning simplices and one vertex `c`, which can be any vertex of the
first simplex. -/
theorem remark_12_4 {t : ℕ} {F : Fin t → K.Cell} (hF : K.faceLabeling.IsShelling F) {j₀ : Fin t}
    (h₀ : ∀ i, j₀ ≤ i) {c : K.Cell} (hc : c ≤ F j₀) (hc' : (K.vert c).card = 1) :
    ∃ M : PosetMatching K.Cell, M.IsAcyclic ∧ M.critical = insert c (K.faceLabeling.spanning F) :=
  hF.exists_isAcyclic h₀ hc hc'

/-- **Remark 12.4** (p. 213). Adding the simplex `F_j` adds a Boolean lattice to the face poset: the
simplices `σ` of which `F_j` is the first simplex with `σ ≤ F_j` correspond to the nonempty sets `s`
with `R_j ⊆ s ⊆ F_j`, where `R_j` is the restriction set of `F_j`. -/
theorem remark_12_4_interval {t : ℕ} {F : Fin t → K.Cell} (hF : K.faceLabeling.IsShelling F)
    (j : Fin t) : ∃ e : (hF.firstIndex ⁻¹' {j} : Set K.Cell) ≃o
        {s : Finset V // s.Nonempty ∧ K.faceLabeling.restriction F j ⊆ s ∧ s ⊆ K.vert (F j)},
      (∀ σ, (e σ).1 = K.vert σ.1) ∧
        ∀ σ, hF.firstIndex σ = j ↔ σ ≤ F j ∧ ∀ i < j, ¬ σ ≤ F i := by
  refine ⟨hF.fiberOrderIso j, hF.coe_fiberOrderIso, fun σ => ⟨?_, fun ⟨h, h'⟩ => ?_⟩⟩
  · rintro rfl
    exact ⟨hF.le_firstIndex σ, fun i hi h => (hF.firstIndex_le h).not_gt hi⟩
  · exact (hF.firstIndex_le h).antisymm (le_of_not_gt fun hlt => h' _ hlt (hF.le_firstIndex σ))

/-- **Remark 12.4** (p. 213). The acyclic matching can be extended by any acyclic matching on the
Boolean lattice that is added: matchings on these lattices, one for each simplex of the shelling,
form a matching on the set of all simplices, and it is acyclic if and only if all of them are. -/
theorem remark_12_4_patch {t : ℕ} {F : Fin t → K.Cell} (hF : K.faceLabeling.IsShelling F)
    (M : ∀ j, PosetMatching (IsShelling.Interval K.faceLabeling F j)) :
    (PosetMatching.patch hF.firstIndex fun j =>
      (M j).comap (hF.fiberOrderIso j).toOrderEmbedding).IsAcyclic ↔ ∀ j, (M j).IsAcyclic :=
  hF.isAcyclic_patch_iff M

/-! ### 12.1.2 Shelling induced subcomplexes -/

/-- **Theorem 12.5** (p. 214). Let `F` be a shelling order of a generalized simplicial complex and
`S` a set of vertices such that for each maximal simplex `σ` the simplex `σ[S]`, which is spanned by
the vertices of `σ` in `S`, is a maximal simplex of the induced subcomplex on `S`. If `σ` has no
vertices in `S`, this says that the subcomplex has no nonempty simplices. Then the list of the
simplices `F_j[S]`, in the given order and without the repetitions, is a shelling order of the
induced subcomplex. The second part describes the indices that remain. -/
theorem theorem_12_5 {t : ℕ} {F : Fin t → K.Cell} (hF : K.faceLabeling.IsShelling F) (S : Set V)
    (hS : ∀ σ, IsMax σ → (∀ h, IsMax (K.faceLabeling.trace S σ h)) ∧
      (¬ (K.faceLabeling.traceVert S σ).Nonempty →
        IsEmpty {σ : K.Cell // (K.vert σ : Set V) ⊆ S})) :
    (K.faceLabeling.induced S).IsShelling (K.faceLabeling.traces S F) ∧
      ∀ j, K.faceLabeling.IsRelevant S F j ↔
        ∃ hj : (K.faceLabeling.traceVert S (F j)).Nonempty, ∀ i < j, ∀ hi,
          K.faceLabeling.trace S (F i) hi ≠ K.faceLabeling.trace S (F j) hj :=
  have h := tracesMaximal_iff.mpr hS
  ⟨hF.isShelling_induced h, fun _ => hF.isRelevant_iff h⟩

/-- **Theorem 12.5** (p. 214) for families of finite sets. Let `F` be a shelling order of an
abstract simplicial complex such that no nonempty set `F_i ∩ S` is properly contained in another
one. Then the sets `F_j ∩ S`, without the empty set and without repetitions, form a shelling order.
-/
theorem theorem_12_5_abstract {t : ℕ} {F : Fin t → Finset V} (hF : IsNonpureShellingOrder F)
    (S : Set V) [DecidablePred (· ∈ S)]
    (hS : ∀ i j, ((F i).filter (· ∈ S)).Nonempty → (F i).filter (· ∈ S) ⊆ (F j).filter (· ∈ S) →
      (F i).filter (· ∈ S) = (F j).filter (· ∈ S)) :
    IsNonpureShellingOrder fun j : {j // ((F j).filter (· ∈ S)).Nonempty ∧
      ∀ i < j, (F i).filter (· ∈ S) ≠ (F j).filter (· ∈ S)} => (F j.1).filter (· ∈ S) :=
  hF.filter hS

/-- **Theorem 12.5** (p. 214) under a weaker condition. Let `K` be shellable. Suppose that, whenever
a maximal simplex `ρ` contains the face of a maximal simplex `τ` opposite to a vertex `x ∈ S`, the
simplex `ρ` has at least as many vertices in `S` as `τ`, or `x` is the only vertex of `τ` in `S`.
Then the induced subcomplex on `S` is shellable. The condition of Theorem 12.5 implies this one. -/
theorem theorem_12_5_exchange (hK : K.faceLabeling.IsShellable) (S : Set V) :
    (K.faceLabeling.HasExchange S → (K.faceLabeling.induced S).IsShellable) ∧
      (K.faceLabeling.TracesMaximal S → K.faceLabeling.HasExchange S) :=
  ⟨hK.induced, TracesMaximal.hasExchange⟩

/-! ### 12.1.3 Shelling nerves of acyclic categories -/

variable {C : Type u} [Category.{v} C] [IsAcyclicCat C]

/-- **Proposition 12.6** (p. 215), first sentence. Let `C` be an acyclic category that is graded by
`r`, and let `R` be a set of ranks. If the nerve of `C` is shellable, the nerve of the full
subcategory of the objects with rank in `R` is shellable. The maximal chains of `C` may have
different lengths. -/
theorem proposition_12_6 {r : C → ℤ} (hr : AcyclicCat.IsGradedBy C r)
    (hC : (nFaceLabeling (nerve C)).IsShellable) (R : Set ℤ) :
    (nFaceLabeling (nerve (ObjectProperty.FullSubcategory fun x : C => r x ∈ R))).IsShellable :=
  AcyclicCat.isShellable_nerve_rankSelection hr hC R

/-- **Proposition 12.6** (p. 215), second sentence. Let `F` be a shelling order of the nerve of `C`,
and let all maximal chains `F_j` have the same set of ranks; for instance, all of them begin in rank
`0` and have the same number of morphisms. Then the restrictions of the chains `F_j` to the objects
with rank in `R`, in the given order and without repetitions, are a shelling order of the nerve of
the rank selection. -/
theorem proposition_12_6_order {r : C → ℤ} (hr : AcyclicCat.IsGradedBy C r) {t : ℕ}
    {F : Fin t → (nerve C).N} (hF : (nFaceLabeling (nerve C)).IsShelling F)
    (h : ∀ i j a, ∃ b, r ((F j).simplex.obj b) = r ((F i).simplex.obj a)) (R : Set ℤ) :
    (nFaceLabeling (nerve (ObjectProperty.FullSubcategory fun x : C => r x ∈ R))).IsShelling
        ((AcyclicCat.nerveFullSubcategoryIso fun x : C => r x ∈ R).symm ∘
          (nFaceLabeling (nerve C)).traces {c | r (c.obj 0) ∈ R} F) ∧
      ∀ j, (nFaceLabeling (nerve C)).IsRelevant {c | r (c.obj 0) ∈ R} F j ↔
        ∃ hj : ((nFaceLabeling (nerve C)).traceVert {c | r (c.obj 0) ∈ R} (F j)).Nonempty,
          ∀ i < j, ∀ hi, (nFaceLabeling (nerve C)).trace {c | r (c.obj 0) ∈ R} (F i) hi ≠
            (nFaceLabeling (nerve C)).trace {c | r (c.obj 0) ∈ R} (F j) hj :=
  have h' := AcyclicCat.tracesMaximal_nerve hr hF h R
  ⟨AcyclicCat.isShelling_nerve_fullSubcategory hF _ h', fun _ => hF.isRelevant_iff h'⟩

/-- **Proposition 12.6** (p. 215) for posets and order complexes. -/
theorem proposition_12_6_poset {P : Type u} [PartialOrder P] {r : P → ℤ}
    (hr : ∀ x y : P, x ⋖ y → r y = r x + 1)
    (hP : IsNonpureShellable (orderComplex P).toPreAbstractSimplicialComplex) (R : Set ℤ) :
    IsNonpureShellable (orderComplex {x // r x ∈ R}).toPreAbstractSimplicialComplex :=
  hP.rankSelection (fun x y h => hr x y h) R

/-- An example for **Proposition 12.6**: for each set `R` of numbers the order complex of the poset
of the subsets of `{0, …, n - 1}` whose number of elements lies in `R` is shellable. -/
theorem proposition_12_6_boolean (n : ℕ) (R : Set ℕ) : IsNonpureShellable
    (orderComplex {U : Finset (Fin n) // U.card ∈ R}).toPreAbstractSimplicialComplex :=
  isNonpureShellable_orderComplex_card_mem n R

/-- A graded poset with maximal chains of different lengths: the sets `∅`, `{0}`, `{0, 1}` and
`{2}`, ordered by inclusion. The rank is the number of elements. -/
abbrev TwoChainPoset : Type :=
  {s : Finset (Fin 3) // s = ∅ ∨ s = {0} ∨ s = {0, 1} ∨ s = {2}}

private instance : Fintype TwoChainPoset := Subtype.fintype _

private instance : DecidableLE TwoChainPoset := fun x y => inferInstanceAs (Decidable (x.1 ⊆ y.1))

private instance : DecidableLT TwoChainPoset := fun x y =>
  inferInstanceAs (Decidable (x.1 ⊂ y.1))

private theorem isMaxChain_iff_forall {P : Type u} [PartialOrder P] [DecidableEq P]
    {c : Finset P} : IsMaxChain (· ≤ ·) (c : Set P) ↔
      (∀ x ∈ c, ∀ y ∈ c, x ≤ y ∨ y ≤ x) ∧ ∀ z, z ∈ c ∨ ∃ x ∈ c, ¬ (x ≤ z ∨ z ≤ x) := by
  constructor
  · intro h
    refine ⟨fun x hx y hy => h.1.total hx hy, fun z => or_iff_not_imp_right.mpr fun hz => ?_⟩
    push Not at hz
    have h' := h.2 (h.1.insert fun x hx _ => (hz x hx).symm) (Set.subset_insert z _)
    exact Finset.mem_coe.mp (h' ▸ Set.mem_insert z _)
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x hx y hy _ => h₁ x hx y hy, fun d hd hcd => hcd.antisymm fun z hz => ?_⟩
    exact (h₂ z).resolve_right fun ⟨x, hx, h⟩ => h (hd.total (hcd hx) hz)

/-- An example for the paragraph before **Proposition 12.6** (p. 215). The poset with the maximal
chains `∅ ⊂ {0} ⊂ {0, 1}` and `∅ ⊂ {2}` is graded, and its order complex is shellable. The maximal
chain `∅ ⊂ {2}` contains `∅` as its only element with rank in `R = {0, 2}`, and `{∅}` is not a
maximal chain of the elements with rank in `R`, since `∅ ⊂ {0, 1}` is a longer one. So the condition
of Theorem 12.5 does not hold for this rank selection, while `proposition_12_6_poset` applies to it.
-/
theorem proposition_12_6_example :
    (∀ x y : TwoChainPoset, x ⋖ y → (y.1.card : ℤ) = x.1.card + 1) ∧
    IsNonpureShellable (orderComplex TwoChainPoset).toPreAbstractSimplicialComplex ∧
    ∃ c d : Finset TwoChainPoset, IsMaxChain (· ≤ ·) (c : Set TwoChainPoset) ∧
      IsChain (· ≤ ·) (d : Set TwoChainPoset) ∧ (∀ x ∈ d, x.1.card = 0 ∨ x.1.card = 2) ∧
      c.filter (fun x => x.1.card = 0 ∨ x.1.card = 2) ⊂ d := by
  let e : TwoChainPoset := ⟨∅, by decide⟩
  let a : TwoChainPoset := ⟨{0}, by decide⟩
  let b : TwoChainPoset := ⟨{0, 1}, by decide⟩
  let c : TwoChainPoset := ⟨{2}, by decide⟩
  have hmax : ∀ s : Finset TwoChainPoset, IsMaxChain (· ≤ ·) (s : Set TwoChainPoset) ↔
      ∃ j, ![{e, a, b}, {e, c}] j = s := by
    simp only [isMaxChain_iff_forall]
    decide
  refine ⟨fun x y h => ?_, isNonpureShellable_orderComplex_of_chains ![{e, a, b}, {e, c}]
    (by decide) hmax ?_, {e, c}, {e, b}, (hmax _).mpr ⟨1, rfl⟩, ?_, by decide, by decide⟩
  · have key : ∀ x y : TwoChainPoset, x < y → (∃ z, x < z ∧ z < y) ∨
        y.1.card = x.1.card + 1 := by decide
    exact_mod_cast (key x y h.1).resolve_left fun ⟨z, h₁, h₂⟩ => h.2 h₁ h₂
  · have key : ∀ i j : Fin 2, i < j → ∃ k < j,
        ∃ x ∈ (![{e, a, b}, {e, c}] : Fin 2 → Finset TwoChainPoset) j,
          x ∉ (![{e, a, b}, {e, c}] : Fin 2 → Finset TwoChainPoset) i ∧
          (![{e, a, b}, {e, c}] : Fin 2 → Finset TwoChainPoset) j \ {x} ⊆
            (![{e, a, b}, {e, c}] : Fin 2 → Finset TwoChainPoset) k := by decide
    intro i j hij
    obtain ⟨k, hk, x, hx, hxi, h⟩ := key i j hij
    exact ⟨k, hk, x, hx, hxi, by
      rw [← Finset.coe_singleton, ← Finset.coe_sdiff]
      exact Finset.coe_subset.mpr h⟩
  · have key : ∀ x ∈ ({e, b} : Finset TwoChainPoset), ∀ y ∈ ({e, b} : Finset TwoChainPoset),
        x ≤ y ∨ y ≤ x := by decide
    exact fun x hx y hy _ => key x hx y hy

end CombinatorialAlgebraicTopology
