module

public import TopComb.Morse.HemisphereCollapse
public import TopComb.Morse.Patchwork
public import TopComb.Morse.Wedge

/-!
# Chapter 11, Section 2: discrete Morse theory for CW complexes

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 11.2, pp. 187–192: Theorem 11.11,
Definition 11.12, Theorem 11.13(a), (b), Theorem 11.15 and Example 0.

CW complexes are Mathlib's `Topology.CWComplex C`, for a subset `C` of a Hausdorff space. The
nonempty cells of `C` form the poset `TopComb.CellPoset C`, whose lower sets are the subcomplexes
(`CellPoset.subcomplexEquiv`); for a regular CW complex the order is the inclusion of the closed
cells. This is the poset `F(Δ) \ {0̂}` of the book, and acyclic matchings on it are those of
Section 11.1.

A polyhedral complex is a regular CW complex in which, for cells `a ⋖ b`, the closed cell of `b` is
a copy of a convex body with `a` as a facet (`CellPoset.IsConvexPair a b`). This property of
polyhedral complexes is all that is used. Theorem 11.13 is stated for finite complexes, as its proof
requires: the real line with the vertices at the integers and the matching `n ↦ [n, n + 1]` has no
critical cells.
-/

@[expose] public section

open TopComb TopComb.CellPoset CategoryTheory Relation Set Topology
open scoped ContinuousMap

namespace CombinatorialAlgebraicTopology

universe u

/-! ### Attaching cells along homotopic maps -/

/-- **Theorem 11.11** (p. 187). Let `h : X₁ ≃ₕ X₂` be a homotopy equivalence, and let `σ` be a cell
of dimension `n` with attaching maps `f₁ : ∂σ → X₁` and `f₂ : ∂σ → X₂` such that `h ∘ f₁` is
homotopic to `f₂`. Then `P₁ = X₁ ∪ σ` and `P₂ = X₂ ∪ σ` are homotopy equivalent, by an equivalence
that is equal to `h` on `X₁`. Here `j₁`, `j₂` are the maps of the ball, and `k₁`, `k₂` the
inclusions. -/
theorem theorem_11_11 {n : ℕ} {X₁ X₂ P₁ P₂ : TopCat.{u}} {f₁ : TopCat.diskBoundary.{u} n ⟶ X₁}
    {f₂ : TopCat.diskBoundary.{u} n ⟶ X₂} {j₁ : TopCat.disk.{u} n ⟶ P₁} {k₁ : X₁ ⟶ P₁}
    {j₂ : TopCat.disk.{u} n ⟶ P₂} {k₂ : X₂ ⟶ P₂}
    (h₁ : IsPushout (TopCat.diskBoundaryInclusion n) f₁ j₁ k₁)
    (h₂ : IsPushout (TopCat.diskBoundaryInclusion n) f₂ j₂ k₂) (h : X₁ ≃ₕ X₂)
    (hf : (h.toFun.comp f₁.hom).Homotopic f₂.hom) : ∃ H : P₁ ≃ₕ P₂, ∀ x, H (k₁ x) = k₂ (h x) :=
  exists_homotopyEquiv_of_isPushout h₁ h₂
    (TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion n).isEmbedding
    (hasHomotopyExtensionProperty_range_diskBoundaryInclusion n) h hf

/-- **Theorem 11.11**, Case 1 of the proof (p. 188). If a cell is attached to `X` along two
homotopic maps, the resulting spaces are homotopy equivalent, by an equivalence that is the identity
on `X`. -/
theorem theorem_11_11_case_1 {n : ℕ} {X P₁ P₂ : TopCat.{u}} {f₁ f₂ : TopCat.diskBoundary.{u} n ⟶ X}
    {j₁ : TopCat.disk.{u} n ⟶ P₁} {k₁ : X ⟶ P₁} {j₂ : TopCat.disk.{u} n ⟶ P₂} {k₂ : X ⟶ P₂}
    (h₁ : IsPushout (TopCat.diskBoundaryInclusion n) f₁ j₁ k₁)
    (h₂ : IsPushout (TopCat.diskBoundaryInclusion n) f₂ j₂ k₂)
    (hf : (f₁.hom).Homotopic f₂.hom) : ∃ H : P₁ ≃ₕ P₂, ∀ x, H (k₁ x) = k₂ x :=
  theorem_11_11 h₁ h₂ (.refl _) hf

/-- **Theorem 11.11**, Case 2 of the proof with display (11.3) (p. 189). If `h ∘ f₁ = f₂`, the map
from `X₁ ∪ σ` to `X₂ ∪ σ` that is `h` on `X₁` and the identity on `σ` is a homotopy equivalence. -/
theorem theorem_11_11_case_2 {n : ℕ} {X₁ X₂ P₁ P₂ : TopCat.{u}}
    {f₁ : TopCat.diskBoundary.{u} n ⟶ X₁} {f₂ : TopCat.diskBoundary.{u} n ⟶ X₂}
    {j₁ : TopCat.disk.{u} n ⟶ P₁} {k₁ : X₁ ⟶ P₁} {j₂ : TopCat.disk.{u} n ⟶ P₂} {k₂ : X₂ ⟶ P₂}
    (h₁ : IsPushout (TopCat.diskBoundaryInclusion n) f₁ j₁ k₁)
    (h₂ : IsPushout (TopCat.diskBoundaryInclusion n) f₂ j₂ k₂) (h : X₁ ≃ₕ X₂)
    (hf : ∀ x, h (f₁ x) = f₂ x) :
    ∃ H : P₁ ≃ₕ P₂, (∀ x, H (k₁ x) = k₂ (h x)) ∧ ∀ x, H (j₁ x) = j₂ x :=
  exists_homotopyEquiv_of_isPushout_of_eq h₁ h₂
    (TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion n).isEmbedding
    (hasHomotopyExtensionProperty_range_diskBoundaryInclusion n) h hf

/-! ### Elementary collapses -/

section Collapses

variable {X : Type u} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- **Definition 11.12**, elementary collapses (p. 189). The subspace `Y` of `Z` is obtained from
`Z` by an elementary collapse if `Z = Y ∪_φ Bⁿ⁺¹` for a map `φ : B₋ⁿ → Y`, where `B₋ⁿ` is the closed
hemisphere of the points with `x₀ ≤ 0` in the boundary of the ball `Bⁿ⁺¹`; that is, `Z` is the
pushout of the inclusion of `B₋ⁿ` in `Bⁿ⁺¹` and `φ`. -/
theorem definition_11_12 {Z Y : Set X} : IsBallCollapse Z Y ↔ ∃ (h : Y ⊆ Z) (n : ℕ)
    (φ : C(lowerHemisphere n, Y))
    (Φ : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Z)),
      IsPushout (lowerHemisphereInclusion.{u} n)
        (TopCat.ofHom ⟨fun x => φ x.down, by fun_prop⟩ : _ ⟶ TopCat.of Y)
        (TopCat.ofHom ⟨fun x => Φ x.down, by fun_prop⟩ : _ ⟶ TopCat.of Z)
        (TopCat.ofHom (ContinuousMap.inclusion h)) := Iff.rfl

/-- **Definition 11.12**, cellular collapses (p. 189). For subcomplexes `E' ⊆ E` of a CW complex,
the collapse is cellular if `E` has exactly two cells `a` and `b` that are not in `E'`, of
dimensions `n` and `n + 1`, and the map `Φ : Bⁿ⁺¹ → E` takes the open ball to `b` and the open
hemisphere opposite to `B₋ⁿ` to `a`. -/
theorem definition_11_12_cellular {E E' : CWComplex.Subcomplex C} : IsCellularCollapse E E' ↔
    ∃ (h : (E' : Set X) ⊆ E) (a b : CellPoset C) (n : ℕ) (φ : C(lowerHemisphere n, E'))
      (Φ : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, E)),
      a.dim = n ∧ b.dim = n + 1 ∧ a ∉ cells E' ∧ b ∉ cells E' ∧ cells E = cells E' ∪ {a, b} ∧
        IsHemisphereAttachment h φ Φ ∧
        (∀ x, (Φ x : X) ∈ b.openCell ↔ ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ < 1) ∧
        ∀ x, (Φ x : X) ∈ a.openCell ↔ ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 ∧
          0 < (x : EuclideanSpace ℝ (Fin (n + 1))) 0 := Iff.rfl

/-- The remark before Definition 11.12 (p. 189): if `Y` is obtained from `Z` by an elementary
collapse, then `Y` is a strong deformation retract of `Z`. -/
theorem definition_11_12_deformsOnto {Z Y : Set X} (h : IsBallCollapse Z Y) : DeformsOnto Z Y :=
  h.deformsOnto

open TauCeti.SetLike in
/-- The remark after Definition 11.12 (p. 189): the elementary simplicial collapses of Section 6.4
are cellular collapses. Here `P` and `P'` are subcomplexes of a simplicial complex `K`, and
`polySubcomplex K P` is the realization of `P` as a subcomplex of the realization of `K`. -/
theorem definition_11_12_simplicial {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    {P P' : PreAbstractSimplicialComplex ι} (hP : P ≤ K.toPreAbstractSimplicialComplex)
    (h : P.ElementaryCollapsesTo P') :
    letI := AbstractSimplicialComplex.realizationCWComplex K
    IsCellularCollapse (polySubcomplex K P) (polySubcomplex K P') :=
  isCellularCollapse_of_elementaryCollapsesTo K hP h

end Collapses

/-! ### The main theorem -/

section Main

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
  [RelCWComplex.Finite C] {M : PosetMatching (CellPoset C)}

/-- **Theorem 11.13(a)** (p. 189). Let `C` be a finite polyhedral complex and `M` an acyclic
matching on its nonempty cells. If the critical cells are the cells of a subcomplex `Δc`, then there
is a sequence of cellular collapses from `C` to `Δc`. -/
theorem theorem_11_13_a [CW.IsRegularCW C] (hpoly : ∀ a b : CellPoset C, a ⋖ b → IsConvexPair a b)
    (hM : M.IsAcyclic) {Δc : CWComplex.Subcomplex C} (hc : cells Δc = M.critical) :
    ReflTransGen IsCellularCollapse ⊤ Δc :=
  hM.reflTransGen_isCellularCollapse (fun _ ha => isRegularPair_of_isRegularCW (M.covBy_up ha))
    (fun _ ha => (hpoly _ _ (M.covBy_up ha)).isHemispherePair) hc

/-- **Theorem 11.13(a)** for finite CW complexes. It is enough that the matched pairs `(a, u(a))`
are regular: the characteristic maps of both cells are injective on the closed ball, and `a` lies in
the boundary of `u(a)`. If the critical cells are the cells of a subcomplex `Δc`, then `Δc` is
obtained by successive removal of pairs `(a, u(a))` with `a` a free face of `u(a)`, and it is a
strong deformation retract of `C`. -/
theorem theorem_11_13_a_regular (hreg : ∀ a ∈ M.lower, IsRegularPair a (M.up a)) (hM : M.IsAcyclic)
    {Δc : CWComplex.Subcomplex C} (hc : cells Δc = M.critical) :
    CollapsesTo ⊤ Δc ∧ DeformsOnto C Δc := by
  have h := hM.collapsesTo hreg hc
  refine ⟨h, ?_⟩
  have h' := h.deformsOnto
  rwa [Topology.RelCWComplex.Subcomplex.coe_top] at h'

/-- **Theorem 11.13(b)** (p. 189). Let `C` be a finite polyhedral complex, or more generally a
finite regular CW complex, and let `M` be an acyclic matching on its nonempty cells. Then `C` is
homotopy equivalent to a CW complex `Δc` whose cells of dimension `i` are in bijection with the
critical cells of dimension `i`, for every `i`. -/
theorem theorem_11_13_b [CW.IsRegularCW C] (hM : M.IsAcyclic) :
    ∃ (Δc : Type u) (_ : TopologicalSpace Δc) (_ : T2Space Δc) (_ : CWComplex (univ : Set Δc)),
      RelCWComplex.Finite (univ : Set Δc) ∧ Nonempty (C ≃ₕ Δc) ∧
        ∀ i, Nonempty (RelCWComplex.cell (univ : Set Δc) i ≃
          {x : CellPoset C // x ∈ M.critical ∧ x.dim = i}) :=
  hM.exists_cwComplex_homotopyEquiv fun _ ha => isRegularPair_of_isRegularCW (M.covBy_up ha)

/-- **Theorem 11.13(b)** for finite CW complexes that need not be regular. It is enough that the
matched pairs are regular; nothing is assumed of the critical cells. -/
theorem theorem_11_13_b_regular (hreg : ∀ a ∈ M.lower, IsRegularPair a (M.up a))
    (hM : M.IsAcyclic) :
    ∃ (Δc : Type u) (_ : TopologicalSpace Δc) (_ : T2Space Δc) (_ : CWComplex (univ : Set Δc)),
      RelCWComplex.Finite (univ : Set Δc) ∧ Nonempty (C ≃ₕ Δc) ∧
        ∀ i, Nonempty (RelCWComplex.cell (univ : Set Δc) i ≃
          {x : CellPoset C // x ∈ M.critical ∧ x.dim = i}) :=
  hM.exists_cwComplex_homotopyEquiv hreg

/-- **Theorem 11.13(b)** with one critical vertex. If an acyclic matching with regular pairs has a
critical vertex `v` and all other critical cells have dimension `d`, then `C` is homotopy equivalent
to a wedge of spheres of dimension `d`, one for each critical cell different from `v`. -/
theorem theorem_11_13_b_spheres (hreg : ∀ a ∈ M.lower, IsRegularPair a (M.up a))
    (hM : M.IsAcyclic) {v : CellPoset C} (hv : v ∈ M.critical) (hv₀ : v.dim = 0) (d : ℕ)
    (hd : ∀ x ∈ M.critical, x ≠ v → x.dim = d) :
    Nonempty (C ≃ₕ TopCat.sphereWedge.{u} fun _ : {x // x ∈ M.critical ∧ x ≠ v} => d) :=
  hM.nonempty_homotopyEquiv_sphereWedge hreg hv hv₀ d hd

end Main

section Simplicial

open TauCeti.SetLike

variable {ι : Type u}

/-- **Theorem 11.13(a)** for simplicial complexes. Let `M` be an acyclic matching on the nonempty
faces of a finite subcomplex `P` of a simplicial complex `K`. If the critical faces are the faces of
a subcomplex `Δc`, then `P` collapses simplicially to `Δc`, and there is a sequence of cellular
collapses of the realizations. -/
theorem theorem_11_13_a_simplicial [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    {P Δc : PreAbstractSimplicialComplex ι} (hP : P ≤ K.toPreAbstractSimplicialComplex)
    (hfin : P.faces.Finite) {M : PosetMatching (Face P)} (hM : M.IsAcyclic) (hc : Δc ≤ P)
    (hcrit : ∀ σ : Face P, σ ∈ M.critical ↔ σ.1 ∈ Δc) :
    letI := AbstractSimplicialComplex.realizationCWComplex K
    P.CollapsesTo Δc ∧
      ReflTransGen IsCellularCollapse (polySubcomplex K P) (polySubcomplex K Δc) :=
  ⟨PosetMatching.collapsesTo_of_critical_eq hM hfin hc hcrit,
    hM.reflTransGen_isCellularCollapse_realization K hP hfin hc hcrit⟩

/-- **Theorem 11.13(b)** for simplicial complexes. Let `M` be an acyclic matching on the nonempty
faces of a finite simplicial complex `K`. Then the realization of `K` is homotopy equivalent to a CW
complex whose cells of dimension `i` are in bijection with the critical faces with `i + 1` vertices.
-/
theorem theorem_11_13_b_simplicial {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    {M : PosetMatching (Face K)} (hM : M.IsAcyclic) :
    ∃ (Δc : Type u) (_ : TopologicalSpace Δc) (_ : T2Space Δc) (_ : CWComplex (univ : Set Δc)),
      RelCWComplex.Finite (univ : Set Δc) ∧ Nonempty (Nerve.Poly K ≃ₕ Δc) ∧
        ∀ i, Nonempty (RelCWComplex.cell (univ : Set Δc) i ≃
          {σ : Face K // σ ∈ M.critical ∧ σ.1.card = i + 1}) :=
  hM.exists_cwComplex_homotopyEquiv_poly hK

/-- **Theorem 11.13(b)** for simplicial complexes with one critical vertex. If all critical faces
except for a vertex `v` have dimension `d`, then the realization of `K` is homotopy equivalent to a
wedge of spheres of dimension `d`, one for each critical face different from `v`. -/
theorem theorem_11_13_b_simplicial_spheres {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) {M : PosetMatching (Face K)} (hM : M.IsAcyclic) {v : Face K}
    (hv : v ∈ M.critical) (hv₀ : v.1.card = 1) (d : ℕ)
    (hd : ∀ σ ∈ M.critical, σ ≠ v → σ.1.card = d + 1) :
    Nonempty (Nerve.Poly K ≃ₕ TopCat.sphereWedge.{u} fun _ : {σ // σ ∈ M.critical ∧ σ ≠ v} => d) :=
  hM.nonempty_homotopyEquiv_sphereWedge_poly hK hv hv₀ d hd

end Simplicial

/-- **Theorem 11.15** (p. 192). Let `F 0 ⊆ F 1 ⊆ ⋯ ⊆ F t = C` be a filtration of a CW complex `C` by
subcomplexes such that `F 0` is a single vertex `v` and, for each step, either `F (i + 1)` has
exactly one cell that is not in `F i` or `F i` and `F (i + 1)` are homotopy equivalent; in
particular the inclusion may be a homotopy equivalence. Then `C` is homotopy equivalent to a CW
complex whose cells are in bijection, for each dimension `m`, with `v` and the cells that appear as
`F (i + 1) \ F i`. The complex `C` need not be finite. -/
theorem theorem_11_15 {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
    (F : ℕ → CWComplex.Subcomplex C) (t : ℕ) {v : CellPoset C} (hv : v.dim = 0)
    (h₀ : cells (F 0) = {v}) (hmono : ∀ i < t, F i ≤ F (i + 1)) (ht : F t = ⊤)
    (hF : ∀ i < t, (∃ x, cells (F (i + 1)) \ cells (F i) = {x}) ∨
      Nonempty ((F i : Set X) ≃ₕ (F (i + 1) : Set X))) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W)),
      RelCWComplex.Finite (univ : Set W) ∧ Nonempty (C ≃ₕ W) ∧
        ∀ m, Nonempty (RelCWComplex.cell (univ : Set W) m ≃ {x : CellPoset C //
          (x = v ∨ ∃ i < t, cells (F (i + 1)) \ cells (F i) = {x}) ∧ x.dim = m}) :=
  exists_cwComplex_of_filtration F t hv h₀ hmono ht hF

/-! ### Example 0: internal collapses on the boundary of a simplex -/

section Example

open TauCeti.SetLike

/-- The complex of Example 0 (p. 192): the boundary of a simplex with `n + 2` vertices. Its faces
are the nonempty proper subsets of the set of vertices `{0, …, n + 1}`. -/
def example_0_complex (n : ℕ) : PreAbstractSimplicialComplex (Fin (n + 2)) where
  faces := {S | S.Nonempty ∧ S ≠ Finset.univ}
  isRelLowerSet_faces := fun _ hS => ⟨hS.1, fun _ hT hne => ⟨hne, fun h =>
    hS.2 (Finset.univ_subset_iff.mp (h ▸ hT))⟩⟩

/-- The faces of the complex of Example 0 are the nonempty proper subsets. -/
theorem mem_example_0_complex {n : ℕ} {S : Finset (Fin (n + 2))} :
    S ∈ example_0_complex n ↔ S.Nonempty ∧ S ≠ Finset.univ := Iff.rfl

instance (n : ℕ) : DecidablePred (· ∈ example_0_complex n) := fun S =>
  inferInstanceAs (Decidable (S.Nonempty ∧ S ≠ Finset.univ))

/-- The matching of Example 0 (p. 192): the pairs are `(S, S ∪ {0})` for the nonempty sets `S` of
vertices with `0 ∉ S` and `S ∪ {0}` not the set of all vertices. -/
def example_0_matching (n : ℕ) : PosetMatching (Face (example_0_complex n)) :=
  PosetMatching.insertMatching (· ∈ example_0_complex n) 0

/-- The matching of Example 0 is acyclic. -/
theorem example_0_isAcyclic (n : ℕ) : (example_0_matching n).IsAcyclic :=
  PosetMatching.isAcyclic_insertMatching

/-- The critical faces of Example 0 are the vertex `{0}` and the face of all other vertices. -/
theorem example_0_critical {n : ℕ} {σ : Face (example_0_complex n)} :
    σ ∈ (example_0_matching n).critical ↔ σ.1 = {0} ∨ σ.1 = Finset.univ.erase 0 := by
  have h₀ := σ.2.1
  refine PosetMatching.mem_critical_insertMatching.trans ?_
  simp only [mem_example_0_complex, not_and, not_not]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact Or.inr (by rw [← h' (Finset.insert_nonempty _ _), Finset.erase_insert h])
    · refine Or.inl ?_
      by_contra hne
      have hS : (σ.1.erase 0).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, Ne, Finset.erase_eq_empty_iff]
        exact not_or.mpr ⟨h₀.ne_empty, hne⟩
      exact Finset.notMem_erase 0 σ.1 ((h' hS).symm.subset (Finset.mem_univ 0))
  · rintro (h | h)
    · exact Or.inr ⟨by rw [h]; exact Finset.mem_singleton_self 0, fun h' => by simp [h] at h'⟩
    · exact Or.inl ⟨by rw [h]; exact Finset.notMem_erase _ _, fun _ => by
        rw [h, Finset.insert_erase (Finset.mem_univ 0)]⟩

/-- **Example 0** (p. 192). The boundary of a simplex with `n + 2` vertices is homotopy equivalent
to the sphere of dimension `n`: the critical faces of the matching are one vertex and one face of
dimension `n`. -/
theorem example_0 (n : ℕ) :
    Nonempty (Nerve.Poly (example_0_complex n) ≃ₕ TopCat.sphere.{0} n) := by
  let v : Face (example_0_complex n) := ⟨{0}, Finset.singleton_nonempty 0, fun h => by
    simpa using congrArg Finset.card h⟩
  have hcard : (Finset.univ.erase (0 : Fin (n + 2))).card = n + 1 := by simp
  let w : Face (example_0_complex n) := ⟨Finset.univ.erase 0, Finset.card_pos.mp (by omega),
    fun h => Finset.notMem_erase (0 : Fin (n + 2)) Finset.univ
      (h.symm.subset (Finset.mem_univ 0))⟩
  have hw : w ≠ v := fun h => by
    have e : Finset.univ.erase (0 : Fin (n + 2)) = {0} := congrArg Subtype.val h
    exact Finset.notMem_erase (0 : Fin (n + 2)) Finset.univ
      (e.symm.subset (Finset.mem_singleton_self 0))
  have hcrit : ∀ σ ∈ (example_0_matching n).critical, σ ≠ v → σ = w := fun σ hσ hσv =>
    Subtype.ext ((example_0_critical.mp hσ).resolve_left fun h => hσv (Subtype.ext h))
  obtain ⟨e⟩ := theorem_11_13_b_simplicial_spheres (toFinite _) (example_0_isAcyclic n)
    (v := v) (example_0_critical.mpr (Or.inl rfl)) (Finset.card_singleton 0) n fun σ hσ hσv => by
      rw [hcrit σ hσ hσv]
      exact hcard
  let _ : Unique {σ // σ ∈ (example_0_matching n).critical ∧ σ ≠ v} :=
    { default := ⟨w, example_0_critical.mpr (Or.inr rfl), hw⟩
      uniq := fun σ => Subtype.ext (hcrit σ.1 σ.2.1 σ.2.2) }
  obtain ⟨f⟩ := nonempty_homeomorph_sphereWedge_of_unique
    {σ // σ ∈ (example_0_matching n).critical ∧ σ ≠ v} n
  exact ⟨e.trans f.symm.toHomotopyEquiv⟩

end Example

end CombinatorialAlgebraicTopology
