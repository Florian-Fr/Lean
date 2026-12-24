module

public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices
public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic
public import TopComb.Hom.Cells
public import TopComb.Trisp.Basic

/-!
# Discrete configuration spaces and the complexes `Ω(Δ, T, G)`

Let `Δ` be a simplicial complex with vertices in `W`, and let `V` be an index set.

* `discreteConfiguration V Δ`: the discrete configuration space of `Δ`: the products
  `∏_{v ∈ V} σ_v` of pairwise disjoint simplices of `Δ`. For `V = Fin n` it is the complex
  `DC_n(Δ)`.
* `omegaComplex Δ r s`: the complex `Ω(Δ, r, s) = Δ^V ∩ Hom(r, s)` for relations `r` on `V` and `s`
  on `W`.

Both are complexes of products of simplices (`ProductComplex V W`), and
`discreteConfiguration_eq_omegaComplex` states `DC_V(Δ) = Δ^V ∩ Hom(K_V, K_W)`, where `K_V` and
`K_W` are the complete graphs; `omegaComplex_top` states that `Ω` is `Hom(r, s)` if `Δ` is the full
simplex on `W`.

**Generalized simplicial complexes.** If the simplices are not determined by their vertices, let `P`
be the poset of simplices and `vert : P →o NonemptyFinset W` the vertex set of a simplex. The cells
of `Δ^V` are the functions `V → P`, and

* `configurationCells V vert`, `omegaCells vert r s : LowerSet (V → P)` are the two complexes in
  this generality, with the corresponding statements `configurationCells_eq_omegaCells` and
  `omegaComplexIso`, the latter for `P` the face poset of an abstract simplicial complex.
* `nonDegenerateVertices X : X.N →o NonemptyFinset (X _⦋0⦌)` is the map `vert` for a simplicial set
  `X` with its poset `X.N` of nondegenerate simplices.
* `disjoint_nonDegenerateVertices_iff`: two closed simplices are disjoint if and only if they have
  no common vertex.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Definitions 9.26, 9.27 and the
  displays (9.2)–(9.4), p. 144.
* A. Abrams, *Configuration spaces and braid groups of graphs*, Ph.D. thesis, Berkeley, 2000.
-/

@[expose] public section

open Finset CategoryTheory Opposite TauCeti.SetLike
open scoped Simplicial

namespace TopComb

open ProductComplex

variable {V W : Type*}

/-! ### Abstract simplicial complexes -/

/-- The discrete configuration space of a simplicial complex `Δ` with factors indexed by `V`: the
products of pairwise disjoint faces of `Δ`. -/
def discreteConfiguration (V : Type*) (Δ : PreAbstractSimplicialComplex W) :
    ProductComplex V W where
  carrier := {η | (∀ v, (η v).1 ∈ Δ) ∧ ∀ u v, u ≠ v → Disjoint (η u).1 (η v).1}
  lower' _ _ h hη := ⟨(power V Δ).lower h hη.1, fun u v huv => (hη.2 u v huv).mono (h u) (h v)⟩

@[simp] theorem mem_discreteConfiguration {Δ : PreAbstractSimplicialComplex W}
    {η : V → NonemptyFinset W} : η ∈ discreteConfiguration V Δ ↔
      (∀ v, (η v).1 ∈ Δ) ∧ ∀ u v, u ≠ v → Disjoint (η u).1 (η v).1 := Iff.rfl

/-- The complex `Ω(Δ, r, s) = Δ^V ∩ Hom(r, s)`. -/
def omegaComplex (Δ : PreAbstractSimplicialComplex W) (r : V → V → Prop) (s : W → W → Prop) :
    ProductComplex V W := power V Δ ⊓ homCells r s

theorem mem_omegaComplex {Δ : PreAbstractSimplicialComplex W} {r : V → V → Prop}
    {s : W → W → Prop} {η : V → NonemptyFinset W} : η ∈ omegaComplex Δ r s ↔
      (∀ v, (η v).1 ∈ Δ) ∧ ∀ a b, r a b → ∀ u ∈ (η a).1, ∀ w ∈ (η b).1, s u w := Iff.rfl

/-- The cells of `Hom(K_V, K_W)` are the families of pairwise disjoint sets. -/
theorem mem_homCells_complete {η : V → NonemptyFinset W} :
    η ∈ homCells (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj ↔
      ∀ u v, u ≠ v → Disjoint (η u).1 (η v).1 :=
  forall₃_congr fun _ _ _ => disjoint_iff_ne.symm

/-- **Discrete configuration spaces and Hom complexes**: `DC_V(Δ) = Δ^V ∩ Hom(K_V, K_W)`. -/
theorem discreteConfiguration_eq_inf (Δ : PreAbstractSimplicialComplex W) :
    discreteConfiguration V Δ =
      power V Δ ⊓ homCells (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj := by
  ext η
  exact and_congr_right fun _ => mem_homCells_complete.symm

/-- `DC_V(Δ) = Ω(Δ, K_V, K_W)`. -/
theorem discreteConfiguration_eq_omegaComplex (Δ : PreAbstractSimplicialComplex W) :
    discreteConfiguration V Δ =
      omegaComplex Δ (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj :=
  discreteConfiguration_eq_inf Δ

/-- If `Δ` is the full simplex on `W`, then `Ω(Δ, r, s) = Hom(r, s)`. -/
@[simp] theorem omegaComplex_top (r : V → V → Prop) (s : W → W → Prop) :
    omegaComplex ⊤ r s = homCells r s := by
  rw [omegaComplex, power_top, top_inf_eq]

/-- The discrete configuration space of the full simplex on `W` is `Hom(K_V, K_W)`. -/
theorem discreteConfiguration_top :
    discreteConfiguration V (⊤ : PreAbstractSimplicialComplex W) =
      homCells (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj := by
  rw [discreteConfiguration_eq_omegaComplex, omegaComplex_top]

/-! ### Generalized simplicial complexes -/

section Generalized

variable {P : Type*} [Preorder P]

/-- The discrete configuration space of a generalized simplicial complex with poset of simplices `P`
and vertex sets `vert`: the products of simplices without common vertices. -/
def configurationCells (V : Type*) (vert : P →o NonemptyFinset W) : LowerSet (V → P) where
  carrier := {σ | ∀ u v, u ≠ v → Disjoint (vert (σ u)).1 (vert (σ v)).1}
  lower' _ _ h hσ u v huv :=
    (hσ u v huv).mono (vert.monotone (h u)) (vert.monotone (h v))

@[simp] theorem mem_configurationCells {vert : P →o NonemptyFinset W} {σ : V → P} :
    σ ∈ configurationCells V vert ↔ ∀ u v, u ≠ v → Disjoint (vert (σ u)).1 (vert (σ v)).1 :=
  Iff.rfl

/-- The complex `Ω(Δ, r, s)` of a generalized simplicial complex: the products of simplices `σ` such
that every vertex of `σ a` is related to every vertex of `σ b` whenever `r a b`. -/
def omegaCells (vert : P →o NonemptyFinset W) (r : V → V → Prop) (s : W → W → Prop) :
    LowerSet (V → P) := preimage vert (homCells r s)

theorem mem_omegaCells {vert : P →o NonemptyFinset W} {r : V → V → Prop} {s : W → W → Prop}
    {σ : V → P} : σ ∈ omegaCells vert r s ↔
      ∀ a b, r a b → ∀ u ∈ (vert (σ a)).1, ∀ w ∈ (vert (σ b)).1, s u w := Iff.rfl

/-- `DC_V(Δ) = Ω(Δ, K_V, K_W)` for generalized simplicial complexes. -/
theorem configurationCells_eq_omegaCells (vert : P →o NonemptyFinset W) :
    configurationCells V vert =
      omegaCells vert (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj := by
  ext σ
  exact mem_homCells_complete.symm

end Generalized

/-- The vertex set of a face of an abstract simplicial complex, as a monotone map. -/
def simplexVertices (Δ : PreAbstractSimplicialComplex W) : Face Δ →o NonemptyFinset W where
  toFun σ := ⟨σ.1, (Δ.isRelLowerSet_faces σ.2).1⟩
  monotone' _ _ h := h

@[simp] theorem coe_simplexVertices {Δ : PreAbstractSimplicialComplex W} (σ : Face Δ) :
    (simplexVertices Δ σ).1 = σ.1 := rfl

/-- For an abstract simplicial complex the two descriptions of `Ω(Δ, r, s)` have isomorphic posets
of cells. -/
def omegaComplexIso (Δ : PreAbstractSimplicialComplex W) (r : V → V → Prop) (s : W → W → Prop) :
    omegaCells (simplexVertices Δ) r s ≃o omegaComplex Δ r s where
  toFun σ := ⟨fun v => simplexVertices Δ (σ.1 v), fun v => (σ.1 v).2, σ.2⟩
  invFun η := ⟨fun v => ⟨(η.1 v).1, η.2.1 v⟩, η.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-! ### Simplicial sets -/

open Classical in
/-- The set of vertices of a nondegenerate simplex of a simplicial set, as a monotone map on the
poset of nondegenerate simplices. -/
noncomputable def nonDegenerateVertices (X : SSet) : X.N →o NonemptyFinset (X _⦋0⦌) where
  toFun x := ⟨univ.image (vertexAt x.simplex), univ_nonempty.image _⟩
  monotone' x y h := by
    obtain ⟨f, _, hf⟩ := SSet.N.le_iff_exists_mono.1 h
    refine image_subset_iff.2 fun i _ => mem_image.2 ⟨f.toOrderHom i, mem_univ _, ?_⟩
    rw [← hf, vertexAt_map]

theorem mem_nonDegenerateVertices {X : SSet} {x : X.N} {v : X _⦋0⦌} :
    v ∈ (nonDegenerateVertices X x).1 ↔ ∃ i, vertexAt x.simplex i = v := by
  classical
  exact mem_image.trans ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, mem_univ _, h⟩⟩

/-- The vertices of a simplex are the `0`-simplices of the subcomplex generated by it. -/
theorem mem_nonDegenerateVertices_iff_mem_subcomplex {X : SSet} {x : X.N} {v : X _⦋0⦌} :
    v ∈ (nonDegenerateVertices X x).1 ↔ v ∈ x.subcomplex.obj (op ⦋0⦌) := by
  rw [mem_nonDegenerateVertices]
  refine Iff.trans ?_ (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).symm
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨SimplexCategory.const ⦋0⦌ ⦋x.dim⦌ i, rfl⟩
  · rintro ⟨f, rfl⟩
    refine ⟨f.toOrderHom 0, ?_⟩
    rw [vertexAt, ← SimplexCategory.eq_const_of_zero f]

/-- Two nondegenerate simplices have no common vertex if and only if the closed simplices, as
subcomplexes, are disjoint. -/
theorem disjoint_nonDegenerateVertices_iff {X : SSet} {x y : X.N} :
    Disjoint (nonDegenerateVertices X x).1 (nonDegenerateVertices X y).1 ↔
      Disjoint x.subcomplex y.subcomplex := by
  constructor
  · intro h A hx hy
    refine fun U z hz => ?_
    have hv : X.map (SimplexCategory.const ⦋0⦌ U.unop 0).op z ∈ A.obj (op ⦋0⦌) := A.map _ hz
    exact (Finset.disjoint_left.1 h (mem_nonDegenerateVertices_iff_mem_subcomplex.2 (hx _ hv))
      (mem_nonDegenerateVertices_iff_mem_subcomplex.2 (hy _ hv))).elim
  · intro h
    refine Finset.disjoint_left.2 fun v hx hy => ?_
    have hle : SSet.Subcomplex.ofSimplex v ≤ ⊥ := h
      ((SSet.Subcomplex.ofSimplex_le_iff _ _).2 (mem_nonDegenerateVertices_iff_mem_subcomplex.1 hx))
      ((SSet.Subcomplex.ofSimplex_le_iff _ _).2 (mem_nonDegenerateVertices_iff_mem_subcomplex.1 hy))
    exact hle _ (SSet.Subcomplex.mem_ofSimplex_obj v)

end TopComb
