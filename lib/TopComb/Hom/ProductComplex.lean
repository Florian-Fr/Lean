module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.UpperLower.CompleteLattice

/-!
# Complexes whose cells are products of simplices

Let `V` index the factors and let `W` be the common vertex set of the simplices. A cell of the
product `∏_{v ∈ V} Δ^W` is a product `∏_v η_v` of simplices of `Δ^W`, that is, a function `η` from
`V` to the nonempty finite subsets of `W`, and the faces of `η` are the functions `θ ≤ η`. A
subcomplex is a set of cells that contains the faces of its cells:

* `NonemptyFinset W`: the nonempty finite subsets of `W`, ordered by inclusion;
* `ProductComplex V W`: the lower sets of `V → NonemptyFinset W`.

This is the common form of the Hom complexes `Hom(T, G)` (`homCells` in `TopComb.Hom.Cells`), of the
complexes of morphisms `Hom_M` (`morphismComplex`), of discrete configuration spaces and of their
common generalization (`TopComb.Hom.Configuration`). The complete lattice of subcomplexes is that of
`LowerSet`; the poset of cells of `K : ProductComplex V W` is the type `K` (`↥K`), and its order
complex is the barycentric subdivision. The type `V → NonemptyFinset W` has the form `κ → P` of
`TopComb.Nerve.ProductChains`, by which the realization of its order complex is the product of the
realizations for the factors.

For generalized simplicial complexes, whose simplices are not determined by their vertices, the
factors are cells of a poset `P` with a monotone map to `NonemptyFinset W`, the vertex set of a
cell; `ProductComplex.preimage` pulls a complex of products back to a lower set of `V → P`.

## Main definitions and statements

* `ProductComplex.vertexCell φ`: the cell with the single point `φ : V → W`; `K.vertices`: the set
  of vertices of `K`. `ProductComplex.isMin_iff`: the minimal cells are the vertices.
* `ProductComplex.sections η`: the vertices of the cell `η`, the maps `φ` with `φ v ∈ η v`. They
  determine the cell (`sections_subset_iff`).
* `morphismComplex M`: the cells all of whose sections lie in the set `M` of maps `V → W`. It is
  the largest complex with vertex set `M` (`gc_vertices_morphismComplex`,
  `vertices_morphismComplex`).
* `ProductComplex.power Δ`: the power `Δ^V` of a simplicial complex on `W`.
* `ProductComplex.dim η = ∑_v (|η v| - 1)`: the dimension of a cell, strictly monotone, and `0`
  exactly for the vertices.
* `ProductComplex.mapCell f`, `ProductComplex.comapCell g`: the monotone maps of cells given by a
  map `f : W → W'` (images) and by a map `g : V → V'` (reindexing of the factors).

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 9.2, pp. 138–144;
  Definition 9.24, p. 142.
-/

@[expose] public section

open Finset

namespace TopComb

variable {V V' V'' W W' W'' : Type*}

/-! ### Nonempty finite sets -/

/-- The nonempty finite subsets of `W`, ordered by inclusion: the faces of the simplex with vertex
set `W`. -/
abbrev NonemptyFinset (W : Type*) : Type _ := {A : Finset W // A.Nonempty}

namespace NonemptyFinset

/-- The set with one element. -/
def single (w : W) : NonemptyFinset W := ⟨{w}, singleton_nonempty w⟩

@[simp] theorem coe_single (w : W) : (single w).1 = {w} := rfl

theorem mem_single {w w' : W} : w' ∈ (single w).1 ↔ w' = w := mem_singleton

theorem single_injective : Function.Injective (single : W → NonemptyFinset W) :=
  fun _ _ h => singleton_injective (congrArg Subtype.val h)

@[simp] theorem single_le_iff {w : W} {A : NonemptyFinset W} : single w ≤ A ↔ w ∈ A.1 :=
  singleton_subset_iff

theorem le_iff {A B : NonemptyFinset W} : A ≤ B ↔ ∀ w ∈ A.1, w ∈ B.1 := Iff.rfl

/-- The image of a nonempty finite set. -/
def image [DecidableEq W'] (f : W → W') (A : NonemptyFinset W) : NonemptyFinset W' :=
  ⟨A.1.image f, A.2.image f⟩

@[simp] theorem coe_image [DecidableEq W'] (f : W → W') (A : NonemptyFinset W) :
    (image f A).1 = A.1.image f := rfl

@[simp] theorem image_single [DecidableEq W'] (f : W → W') (w : W) :
    image f (single w) = single (f w) := Subtype.ext (image_singleton f w)

theorem image_mono [DecidableEq W'] (f : W → W') : Monotone (image f) :=
  fun _ _ h => image_subset_image h

end NonemptyFinset

open NonemptyFinset (single single_le_iff mem_single single_injective)

/-! ### Complexes of products of simplices -/

/-- A complex of products of simplices with factors indexed by `V` and vertices in `W`: a set of
functions `V → NonemptyFinset W` that contains with `η` every `θ ≤ η`. Its poset of cells is the
type `K` for `K : ProductComplex V W`. -/
abbrev ProductComplex (V W : Type*) : Type _ := LowerSet (V → NonemptyFinset W)

namespace ProductComplex

/-! #### Vertices and sections -/

/-- The cell with the single point `φ`. -/
def vertexCell (φ : V → W) : V → NonemptyFinset W := fun v => single (φ v)

@[simp] theorem vertexCell_apply (φ : V → W) (v : V) : vertexCell φ v = single (φ v) := rfl

theorem vertexCell_injective : Function.Injective (vertexCell : (V → W) → V → NonemptyFinset W) :=
  fun _ _ h => funext fun v => single_injective (congrFun h v)

/-- The vertices of a cell `η`: the maps `φ` with `φ v ∈ η v` for all `v`. -/
def sections (η : V → NonemptyFinset W) : Set (V → W) := {φ | ∀ v, φ v ∈ (η v).1}

theorem mem_sections {η : V → NonemptyFinset W} {φ : V → W} :
    φ ∈ sections η ↔ ∀ v, φ v ∈ (η v).1 := Iff.rfl

theorem vertexCell_le_iff {η : V → NonemptyFinset W} {φ : V → W} :
    vertexCell φ ≤ η ↔ φ ∈ sections η := forall_congr' fun _ => single_le_iff

@[simp] theorem sections_vertexCell (φ : V → W) : sections (vertexCell φ) = {φ} := by
  ext ψ
  simp only [mem_sections, vertexCell_apply, mem_single, Set.mem_singleton_iff, funext_iff]

theorem sections_nonempty (η : V → NonemptyFinset W) : (sections η).Nonempty :=
  ⟨fun v => (η v).2.choose, fun v => (η v).2.choose_spec⟩

/-- Every element of a factor of a cell is the coordinate of a section. -/
theorem exists_section (η : V → NonemptyFinset W) {v : V} {w : W} (hw : w ∈ (η v).1) :
    ∃ φ ∈ sections η, φ v = w := by
  classical
  obtain ⟨φ, hφ⟩ := sections_nonempty η
  refine ⟨Function.update φ v w, fun u => ?_, Function.update_self ..⟩
  rcases eq_or_ne u v with rfl | h
  · rwa [Function.update_self]
  · rw [Function.update_of_ne h]
    exact hφ u

/-- Two elements of two different factors of a cell are the coordinates of one section. -/
theorem exists_section₂ (η : V → NonemptyFinset W) {v v' : V} (hv : v ≠ v') {w w' : W}
    (hw : w ∈ (η v).1) (hw' : w' ∈ (η v').1) : ∃ φ ∈ sections η, φ v = w ∧ φ v' = w' := by
  classical
  obtain ⟨φ, hφ, h⟩ := exists_section η hw
  refine ⟨Function.update φ v' w', fun u => ?_, ?_, Function.update_self ..⟩
  · rcases eq_or_ne u v' with rfl | h
    · rwa [Function.update_self]
    · rw [Function.update_of_ne h]
      exact hφ u
  · rwa [Function.update_of_ne hv]

/-- A cell is determined by its sections, and faces correspond to subsets of sections. -/
theorem sections_subset_iff {η θ : V → NonemptyFinset W} : sections η ⊆ sections θ ↔ η ≤ θ := by
  refine ⟨fun h v w hw => ?_, fun h φ hφ v => h v (hφ v)⟩
  obtain ⟨φ, hφ, rfl⟩ := exists_section η hw
  exact h hφ v

theorem sections_injective : Function.Injective (sections : (V → NonemptyFinset W) → Set (V → W)) :=
  fun _ _ h => le_antisymm (sections_subset_iff.1 h.le) (sections_subset_iff.1 h.ge)

variable (K : ProductComplex V W)

/-- The vertices of a complex of products of simplices, as maps `V → W`. -/
def vertices : Set (V → W) := {φ | vertexCell φ ∈ K}

@[simp] theorem mem_vertices {φ : V → W} : φ ∈ K.vertices ↔ vertexCell φ ∈ K := Iff.rfl

variable {K}

/-- The sections of a cell of `K` are vertices of `K`. -/
theorem sections_subset_vertices {η : V → NonemptyFinset W} (hη : η ∈ K) :
    sections η ⊆ K.vertices := fun _ hφ => K.lower (vertexCell_le_iff.2 hφ) hη

/-- The minimal cells are the vertices. -/
theorem isMin_iff {η : K} : IsMin η ↔ ∃ φ, η.1 = vertexCell φ := by
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := sections_nonempty η.1
    have hle : vertexCell φ ≤ η.1 := vertexCell_le_iff.2 hφ
    exact ⟨φ, le_antisymm (h (b := ⟨vertexCell φ, K.lower hle η.2⟩) hle) hle⟩
  · rintro ⟨φ, hφ⟩ θ hθ
    obtain ⟨ψ, hψ⟩ := sections_nonempty θ.1
    have h : ψ ∈ sections η.1 := sections_subset_iff.2 hθ hψ
    rw [hφ, sections_vertexCell] at h
    subst h
    change η.1 ≤ θ.1
    rw [hφ]
    exact vertexCell_le_iff.2 hψ

/-- The complex is empty if and only if it has no vertices. -/
theorem isEmpty_iff_vertices : IsEmpty K ↔ K.vertices = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h φ hφ => h.false ⟨_, hφ⟩, fun h => ⟨fun η => ?_⟩⟩
  obtain ⟨φ, hφ⟩ := sections_nonempty η.1
  exact h φ (sections_subset_vertices η.2 hφ)

/-! #### Powers of simplicial complexes and pullbacks -/

/-- The power `Δ^V` of a simplicial complex `Δ` with vertices in `W`: the products of faces of
`Δ`. -/
def power (V : Type*) (Δ : PreAbstractSimplicialComplex W) : ProductComplex V W where
  carrier := {η | ∀ v, (η v).1 ∈ Δ}
  lower' _ θ h hη v := (Δ.isRelLowerSet_faces (hη v)).2 (h v) (θ v).2

@[simp] theorem mem_power {Δ : PreAbstractSimplicialComplex W} {η : V → NonemptyFinset W} :
    η ∈ power V Δ ↔ ∀ v, (η v).1 ∈ Δ := Iff.rfl

/-- The power of the full simplex on `W` contains all products of simplices. -/
@[simp] theorem power_top : power V (⊤ : PreAbstractSimplicialComplex W) = ⊤ :=
  LowerSet.ext (Set.eq_univ_of_forall fun η v => (η v).2)

/-- Let `P` be the poset of simplices of a generalized simplicial complex and `vert` the vertex set
of a simplex. The products of simplices whose vertex sets form a cell of `K`. -/
def preimage {P : Type*} [Preorder P] (vert : P →o NonemptyFinset W) (K : ProductComplex V W) :
    LowerSet (V → P) where
  carrier := {σ | (fun v => vert (σ v)) ∈ K}
  lower' _ _ h hσ := K.lower (fun v => vert.monotone (h v)) hσ

@[simp] theorem mem_preimage {P : Type*} [Preorder P] {vert : P →o NonemptyFinset W} {σ : V → P} :
    σ ∈ preimage vert K ↔ (fun v => vert (σ v)) ∈ K := Iff.rfl

/-! #### Dimension -/

/-- The dimension of a product of simplices, `∑_v (|η v| - 1)`. -/
def dim [Fintype V] (η : V → NonemptyFinset W) : ℕ := ∑ v, (#(η v).1 - 1)

theorem dim_mono [Fintype V] : Monotone (dim : (V → NonemptyFinset W) → ℕ) :=
  fun _ _ h => sum_le_sum fun v _ => Nat.sub_le_sub_right (card_le_card (h v)) 1

theorem dim_strictMono [Fintype V] : StrictMono (dim : (V → NonemptyFinset W) → ℕ) := by
  intro η θ h
  obtain ⟨hle, v, hv⟩ := Pi.lt_def.1 h
  refine sum_lt_sum (fun v _ => Nat.sub_le_sub_right (card_le_card (hle v)) 1) ⟨v, mem_univ v, ?_⟩
  have h₁ := card_lt_card (show (η v).1 ⊂ (θ v).1 from hv)
  have h₂ := (η v).2.card_pos
  omega

@[simp] theorem dim_vertexCell [Fintype V] (φ : V → W) : dim (vertexCell φ) = 0 := by
  simp [dim]

/-- The cells of dimension `0` are the vertices. -/
theorem dim_eq_zero_iff [Fintype V] {η : V → NonemptyFinset W} :
    dim η = 0 ↔ ∃ φ, η = vertexCell φ := by
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := sections_nonempty η
    refine ⟨φ, ((vertexCell_le_iff.2 hφ).eq_or_lt.resolve_right fun hlt => ?_).symm⟩
    have := dim_strictMono hlt
    omega
  · rintro ⟨φ, rfl⟩
    exact dim_vertexCell φ

/-! #### Maps of cells -/

/-- The map of cells induced by a map `f : W → W'` of the vertices: take the image of every
factor. -/
def mapCell [DecidableEq W'] (V : Type*) (f : W → W') :
    (V → NonemptyFinset W) →o (V → NonemptyFinset W') where
  toFun η v := NonemptyFinset.image f (η v)
  monotone' _ _ h v := NonemptyFinset.image_mono f (h v)

@[simp] theorem mapCell_apply [DecidableEq W'] (f : W → W') (η : V → NonemptyFinset W) (v : V) :
    mapCell V f η v = NonemptyFinset.image f (η v) := rfl

/-- The map of cells induced by a map `g : V → V'` of the index sets: the factor of index `v` is the
factor of index `g v` of the given cell. -/
def comapCell (g : V → V') (W : Type*) : (V' → NonemptyFinset W) →o (V → NonemptyFinset W) where
  toFun η v := η (g v)
  monotone' _ _ h v := h (g v)

@[simp] theorem comapCell_apply (g : V → V') (η : V' → NonemptyFinset W) (v : V) :
    comapCell g W η v = η (g v) := rfl

@[simp] theorem mapCell_vertexCell [DecidableEq W'] (f : W → W') (φ : V → W) :
    mapCell V f (vertexCell φ) = vertexCell (f ∘ φ) :=
  funext fun _ => NonemptyFinset.image_single f _

@[simp] theorem comapCell_vertexCell (g : V → V') (φ : V' → W) :
    comapCell g W (vertexCell φ) = vertexCell (φ ∘ g) := rfl

/-- The two ways of moving a cell commute. -/
theorem mapCell_comapCell [DecidableEq W'] (f : W → W') (g : V → V') (η : V' → NonemptyFinset W) :
    mapCell V f (comapCell g W η) = comapCell g W' (mapCell V' f η) := rfl

/-- An injective map of the vertices preserves the dimension of cells. -/
theorem dim_mapCell [Fintype V] [DecidableEq W'] {f : W → W'} (hf : Function.Injective f)
    (η : V → NonemptyFinset W) : dim (mapCell V f η) = dim η :=
  sum_congr rfl fun v _ => by
    rw [mapCell_apply, NonemptyFinset.coe_image, card_image_of_injective _ hf]

/-- A map of the vertices does not raise the dimension of a cell. -/
theorem dim_mapCell_le [Fintype V] [DecidableEq W'] (f : W → W') (η : V → NonemptyFinset W) :
    dim (mapCell V f η) ≤ dim η :=
  sum_le_sum fun _ _ => Nat.sub_le_sub_right card_image_le 1

end ProductComplex

/-! ### Complexes of morphisms -/

open ProductComplex

/-- The complex of morphisms `Hom_M` of a set `M` of maps `V → W`: the products of simplices all of
whose sections lie in `M`. -/
def morphismComplex (M : Set (V → W)) : ProductComplex V W where
  carrier := {η | sections η ⊆ M}
  lower' _ _ h hη := (sections_subset_iff.2 h).trans hη

@[simp] theorem mem_morphismComplex {M : Set (V → W)} {η : V → NonemptyFinset W} :
    η ∈ morphismComplex M ↔ ∀ φ : V → W, (∀ v, φ v ∈ (η v).1) → φ ∈ M := Iff.rfl

/-- The vertices of `Hom_M` are the elements of `M`. -/
@[simp] theorem vertices_morphismComplex (M : Set (V → W)) : (morphismComplex M).vertices = M := by
  ext φ
  change sections (vertexCell φ) ⊆ M ↔ _
  rw [sections_vertexCell, Set.singleton_subset_iff]

/-- A complex of products of simplices lies in `Hom_M` if and only if its vertices lie in `M`. -/
theorem gc_vertices_morphismComplex :
    GaloisConnection (ProductComplex.vertices : ProductComplex V W → Set (V → W))
      morphismComplex := by
  refine fun K M => ⟨fun h η hη => (sections_subset_vertices hη).trans h, fun h => ?_⟩
  rw [← vertices_morphismComplex M]
  exact fun φ hφ => h hφ

theorem morphismComplex_mono : Monotone (morphismComplex : Set (V → W) → ProductComplex V W) :=
  gc_vertices_morphismComplex.monotone_u

theorem morphismComplex_injective :
    Function.Injective (morphismComplex : Set (V → W) → ProductComplex V W) :=
  Function.LeftInverse.injective vertices_morphismComplex

end TopComb
