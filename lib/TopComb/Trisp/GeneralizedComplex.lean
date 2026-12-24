module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Order.WellFounded
public import TopComb.Trisp.Cells

/-!
# Generalized simplicial complexes

A *generalized simplicial complex* is a polyhedral complex whose cells are simplices. The attaching
map of each cell is an isomorphism of the boundary of a simplex onto its image, so the vertices of a
cell are distinct, and the complex is described by its set of cells with the relation of being a
face and the vertex sets of the cells: every nonempty subset of the vertices of a cell spans exactly
one face of that cell. In contrast to an abstract simplicial complex, several cells may have the
same vertices. This is `TopComb.GeneralizedComplex V`, for the vertex set `V`.

A linear order on the vertices makes a generalized simplicial complex `K` into a regular trisp
(`TopComb.GeneralizedComplex.gluing`). Conversely, a regular trisp becomes a generalized simplicial
complex when the orders of the vertices of the simplices are forgotten
(`TopComb.GluingData.IsRegular.forget`); if one starts with `K`, this returns `K`
(`TopComb.GeneralizedComplex.forgetGluingIso`).

The space of `K` is in the module `TopComb.Trisp.GeneralizedSpace`.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Definition 2.41 and Section 2.3.1.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite Convexity

open scoped Simplicial

namespace TopComb

/-- A **generalized simplicial complex** with vertex set `V`: cells with a face relation, each cell
with a finite set of vertices, such that every nonempty set of vertices of a cell spans exactly one
face of the cell, and every element of `V` is a vertex. -/
structure GeneralizedComplex (V : Type u) where
  /-- The cells. -/
  Cell : Type u
  /-- The face relation. -/
  [order : PartialOrder Cell]
  /-- The vertices of a cell. -/
  vert : Cell → Finset V
  vert_nonempty (σ : Cell) : (vert σ).Nonempty
  vert_mono {σ τ : Cell} : σ ≤ τ → vert σ ⊆ vert τ
  existsUnique_face (τ : Cell) (s : Finset V) (hs : s.Nonempty) (h : s ⊆ vert τ) :
    ∃! σ : Cell, σ ≤ τ ∧ vert σ = s
  existsUnique_vertex (v : V) : ∃! σ : Cell, vert σ = {v}

attribute [instance] GeneralizedComplex.order

namespace GeneralizedComplex

variable {V : Type u} (K : GeneralizedComplex V)

variable {K} in
/-- Faces of a cell with the same vertices are equal. -/
theorem eq_of_vert_eq {σ σ' τ : K.Cell} (h : σ ≤ τ) (h' : σ' ≤ τ) (hv : K.vert σ = K.vert σ') :
    σ = σ' :=
  (K.existsUnique_face τ (K.vert σ) (K.vert_nonempty σ) (K.vert_mono h)).unique ⟨h, rfl⟩
    ⟨h', hv.symm⟩

variable {K} in
/-- Among the faces of one cell, the face relation is the inclusion of the vertex sets. -/
theorem le_iff_vert_subset {σ σ' τ : K.Cell} (h : σ ≤ τ) (h' : σ' ≤ τ) :
    σ ≤ σ' ↔ K.vert σ ⊆ K.vert σ' := by
  refine ⟨K.vert_mono, fun hv => ?_⟩
  obtain ⟨ρ, ⟨h1, h2⟩, -⟩ := K.existsUnique_face σ' (K.vert σ) (K.vert_nonempty σ) hv
  rwa [eq_of_vert_eq h (h1.trans h') h2.symm]

/-- The faces of a cell form the set of nonempty subsets of its vertices. -/
def facesOrderIso (τ : K.Cell) : Set.Iic τ ≃o {s : Finset V // s.Nonempty ∧ s ⊆ K.vert τ} where
  toEquiv := Equiv.ofBijective
    (fun σ => ⟨K.vert σ.1, K.vert_nonempty _, K.vert_mono σ.2⟩)
    ⟨fun σ σ' h => Subtype.ext (eq_of_vert_eq σ.2 σ'.2 (congrArg Subtype.val h)),
      fun ⟨s, hs, h⟩ =>
        let ⟨σ, h', _⟩ := K.existsUnique_face τ s hs h
        ⟨⟨σ, h'.1⟩, Subtype.ext h'.2⟩⟩
  map_rel_iff' {σ σ'} := (le_iff_vert_subset σ.2 σ'.2).symm

/-- An abstract simplicial complex is a generalized simplicial complex. -/
def ofComplex (L : AbstractSimplicialComplex V) : GeneralizedComplex V where
  Cell := {s : Finset V // s ∈ L}
  vert s := s.1
  vert_nonempty s := L.isRelLowerSet_faces.prop_of_mem s.2
  vert_mono h := h
  existsUnique_face τ s hs h :=
    ⟨⟨s, L.isRelLowerSet_faces.mem_of_le τ.2 h hs⟩, ⟨h, rfl⟩, fun _ h' => Subtype.ext h'.2⟩
  existsUnique_vertex v := ⟨⟨{v}, L.singleton_mem v⟩, rfl, fun _ h' => Subtype.ext h'⟩

/-! ### The trisp of a generalized simplicial complex with ordered vertices -/

section Gluing

variable [LinearOrder V]

/-- The cells of dimension `n`. -/
abbrev CellOfDim (n : ℕ) : Type u := {σ : K.Cell // (K.vert σ).card = n + 1}

variable {K} {n : ℕ}

/-- The increasing enumeration of the vertices of a cell. -/
def enum (σ : K.CellOfDim n) : Fin (n + 1) ↪o V := (K.vert σ.1).orderEmbOfFin σ.2

theorem range_enum (σ : K.CellOfDim n) : Set.range (enum σ) = K.vert σ.1 :=
  Finset.range_orderEmbOfFin _ _

theorem enum_unique (σ : K.CellOfDim n) {v : Fin (n + 1) → V} (hv : StrictMono v)
    (h : Set.range v = K.vert σ.1) : v = enum σ :=
  (hv.range_inj_of_wellFoundedLT (enum σ).strictMono).mp (h.trans (range_enum σ).symm)

/-- The set of vertices of the face `B_f σ`. -/
theorem exists_faceCell {m : ℕ} (f : Fin (m + 1) ↪o Fin (n + 1)) (σ : K.CellOfDim n) :
    ∃ ρ : K.CellOfDim m, ρ.1 ≤ σ.1 ∧ (enum ρ : Fin (m + 1) → V) = enum σ ∘ f := by
  have hsub : Finset.univ.map (f.trans (enum σ)).toEmbedding ⊆ K.vert σ.1 := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_coe.mp (range_enum σ ▸ Set.mem_range_self (f i))
  obtain ⟨ρ, ⟨h1, h2⟩, -⟩ := K.existsUnique_face σ.1 _ (Finset.univ_nonempty.map) hsub
  refine ⟨⟨ρ, by rw [h2]; simp⟩, h1,
    (enum_unique _ ((enum σ).strictMono.comp f.strictMono) ?_).symm⟩
  change _ = ((K.vert ρ : Finset V) : Set V)
  rw [h2]
  simp [Set.range_comp]

/-- The face of `σ` spanned by the vertices with numbers in the image of `f`. -/
def faceCell {m : ℕ} (f : Fin (m + 1) ↪o Fin (n + 1)) (σ : K.CellOfDim n) : K.CellOfDim m :=
  (exists_faceCell f σ).choose

theorem faceCell_le {m : ℕ} (f : Fin (m + 1) ↪o Fin (n + 1)) (σ : K.CellOfDim n) :
    (faceCell f σ).1 ≤ σ.1 := (exists_faceCell f σ).choose_spec.1

theorem enum_faceCell {m : ℕ} (f : Fin (m + 1) ↪o Fin (n + 1)) (σ : K.CellOfDim n) :
    (enum (faceCell f σ) : Fin (m + 1) → V) = enum σ ∘ f := (exists_faceCell f σ).choose_spec.2

theorem faceCell_unique {m : ℕ} {f : Fin (m + 1) ↪o Fin (n + 1)} {σ : K.CellOfDim n}
    {ρ : K.CellOfDim m} (h : ρ.1 ≤ σ.1) (h' : (enum ρ : Fin (m + 1) → V) = enum σ ∘ f) :
    faceCell f σ = ρ := by
  refine Subtype.ext (eq_of_vert_eq (faceCell_le f σ) h (Finset.coe_injective ?_))
  rw [← range_enum, ← range_enum, enum_faceCell, h']

theorem faceCell_faceCell {k m : ℕ} (g : Fin (k + 1) ↪o Fin (m + 1))
    (f : Fin (m + 1) ↪o Fin (n + 1)) (σ : K.CellOfDim n) :
    faceCell g (faceCell f σ) = faceCell (g.trans f) σ :=
  (faceCell_unique ((faceCell_le _ _).trans (faceCell_le _ _))
    (by rw [enum_faceCell, enum_faceCell]; rfl)).symm

variable (K) in
/-- **The trisp of a generalized simplicial complex with ordered vertices**: the `n`-simplices are
the `n`-dimensional cells, and `B_f σ` is the face of `σ` spanned by the vertices with numbers in
the image of `f`. -/
def gluing : GluingData.{u} where
  obj n := K.CellOfDim n.unop.len
  map f := ↾(faceCell (SemiSimplexCategory.homEquiv f.unop))
  map_id n := by
    ext σ
    exact congrArg Subtype.val (faceCell_unique le_rfl rfl)
  map_comp f g := by
    ext σ
    have h := faceCell_faceCell (SemiSimplexCategory.homEquiv g.unop)
      (SemiSimplexCategory.homEquiv f.unop) σ
    rw [← SemiSimplexCategory.homEquiv_comp] at h
    exact congrArg Subtype.val h.symm

/-- The cell given by a simplex of the trisp. -/
def cell (s : K.gluing.Simplex n) : K.CellOfDim n := s

/-- The simplex of the trisp given by a cell. -/
def ofCell (σ : K.CellOfDim n) : K.gluing.Simplex n := σ

open GluingData

theorem face_eq_faceCell {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (s : K.gluing.Simplex n) :
    cell (face f s) = faceCell (SemiSimplexCategory.homEquiv (faceHom f)) (cell s) := rfl

theorem enum_face {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (s : K.gluing.Simplex n) :
    (enum (cell (face f s)) : Fin (m + 1) → V) = enum (cell s) ∘ f.toOrderHom := by
  have h' : (operator (faceHom f)).toOrderHom = f.toOrderHom := by rw [operator_faceHom]
  exact (enum_faceCell _ _).trans (congrArg (fun v => enum (cell s) ∘ v) (congrArg DFunLike.coe h'))

theorem face_le {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (s : K.gluing.Simplex n) :
    (cell (face f s)).1 ≤ (cell s).1 := faceCell_le _ _

theorem enum_vertex (s : K.gluing.Simplex n) (i : Fin (n + 1)) :
    enum (cell (vertex s i)) 0 = enum (cell s) i := congrFun (enum_face _ s) 0

/-- The trisp of a generalized simplicial complex with ordered vertices is regular. -/
theorem gluing_isRegular : K.gluing.IsRegular := fun _ s i j h =>
  (enum (cell s)).injective ((enum_vertex s i).symm.trans
    ((congrArg (fun v => enum (cell v) 0) h).trans (enum_vertex s j)))

/-- A cell is a face of another cell exactly when it is one of its faces in the trisp. -/
theorem le_iff_exists_face {m : ℕ} (s : K.gluing.Simplex m) (t : K.gluing.Simplex n) :
    (cell s).1 ≤ (cell t).1 ↔ ∃ (f : ⦋m⦌ ⟶ ⦋n⦌) (_ : Mono f), face f t = s := by
  constructor
  · intro h
    have hr : ∀ i, ∃ j, enum (cell t) j = enum (cell s) i := fun i => by
      have h1 : enum (cell s) i ∈ (K.vert (cell s).1 : Set V) :=
        range_enum (cell s) ▸ Set.mem_range_self i
      have h2 : enum (cell s) i ∈ (K.vert (cell t).1 : Set V) := K.vert_mono h h1
      rwa [← range_enum] at h2
    choose f hf using hr
    have hs : StrictMono f := fun i j hij => by
      rw [← (enum (cell t)).lt_iff_lt, hf, hf]
      exact (enum (cell s)).strictMono hij
    have : Mono (SimplexCategory.mkHom ⟨f, hs.monotone⟩) :=
      SimplexCategory.mono_iff_injective.mpr hs.injective
    refine ⟨SimplexCategory.mkHom ⟨f, hs.monotone⟩, this, ?_⟩
    refine Subtype.ext (eq_of_vert_eq (τ := (cell t).1) (face_le _ t) h (Finset.coe_injective ?_))
    have h3 := range_enum (cell (face (SimplexCategory.mkHom ⟨f, hs.monotone⟩) t))
    rw [enum_face] at h3
    refine h3.symm.trans (Eq.trans ?_ (range_enum (cell s)))
    exact congrArg Set.range (funext hf)
  · rintro ⟨f, _, rfl⟩
    exact face_le f t

variable (K) in
/-- The cells are the simplices of the trisp. -/
def cellEquivSigma : K.Cell ≃ Σ n : ℕ, K.gluing.Simplex n where
  toFun σ := ⟨(K.vert σ).card - 1, ofCell ⟨σ, by
    have := Finset.card_pos.mpr (K.vert_nonempty σ); omega⟩⟩
  invFun s := (cell s.2).1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨n, ⟨σ, h⟩⟩
    obtain rfl : n = (K.vert σ).card - 1 := by
      have h : (K.vert σ).card = n + 1 := h
      omega
    rfl

end Gluing

end GeneralizedComplex
/-! ### Forgetting the orders in a regular trisp -/

namespace GluingData

variable {S : GluingData.{u}}

variable (S) in
/-- The set of all simplices of gluing data. -/
def Simplices : Type u := Σ n : ℕ, S.Simplex n

/-- The face relation on the simplices of gluing data. -/
instance : PartialOrder S.Simplices where
  le x y := ∃ (f : ⦋x.1⦌ ⟶ ⦋y.1⦌) (_ : Mono f), face f y.2 = x.2
  le_refl x := ⟨𝟙 _, inferInstance, face_id x.2⟩
  le_trans := by
    rintro ⟨k, x⟩ ⟨m, y⟩ ⟨n, z⟩ ⟨f, _, h⟩ ⟨g, _, h'⟩
    have : Mono (f ≫ g) := mono_comp f g
    exact ⟨f ≫ g, this, (face_comp f g z).trans ((congrArg (face f) h').trans h)⟩
  le_antisymm := by
    rintro ⟨m, x⟩ ⟨n, y⟩ ⟨f, _, h⟩ ⟨g, _, -⟩
    obtain rfl : m = n := le_antisymm (SimplexCategory.le_of_mono f) (SimplexCategory.le_of_mono g)
    obtain rfl := SimplexCategory.eq_id_of_mono f
    exact congrArg (Sigma.mk m) ((h.symm.trans (face_id y)))

theorem Simplices.le_iff {x y : S.Simplices} :
    x ≤ y ↔ ∃ (f : ⦋x.1⦌ ⟶ ⦋y.1⦌) (_ : Mono f), face f y.2 = x.2 := Iff.rfl

/-- A simplex as an element of the set of all simplices. -/
def Simplices.mk {n : ℕ} (x : S.Simplex n) : S.Simplices := ⟨n, x⟩

theorem Simplices.mk_le_mk_iff {m n : ℕ} {x : S.Simplex m} {y : S.Simplex n} :
    Simplices.mk x ≤ Simplices.mk y ↔ ∃ (f : ⦋m⦌ ⟶ ⦋n⦌) (_ : Mono f), face f y = x := Iff.rfl

theorem vertex_zero (s : S.Simplex 0) : vertex s 0 = s :=
  (face_eq_of_eq (Subsingleton.elim _ (𝟙 ⦋0⦌)) s).trans (face_id s)

/-- **The generalized simplicial complex of a regular trisp**, obtained by forgetting the order of
the vertices in each simplex. -/
def IsRegular.forget (hS : S.IsRegular) : GeneralizedComplex (S.Simplex 0) where
  Cell := S.Simplices
  vert x := Finset.univ.map ⟨vertex x.2, hS x.1 x.2⟩
  vert_nonempty x := Finset.univ_nonempty.map
  vert_mono := by
    rintro ⟨m, x⟩ ⟨n, y⟩ h v hv
    obtain ⟨f, _, rfl⟩ := (Simplices.mk_le_mk_iff (x := x) (y := y)).mp h
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_map.mpr ⟨f.toOrderHom i, Finset.mem_univ _, (vertex_face f y i).symm⟩
  existsUnique_face := by
    classical
    rintro ⟨n, y⟩ s hs h
    let J : Finset (Fin (n + 1)) := Finset.univ.filter fun i => vertex y i ∈ s
    have hJs : J.image (vertex y) = s := by
      ext v
      simp only [J, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hv => ?_⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (h hv)
      exact ⟨i, hv, rfl⟩
    have hJ : J.Nonempty := by rw [← hJs] at hs; exact hs.of_image
    obtain ⟨m, hm⟩ : ∃ m, J.card = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hJ)
    let e : Fin (m + 1) ↪o Fin (n + 1) := J.orderEmbOfFin hm
    have he : Set.range e = J := Finset.range_orderEmbOfFin _ hm
    have : Mono (SimplexCategory.mkHom e.toOrderHom) :=
      SimplexCategory.mono_iff_injective.mpr e.injective
    have key : ∀ {k : ℕ} (f : ⦋k⦌ ⟶ ⦋n⦌) [Mono f],
        ((Finset.univ.map ⟨vertex (face f y), hS k _⟩ : Finset (S.Simplex 0)) : Set (S.Simplex 0)) =
          vertex y '' Set.range f.toOrderHom := fun f _ => by
      rw [Finset.coe_map, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
      exact congrArg Set.range (funext fun i => vertex_face f y i)
    refine ⟨⟨m, face (SimplexCategory.mkHom e.toOrderHom) y⟩, ⟨⟨_, this, rfl⟩, ?_⟩, ?_⟩
    · refine Finset.coe_injective ((key _).trans ?_)
      rw [← hJs, Finset.coe_image, ← he]
      rfl
    · rintro ⟨k, x⟩ ⟨h3, h2⟩
      obtain ⟨f, _, rfl⟩ := (Simplices.mk_le_mk_iff (x := x) (y := y)).mp h3
      refine mk_face_eq_of_range_eq ((hS n y).image_injective ?_) y
      rw [← key f, h2, ← hJs, Finset.coe_image, ← he]
      rfl
  existsUnique_vertex v := by
    refine ⟨⟨0, v⟩, ?_, ?_⟩
    · refine Finset.coe_injective ?_
      rw [Finset.coe_map, Finset.coe_univ, Set.image_univ, Finset.coe_singleton]
      ext w
      simp only [Function.Embedding.coeFn_mk, Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact vertex_zero v
      · rintro rfl
        exact ⟨0, vertex_zero _⟩
    · rintro ⟨n, x⟩ h
      obtain rfl : n = 0 := by simpa using congrArg Finset.card h
      have h1 : vertex x 0 ∈ ({v} : Finset (S.Simplex 0)) := by
        rw [← h]
        exact Finset.mem_map_of_mem _ (Finset.mem_univ 0)
      rw [vertex_zero, Finset.mem_singleton] at h1
      exact congrArg (Sigma.mk 0) h1

end GluingData

namespace GeneralizedComplex

/-- An isomorphism of generalized simplicial complexes: bijections of the vertices and of the cells
that respect faces and vertex sets. -/
structure Iso {V W : Type u} (K : GeneralizedComplex V) (L : GeneralizedComplex W) where
  /-- The bijection of the vertices. -/
  vertexEquiv : V ≃ W
  /-- The bijection of the cells. -/
  cellIso : K.Cell ≃o L.Cell
  vert_cellIso (σ : K.Cell) : L.vert (cellIso σ) = (K.vert σ).map vertexEquiv.toEmbedding

variable {V : Type u} [LinearOrder V] (K : GeneralizedComplex V)

omit [LinearOrder V] in
/-- The cell of a vertex. -/
def vertexCell (v : V) : K.CellOfDim 0 :=
  ⟨(K.existsUnique_vertex v).choose, by rw [(K.existsUnique_vertex v).choose_spec.1]; rfl⟩

omit [LinearOrder V] in
theorem vert_vertexCell (v : V) : K.vert (K.vertexCell v).1 = {v} :=
  (K.existsUnique_vertex v).choose_spec.1

theorem enum_vertexCell (v : V) (i : Fin 1) : enum (K.vertexCell v) i = v := by
  have h : enum (K.vertexCell v) i ∈ (K.vert (K.vertexCell v).1 : Set V) :=
    (range_enum _).subset (Set.mem_range_self i)
  rw [vert_vertexCell] at h
  simpa using h

/-- The vertices of the trisp are the vertices of the complex. -/
def vertexEquivSimplexZero : V ≃ K.gluing.Simplex 0 where
  toFun v := ofCell (K.vertexCell v)
  invFun s := enum (cell s) 0
  left_inv v := K.enum_vertexCell v 0
  right_inv s := by
    refine Subtype.ext ((K.existsUnique_vertex _).choose_spec.2 _ ?_).symm
    refine Finset.coe_injective ((range_enum (cell s)).symm.trans ?_)
    rw [Finset.coe_singleton]
    exact Set.range_unique (ι := Fin 1)

/-- The cells with the face relation are the simplices of the trisp with the face relation. -/
def cellOrderIso : K.Cell ≃o K.gluing.Simplices where
  toEquiv := K.cellEquivSigma
  map_rel_iff' {σ τ} :=
    (le_iff_exists_face (K.cellEquivSigma σ).2 (K.cellEquivSigma τ).2).symm

/-- If the vertices of a generalized simplicial complex are ordered and the orders are forgotten in
the resulting trisp, the result is the original complex. -/
def forgetGluingIso : K.Iso (gluing_isRegular (K := K)).forget where
  vertexEquiv := K.vertexEquivSimplexZero
  cellIso := K.cellOrderIso
  vert_cellIso σ := by
    let x : K.gluing.Simplex _ := (K.cellEquivSigma σ).2
    have h : Set.range (enum (cell x)) = (K.vert σ : Set V) := range_enum (cell x)
    refine Finset.coe_injective ?_
    rw [Finset.coe_map, ← h, ← Set.range_comp]
    refine (Finset.coe_map _ _).trans ?_
    rw [Finset.coe_univ, Set.image_univ]
    refine congrArg Set.range (funext fun i => ?_)
    refine (K.vertexEquivSimplexZero.apply_symm_apply _).symm.trans ?_
    exact congrArg K.vertexEquivSimplexZero (enum_vertex x i)

/-! ### Two edges with the same vertices -/

/-- The cells of the complex with two vertices and two edges that connect them. -/
inductive TwoEdgesCell : Type
  /-- The vertices. -/
  | vertex (v : Bool)
  /-- The edges. -/
  | edge (e : Bool)
  deriving DecidableEq

instance : PartialOrder TwoEdgesCell where
  le x y := x = y ∨ ∃ v e, x = .vertex v ∧ y = .edge e
  le_refl _ := .inl rfl
  le_trans := by
    rintro x y z (rfl | ⟨v, e, rfl, rfl⟩) (rfl | ⟨v', e', h, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨v', e', h, rfl⟩
    · exact .inr ⟨v, e, rfl, rfl⟩
    · cases h
  le_antisymm := by
    rintro x y (rfl | ⟨v, e, rfl, rfl⟩) (h | ⟨v', e', h, -⟩)
    · rfl
    · rfl
    · exact h.symm
    · cases h

theorem univ_bool_ne_singleton (v : Bool) : (Finset.univ : Finset Bool) ≠ {v} := by
  revert v
  decide

/-- **The generalized simplicial complex with two vertices and two edges** that connect them. -/
def twoEdges : GeneralizedComplex Bool where
  Cell := TwoEdgesCell
  vert
    | .vertex v => {v}
    | .edge _ => Finset.univ
  vert_nonempty
    | .vertex v => Finset.singleton_nonempty v
    | .edge _ => Finset.univ_nonempty
  vert_mono := by
    rintro _ _ (rfl | ⟨v, e, rfl, rfl⟩)
    · exact subset_rfl
    · exact Finset.subset_univ _
  existsUnique_face := by
    have key : ∀ s : Finset Bool, s.Nonempty → s = Finset.univ ∨ ∃ v, s = {v} := by decide
    rintro (v | e) s hs h
    · obtain rfl := (Finset.subset_singleton_iff.mp h).resolve_left hs.ne_empty
      refine ⟨.vertex v, ⟨le_rfl, rfl⟩, ?_⟩
      rintro _ ⟨rfl | ⟨v', e', -, h'⟩, -⟩
      · rfl
      · cases h'
    · obtain rfl | ⟨v, rfl⟩ := key s hs
      · refine ⟨.edge e, ⟨le_rfl, rfl⟩, ?_⟩
        rintro _ ⟨rfl | ⟨v', e', rfl, -⟩, h2⟩
        · rfl
        · exact absurd h2.symm (univ_bool_ne_singleton v')
      · refine ⟨.vertex v, ⟨.inr ⟨v, e, rfl, rfl⟩, rfl⟩, ?_⟩
        rintro _ ⟨rfl | ⟨v', e', rfl, -⟩, h2⟩
        · exact absurd h2 (univ_bool_ne_singleton v)
        · exact congrArg _ (Finset.singleton_injective h2)
  existsUnique_vertex v := by
    refine ⟨.vertex v, rfl, ?_⟩
    rintro (v' | e) h
    · exact congrArg _ (Finset.singleton_injective h)
    · exact absurd h (univ_bool_ne_singleton v)

/-- In a complex isomorphic to an abstract simplicial complex, the cells are determined by their
vertices. -/
theorem Iso.injective_vert {V W : Type u} {K : GeneralizedComplex V}
    {L : AbstractSimplicialComplex W} (e : K.Iso (ofComplex L)) : Function.Injective K.vert := by
  intro σ τ h
  apply e.cellIso.injective
  apply Subtype.ext
  exact (e.vert_cellIso σ).trans ((congrArg _ h).trans (e.vert_cellIso τ).symm)

/-- The complex with two vertices and two edges is not isomorphic to an abstract simplicial
complex. -/
theorem isEmpty_iso_twoEdges {W : Type} (L : AbstractSimplicialComplex W) :
    IsEmpty (twoEdges.Iso (ofComplex L)) :=
  ⟨fun e => by
    have h : TwoEdgesCell.edge true = TwoEdgesCell.edge false := e.injective_vert rfl
    cases h⟩

end GeneralizedComplex

end TopComb
