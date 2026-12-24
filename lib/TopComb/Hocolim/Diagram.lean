module

public import TopComb.Trisp.Realization
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# Diagrams over trisps

Let `Δ` be a trisp, given by its gluing data `S`. A *diagram* over `Δ` with values in a category `C`
consists of an object `D(v)` for every vertex `v` and a morphism `D(v → w) : D(v) ⟶ D(w)` for every
edge from `v` to `w`, such that the morphisms commute over every triangle.

## Main definitions and statements

* `TopComb.GluingData.Edge S v w`: the edges of a trisp from `v` to `w`;
* `TopComb.TrispDiagram S C`: diagrams over a trisp, with the category structure given by the
  morphisms at the vertices that commute with the morphisms of the edges;
* `TopComb.TrispDiagram.along`: the morphism between two vertices of a simplex;
  `TopComb.TrispDiagram.along_comp`: the morphisms commute over all simplices;
* `TopComb.TrispDiagram.mapFunctor`, `TopComb.TrispDiagram.pullback`: functors `C ⥤ C'` turn
  diagrams in `C` into diagrams in `C'`, and maps of gluing data pull diagrams back;
* `TopComb.TrispDiagram.colim`: the colimit of a diagram of spaces, obtained by gluing along all
  maps, with its universal property.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 15.1.
-/

@[expose] public noncomputable section

universe v w v' w' u

open CategoryTheory Opposite Topology

open scoped Simplicial

namespace TopComb

/-! ### Edges of simplices -/

namespace GluingData

variable {S T : GluingData.{u}}

/-- The face inclusion of the edge between the vertices `i < j` of a simplex. -/
def edgeHom {n : ℕ} {i j : Fin (n + 1)} (h : i < j) : ⦋1⦌ₛ ⟶ ⦋n⦌ₛ :=
  SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono ![i, j] (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all))

theorem semiSimplexHom_ext {m n : ℕ} {f g : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ}
    (h : ∀ i, SemiSimplexCategory.homEquiv f i = SemiSimplexCategory.homEquiv g i) : f = g :=
  SemiSimplexCategory.hom_ext (RelEmbedding.ext h)

@[simp]
theorem homEquiv_edgeHom_zero {n : ℕ} {i j : Fin (n + 1)} (h : i < j) :
    SemiSimplexCategory.homEquiv (edgeHom h) (0 : Fin 2) = i := by
  rw [edgeHom, Equiv.apply_symm_apply]; rfl

@[simp]
theorem homEquiv_edgeHom_one {n : ℕ} {i j : Fin (n + 1)} (h : i < j) :
    SemiSimplexCategory.homEquiv (edgeHom h) (1 : Fin 2) = j := by
  rw [edgeHom, Equiv.apply_symm_apply]; rfl

theorem edgeHom_comp {m n : ℕ} {i j : Fin (m + 1)} (h : i < j) (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) :
    edgeHom h ≫ f = edgeHom ((SemiSimplexCategory.homEquiv f).strictMono h) := by
  refine semiSimplexHom_ext fun a => ?_
  rw [SemiSimplexCategory.homEquiv_comp]
  change SemiSimplexCategory.homEquiv f (SemiSimplexCategory.homEquiv (edgeHom h) a) = _
  fin_cases a
  · exact (congrArg _ (homEquiv_edgeHom_zero h)).trans (homEquiv_edgeHom_zero _).symm
  · exact (congrArg _ (homEquiv_edgeHom_one h)).trans (homEquiv_edgeHom_one _).symm

theorem vertex_map {m n : ℕ} (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (s : S.Simplex n) (i : Fin (m + 1)) :
    vertex (S.map f.op s : S.Simplex m) i = vertex s (SemiSimplexCategory.homEquiv f i) := by
  rw [map_op_eq_face, vertex_face]
  rfl

variable (S) in
/-- The **edges** of a trisp from the vertex `v` to the vertex `w`. -/
def Edge (v w : S.Simplex 0) : Type u := {e : S.Simplex 1 // vertex e 0 = v ∧ vertex e 1 = w}

/-- The edge of a simplex between its vertices with the numbers `i < j`. -/
def edge {n : ℕ} (s : S.Simplex n) {i j : Fin (n + 1)} (h : i < j) {v w : S.Simplex 0}
    (hv : vertex s i = v) (hw : vertex s j = w) : S.Edge v w :=
  ⟨S.map (edgeHom h).op s, by rw [vertex_map, homEquiv_edgeHom_zero, hv],
    by rw [vertex_map, homEquiv_edgeHom_one, hw]⟩

theorem edge_map {m n : ℕ} (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (s : S.Simplex n) {i j : Fin (m + 1)} (h : i < j)
    {v w : S.Simplex 0} (hv : vertex (S.map f.op s : S.Simplex m) i = v)
    (hw : vertex (S.map f.op s : S.Simplex m) j = w) :
    edge (S.map f.op s : S.Simplex m) h hv hw =
      edge s ((SemiSimplexCategory.homEquiv f).strictMono h) ((vertex_map f s i).symm.trans hv)
        ((vertex_map f s j).symm.trans hw) := by
  refine Subtype.ext ?_
  change S.map (edgeHom h).op (S.map f.op s) = _
  rw [← Functor.map_comp_apply, ← op_comp, edgeHom_comp]
  rfl

/-- The edge between the two vertices of an edge is the edge itself. -/
theorem edge_self {v w : S.Simplex 0} (e : S.Edge v w) :
    edge e.1 (i := 0) (j := 1) Fin.zero_lt_one e.2.1 e.2.2 = e := by
  refine Subtype.ext ?_
  have : edgeHom (n := 1) (i := 0) (j := 1) Fin.zero_lt_one = 𝟙 ⦋1⦌ₛ :=
    semiSimplexHom_ext fun i => by
      fin_cases i
      · exact homEquiv_edgeHom_zero _
      · exact homEquiv_edgeHom_one _
  change S.map (edgeHom _).op e.1 = e.1
  rw [this, op_id, Functor.map_id_apply]

/-- The image of an edge under a map of gluing data. -/
def Edge.map (φ : S ⟶ T) {v w : S.Simplex 0} (e : S.Edge v w) :
    T.Edge (φ.app _ v) (φ.app _ w) :=
  ⟨φ.app _ e.1, (app_face φ _ e.1).symm.trans (congrArg _ e.2.1),
    (app_face φ _ e.1).symm.trans (congrArg _ e.2.2)⟩

theorem edge_app (φ : S ⟶ T) {n : ℕ} (s : S.Simplex n) {i j : Fin (n + 1)} (h : i < j)
    {v w : S.Simplex 0} (hv : vertex s i = v) (hw : vertex s j = w) :
    (edge s h hv hw).map φ = edge (S := T) (φ.app _ s) h
      ((app_face φ _ s).symm.trans (congrArg _ hv))
      ((app_face φ _ s).symm.trans (congrArg _ hw)) := by
  refine Subtype.ext ?_
  exact NatTrans.naturality_apply φ (edgeHom h).op s

end GluingData

open GluingData

/-! ### Diagrams -/

/-- A **diagram over a trisp** with values in a category: an object for every vertex and a morphism
for every edge, such that the morphisms commute over every triangle. -/
structure TrispDiagram (S : GluingData.{u}) (C : Type v) [Category.{w} C] where
  /-- The object at a vertex. -/
  obj : S.Simplex 0 → C
  /-- The morphism of an edge. -/
  map : ∀ {v w : S.Simplex 0}, S.Edge v w → (obj v ⟶ obj w)
  /-- The morphisms commute over every triangle. -/
  map_comp : ∀ t : S.Simplex 2,
    map (edge t (i := 0) (j := 1) (by decide) rfl rfl) ≫
      map (edge t (i := 1) (j := 2) (by decide) rfl rfl) =
    map (edge t (i := 0) (j := 2) (by decide) rfl rfl)

namespace TrispDiagram

variable {S T : GluingData.{u}} {C : Type v} [Category.{w} C] {C' : Type v'} [Category.{w'} C']

section Along

variable (D : TrispDiagram S C)

theorem map_edge_comp {n : ℕ} (s : S.Simplex n) {i j k : Fin (n + 1)} (hij : i < j) (hjk : j < k)
    {u v w : S.Simplex 0} (hu : vertex s i = u) (hv : vertex s j = v) (hw : vertex s k = w) :
    D.map (edge s hij hu hv) ≫ D.map (edge s hjk hv hw) = D.map (edge s (hij.trans hjk) hu hw) := by
  subst hu hv hw
  -- the triangle on the vertices `i`, `j`, `k`
  let f : ⦋2⦌ₛ ⟶ ⦋n⦌ₛ := SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono ![i, j, k]
    (by intro a b hab
        have := hij.trans hjk
        fin_cases a <;> fin_cases b <;> simp_all))
  have h0 : SemiSimplexCategory.homEquiv f (0 : Fin 3) = i := by
    simp only [f, Equiv.apply_symm_apply]; rfl
  have h1 : SemiSimplexCategory.homEquiv f (1 : Fin 3) = j := by
    simp only [f, Equiv.apply_symm_apply]; rfl
  have h2 : SemiSimplexCategory.homEquiv f (2 : Fin 3) = k := by
    simp only [f, Equiv.apply_symm_apply]; rfl
  have key : ∀ {u v w : S.Simplex 0} (hu : vertex (S.map f.op s : S.Simplex 2) 0 = u)
      (hv : vertex (S.map f.op s : S.Simplex 2) 1 = v)
      (hw : vertex (S.map f.op s : S.Simplex 2) 2 = w),
      D.map (edge (S.map f.op s : S.Simplex 2) (i := 0) (j := 1) (by decide) hu hv) ≫
        D.map (edge (S.map f.op s : S.Simplex 2) (i := 1) (j := 2) (by decide) hv hw) =
      D.map (edge (S.map f.op s : S.Simplex 2) (i := 0) (j := 2) (by decide) hu hw) := by
    rintro _ _ _ rfl rfl rfl
    exact D.map_comp _
  have := key (u := vertex s i) (v := vertex s j) (w := vertex s k) (by rw [vertex_map, h0])
    (by rw [vertex_map, h1]) (by rw [vertex_map, h2])
  simp only [edge_map] at this
  convert this <;> exact Eq.symm ‹_›

/-- The morphism between two vertices of a simplex, with the numbers `i ≤ j`. It is the identity for
`i = j` and the morphism of the edge otherwise. The vertices are given up to equality. -/
def along {n : ℕ} (s : S.Simplex n) {i j : Fin (n + 1)} (h : i ≤ j) {v w : S.Simplex 0}
    (hv : vertex s i = v) (hw : vertex s j = w) : D.obj v ⟶ D.obj w :=
  if h' : i = j then eqToHom (congrArg D.obj (by rw [← hv, ← hw, h']))
  else D.map (edge s (lt_of_le_of_ne h h') hv hw)

theorem along_self {n : ℕ} (s : S.Simplex n) {i : Fin (n + 1)} (h : i ≤ i) {v : S.Simplex 0}
    (hv hw : vertex s i = v) : D.along s h hv hw = 𝟙 _ := by
  rw [along, dite_eq_left rfl, eqToHom_refl]

theorem along_of_lt {n : ℕ} (s : S.Simplex n) {i j : Fin (n + 1)} (h : i < j) {v w : S.Simplex 0}
    (hv : vertex s i = v) (hw : vertex s j = w) :
    D.along s h.le hv hw = D.map (edge s h hv hw) := by
  rw [along, dite_eq_right h.ne]

/-- **The morphisms commute over every simplex.** -/
theorem along_comp {n : ℕ} (s : S.Simplex n) {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k)
    {u v w : S.Simplex 0} (hu : vertex s i = u) (hv : vertex s j = v) (hw : vertex s k = w) :
    D.along s hij hu hv ≫ D.along s hjk hv hw = D.along s (hij.trans hjk) hu hw := by
  obtain rfl | hij := hij.eq_or_lt
  · subst hu hv
    rw [along_self, Category.id_comp]
  obtain rfl | hjk := hjk.eq_or_lt
  · subst hv hw
    rw [along_self, Category.comp_id]
  rw [along_of_lt _ _ hij, along_of_lt _ _ hjk, along_of_lt _ _ (hij.trans hjk), map_edge_comp]

/-- The morphism between two vertices of a face is the morphism in the simplex. -/
theorem along_map {m n : ℕ} (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (s : S.Simplex n) {i j : Fin (m + 1)} (h : i ≤ j)
    {v w : S.Simplex 0} (hv : vertex (S.map f.op s : S.Simplex m) i = v)
    (hw : vertex (S.map f.op s : S.Simplex m) j = w) :
    D.along (S.map f.op s : S.Simplex m) h hv hw =
      D.along s ((SemiSimplexCategory.homEquiv f).monotone h) ((vertex_map f s i).symm.trans hv)
        ((vertex_map f s j).symm.trans hw) := by
  obtain rfl | h := h.eq_or_lt
  · subst hv
    obtain rfl := hw
    rw [along_self, along_self]
  · rw [along_of_lt _ _ h, along_of_lt _ _ ((SemiSimplexCategory.homEquiv f).strictMono h),
      edge_map]

end Along

/-! ### Diagram maps -/

/-- A **diagram map**: morphisms at the vertices that commute with the morphisms of all edges. -/
@[ext]
structure Hom (D₁ D₂ : TrispDiagram S C) where
  /-- The morphism at a vertex. -/
  app : ∀ v : S.Simplex 0, D₁.obj v ⟶ D₂.obj v
  /-- The square of every edge commutes. -/
  naturality : ∀ {v w : S.Simplex 0} (e : S.Edge v w), D₁.map e ≫ app w = app v ≫ D₂.map e

/-- The diagrams over a trisp form a category. -/
instance : Category (TrispDiagram S C) where
  Hom := Hom
  id D := ⟨fun _ => 𝟙 _, fun _ => by rw [Category.comp_id, Category.id_comp]⟩
  comp F G := ⟨fun v => F.app v ≫ G.app v, fun e => by
    rw [← Category.assoc, F.naturality, Category.assoc, G.naturality, Category.assoc]⟩

@[ext]
theorem hom_ext {D₁ D₂ : TrispDiagram S C} {F G : D₁ ⟶ D₂} (h : ∀ v, F.app v = G.app v) :
    F = G := Hom.ext (funext h)

@[simp]
theorem id_app (D : TrispDiagram S C) (v : S.Simplex 0) : Hom.app (𝟙 D) v = 𝟙 (D.obj v) := rfl

@[simp]
theorem comp_app {D₁ D₂ D₃ : TrispDiagram S C} (F : D₁ ⟶ D₂) (G : D₂ ⟶ D₃) (v : S.Simplex 0) :
    (F ≫ G).app v = F.app v ≫ G.app v := rfl

theorem along_naturality {D₁ D₂ : TrispDiagram S C} (F : D₁ ⟶ D₂) {n : ℕ} (s : S.Simplex n)
    {i j : Fin (n + 1)} (h : i ≤ j) {v w : S.Simplex 0} (hv : vertex s i = v)
    (hw : vertex s j = w) : D₁.along s h hv hw ≫ F.app w = F.app v ≫ D₂.along s h hv hw := by
  obtain rfl | h := h.eq_or_lt
  · subst hv
    obtain rfl := hw
    rw [along_self, along_self, Category.id_comp, Category.comp_id]
  · rw [along_of_lt _ _ h, along_of_lt _ _ h, F.naturality]

/-- An isomorphism of diagrams from isomorphisms at the vertices. -/
def isoMk {D₁ D₂ : TrispDiagram S C} (e : ∀ v, D₁.obj v ≅ D₂.obj v)
    (h : ∀ {v w : S.Simplex 0} (a : S.Edge v w), D₁.map a ≫ (e w).hom = (e v).hom ≫ D₂.map a) :
    D₁ ≅ D₂ where
  hom := ⟨fun v => (e v).hom, h⟩
  inv := ⟨fun v => (e v).inv, fun a => by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  hom_inv_id := hom_ext fun v => (e v).hom_inv_id
  inv_hom_id := hom_ext fun v => (e v).inv_hom_id

variable (S) in
/-- **A functor turns diagrams in one category into diagrams in the other.** -/
def mapFunctor (F : C ⥤ C') : TrispDiagram S C ⥤ TrispDiagram S C' where
  obj D := ⟨fun v => F.obj (D.obj v), fun e => F.map (D.map e), fun t => by
    rw [← F.map_comp, D.map_comp]⟩
  map G := ⟨fun v => F.map (G.app v), fun e => by
    rw [← F.map_comp, ← F.map_comp, G.naturality]⟩
  map_id D := hom_ext fun _ => F.map_id _
  map_comp G H := hom_ext fun _ => F.map_comp _ _

/-- The pullback of diagrams along a map of gluing data. -/
def pullback (φ : S ⟶ T) (D : TrispDiagram T C) : TrispDiagram S C where
  obj v := D.obj (φ.app _ v)
  map e := D.map (e.map φ)
  map_comp t := by
    rw [edge_app, edge_app, edge_app]
    exact D.map_edge_comp _ _ _ _ _ _

variable (S) in
/-- The constant diagram. -/
def const (c : C) : TrispDiagram S C := ⟨fun _ => c, fun _ => 𝟙 c, fun _ => Category.comp_id _⟩

/-! ### The colimit of a diagram of spaces -/

section Colim

variable (D : TrispDiagram S TopCat.{u})

/-- The identifications `x ∼ D(v → w)(x)` along all edges. -/
inductive ColimRel : (Σ v, D.obj v) → (Σ v, D.obj v) → Prop where
  | mk {v w : S.Simplex 0} (e : S.Edge v w) (x : D.obj v) : ColimRel ⟨v, x⟩ ⟨w, D.map e x⟩

/-- **The colimit of a diagram of spaces**: the disjoint union of the spaces at the vertices, glued
along all maps. -/
def colim : TopCat.{u} := TopCat.of (Quot (ColimRel D))

/-- The canonical map of the space at a vertex to the colimit. -/
def colimι (v : S.Simplex 0) : D.obj v ⟶ colim D :=
  TopCat.ofHom ⟨fun x => Quot.mk _ ⟨v, x⟩, continuous_quot_mk.comp continuous_sigmaMk⟩

theorem isQuotientMap_colimι : IsQuotientMap fun p : Σ v, D.obj v => colimι D p.1 p.2 :=
  isQuotientMap_quot_mk

/-- Points are identified in the colimit exactly when they are equivalent under the equivalence
relation generated by `x ∼ D(v → w)(x)`. -/
theorem colimι_eq_iff {v w : S.Simplex 0} {x : D.obj v} {y : D.obj w} :
    colimι D v x = colimι D w y ↔ Relation.EqvGen (ColimRel D) ⟨v, x⟩ ⟨w, y⟩ := Quot.eq

theorem exists_colimι (z : colim D) : ∃ v x, colimι D v x = z := by
  obtain ⟨⟨v, x⟩, h⟩ := Quot.exists_rep z
  exact ⟨v, x, h⟩

theorem map_colimι_apply {v w : S.Simplex 0} (e : S.Edge v w) (x : D.obj v) :
    colimι D w (D.map e x) = colimι D v x := (Quot.sound (ColimRel.mk e x)).symm

@[reassoc (attr := simp)]
theorem map_colimι {v w : S.Simplex 0} (e : S.Edge v w) : D.map e ≫ colimι D w = colimι D v := by
  ext x
  exact map_colimι_apply D e x

theorem along_colimι {n : ℕ} (s : S.Simplex n) {i j : Fin (n + 1)} (h : i ≤ j)
    {v w : S.Simplex 0} (hv : vertex s i = v) (hw : vertex s j = w) :
    D.along s h hv hw ≫ colimι D w = colimι D v := by
  obtain rfl | h := h.eq_or_lt
  · subst hv
    obtain rfl := hw
    rw [along_self, Category.id_comp]
  · rw [along_of_lt _ _ h, map_colimι]

variable {D}

@[ext]
theorem colim_hom_ext {Z : TopCat.{u}} {f g : colim D ⟶ Z}
    (h : ∀ v, colimι D v ≫ f = colimι D v ≫ g) : f = g := by
  ext z
  obtain ⟨v, x, rfl⟩ := exists_colimι D z
  exact ConcreteCategory.congr_hom (h v) x

/-- **The universal property of the colimit**: continuous maps on the spaces at the vertices that
are compatible with all edges define a map on the colimit. -/
def colimDesc {Z : TopCat.{u}} (g : ∀ v, D.obj v ⟶ Z)
    (hg : ∀ {v w : S.Simplex 0} (e : S.Edge v w), D.map e ≫ g w = g v) : colim D ⟶ Z :=
  TopCat.ofHom ⟨Quot.lift (fun p => g p.1 p.2) (by
    rintro _ _ ⟨e, x⟩
    exact (ConcreteCategory.congr_hom (hg e) x).symm),
    continuous_quot_lift _ (continuous_sigma fun v => (g v).hom.continuous)⟩

@[simp]
theorem colimDesc_colimι {Z : TopCat.{u}} (g : ∀ v, D.obj v ⟶ Z)
    (hg : ∀ {v w : S.Simplex 0} (e : S.Edge v w), D.map e ≫ g w = g v) (v : S.Simplex 0)
    (x : D.obj v) : colimDesc g hg (colimι D v x) = g v x := rfl

@[reassoc (attr := simp)]
theorem colimι_desc {Z : TopCat.{u}} (g : ∀ v, D.obj v ⟶ Z)
    (hg : ∀ {v w : S.Simplex 0} (e : S.Edge v w), D.map e ≫ g w = g v) (v : S.Simplex 0) :
    colimι D v ≫ colimDesc g hg = g v := rfl

/-- The map of colimits given by a diagram map. -/
def colimMap {D₁ D₂ : TrispDiagram S TopCat.{u}} (F : D₁ ⟶ D₂) : colim D₁ ⟶ colim D₂ :=
  colimDesc (fun v => F.app v ≫ colimι _ v) fun e => by
    rw [← Category.assoc, F.naturality, Category.assoc, map_colimι]

@[simp]
theorem colimMap_colimι {D₁ D₂ : TrispDiagram S TopCat.{u}} (F : D₁ ⟶ D₂)
    (v : S.Simplex 0) (x : D₁.obj v) : colimMap F (colimι D₁ v x) = colimι D₂ v (F.app v x) := rfl

variable (S) in
/-- The colimit is a functor on diagrams. -/
@[simps]
def colimFunctor : TrispDiagram S TopCat.{u} ⥤ TopCat.{u} where
  obj := colim
  map := colimMap
  map_id _ := colim_hom_ext fun _ => rfl
  map_comp _ _ := colim_hom_ext fun _ => rfl

end Colim

end TrispDiagram

end TopComb
