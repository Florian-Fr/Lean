module

public import Mathlib.Logic.Relation
public import TopComb.Graph.LoopGraph
public import TopComb.Hom.ProductComplex

/-!
# The cells of a Hom complex

For relations `r` on `V` and `s` on `W`, the Hom complex `Hom(r, s)` is the complex of products of
simplices whose cells are the functions `η` from `V` to the nonempty finite subsets of `W` such that
`r a b` implies `η a × η b ⊆ s`; the faces of `η` are the `θ ≤ η` (pointwise inclusion). For
graphs `T` and `G` this is Lovász's complex `Hom(T, G)`, whose vertices are the graph homomorphisms
`T → G`.

* `homCells r s : ProductComplex V W`: the complex as a set of cells;
* `HomCell r s`: its poset of cells. The order complex of this poset is the barycentric
  subdivision of `Hom(r, s)`.

The relations are arbitrary. For simple graphs take `T.Adj` and `G.Adj`, for graphs with loops the
field `LoopGraph.Adj`; a directed graph is any relation. The realization is the space
`TopComb.HomComplex.HomSp r s` of families of probability vectors with completely joined supports,
which is defined with the same convention: the support of a point is a cell
(`TopComb.Hom.Support`).

## Main statements

* `vertices_homCells`: the vertices are the homomorphisms `r → s`; `HomCell.homEquiv` states this
  for the minimal elements of the poset; `HomCell.nonempty_iff`.
* `homCells_eq_morphismComplex`: if `r` has no loops, then `η` is a cell if and only if every choice
  of elements of the sets `η v` is a homomorphism, so `Hom(r, s)` is the complex of morphisms
  `Hom_M` for the set `M` of homomorphisms. For `r` with loops this is a different complex
  (`mem_homCells_iff_forall_section` has the additional condition;
  `homCells_loopRel_ne_morphismComplex` is an example).
* `HomCell.comap`, `HomCell.map`: the monotone maps `Hom(r', s) → Hom(r, s)` and
  `Hom(r, s) → Hom(r, s')` induced by homomorphisms `r → r'` and `s → s'`, with the functor laws and
  the exchange law; `HomCell.congr`: isomorphic relations have isomorphic complexes.
* `homCells_symmGen`: if `s` is symmetric, a directed relation `r` can be replaced by the underlying
  undirected one.
* `HomCell.loopRelIso`: the cells of `Hom(K₁°, s)` are the nonempty finite sets of vertices that are
  pairwise related, each also to itself.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Definition 9.23, pp. 140–141;
  Section 9.2.4, pp. 141–143; Section 18.2, pp. 311–313.
* E. Babson, D. N. Kozlov, *Complexes of graph homomorphisms*, Israel J. Math. 152 (2006).
-/

@[expose] public section

open Finset

namespace TopComb

open ProductComplex

variable {V V' V'' W W' W'' : Type*} {r : V → V → Prop} {r' : V' → V' → Prop}
  {r'' : V'' → V'' → Prop} {s : W → W → Prop} {s' : W' → W' → Prop} {s'' : W'' → W'' → Prop}

/-! ### The complex -/

/-- The Hom complex `Hom(r, s)` of two relations as a complex of products of simplices: the cells
are the functions `η` from `V` to the nonempty finite subsets of `W` such that every element of
`η a` is related to every element of `η b` whenever `r a b`. -/
def homCells (r : V → V → Prop) (s : W → W → Prop) : ProductComplex V W where
  carrier := {η | ∀ a b, r a b → ∀ u ∈ (η a).1, ∀ w ∈ (η b).1, s u w}
  lower' _ _ h hη a b hab u hu w hw := hη a b hab u (h a hu) w (h b hw)

theorem mem_homCells {η : V → NonemptyFinset W} :
    η ∈ homCells r s ↔ ∀ a b, r a b → ∀ u ∈ (η a).1, ∀ w ∈ (η b).1, s u w := Iff.rfl

/-- The poset of cells of the Hom complex `Hom(r, s)`, ordered by pointwise inclusion. -/
abbrev HomCell (r : V → V → Prop) (s : W → W → Prop) : Type _ := homCells r s

instance [Fintype V] [DecidableRel r] [DecidableRel s] :
    DecidablePred (· ∈ homCells r s) := fun η =>
  inferInstanceAs (Decidable (∀ a b, r a b → ∀ u ∈ (η a).1, ∀ w ∈ (η b).1, s u w))

/-- The Hom complex gets smaller if `r` gets larger, and larger if `s` gets larger. -/
theorem homCells_mono {r₁ r₂ : V → V → Prop} {s₁ s₂ : W → W → Prop} (hr : ∀ a b, r₂ a b → r₁ a b)
    (hs : ∀ u w, s₁ u w → s₂ u w) : homCells r₁ s₁ ≤ homCells r₂ s₂ :=
  fun _ hη a b hab u hu w hw => hs _ _ (hη a b (hr a b hab) u hu w hw)

/-- If no elements of `V` are related, all products of simplices are cells. -/
theorem homCells_of_forall_not (hr : ∀ a b, ¬ r a b) : homCells r s = ⊤ :=
  LowerSet.ext (Set.eq_univ_of_forall fun _ a b hab => (hr a b hab).elim)

/-- If all elements of `W` are related, all products of simplices are cells. -/
theorem homCells_of_forall (hs : ∀ u w, s u w) : homCells r s = ⊤ :=
  LowerSet.ext (Set.eq_univ_of_forall fun _ _ _ _ u _ w _ => hs u w)

/-- If `s` is symmetric, the Hom complex does not depend on the directions in `r`. -/
theorem homCells_symmGen [Std.Symm s] : homCells (Relation.SymmGen r) s = homCells r s := by
  refine le_antisymm (homCells_mono (fun _ _ h => Or.inl h) fun _ _ h => h) ?_
  rintro η hη a b (hab | hab) u hu w hw
  · exact hη a b hab u hu w hw
  · exact Std.Symm.symm _ _ (hη b a hab w hw u hu)

/-! ### Vertices and sections -/

/-- The vertices of `Hom(r, s)` are the homomorphisms `r → s`. -/
theorem vertices_homCells : (homCells r s).vertices = {φ | ∃ f : r →r s, ⇑f = φ} := by
  ext φ
  constructor
  · exact fun h => ⟨⟨φ, fun {a b} hab =>
      h a b hab _ (mem_singleton_self _) _ (mem_singleton_self _)⟩, rfl⟩
  · rintro ⟨f, rfl⟩ a b hab u hu w hw
    rw [NonemptyFinset.mem_single.1 hu, NonemptyFinset.mem_single.1 hw]
    exact f.map_rel hab

theorem vertexCell_mem_homCells {φ : V → W} :
    vertexCell φ ∈ homCells r s ↔ ∃ f : r →r s, ⇑f = φ := Set.ext_iff.1 vertices_homCells φ

/-- Every choice of elements in the factors of a cell of `Hom(r, s)` is a homomorphism. -/
theorem homCells_le_morphismComplex :
    homCells r s ≤ morphismComplex {φ | ∃ f : r →r s, ⇑f = φ} :=
  gc_vertices_morphismComplex.le_iff_le.1 vertices_homCells.le

/-- The cells of `Hom(r, s)` are the products of simplices all of whose sections are homomorphisms
and whose factors at the vertices with loops are completely joined to themselves. -/
theorem mem_homCells_iff_forall_section {η : V → NonemptyFinset W} :
    η ∈ homCells r s ↔ (∀ φ : V → W, (∀ v, φ v ∈ (η v).1) → ∃ f : r →r s, ⇑f = φ) ∧
      ∀ v, r v v → ∀ u ∈ (η v).1, ∀ w ∈ (η v).1, s u w := by
  refine ⟨fun h => ⟨homCells_le_morphismComplex h, fun v => h v v⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ a b hab u hu w hw
  rcases eq_or_ne a b with rfl | hne
  · exact h₂ a hab u hu w hw
  · obtain ⟨φ, hφ, rfl, rfl⟩ := exists_section₂ η hne hu hw
    obtain ⟨f, rfl⟩ := h₁ φ hφ
    exact f.map_rel hab

/-- If `r` has no loops, `Hom(r, s)` is the complex of morphisms for the set of homomorphisms
`r → s`. -/
theorem homCells_eq_morphismComplex [Std.Irrefl r] :
    homCells r s = morphismComplex {φ | ∃ f : r →r s, ⇑f = φ} := by
  refine le_antisymm homCells_le_morphismComplex fun η hη => ?_
  exact mem_homCells_iff_forall_section.2 ⟨hη, fun v hv => (Std.Irrefl.irrefl v hv).elim⟩

/-- For relations with loops the two complexes differ: for the loop graph `K₁°` and two disjoint
loops, `Hom` consists of two points, and the complex of morphisms is a segment. -/
theorem homCells_loopRel_ne_morphismComplex :
    homCells loopRel (Eq : Bool → Bool → Prop) ≠
      morphismComplex {φ | ∃ f : loopRel →r (Eq : Bool → Bool → Prop), ⇑f = φ} := by
  intro h
  have hη : (fun _ => ⟨{false, true}, by simp⟩ : Unit → NonemptyFinset Bool) ∈
      morphismComplex {φ | ∃ f : loopRel →r (Eq : Bool → Bool → Prop), ⇑f = φ} :=
    fun φ _ => ⟨⟨φ, fun _ => rfl⟩, rfl⟩
  rw [← h] at hη
  exact Bool.noConfusion (hη () () trivial false (by simp) true (by simp))

namespace HomCell

/-- The vertex of `Hom(r, s)` given by a homomorphism. -/
def ofHom (f : r →r s) : HomCell r s := ⟨vertexCell f, vertexCell_mem_homCells.2 ⟨f, rfl⟩⟩

@[simp] theorem coe_ofHom (f : r →r s) : (ofHom f).1 = vertexCell f := rfl

theorem ofHom_injective : Function.Injective (ofHom : (r →r s) → HomCell r s) :=
  fun _ _ h => DFunLike.coe_injective (vertexCell_injective (congrArg Subtype.val h))

/-- The vertices of a cell are the homomorphisms `f` with `f v ∈ η v` for all `v`. -/
theorem ofHom_le_iff {f : r →r s} {η : HomCell r s} : ofHom f ≤ η ↔ ∀ v, f v ∈ (η.1 v).1 :=
  vertexCell_le_iff

/-- Every cell has a vertex. -/
theorem exists_ofHom_le (η : HomCell r s) : ∃ f : r →r s, ofHom f ≤ η := by
  obtain ⟨φ, hφ⟩ := sections_nonempty η.1
  obtain ⟨f, rfl⟩ := homCells_le_morphismComplex η.2 hφ
  exact ⟨f, vertexCell_le_iff.2 hφ⟩

/-- The minimal cells of `Hom(r, s)` are the homomorphisms. -/
theorem isMin_iff {η : HomCell r s} : IsMin η ↔ ∃ f : r →r s, η = ofHom f := by
  rw [ProductComplex.isMin_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨f, rfl⟩ := vertexCell_mem_homCells.1 (hφ ▸ η.2 : vertexCell φ ∈ homCells r s)
    exact ⟨f, Subtype.ext hφ⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f, rfl⟩

variable (r s) in
/-- The homomorphisms `r → s` are the minimal elements of the poset of cells of `Hom(r, s)`. -/
noncomputable def homEquiv : (r →r s) ≃ {η : HomCell r s // IsMin η} :=
  Equiv.ofBijective (fun f => ⟨ofHom f, isMin_iff.2 ⟨f, rfl⟩⟩)
    ⟨fun _ _ h => ofHom_injective (congrArg Subtype.val h), fun ⟨_, hη⟩ =>
      (isMin_iff.1 hη).imp fun _ h => Subtype.ext h.symm⟩

/-- The Hom complex is nonempty if and only if there is a homomorphism. -/
theorem nonempty_iff : Nonempty (HomCell r s) ↔ Nonempty (r →r s) :=
  ⟨fun ⟨η⟩ => ⟨(exists_ofHom_le η).choose⟩, fun ⟨f⟩ => ⟨ofHom f⟩⟩

instance [Finite V] [Finite W] : Finite (HomCell r s) :=
  have : Fintype W := Fintype.ofFinite W
  Subtype.finite

/-- If `s` has no loops, the factors of a cell at two related vertices are disjoint. -/
theorem disjoint_of_rel [Std.Irrefl s] (η : HomCell r s) {a b : V} (h : r a b) :
    Disjoint (η.1 a).1 (η.1 b).1 :=
  Finset.disjoint_left.2 fun u hu hw => Std.Irrefl.irrefl u (η.2 a b h u hu u hw)

/-! ### Functoriality -/

/-- The map `Hom(r', s) → Hom(r, s)` induced by a homomorphism `f : r → r'`: the set at `v` is the
set at `f v` of the given cell. -/
def comap (f : r →r r') : HomCell r' s →o HomCell r s where
  toFun η := ⟨comapCell f W η.1, fun _ _ hab => η.2 _ _ (f.map_rel hab)⟩
  monotone' _ _ h := (comapCell f W).monotone h

@[simp] theorem comap_apply (f : r →r r') (η : HomCell r' s) (v : V) :
    (comap f η).1 v = η.1 (f v) := rfl

/-- The map `Hom(r, s) → Hom(r, s')` induced by a homomorphism `f : s → s'`: images under `f`. -/
def map [DecidableEq W'] (f : s →r s') : HomCell r s →o HomCell r s' where
  toFun η := ⟨mapCell V f η.1, fun a b hab u hu w hw => by
    obtain ⟨u', hu', rfl⟩ := mem_image.1 hu
    obtain ⟨w', hw', rfl⟩ := mem_image.1 hw
    exact f.map_rel (η.2 a b hab u' hu' w' hw')⟩
  monotone' _ _ h := (mapCell V f).monotone h

@[simp] theorem map_apply [DecidableEq W'] (f : s →r s') (η : HomCell r s) (v : V) :
    ((map f η).1 v).1 = (η.1 v).1.image f := rfl

@[simp] theorem comap_id : comap (s := s) (RelHom.id r) = OrderHom.id := rfl

theorem comap_comp (g : r' →r r'') (f : r →r r') :
    comap (s := s) (g.comp f) = (comap f).comp (comap g) := rfl

@[simp] theorem map_id [DecidableEq W] : map (r := r) (RelHom.id s) = OrderHom.id :=
  OrderHom.ext _ _ <| funext fun _ => Subtype.ext <| funext fun _ => Subtype.ext image_id

theorem map_comp [DecidableEq W'] [DecidableEq W''] (g : s' →r s'') (f : s →r s') :
    map (r := r) (g.comp f) = (map g).comp (map f) :=
  OrderHom.ext _ _ <| funext fun _ => Subtype.ext <| funext fun _ =>
    Subtype.ext (image_image (f := f) (g := g)).symm

/-- The maps induced in the two arguments commute. -/
theorem map_comap [DecidableEq W'] (g : s →r s') (f : r →r r') (η : HomCell r' s) :
    map g (comap f η) = comap f (map g η) := rfl

/-- On vertices, `comap f` is composition with `f`. -/
@[simp] theorem comap_ofHom (f : r →r r') (φ : r' →r s) : comap f (ofHom φ) = ofHom (φ.comp f) :=
  rfl

/-- On vertices, `map f` is composition with `f`. -/
@[simp] theorem map_ofHom [DecidableEq W'] (f : s →r s') (φ : r →r s) :
    map f (ofHom φ) = ofHom (f.comp φ) := Subtype.ext (mapCell_vertexCell f φ)

/-- Isomorphic relations have isomorphic Hom complexes. -/
def congr [DecidableEq W] [DecidableEq W'] (e : r ≃r r') (e' : s ≃r s') :
    HomCell r s ≃o HomCell r' s' :=
  OrderIso.ofHomInv
    ((map e'.toRelEmbedding.toRelHom).comp (comap e.symm.toRelEmbedding.toRelHom))
    ((map e'.symm.toRelEmbedding.toRelHom).comp (comap e.toRelEmbedding.toRelHom))
    (OrderHom.ext _ _ <| funext fun η => Subtype.ext <| funext fun v => Subtype.ext <| by
      ext w
      simp [mem_image])
    (OrderHom.ext _ _ <| funext fun η => Subtype.ext <| funext fun v => Subtype.ext <| by
      ext w
      simp [mem_image])

theorem congr_apply [DecidableEq W] [DecidableEq W'] (e : r ≃r r') (e' : s ≃r s') (η : HomCell r s)
    (v : V') : ((congr e e' η).1 v).1 = (η.1 (e.symm v)).1.image e' := rfl

/-- An injective homomorphism of the second argument embeds the poset of cells and preserves the
dimension of cells. -/
theorem dim_map [Fintype V] [DecidableEq W'] {f : s →r s'} (hf : Function.Injective f)
    (η : HomCell r s) : dim (map f η).1 = dim η.1 := dim_mapCell hf η.1

/-! ### The loop graph as first argument -/

/-- The cells of `Hom(K₁°, s)` are the nonempty finite sets of elements of `W` that are pairwise
related, each also to itself. -/
@[simps! apply_coe symm_apply_coe]
def loopRelIso (s : W → W → Prop) :
    HomCell loopRel s ≃o {A : NonemptyFinset W // ∀ u ∈ A.1, ∀ w ∈ A.1, s u w} where
  toFun η := ⟨η.1 (), η.2 () () trivial⟩
  invFun A := ⟨fun _ => A.1, fun _ _ _ => A.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h _ => h, fun h => h ()⟩

end HomCell

end TopComb
