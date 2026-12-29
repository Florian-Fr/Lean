module

public import TopComb.Nerve.StrongCoreUnique
public import TopComb.Evasive.Nonevasive
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence

/-!
# Linear colorings of simplicial complexes

Y. Civan, E. Yalçın, *Linear colorings of simplicial complexes and collapsing*, arXiv:math/0604628.

A coloring `κ` of the vertices of a simplicial complex `K` is linear if
`|F_κ ∩ F'_κ| = |F ∩ F'|` for any two facets `F`, `F'`, where `F_κ` is the multiset of the colors
of the vertices in `F`. Equivalently, the sets of facets at two vertices of the same color are
comparable by inclusion. A representative subcomplex is a full subcomplex with one vertex of each
color, which lies in all facets that contain a vertex of its color.

* `TopComb.LinearColoring.isLinearColoring_iff_forall_ne`,
  `TopComb.LinearColoring.isLinearColoring_iff_subset_or`,
  `TopComb.LinearColoring.isLinearColoring_iff_isChain`: the equivalent forms of the definition.
* `TopComb.LinearColoring.lcReducesTo_iff_strongCollapse`: an LC-reduction, a sequence of
  representative subcomplexes, is a sequence of deletions of dominated vertices.
* `TopComb.LinearColoring.LCReducesTo.neReducesTo`,
  `TopComb.LinearColoring.LCReducesTo.collapsesTo`: LC-reductions are NE-reductions and collapses.
* `TopComb.LinearColoring.IsRepresentative.exists_strong_deformation_retraction`: a representative
  subcomplex is a strong deformation retract.
* `TopComb.LinearColoring.LCReducesTo.join`: joins with a finite complex preserve LC-reductions.

Complexes are sets of nonempty finite subsets of a type `α`, which may contain points that are not
vertices; no facet contains such a point.
-/

@[expose] public section

open scoped Classical
open PreAbstractSimplicialComplex AbstractSimplicialComplex TopComb.FacetNerve TopComb.Nerve

namespace TopComb.LinearColoring

variable {α β C : Type*} {K L M : PreAbstractSimplicialComplex α} {κ : α → C}

/-! ### Linear colorings -/

/-- The set of the facets of `K` that contain `v`. -/
def facetsAt (K : PreAbstractSimplicialComplex α) (v : α) : Set (Finset α) :=
  {F | Maximal (fun s => s ∈ K) F ∧ v ∈ F}

/-- **Linear colorings**: `|F_κ ∩ F'_κ| = |F ∩ F'|` for all facets `F` and `F'` of `K`, where the
multiset `F_κ` of the colors of the vertices of `F` contains each color `c` as often as `F` has
vertices of color `c`. -/
def IsLinearColoring (K : PreAbstractSimplicialComplex α) (κ : α → C) : Prop :=
  ∀ ⦃F F' : Finset α⦄, Maximal (fun s => s ∈ K) F → Maximal (fun s => s ∈ K) F' →
    (F.1.map κ ∩ F'.1.map κ).card = (F ∩ F').card

/-- For finite sets `F` and `F'` with colored points, `|F_κ ∩ F'_κ| = |F ∩ F'|` if and only if no
point of `F ∖ F'` has the color of a point of `F' ∖ F`. -/
theorem card_map_inter_eq_iff {F F' : Finset α} :
    (F.1.map κ ∩ F'.1.map κ).card = (F ∩ F').card ↔ ∀ v ∈ F \ F', ∀ w ∈ F' \ F, κ v ≠ κ w := by
  have h (A B : Finset α) : A.1.map κ = (A ∩ B).1.map κ + (A \ B).1.map κ := by
    rw [← Multiset.map_add, ← Finset.disjUnion_val _ _ (Finset.disjoint_sdiff_inter A B).symm,
      Finset.disjUnion_eq_union, Finset.union_comm, Finset.sdiff_union_inter]
  rw [h F F', h F' F, Finset.inter_comm F' F, ← Multiset.add_inter_distrib, Multiset.card_add,
    Multiset.card_map, Finset.card_val, Nat.add_eq_left, Multiset.card_eq_zero,
    ← Multiset.bot_eq_zero, ← Multiset.inf_eq_inter, ← disjoint_iff, Multiset.disjoint_map_map]
  rfl

/-- Proposition 2.7 of arXiv:math/0604628: a coloring is linear if and only if for all facets `F`
and `F'` no vertex in `F ∖ F'` has the color of a vertex in `F' ∖ F`. -/
theorem isLinearColoring_iff_forall_ne : IsLinearColoring K κ ↔
    ∀ F F', Maximal (fun s => s ∈ K) F → Maximal (fun s => s ∈ K) F' →
      ∀ v ∈ F \ F', ∀ w ∈ F' \ F, κ v ≠ κ w :=
  forall₄_congr fun _ _ _ _ => card_map_inter_eq_iff

/-- A coloring is linear if and only if the sets of the facets at two points of the same color are
comparable by inclusion. -/
theorem isLinearColoring_iff_subset_or : IsLinearColoring K κ ↔
    ∀ u v, κ u = κ v → facetsAt K u ⊆ facetsAt K v ∨ facetsAt K v ⊆ facetsAt K u := by
  rw [isLinearColoring_iff_forall_ne]
  constructor
  · intro h u v huv
    by_contra! hc
    obtain ⟨⟨F, hF, hF'⟩, ⟨G, hG, hG'⟩⟩ := hc.imp Set.not_subset.1 Set.not_subset.1
    exact h F G hF.1 hG.1 u (Finset.mem_sdiff.2 ⟨hF.2, fun e => hG' ⟨hG.1, e⟩⟩) v
      (Finset.mem_sdiff.2 ⟨hG.2, fun e => hF' ⟨hF.1, e⟩⟩) huv
  · intro h F G hF hG u hu v hv huv
    rw [Finset.mem_sdiff] at hu hv
    rcases h u v huv with h | h
    · exact hv.2 (h ⟨hF, hu.1⟩).2
    · exact hu.2 (h ⟨hG, hv.1⟩).2

/-- Proposition 2.8 of arXiv:math/0604628: a coloring is linear if and only if for every color `i`
the set of the `facetsAt K v` for the points `v` of color `i` is linearly ordered by inclusion. -/
theorem isLinearColoring_iff_isChain : IsLinearColoring K κ ↔
    ∀ i, IsChain (· ⊆ ·) (facetsAt K '' {v | κ v = i}) := by
  rw [isLinearColoring_iff_subset_or]
  constructor
  · rintro h i _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ -
    exact h u v (hu.trans hv.symm)
  · intro h u v huv
    exact (h (κ v)).total ⟨u, huv, rfl⟩ ⟨v, rfl, rfl⟩

/-- A coloring with different colors for all points is linear. -/
theorem isLinearColoring_of_injective (h : Function.Injective κ) : IsLinearColoring K κ :=
  isLinearColoring_iff_subset_or.2 fun _ _ e => .inl (h e ▸ subset_rfl)

/-- The sets of the facets at the points of color `i` have a least and a greatest element. -/
private theorem exists_extreme (hK : K.IsFinite) (h : IsLinearColoring K κ) {i : C}
    (hi : ∃ v ∈ K.vertices, κ v = i) :
    (∃ v ∈ K.vertices, κ v = i ∧ ∀ u ∈ K.vertices, κ u = i → facetsAt K v ⊆ facetsAt K u) ∧
      ∃ v ∈ K.vertices, κ v = i ∧ ∀ u ∈ K.vertices, κ u = i → facetsAt K u ⊆ facetsAt K v := by
  have hfin : {v | v ∈ K.vertices ∧ κ v = i}.Finite := hK.subset fun _ hv => hv.1
  rw [isLinearColoring_iff_subset_or] at h
  constructor
  · obtain ⟨v, hv, hmin⟩ := hfin.exists_minimalFor (facetsAt K) _ hi
    exact ⟨v, hv.1, hv.2, fun u hu e => (h v u (hv.2.trans e.symm)).elim id (hmin ⟨hu, e⟩)⟩
  · obtain ⟨v, hv, hmax⟩ := hfin.exists_maximalFor (facetsAt K) _ hi
    exact ⟨v, hv.1, hv.2, fun u hu e => (h u v (e.trans hv.2.symm)).elim id (hmax ⟨hu, e⟩)⟩

/-- Proposition 2.9 of arXiv:math/0604628, first part: for a linear coloring of a finite complex,
the vertices of color `i` lie in a common facet. -/
theorem IsLinearColoring.exists_facet (hK : K.IsFinite) (h : IsLinearColoring K κ) {i : C}
    (hi : ∃ v ∈ K.vertices, κ v = i) :
    ∃ F, Maximal (fun s => s ∈ K) F ∧ ∀ v ∈ K.vertices, κ v = i → v ∈ F := by
  obtain ⟨v, hv, -, hmin⟩ := (exists_extreme hK h hi).1
  obtain ⟨F, hvF, hF⟩ := (isFinite_iff_faces_finite.1 hK).exists_le_maximal hv
  exact ⟨F, hF, fun u hu e => (hmin u hu e ⟨hF, hvF (Finset.mem_singleton_self v)⟩).2⟩

/-- Proposition 2.9 of arXiv:math/0604628, second part: for a linear coloring of a finite complex,
some vertex of color `i` lies in all facets that contain a vertex of color `i`. -/
theorem IsLinearColoring.exists_vertex (hK : K.IsFinite) (h : IsLinearColoring K κ) {i : C}
    (hi : ∃ v ∈ K.vertices, κ v = i) : ∃ v ∈ K.vertices, κ v = i ∧
      ∀ F, Maximal (fun s => s ∈ K) F → (∃ u ∈ F, κ u = i) → v ∈ F := by
  obtain ⟨v, hv, e, hmax⟩ := (exists_extreme hK h hi).2
  exact ⟨v, hv, e, fun F hF ⟨u, hu, e'⟩ =>
    (hmax u (mem_vertices_of_mem hF.1 hu) e' ⟨hF, hu⟩).2⟩

/-! ### Representative subcomplexes and LC-reductions -/

/-- **Representative subcomplexes** (Definition 4.1 of arXiv:math/0604628, with the condition that
the subcomplex is full): `L` is a full subcomplex of `K` with exactly one vertex of each color, and
this vertex lies in all facets of `K` that contain a vertex of its color. -/
structure IsRepresentative (K : PreAbstractSimplicialComplex α) (κ : α → C)
    (L : PreAbstractSimplicialComplex α) : Prop where
  /-- `L` is a subcomplex. -/
  le : L ≤ K
  /-- `L` is full: it contains all faces of `K` with vertices in `L`. -/
  mem_of_subset : ∀ s ∈ K, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L
  /-- `L` has exactly one vertex of each color. -/
  existsUnique : ∀ i, ∃! v, v ∈ L.vertices ∧ κ v = i
  /-- The vertices of `L` lie in the facets at the vertices of the same color. -/
  subset : ∀ u ∈ K.vertices, ∀ v ∈ L.vertices, κ u = κ v → facetsAt K u ⊆ facetsAt K v

/-- One step of an LC-reduction: `L` is a representative subcomplex for a linear coloring of `K`
with `k` colors. By `IsRepresentative.existsUnique` every color is the color of a vertex. -/
def LCStep (K L : PreAbstractSimplicialComplex α) : Prop :=
  ∃ (k : ℕ) (κ : α → Fin k), IsLinearColoring K κ ∧ IsRepresentative K κ L

/-- **LC-reduction** (Definition 5.1 of arXiv:math/0604628): `L` is the last complex of a finite
sequence that begins with `K`, in which every complex is a representative subcomplex of the
preceding one for some linear coloring. -/
def LCReducesTo (K L : PreAbstractSimplicialComplex α) : Prop := Relation.ReflTransGen LCStep K L

/-- A linear coloring of a finite complex for which every color is the color of a vertex has a
representative subcomplex. -/
theorem IsLinearColoring.exists_isRepresentative (hK : K.IsFinite) (h : IsLinearColoring K κ)
    (hκ : ∀ i, ∃ v ∈ K.vertices, κ v = i) : ∃ L, IsRepresentative K κ L := by
  choose r hr e hr' using fun i => (exists_extreme hK h (hκ i)).2
  have hmem (v : α) : v ∈ (fullSub K (Set.range r)).vertices ↔ v ∈ Set.range r := by
    rw [mem_vertices, mem_fullSub, Finset.coe_singleton, Set.singleton_subset_iff]
    exact ⟨And.right, fun ⟨i, hi⟩ => ⟨hi ▸ hr i, i, hi⟩⟩
  refine ⟨fullSub K (Set.range r), fullSub_le _ _, fun s hs h => ⟨hs, fun v hv =>
    (hmem v).1 (h v hv)⟩, fun i => ⟨r i, ⟨(hmem _).2 ⟨i, rfl⟩, e i⟩, ?_⟩, ?_⟩
  · rintro v ⟨hv, hi⟩
    obtain ⟨j, rfl⟩ := (hmem v).1 hv
    rw [← hi, e j]
  · intro u hu v hv huv
    obtain ⟨j, rfl⟩ := (hmem v).1 hv
    exact hr' j u hu (huv.trans (e j))

/-- The number of vertices of a representative subcomplex is the number of colors. -/
theorem IsRepresentative.ncard_vertices {k : ℕ} {κ : α → Fin k} (h : IsRepresentative K κ L) :
    L.vertices.ncard = k := by
  have hinj : Set.InjOn κ L.vertices := fun u hu v hv e =>
    (h.existsUnique (κ v)).unique ⟨hu, e⟩ ⟨hv, rfl⟩
  have hsurj : κ '' L.vertices = Set.univ :=
    Set.eq_univ_of_forall fun i => (h.existsUnique i).exists
  rw [← hinj.ncard_image, hsurj, Set.ncard_univ, Nat.card_fin]

/-- A representative subcomplex of a finite complex is reached by deletions of dominated vertices:
the vertices outside the subcomplex are deleted one after the other. -/
theorem IsRepresentative.strongCollapse (hK : K.IsFinite) (h : IsRepresentative K κ L) :
    StrongCollapse K L := by
  have key (T : Finset α) : ∀ S : Set α, L.vertices ⊆ S → (∀ v ∈ S \ L.vertices, v ∈ T) →
      StrongCollapse (fullSub K S) L := by
    induction T using Finset.induction_on with
    | empty =>
      intro S hS hT
      suffices fullSub K S = L from this ▸ .refl
      refine le_antisymm (fun s hs => h.mem_of_subset s hs.1 fun v hv => ?_) fun s hs =>
        ⟨h.le hs, fun v hv => hS (mem_vertices_of_mem hs hv)⟩
      by_contra hv'
      exact Finset.notMem_empty v (hT v ⟨hs.2 hv, hv'⟩)
    | insert v T _ ih =>
      intro S hS hT
      have hS' (hv : v ∉ L.vertices) := ih (S \ {v})
        (fun x hx => ⟨hS hx, fun e => hv ((show x = v from e) ▸ hx)⟩) fun x hx =>
        (Finset.mem_insert.1 (hT x ⟨hx.1.1, hx.2⟩)).resolve_left hx.1.2
      by_cases hv : v ∈ S \ L.vertices
      · by_cases hvK : v ∈ K.vertices
        · obtain ⟨w, ⟨hw, e⟩, -⟩ := h.existsUnique (κ v)
          refine .head ⟨v, w, ⟨hvK, by simpa using hv.1⟩, fun e => hv.2 (e ▸ hw),
            fun s hs hvs => ⟨(dominates_iff_forall_facet hK).2 (fun F hF hvF =>
              (h.subset v hvK w hw e.symm ⟨hF, hvF⟩).2) s hs.1 hvs, ?_⟩, rfl⟩ ?_
          · rw [Finset.coe_insert]
            exact Set.insert_subset (hS hw) hs.2
          · rw [deletion_fullSub]
            exact hS' hv.2
        · suffices fullSub K S = fullSub K (S \ {v}) from this ▸ hS' hv.2
          refine le_antisymm (fun s hs => ⟨hs.1, fun x hx => ⟨hs.2 hx, fun e => hvK ?_⟩⟩)
            (fullSub_mono K Set.sdiff_subset)
          exact (show x = v from e) ▸ mem_vertices_of_mem hs.1 hx
      · exact ih S hS fun x hx => (Finset.mem_insert.1 (hT x hx)).resolve_left fun e => hv (e ▸ hx)
  have hS := key hK.toFinset K.vertices (vertices_mono h.le) fun v hv => hK.mem_toFinset.2 hv.1
  rwa [show fullSub K K.vertices = K from le_antisymm (fullSub_le _ _) fun s hs =>
    ⟨hs, fun v hv => mem_vertices_of_mem hs hv⟩] at hS

/-- The deletion of a dominated vertex `v` of a finite complex is a step of an LC-reduction: `v`
gets the color of a vertex that dominates it, and the other vertices have different colors. -/
theorem lcStep_of_deletes (hK : K.IsFinite) (h : Deletes K L) : LCStep K L := by
  obtain ⟨v, w, hv, hwv, hd, rfl⟩ := h
  have hw : w ∈ K.vertices := mem_vertices_of_mem (hd _ hv (Finset.mem_singleton_self v))
    (Finset.mem_insert_self _ _)
  have hdv := (dominates_iff_forall_facet hK).1 hd
  have : Finite ↥(K.vertices \ {v}) := hK.subset Set.sdiff_subset
  let e := Finite.equivFin ↥(K.vertices \ {v})
  let κ : α → Fin _ := fun x => if hx : x ∈ K.vertices \ {v} then e ⟨x, hx⟩ else e ⟨w, hw, hwv⟩
  have hκ (x : α) (hx : x ∈ K.vertices \ {v}) : κ x = e ⟨x, hx⟩ := dite_eq_left hx
  have hvw : κ v = κ w := (dite_eq_right fun h => h.2 rfl).trans (hκ w ⟨hw, hwv⟩).symm
  have hinj {x y : α} (hx : x ∈ K.vertices \ {v}) (hy : y ∈ K.vertices \ {v}) (h : κ x = κ y) :
      x = y := by
    rw [hκ x hx, hκ y hy] at h
    exact congrArg Subtype.val (e.injective h)
  have hvert (x : α) : x ∈ (K.deletion {v}).vertices ↔ x ∈ K.vertices \ {v} := by
    rw [mem_vertices, mem_deletion, Finset.singleton_subset_iff, Finset.mem_singleton]
    exact and_congr_right' (not_congr eq_comm)
  have hsub {x y : α} (hy : y ∈ K.vertices \ {v}) (h : κ x = κ y) :
      facetsAt K x ⊆ facetsAt K y := by
    rintro F ⟨hF, hxF⟩
    by_cases hxv : x = v
    · obtain rfl := hinj ⟨hw, hwv⟩ hy (hvw.symm.trans (hxv ▸ h))
      exact ⟨hF, hdv F hF (hxv ▸ hxF)⟩
    · exact hinj ⟨mem_vertices_of_mem hF.1 hxF, hxv⟩ hy h ▸ ⟨hF, hxF⟩
  refine ⟨_, κ, isLinearColoring_iff_subset_or.2 fun x y h => ?_, deletion_le, fun s hs h => ?_,
    fun i => ?_, fun x _ y hy h => hsub ((hvert y).1 hy) h⟩
  · by_cases hy : y ∈ K.vertices \ {v}
    · exact .inl (hsub hy h)
    · by_cases hx : x ∈ K.vertices \ {v}
      · exact .inr (hsub hx h.symm)
      · by_cases hx' : x ∈ K.vertices
        · obtain rfl : x = v := by_contra fun e => hx ⟨hx', e⟩
          by_cases hy' : y ∈ K.vertices
          · obtain rfl : y = x := by_contra fun e => hy ⟨hy', e⟩
            exact .inl subset_rfl
          · exact .inr fun F hF => (hy' (mem_vertices_of_mem hF.1.1 hF.2)).elim
        · exact .inl fun F hF => (hx' (mem_vertices_of_mem hF.1.1 hF.2)).elim
  · refine mem_deletion.2 ⟨hs, fun hvs => ((hvert v).1 (h v ?_)).2 rfl⟩
    exact Finset.singleton_subset_iff.1 hvs
  · obtain ⟨⟨x, hx⟩, rfl⟩ := e.surjective i
    exact ⟨x, ⟨(hvert x).2 hx, hκ x hx⟩, fun y hy =>
      hinj ((hvert y).1 hy.1) hx (hy.2.trans (hκ x hx).symm)⟩

/-- **LC-reductions are sequences of deletions of dominated vertices.** This contains
Proposition 5.3 of arXiv:math/0604628, by which every LC-reduction is a sequence of LC-reductions
that remove one vertex. -/
theorem lcReducesTo_iff_strongCollapse (hK : K.IsFinite) :
    LCReducesTo K L ↔ StrongCollapse K L := by
  constructor <;> intro h
  · induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head h _ ih =>
      obtain ⟨k, κ, -, h⟩ := h
      exact (h.strongCollapse hK).trans (ih (hK.subset (vertices_mono h.le)))
  · induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head h _ ih =>
      refine .head (lcStep_of_deletes hK h) (ih ?_)
      obtain ⟨v, w, -, -, -, rfl⟩ := h
      exact hK.subset (vertices_mono deletion_le)

/-! ### NE-reductions, collapses and strong deformation retractions -/

/-- Deletions of dominated vertices of a finite complex are NE-reductions, since the link of a
dominated vertex is a cone. -/
theorem neReducesTo_of_strongCollapse (hK : K.IsFinite) (h : StrongCollapse K L) :
    NEReducesTo K L := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl _
  | head h _ ih =>
    obtain ⟨v, w, hv, hwv, hd, rfl⟩ := h
    refine (NEReducesTo.deletion (.of_isCone (isCone_link_of_dominated hwv hv hd) ?_)).trans
      (ih (hK.subset (vertices_mono deletion_le)))
    exact (isFinite_iff_faces_finite.1 hK).subset fun s hs => link_le hs

/-- **LC-reduction implies NE-reduction** for finite complexes: Theorem 1.2 of
arXiv:math/0604628. -/
theorem LCReducesTo.neReducesTo (hK : K.IsFinite) (h : LCReducesTo K L) : NEReducesTo K L :=
  neReducesTo_of_strongCollapse hK ((lcReducesTo_iff_strongCollapse hK).1 h)

/-- **LC-reduction implies collapsing** for finite complexes: Theorem 1.2 of
arXiv:math/0604628. -/
theorem LCReducesTo.collapsesTo (hK : K.IsFinite) (h : LCReducesTo K L) : CollapsesTo K L :=
  (h.neReducesTo hK).collapsesTo

/-- **A representative subcomplex is a strong deformation retract**: Theorem 1.1 of
arXiv:math/0604628, there without the condition that the representative subcomplex is full. The
polyhedra `X` of `K` and `Y` of `L` are subspaces of the realization of any complex `A` that
contains `K`, for example of `K` itself. There is a retraction `r : X → Y` such that the
composition with the inclusion `i : Y → X` is homotopic to the identity relative to `Y`. -/
theorem IsRepresentative.exists_strong_deformation_retraction (hK : K.IsFinite)
    (h : IsRepresentative K κ L) {A : AbstractSimplicialComplex α}
    (hA : K ≤ A.toPreAbstractSimplicialComplex) :
    let X : Set (Realization A) := {x | x.1.support ∈ K}
    let Y : Set (Realization A) := {x | x.1.support ∈ L}
    let i : C(Y, X) := ContinuousMap.inclusion fun _ hx => h.le hx
    ∃ r : C(X, Y), Function.LeftInverse r i ∧
      (ContinuousMap.id X).HomotopicRel (i.comp r) (Set.range i) :=
  (neReducesTo_of_strongCollapse hK
    (h.strongCollapse hK)).collapsesTo.exists_strong_deformation_retraction hA

/-- A finite complex with a linear coloring with `k` colors, each of which is the color of a vertex,
has a subcomplex with `k` vertices that is a strong deformation retract, and to which it
NE-reduces and collapses: the statement in the abstract of arXiv:math/0604628. -/
theorem IsLinearColoring.exists_subcomplex (hK : K.IsFinite) {k : ℕ} {κ : α → Fin k}
    (h : IsLinearColoring K κ) (hκ : ∀ i, ∃ v ∈ K.vertices, κ v = i)
    {A : AbstractSimplicialComplex α} (hA : K ≤ A.toPreAbstractSimplicialComplex) :
    ∃ (L : PreAbstractSimplicialComplex α) (hL : L ≤ K), L.vertices.ncard = k ∧
      NEReducesTo K L ∧ CollapsesTo K L ∧
      let X : Set (Realization A) := {x | x.1.support ∈ K}
      let Y : Set (Realization A) := {x | x.1.support ∈ L}
      let i : C(Y, X) := ContinuousMap.inclusion fun _ hx => hL hx
      ∃ r : C(X, Y), Function.LeftInverse r i ∧
        (ContinuousMap.id X).HomotopicRel (i.comp r) (Set.range i) := by
  obtain ⟨L, hL⟩ := h.exists_isRepresentative hK hκ
  have hr : LCReducesTo K L := .single ⟨k, κ, h, hL⟩
  exact ⟨L, hL.le, hL.ncard_vertices, hr.neReducesTo hK, hr.collapsesTo hK,
    hL.exists_strong_deformation_retraction hK hA⟩

/-! ### Joins -/

/-- The deletion of a dominated vertex of `K` gives the deletion of a dominated vertex of a join
`K * M`. -/
theorem deletes_join {M : PreAbstractSimplicialComplex β} (h : Deletes K L) :
    Deletes (K.join M) (L.join M) := by
  obtain ⟨v, w, hv, hwv, hd, rfl⟩ := h
  refine ⟨.inl v, .inl w, map_inl_mem_join hv, fun e => hwv (Sum.inl_injective e),
    fun s hs hvs => ?_, deletion_join_inl.symm⟩
  obtain ⟨-, h₁, h₂⟩ := PreAbstractSimplicialComplex.mem_join_iff.1 hs
  have hvs' := Finset.mem_toLeft.2 hvs
  refine PreAbstractSimplicialComplex.mem_join_iff.2 ⟨⟨.inl w, by simp⟩, .inr ?_, ?_⟩
  · rw [show Finset.toLeft _ = insert w s.toLeft by ext; simp]
    exact hd _ (h₁.resolve_left (Finset.ne_empty_of_mem hvs')) hvs'
  · rwa [show Finset.toRight _ = s.toRight by ext; simp]

/-- **Joins with a finite complex preserve LC-reductions**: Proposition 5.9 of
arXiv:math/0604628. -/
theorem LCReducesTo.join {M : PreAbstractSimplicialComplex β} (hK : K.IsFinite) (hM : M.IsFinite)
    (h : LCReducesTo K L) : LCReducesTo (K.join M) (L.join M) := by
  rw [lcReducesTo_iff_strongCollapse hK] at h
  rw [lcReducesTo_iff_strongCollapse (isFinite_iff_faces_finite.2 (finite_faces_join
    (isFinite_iff_faces_finite.1 hK) (isFinite_iff_faces_finite.1 hM)))]
  exact h.lift (·.join M) fun _ _ => deletes_join

end TopComb.LinearColoring
