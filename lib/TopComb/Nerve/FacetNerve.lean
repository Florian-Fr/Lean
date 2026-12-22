module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.DominatedVertex

public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity

/-!
# The double nerve as a full subcomplex

For a finite complex K let N(K) be the nerve of its maximal simplices. A vertex of
N²(K) is a maximal family of facets of K having a common vertex. Choose one such
vertex for each family. These representatives form a full copy of N²(K). Every
omitted vertex is dominated by a representative, so the omitted vertices can be
deleted in any order.

Barmak and Minian, *Strong homotopy types, nerves and collapses*, §3, Proposition 3.4.
-/

@[expose] public section

noncomputable section

open scoped Classical
open PreAbstractSimplicialComplex

namespace TopComb.FacetNerve

variable {α : Type*} (K : AbstractSimplicialComplex α)

/-- Facets are indexed without repetitions. -/
abbrev Facet := {s : Finset α // Maximal (fun t => t ∈ K) s}

instance finiteFacet [Finite α] : Finite (Facet K) := by
  let := Fintype.ofFinite α
  unfold Facet
  infer_instance

theorem extend_to_facet [Finite α] {s : Finset α} (hs : s ∈ K) :
    ∃ F : Facet K, s ⊆ F.val := by
  let := Fintype.ofFinite α
  obtain ⟨t, hst, ht⟩ := Finite.exists_le_maximal (p := fun t => t ∈ K) hs
  exact ⟨⟨t, ht⟩, hst⟩

/-- The nerve of the cover by all facets. -/
def nerve : AbstractSimplicialComplex (Facet K) where
  faces := {s | s.Nonempty ∧ ∃ v : α, ∀ F ∈ s, v ∈ F.val}
  isRelLowerSet_faces := by
    rintro s ⟨hs, v, hv⟩
    exact ⟨hs, fun _ h hne => ⟨hne, v, fun i hi => hv i (h hi)⟩⟩
  singleton_mem F := by
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces F.property.1).1
    exact ⟨Finset.singleton_nonempty _, v, by simpa using hv⟩

theorem mem_nerve {s : Finset (Facet K)} :
    s ∈ nerve K ↔ s.Nonempty ∧ ∃ v : α, ∀ F ∈ s, v ∈ F.val := Iff.rfl

/-- A common vertex of the maximal intersecting family F. -/
def rep (F : Facet (nerve K)) : α := ((mem_nerve K).mp F.property.1).2.choose

theorem mem_family_iff (F : Facet (nerve K)) (A : Facet K) :
    A ∈ F.val ↔ rep K F ∈ A.val := by
  have hp : ∀ B ∈ F.val, rep K F ∈ B.val := ((mem_nerve K).mp F.property.1).2.choose_spec
  refine ⟨hp A, fun ha => ?_⟩
  have hi : insert A F.val ∈ nerve K := by
    refine ⟨Finset.insert_nonempty _ _, rep K F, ?_⟩
    simpa only [Finset.forall_mem_insert] using And.intro ha hp
  exact F.property.2 hi (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)

theorem rep_injective : Function.Injective (rep K) := by
  intro A B h
  apply Subtype.ext
  ext F
  rw [mem_family_iff, mem_family_iff, h]

variable [Finite α]

/-- The facets containing a given vertex form a simplex of the nerve. -/
def incidence (v : α) : Finset (Facet K) :=
  (Set.toFinite {F : Facet K | v ∈ F.val}).toFinset

@[simp] theorem mem_incidence {v : α} {F : Facet K} :
    F ∈ incidence K v ↔ v ∈ F.val := by simp [incidence]

theorem incidence_mem (v : α) : incidence K v ∈ nerve K := by
  obtain ⟨F, hF⟩ := extend_to_facet K (s := {v}) (K.singleton_mem v)
  exact ⟨⟨F, (mem_incidence K).mpr (Finset.singleton_subset_iff.mp hF)⟩,
    v, fun _ h => (mem_incidence K).mp h⟩

/-- Choose a maximal intersecting family extending the facets through v. -/
def extend (v : α) : Facet (nerve K) :=
  (extend_to_facet (nerve K) (incidence_mem K v)).choose

theorem mem_extend {v : α} {A : Facet K} (ha : v ∈ A.val) :
    A ∈ (extend K v).val :=
  (extend_to_facet (nerve K) (incidence_mem K v)).choose_spec ((mem_incidence K).mpr ha)

theorem extend_rep (F : Facet (nerve K)) : extend K (rep K F) = F := by
  have h : F.val ⊆ (extend K (rep K F)).val :=
    fun A ha => mem_extend K ((mem_family_iff K F A).mp ha)
  exact Subtype.ext (Finset.Subset.antisymm (F.property.2 (extend K _).property.1 h) h)

/-- A face in the second nerve is exactly a set of representatives spanning a face. -/
theorem mem_double_iff (s : Finset (Facet (nerve K))) :
    s ∈ nerve (nerve K) ↔ s.image (rep K) ∈ K := by
  constructor
  · rintro ⟨hs, A, hA⟩
    refine (K.isRelLowerSet_faces A.property.1).2 ?_ (hs.image _)
    exact Finset.image_subset_iff.mpr fun F hF => (mem_family_iff K F A).mp (hA F hF)
  · intro h
    obtain ⟨A, hA⟩ := extend_to_facet K h
    exact ⟨Finset.image_nonempty.mp (K.isRelLowerSet_faces h).1, A, fun F hF =>
      (mem_family_iff K F A).mpr (hA (Finset.mem_image_of_mem _ hF))⟩

/-- The copy of the double nerve inside K. -/
def embedding : SimplicialMap (nerve (nerve K)).toPreAbstractSimplicialComplex
    K.toPreAbstractSimplicialComplex :=
  ⟨rep K, fun _ h => (mem_double_iff K _).mp h⟩

/-- A simplicial retraction, written in the coordinates of the double nerve. -/
def retraction : SimplicialMap K.toPreAbstractSimplicialComplex
    (nerve (nerve K)).toPreAbstractSimplicialComplex where
  toFun := extend K
  map_face' := by
    intro s hs
    obtain ⟨A, hA⟩ := extend_to_facet K hs
    exact ⟨(K.isRelLowerSet_faces hs).1.image _, A,
      Finset.forall_mem_image.mpr fun _ hx => mem_extend K (hA hx)⟩

theorem retraction_embedding : (retraction K).comp (embedding K) =
    SimplicialMap.id (nerve (nerve K)).toPreAbstractSimplicialComplex :=
  DFunLike.coe_injective (funext fun x => by
    rw [SimplicialMap.comp_apply, SimplicialMap.id_apply]
    exact extend_rep K x)

theorem embedding_retraction_contiguous :
    AreContiguous ((embedding K).comp (retraction K))
      (SimplicialMap.id K.toPreAbstractSimplicialComplex) := by
  intro s hs
  obtain ⟨A, hA⟩ := extend_to_facet K hs
  refine (K.isRelLowerSet_faces A.property.1).2 (Finset.union_subset ?_ ?_)
    ((K.isRelLowerSet_faces hs).1.image _).inl
  · refine Finset.image_subset_iff.mpr fun x hx => ?_
    rw [SimplicialMap.comp_apply]
    exact (mem_family_iff K (extend K x) A).mp (mem_extend K (hA hx))
  · simpa using hA

theorem sameStrongHomotopyType_double :
    SameStrongHomotopyType K.toPreAbstractSimplicialComplex
      (nerve (nerve K)).toPreAbstractSimplicialComplex :=
  ⟨retraction K, embedding K, .of_areContiguous (embedding_retraction_contiguous K),
    by rw [retraction_embedding]; exact .refl _⟩


/-- One strong collapse deletes a dominated vertex. -/
def Deletes (L M : PreAbstractSimplicialComplex α) : Prop :=
  ∃ v w : α, v ∈ L.vertices ∧ w ≠ v ∧
    (∀ s ∈ L, v ∈ s → insert w s ∈ L) ∧ M = L.deletion {v}

/-- A finite sequence of deletions of dominated vertices. -/
abbrev StrongCollapse := Relation.ReflTransGen (Deletes (α := α))

theorem collapsesTo_of_strongCollapse {L M : PreAbstractSimplicialComplex α}
    (h : StrongCollapse L M) : L.CollapsesTo M := by
  induction h with
  | refl => exact .refl _
  | tail _ step ih =>
    obtain ⟨v, w, -, hwv, hd, rfl⟩ := step
    let := Fintype.ofFinite α
    exact ih.trans (collapsesTo_deletion_vertex_of_dominated hwv (Set.toFinite _) hd)

/-- Restriction to the complement of S. -/
def away (S : Set α) : PreAbstractSimplicialComplex α where
  faces := {s | s ∈ K ∧ ∀ x ∈ s, x ∉ S}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hx⟩
    exact ⟨(K.isRelLowerSet_faces hs).1, fun _ h hn =>
      ⟨(K.isRelLowerSet_faces hs).2 h hn, fun x h' => hx x (h h')⟩⟩

omit [Finite α] in
theorem mem_away {S : Set α} {s : Finset α} :
    s ∈ away K S ↔ s ∈ K ∧ ∀ x ∈ s, x ∉ S := Iff.rfl

theorem deletes_away_insert {v : α} {S : Set α} (hv : v ∉ S)
    (hs : insert v S ⊆ (Set.range (rep K))ᶜ) :
    Deletes (away K S) (away K (insert v S)) := by
  let w := rep K (extend K v)
  have hw : w ∉ insert v S := fun h => hs h ⟨extend K v, rfl⟩
  refine ⟨v, w, (mem_away _).mpr ⟨K.singleton_mem v, by simpa using hv⟩,
    fun e => hw (Set.mem_insert_iff.mpr (.inl e)), ?_, ?_⟩
  · intro s h hvs
    obtain ⟨hk, ht⟩ := (mem_away _).mp h
    obtain ⟨A, hA⟩ := extend_to_facet K hk
    have ha : w ∈ A.val := (mem_family_iff K _ A).mp (mem_extend K (hA hvs))
    exact ⟨(K.isRelLowerSet_faces A.property.1).2 (Finset.insert_subset ha hA)
      (Finset.insert_nonempty _ _), (Finset.forall_mem_insert _ _ _).mpr
        ⟨fun h' => hw (Set.mem_insert_of_mem _ h'), ht⟩⟩
  · refine SetLike.ext fun s => ?_
    simp only [mem_away, mem_deletion, Finset.singleton_subset_iff, Set.mem_insert_iff]
    grind

theorem strongCollapse_away (S : Set α) (hs : S ⊆ (Set.range (rep K))ᶜ) :
    StrongCollapse K.toPreAbstractSimplicialComplex (away K S) := by
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty =>
    have h : away K ∅ = K.toPreAbstractSimplicialComplex :=
      SetLike.ext fun s => by simp [mem_away]
    rw [h]
  | @insert v S hv _ ih =>
    exact (ih (fun _ hx => hs (Set.mem_insert_of_mem v hx))).tail
      (deletes_away_insert K hv hs)

/-- The embedding identifies the double nerve with the full subcomplex
on the chosen representatives. -/
theorem map_rep_eq_away :
    (nerve (nerve K)).toPreAbstractSimplicialComplex.map (rep K) =
      away K (Set.range (rep K))ᶜ := by
  refine SetLike.ext fun s => ?_
  rw [mem_map_iff, mem_away]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(mem_double_iff K _).mp ht, Finset.forall_mem_image.mpr fun x _ h => h ⟨x, rfl⟩⟩
  · rintro ⟨h, hs⟩
    refine ⟨s.image (extend K), (retraction K).map_face h, ?_⟩
    rw [Finset.image_image]
    refine (Finset.image_congr (g := id) ?_).trans Finset.image_id
    intro x hx
    obtain ⟨A, rfl⟩ := Set.notMem_compl_iff.mp (hs x hx)
    exact congrArg (rep K) (extend_rep K A)

/-- Barmak–Minian, Proposition 3.4. -/
theorem strongCollapse_double :
    StrongCollapse K.toPreAbstractSimplicialComplex
      ((nerve (nerve K)).toPreAbstractSimplicialComplex.map (rep K)) := by
  rw [map_rep_eq_away]
  exact strongCollapse_away K _ (fun _ h => h)

theorem collapsesTo_double :
    K.toPreAbstractSimplicialComplex.CollapsesTo
      ((nerve (nerve K)).toPreAbstractSimplicialComplex.map (rep K)) :=
  collapsesTo_of_strongCollapse (strongCollapse_double K)

end TopComb.FacetNerve
