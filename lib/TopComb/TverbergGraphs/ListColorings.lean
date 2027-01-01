module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import TopComb.HomologicalConnectivity.Basic
public import TopComb.TverbergCounts.DifferenceComplexes

/-!
# Complexes of partial proper list colorings

Let `F` be a graph on `Y` and let `L_w`, `w ∈ Y`, be finite lists of colors. The faces of the
complex of partial proper list colorings are the nonempty finite sets `σ` of pairs `⟨w, c⟩` with `c
∈ L_w` such that every `w` has at most one color and adjacent vertices have different colors
(Section 3 of arXiv:2611.41670). A vertex with an empty list does not occur in the complex, so the
deletion of a vertex of `F` is described by an empty list.

* `TopComb.TverbergGraphs.listColoringComplex`: the complex;
* `TopComb.TverbergGraphs.mem_listColoringComplex_erase`: the deletion of the vertex `⟨w, c⟩` is the
  complex in which `w` loses the color `c`;
* `TopComb.TverbergGraphs.link_listColoringComplex`: the link of `⟨w, c⟩` is the complex in which
  `w` has the empty list and the neighbors of `w` lose the color `c`;
* `TopComb.TverbergGraphs.fullSub_listColoringComplex`,
  `TopComb.TverbergGraphs.fullSub_coloringComplex`: the subcomplex induced on a set `U` of vertices
  is the complex for the lists `L_w ∩ U_w`;
* `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_iff_of_embedding`: a change of the
  vertices and of the colors;
* `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_disjoint` and
  `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_split`: the complex of a disjoint
  union of graphs is a join;
* `TopComb.TverbergGraphs.isAcyclicBelow_of_erase_of_link` and
  `TopComb.TverbergGraphs.isAcyclicBelow_erase`: the statements (D1) and (D2) of Section 3 of
  arXiv:2611.41670 for these complexes.
-/

@[expose] public section

noncomputable section

open Finset TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex
  TopComb.Nerve

namespace TopComb.TverbergGraphs

variable {Y κ : Type*} {F : SimpleGraph Y} {L L' : Y → Finset κ}

/-- The complex of **partial proper list colorings** of the graph `F` with the lists `L_w`, `w ∈ Y`:
the nonempty finite sets of pairs `⟨w, c⟩` with `c ∈ L_w` that contain at most one pair for every
`w` and no pairs `⟨x, c⟩`, `⟨y, c⟩` with the same color for an edge `xy` of `F`. -/
def listColoringComplex (F : SimpleGraph Y) (L : Y → Finset κ) :
    PreAbstractSimplicialComplex (Σ _ : Y, κ) where
  faces := {σ | σ.Nonempty ∧ (∀ v ∈ σ, v.2 ∈ L v.1) ∧ (∀ v ∈ σ, ∀ w ∈ σ, v.1 = w.1 → v = w) ∧
    ∀ v ∈ σ, ∀ w ∈ σ, F.Adj v.1 w.1 → v.2 ≠ w.2}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, h1, h2, h3⟩
    exact ⟨hne, fun τ hτ hne' => ⟨hne', fun v hv => h1 v (hτ hv),
      fun v hv w hw => h2 v (hτ hv) w (hτ hw), fun v hv w hw => h3 v (hτ hv) w (hτ hw)⟩⟩

theorem mem_listColoringComplex {σ : Finset (Σ _ : Y, κ)} : σ ∈ listColoringComplex F L ↔
    σ.Nonempty ∧ (∀ v ∈ σ, v.2 ∈ L v.1) ∧ (∀ v ∈ σ, ∀ w ∈ σ, v.1 = w.1 → v = w) ∧
      ∀ v ∈ σ, ∀ w ∈ σ, F.Adj v.1 w.1 → v.2 ≠ w.2 := Iff.rfl

theorem mem_augFaces_listColoringComplex {σ : Finset (Σ _ : Y, κ)} :
    σ ∈ augFaces (listColoringComplex F L) ↔ (∀ v ∈ σ, v.2 ∈ L v.1) ∧
      (∀ v ∈ σ, ∀ w ∈ σ, v.1 = w.1 → v = w) ∧ ∀ v ∈ σ, ∀ w ∈ σ, F.Adj v.1 w.1 → v.2 ≠ w.2 := by
  rcases σ.eq_empty_or_nonempty with rfl | h
  · simp [empty_mem_augFaces]
  · rw [mem_augFaces_of_nonempty h, mem_listColoringComplex, and_iff_right h]

theorem singleton_mem_listColoringComplex {w : Y} {c : κ} :
    {⟨w, c⟩} ∈ listColoringComplex F L ↔ c ∈ L w := by
  refine ⟨fun h => h.2.1 _ (mem_singleton_self _), fun h => ⟨singleton_nonempty _, ?_, ?_, ?_⟩⟩
  · rintro v hv
    rwa [mem_singleton.1 hv]
  · rintro v hv w' hw' -
    rw [mem_singleton.1 hv, mem_singleton.1 hw']
  · rintro v hv w' hw' hadj
    rw [mem_singleton.1 hv, mem_singleton.1 hw'] at hadj
    exact absurd rfl hadj.ne

theorem listColoringComplex_mono (h : ∀ w, L w ⊆ L' w) :
    listColoringComplex F L ≤ listColoringComplex F L' :=
  fun _ hσ => ⟨hσ.1, fun v hv => h _ (hσ.2.1 v hv), hσ.2.2⟩

/-- The complex only depends on the adjacency of the vertices with nonempty lists. -/
theorem listColoringComplex_congr {F' : SimpleGraph Y}
    (h : ∀ x y, (L x).Nonempty → (L y).Nonempty → (F.Adj x y ↔ F'.Adj x y)) :
    listColoringComplex F L = listColoringComplex F' L := by
  refine SetLike.ext fun σ => and_congr_right fun _ => and_congr_right fun h1 =>
    and_congr_right fun _ => forall₂_congr fun v hv => forall₂_congr fun w hw => ?_
  rw [h _ _ ⟨_, h1 v hv⟩ ⟨_, h1 w hw⟩]

/-! ### Induced subcomplexes -/

/-- **Induced subcomplexes.** The subcomplex induced on a set `U` of vertices is the complex for the
lists `L_w ∩ U_w`. -/
theorem fullSub_listColoringComplex (U : Set (Σ _ : Y, κ)) [DecidablePred (· ∈ U)] :
    fullSub (listColoringComplex F L) U =
      listColoringComplex F fun w => {c ∈ L w | (⟨w, c⟩ : Σ _ : Y, κ) ∈ U} := by
  refine SetLike.ext fun σ => ?_
  rw [mem_fullSub, mem_listColoringComplex, mem_listColoringComplex]
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, hU⟩
    exact ⟨h0, fun v hv => mem_filter.2 ⟨h1 v hv, hU (mem_coe.2 hv)⟩, h2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⟨h0, fun v hv => (mem_filter.1 (h1 v hv)).1, h2⟩, fun v hv => (mem_filter.1 (h1 v hv)).2⟩

/-- The **coloring complex** of the graph `H`: all lists are equal to the set of all colors. For a
graph on `Fin (n + 1)` and `r` colors this is the complex `L_H` of Section 3 of arXiv:2611.41670. -/
def coloringComplex (κ : Type*) [Fintype κ] (H : SimpleGraph Y) :
    PreAbstractSimplicialComplex (Σ _ : Y, κ) :=
  listColoringComplex H fun _ => univ

/-- The lists `U ∩ Q_w` given by a set `U` of pairs of a vertex and a color. -/
def boxLists [Fintype κ] (U : Set (Σ _ : Y, κ)) (w : Y) : Finset κ :=
  open scoped Classical in {c | (⟨w, c⟩ : Σ _ : Y, κ) ∈ U}

@[simp] theorem mem_boxLists [Fintype κ] {U : Set (Σ _ : Y, κ)} {w : Y} {c : κ} :
    c ∈ boxLists U w ↔ ⟨w, c⟩ ∈ U := by simp [boxLists]

/-- The subcomplex `L_H[U]` of the coloring complex is the complex of partial proper list colorings
of `H` with the lists `U ∩ Q_w`. -/
theorem fullSub_coloringComplex [Fintype κ] (H : SimpleGraph Y) (U : Set (Σ _ : Y, κ)) :
    fullSub (coloringComplex κ H) U = listColoringComplex H (boxLists U) := by
  classical
  rw [coloringComplex, fullSub_listColoringComplex]
  congr 1

/-! ### Deletions and links -/

variable [DecidableEq Y] [DecidableEq κ]

/-- **Deletions.** The faces that do not contain `⟨w, c⟩` form the complex in which `c` is removed
from the list of `w`. -/
theorem mem_listColoringComplex_erase {w : Y} {c : κ} {σ : Finset (Σ _ : Y, κ)} :
    σ ∈ listColoringComplex F (Function.update L w ((L w).erase c)) ↔
      σ ∈ listColoringComplex F L ∧ ⟨w, c⟩ ∉ σ := by
  have key (v : Σ _ : Y, κ) :
      v.2 ∈ Function.update L w ((L w).erase c) v.1 ↔ v.2 ∈ L v.1 ∧ v ≠ ⟨w, c⟩ := by
    obtain ⟨x, b⟩ := v
    by_cases hx : x = w
    · subst hx
      rw [Function.update_self, mem_erase, and_comm]
      exact and_congr_right fun _ => not_congr
        ⟨fun h : b = c => by rw [h], fun h => by cases h; rfl⟩
    · rw [Function.update_of_ne hx]
      exact (and_iff_left fun h => hx (congrArg Sigma.fst h)).symm
  rw [mem_listColoringComplex, mem_listColoringComplex]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⟨h0, fun v hv => ((key v).1 (h1 v hv)).1, h2⟩, fun h => ((key _).1 (h1 _ h)).2 rfl⟩
  · rintro ⟨⟨h0, h1, h2⟩, h⟩
    exact ⟨h0, fun v hv => (key v).2 ⟨h1 v hv, fun hv' => h (hv' ▸ hv)⟩, h2⟩

/-- The lists after the vertex `w` has received the color `c`: the vertex `w` has the empty list,
and the neighbors of `w` lose the color `c`. -/
def linkLists (F : SimpleGraph Y) (L : Y → Finset κ) (w : Y) (c : κ) (y : Y) : Finset κ :=
  open scoped Classical in if y = w then ∅ else if F.Adj w y then (L y).erase c else L y

@[simp] theorem linkLists_self (F : SimpleGraph Y) (L : Y → Finset κ) (w : Y) (c : κ) :
    linkLists F L w c w = ∅ := ite_eq_left rfl

theorem linkLists_of_adj {w y : Y} (c : κ) (h : F.Adj w y) :
    linkLists F L w c y = (L y).erase c := by
  rw [linkLists, ite_eq_right h.ne', ite_eq_left h]

theorem linkLists_of_not_adj {w y : Y} (c : κ) (hy : y ≠ w) (h : ¬F.Adj w y) :
    linkLists F L w c y = L y := by
  rw [linkLists, ite_eq_right hy, ite_eq_right h]

theorem mem_linkLists {w y : Y} {b c : κ} :
    b ∈ linkLists F L w c y ↔ b ∈ L y ∧ y ≠ w ∧ (F.Adj w y → b ≠ c) := by
  by_cases hy : y = w
  · simp [hy]
  · by_cases h : F.Adj w y
    · rw [linkLists_of_adj c h, mem_erase]
      tauto
    · rw [linkLists_of_not_adj c hy h]
      tauto

/-- **Links.** The link of the vertex `⟨w, c⟩` is the complex in which `w` has the empty list and
the neighbors of `w` lose the color `c`. -/
theorem link_listColoringComplex {w : Y} {c : κ} (hc : c ∈ L w) :
    link (listColoringComplex F L) {⟨w, c⟩} = listColoringComplex F (linkLists F L w c) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_link_nonempty, mem_listColoringComplex, mem_listColoringComplex]
  refine and_congr_right fun h0 => ?_
  rw [disjoint_singleton_right]
  constructor
  · rintro ⟨hσ, -, h1, h2, h3⟩
    have hwc : (⟨w, c⟩ : Σ _ : Y, κ) ∈ σ ∪ {⟨w, c⟩} := mem_union_right _ (mem_singleton_self _)
    refine ⟨fun v hv => mem_linkLists.2 ⟨h1 v (mem_union_left _ hv), fun h => ?_, fun h => ?_⟩,
      fun v hv v' hv' => h2 v (mem_union_left _ hv) v' (mem_union_left _ hv'),
      fun v hv v' hv' => h3 v (mem_union_left _ hv) v' (mem_union_left _ hv')⟩
    · exact hσ (h2 v (mem_union_left _ hv) _ hwc h ▸ hv)
    · exact h3 v (mem_union_left _ hv) _ hwc h.symm
  · rintro ⟨h1, h2, h3⟩
    have h1' (v : Σ _ : Y, κ) (hv : v ∈ σ) := mem_linkLists.1 (h1 v hv)
    refine ⟨fun h => (h1' _ h).2.1 rfl, h0.mono subset_union_left, fun v hv => ?_,
      fun v hv v' hv' h => ?_, fun v hv v' hv' h => ?_⟩
    · rcases mem_union.1 hv with hv | hv
      · exact (h1' v hv).1
      · rwa [mem_singleton.1 hv]
    · rcases mem_union.1 hv with hv | hv <;> rcases mem_union.1 hv' with hv' | hv'
      · exact h2 v hv v' hv' h
      · rw [mem_singleton.1 hv'] at h
        exact absurd h (h1' v hv).2.1
      · rw [mem_singleton.1 hv] at h
        exact absurd h.symm (h1' v' hv').2.1
      · rw [mem_singleton.1 hv, mem_singleton.1 hv']
    · rcases mem_union.1 hv with hv | hv <;> rcases mem_union.1 hv' with hv' | hv'
      · exact h3 v hv v' hv' h
      · rw [mem_singleton.1 hv'] at h ⊢
        exact (h1' v hv).2.2 h.symm
      · rw [mem_singleton.1 hv] at h ⊢
        exact ((h1' v' hv').2.2 h).symm
      · rw [mem_singleton.1 hv, mem_singleton.1 hv'] at h
        exact absurd rfl h.ne

variable {R : Type*} [CommRing R] {m : ℕ}

/-- **Adding a color to a list**, statement (D1) of Section 3 of arXiv:2611.41670: if the complex in
which `w` loses the color `c` is homologically `τ`-connected and the link of `⟨w, c⟩` is
homologically `(τ - 1)`-connected, then the complex is homologically `τ`-connected (`m = τ + 2`). -/
theorem isAcyclicBelow_of_erase_of_link {w : Y} {c : κ} (hc : c ∈ L w)
    (h : IsAcyclicBelow R (listColoringComplex F (Function.update L w ((L w).erase c))) m)
    (hlk : IsAcyclicBelow R (listColoringComplex F (linkLists F L w c)) (m - 1)) :
    IsAcyclicBelow R (listColoringComplex F L) m :=
  .of_deletion_link (x := ⟨w, c⟩) (fun _ => mem_listColoringComplex_erase) h
    (by rwa [link_listColoringComplex hc])

/-- **Removing a color from a list**, statement (D2) of Section 3 of arXiv:2611.41670: if the
complex and the link of `⟨w, c⟩` are homologically `τ`-connected, then the complex in which `w`
loses the color `c` is homologically `τ`-connected (`m = τ + 2`). -/
theorem isAcyclicBelow_erase {w : Y} {c : κ} (hc : c ∈ L w)
    (h : IsAcyclicBelow R (listColoringComplex F L) m)
    (hlk : IsAcyclicBelow R (listColoringComplex F (linkLists F L w c)) m) :
    IsAcyclicBelow R (listColoringComplex F (Function.update L w ((L w).erase c))) m := by
  refine .of_links (W := {⟨w, c⟩}) (K := listColoringComplex F L) (fun τ => ?_) fun τ _ hτ => ?_
  · rw [mem_listColoringComplex_erase, disjoint_singleton_right]
  · rcases subset_singleton_iff.1 hτ with rfl | rfl
    · rwa [link_empty]
    · rwa [link_listColoringComplex hc]

/-! ### Changes of the vertices and of the colors, disjoint unions -/

/-- **Changes of the vertices and of the colors.** Let `i` be an embedding of the vertices of `F'`
as an induced subgraph of `F`, let `f` be an embedding of the colors, and let the lists for `F` be
the images of the lists for `F'`, and empty outside the image of `i`. The two complexes have the
same connectivity. -/
theorem isAcyclicBelow_listColoringComplex_iff_of_embedding {Y' κ' : Type*}
    {F' : SimpleGraph Y'} (i : F' ↪g F) (f : κ' ↪ κ) {L₀ : Y' → Finset κ'}
    (h1 : ∀ y, L (i y) = (L₀ y).map f) (h2 : ∀ w, w ∉ Set.range i → L w = ∅) :
    IsAcyclicBelow R (listColoringComplex F L) m ↔
      IsAcyclicBelow R (listColoringComplex F' L₀) m := by
  classical
  let g : (Σ _ : Y', κ') → Σ _ : Y, κ := fun v => ⟨i v.1, f v.2⟩
  have hg : Function.Injective g := by
    rintro ⟨x, b⟩ ⟨x', b'⟩ h
    have h3 : i x = i x' := congrArg Sigma.fst h
    have h4 : f b = f b' := congrArg Sigma.snd h
    rw [i.injective h3, f.injective h4]
  have hmap : listColoringComplex F L = (listColoringComplex F' L₀).map g := by
    refine SetLike.ext fun σ => ?_
    rw [mem_map_iff]
    constructor
    · intro hσ
      have hr (v : Σ _ : Y, κ) (hv : v ∈ σ) : v ∈ Set.range g := by
        obtain ⟨x, b⟩ := v
        have hb := hσ.2.1 _ hv
        by_cases hx : x ∈ Set.range i
        · obtain ⟨x, rfl⟩ := hx
          rw [h1, Finset.mem_map] at hb
          obtain ⟨b', -, rfl⟩ := hb
          exact ⟨⟨x, b'⟩, rfl⟩
        · rw [h2 x hx] at hb
          exact absurd hb (notMem_empty _)
      obtain ⟨s, rfl⟩ : ∃ s : Finset (Σ _ : Y', κ'), s.image g = σ := by
        refine ⟨σ.preimage g hg.injOn, ?_⟩
        rw [image_preimage, filter_true_of_mem hr]
      refine ⟨s, ⟨image_nonempty.1 hσ.1, fun v hv => ?_, fun v hv w hw h => ?_,
        fun v hv w hw h => ?_⟩, rfl⟩
      · have := hσ.2.1 _ (mem_image_of_mem g hv)
        rwa [h1, mem_map' f] at this
      · exact hg (hσ.2.2.1 _ (mem_image_of_mem g hv) _ (mem_image_of_mem g hw) (congrArg i h))
      · exact fun h' => hσ.2.2.2 _ (mem_image_of_mem g hv) _ (mem_image_of_mem g hw)
          (i.map_adj_iff.2 h) (congrArg f h')
    · rintro ⟨s, hs, rfl⟩
      refine ⟨hs.1.image _, fun v hv => ?_, fun v hv w hw h => ?_, fun v hv w hw h => ?_⟩
      · obtain ⟨v₀, hv₀, rfl⟩ := mem_image.1 hv
        rw [h1]
        exact mem_map_of_mem f (hs.2.1 v₀ hv₀)
      · obtain ⟨v₀, hv₀, rfl⟩ := mem_image.1 hv
        obtain ⟨w₀, hw₀, rfl⟩ := mem_image.1 hw
        rw [hs.2.2.1 v₀ hv₀ w₀ hw₀ (i.injective h)]
      · obtain ⟨v₀, hv₀, rfl⟩ := mem_image.1 hv
        obtain ⟨w₀, hw₀, rfl⟩ := mem_image.1 hw
        exact fun h' => hs.2.2.2 v₀ hv₀ w₀ hw₀ (i.map_adj_iff.1 h) (f.injective h')
  rw [hmap, isAcyclicBelow_map_iff hg]

/-- **Induced subgraphs.** If the lists of all vertices outside `s` are empty, the complex has the
same connectivity as the complex of the subgraph induced on `s`. -/
theorem isAcyclicBelow_listColoringComplex_induce_iff {s : Set Y} (h : ∀ w ∉ s, L w = ∅) :
    IsAcyclicBelow R (listColoringComplex (F.induce s) fun w => L w) m ↔
      IsAcyclicBelow R (listColoringComplex F L) m := by
  classical
  refine (isAcyclicBelow_listColoringComplex_iff_of_embedding (SimpleGraph.Embedding.induce s)
    (.refl κ) (fun y => ?_) fun w hw => h w fun hs => hw ⟨⟨w, hs⟩, rfl⟩).symm
  rw [map_refl]
  rfl

/-- **Joins.** Let `P` be a set of vertices such that adjacent vertices `x ∈ P`, `y ∉ P` have
disjoint lists. The complex of partial proper list colorings is the join of the complexes for `P`
and for the complement of `P`. -/
theorem isAcyclicBelow_listColoringComplex_of_disjoint {P : Set Y} [DecidablePred (· ∈ P)] {n : ℕ}
    (hP : ∀ x ∈ P, ∀ y ∉ P, F.Adj x y → Disjoint (L x) (L y))
    (h1 : IsAcyclicBelow R (listColoringComplex F fun w => if w ∈ P then L w else ∅) m)
    (h2 : IsAcyclicBelow R (listColoringComplex F fun w => if w ∈ P then ∅ else L w) n) :
    IsAcyclicBelow R (listColoringComplex F L) (m + n) := by
  classical
  refine isAcyclicBelow_of_filter (P := {v : Σ _ : Y, κ | v.1 ∈ P}) (fun σ hσ hσ' => ?_) ?_ ?_
  · rw [mem_augFaces_listColoringComplex] at hσ hσ' ⊢
    have hmem {v} (hv : v ∈ σ) (h : v.1 ∈ P) : v ∈ σ.filter (· ∈ {v : Σ _ : Y, κ | v.1 ∈ P}) :=
      mem_filter.2 ⟨hv, h⟩
    have hmem' {v} (hv : v ∈ σ) (h : v.1 ∉ P) : v ∈ σ.filter (· ∉ {v : Σ _ : Y, κ | v.1 ∈ P}) :=
      mem_filter.2 ⟨hv, h⟩
    have hL (v) (hv : v ∈ σ) : v.2 ∈ L v.1 := by
      by_cases hvP : v.1 ∈ P
      · simpa [hvP] using hσ.1 v (hmem hv hvP)
      · simpa [hvP] using hσ'.1 v (hmem' hv hvP)
    refine ⟨hL, fun v hv w hw h => ?_, fun v hv w hw h => ?_⟩
    · by_cases hvP : v.1 ∈ P
      · exact hσ.2.1 v (hmem hv hvP) w (hmem hw (h ▸ hvP)) h
      · exact hσ'.2.1 v (hmem' hv hvP) w (hmem' hw (h ▸ hvP)) h
    · by_cases hvP : v.1 ∈ P
      · by_cases hwP : w.1 ∈ P
        · exact hσ.2.2 v (hmem hv hvP) w (hmem hw hwP) h
        · exact fun he => disjoint_left.1 (hP _ hvP _ hwP h) (hL v hv) (he ▸ hL w hw)
      · by_cases hwP : w.1 ∈ P
        · exact fun he => disjoint_left.1 (hP _ hwP _ hvP h.symm) (hL w hw) (he ▸ hL v hv)
        · exact hσ'.2.2 v (hmem' hv hvP) w (hmem' hw hwP) h
  · rw [fullSub_listColoringComplex]
    convert h1 using 3 with w
    by_cases hw : w ∈ P <;> simp [hw]
  · rw [fullSub_listColoringComplex]
    convert h2 using 3 with w
    by_cases hw : w ∈ P <;> simp [hw]

/-- **Disjoint unions.** Let `P` be a set of vertices of `F` such that no edge of `F` joins `P` to
its complement. The complex of partial proper list colorings is the join of the complexes for `P`
and for its complement. -/
theorem isAcyclicBelow_listColoringComplex_of_split {P : Set Y} [DecidablePred (· ∈ P)] {n : ℕ}
    (hP : ∀ x ∈ P, ∀ y ∉ P, ¬F.Adj x y)
    (h1 : IsAcyclicBelow R (listColoringComplex F fun w => if w ∈ P then L w else ∅) m)
    (h2 : IsAcyclicBelow R (listColoringComplex F fun w => if w ∈ P then ∅ else L w) n) :
    IsAcyclicBelow R (listColoringComplex F L) (m + n) :=
  isAcyclicBelow_listColoringComplex_of_disjoint (P := P)
    (fun x hx y hy h => absurd h (hP x hx y hy)) h1 h2

end TopComb.TverbergGraphs
