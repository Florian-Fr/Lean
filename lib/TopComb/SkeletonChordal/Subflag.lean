module

public import TopComb.SkeletonChordal.Elimination

/-!
# The five skeleton properties on subflag complexes

On an arbitrary complex the skeleton properties each force the neighbors
of a simplicial vertex to form a clique. This condition suffices for all
five properties in the subflag case.
-/

@[expose] public section

open Finset

namespace TopComb.SkeletonChordal

variable {V : Type*} [DecidableEq V] {K : Set (Finset V)} {S T F G : Finset V}
  {v : V} {p : Kind}

/-- A clique in the 1-skeleton. -/
def Clique (K : Set (Finset V)) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ({x, y} : Finset V) ∈ K

/-- A simplicial vertex of the 1-skeleton. -/
def GraphSimplicial (K : Set (Finset V)) (S : Finset V) (v : V) : Prop :=
  ∀ x ∈ S, ({v, x} : Finset V) ∈ K → ∀ y ∈ S, ({v, y} : Finset V) ∈ K →
    x ≠ y → ({x, y} : Finset V) ∈ K

/-- The cliques of size at most the largest face size are faces
(Definition 45 of arXiv:2607.21166). -/
def Subflag (K : Set (Finset V)) (S : Finset V) : Prop :=
  ∀ F ⊆ S, Clique K F → (∃ G ⊆ S, G ∈ K ∧ #F ≤ #G) → F ∈ K

theorem Subflag.restrict (h : Subflag K S) (ht : T ⊆ S) : Subflag K T := by
  rintro F hf hc ⟨G, hg, hG, hl⟩
  exact h F (hf.trans ht) hc ⟨G, hg.trans ht, hG, hl⟩

theorem Clique.restrict (h : Clique K S) (ht : T ⊆ S) : Clique K T :=
  fun x hx y hy => h x (ht hx) y (ht hy)

theorem Clique.simplicial (h : Clique K S) (v : V) : GraphSimplicial K S v :=
  fun x hx _ y hy _ => h x hx y hy

theorem Clique.face (h : Clique K S) (ht : T ⊆ S) (hc : #T = 2) : T ∈ K := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hc
  exact h _ (ht (by simp : x ∈ ({x, y} : Finset V))) _ (ht (by simp)) hxy

theorem GraphSimplicial.restrict (h : GraphSimplicial K S v) (ht : T ⊆ S) :
    GraphSimplicial K T v :=
  fun x hx ex y hy => h x (ht hx) ex y (ht hy)

theorem pair_of_face (hK : IsLowerSet K) (hf : F ∈ K) {x y : V} (hx : x ∈ F)
    (hy : y ∈ F) : ({x, y} : Finset V) ∈ K :=
  hK (insert_subset hx (singleton_subset_iff.mpr hy)) hf

theorem GraphSimplicial.union_clique (h : GraphSimplicial K S v)
    (hK : IsLowerSet K) (hf : F ⊆ S) (hF : F ∈ K) (hv : v ∈ F)
    (hg : G ⊆ S) (hG : G ∈ K) (hv' : v ∈ G) : Clique K (F ∪ G) := by
  have hadj : ∀ x ∈ F ∪ G, ({v, x} : Finset V) ∈ K := fun _ hx =>
    (mem_union.mp hx).elim (pair_of_face hK hF hv) (pair_of_face hK hG hv')
  exact fun x hx y hy => h x (union_subset hf hg hx) (hadj x hx)
    y (union_subset hf hg hy) (hadj y hy)

theorem GraphSimplicial.clique (h : GraphSimplicial K S v) (hK : IsLowerSet K) :
    Simplicial .clique K S v :=
  fun _ hf hF hv _ hg hG hv' _ _ _ =>
    (h.union_clique hK hf hF hv hg hG hv').face

theorem GraphSimplicial.emtander (h : GraphSimplicial K S v) (hK : IsLowerSet K)
    (hs : Subflag K S) : Simplicial .emtander K S v :=
  fun F hf hF hv _ hg hG hv' _ _ H hh he =>
    hs H (hh.trans (union_subset hf hg))
      ((h.union_clique hK hf hF hv hg hG hv').restrict hh) ⟨F, hf, hF, he.le⟩

/-- Two different faces of equal size meeting at a vertex have room
for a face of that size away from the vertex. -/
theorem size_bounds (hv : v ∈ F) (hv' : v ∈ G) (hne : F ≠ G) (he : #F = #G) :
    2 ≤ #F ∧ #F ≤ #((F ∪ G).erase v) := by
  have hnot : ¬ G ⊆ F := fun h => hne (eq_of_subset_of_card_le h he.le).symm
  have hlt : #F < #(F ∪ G) :=
    card_lt_card ⟨subset_union_left, fun h => hnot (subset_union_right.trans h)⟩
  rw [card_erase_of_mem (mem_union_left G hv)]
  have h1 := card_pos.mpr ⟨v, hv⟩
  by_cases hx : #F = 1
  · have hf := eq_of_subset_of_card_le (singleton_subset_iff.mpr hv) (by simp [hx])
    have hg := eq_of_subset_of_card_le (singleton_subset_iff.mpr hv') (by simp [← he, hx])
    exact (hne (hf.symm.trans hg)).elim
  · omega

theorem Simplicial.mid (h : Simplicial .emtander K S v) (hK : IsLowerSet K) :
    Simplicial .mid K S v := by
  intro F hf hF hv G hg hG hv' hne he e het hc
  obtain ⟨hs, ht⟩ := size_bounds hv hv' hne he
  obtain ⟨H, heH, hH, hcH⟩ := exists_subsuperset_card_eq het (hc.le.trans hs) ht
  have hm := h F hf hF hv G hg hG hv' hne he H (hH.trans (erase_subset _ _)) hcH
  exact ⟨hK heH hm, H, hH, hcH, heH, hm⟩

theorem Simplicial.weak (h : Simplicial .mid K S v) : Simplicial .weak K S v := by
  intro F hf hF hv G hg hG hv' hne he
  obtain ⟨hs, ht⟩ := size_bounds hv hv' hne he
  obtain ⟨e, het, hc⟩ := exists_subset_card_eq (hs.trans ht)
  obtain ⟨_, H, hH, hcH, _, hm⟩ := h F hf hF hv G hg hG hv' hne he e het hc
  exact ⟨H, hH, hcH, hm⟩

theorem Simplicial.veryWeak (h : Simplicial .weak K S v) : Simplicial .veryWeak K S v := by
  intro F hf hF hv G hg hG hv' hne he ha
  obtain ⟨H, hH, hcH, hm⟩ := h F hf hF hv G hg hG hv' hne he
  have hEq := eq_of_subset_of_card_le hH (by
    rw [card_erase_of_mem (mem_union_left G hv), hcH, ha]; exact le_rfl)
  rwa [← hEq]

theorem Simplicial.graph (h : Simplicial p K S v) (hK : IsLowerSet K) (hv : v ∈ S) :
    GraphSimplicial K S v := by
  have hcases : Simplicial .veryWeak K S v ∨ Simplicial .clique K S v := by
    cases p with
    | emtander => exact .inl (h.mid hK).weak.veryWeak
    | mid => exact .inl h.weak.veryWeak
    | weak => exact .inl h.veryWeak
    | veryWeak => exact .inl h
    | clique => exact .inr h
  intro x hx ex y hy ey hxy
  by_cases hxv : x = v
  · exact hxv.symm ▸ ey
  by_cases hyv : y = v
  · rw [hyv, pair_comm]
    exact ex
  have hf : ({v, x} : Finset V) ⊆ S := insert_subset hv (singleton_subset_iff.mpr hx)
  have hg : ({v, y} : Finset V) ⊆ S := insert_subset hv (singleton_subset_iff.mpr hy)
  have hne : ({v, x} : Finset V) ≠ {v, y} := fun he =>
    (show x ∉ ({v, y} : Finset V) by simp [hxv, hxy]) (he ▸ (by simp : x ∈ ({v, x} : Finset V)))
  have hu : ({v, x} : Finset V) ∪ {v, y} = insert v {x, y} := by ext; simp
  have hv' : v ∉ ({x, y} : Finset V) := by simp [Ne.symm hxv, Ne.symm hyv]
  have hfx : #({v, x} : Finset V) = 2 := card_pair_eq_two_iff.mpr (Ne.symm hxv)
  have hc := hfx.trans (card_pair_eq_two_iff.mpr (Ne.symm hyv)).symm
  rcases hcases with hw | hc'
  · have he := hw _ hf ex (by simp) _ hg ey (by simp) hne hc
      (by rw [hu, card_insert_of_notMem hv', card_pair_eq_two_iff.mpr hxy, hfx])
    rwa [hu, erase_insert hv'] at he
  · exact hc' _ hf ex (by simp) _ hg ey (by simp) hne hc _ (by rw [hu]; exact subset_insert _ _)
      (card_pair_eq_two_iff.mpr hxy)

/-- The skeleton hierarchy of Theorem 14 of arXiv:2607.21166, from
the E-condition to all five conditions at a vertex. -/
theorem Simplicial.all (h : Simplicial .emtander K S v) (hK : IsLowerSet K) (hv : v ∈ S)
    (p : Kind) : Simplicial p K S v := by
  cases p with
  | emtander => exact h
  | mid => exact h.mid hK
  | weak => exact (h.mid hK).weak
  | veryWeak => exact (h.mid hK).weak.veryWeak
  | clique => exact (h.graph hK hv).clique hK

theorem Chordal.clique (h : Chordal p K S) (hK : IsLowerSet K) : Chordal .clique K S := by
  obtain ⟨l, hi, hl⟩ := h
  exact ⟨l, hi, fun v hv => ((hl v hv).graph hK (mem_filter.mpr ⟨hv, le_rfl⟩)).clique hK⟩

theorem Chordal.all (h : Chordal .emtander K S) (hK : IsLowerSet K) (p : Kind) :
    Chordal p K S := by
  obtain ⟨l, hi, hl⟩ := h
  exact ⟨l, hi, fun v hv => (hl v hv).all hK (mem_filter.mpr ⟨hv, le_rfl⟩) p⟩

/-- Lemma 46 and Corollary 117 of arXiv:2607.21166. All five skeleton
properties coincide on subflag complexes. -/
theorem Subflag.chordal_iff (hs : Subflag K S) (hK : IsLowerSet K) (p : Kind) :
    Chordal p K S ↔ Chordal .clique K S := by
  refine ⟨fun h => h.clique hK, ?_⟩
  rintro ⟨l, hi, hl⟩
  refine ⟨l, hi, fun v hv => ?_⟩
  have hm : v ∈ S.filter (fun x => l x ≤ l v) := mem_filter.mpr ⟨hv, le_rfl⟩
  exact (((hl v hv).graph hK hm).emtander hK (hs.restrict (filter_subset _ _))).all hK hm p

end TopComb.SkeletonChordal
