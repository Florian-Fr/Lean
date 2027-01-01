module

public import TopComb.LayerBounds.Slice
public import TopComb.FlagDiameter.Routes

/-! # Normal links and flag deficiency -/

@[expose] public section

open Finset TopComb.FacetPaths TopComb.BannerComplexes TopComb.FlagDiameter

namespace TopComb.LayerBounds

variable {ι : Type*} [DecidableEq ι] {S : Set (Finset ι)}
  {A B W T U : Finset ι} {d q p : ℕ}

omit [DecidableEq ι] in
theorem faces_down (ha : A ∈ faces S) (hs : B ⊆ A) : B ∈ faces S := by
  obtain ⟨X, hx, hX⟩ := ha
  exact ⟨X, hx, hs.trans hX⟩

omit [DecidableEq ι] in
theorem Pure.card_le (h : Pure S d W) (ha : A ∈ faces S) : A.card ≤ d := by
  obtain ⟨X, hx, hX⟩ := ha
  exact (card_le_card hX).trans_eq (h X hx).2

/-- The link of every face with at least `p` vertices is flag. -/
def Deficiency (S : Set (Finset ι)) (p : ℕ) : Prop :=
  ∀ T ∈ faces S, p ≤ T.card → FlagDiameter.Flag (familyLink (faces S) T)

theorem Deficiency.layered (h : Pure S d W) (hd : Deficiency S p)
    (f : Finset ι → ℕ) : LayerDeficiency (layers S f) d p := by
  intro T a b V hs ht hr i hl hu U hU x hx hcl
  obtain ⟨hdis, hA, _⟩ := hU
  have hcard := (h _ hA).2
  rw [card_union_of_disjoint hdis] at hcard
  have hf := hd T ⟨_, hA, subset_union_right⟩ ht
  have hp (y) (hy : y ∈ U) : {x, y} ∈ familyLink (faces S) T := by
    obtain ⟨j, _, _, D, ⟨hD, hB, _⟩, hs'⟩ := hcl y hy
    exact ⟨Disjoint.mono_left hs' hD, _, hB, union_subset_union hs' (Subset.refl _)⟩
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < U.card by omega)
  have hxT : x ∉ T := disjoint_left.mp (hp z hz).1 (mem_insert_self _ _)
  have hi : insert x U ∈ familyLink (faces S) T := by
    apply hf
    intro u hu' v hv'
    rcases mem_insert.mp hu' with rfl | hu <;> rcases mem_insert.mp hv' with rfl | hv
    · exact ⟨by simp [hxT], faces_down (hp z hz).2
        (union_subset_union (by simp) (Subset.refl _))⟩
    · exact hp v hv
    · rw [pair_comm]; exact hp u hu
    · have hs' : {u, v} ⊆ U := insert_subset hu (singleton_subset_iff.mpr hv)
      exact ⟨Disjoint.mono_left hs' hdis, _, hA, union_subset_union hs' (Subset.refl _)⟩
  have hl' := h.card_le hi.2
  rw [card_union_of_disjoint hi.1, card_insert_of_notMem hx] at hl'
  omega

/-- Main Theorem E(a), conditional on Conjecture 7.1. -/
theorem main_theorem_Ea (hc : Conjecture71 ι) (h : Pure S d W) (hd : Deficiency S p)
    (hn : QNormal S d 0) (ha : A ∈ S) (hb : B ∈ S) :
    (facetPathGraph S d).dist A B <
      (W.card - d + 1) * (Nat.log 2 (W.card - d + 1) + p).choose p := by
  have hseg := hn.segment h (distance_lipschitz S d A) (Nat.zero_le _)
    ha hb (empty_subset _) (empty_subset _) (by simp)
  have hx := conditional_layer_bound hc (hd.layered h _) hseg
  simpa using hx

theorem link_facet (h : Pure S d W) (ha : A ∈ S) (ht : T ⊆ A) :
    A \ T ∈ familyLink (faces S) T ∧ (A \ T).card = d - T.card := by
  refine ⟨⟨sdiff_disjoint, A, ha, ?_⟩, ?_⟩
  · rw [sdiff_union_of_subset ht]
  · rw [card_sdiff_of_subset ht, (h _ ha).2]

theorem of_link_facet (h : Pure S d W) (ha : A ∈ familyLink (faces S) T)
    (hc : A.card = d - T.card) : A ∪ T ∈ S := by
  have := h.card_le ha.2
  rw [card_union_of_disjoint ha.1] at this
  exact h.of_card ha.2 (by rw [card_union_of_disjoint ha.1]; omega)

theorem Linked.vertex_path (hc : Linked S d T) (hr : T.card + 2 ≤ d) {R : ι → ι → Prop}
    (step : ∀ D ∈ S, T ⊆ D → ∀ x ∈ D, x ∉ T → ∀ y ∈ D, y ∉ T → R x y)
    (ha : A ∈ S) (hb : B ∈ S) (hta : T ⊆ A) (htb : T ⊆ B) {x y : ι}
    (hx : x ∈ A) (hxT : x ∉ T) (hy : y ∈ B) (hyT : y ∉ T) :
    Relation.ReflTransGen R x y := by
  have hp := hc A ha B hb hta htb
  clear hb htb
  induction hp generalizing y with
  | refl => exact .single (step A ha hta x hx hxT y hy hyT)
  | @tail C D _ h ih =>
    have hs : ¬ C ∩ D ⊆ T := by
      intro hs
      have := card_le_card hs
      have := h.1.2.2
      omega
    obtain ⟨z, hz, hzT⟩ := not_subset.mp hs
    exact (ih (mem_inter.mp hz).1 hzT).tail
      (step _ h.1.2.1.1 h.2.2 z (mem_inter.mp hz).2 hzT y hy hyT)

theorem normal_link (h : Pure S d W) (hn : QNormal S d q) (ht : q ≤ T.card) :
    Normal (familyLink (faces S) T) (d - T.card) where
  down U hU V hV :=
    ⟨Disjoint.mono_left hV hU.1, faces_down hU.2 (union_subset_union hV (Subset.refl _))⟩
  exists_facet U hU := by
    obtain ⟨hd, A, ha, hs⟩ := hU
    obtain ⟨hm, he⟩ := link_facet h ha (subset_union_right.trans hs)
    exact ⟨_, hm, fun x hx => mem_sdiff.mpr ⟨hs (mem_union_left _ hx),
      disjoint_left.mp hd hx⟩, he⟩
  connected U hU hu x y hx hy hX hY := by
    obtain ⟨dx, A, ha, hA⟩ := hX
    obtain ⟨dy, B, hb, hB⟩ := hY
    rw [insert_union] at hA hB
    obtain ⟨hxa, hsa⟩ := insert_subset_iff.mp hA
    obtain ⟨hyb, hsb⟩ := insert_subset_iff.mp hB
    have hw := card_union_of_disjoint hU.1
    refine (hn (U ∪ T) (by omega)).vertex_path (by omega) ?_ ha hb hsa hsb hxa ?_ hyb ?_
    · intro D hD hUD u hu hu' v hv hv'
      rw [mem_union, not_or] at hu' hv'
      refine ⟨hu'.1, hv'.1, ?_, D, hD, ?_⟩
      · exact disjoint_insert_left.mpr ⟨hu'.2, disjoint_insert_left.mpr ⟨hv'.2, hU.1⟩⟩
      · rw [insert_union, insert_union]
        exact insert_subset hu (insert_subset hv hUD)
    · exact fun hx' => (mem_union.mp hx').elim hx (disjoint_left.mp dx (mem_insert_self _ _))
    · exact fun hy' => (mem_union.mp hy').elim hy (disjoint_left.mp dy (mem_insert_self _ _))

theorem Deficiency.link_good (hd : Deficiency S p) (T : Finset ι) (d : ℕ) :
    Good (familyLink (faces S) T) (d - T.card) (min (p - T.card) (d - T.card - 2)) := by
  intro U hu hc hr
  have hcard := card_union_of_disjoint hu.1
  have he : familyLink (familyLink (faces S) T) U = familyLink (faces S) (U ∪ T) := by
    ext V
    simp only [familyLink, Set.mem_ofPred_eq, disjoint_union_right, disjoint_union_left,
      hu.1, and_true, and_assoc, union_assoc]
  rw [he]
  exact hd _ hu.2 (by omega)

theorem link_adj {U V : Finset ι} (h : Pure S d W) (ht : T.card ≤ d)
    (he : (facetPathGraph (familyLink (faces S) T) (d - T.card)).Adj U V) :
    (facetPathGraph S d).Adj (U ∪ T) (V ∪ T) := by
  obtain ⟨⟨hu, hcu⟩, ⟨hv, hcv⟩, hsize⟩ := he
  have ha := of_link_facet h hu hcu
  have hb := of_link_facet h hv hcv
  refine ⟨⟨ha, (h _ ha).2⟩, ⟨hb, (h _ hb).2⟩, ?_⟩
  have hh : (U ∪ T) ∩ (V ∪ T) = (U ∩ V) ∪ T := by
    ext x; simp only [mem_inter, mem_union]; tauto
  rw [hh, card_union_of_disjoint (Disjoint.mono_left inter_subset_left hu.1)]
  omega

theorem label_link {f : Finset ι → ℕ} (h : Pure S d W) (hf : Lipschitz S d f)
    (ht : T.card ≤ d)
    (w : (facetPathGraph (familyLink (faces S) T) (d - T.card)).Walk A B) :
    f (B ∪ T) ≤ f (A ∪ T) + w.length := by
  induction w with
  | nil => simp
  | cons hstep w ih =>
    have := hf (link_adj h ht hstep)
    rw [SimpleGraph.Walk.length_cons]
    omega

end TopComb.LayerBounds
