module

public import TopComb.Leray.CollapsibilityNumberMissingFaces
public import TopComb.Rigidity.MinimalCyclesCoefficients

/-!
# Complexes with a cycle in the top degree and without large missing faces

A complex is a finite family `F` of finite sets that is closed under subsets; the empty set counts
as a face. `IsCycleComplex R i n F` says that all faces have at most `n` elements, all missing faces
have at most `i + 1` elements, and there is a nonzero cycle with coefficients in `R` on the faces
with `n` elements. For `n = d + 1` this is the class `C(i, d)` of E. Nevo, *Remarks on missing faces
and generalized lower bounds on face numbers* (arXiv:0810.5487).

* `TopComb.MissingFaces.IsCycleComplex.antistar`: if some nonzero cycle avoids a face `s` with at
  most `i + 1` elements, then the faces that do not contain `s` form a complex in the class;
* `TopComb.MissingFaces.IsCycleComplex.link`: the link of a face `s` of a set in the support of a
  cycle is a complex in the class with `n - #s` in place of `n`;
* `TopComb.MissingFaces.IsCycleComplex.exists_isMissingFace`: for `n ≠ 0` there is a missing face
  with at least two elements;
* `TopComb.MissingFaces.IsCycleComplex.exists_subset_forall_mem`: a complex in the class contains
  one in which every nonzero cycle meets the star of every small face.
-/

@[expose] public section

open Finset Finsupp TopComb.SetChain TopComb.Leray

namespace TopComb.MissingFaces

variable {α R : Type*} [LinearOrder α] [CommRing R] {i n : ℕ} {F : Finset (Finset α)}

/-- The chain `c` is a nonzero cycle on the sets with `n` elements in `F`. -/
structure IsCycleOn (F : Finset (Finset α)) (n : ℕ) (c : Finset α →₀ R) : Prop where
  ne_zero : c ≠ 0
  mem : ∀ s, c s ≠ 0 → s ∈ F ∧ #s = n
  bd_eq_zero : bd R c = 0

variable (R) in
/-- A finite complex whose faces have at most `n` elements and whose missing faces have at most
`i + 1` elements, and that has a nonzero cycle on the faces with `n` elements. -/
structure IsCycleComplex (i n : ℕ) (F : Finset (Finset α)) : Prop where
  subset_mem : ∀ s ∈ F, ∀ t ⊆ s, t ∈ F
  card_le : ∀ s ∈ F, #s ≤ n
  card_le_of_isMissingFace : ∀ t, IsMissingFace (F : Set (Finset α)) t → #t ≤ i + 1
  exists_cycle : ∃ c : Finset α →₀ R, IsCycleOn F n c

/-! ### Links of cycles -/

/-- Let `c` be a cycle, `t` a set in its support and `v ∈ t`. There is a cycle on the sets `s` with
`v ∉ s` such that `s ∪ {v}` is in the support of `c`, and `t \ {v}` is in its support. -/
theorem exists_link_cycle_singleton {c : Finset α →₀ R} (hc : bd R c = 0) (v : α) :
    ∃ y : Finset α →₀ R, bd R y = 0 ∧ ∀ s, y s ≠ 0 ↔ v ∉ s ∧ c (insert v s) ≠ 0 := by
  have hmem : ∀ s, (c - dropVertex R v c) s ≠ 0 → v ∈ s := mem_of_sub_dropVertex
  refine ⟨bd R (c - dropVertex R v c), bd_bd R _, fun s => ?_⟩
  by_cases hv : v ∈ s
  · refine iff_of_false ?_ fun h => h.1 hv
    rw [not_not, map_sub, hc, zero_sub, Finsupp.neg_apply, neg_eq_zero]
    by_contra h
    obtain ⟨t, ht, w, -, rfl⟩ := Rigidity.exists_of_bd_ne_zero (Finsupp.mem_support_iff.mpr h)
    rw [Finsupp.mem_support_iff, dropVertex_apply] at ht
    exact ht (ite_eq_left (mem_of_mem_erase hv))
  · rw [Rigidity.bd_apply_of_forall_mem hmem hv, Rigidity.sgn_mul_ne_zero, Finsupp.sub_apply,
      dropVertex_apply, ite_eq_left (mem_insert_self v s), sub_zero]
    exact (and_iff_right hv).symm

/-- The link of a set `s` in a cycle `c`: a cycle whose support consists of the sets `t` disjoint
from `s` such that `t ∪ s` is in the support of `c`. -/
theorem exists_link_cycle {c : Finset α →₀ R} (hc : bd R c = 0) (s : Finset α) :
    ∃ y : Finset α →₀ R, bd R y = 0 ∧ ∀ t, y t ≠ 0 ↔ Disjoint t s ∧ c (t ∪ s) ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨c, hc, fun t => by simp⟩
  | insert v s hv ih =>
    obtain ⟨y, hy, hy'⟩ := ih
    obtain ⟨z, hz, hz'⟩ := exists_link_cycle_singleton hy v
    refine ⟨z, hz, fun t => ?_⟩
    rw [hz', hy', disjoint_insert_left, disjoint_insert_right, insert_union, union_insert]
    tauto

/-! ### Antistars and links -/

/-- If a nonzero cycle avoids the face `s` with at most `i + 1` elements, then the faces that do not
contain `s` form a complex in the class. -/
theorem IsCycleComplex.antistar (hF : IsCycleComplex R i n F) {s : Finset α} (hs : #s ≤ i + 1)
    {c : Finset α →₀ R} (hc : IsCycleOn F n c) (h : ∀ t, c t ≠ 0 → ¬ s ⊆ t) :
    IsCycleComplex R i n {t ∈ F | ¬ s ⊆ t} where
  subset_mem t ht u hu := by
    rw [mem_filter] at ht ⊢
    exact ⟨hF.subset_mem t ht.1 u hu, fun h' => ht.2 (h'.trans hu)⟩
  card_le t ht := hF.card_le t (mem_filter.mp ht).1
  card_le_of_isMissingFace t ht := by
    by_cases hst : s ⊆ t
    · rcases hst.eq_or_ssubset with rfl | hss
      · exact hs
      · exact absurd Subset.rfl (mem_filter.mp (mem_coe.mp (ht.2 s hss))).2
    · refine hF.card_le_of_isMissingFace t ⟨fun h' => ht.1 ?_, fun u hu => ?_⟩
      · exact mem_coe.mpr (mem_filter.mpr ⟨h', hst⟩)
      · exact mem_coe.mpr (mem_filter.mp (mem_coe.mp (ht.2 u hu))).1
  exists_cycle := ⟨c, hc.ne_zero, fun t ht =>
    ⟨mem_filter.mpr ⟨(hc.mem t ht).1, h t ht⟩, (hc.mem t ht).2⟩, hc.bd_eq_zero⟩

/-- The link of `s` in the complex `F`, as a finite family. -/
def linkFaces (F : Finset (Finset α)) (s : Finset α) : Finset (Finset α) :=
  {t ∈ F | Disjoint t s ∧ t ∪ s ∈ F}

theorem IsCycleComplex.mem_linkFaces (hF : IsCycleComplex R i n F) {s t : Finset α} :
    t ∈ linkFaces F s ↔ Disjoint t s ∧ t ∪ s ∈ F := by
  rw [linkFaces, mem_filter]
  exact and_iff_right_of_imp fun h => hF.subset_mem _ h.2 _ subset_union_left

theorem IsCycleComplex.coe_linkFaces (hF : IsCycleComplex R i n F) (s : Finset α) :
    (linkFaces F s : Set (Finset α)) = Leray.link (F : Set (Finset α)) s :=
  Set.ext fun _ => hF.mem_linkFaces

/-- Links have no larger missing faces than the complex. -/
theorem card_le_of_isMissingFace_of_link {S : Set (Finset α)} (hS : IsLowerSet S) {m : ℕ}
    (hm : 1 ≤ m) (h : ∀ t, IsMissingFace S t → #t ≤ m) {s u : Finset α}
    (hu : IsMissingFace (Leray.link S s) u) : #u ≤ m := by
  obtain ⟨hu, hu'⟩ := hu
  rw [mem_link, not_and] at hu
  by_cases hd : Disjoint u s
  · obtain ⟨f, hf, hfm⟩ := exists_isMissingFace_subset (hu hd)
    have hfu : f \ s ⊆ u := fun x hx =>
      (mem_union.mp (hf (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2
    rcases hfu.eq_or_ssubset with h' | h'
    · rw [← h']
      exact (card_le_card sdiff_subset).trans (h f hfm)
    · have := (hu' _ h').2
      rw [sdiff_union_self_eq_union] at this
      exact absurd (hS subset_union_left this) hfm.1
  · obtain ⟨x, hx, hxs⟩ := not_disjoint_iff.mp hd
    rcases (singleton_subset_iff.mpr hx).eq_or_ssubset with h' | h'
    · rwa [← h', card_singleton]
    · exact absurd hxs (disjoint_singleton_left.mp (hu' _ h').1)

/-- Links in the class: let `s` be contained in a set in the support of a cycle on the faces with
`n` elements. Then the link of `s` belongs to the class with `n - #s`. -/
theorem IsCycleComplex.link (hF : IsCycleComplex R i n F) {c : Finset α →₀ R}
    (hc : IsCycleOn F n c) {s t : Finset α} (ht : c t ≠ 0) (hst : s ⊆ t) :
    IsCycleComplex R i (n - #s) (linkFaces F s) where
  subset_mem u hu w hw := by
    rw [hF.mem_linkFaces] at hu ⊢
    exact ⟨hu.1.mono_left hw, hF.subset_mem _ hu.2 _ (union_subset_union_left hw)⟩
  card_le u hu := by
    rw [hF.mem_linkFaces] at hu
    have := hF.card_le _ hu.2
    rw [card_union_of_disjoint hu.1] at this
    omega
  card_le_of_isMissingFace u hu :=
    card_le_of_isMissingFace_of_link (fun a b hb ha => hF.subset_mem a ha b hb)
      (Nat.le_add_left 1 i) hF.card_le_of_isMissingFace (hF.coe_linkFaces s ▸ hu)
  exists_cycle := by
    obtain ⟨y, hy, hy'⟩ := exists_link_cycle hc.bd_eq_zero s
    refine ⟨y, fun h => ?_, fun u hu => ?_, hy⟩
    · refine (hy' (t \ s)).mpr ⟨sdiff_disjoint, ?_⟩ (by rw [h, Finsupp.zero_apply])
      rwa [sdiff_union_of_subset hst]
    · obtain ⟨h1, h2⟩ := (hy' u).mp hu
      obtain ⟨h3, h4⟩ := hc.mem _ h2
      rw [hF.mem_linkFaces]
      rw [card_union_of_disjoint h1] at h4
      exact ⟨⟨h1, h3⟩, by omega⟩

/-! ### Missing faces and minimal complexes -/

theorem IsCycleOn.exists_ne_zero {c : Finset α →₀ R} (hc : IsCycleOn F n c) : ∃ t, c t ≠ 0 := by
  by_contra! h
  exact hc.ne_zero (Finsupp.ext h)

theorem IsCycleComplex.empty_mem (hF : IsCycleComplex R i n F) : ∅ ∈ F := by
  obtain ⟨c, hc⟩ := hF.exists_cycle
  obtain ⟨t, ht⟩ := hc.exists_ne_zero
  exact hF.subset_mem t (hc.mem t ht).1 ∅ (empty_subset t)

/-- For `n ≠ 0` a complex in the class has a missing face with at least two elements. -/
theorem IsCycleComplex.exists_isMissingFace (hF : IsCycleComplex R i n F) (hn : n ≠ 0) :
    ∃ M, IsMissingFace (F : Set (Finset α)) M ∧ 2 ≤ #M := by
  obtain ⟨c, hc⟩ := hF.exists_cycle
  obtain ⟨t, ht⟩ := hc.exists_ne_zero
  obtain ⟨htF, htn⟩ := hc.mem t ht
  obtain ⟨v, hv⟩ : t.Nonempty := card_ne_zero.mp (htn ▸ hn)
  -- a set in the support without the vertex `v`
  obtain ⟨s, hs, hvs⟩ : ∃ s, c s ≠ 0 ∧ v ∉ s := by
    obtain ⟨s, hs, hst, w, hw, hws⟩ :=
      Rigidity.exists_ne_of_cycle hc.bd_eq_zero (Finsupp.mem_support_iff.mpr ht) hv
    refine ⟨s, Finsupp.mem_support_iff.mp hs, fun h => hst ?_⟩
    have hvw : v = w := by
      by_contra hne
      exact notMem_erase v t (hws ▸ mem_erase.mpr ⟨hne, h⟩)
    subst hvw
    rw [← insert_erase hw, hws, insert_erase hv]
  obtain ⟨hsF, hsn⟩ := hc.mem s hs
  have hnot : insert v s ∉ (F : Set (Finset α)) := fun h => by
    have := hF.card_le _ (mem_coe.mp h)
    rw [card_insert_of_notMem hvs] at this
    omega
  obtain ⟨M, hM, hMm⟩ := exists_isMissingFace_subset hnot
  refine ⟨M, hMm, ?_⟩
  by_contra! hlt
  refine hMm.1 ?_
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
  · rw [card_eq_zero.mp (Nat.lt_one_iff.mp h)]
    exact mem_coe.mpr hF.empty_mem
  · obtain ⟨x, rfl⟩ := card_eq_one.mp h
    rcases mem_insert.mp (singleton_subset_iff.mp hM) with rfl | hx
    · exact mem_coe.mpr (hF.subset_mem t htF _ (singleton_subset_iff.mpr hv))
    · exact mem_coe.mpr (hF.subset_mem s hsF _ (singleton_subset_iff.mpr hx))

/-- A complex in the class contains a complex in the class such that every nonzero cycle on the
faces with `n` elements meets the star of every face with at most `i + 1` elements. -/
theorem IsCycleComplex.exists_subset_forall_mem (hF : IsCycleComplex R i n F) :
    ∃ G ⊆ F, IsCycleComplex R i n G ∧ ∀ s ∈ G, #s ≤ i + 1 → ∀ c : Finset α →₀ R,
      IsCycleOn G n c → ∃ t, c t ≠ 0 ∧ s ⊆ t := by
  induction F using Finset.strongInduction with
  | H F ih =>
    by_cases h : ∀ s ∈ F, #s ≤ i + 1 → ∀ c : Finset α →₀ R, IsCycleOn F n c → ∃ t, c t ≠ 0 ∧ s ⊆ t
    · exact ⟨F, Subset.rfl, hF, h⟩
    · push Not at h
      obtain ⟨s, hs, hsi, c, hc, h⟩ := h
      have hss : {t ∈ F | ¬ s ⊆ t} ⊂ F := filter_ssubset.mpr ⟨s, hs, fun h => h Subset.rfl⟩
      obtain ⟨G, hG, hG'⟩ := ih _ hss (hF.antistar hsi hc h)
      exact ⟨G, hG.trans hss.subset, hG'⟩

end TopComb.MissingFaces
