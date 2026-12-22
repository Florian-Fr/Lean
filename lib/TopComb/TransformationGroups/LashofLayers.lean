module

public import Mathlib.Topology.PartitionOfUnity

/-!
# Paracompactness of a product with a σ-compact regular space

Cover each compact slice by a locally finite family of open rectangles
together with a shrinking that still covers that slice. When passing to
the next slice, delete the closed sets already covered by the preceding
shrinkings. Thus only finitely many layers of rectangles enter any one
small enough neighbourhood.
-/

@[expose] public section

open Set Topology Filter

namespace TopComb.Lashof

universe u v w

theorem layers {X : Type u} [TopologicalSpace X] {α : Type v} (s : α → Set X)
    (h : ∃ (ι : ℕ → Type u) (U : (n : ℕ) → ι n → Set X) (W : ℕ → Set X),
      (∀ n i, IsOpen (U n i)) ∧ (∀ n, LocallyFinite (U n)) ∧
      (∀ n i, ∃ a, U n i ⊆ s a) ∧ (∀ n, IsOpen (W n)) ∧
      (∀ n, closure (W n) ⊆ ⋃ i, U n i) ∧ (⋃ n, W n) = univ) :
    ∃ (β : Type u) (t : β → Set X), (∀ b, IsOpen (t b)) ∧ (⋃ b, t b) = univ ∧
      LocallyFinite t ∧ ∀ b, ∃ a, t b ⊆ s a := by
  classical
  obtain ⟨ι, U, W, hU, hl, hs, hW, hc, hu⟩ := h
  let t : (Σ n, ι n) → Set X := fun i =>
    U i.1 i.2 \ ⋃ m ∈ Finset.range i.1, closure (W m)
  refine ⟨_, t, (fun i => (hU _ _).sdiff (isClosed_biUnion_finset fun _ _ => isClosed_closure)),
    iUnion_eq_univ_iff.mpr (fun x => ?_), fun x => ?_, fun i => ?_⟩
  · have hk : ∃ n, x ∈ ⋃ i, U n i := by
      obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp hu x
      exact ⟨n, hc n (subset_closure hn)⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (Nat.find_spec hk)
    refine ⟨⟨Nat.find hk, i⟩, hi, ?_⟩
    intro h
    obtain ⟨m, hm, hx⟩ := mem_iUnion₂.mp h
    exact Nat.find_min hk (Finset.mem_range.mp hm) (hc m hx)
  · obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp hu x
    choose V hv hf using fun m => hl m x
    have hV := (Filter.biInter_mem (finite_Iic n)).mpr (fun m _ => hv m)
    refine ⟨W n ∩ ⋂ m ∈ Iic n, V m, inter_mem ((hW n).mem_nhds hn) hV,
      ((finite_Iic n).biUnion fun m _ => (hf m).image (Sigma.mk m)).subset ?_⟩
    rintro ⟨m, i⟩ ⟨y, ⟨hy, he⟩, hny, hvy⟩
    have hm : m ≤ n := le_of_not_gt fun h =>
      he (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr h, subset_closure hny⟩)
    exact mem_iUnion₂.mpr ⟨m, hm, i, ⟨y, hy, mem_iInter₂.mp hvy m hm⟩, rfl⟩
  · obtain ⟨a, ha⟩ := hs i.1 i.2
    exact ⟨a, fun _ h => ha h.1⟩

variable {Y : Type v} {Z : Type w} [TopologicalSpace Y] [TopologicalSpace Z]

private theorem cover_slice [RegularSpace Y] [T2Space Z] [ParacompactSpace Z]
    {α : Type*} (s : α → Set (Y × Z)) (ho : ∀ a, IsOpen (s a)) (hu : ⋃ a, s a = univ)
    {K : Set Y} (hK : IsCompact K) :
    ∃ (β : Type (max v w)) (R : β → Set (Y × Z)) (W : Set (Y × Z)),
      (∀ i, IsOpen (R i)) ∧ LocallyFinite R ∧ (∀ i, ∃ a, R i ⊆ s a) ∧
      IsOpen W ∧ closure W ⊆ ⋃ i, R i ∧ K ×ˢ univ ⊆ W := by
  have hp (y : Y) (z : Z) : ∃ (a : α) (U U' : Set Y) (V : Set Z),
      IsOpen U ∧ IsOpen U' ∧ IsOpen V ∧ y ∈ U' ∧ z ∈ V ∧ closure U' ⊆ U ∧ U ×ˢ V ⊆ s a := by
    obtain ⟨a, ha⟩ := iUnion_eq_univ_iff.mp hu (y, z)
    obtain ⟨U, V, hU, hV, hy, hz, h⟩ := isOpen_prod_iff.mp (ho a) y z ha
    obtain ⟨T, ht, hc, hs⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hy)
    exact ⟨a, U, interior T, V, hU, isOpen_interior, hV, mem_interior_iff_mem_nhds.mpr ht, hz,
      (closure_minimal interior_subset hc).trans hs, h⟩
  choose a U U' V hU hU' hV hy hz hs h using hp
  choose T hT using fun z => hK.elim_finite_subcover (fun y => U' y z)
    (fun y => hU' y z) (fun y _ => mem_iUnion.mpr ⟨y, hy y z⟩)
  let D (z : Z) := ⋂ y ∈ T z, V y z
  have hD (z : Z) : IsOpen (D z) := isOpen_biInter_finset fun _ _ => hV _ _
  obtain ⟨E, he, hE, hf, hd⟩ := precise_refinement D hD
    (iUnion_eq_univ_iff.mpr fun z => ⟨z, mem_iInter₂.mpr fun _ _ => hz _ _⟩)
  obtain ⟨π, hπ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ E he hE.ge
  let R (i : Σ z, ↥(T z)) := U i.2.1 i.1 ×ˢ E i.1
  let R' (i : Σ z, ↥(T z)) := U' i.2.1 i.1 ×ˢ {z | 0 < π i.1 z}
  have hl : LocallyFinite R := by
    intro x
    obtain ⟨M, hm, hmf⟩ := hf x.2
    refine ⟨univ ×ˢ M, prod_mem_nhds univ_mem hm,
      (hmf.biUnion fun z _ => finite_range (Sigma.mk z)).subset ?_⟩
    rintro ⟨z, y⟩ ⟨w, ⟨-, hw⟩, -, hwm⟩
    exact mem_iUnion₂.mpr ⟨z, ⟨w.2, hw, hwm⟩, mem_range_self y⟩
  have hr (i : Σ z, ↥(T z)) : closure (R' i) ⊆ R i := by
    unfold R' R
    rw [closure_prod_eq]
    exact Set.prod_mono (hs _ _) ((closure_mono fun _ hx => (show 0 < π i.1 _ from hx).ne').trans
      (hπ i.1))
  have hl' : LocallyFinite R' := hl.subset fun i => subset_closure.trans (hr i)
  refine ⟨_, R, ⋃ i, R' i, fun _ => (hU _ _).prod (he _), hl, ?_,
    isOpen_iUnion fun _ => (hU' _ _).prod (isOpen_lt continuous_const (π _).continuous), ?_, ?_⟩
  · rintro ⟨z, y, hyt⟩
    exact ⟨a y z, (Set.prod_mono Subset.rfl ((hd z).trans (iInter₂_subset y hyt))).trans (h y z)⟩
  · rw [hl'.closure_iUnion]
    exact iUnion_mono hr
  · rintro ⟨y, z⟩ ⟨hyk, -⟩
    obtain ⟨b, hb⟩ := π.exists_pos (mem_univ z)
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.mp (hT b hyk)
    exact mem_iUnion.mpr ⟨⟨b, c, hc⟩, hyc, hb⟩

/-- Product lemma for the Milnor model of the Borel construction. -/
theorem paracompact_prod [RegularSpace Y] [SigmaCompactSpace Y] [T2Space Z]
    [ParacompactSpace Z] : ParacompactSpace (Y × Z) := by
  refine ⟨fun α s ho hu => layers s ?_⟩
  choose ι R W hR hl hr hW hc hw using fun n =>
    cover_slice s ho hu (isCompact_compactCovering Y n)
  refine ⟨ι, R, W, hR, hl, hr, hW, hc, iUnion_eq_univ_iff.mpr (fun x => ?_)⟩
  obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp (iUnion_compactCovering Y) x.1
  exact ⟨n, hw n ⟨hn, mem_univ _⟩⟩

end TopComb.Lashof
