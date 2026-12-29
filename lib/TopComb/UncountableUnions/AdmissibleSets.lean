module

public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.Lemmas
import Mathlib.Order.Zorn
import Mathlib.Data.Set.Pairwise.Lattice

/-!
# Unions of admissible sets and Vitali spaces

A subset of a topological space is *admissible* if it lies in the closure of its interior. The union
of an arbitrary family of admissible sets differs from an open set by a nowhere dense set; in
particular it has the Baire property.

A family of sets is *countably approximable* if the union of a countable subfamily contains its
union up to a meagre set. Every family of admissible sets is countably approximable if and only if
the space satisfies the Suslin condition outside a meagre set, and also if and only if it is a
*Vitali space*: every Vitali covering of a set by admissible sets has a countable disjoint
subfamily that covers the set up to a meagre set.

## Main results

* `isOpenModNowhereDense_sUnion`, `baireMeasurableSet_sUnion`: unions of admissible sets.
* `exists_pairwiseDisjoint_isNowhereDense_sdiff`: a Vitali covering of a set by admissible sets has
  a disjoint subfamily that covers the set up to a nowhere dense set.
* `isMeagre_sUnion_of_isOpen`: the Banach category theorem, a union of open meagre sets is meagre.
* `exists_baireKernel`: every topological space is the disjoint union of an open Baire subspace and
  a closed meagre set.
* `almostSuslin_tfae`: three descriptions of the Suslin condition outside a meagre set.
* `vitaliSpace_tfae`: the characterization of Vitali spaces.

## References

* M. Balcerzak, A. Kharazishvili, *On uncountable unions and intersections of measurable sets*,
  Georgian Math. J. 6 (1999), 201–212.
* J. C. Oxtoby, *Measure and category*, Springer, 1980, Theorem 16.1.
-/

@[expose] public section

open Set Topology

namespace TopComb.UncountableUnions

variable {X : Type*} [TopologicalSpace X] {s : Set X} {𝓕 𝓥 𝓦 : Set (Set X)}

/-- A set is admissible if it is contained in the closure of its interior. -/
def IsAdmissible (s : Set X) : Prop := s ⊆ closure (interior s)

/-- The set `s` differs from an open set by a nowhere dense set. -/
def IsOpenModNowhereDense (s : Set X) : Prop := ∃ U, IsOpen U ∧ IsNowhereDense (symmDiff s U)

/-- Open sets are admissible. -/
theorem _root_.IsOpen.isAdmissible (hs : IsOpen s) : IsAdmissible s := by
  rw [IsAdmissible, hs.interior_eq]
  exact subset_closure

/-- Regular closed sets are admissible. -/
theorem isAdmissible_of_closure_interior_eq (hs : closure (interior s) = s) : IsAdmissible s :=
  hs.ge

/-- A set between an open set and its closure differs from the open set by a nowhere dense set. -/
theorem isNowhereDense_sdiff_of_subset_closure {U : Set X} (hU : IsOpen U) (h : s ⊆ closure U) :
    IsNowhereDense (s \ U) := by
  refine IsNowhereDense.mono (sdiff_subset_sdiff_left h) ?_
  rw [← hU.frontier_eq, isClosed_frontier.isNowhereDense_iff, ← frontier_compl]
  exact interior_frontier hU.isClosed_compl

/-- The union of a family of admissible sets is the union of the interiors and of a nowhere dense
set. -/
theorem isNowhereDense_sUnion_sdiff_interiors (h𝓕 : ∀ s ∈ 𝓕, IsAdmissible s) :
    IsNowhereDense (⋃₀ 𝓕 \ ⋃ s ∈ 𝓕, interior s) :=
  isNowhereDense_sdiff_of_subset_closure (isOpen_biUnion fun _ _ ↦ isOpen_interior) <|
    sUnion_subset fun s hs ↦ (h𝓕 s hs).trans <| closure_mono <|
      subset_biUnion_of_mem (u := fun s ↦ interior s) hs

/-- **Unions of admissible sets** (M. Balcerzak, A. Kharazishvili, *On uncountable unions and
intersections of measurable sets*, Theorem 2.1): in an arbitrary topological space, the union of a
family of admissible sets differs from an open set by a nowhere dense set. -/
theorem isOpenModNowhereDense_sUnion (h𝓕 : ∀ s ∈ 𝓕, IsAdmissible s) :
    IsOpenModNowhereDense (⋃₀ 𝓕) := by
  refine ⟨⋃ s ∈ 𝓕, interior s, isOpen_biUnion fun _ _ ↦ isOpen_interior, ?_⟩
  have : (⋃ s ∈ 𝓕, interior s) ⊆ ⋃₀ 𝓕 := by
    rw [sUnion_eq_biUnion]
    exact iUnion₂_mono fun s _ ↦ interior_subset
  rw [symmDiff_of_ge this]
  exact isNowhereDense_sUnion_sdiff_interiors h𝓕

/-- A set that differs from an open set by a nowhere dense set has the Baire property. -/
theorem IsOpenModNowhereDense.baireMeasurableSet (h : IsOpenModNowhereDense s) :
    BaireMeasurableSet s := by
  obtain ⟨U, hU, hs⟩ := h
  have : s = symmDiff (symmDiff s U) U := by simp
  rw [this, Set.symmDiff_def]
  have h1 := hs.isMeagre.baireMeasurableSet
  exact (h1.diff hU.baireMeasurableSet).union (hU.baireMeasurableSet.diff h1)

/-- **Unions of admissible sets have the Baire property** (M. Balcerzak, A. Kharazishvili,
*On uncountable unions and intersections of measurable sets*, Theorem 2.1, second assertion). -/
theorem baireMeasurableSet_sUnion (h𝓕 : ∀ s ∈ 𝓕, IsAdmissible s) :
    BaireMeasurableSet (⋃₀ 𝓕) :=
  (isOpenModNowhereDense_sUnion h𝓕).baireMeasurableSet

/-! ### Vitali coverings -/

/-- The family `𝓥` is a Vitali covering of `s`: every point of `s` lies in members of `𝓥` that are
contained in a given neighbourhood of the point. -/
def IsVitaliCovering (𝓥 : Set (Set X)) (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓥, x ∈ V ∧ V ⊆ U

/-- **Disjoint subfamilies of Vitali coverings** (M. Balcerzak, A. Kharazishvili, *On uncountable
unions and intersections of measurable sets*, Lemma 4.3): a Vitali covering of `s` by admissible
sets has a disjoint subfamily that covers `s` up to a nowhere dense set. -/
theorem exists_pairwiseDisjoint_isNowhereDense_sdiff (h𝓥 : ∀ V ∈ 𝓥, IsAdmissible V)
    (hs : IsVitaliCovering 𝓥 s) :
    ∃ 𝓦 ⊆ 𝓥, 𝓦.PairwiseDisjoint id ∧ IsNowhereDense (s \ ⋃₀ 𝓦) := by
  obtain ⟨𝓦, hmax⟩ := zorn_subset {𝓦 : Set (Set X) | 𝓦 ⊆ 𝓥 ∧ 𝓦.PairwiseDisjoint id}
    fun c hc hchain ↦ ⟨⋃₀ c, ⟨sUnion_subset fun 𝓦 h ↦ (hc h).1,
      (pairwiseDisjoint_sUnion hchain.directedOn).2 fun 𝓦 h ↦ (hc h).2⟩,
      fun 𝓦 h ↦ subset_sUnion_of_mem h⟩
  obtain ⟨h𝓦, hdisj⟩ := hmax.prop
  refine ⟨𝓦, h𝓦, hdisj, isNowhereDense_iff_disjoint.2 <| Set.disjoint_left.2 fun x hx hxU ↦ ?_⟩
  set U := interior (closure (s \ ⋃₀ 𝓦)) with hU
  -- The open set `U` is disjoint from the members of the maximal family.
  have key : ∀ W ∈ 𝓦, Disjoint U W := by
    intro W hW
    refine Disjoint.mono_right (h𝓥 W (h𝓦 hW)) (Disjoint.closure_right ?_ isOpen_interior)
    refine Set.disjoint_left.2 fun y hy hyW ↦ ?_
    obtain ⟨z, hzW, hz⟩ := mem_closure_iff.1 (interior_subset hy) _ isOpen_interior hyW
    exact hz.2 ⟨W, hW, interior_subset hzW⟩
  obtain ⟨V, hV, hxV, hVU⟩ := hs x hx.1 U (isOpen_interior.mem_nhds hxU)
  have hins : insert V 𝓦 ∈ {𝓦 : Set (Set X) | 𝓦 ⊆ 𝓥 ∧ 𝓦.PairwiseDisjoint id} :=
    ⟨insert_subset hV h𝓦, hdisj.insert fun W hW _ ↦ (key W hW).mono_left hVU⟩
  exact hx.2 ⟨V, hmax.le_of_ge hins (subset_insert _ _) (mem_insert _ _), hxV⟩

/-- **The Banach category theorem** (J. C. Oxtoby, *Measure and category*, Theorem 16.1): the union
of an arbitrary family of open meagre sets is meagre. -/
theorem isMeagre_sUnion_of_isOpen (ho : ∀ U ∈ 𝓕, IsOpen U) (hm : ∀ U ∈ 𝓕, IsMeagre U) :
    IsMeagre (⋃₀ 𝓕) := by
  -- Choose a maximal disjoint family of open sets that are contained in members of `𝓕`.
  obtain ⟨𝓦, h𝓦, hdisj, hnwd⟩ := exists_pairwiseDisjoint_isNowhereDense_sdiff
    (𝓥 := {V | IsOpen V ∧ ∃ U ∈ 𝓕, V ⊆ U}) (s := ⋃₀ 𝓕) (fun V hV ↦ hV.1.isAdmissible) <| by
      rintro x ⟨U, hU, hxU⟩ N hN
      exact ⟨interior N ∩ U, ⟨isOpen_interior.inter (ho U hU), U, hU, inter_subset_right⟩,
        ⟨mem_interior_iff_mem_nhds.2 hN, hxU⟩, inter_subset_left.trans interior_subset⟩
  have hW : ∀ W : 𝓦, ∃ N : ℕ → Set X, (∀ n, IsNowhereDense (N n)) ∧ (W : Set X) ⊆ ⋃ n, N n := by
    rintro ⟨W, hW⟩
    obtain ⟨-, U, hU, hWU⟩ := h𝓦 hW
    obtain ⟨S, hS, hc, hsub⟩ := isMeagre_iff_countable_union_isNowhereDense.1 ((hm U hU).mono hWU)
    obtain rfl | hne := S.eq_empty_or_nonempty
    · exact ⟨fun _ ↦ ∅, fun _ ↦ by simp [IsNowhereDense], by simpa using hsub⟩
    · obtain ⟨N, rfl⟩ := hc.exists_eq_range hne
      exact ⟨N, fun n ↦ hS _ (mem_range_self n), by simpa [sUnion_range] using hsub⟩
  choose N hN hWN using hW
  -- The `n`-th nowhere dense sets of the disjoint open sets have a nowhere dense union.
  have hunion : ∀ n, IsNowhereDense (⋃ W : 𝓦, (W : Set X) ∩ N W n) := by
    intro n
    rw [isNowhereDense_iff_forall_notMem_nhds]
    intro x hx hcl
    obtain ⟨W, hxW, hxN⟩ := mem_iUnion.1 hx
    refine isNowhereDense_iff_forall_notMem_nhds.1 (hN W n) x hxN ?_
    filter_upwards [hcl, (h𝓦 W.2).1.mem_nhds hxW] with y hy hyW
    refine mem_closure_iff.2 fun O hO hyO ↦ ?_
    obtain ⟨z, ⟨hzO, hzW⟩, hz⟩ := mem_closure_iff.1 hy _ (hO.inter (h𝓦 W.2).1) ⟨hyO, hyW⟩
    obtain ⟨W', hzW', hzN⟩ := mem_iUnion.1 hz
    obtain rfl : W = W' := Subtype.ext <| by_contra fun hne ↦
      Set.disjoint_left.1 (hdisj W.2 W'.2 hne) hzW hzW'
    exact ⟨z, hzO, hzN⟩
  refine IsMeagre.mono ?_ (hnwd.isMeagre.union (isMeagre_iUnion fun n ↦ (hunion n).isMeagre))
  intro x hx
  by_cases hxW : x ∈ ⋃₀ 𝓦
  · obtain ⟨W, hW, hxW⟩ := hxW
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hWN ⟨W, hW⟩ hxW)
    exact .inr (mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨⟨W, hW⟩, hxW, hn⟩⟩)
  · exact .inl ⟨hx, hxW⟩

/-! ### The Baire kernel -/

/-- An open subspace of `X` is a Baire space if none of its nonempty open subsets is meagre in
`X`. -/
theorem baireSpace_of_forall_not_isMeagre (h : ∀ U ⊆ s, IsOpen U → U.Nonempty → ¬ IsMeagre U)
    (hs : IsOpen s) : BaireSpace s := by
  refine ⟨fun f ho hd ↦ dense_iff_inter_open.2 fun V hV hne ↦ ?_⟩
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  refine h _ (Subtype.coe_image_subset s V) (hs.isOpenMap_subtype_val V hV) (hne.image _) ?_
  have hm : IsMeagre (⋃ n, (f n)ᶜ) := isMeagre_iUnion fun n ↦
    ((isClosed_isNowhereDense_iff_compl (s := (f n)ᶜ)).2 (by simpa using ⟨ho n, hd n⟩)).2.isMeagre
  refine IsMeagre.image_val (hm.mono ?_)
  intro x hx
  rw [← compl_iInter]
  exact fun hx' ↦ (hempty ▸ (⟨hx, hx'⟩ : x ∈ V ∩ ⋂ n, f n) : x ∈ (∅ : Set s))

/-- **The Baire kernel** (M. Balcerzak, A. Kharazishvili, *On uncountable unions and intersections
of measurable sets*, Lemma 4.1): every topological space is the disjoint union of an open Baire
subspace `s` and a closed meagre set, the complement of `s`. -/
theorem exists_baireKernel (X : Type*) [TopologicalSpace X] :
    ∃ s : Set X, IsOpen s ∧ BaireSpace s ∧ IsMeagre sᶜ := by
  set G : Set X := ⋃₀ {U | IsOpen U ∧ IsMeagre U}
  have hG : IsOpen G := isOpen_sUnion fun U hU ↦ hU.1
  have hGm : IsMeagre G := isMeagre_sUnion_of_isOpen (fun U hU ↦ hU.1) fun U hU ↦ hU.2
  have hcl : IsMeagre (closure G) :=
    (hGm.union (isNowhereDense_sdiff_of_subset_closure hG subset_rfl).isMeagre).mono
      fun x hx ↦ by by_cases h : x ∈ G <;> simp [h, hx]
  refine ⟨(closure G)ᶜ, isClosed_closure.isOpen_compl, baireSpace_of_forall_not_isMeagre
    (fun U hU ho ⟨x, hx⟩ hm ↦ hU hx (subset_closure ⟨U, ⟨ho, hm⟩, hx⟩))
    isClosed_closure.isOpen_compl, by rwa [compl_compl]⟩

/-! ### The Suslin condition and Vitali spaces -/

/-- The Suslin condition (countable chain condition): every disjoint family of nonempty open sets
is countable. -/
def SuslinCondition (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝓤 : Set (Set X), (∀ U ∈ 𝓤, IsOpen U ∧ U.Nonempty) → 𝓤.PairwiseDisjoint id → 𝓤.Countable

/-- The space `X` almost satisfies the Suslin condition: the complement of a meagre set satisfies
it. -/
def AlmostSuslin (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ Z : Set X, IsMeagre Z ∧ SuslinCondition ↥Zᶜ

/-- The family `𝓕` is countably approximable: a countable subfamily has the same union up to a
meagre set. -/
def IsCountablyApproximable (𝓕 : Set (Set X)) : Prop :=
  ∃ 𝓖 ⊆ 𝓕, 𝓖.Countable ∧ IsMeagre (⋃₀ 𝓕 \ ⋃₀ 𝓖)

/-- A Vitali space: every Vitali covering of a set `s` by admissible sets has a countable disjoint
subfamily that covers `s` up to a meagre set. -/
def IsVitaliSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (s : Set X) (𝓥 : Set (Set X)), (∀ V ∈ 𝓥, IsAdmissible V) → IsVitaliCovering 𝓥 s →
    ∃ 𝓦 ⊆ 𝓥, 𝓦.Countable ∧ 𝓦.PairwiseDisjoint id ∧ IsMeagre (s \ ⋃₀ 𝓦)

/-- Separable spaces satisfy the Suslin condition. -/
theorem suslinCondition_of_separableSpace [TopologicalSpace.SeparableSpace X] :
    SuslinCondition X :=
  fun _ h𝓤 hdisj ↦ hdisj.countable_of_isOpen (fun U hU ↦ (h𝓤 U hU).1) fun U hU ↦ (h𝓤 U hU).2

/-- If the complement of `Z` satisfies the Suslin condition, then only countably many members of a
disjoint family of sets have an interior that is not contained in `Z`. -/
theorem countable_of_suslinCondition_compl {Z : Set X} (hZ : SuslinCondition ↥Zᶜ)
    (hdisj : 𝓕.PairwiseDisjoint id) : {s ∈ 𝓕 | ¬ interior s ⊆ Z}.Countable := by
  have hne : ∀ s ∈ {s ∈ 𝓕 | ¬ interior s ⊆ Z},
      ((↑) ⁻¹' interior s : Set ↥Zᶜ).Nonempty := by
    rintro s ⟨-, hs⟩
    obtain ⟨x, hx, hxZ⟩ := not_subset.1 hs
    exact ⟨⟨x, hxZ⟩, hx⟩
  have hd : ∀ s ∈ {s ∈ 𝓕 | ¬ interior s ⊆ Z}, ∀ t ∈ {s ∈ 𝓕 | ¬ interior s ⊆ Z}, s ≠ t →
      Disjoint ((↑) ⁻¹' interior s : Set ↥Zᶜ) ((↑) ⁻¹' interior t) := fun s hs t ht hst ↦
    ((hdisj hs.1 ht.1 hst).mono interior_subset interior_subset).preimage _
  refine countable_of_injective_of_countable_image
    (f := fun s ↦ ((↑) ⁻¹' interior s : Set ↥Zᶜ)) (fun s hs t ht hst ↦ ?_) (hZ _ ?_ ?_)
  · by_contra h
    have := hd s hs t ht h
    simp only at hst
    rw [hst, disjoint_self] at this
    exact (hne t ht).ne_empty this
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨isOpen_interior.preimage continuous_subtype_val, hne s hs⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
    exact hd s hs t ht fun h ↦ hst (h ▸ rfl)

/-- **The Suslin condition outside a meagre set** (M. Balcerzak, A. Kharazishvili, *On uncountable
unions and intersections of measurable sets*, Lemma 4.2). Let `s` be a Baire kernel of `X`, that is,
an open Baire subspace with a meagre complement. The following are equivalent: `X` almost satisfies
the Suslin condition; `s` satisfies the Suslin condition; every disjoint family of open sets is
countably approximable. -/
theorem almostSuslin_tfae (ho : IsOpen s) (hb : BaireSpace s) (hm : IsMeagre sᶜ) :
    List.TFAE [AlmostSuslin X, SuslinCondition s,
      ∀ 𝓕 : Set (Set X), (∀ U ∈ 𝓕, IsOpen U) → 𝓕.PairwiseDisjoint id →
        IsCountablyApproximable 𝓕] := by
  tfae_have 2 → 1 := fun h ↦ ⟨sᶜ, hm, by rwa [compl_compl]⟩
  tfae_have 1 → 3 := by
    rintro ⟨Z, hZ, hS⟩ 𝓕 hopen hdisj
    refine ⟨_, sep_subset _ _, countable_of_suslinCondition_compl hS hdisj, hZ.mono ?_⟩
    rintro x ⟨⟨U, hU, hxU⟩, hx⟩
    by_contra hxZ
    exact hx ⟨U, ⟨hU, fun h ↦ hxZ (h (by rwa [(hopen U hU).interior_eq]))⟩, hxU⟩
  tfae_have 3 → 2 := by
    intro h 𝓤 h𝓤 hdisj
    have hinj : InjOn (fun U : Set s ↦ ((↑) '' U : Set X)) 𝓤 :=
      (Subtype.val_injective.image_injective).injOn
    obtain ⟨𝓖, h𝓖, hc, hmeagre⟩ := h ((fun U : Set s ↦ ((↑) '' U : Set X)) '' 𝓤)
      (by
        rintro _ ⟨U, hU, rfl⟩
        exact ho.isOpenMap_subtype_val U (h𝓤 U hU).1)
      (by
        rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩ hUV
        exact (disjoint_image_iff Subtype.val_injective).2
          (hdisj hU hV fun h ↦ hUV (h ▸ rfl)))
    refine countable_of_injective_of_countable_image hinj (hc.mono ?_)
    rintro _ ⟨U, hU, rfl⟩
    by_contra hUG
    refine not_isMeagre_of_isOpen (h𝓤 U hU).1 (h𝓤 U hU).2 ?_
    refine IsMeagre.mono ?_
      (hmeagre.preimage_of_isOpenMap continuous_subtype_val ho.isOpenMap_subtype_val)
    intro x hx
    refine ⟨⟨_, ⟨U, hU, rfl⟩, mem_image_of_mem _ hx⟩, ?_⟩
    rintro ⟨V', hV', hxV⟩
    obtain ⟨V, hV, rfl⟩ := h𝓖 hV'
    obtain ⟨y, hy, hyx⟩ := hxV
    obtain rfl := Subtype.ext hyx
    have hne : U ≠ V := by rintro rfl; exact hUG hV'
    exact Set.disjoint_left.1 (hdisj hU hV hne) hx hy
  tfae_finish

/-- **Characterization of Vitali spaces** (M. Balcerzak, A. Kharazishvili, *On uncountable unions
and intersections of measurable sets*, Theorem 4.1). For a topological space the following are
equivalent: it almost satisfies the Suslin condition; it is a Vitali space; every family of
admissible sets is countably approximable. -/
theorem vitaliSpace_tfae (X : Type*) [TopologicalSpace X] :
    List.TFAE [AlmostSuslin X, IsVitaliSpace X,
      ∀ 𝓕 : Set (Set X), (∀ s ∈ 𝓕, IsAdmissible s) → IsCountablyApproximable 𝓕] := by
  tfae_have 1 → 2 := by
    rintro ⟨Z, hZ, hS⟩ s 𝓥 h𝓥 hs
    obtain ⟨𝓦, h𝓦, hdisj, hnwd⟩ := exists_pairwiseDisjoint_isNowhereDense_sdiff h𝓥 hs
    refine ⟨_, (sep_subset _ _).trans h𝓦, countable_of_suslinCondition_compl hS hdisj,
      hdisj.subset (sep_subset _ _), ?_⟩
    refine ((hnwd.isMeagre.union hZ).union (isNowhereDense_sUnion_sdiff_interiors
      fun V hV ↦ h𝓥 V (h𝓦 hV)).isMeagre).mono ?_
    rintro x ⟨hxs, hx⟩
    by_cases hx𝓦 : x ∈ ⋃₀ 𝓦
    · by_cases hxi : x ∈ ⋃ s ∈ 𝓦, interior s
      · obtain ⟨W, hW, hxW⟩ := mem_iUnion₂.1 hxi
        refine .inl (.inr (by_contra fun hxZ ↦ hx ⟨W, ⟨hW, fun h ↦ hxZ (h hxW)⟩, ?_⟩))
        exact interior_subset hxW
      · exact .inr ⟨hx𝓦, hxi⟩
    · exact .inl (.inl ⟨hxs, hx𝓦⟩)
  tfae_have 2 → 3 := by
    intro h 𝓕 h𝓕
    obtain ⟨𝓦, h𝓦, hc, -, hm⟩ := h (⋃ s ∈ 𝓕, interior s) {V | IsOpen V ∧ ∃ s ∈ 𝓕, V ⊆ interior s}
      (fun V hV ↦ hV.1.isAdmissible) <| by
        rintro x hx N hN
        obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
        exact ⟨interior N ∩ interior s, ⟨isOpen_interior.inter isOpen_interior, s, hs,
          inter_subset_right⟩, ⟨mem_interior_iff_mem_nhds.2 hN, hxs⟩,
          inter_subset_left.trans interior_subset⟩
    choose! F hF hWF using fun W (hW : W ∈ 𝓦) ↦ (h𝓦 hW).2
    refine ⟨F '' 𝓦, by rintro _ ⟨W, hW, rfl⟩; exact hF W hW, hc.image _, ?_⟩
    refine (hm.union (isNowhereDense_sUnion_sdiff_interiors h𝓕).isMeagre).mono ?_
    rintro x ⟨hx, hx'⟩
    by_cases hxi : x ∈ ⋃ s ∈ 𝓕, interior s
    · refine .inl ⟨hxi, ?_⟩
      rintro ⟨W, hW, hxW⟩
      exact hx' ⟨F W, mem_image_of_mem F hW, interior_subset (hWF W hW hxW)⟩
    · exact .inr ⟨hx, hxi⟩
  tfae_have 3 → 1 := by
    intro h
    obtain ⟨s, ho, hb, hm⟩ := exists_baireKernel X
    have h31 := (almostSuslin_tfae ho hb hm).out 3 1
    exact h31.1 fun 𝓕 hopen _ ↦ h 𝓕 fun U hU ↦ (hopen U hU).isAdmissible
  tfae_finish

/-- Separable spaces are Vitali spaces. -/
theorem isVitaliSpace_of_separableSpace [TopologicalSpace.SeparableSpace X] :
    IsVitaliSpace X := by
  have h12 := (vitaliSpace_tfae X).out 1 2
  refine h12.1 ⟨∅, .empty, ?_⟩
  have : TopologicalSpace.SeparableSpace ↥(∅ : Set X)ᶜ :=
    (Homeomorph.setCongr (compl_empty (α := X)) |>.trans (Homeomorph.Set.univ X)).symm
      |>.isQuotientMap.separableSpace
  exact suslinCondition_of_separableSpace

end TopComb.UncountableUnions
