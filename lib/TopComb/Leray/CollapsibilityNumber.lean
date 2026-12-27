module

public import TopComb.Leray.Collapsible

/-!
# Collapsibility numbers

The collapsibility number `C(S)` of a complex `S` is the least `d` such that `S` is `d`-collapsible.
It is at least the Leray number (Wegner). This file contains the standard tools for upper bounds.

* `TopComb.Leray.collapsibilityNumber S`: the collapsibility number as an element of `ℕ∞`, with
  `TopComb.Leray.collapsibilityNumber_le_iff` and
  `TopComb.Leray.lerayNumber_le_collapsibilityNumber`;
* `TopComb.Leray.isCollapsible_of_card_le`: `C(S) ≤ d` if all faces of the finite complex `S` have
  at most `d` elements;
* `TopComb.Leray.IsCollapsible.of_vertexDeletion_of_link`: **`C(S) ≤ max (C(S ∖ v)) (C(lk v) + 1)`**
  for every vertex `v` (Tancer);
* `TopComb.Leray.isCollapsible_iff_deletion`: a complex that is a join with the simplex on `U` has
  the same collapsibility number as its part outside `U`; for one vertex this is
  `TopComb.Leray.isCollapsible_iff_vertexDeletion_of_cone` (Tancer);
* `TopComb.Leray.IsCollapsible.of_sequence`: the iteration of the vertex step along the vertices of
  a face;
* `TopComb.Leray.IsCollapsible.of_partitions`, `TopComb.Leray.IsCollapsible.of_partitions_of_cone`:
  the iteration over the vertices of a set `B`, where each vertex is deleted or replaced by its
  link;
* `TopComb.Leray.IsCollapsible.link`: `C(lk σ) ≤ C(S)` (Khmelnitsky);
* `TopComb.Leray.isCollapsible_image_iff`, `TopComb.Leray.isCollapsible_setOf_image_mem_iff`:
  injective maps of the vertices preserve collapsibility.

## References

* M. Kim, A. Lew, *Complexes of graphs with bounded independence number*, arXiv:1912.12605,
  Section 3.
* M. Tancer, *Strong d-collapsibility*, Contrib. Discrete Math. 6 (2011), 32–35.
-/

@[expose] public section

noncomputable section

open Finset TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*}

/-! ### The collapsibility number -/

/-- The **collapsibility number** of `S`: the least `d` such that `S` is `d`-collapsible, and `⊤` if
there is no such `d`. -/
def collapsibilityNumber (S : Set (Finset α)) : ℕ∞ := ⨅ (d : ℕ) (_ : IsCollapsible d S), (d : ℕ∞)

theorem collapsibilityNumber_le_iff {S : Set (Finset α)} {d : ℕ} :
    collapsibilityNumber S ≤ d ↔ IsCollapsible d S := by
  refine ⟨fun h => ?_, fun h => iInf₂_le d h⟩
  by_contra hd
  have h1 : ((d + 1 : ℕ) : ℕ∞) ≤ collapsibilityNumber S := le_iInf₂ fun d' h' => by
    by_contra hlt
    exact hd (h'.mono (by have := not_le.1 hlt; norm_cast at this; omega))
  have := h1.trans h
  norm_cast at this
  omega

theorem IsCollapsible.collapsibilityNumber_le {S : Set (Finset α)} {d : ℕ}
    (h : IsCollapsible d S) : collapsibilityNumber S ≤ d := collapsibilityNumber_le_iff.2 h

theorem exists_collapsibilityNumber_eq {S : Set (Finset α)} (h : collapsibilityNumber S ≠ ⊤) :
    ∃ d : ℕ, collapsibilityNumber S = d ∧ IsCollapsible d S := by
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 h
  exact ⟨d, hd.symm, collapsibilityNumber_le_iff.1 hd.symm.le⟩

/-- Two complexes that are `d`-collapsible for the same numbers `d` have the same collapsibility
number. -/
theorem collapsibilityNumber_congr {β : Type*} {S : Set (Finset α)} {T : Set (Finset β)}
    (h : ∀ d, IsCollapsible d S ↔ IsCollapsible d T) :
    collapsibilityNumber S = collapsibilityNumber T := by
  simp only [collapsibilityNumber, h]

/-- **Wegner's inequality** `L(S) ≤ C(S)` between the Leray number and the collapsibility number
(Lemma 2.1 of arXiv:1912.12605). -/
theorem lerayNumber_le_collapsibilityNumber [LinearOrder α] (R : Type*) [CommRing R]
    {S : Set (Finset α)} (hS : IsLowerSet S) : lerayNumber R S ≤ collapsibilityNumber S :=
  le_iInf₂ fun _ hd => (hd.isLeray hS).lerayNumber_le

/-! ### Elementary properties -/

theorem isCollapsible_empty (d : ℕ) : IsCollapsible d (∅ : Set (Finset α)) :=
  Relation.ReflTransGen.refl

/-- A `d`-collapsible complex has finitely many faces. -/
theorem IsCollapsible.finite {d : ℕ} {S : Set (Finset α)} (h : IsCollapsible d S) : S.Finite := by
  classical
  unfold IsCollapsible at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Set.finite_empty
  | @head S S' hstep _ ih =>
    obtain ⟨σ, τ, -, -, -, hu, rfl⟩ := hstep
    refine (ih.union τ.powerset.finite_toSet).subset fun ρ hρ => ?_
    by_cases h : σ ⊆ ρ
    · exact .inr (mem_coe.2 (mem_powerset.2 (hu ρ hρ h)))
    · exact .inl ⟨hρ, h⟩

/-- **Collapsibility and dimension**: a finite complex whose faces have at most `d` elements is
`d`-collapsible, that is, `C(S) ≤ dim S + 1` (Lemma 3.8 of arXiv:1912.12605). -/
theorem isCollapsible_of_card_le {d : ℕ} {S : Set (Finset α)} (hfin : S.Finite)
    (h : ∀ s ∈ S, #s ≤ d) : IsCollapsible d S := by
  induction hn : S.ncard using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact isCollapsible_empty d
  obtain ⟨τ, hτ, hmax⟩ := hfin.exists_maximalFor card S hne
  have hτ' : ∀ ρ ∈ S, τ ⊆ ρ → ρ = τ := fun ρ hρ h1 =>
    (eq_of_subset_of_card_le h1 (hmax hρ (card_le_card h1))).symm
  have hsub : {ρ | ρ ∈ S ∧ ¬ τ ⊆ ρ} ⊂ S :=
    ⟨fun ρ hρ => hρ.1, fun hcon => (hcon hτ).2 Subset.rfl⟩
  exact Relation.ReflTransGen.head
    ⟨τ, τ, Subset.rfl, hτ, h τ hτ, fun ρ hρ h1 => (hτ' ρ hρ h1).subset, rfl⟩
    (ih _ (hn ▸ Set.ncard_lt_ncard hsub hfin) (hfin.subset hsub.1) (fun s hs => h s hs.1) rfl)

/-- A complex on finitely many vertices has a finite collapsibility number. -/
theorem collapsibilityNumber_ne_top [Finite α] (S : Set (Finset α)) :
    collapsibilityNumber S ≠ ⊤ := by
  have := Fintype.ofFinite α
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card α))
    (isCollapsible_of_card_le S.toFinite fun s _ => card_le_univ s).collapsibilityNumber_le

/-- The deletion of a set `U` of vertices: the faces of `S` that are disjoint from `U`. -/
def deletion (S : Set (Finset α)) (U : Finset α) : Set (Finset α) := {s | s ∈ S ∧ Disjoint s U}

theorem mem_deletion {S : Set (Finset α)} {U s : Finset α} :
    s ∈ deletion S U ↔ s ∈ S ∧ Disjoint s U := Iff.rfl

theorem isLowerSet_deletion {S : Set (Finset α)} (hS : IsLowerSet S) (U : Finset α) :
    IsLowerSet (deletion S U) := fun _ _ hba ha => ⟨hS hba ha.1, ha.2.mono_left hba⟩

theorem deletion_singleton (S : Set (Finset α)) (v : α) :
    deletion S {v} = vertexDeletion S v := by
  ext s
  rw [mem_vertexDeletion, mem_deletion, disjoint_singleton_right]

@[simp] theorem deletion_empty (S : Set (Finset α)) : deletion S ∅ = S := by
  ext s
  simp [mem_deletion]

theorem deletion_deletion [DecidableEq α] (S : Set (Finset α)) (U U' : Finset α) :
    deletion (deletion S U) U' = deletion S (U ∪ U') := by
  ext s
  simp only [mem_deletion, disjoint_union_right, and_assoc]

theorem deletion_induced [DecidableEq α] (S : Set (Finset α)) (W U : Finset α) :
    deletion (induced S W) U = induced S (W \ U) := by
  ext s
  simp only [mem_deletion, mem_induced, subset_sdiff, and_assoc]

/-- The part of a `d`-collapsible complex that is disjoint from a set `U` of vertices is
`d`-collapsible. -/
theorem IsCollapsible.deletion {d : ℕ} {S : Set (Finset α)} (hS : IsLowerSet S)
    (h : IsCollapsible d S) (U : Finset α) : IsCollapsible d (deletion S U) := by
  classical
  have h1 : Leray.deletion S U = Leray.induced S (h.finite.toFinset.biUnion id \ U) := by
    ext s
    refine and_congr_right fun hs => ?_
    rw [subset_sdiff, and_iff_right]
    exact subset_biUnion_of_mem id (h.finite.mem_toFinset.2 hs)
  rw [h1]
  exact h.induced hS _

theorem IsCollapsible.vertexDeletion {d : ℕ} {S : Set (Finset α)} (hS : IsLowerSet S)
    (h : IsCollapsible d S) (v : α) : IsCollapsible d (vertexDeletion S v) := by
  rw [← deletion_singleton]
  exact h.deletion hS {v}

section DecidableEq

variable [DecidableEq α]

/-! ### Joins with a simplex -/

/-- A complex that is the join of the simplex on `U` with a `d`-collapsible complex outside `U` is
`d`-collapsible. -/
theorem IsCollapsible.sdiff_mem {d : ℕ} {S : Set (Finset α)} {U : Finset α}
    (hSU : ∀ s ∈ S, Disjoint s U) (h : IsCollapsible d S) : IsCollapsible d {s | s \ U ∈ S} := by
  unfold IsCollapsible at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact isCollapsible_empty d
  | @head S S' hstep _ ih =>
    obtain ⟨σ, τ, hστ, hτ, hc, hu, rfl⟩ := hstep
    refine Relation.ReflTransGen.head ⟨σ, τ ∪ U, hστ.trans subset_union_left, ?_, hc,
      fun ρ hρ hσρ => ?_, ?_⟩ (ih fun s hs => hSU s hs.1)
    · change (τ ∪ U) \ U ∈ S
      rwa [union_sdiff_right, sdiff_eq_self_of_disjoint (hSU τ hτ)]
    · have h1 : σ ⊆ ρ \ U :=
        subset_sdiff.2 ⟨hσρ, (hSU τ hτ).mono_left hστ⟩
      exact fun x hx => mem_union.2 (or_iff_not_imp_right.2 fun hxU =>
        hu _ hρ h1 (mem_sdiff.2 ⟨hx, hxU⟩))
    · ext ρ
      simp only [Set.mem_ofPred_eq, subset_sdiff, and_iff_left ((hSU τ hτ).mono_left hστ)]

/-- **Joins with a simplex** (Lemma 3.3 of arXiv:1912.12605). Let `S` be the join of the simplex on
`U` with a complex outside `U`, that is, a set is a face if and only if its part outside `U` is a
face. Then `S` is `d`-collapsible if and only if its part outside `U` is. -/
theorem isCollapsible_iff_deletion {d : ℕ} {S : Set (Finset α)} (hS : IsLowerSet S)
    {U : Finset α} (hSU : ∀ s, s \ U ∈ S → s ∈ S) :
    IsCollapsible d S ↔ IsCollapsible d (deletion S U) := by
  refine ⟨fun h => h.deletion hS U, fun h => ?_⟩
  have h1 : {s | s \ U ∈ deletion S U} = S := by
    ext s
    exact ⟨fun hs => hSU s hs.1, fun hs => ⟨hS sdiff_subset hs, sdiff_disjoint⟩⟩
  rw [← h1]
  exact h.sdiff_mem fun s hs => hs.2

/-- The complex of all `s` such that `s ∪ A` is a face is the join of the link of `A` with the
simplex on `A`; it is `d`-collapsible if and only if the link is. -/
theorem isCollapsible_setOf_union_mem_iff {d : ℕ} {S : Set (Finset α)} (hS : IsLowerSet S)
    (A : Finset α) : IsCollapsible d {s | s ∪ A ∈ S} ↔ IsCollapsible d (link S A) := by
  rw [isCollapsible_iff_deletion (S := {s | s ∪ A ∈ S}) (U := A)
    (fun _ _ hba ha => hS (union_subset_union_left hba) ha) fun s hs => by simpa using hs]
  refine iff_of_eq (congrArg _ (Set.ext fun s => ?_))
  exact and_comm

/-- **Cones** (M. Tancer; Lemma 3.2 of arXiv:1912.12605): if `S` is a cone over the vertex `v`, then
`S` is `d`-collapsible if and only if the deletion of `v` is. -/
theorem isCollapsible_iff_vertexDeletion_of_cone {d : ℕ} {S : Set (Finset α)} (hS : IsLowerSet S)
    {v : α} (hv : ∀ s ∈ S, insert v s ∈ S) :
    IsCollapsible d S ↔ IsCollapsible d (vertexDeletion S v) := by
  rw [← deletion_singleton]
  refine isCollapsible_iff_deletion hS fun s hs => hS ?_ (hv _ hs)
  rw [sdiff_singleton_eq_erase]
  exact subset_insert_iff.2 Subset.rfl

/-! ### Deleting a vertex -/

/-- If the link of `v` is empty, then `v` is not a vertex of `S`. -/
theorem vertexDeletion_eq_of_link_eq_empty {S : Set (Finset α)} (hS : IsLowerSet S) {v : α}
    (h : link S {v} = ∅) : vertexDeletion S v = S := by
  refine Set.Subset.antisymm (fun s hs => hs.1) fun s hs => ⟨hs, fun hv => ?_⟩
  exact Set.eq_empty_iff_forall_notMem.1 h ∅
    ⟨disjoint_empty_left _, hS (union_subset (empty_subset s) (singleton_subset_iff.2 hv)) hs⟩

/-- **Deletion and link of a vertex** (M. Tancer; Lemma 3.1 of arXiv:1912.12605): if `S ∖ v` is
`d`-collapsible and the link of `v` is `k`-collapsible with `k + 1 ≤ d`, then `S` is
`d`-collapsible. In other words, `C(S) ≤ max (C(S ∖ v)) (C(lk v) + 1)`. -/
theorem IsCollapsible.of_vertexDeletion_of_link {d k : ℕ} {S : Set (Finset α)} (hS : IsLowerSet S)
    {v : α} (hkd : k + 1 ≤ d) (hdel : IsCollapsible d (Leray.vertexDeletion S v))
    (hlk : IsCollapsible k (link S {v})) : IsCollapsible d S := by
  -- a collapse of the link lifts to a collapse of the complex
  suffices key : ∀ L : Set (Finset α), IsCollapsible k L → ∀ S : Set (Finset α), IsLowerSet S →
      link S {v} = L →
      Relation.ReflTransGen (IsElementaryCollapse d) S (Leray.vertexDeletion S v) from
    (key _ hlk S hS rfl).trans hdel
  intro L hL
  unfold IsCollapsible at hL
  induction hL using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro S hS h
    rw [vertexDeletion_eq_of_link_eq_empty hS h]
  | @head L L' hstep _ ih =>
    rintro S hS rfl
    obtain ⟨σ, τ, hστ, hτ, hc, hu, rfl⟩ := hstep
    have hvσ : v ∉ σ := fun h => disjoint_singleton_right.1 hτ.1 (hστ h)
    have hc' : IsElementaryCollapse d S {ρ | ρ ∈ S ∧ ¬ insert v σ ⊆ ρ} := by
      refine ⟨insert v σ, insert v τ, insert_subset_insert v hστ, ?_,
        (card_insert_le v σ).trans (by omega), fun ρ hρ hσρ => ?_, rfl⟩
      · have := hτ.2
        rwa [union_comm, ← insert_eq] at this
      · have hv := hσρ (mem_insert_self v σ)
        refine subset_insert_iff.2 (hu _ ⟨disjoint_singleton_right.2 (notMem_erase v ρ), ?_⟩ ?_)
        · rwa [union_comm, ← insert_eq, insert_erase hv]
        · exact subset_erase.2 ⟨(subset_insert v σ).trans hσρ, hvσ⟩
    have hdel : Leray.vertexDeletion {ρ | ρ ∈ S ∧ ¬ insert v σ ⊆ ρ} v =
        Leray.vertexDeletion S v := by
      ext ρ
      simp only [mem_vertexDeletion, Set.mem_ofPred_eq, insert_subset_iff]
      tauto
    rw [← hdel]
    refine Relation.ReflTransGen.head hc' (ih _ (hc'.isLowerSet hS) ?_)
    ext ρ
    simp only [mem_link, Set.mem_ofPred_eq, disjoint_singleton_right, and_assoc]
    refine and_congr_right fun hv => and_congr_right fun _ => not_congr ?_
    rw [union_comm, ← insert_eq, insert_subset_insert_iff hvσ]

/-- `C(S) ≤ max (C(S ∖ v)) (C(lk v) + 1)` for every vertex `v` (M. Tancer; Lemma 3.1 of
arXiv:1912.12605). -/
theorem collapsibilityNumber_le_max {S : Set (Finset α)} (hS : IsLowerSet S) (v : α) :
    collapsibilityNumber S ≤
      max (collapsibilityNumber (vertexDeletion S v)) (collapsibilityNumber (link S {v}) + 1) := by
  by_cases h1 : collapsibilityNumber (vertexDeletion S v) = ⊤
  · simp [h1]
  by_cases h2 : collapsibilityNumber (link S {v}) = ⊤
  · simp [h2]
  obtain ⟨a, ha, hac⟩ := exists_collapsibilityNumber_eq h1
  obtain ⟨b, hb, hbc⟩ := exists_collapsibilityNumber_eq h2
  rw [ha, hb]
  have h3 : IsCollapsible (max a (b + 1)) S :=
    .of_vertexDeletion_of_link hS (le_max_right _ _) (hac.mono (le_max_left _ _)) hbc
  exact_mod_cast h3.collapsibilityNumber_le

/-- The link of a set with one more vertex is a link in the link. -/
theorem link_link_singleton (S : Set (Finset α)) {v : α} {σ : Finset α} (hv : v ∉ σ) :
    link (link S σ) {v} = link S (insert v σ) := by
  ext s
  simp only [mem_link, disjoint_insert_right, disjoint_singleton_right, disjoint_union_left,
    disjoint_singleton_left, hv, not_false_eq_true, and_true, union_assoc, ← insert_eq, and_assoc]

theorem link_deletion {S : Set (Finset α)} {U σ : Finset α} (h : Disjoint σ U) :
    link (deletion S U) σ = deletion (link S σ) U := by
  ext s
  simp only [mem_link, mem_deletion, disjoint_union_left, and_iff_left h, and_assoc]

theorem link_vertexDeletion {S : Set (Finset α)} {v : α} {σ : Finset α} (hv : v ∉ σ) :
    link (vertexDeletion S v) σ = vertexDeletion (link S σ) v := by
  rw [← deletion_singleton, ← deletion_singleton,
    link_deletion (disjoint_singleton_right.2 hv)]

/-- **Deletions and links along the vertices of a face** (Lemma 3.4 of arXiv:1912.12605). Let
`v₀, …, v_{k-1}` be different vertices, `σᵢ = {v₀, …, v_{i-1}}` and `k ≤ d`. If
`C(lk(S ∖ vᵢ, σᵢ)) ≤ d - i` for `i < k` and `C(lk(S, σₖ)) ≤ d - k`, then `C(S) ≤ d`. -/
theorem IsCollapsible.of_sequence {d k : ℕ} {S : Set (Finset α)} (hS : IsLowerSet S) (v : ℕ → α)
    (hv : Set.InjOn v (Set.Iio k)) (hkd : k ≤ d)
    (h : ∀ i < k, IsCollapsible (d - i) (Leray.link (Leray.vertexDeletion S (v i))
      ((range i).image v)))
    (hk : IsCollapsible (d - k) (Leray.link S ((range k).image v))) : IsCollapsible d S := by
  suffices key : ∀ j ≤ k, IsCollapsible (d - (k - j)) (Leray.link S ((range (k - j)).image v)) by
    simpa using key k le_rfl
  intro j
  induction j with
  | zero => exact fun _ => hk
  | succ j ih =>
    intro hj
    obtain ⟨i, hi⟩ : ∃ i, k - j = i + 1 := ⟨k - j - 1, by omega⟩
    have hvi : v i ∉ (range i).image v := by
      simp only [mem_image, Finset.mem_range, not_exists, not_and]
      intro l hl hl'
      have := hv (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) hl'
      omega
    have h1 := ih (by omega)
    rw [hi, range_add_one, image_insert, ← link_link_singleton S hvi] at h1
    have h2 := h i (by omega)
    rw [link_vertexDeletion hvi] at h2
    rw [show k - (j + 1) = i by omega]
    exact .of_vertexDeletion_of_link (isLowerSet_link hS _) (by omega) h2 h1

/-! ### Links -/

/-- **Collapsibility of links** (Khmelnitsky; Proposition 3.7 of arXiv:1912.12605): the links of a
`d`-collapsible complex are `d`-collapsible, that is, `C(lk σ) ≤ C(S)`. -/
theorem IsCollapsible.link {d : ℕ} {S : Set (Finset α)} (h : IsCollapsible d S) (η : Finset α) :
    IsCollapsible d (link S η) := by
  unfold IsCollapsible at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have h0 : Leray.link (∅ : Set (Finset α)) η = ∅ :=
      Set.eq_empty_of_forall_notMem fun s hs => hs.2
    rw [h0]
    exact isCollapsible_empty d
  | @head S S' hstep _ ih =>
    obtain ⟨σ, τ, hστ, hτ, hc, hu, rfl⟩ := hstep
    have h0 : ∀ ρ : Finset α, σ ⊆ ρ ∪ η ↔ σ \ η ⊆ ρ := fun ρ => by
      rw [union_comm]
      exact sdiff_le_iff.symm
    have h1 : Leray.link {ρ | ρ ∈ S ∧ ¬ σ ⊆ ρ} η = {ρ | ρ ∈ Leray.link S η ∧ ¬ σ \ η ⊆ ρ} := by
      ext s
      simp only [mem_link, Set.mem_ofPred_eq, and_assoc, h0]
    by_cases hη : ∃ s ∈ Leray.link S η, σ \ η ⊆ s
    · obtain ⟨s, hs, hσs⟩ := hη
      have hητ : η ⊆ τ := subset_union_right.trans
        (hu _ hs.2 ((h0 s).2 hσs))
      refine Relation.ReflTransGen.head ⟨σ \ η, τ \ η, sdiff_subset_sdiff hστ Subset.rfl,
        ⟨sdiff_disjoint, ?_⟩, (card_le_card sdiff_subset).trans hc, fun ρ hρ hσρ => ?_, h1⟩ ih
      · rwa [sdiff_union_of_subset hητ]
      · refine subset_sdiff.2 ⟨subset_union_left.trans (hu _ hρ.2 ((h0 ρ).2 hσρ)), hρ.1⟩
    · have h2 : Leray.link {ρ | ρ ∈ S ∧ ¬ σ ⊆ ρ} η = Leray.link S η := by
        rw [h1]
        ext s
        exact ⟨fun hs => hs.1, fun hs => ⟨hs, fun h => hη ⟨s, hs, h⟩⟩⟩
      rwa [h2] at ih

theorem collapsibilityNumber_link_le (S : Set (Finset α)) (σ : Finset α) :
    collapsibilityNumber (link S σ) ≤ collapsibilityNumber S :=
  le_iInf₂ fun _ hd => (hd.link σ).collapsibilityNumber_le

end DecidableEq

theorem collapsibilityNumber_induced_le {S : Set (Finset α)} (hS : IsLowerSet S) (W : Finset α) :
    collapsibilityNumber (induced S W) ≤ collapsibilityNumber S :=
  le_iInf₂ fun _ hd => (hd.induced hS W).collapsibilityNumber_le

/-! ### Partitions of a set of vertices -/

section Partitions

variable [LinearOrder α]

/-- **Deletions and links for the vertices of a set** (Lemma 3.6 of arXiv:1912.12605). Let `B` be a
finite set of vertices of `S`. Consider the faces `B₂ ⊆ B` of `S` with the following property, where
`B₁ = B ∖ B₂`: for all `v ∈ B₂`, the link of `{u ∈ B₂ | u < v}` in the deletion of
`{u ∈ B₁ | u < v}` is not a cone over `v`. If `C(lk(S ∖ B₁, B₂)) ≤ d - |B₂|` for all these `B₂`,
then `C(S) ≤ d`.
-/
theorem IsCollapsible.of_partitions_of_cone {d : ℕ} {S : Set (Finset α)} (hS : IsLowerSet S)
    (B : Finset α)
    (h : ∀ B₂ ⊆ B, B₂ ∈ S →
      (∀ v ∈ B₂, ∃ s ∈ Leray.link (Leray.deletion S {u ∈ B \ B₂ | u < v}) {u ∈ B₂ | u < v},
        insert v s ∉ Leray.link (Leray.deletion S {u ∈ B \ B₂ | u < v}) {u ∈ B₂ | u < v}) →
      ∃ k, k + #B₂ ≤ d ∧ IsCollapsible k (Leray.link (Leray.deletion S (B \ B₂)) B₂)) :
    IsCollapsible d S := by
  suffices key : S = ∅ ∨ ∃ k, k + 0 ≤ d ∧ IsCollapsible k S by
    rcases key with rfl | ⟨k, hk, hkS⟩
    · exact isCollapsible_empty d
    · exact hkS.mono (by omega)
  replace h : ∀ B₂ ⊆ B, B₂ ∈ S →
      (∀ v ∈ B₂, ∃ s ∈ Leray.link (Leray.deletion S {u ∈ B \ B₂ | u < v}) {u ∈ B₂ | u < v},
        insert v s ∉ Leray.link (Leray.deletion S {u ∈ B \ B₂ | u < v}) {u ∈ B₂ | u < v}) →
      ∃ k, k + #B₂ + 0 ≤ d ∧ IsCollapsible k (Leray.link (Leray.deletion S (B \ B₂)) B₂) := h
  generalize 0 = e at h ⊢
  induction B using Finset.induction_on_min generalizing S e with
  | empty =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · exact .inl rfl
    · obtain ⟨k, hk, hkS⟩ := h ∅ Subset.rfl (hS (empty_subset s) hs) (by simp)
      exact .inr ⟨k, by simpa using hk, by simpa using hkS⟩
  | insert a t ha ih =>
    have hat : a ∉ t := fun h => lt_irrefl a (ha a h)
    rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · exact .inl rfl
    refine .inr ?_
    -- the deletion of `a`
    have hdel : ∃ k, k + e ≤ d ∧ IsCollapsible k (Leray.deletion S {a}) := by
      refine (ih (isLowerSet_deletion hS {a}) e fun B₂ hB₂ hB₂S hB₂c => ?_).resolve_left
        (Set.nonempty_iff_ne_empty.1 ⟨∅, hS (empty_subset s) hs, disjoint_empty_left _⟩)
      have haB : a ∉ B₂ := fun h => hat (hB₂ h)
      have h1 : insert a t \ B₂ = {a} ∪ t \ B₂ := by
        rw [insert_sdiff_of_notMem _ haB, insert_eq]
      obtain ⟨k, hk, hkS⟩ := h B₂ (hB₂.trans (subset_insert a t)) hB₂S.1 fun v hv => by
        have h2 : {u ∈ insert a t \ B₂ | u < v} = {a} ∪ {u ∈ t \ B₂ | u < v} := by
          rw [h1, filter_union, filter_singleton, ite_eq_left (ha v (hB₂ hv))]
        rw [h2, ← deletion_deletion]
        exact hB₂c v hv
      refine ⟨k, hk, ?_⟩
      rwa [deletion_deletion, ← h1]
    by_cases hcone : ∀ s ∈ S, insert a s ∈ S
    · obtain ⟨k, hk, hkS⟩ := hdel
      rw [deletion_singleton] at hkS
      exact ⟨k, hk, (isCollapsible_iff_vertexDeletion_of_cone hS hcone).2 hkS⟩
    -- the link of `a`
    have hlk : ∀ U σ : Finset α, a ∉ U → a ∉ σ →
        Leray.link (Leray.deletion S U) (insert a σ) =
          Leray.link (Leray.deletion (Leray.link S {a}) U) σ := fun U σ hU hσ => by
      rw [← link_deletion (disjoint_singleton_left.2 hU)]
      ext s
      simp only [mem_link, disjoint_singleton_right, mem_union, not_or, insert_eq,
        disjoint_union_right, hσ, union_assoc, union_comm σ {a}]
      tauto
    have hS' : IsLowerSet (Leray.link S {a}) := isLowerSet_link hS {a}
    have hlk' : Leray.link S {a} = ∅ ∨ ∃ k, k + (e + 1) ≤ d ∧
        IsCollapsible k (Leray.link S {a}) := by
      refine ih hS' (e + 1) fun B₂ hB₂ hB₂S hB₂c => ?_
      have haB : a ∉ B₂ := fun h => hat (hB₂ h)
      have h1 : insert a t \ insert a B₂ = t \ B₂ := by
        rw [insert_sdiff_insert, sdiff_insert_of_notMem hat]
      have h2 : insert a B₂ ∈ S := by
        have := hB₂S.2
        rwa [union_comm, ← insert_eq] at this
      obtain ⟨k, hk, hkS⟩ := h (insert a B₂) (insert_subset_insert a hB₂) h2 fun v hv => by
        rcases mem_insert.1 hv with rfl | hv
        · have h3 : {u ∈ insert v t \ insert v B₂ | u < v} = ∅ := by
            rw [h1, filter_eq_empty_iff]
            exact fun u hu => (ha u (mem_sdiff.1 hu).1).not_gt
          have h4 : {u ∈ insert v B₂ | u < v} = ∅ := by
            rw [filter_eq_empty_iff]
            exact fun u hu => (mem_insert.1 hu).elim (fun h => h ▸ lt_irrefl _)
              fun h => (ha u (hB₂ h)).not_gt
          rw [h3, h4, deletion_empty, link_empty]
          push Not at hcone
          exact hcone
        · rw [h1, filter_insert, ite_eq_left (ha v (hB₂ hv)), hlk _ _ (by simp [hat])
            (by simp [haB])]
          exact hB₂c v hv
      rw [card_insert_of_notMem haB] at hk
      refine ⟨k, by omega, ?_⟩
      rwa [h1, hlk _ _ (by simp [hat]) haB] at hkS
    rcases hlk' with h1 | ⟨k, hk, hkS⟩
    · rwa [deletion_singleton, vertexDeletion_eq_of_link_eq_empty hS h1] at hdel
    · obtain ⟨l, hl, hlS⟩ := hdel
      rw [deletion_singleton] at hlS
      exact ⟨d - e, by omega, .of_vertexDeletion_of_link hS (by omega) (hlS.mono (by omega)) hkS⟩

/-- **Deletions and links for all partitions of a set.** Let `B` be a finite set of vertices of `S`.
If `C(lk(S ∖ (B ∖ B₂), B₂)) ≤ d - |B₂|` for all faces `B₂ ⊆ B`, then `C(S) ≤ d`. This is a weaker
form of Lemma 3.6 of arXiv:1912.12605, see `IsCollapsible.of_partitions_of_cone`. -/
theorem IsCollapsible.of_partitions {d : ℕ} {S : Set (Finset α)} (hS : IsLowerSet S)
    (B : Finset α)
    (h : ∀ B₂ ⊆ B, B₂ ∈ S →
      ∃ k, k + #B₂ ≤ d ∧ IsCollapsible k (Leray.link (Leray.deletion S (B \ B₂)) B₂)) :
    IsCollapsible d S :=
  .of_partitions_of_cone hS B fun B₂ h1 h2 _ => h B₂ h1 h2

end Partitions

/-! ### Injective maps of the vertices -/

section Relabel

variable {β : Type*} [DecidableEq β]

/-- The complex `{s | f(s) ∈ T}` is `d`-collapsible if `T` is, for an injective map `f`. -/
theorem IsCollapsible.setOf_image_mem {d : ℕ} {T : Set (Finset β)} (hT : IsLowerSet T)
    (h : IsCollapsible d T) {f : α → β} (hf : Function.Injective f) :
    IsCollapsible d {s : Finset α | s.image f ∈ T} := by
  classical
  unfold IsCollapsible at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact isCollapsible_empty d
  | @head T T' hstep _ ih =>
    replace ih := ih (hstep.isLowerSet hT)
    obtain ⟨σ, τ, hστ, hτ, hc, hu, rfl⟩ := hstep
    by_cases hσ : ∃ σ' : Finset α, σ'.image f = σ
    · obtain ⟨σ, rfl⟩ := hσ
      refine Relation.ReflTransGen.head ⟨σ, τ.preimage f hf.injOn, ?_, ?_, ?_, fun ρ hρ hσρ => ?_,
        ?_⟩ ih
      · exact fun x hx => mem_preimage.2 (hστ (mem_image_of_mem f hx))
      · exact hT (image_subset_iff.2 fun x hx => mem_preimage.1 hx) hτ
      · rwa [card_image_of_injective σ hf] at hc
      · exact fun x hx => mem_preimage.2 (hu _ hρ (image_subset_image hσρ) (mem_image_of_mem f hx))
      · ext ρ
        simp only [Set.mem_ofPred_eq, image_subset_image_iff hf]
    · have h1 : {s : Finset α | s.image f ∈ {ρ | ρ ∈ T ∧ ¬ σ ⊆ ρ}} = {s | s.image f ∈ T} := by
        ext s
        refine ⟨fun hs => hs.1, fun hs => ⟨hs, fun h => hσ ?_⟩⟩
        obtain ⟨σ', -, rfl⟩ := subset_image_iff.1 h
        exact ⟨σ', rfl⟩
      rwa [h1] at ih

/-- **Injective maps of the vertices** preserve collapsibility: a complex is `d`-collapsible if and
only if its image is. -/
theorem isCollapsible_image_iff {d : ℕ} {S : Set (Finset α)} (hS : IsLowerSet S) {f : α → β}
    (hf : Function.Injective f) :
    IsCollapsible d (Finset.image f '' S) ↔ IsCollapsible d S := by
  classical
  constructor
  · intro h
    have h1 : {s : Finset α | s.image f ∈ Finset.image f '' S} = S := by
      ext s
      exact (Finset.image_injective hf).mem_set_image
    rw [← h1]
    refine h.setOf_image_mem ?_ hf
    rintro _ t ht ⟨s, hs, rfl⟩
    obtain ⟨s', hs', rfl⟩ := subset_image_iff.1 ht
    exact ⟨s', hS (by simpa using hs') hs, rfl⟩
  · intro h
    clear hS
    unfold IsCollapsible at h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rw [Set.image_empty]
      exact isCollapsible_empty d
    | @head S S' hstep _ ih =>
      obtain ⟨σ, τ, hστ, hτ, hc, hu, rfl⟩ := hstep
      refine Relation.ReflTransGen.head ⟨σ.image f, τ.image f, image_subset_image hστ,
        Set.mem_image_of_mem _ hτ, card_image_le.trans hc, ?_, ?_⟩ ih
      · rintro _ ⟨ρ, hρ, rfl⟩ hσρ
        exact image_subset_image (hu ρ hρ ((image_subset_image_iff hf).1 hσρ))
      · ext t
        constructor
        · rintro ⟨ρ, hρ, rfl⟩
          exact ⟨⟨ρ, hρ.1, rfl⟩, fun h => hρ.2 ((image_subset_image_iff hf).1 h)⟩
        · rintro ⟨⟨ρ, hρ, rfl⟩, h⟩
          exact ⟨ρ, ⟨hρ, fun h' => h (image_subset_image h')⟩, rfl⟩

/-- For an injective map `f` and a complex `T` whose vertices lie in the range of `f`, the complex
`{s | f(s) ∈ T}` is `d`-collapsible if and only if `T` is. -/
theorem isCollapsible_setOf_image_mem_iff {d : ℕ} {T : Set (Finset β)} (hT : IsLowerSet T)
    {f : α → β} (hf : Function.Injective f) (hTf : ∀ t ∈ T, (t : Set β) ⊆ Set.range f) :
    IsCollapsible d {s : Finset α | s.image f ∈ T} ↔ IsCollapsible d T := by
  refine ⟨fun h => ?_, fun h => h.setOf_image_mem hT hf⟩
  have h1 : Finset.image f '' {s : Finset α | s.image f ∈ T} = T := by
    ext t
    refine ⟨?_, fun ht => ?_⟩
    · rintro ⟨s, hs, rfl⟩
      exact hs
    · have h2 : (t.preimage f hf.injOn).image f = t := by
        ext x
        simp only [mem_image, mem_preimage]
        refine ⟨?_, fun hx => ?_⟩
        · rintro ⟨y, hy, rfl⟩
          exact hy
        · obtain ⟨y, rfl⟩ := hTf t ht hx
          exact ⟨y, hx, rfl⟩
      refine ⟨_, ?_, h2⟩
      change _ ∈ T
      rwa [h2]
  have h2 := (isCollapsible_image_iff (S := {s : Finset α | s.image f ∈ T})
    (fun _ _ hba ha => hT (image_subset_image hba) ha) hf).2 h
  rwa [h1] at h2

end Relabel

end TopComb.Leray
