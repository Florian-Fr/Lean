module

public import TopComb.Leray.CollapsibilityNumber
public import Mathlib.Order.Partition.Finpartition

/-!
# Collapsibility numbers and missing faces

A missing face of a complex `S` is a minimal set that is not a face. Let all faces of `S` be subsets
of a finite set `V`, and let all missing faces in `V` have at most `d + 1` elements. Then the
collapsibility number of `S` is at most `d |V| / (d + 1)`
(`TopComb.Leray.isCollapsible_of_isMissingFace_card_le`). For `d ≥ 1` there is equality if and only
if `V` has a partition into sets with `d + 1` elements that are the missing faces of `S`; so `S` is
a join of boundaries of `d`-dimensional simplices
(`TopComb.Leray.collapsibilityNumber_eq_iff_exists_finpartition`).

For the bound, let `τ ∪ {v}` be a missing face. The vertices of `τ` are deleted or replaced by their
links one after the other (`TopComb.Leray.IsCollapsible.of_face`); the hypothesis on the missing
faces passes to the links and deletions. In the case of equality all missing faces have `d + 1`
elements, and induction for the links of `τ` shows that different missing faces are disjoint.
Conversely, a free face of a join of boundaries of simplices is a facet.

* `TopComb.Leray.IsMissingFace S t`: `t` is a minimal nonface of `S`.

## References

* M. Kim, A. Lew, *Complexes of graphs with bounded independence number*, arXiv:1912.12605,
  Proposition 3.5.
-/

@[expose] public section

noncomputable section

open Finset TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*}

/-- A **missing face** of `S` is a set that is not a face such that all its proper subsets are
faces. -/
def IsMissingFace (S : Set (Finset α)) (t : Finset α) : Prop := t ∉ S ∧ ∀ s ⊂ t, s ∈ S

/-- Every set that is not a face contains a missing face. -/
theorem exists_isMissingFace_subset {S : Set (Finset α)} {s : Finset α} (hs : s ∉ S) :
    ∃ t ⊆ s, IsMissingFace S t := by
  induction s using Finset.strongInduction with
  | H s ih =>
  by_cases h : ∀ t ⊂ s, t ∈ S
  · exact ⟨s, Subset.rfl, hs, h⟩
  · push Not at h
    obtain ⟨t, hts, ht⟩ := h
    obtain ⟨u, hu, hu'⟩ := ih t hts ht
    exact ⟨u, hu.trans hts.subset, hu'⟩

section DecidableEq

variable [DecidableEq α]

/-- **Deletions and links along a set of vertices**: a form of Lemma 3.4 of arXiv:1912.12605 in
which the order of the vertices of `τ` is not fixed. If `C(lk(S ∖ w, ρ)) ≤ d - |ρ|` for all `ρ ⊆ τ`
and `w ∈ τ ∖ ρ` and `C(lk(S, τ)) ≤ d - |τ|`, then `C(S) ≤ d`. -/
theorem IsCollapsible.of_face {d : ℕ} {S : Set (Finset α)} (hS : IsLowerSet S) {τ : Finset α}
    (hτd : #τ ≤ d)
    (h : ∀ ρ ⊆ τ, ∀ w ∈ τ, w ∉ ρ →
      IsCollapsible (d - #ρ) (Leray.link (Leray.vertexDeletion S w) ρ))
    (hτ : IsCollapsible (d - #τ) (Leray.link S τ)) : IsCollapsible d S := by
  suffices key : ∀ j, ∀ ρ ⊆ τ, #ρ + j = #τ → IsCollapsible (d - #ρ) (Leray.link S ρ) by
    simpa using key #τ ∅ (empty_subset τ) (by simp)
  intro j
  induction j with
  | zero =>
    intro ρ hρ hc
    rwa [eq_of_subset_of_card_le hρ (by omega)]
  | succ j ih =>
    intro ρ hρ hc
    obtain ⟨w, hwτ, hwρ⟩ := exists_mem_notMem_of_card_lt_card (show #ρ < #τ by omega)
    have h1 := ih (insert w ρ) (insert_subset hwτ hρ) (by
      rw [card_insert_of_notMem hwρ]
      omega)
    rw [card_insert_of_notMem hwρ, ← link_link_singleton S hwρ] at h1
    have h2 := h ρ hρ w hwτ hwρ
    rw [link_vertexDeletion hwρ] at h2
    exact .of_vertexDeletion_of_link (isLowerSet_link hS _) (by omega) h2 h1

/-- Let `T` be a complex whose faces in `U` are the sets `t` such that `t ∪ ρ` is a face of `S`.
Then every missing face of `T` in `U` is the part outside `ρ` of a missing face of `S`. -/
theorem IsMissingFace.exists_sdiff_eq {S T : Set (Finset α)} (hS : IsLowerSet S)
    {ρ U : Finset α} (hT : ∀ t ⊆ U, t ∈ T ↔ t ∪ ρ ∈ S) {t : Finset α}
    (ht : t ⊆ U) (htm : IsMissingFace T t) : ∃ m ⊆ t ∪ ρ, IsMissingFace S m ∧ m \ ρ = t := by
  obtain ⟨m, hm, hm'⟩ := exists_isMissingFace_subset (mt (hT t ht).2 htm.1)
  have h1 : m \ ρ ⊆ t := fun x hx =>
    (mem_union.1 (hm (mem_sdiff.1 hx).1)).resolve_right (mem_sdiff.1 hx).2
  refine ⟨m, hm, hm', by_contra fun hne => ?_⟩
  have h2 := ssubset_of_subset_of_ne h1 hne
  have h3 := (hT _ (h1.trans ht)).1 (htm.2 _ h2)
  rw [sdiff_union_self_eq_union] at h3
  exact hm'.1 (hS subset_union_left h3)

/-- The vertices of a link in a deletion. -/
theorem subset_of_mem_link_vertexDeletion {S : Set (Finset α)} {V ρ s : Finset α} {w : α}
    (hV : ∀ s ∈ S, s ⊆ V) (hs : s ∈ link (vertexDeletion S w) ρ) : s ⊆ V \ insert w ρ := by
  refine subset_sdiff.2 ⟨subset_union_left.trans (hV _ hs.2.1), ?_⟩
  exact disjoint_insert_right.2 ⟨fun h => hs.2.2 (mem_union_left _ h), hs.1⟩

theorem mem_link_vertexDeletion_iff {S : Set (Finset α)} {V ρ t : Finset α} {w : α} (hw : w ∉ ρ)
    (ht : t ⊆ V \ insert w ρ) : t ∈ link (vertexDeletion S w) ρ ↔ t ∪ ρ ∈ S := by
  obtain ⟨h1, h2⟩ := disjoint_insert_right.1 (subset_sdiff.1 ht).2
  rw [mem_link, mem_vertexDeletion, and_iff_right h2, and_iff_left]
  exact fun h => (mem_union.1 h).elim h1 hw

/-- The bound for the missing faces passes to links of deletions. -/
theorem card_le_of_isMissingFace_link {S : Set (Finset α)} (hS : IsLowerSet S)
    {V ρ : Finset α} {w : α} {d : ℕ} (hρ : ρ ⊆ V) (hw : w ∉ ρ)
    (h : ∀ t ⊆ V, IsMissingFace S t → #t ≤ d + 1) (t : Finset α) (ht : t ⊆ V \ insert w ρ)
    (htm : IsMissingFace (link (vertexDeletion S w) ρ) t) : #t ≤ d + 1 := by
  obtain ⟨m, hm, hm', rfl⟩ := htm.exists_sdiff_eq hS
    (fun t ht => mem_link_vertexDeletion_iff hw ht) ht
  exact (card_le_card sdiff_subset).trans
    (h m (hm.trans (union_subset (ht.trans sdiff_subset) hρ)) hm')

/-- If `τ ∪ {v}` is not a face, then `v` is not a vertex of the link of `τ`. -/
theorem link_vertexDeletion_eq_link {S : Set (Finset α)} (hS : IsLowerSet S) {τ : Finset α} {v : α}
    (hv : v ∉ τ) (h : insert v τ ∉ S) : link (vertexDeletion S v) τ = link S τ := by
  rw [link_vertexDeletion hv]
  refine vertexDeletion_eq_of_link_eq_empty (isLowerSet_link hS τ) ?_
  rw [link_link_singleton S hv]
  exact link_eq_empty hS h

/-- The bound for the collapsibility number, without the division. -/
theorem isCollapsible_of_mul_card_lt {d : ℕ} {S : Set (Finset α)} (hS : IsLowerSet S)
    {V : Finset α} (hV : ∀ s ∈ S, s ⊆ V) (h : ∀ t ⊆ V, IsMissingFace S t → #t ≤ d + 1) {c : ℕ}
    (hc : d * #V < (d + 1) * (c + 1)) : IsCollapsible c S := by
  induction hn : #V using Nat.strong_induction_on generalizing S V c with
  | _ n ih =>
  by_cases hVS : V ∈ S
  · have h1 : S = {ρ | ρ ⊆ V} := Set.ext fun s => ⟨hV s, fun hs => hS hs hVS⟩
    rw [h1]
    exact isCollapsible_simplex c V
  obtain ⟨σ, hσV, hσ⟩ := exists_isMissingFace_subset hVS
  rcases σ.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · rw [Set.eq_empty_of_forall_notMem fun s hs => hσ.1 (hS (empty_subset s) hs)]
    exact isCollapsible_empty c
  have hσd := h σ hσV hσ
  have hσc := card_erase_add_one hv
  have hcV := card_le_card hσV
  have hstep : ∀ ρ ⊆ σ.erase v, ∀ w ∈ σ, w ∉ ρ →
      IsCollapsible (c - #ρ) (link (vertexDeletion S w) ρ) := by
    intro ρ hρ w hw hwρ
    have hρV : insert w ρ ⊆ V := insert_subset (hσV hw) ((hρ.trans (erase_subset _ _)).trans hσV)
    have h1 := card_sdiff_add_card_eq_card hρV
    rw [card_insert_of_notMem hwρ] at h1
    have h2 := card_le_card hρ
    refine ih _ (by omega) (isLowerSet_link (isLowerSet_vertexDeletion hS) ρ)
      (fun s hs => subset_of_mem_link_vertexDeletion hV hs)
      (card_le_of_isMissingFace_link hS ((subset_insert w ρ).trans hρV) hwρ h) ?_ rfl
    generalize #(V \ insert w ρ) = m at h1 ⊢
    generalize #ρ = r at h1 h2 ⊢
    have h3 : r ≤ d := by omega
    rw [← h1] at hc
    rcases le_or_gt r c with h4 | h4
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h4
      rw [Nat.add_sub_cancel_left]
      nlinarith
    · nlinarith
  refine .of_face hS (τ := σ.erase v) ?_ (fun ρ hρ w hw hwρ => hstep ρ hρ w (mem_of_mem_erase hw)
    hwρ) ?_
  · by_contra! hcon
    nlinarith
  · rw [← link_vertexDeletion_eq_link hS (notMem_erase v σ) (by rw [insert_erase hv]; exact hσ.1)]
    exact hstep _ Subset.rfl v hv (notMem_erase v σ)

/-- **Collapsibility and missing faces** (Proposition 3.5 of arXiv:1912.12605). Let all faces of the
complex `S` be subsets of the finite set `V` and let all missing faces of `S` in `V` have at most
`d + 1` elements. Then `C(S) ≤ ⌊d |V| / (d + 1)⌋`. -/
theorem isCollapsible_of_isMissingFace_card_le {d : ℕ} {S : Set (Finset α)} (hS : IsLowerSet S)
    {V : Finset α} (hV : ∀ s ∈ S, s ⊆ V) (h : ∀ t ⊆ V, IsMissingFace S t → #t ≤ d + 1) :
    IsCollapsible (d * #V / (d + 1)) S :=
  isCollapsible_of_mul_card_lt hS hV h (by
    have := Nat.lt_mul_div_succ (d * #V) (Nat.succ_pos d)
    exact this)

/-! ### The case of equality -/

/-- The step for the case of equality: if `|V| = (r + 1) (d + 1)` and `S` is not
`(d (r + 1) - 1)`-collapsible, then every missing face `σ` has `d + 1` elements, and for `v ∈ σ` the
link of `σ ∖ {v}` is not `(d r - 1)`-collapsible. -/
theorem card_eq_of_not_isCollapsible {d r : ℕ} (hd : 1 ≤ d) {S : Set (Finset α)}
    (hS : IsLowerSet S) {V : Finset α} (hV : ∀ s ∈ S, s ⊆ V)
    (h : ∀ t ⊆ V, IsMissingFace S t → #t ≤ d + 1) (hr : #V = (r + 1) * (d + 1))
    (hC : ∀ c, c + 1 = d * (r + 1) → ¬ IsCollapsible c S) {σ : Finset α} (hσV : σ ⊆ V)
    (hσ : IsMissingFace S σ) {v : α} (hv : v ∈ σ) :
    #σ = d + 1 ∧ ∀ c, c + 1 = d * r → ¬ IsCollapsible c (link S (σ.erase v)) := by
  have hσd := h σ hσV hσ
  have hσc := card_erase_add_one hv
  obtain ⟨c, hc⟩ : ∃ c, c + 1 = d * (r + 1) := ⟨d * (r + 1) - 1, Nat.sub_add_cancel (by nlinarith)⟩
  have hdc : d ≤ c + 1 := by
    rw [hc]
    exact Nat.le_mul_of_pos_right d (Nat.succ_pos r)
  have hstep : ∀ ρ ⊆ σ.erase v, #ρ < d → ∀ w ∈ σ, w ∉ ρ →
      IsCollapsible (c - #ρ) (link (vertexDeletion S w) ρ) := by
    intro ρ hρ hρd w hw hwρ
    have hρV : insert w ρ ⊆ V := insert_subset (hσV hw) ((hρ.trans (erase_subset _ _)).trans hσV)
    have h1 := card_sdiff_add_card_eq_card hρV
    rw [card_insert_of_notMem hwρ] at h1
    refine isCollapsible_of_mul_card_lt (isLowerSet_link (isLowerSet_vertexDeletion hS) ρ)
      (fun s hs => subset_of_mem_link_vertexDeletion hV hs)
      (card_le_of_isMissingFace_link hS ((subset_insert w ρ).trans hρV) hwρ h) ?_
    generalize #(V \ insert w ρ) = m at h1 ⊢
    generalize #ρ = l at h1 hρd ⊢
    have h4 : l ≤ c := by nlinarith
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h4
    rw [Nat.add_sub_cancel_left]
    have h5 : d * (m + (l + 1)) = (l + c + 1) * (d + 1) := by
      rw [h1, hr, hc]
      ring
    nlinarith
  have hcard : #σ = d + 1 := by
    by_contra hne
    refine hC c hc (.of_face hS (τ := σ.erase v) (by omega) (fun ρ hρ w hw hwρ =>
      hstep ρ hρ ?_ w (mem_of_mem_erase hw) hwρ) ?_)
    · have := card_le_card hρ
      omega
    · rw [← link_vertexDeletion_eq_link hS (notMem_erase v σ) (by rw [insert_erase hv]; exact hσ.1)]
      exact hstep _ Subset.rfl (by omega) v hv (notMem_erase v σ)
  refine ⟨hcard, fun c' hc' hcon => ?_⟩
  have hcc : c + 1 = c' + 1 + d := by
    rw [hc, hc']
    ring
  refine hC c hc (.of_face hS (τ := σ.erase v) (by omega)
    (fun ρ hρ w hw hwρ => hstep ρ hρ ?_ w (mem_of_mem_erase hw) hwρ) ?_)
  · have := card_lt_card (ssubset_of_subset_of_ne hρ fun h => hwρ (h ▸ hw))
    omega
  · rwa [show c - #(σ.erase v) = c' by omega]

/-- If the bound of Proposition 3.5 of arXiv:1912.12605 is attained, then the missing faces in `V`
have `d + 1` elements, are pairwise disjoint and cover `V`. -/
theorem isMissingFace_of_not_isCollapsible {d : ℕ} (hd : 1 ≤ d) (r : ℕ) {S : Set (Finset α)}
    (hS : IsLowerSet S) (hne : ∅ ∈ S) {V : Finset α} (hV : ∀ s ∈ S, s ⊆ V)
    (h : ∀ t ⊆ V, IsMissingFace S t → #t ≤ d + 1) (hr : #V = r * (d + 1))
    (hC : ∀ c, c + 1 = d * r → ¬ IsCollapsible c S) :
    (∀ t ⊆ V, IsMissingFace S t → #t = d + 1) ∧
      (∀ t ⊆ V, IsMissingFace S t → ∀ t' ⊆ V, IsMissingFace S t' → t ≠ t' → Disjoint t t') ∧
      ∀ x ∈ V, ∃ t ⊆ V, IsMissingFace S t ∧ x ∈ t := by
  induction r generalizing S V with
  | zero =>
    rw [zero_mul, card_eq_zero] at hr
    subst hr
    have h1 : ∀ t ⊆ (∅ : Finset α), ¬ IsMissingFace S t := fun t ht htm =>
      htm.1 (subset_empty.1 ht ▸ hne)
    exact ⟨fun t ht htm => absurd htm (h1 t ht), fun t ht htm => absurd htm (h1 t ht),
      fun x hx => absurd hx (notMem_empty x)⟩
  | succ r ih =>
    have hcard : ∀ t ⊆ V, IsMissingFace S t → #t = d + 1 := fun t ht htm => by
      obtain ⟨v, hv⟩ : t.Nonempty := by
        rw [nonempty_iff_ne_empty]
        rintro rfl
        exact htm.1 hne
      exact (card_eq_of_not_isCollapsible hd hS hV h hr hC ht htm hv).1
    -- the missing faces of the link of `σ ∖ {v}`
    have hlk : ∀ σ ⊆ V, IsMissingFace S σ → ∀ v ∈ σ,
        (∀ t ⊆ V \ σ, t ∈ link S (σ.erase v) ↔ t ∪ σ.erase v ∈ S) ∧
        (∀ m ⊆ V \ σ, IsMissingFace (link S (σ.erase v)) m → #m = d + 1 ∧ IsMissingFace S m) ∧
        ∀ x ∈ V \ σ, ∃ t ⊆ V \ σ, IsMissingFace (link S (σ.erase v)) t ∧ x ∈ t := by
      intro σ hσV hσ v hv
      have hins : insert v (σ.erase v) = σ := insert_erase hv
      have hT := link_vertexDeletion_eq_link hS (notMem_erase v σ) (by rw [hins]; exact hσ.1)
      have h1 : ∀ t ⊆ V \ σ, t ∈ link S (σ.erase v) ↔ t ∪ σ.erase v ∈ S := fun t ht => by
        rw [← hT]
        exact mem_link_vertexDeletion_iff (V := V) (notMem_erase v σ) (by rwa [hins])
      have h2 : ∀ m ⊆ V \ σ, IsMissingFace (link S (σ.erase v)) m →
          #m ≤ d + 1 := fun m hm hm' => by
        have := card_le_of_isMissingFace_link hS (V := V) (ρ := σ.erase v) (w := v)
          ((erase_subset _ _).trans hσV) (notMem_erase v σ) h m
        rw [hins, hT] at this
        exact this hm hm'
      have h3 := card_sdiff_add_card_eq_card hσV
      obtain ⟨h4, -, h5⟩ := ih (isLowerSet_link hS (σ.erase v))
        ⟨disjoint_empty_left _, by
          rw [empty_union]
          exact hσ.2 _ (erase_ssubset hv)⟩ (V := V \ σ)
        (fun s hs => by
          have := subset_of_mem_link_vertexDeletion hV (hT.symm ▸ hs)
          rwa [hins] at this) h2
        (by rw [hr, hcard σ hσV hσ] at h3; linarith)
        (card_eq_of_not_isCollapsible hd hS hV h hr hC hσV hσ hv).2
      refine ⟨h1, fun m hm hm' => ⟨h4 m hm hm', ?_⟩, h5⟩
      obtain ⟨m', hm'1, hm'2, hm'3⟩ := hm'.exists_sdiff_eq hS h1 hm
      have h6 := hcard m' (hm'1.trans (union_subset (hm.trans sdiff_subset)
        ((erase_subset _ _).trans hσV))) hm'2
      have h7 : m ⊆ m' := hm'3 ▸ sdiff_subset
      rwa [eq_of_subset_of_card_le h7 (by rw [h6, h4 m hm hm'])]
    refine ⟨hcard, fun σ hσV hσ m hmV hm hne' => ?_, fun x hx => ?_⟩
    · obtain ⟨v, hv, hvm⟩ : ∃ v ∈ σ, v ∉ m := by
        by_contra! hcon
        exact hne' (eq_of_subset_of_card_le hcon (by rw [hcard σ hσV hσ, hcard m hmV hm]))
      obtain ⟨h1, h2, -⟩ := hlk σ hσV hσ v hv
      have h3 : m \ σ ⊆ V \ σ := sdiff_subset_sdiff hmV Subset.rfl
      have h4 : m \ σ ∉ link S (σ.erase v) := fun hcon =>
        hm.1 (hS (fun x hx => ?_) ((h1 _ h3).1 hcon))
      · obtain ⟨p, hp, hp'⟩ := exists_isMissingFace_subset h4
        obtain ⟨h5, -⟩ := h2 p (hp.trans h3) hp'
        have h6 : p = m := eq_of_subset_of_card_le (hp.trans sdiff_subset)
          (by rw [h5, hcard m hmV hm])
        exact disjoint_left.2 fun x hx hxm => (mem_sdiff.1 (hp (h6 ▸ hxm))).2 hx
      · by_cases hxσ : x ∈ σ
        · exact mem_union_right _ (mem_erase.2 ⟨fun h => hvm (h ▸ hx), hxσ⟩)
        · exact mem_union_left _ (mem_sdiff.2 ⟨hx, hxσ⟩)
    · have hVS : V ∉ S := fun hVS => by
        obtain ⟨c, hc⟩ : ∃ c, c + 1 = d * (r + 1) :=
          ⟨d * (r + 1) - 1, Nat.sub_add_cancel (by nlinarith)⟩
        refine hC c hc ?_
        rw [show S = {ρ | ρ ⊆ V} from Set.ext fun s => ⟨hV s, fun hs => hS hs hVS⟩]
        exact isCollapsible_simplex c V
      obtain ⟨σ, hσV, hσ⟩ := exists_isMissingFace_subset hVS
      by_cases hxσ : x ∈ σ
      · exact ⟨σ, hσV, hσ, hxσ⟩
      · obtain ⟨v, hv⟩ : σ.Nonempty := by
          rw [nonempty_iff_ne_empty]
          rintro rfl
          exact hσ.1 hne
        obtain ⟨-, h2, h3⟩ := hlk σ hσV hσ v hv
        obtain ⟨t, ht, ht', hxt⟩ := h3 x (mem_sdiff.2 ⟨hx, hxσ⟩)
        exact ⟨t, ht.trans sdiff_subset, (h2 t ht ht').2, hxt⟩

/-- A join of boundaries of simplices is not `c`-collapsible for small `c`: a free face of the
complex of the subsets of `V` that contain no part of a partition `P` has at least
`∑ (|p| - 1)` elements. -/
theorem sum_card_sub_one_le_of_isCollapsible {V : Finset α} (P : Finpartition V) {c : ℕ}
    (h : IsCollapsible c {s | s ⊆ V ∧ ∀ p ∈ P.parts, ¬ p ⊆ s}) :
    ∑ p ∈ P.parts, (#p - 1) ≤ c := by
  have h0 : ∅ ∈ {s | s ⊆ V ∧ ∀ p ∈ P.parts, ¬ p ⊆ s} :=
    ⟨empty_subset V, fun p hp hp' => P.ne_bot hp (subset_empty.1 hp')⟩
  rcases Relation.ReflTransGen.cases_head h with h | ⟨S', ⟨σ, τ, hστ, hτ, hc, hu, -⟩, -⟩
  · rw [h] at h0
    exact absurd h0 (Set.notMem_empty _)
  refine le_trans ?_ hc
  have hy : ∀ p ∈ P.parts, ∃ y ∈ p, p.erase y ⊆ σ := by
    intro p hp
    obtain ⟨y, hyp, hyτ⟩ := not_subset.1 (hτ.2 p hp)
    refine ⟨y, hyp, fun x hx => ?_⟩
    obtain ⟨hxy, hxp⟩ := mem_erase.1 hx
    by_contra hxσ
    refine hyτ (hu (insert y (τ.erase x)) ⟨?_, fun q hq hq' => ?_⟩ ?_ (mem_insert_self _ _))
    · exact insert_subset (P.le hp hyp) ((erase_subset _ _).trans hτ.1)
    · by_cases hqp : q = p
      · subst hqp
        exact (mem_insert.1 (hq' hxp)).elim hxy (notMem_erase x τ)
      · refine hτ.2 q hq fun z hz => ?_
        refine mem_of_mem_erase ((mem_insert.1 (hq' hz)).resolve_left ?_)
        rintro rfl
        exact disjoint_left.1 (P.disjoint hq hp hqp) hz hyp
    · exact (subset_erase.2 ⟨hστ, hxσ⟩).trans (subset_insert _ _)
  rcases P.parts.eq_empty_or_nonempty with hP | ⟨p₀, hp₀⟩
  · simp [hP]
  have : Nonempty α := ⟨(hy p₀ hp₀).choose⟩
  choose! y hyp hyσ using hy
  calc ∑ p ∈ P.parts, (#p - 1) = ∑ p ∈ P.parts, #(p.erase (y p)) :=
        sum_congr rfl fun p hp => (card_erase_of_mem (hyp p hp)).symm
    _ = #(P.parts.biUnion fun p => p.erase (y p)) := (card_biUnion fun p hp q hq hpq =>
        (P.disjoint hp hq hpq).mono (erase_subset _ _) (erase_subset _ _)).symm
    _ ≤ #σ := card_le_card (biUnion_subset.2 hyσ)

/-- **The case of equality** (Proposition 3.5 of arXiv:1912.12605). Let `d ≥ 1`, let all faces of
the nonempty complex `S` be subsets of the finite set `V`, and let all missing faces of `S` in `V`
have at most `d + 1` elements. Then `C(S) = d |V| / (d + 1)`, as rational numbers, if and only if
`S` is a join of boundaries of `d`-dimensional simplices: there is a partition of `V` into sets with
`d + 1` elements such that the faces of `S` are the subsets of `V` that contain no part.

For `d = 0` every simplex has equality, so the case of equality is stated for `d ≥ 1`. -/
theorem collapsibilityNumber_eq_iff_exists_finpartition {d : ℕ} (hd : 1 ≤ d) {S : Set (Finset α)}
    (hS : IsLowerSet S) (hne : S.Nonempty) {V : Finset α} (hV : ∀ s ∈ S, s ⊆ V)
    (h : ∀ t ⊆ V, IsMissingFace S t → #t ≤ d + 1) :
    ((d + 1 : ℕ) : ℕ∞) * collapsibilityNumber S = ((d * #V : ℕ) : ℕ∞) ↔
      ∃ P : Finpartition V, (∀ p ∈ P.parts, #p = d + 1) ∧
        S = {s | s ⊆ V ∧ ∀ p ∈ P.parts, ¬ p ⊆ s} := by
  classical
  have h0 : ∅ ∈ S := let ⟨s, hs⟩ := hne; hS (empty_subset s) hs
  have hle := isCollapsible_of_isMissingFace_card_le hS hV h
  obtain ⟨C, hC, hCS⟩ := exists_collapsibilityNumber_eq
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle.collapsibilityNumber_le)
  have hC' : ∀ c, IsCollapsible c S → C ≤ c := fun c hc => by
    have := hc.collapsibilityNumber_le
    rw [hC] at this
    exact_mod_cast this
  rw [hC]
  norm_cast
  constructor
  · intro heq
    obtain ⟨r, hr⟩ : d + 1 ∣ #V :=
      (show Nat.Coprime (d + 1) d by simp).dvd_of_dvd_mul_left
        ⟨C, heq.symm⟩
    have hCr : C = d * r := by
      have h1 : (d + 1) * C = (d + 1) * (d * r) := by rw [heq, hr]; ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) h1
    obtain ⟨h1, h2, h3⟩ := isMissingFace_of_not_isCollapsible hd r hS h0 hV h
      (by rw [hr, mul_comm]) fun c hc hcS => by
        have := hC' c hcS
        omega
    refine ⟨Finpartition.ofExistsUnique (V.powerset.filter (IsMissingFace S))
      (fun p hp => mem_powerset.1 (mem_filter.1 hp).1) (fun x hx => ?_) fun h => ?_, ?_, ?_⟩
    · obtain ⟨t, ht, ht', hxt⟩ := h3 x hx
      refine ⟨t, ⟨mem_filter.2 ⟨mem_powerset.2 ht, ht'⟩, hxt⟩, fun t' ⟨ht1, hxt'⟩ => ?_⟩
      obtain ⟨ht1, ht2⟩ := mem_filter.1 ht1
      by_contra hcon
      exact disjoint_left.1 (h2 t' (mem_powerset.1 ht1) ht2 t ht ht' hcon) hxt' hxt
    · exact (mem_filter.1 h).2.1 h0
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      exact h1 p (mem_powerset.1 hp1) hp2
    · ext s
      refine ⟨fun hs => ⟨hV s hs, fun p hp hps => (mem_filter.1 hp).2.1 (hS hps hs)⟩,
        fun ⟨hsV, hs⟩ => ?_⟩
      by_contra hsS
      obtain ⟨t, hts, ht⟩ := exists_isMissingFace_subset hsS
      exact hs t (mem_filter.2 ⟨mem_powerset.2 (hts.trans hsV), ht⟩) hts
  · rintro ⟨P, hP, hSP⟩
    have h1 : #V = #P.parts * (d + 1) := by
      rw [← P.sum_card_parts, sum_congr rfl hP, sum_const, smul_eq_mul]
    have h2 := hCS
    rw [hSP] at h2
    have h3 := sum_card_sub_one_le_of_isCollapsible P h2
    rw [sum_congr rfl fun p hp => by rw [hP p hp, Nat.add_sub_cancel], sum_const,
      smul_eq_mul] at h3
    have h4 := hC' _ hle
    have h5 : d * #V / (d + 1) = #P.parts * d := by
      rw [h1, show d * (#P.parts * (d + 1)) = (#P.parts * d) * (d + 1) by ring]
      exact Nat.mul_div_cancel _ (Nat.succ_pos d)
    rw [h5] at h4
    rw [le_antisymm h4 h3, h1]
    ring

end DecidableEq

end TopComb.Leray
