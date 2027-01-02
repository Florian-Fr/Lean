module

public import TopComb.Leray.CollapsibilityNumber

/-!
# The theta-number of a simplicial complex

The theta-number `θ(S)` of a complex `S`, introduced by T. Bıyıkoğlu and Y. Civan, is defined by
recursion: it is `0` for a simplex, and otherwise it is the minimum of
`max (θ(S ∖ v)) (1 + θ(lk v))` over all vertices `v` of `S` that are not cone points. It is an upper
bound for the collapsibility number.

* `TopComb.Leray.ThetaLE d S`: the inequality `θ(S) ≤ d`, as an inductive predicate;
* `TopComb.Leray.thetaNumber S`: the theta-number as an element of `ℕ∞`, with the recursion
  `TopComb.Leray.thetaNumber_simplex` and `TopComb.Leray.thetaNumber_eq_iInf`; the complex `{∅}`
  without vertices has `θ = 0`, and the void complex `∅`, for which the recursion has no value, gets
  the value `⊤`;
* `TopComb.Leray.ThetaLE.of_vertex`: `θ(S) ≤ max (θ(S ∖ v)) (1 + θ(lk v))` for **every** vertex `v`;
* `TopComb.Leray.ThetaLE.induced`, `TopComb.Leray.ThetaLE.link`: induced subcomplexes and links of
  vertices do not have larger theta-numbers;
* `TopComb.Leray.ThetaLE.isCollapsible`, `TopComb.Leray.collapsibilityNumber_le_thetaNumber`:
  `C(S) ≤ θ(S)`;
* `TopComb.Leray.thetaLE_of_card_le`: `θ(S) ≤ dim S + 1`.

## References

* T. Bıyıkoğlu, Y. Civan, *Bounding the collapsibility number of simplicial complexes and graphs*,
  arXiv:2201.13046.
* S. Selvaraja, *Collapsibility of Vietoris–Rips complexes of hypercube graphs in codimension two*,
  arXiv:2611.20820, Section 2.
-/

@[expose] public section

noncomputable section

open Finset TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*} {S T : Set (Finset α)} {d : ℕ}

section DecidableEq

variable [DecidableEq α]

/-- The vertex `v` is a **cone point** of `S`: adding `v` to a face gives a face. -/
def IsConePoint (S : Set (Finset α)) (v : α) : Prop := ∀ s ∈ S, insert v s ∈ S

/-- The inequality `θ(S) ≤ d` for the theta-number: `S` is a simplex, or `S` has a vertex `v`, not a
cone point, with `θ(S ∖ v) ≤ d` and `θ(lk v) ≤ d - 1`. -/
inductive ThetaLE : ℕ → Set (Finset α) → Prop
  /-- The theta-number of a simplex is `0`. -/
  | simplex (d : ℕ) (τ : Finset α) : ThetaLE d {ρ | ρ ⊆ τ}
  /-- The step of the recursion at a vertex that is not a cone point. -/
  | step {d : ℕ} {S : Set (Finset α)} (v : α) (hv : {v} ∈ S) (hc : ¬ IsConePoint S v)
      (hdel : ThetaLE (d + 1) (vertexDeletion S v)) (hlk : ThetaLE d (link S {v})) :
      ThetaLE (d + 1) S

/-- The **theta-number** of Bıyıkoğlu and Civan: the least `d` such that `ThetaLE d S`. -/
def thetaNumber (S : Set (Finset α)) : ℕ∞ := ⨅ (d : ℕ) (_ : ThetaLE d S), (d : ℕ∞)

theorem ThetaLE.mono {d' : ℕ} (h : ThetaLE d S) (hd : d ≤ d') : ThetaLE d' S := by
  induction h generalizing d' with
  | simplex _ τ => exact .simplex d' τ
  | step v hv hc _ _ ih1 ih2 =>
    obtain ⟨e, rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
    exact .step v hv hc (ih1 hd) (ih2 (by omega))

theorem thetaNumber_le_iff : thetaNumber S ≤ d ↔ ThetaLE d S := by
  refine ⟨fun h => ?_, fun h => iInf₂_le d h⟩
  by_contra hd
  have h1 : ((d + 1 : ℕ) : ℕ∞) ≤ thetaNumber S := le_iInf₂ fun d' h' => by
    by_contra hlt
    exact hd (h'.mono (by have := not_le.1 hlt; norm_cast at this; omega))
  have := h1.trans h
  norm_cast at this
  omega

theorem exists_thetaNumber_eq (h : thetaNumber S ≠ ⊤) :
    ∃ d : ℕ, thetaNumber S = d ∧ ThetaLE d S := by
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 h
  exact ⟨d, hd.symm, thetaNumber_le_iff.1 hd.symm.le⟩

/-- The theta-number of a simplex is `0`. -/
theorem thetaNumber_simplex (τ : Finset α) : thetaNumber {ρ | ρ ⊆ τ} = 0 :=
  le_antisymm (by exact_mod_cast thetaNumber_le_iff.2 (.simplex 0 τ)) bot_le

theorem empty_mem_of_thetaLE (hS : IsLowerSet S) (h : ThetaLE d S) : ∅ ∈ S := by
  cases h with
  | simplex _ τ => exact empty_subset τ
  | step v hv _ _ _ => exact hS (empty_subset _) hv

/-- The theta-number of the complex `{∅}` without vertices is `0`. -/
theorem thetaNumber_singleton_empty : thetaNumber ({∅} : Set (Finset α)) = 0 := by
  rw [← thetaNumber_simplex (∅ : Finset α)]
  congr 1
  ext s
  exact subset_empty.symm

/-- The void complex, which is not a simplicial complex in the sense of the recursion, has the
value `⊤`. -/
theorem thetaNumber_empty : thetaNumber (∅ : Set (Finset α)) = ⊤ := by
  by_contra h
  obtain ⟨d, -, hd⟩ := exists_thetaNumber_eq h
  exact empty_mem_of_thetaLE isLowerSet_empty hd

/-- **The recursion** for the theta-number of a complex that is not a simplex: the minimum over all
vertices that are not cone points. -/
theorem thetaNumber_eq_iInf (hS : ∀ τ : Finset α, S ≠ {ρ | ρ ⊆ τ}) :
    thetaNumber S = ⨅ (v : α) (_ : {v} ∈ S ∧ ¬ IsConePoint S v),
      max (thetaNumber (vertexDeletion S v)) (1 + thetaNumber (link S {v})) := by
  apply le_antisymm
  · refine le_iInf₂ fun v hv => ?_
    by_cases h1 : thetaNumber (vertexDeletion S v) = ⊤
    · simp [h1]
    by_cases h2 : thetaNumber (link S {v}) = ⊤
    · simp [h2]
    obtain ⟨a, ha, hac⟩ := exists_thetaNumber_eq h1
    obtain ⟨b, hb, hbc⟩ := exists_thetaNumber_eq h2
    rw [ha, hb, add_comm]
    obtain ⟨e, he⟩ : ∃ e, max a (b + 1) = e + 1 := ⟨max a (b + 1) - 1, by omega⟩
    have h3 : ThetaLE (max a (b + 1)) S := by
      rw [he]
      exact .step v hv.1 hv.2 (hac.mono (by omega)) (hbc.mono (by omega))
    exact_mod_cast thetaNumber_le_iff.2 h3
  · refine le_iInf₂ fun d hd => ?_
    cases hd with
    | simplex _ τ => exact absurd rfl (hS τ)
    | @step d _ v hv hc hdel hlk =>
      refine (iInf₂_le v ⟨hv, hc⟩).trans (max_le (thetaNumber_le_iff.2 hdel) ?_)
      rw [add_comm]
      exact_mod_cast add_le_add_left (thetaNumber_le_iff.2 hlk) 1

/-! ### Cones -/

/-- The theta-number of a cone is at most that of its base. -/
theorem ThetaLE.cone (h : ThetaLE d T) {v : α} (hT : ∀ s ∈ T, v ∉ s) :
    ThetaLE d {s | s.erase v ∈ T} := by
  induction h with
  | simplex d τ =>
    have : {s : Finset α | s.erase v ∈ {ρ | ρ ⊆ τ}} = {ρ | ρ ⊆ insert v τ} := by
      ext s
      exact subset_insert_iff.symm
    rw [this]
    exact .simplex d _
  | @step d S u hu hc hdel hlk ih1 ih2 =>
    have huv : u ≠ v := fun h => hT _ hu (by simp [h])
    have e1 : ({u} : Finset α).erase v = {u} := erase_eq_of_notMem (by simpa using huv.symm)
    refine .step u (by simpa [e1] using hu) (fun hc' => hc fun s hs => ?_) ?_ ?_
    · have h1 := hc' s (by simpa [erase_eq_of_notMem (hT s hs)] using hs)
      rwa [Set.mem_ofPred_eq, erase_insert_of_ne huv, erase_eq_of_notMem (hT s hs)] at h1
    · convert ih1 (fun s hs => hT s hs.1) using 1
      ext s
      simp [mem_vertexDeletion, huv]
    · convert ih2 (fun s hs h => hT _ hs.2 (mem_union_left _ h)) using 1
      ext s
      simp only [mem_link, Set.mem_ofPred_eq, disjoint_singleton_right, mem_erase, huv,
        ne_eq, not_false_eq_true, true_and, erase_union_distrib, e1]

theorem ThetaLE.of_cone (hS : IsLowerSet S) {v : α} (hv : IsConePoint S v)
    (h : ThetaLE d (vertexDeletion S v)) : ThetaLE d S := by
  convert h.cone (v := v) fun s hs => hs.2 using 1
  ext s
  refine ⟨fun hs => ⟨hS (erase_subset v s) hs, notMem_erase v s⟩, fun hs => ?_⟩
  exact hS (insert_erase_subset v s) (hv _ hs.1)

/-- **Deletion and link of a vertex**: `θ(S) ≤ max (θ(S ∖ v)) (1 + θ(lk v))` for every vertex `v`
(Lemma 2.1 of arXiv:2611.20820). -/
theorem ThetaLE.of_vertex {k : ℕ} (hS : IsLowerSet S) {v : α} (hv : {v} ∈ S) (hkd : k + 1 ≤ d)
    (hdel : ThetaLE d (vertexDeletion S v)) (hlk : ThetaLE k (link S {v})) : ThetaLE d S := by
  by_cases hc : IsConePoint S v
  · exact .of_cone hS hc hdel
  · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    exact .step v hv hc hdel (hlk.mono (by omega))

theorem thetaNumber_le_max (hS : IsLowerSet S) {v : α} (hv : {v} ∈ S) :
    thetaNumber S ≤ max (thetaNumber (vertexDeletion S v)) (1 + thetaNumber (link S {v})) := by
  by_cases h1 : thetaNumber (vertexDeletion S v) = ⊤
  · simp [h1]
  by_cases h2 : thetaNumber (link S {v}) = ⊤
  · simp [h2]
  obtain ⟨a, ha, hac⟩ := exists_thetaNumber_eq h1
  obtain ⟨b, hb, hbc⟩ := exists_thetaNumber_eq h2
  rw [ha, hb, add_comm]
  have h3 : ThetaLE (max a (b + 1)) S :=
    .of_vertex hS hv (le_max_right _ _) (hac.mono (le_max_left _ _)) hbc
  exact_mod_cast thetaNumber_le_iff.2 h3

/-! ### Induced subcomplexes, links, and collapses -/

theorem empty_mem_link {v : α} (hv : {v} ∈ S) : ∅ ∈ link S {v} :=
  ⟨disjoint_empty_left _, by simpa using hv⟩

theorem singleton_mem_link_comm {u v : α} (h : {u} ∈ link S {v}) : {v} ∈ link S {u} :=
  ⟨h.1.symm, by rw [union_comm]; exact h.2⟩

/-- **Induced subcomplexes** do not have larger theta-numbers. -/
theorem ThetaLE.induced (hS : IsLowerSet S) (h : ThetaLE d S) (W : Finset α) :
    ThetaLE d (induced S W) := by
  induction h with
  | simplex d τ =>
    convert ThetaLE.simplex d (τ ∩ W) using 1
    ext s
    exact subset_inter_iff.symm
  | @step d S v hv hc _ _ ih1 ih2 =>
    have h1 := ih1 (isLowerSet_vertexDeletion hS)
    have h2 := ih2 (isLowerSet_link hS _)
    have e1 : vertexDeletion (Leray.induced S W) v = Leray.induced (vertexDeletion S v) W := by
      ext s
      simp only [mem_vertexDeletion, mem_induced]
      tauto
    by_cases hW : v ∈ W
    · refine .of_vertex (fun _ _ hba ha => ⟨hS hba ha.1, hba.trans ha.2⟩) (v := v)
        ⟨hv, singleton_subset_iff.2 hW⟩ le_rfl (e1 ▸ h1) ?_
      rwa [link_induced (singleton_subset_iff.2 hW)]
    · convert h1 using 1
      ext s
      simp only [mem_vertexDeletion, mem_induced]
      exact ⟨fun h => ⟨⟨h.1, fun hs => hW (h.2 hs)⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-- **Relabelling**: the complex of the sets whose image under an injective map is a face does not
have a larger theta-number. -/
theorem ThetaLE.comap {β : Type*} [DecidableEq β] {f : β → α} (hf : Function.Injective f)
    (hS : IsLowerSet S) (h : ThetaLE d S) : ThetaLE d {s : Finset β | s.image f ∈ S} := by
  have hlow : ∀ {S : Set (Finset α)}, IsLowerSet S → IsLowerSet {s : Finset β | s.image f ∈ S} :=
    fun hS _ _ hba ha => hS (image_subset_image hba) ha
  induction h with
  | simplex d τ =>
    convert ThetaLE.simplex d (τ.preimage f hf.injOn) using 1
    ext s
    exact image_subset_iff_subset_preimage hf.injOn
  | @step d S v hv hc _ _ ih1 ih2 =>
    have h1 := ih1 (isLowerSet_vertexDeletion hS)
    have h2 := ih2 (isLowerSet_link hS _)
    by_cases hw : ∃ w, f w = v
    · obtain ⟨w, rfl⟩ := hw
      refine .of_vertex (hlow hS) (v := w) (by simpa using hv) le_rfl ?_ ?_
      · convert h1 using 1
        ext s
        simp [mem_vertexDeletion, hf.eq_iff]
      · convert h2 using 1
        ext s
        simp [mem_link, hf.eq_iff]
    · convert h1 using 1
      ext s
      simp only [Set.mem_ofPred_eq, mem_vertexDeletion, iff_self_and, mem_image, not_exists,
        not_and]
      exact fun _ x _ hx => hw ⟨x, hx⟩

/-- **Links of vertices** do not have larger theta-numbers (Lemma 2.2 of arXiv:2611.20820). -/
theorem ThetaLE.link (hS : IsLowerSet S) (h : ThetaLE d S) {v : α} (hv : {v} ∈ S) :
    ThetaLE d (link S {v}) := by
  induction h generalizing v with
  | simplex d τ =>
    convert ThetaLE.simplex d (τ.erase v) using 1
    ext s
    have hv' : v ∈ τ := singleton_subset_iff.1 hv
    simp only [mem_link, Set.mem_ofPred_eq, disjoint_singleton_right, union_subset_iff,
      singleton_subset_iff, hv', and_true, subset_erase]
    tauto
  | @step d S u hu hc h1 h2 ih1 ih2 =>
    rcases eq_or_ne u v with rfl | huv
    · exact h2.mono (Nat.le_succ d)
    have hdel : ThetaLE (d + 1) (Leray.link (vertexDeletion S u) {v}) :=
      ih1 (isLowerSet_vertexDeletion hS) ⟨hv, by simpa using huv⟩
    rw [link_vertexDeletion (by simpa using huv)] at hdel
    by_cases huv' : {u} ∈ Leray.link S {v}
    · have hlk := ih2 (isLowerSet_link hS _) (singleton_mem_link_comm huv')
      refine .of_vertex (isLowerSet_link hS _) huv' le_rfl hdel ?_
      rw [link_link_singleton S (by simpa using huv)]
      rw [link_link_singleton S (by simpa using huv.symm)] at hlk
      rwa [pair_comm] at hlk
    · convert hdel using 1
      ext s
      rw [mem_vertexDeletion, iff_self_and]
      exact fun hs hu => huv' (isLowerSet_link hS _ (singleton_subset_iff.2 hu) hs)

/-- **`C(S) ≤ θ(S)`** (Bıyıkoğlu–Civan): a complex with `θ(S) ≤ d` is `d`-collapsible. -/
theorem ThetaLE.isCollapsible (hS : IsLowerSet S) (h : ThetaLE d S) : IsCollapsible d S := by
  induction h with
  | simplex d τ => exact isCollapsible_simplex d τ
  | step v _ _ _ _ ih1 ih2 =>
    exact .of_vertexDeletion_of_link hS le_rfl (ih1 (isLowerSet_vertexDeletion hS))
      (ih2 (isLowerSet_link hS _))

theorem collapsibilityNumber_le_thetaNumber (hS : IsLowerSet S) :
    collapsibilityNumber S ≤ thetaNumber S :=
  le_iInf₂ fun _ h => (h.isCollapsible hS).collapsibilityNumber_le

/-! ### Dimension and links -/

/-- A nonempty complex without vertices is the simplex on the empty set. -/
theorem eq_simplex_empty (hS : IsLowerSet S) (h0 : ∅ ∈ S) (h : ∀ v, {v} ∉ S) :
    S = {ρ | ρ ⊆ ∅} := by
  ext s
  change s ∈ S ↔ s ⊆ ∅
  rw [subset_empty]
  refine ⟨fun hs => ?_, fun hs => hs ▸ h0⟩
  by_contra hne
  obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.2 hne
  exact h v (hS (singleton_subset_iff.2 hv) hs)

omit [DecidableEq α] in
theorem ncard_vertexDeletion_lt (hfin : S.Finite) {v : α} (hv : {v} ∈ S) :
    (vertexDeletion S v).ncard < S.ncard :=
  Set.ncard_lt_ncard ⟨fun _ h => h.1, fun h => (h hv).2 (mem_singleton_self v)⟩ hfin

/-- **Theta-number and links**: if `θ(lk v) ≤ d` for all vertices `v` of the finite complex `S`,
then `θ(S) ≤ d + 1` (Lemma 2.4 of arXiv:2611.20820). -/
theorem thetaLE_of_forall_link (hS : IsLowerSet S) (hfin : S.Finite) (h0 : ∅ ∈ S)
    (h : ∀ v, {v} ∈ S → ThetaLE d (link S {v})) : ThetaLE (d + 1) S := by
  induction hn : S.ncard using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  by_cases hv : ∃ v, {v} ∈ S
  · obtain ⟨v, hv⟩ := hv
    refine .of_vertex hS hv le_rfl (ih _ (hn ▸ ncard_vertexDeletion_lt hfin hv)
      (isLowerSet_vertexDeletion hS) (hfin.subset fun _ h => h.1) ⟨h0, notMem_empty v⟩
      (fun u hu => ?_) rfl) (h v hv)
    have hu' : v ∉ ({u} : Finset α) := hu.2
    rw [link_vertexDeletion hu']
    have h1 := (h u hu.1).induced (isLowerSet_link hS _)
      ((hfin.toFinset.biUnion id).erase v)
    convert h1 using 1
    ext s
    simp only [mem_vertexDeletion, mem_induced, subset_erase]
    refine ⟨fun hs => ⟨hs.1, fun x hx => ?_, hs.2⟩, fun hs => ⟨hs.1, hs.2.2⟩⟩
    exact mem_biUnion.2 ⟨_, hfin.mem_toFinset.2 hs.1.2, mem_union_left _ hx⟩
  · rw [eq_simplex_empty hS h0 (not_exists.1 hv)]
    exact .simplex _ _

/-- **Theta-number and dimension**: `θ(S) ≤ d` if all faces of the finite complex `S` have at most
`d` elements (Lemma 2.1 of arXiv:2611.20820). -/
theorem thetaLE_of_card_le (hS : IsLowerSet S) (hfin : S.Finite) (h0 : ∅ ∈ S)
    (h : ∀ s ∈ S, #s ≤ d) : ThetaLE d S := by
  induction d generalizing S with
  | zero =>
    rw [eq_simplex_empty hS h0 fun v hv => by simpa using h _ hv]
    exact .simplex _ _
  | succ d ih =>
    refine thetaLE_of_forall_link hS hfin h0 fun v hv =>
      ih (isLowerSet_link hS _) ?_ (empty_mem_link hv) fun s hs => ?_
    · exact hfin.subset fun s hs => hS subset_union_left hs.2
    · have := h _ hs.2
      rw [card_union_of_disjoint hs.1, card_singleton] at this
      omega

theorem thetaNumber_ne_top [Finite α] (hS : IsLowerSet S) (h0 : ∅ ∈ S) : thetaNumber S ≠ ⊤ := by
  have := Fintype.ofFinite α
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card α)) (thetaNumber_le_iff.2
    (thetaLE_of_card_le hS S.toFinite h0 fun s _ => card_le_univ s))

theorem thetaNumber_induced_le (hS : IsLowerSet S) (W : Finset α) :
    thetaNumber (induced S W) ≤ thetaNumber S :=
  le_iInf₂ fun _ h => thetaNumber_le_iff.2 (h.induced hS W)

theorem thetaNumber_link_le (hS : IsLowerSet S) {v : α} (hv : {v} ∈ S) :
    thetaNumber (link S {v}) ≤ thetaNumber S :=
  le_iInf₂ fun _ h => thetaNumber_le_iff.2 (h.link hS hv)

end DecidableEq

end TopComb.Leray
