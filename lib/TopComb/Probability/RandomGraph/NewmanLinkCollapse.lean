module

public import TopComb.Probability.RandomGraph.NewmanStarLinks

/-! # Collapsing around a vertex

A free pair in a vertex link lifts to a free pair one dimension higher in
the ambient complex. Lifting a sequence acts only on faces containing that
vertex. If it removes all high faces of the link, the remaining ambient
complex has the same high faces as its induced vertex deletion. Thus an
almost collapse of the deletion extends to an almost collapse of the original
complex. This is the induction operation in Newman's Lemmas 4.1 and 3.5.
-/

@[expose] public section
noncomputable section
open Set

namespace TopComb.RandomGraph

variable {α : Type*} [DecidableEq α]

/-- A high-collapse sequence whose endpoint has no faces above the given skeleton. -/
def HighCollapsible (d : ℕ) (K : Set (Finset α)) : Prop :=
  ∃ T, HighCollapses d K T ∧ ∀ s ∈ T, s.card ≤ d

omit [DecidableEq α] in
theorem highCollapsible_of_card_le {d : ℕ} {K : Set (Finset α)}
    (hK : ∀ s ∈ K, s.card ≤ d) : HighCollapsible d K := ⟨K,.refl _,hK⟩

theorem HighCollapsible.almostHigh {d : ℕ} {K : Set (Finset α)}
    (h : HighCollapsible d K) : AlmostHighCollapsible d K := by
  obtain ⟨T,hT,hd⟩ := h
  exact ⟨T,hT,fun s hs hds => (not_lt_of_ge (hd s hs) hds).elim⟩

/-- The elementary pair in a vertex link lifts to a pair in the ambient complex. -/
theorem FreePair.lift_newmanVertexLink {K : Set (Finset α)} {v : α} {ρ τ : Finset α}
    (h : FreePair (newmanVertexLink K v) ρ τ) : FreePair K (insert v ρ) (insert v τ) := by
  have hρ := h.lower_mem
  have hτ := h.upper_mem
  have hcardρ : (insert v ρ).card = ρ.card + 1 := Finset.card_insert_of_notMem hρ.1
  have hcardτ : (insert v τ).card = τ.card + 1 := Finset.card_insert_of_notMem hτ.1
  refine ⟨hρ.2,hτ.2,?_,by rw [hcardρ,hcardτ,h.card_succ],?_⟩
  · apply Finset.ssubset_iff_subset_ne.2
    refine ⟨Finset.insert_subset_insert _ h.proper.subset,?_⟩
    intro he
    have hc := congrArg Finset.card he
    rw [hcardρ,hcardτ,h.card_succ] at hc
    omega
  · intro υ hυ hproper
    have hv : v ∈ υ := hproper.subset (Finset.mem_insert_self _ _)
    let w := υ.erase v
    have hw : w ∈ newmanVertexLink K v := ⟨Finset.notMem_erase _ _, by
      dsimp [w]; rwa [Finset.insert_erase hv]⟩
    have hsub : ρ ⊆ w := fun a ha => Finset.mem_erase.mpr
      ⟨fun he => hρ.1 (he ▸ ha),hproper.subset (Finset.mem_insert_of_mem ha)⟩
    have hlt := Finset.card_lt_card hproper
    rw [hcardρ] at hlt
    have hwcard : w.card = υ.card-1 := Finset.card_erase_of_mem hv
    have hproper' : ρ ⊂ w := Finset.ssubset_iff_subset_ne.2 ⟨hsub,fun he => by
      have hc := congrArg Finset.card he
      rw [hwcard] at hc
      omega⟩
    have he := h.unique w hw hproper'
    rw [← he]
    exact (Finset.insert_erase hv).symm

/-- Deleting a lifted pair in the ambient complex deletes exactly the pair in
its link. -/
theorem newmanVertexLink_erasePair_lift {K : Set (Finset α)} {v : α} {ρ τ : Finset α}
    (hρ : v ∉ ρ) (hτ : v ∉ τ) :
    newmanVertexLink (erasePair K (insert v ρ) (insert v τ)) v =
      erasePair (newmanVertexLink K v) ρ τ := by
  ext s
  by_cases hsv : v ∈ s
  · simp [hsv]
  · have heρ : insert v s = insert v ρ ↔ s = ρ := by
      constructor
      · intro he
        have hh := congrArg (Finset.erase · v) he
        simpa [hsv,hρ] using hh
      · rintro rfl; rfl
    have heτ : insert v s = insert v τ ↔ s = τ := by
      constructor
      · intro he
        have hh := congrArg (Finset.erase · v) he
        simpa [hsv,hτ] using hh
      · rintro rfl; rfl
    simp [hsv,heρ,heτ]

/-- Induced deletion of a vertex, retaining all faces that do not contain it. -/
def newmanDeleteVertex (K : Set (Finset α)) (v : α) : Set (Finset α) :=
  inducedFaces K ({v} : Set α)ᶜ

omit [DecidableEq α] in
@[simp] theorem mem_newmanDeleteVertex {K : Set (Finset α)} {v : α} {s : Finset α} :
    s ∈ newmanDeleteVertex K v ↔ s ∈ K ∧ v ∉ s := by
  simp [newmanDeleteVertex, Set.subset_def]

theorem newmanDeleteVertex_erasePair_lift (K : Set (Finset α)) (v : α) (ρ τ : Finset α) :
    newmanDeleteVertex (erasePair K (insert v ρ) (insert v τ)) v = newmanDeleteVertex K v := by
  ext s
  simp only [mem_newmanDeleteVertex,mem_erasePair]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · intro h
    exact ⟨⟨h.1,fun he => h.2 (he ▸ Finset.mem_insert_self _ _),
      fun he => h.2 (he ▸ Finset.mem_insert_self _ _)⟩,h.2⟩

/-- Lift an arbitrary sequence of high collapses in the link; the deletion of
the central vertex remains unchanged. -/
theorem HighCollapses.lift_newmanVertexLink_aux {d : ℕ} {L T : Set (Finset α)}
    (h : HighCollapses d L T) (v : α) {K : Set (Finset α)} (he : newmanVertexLink K v = L) :
    ∃ U, HighCollapses (d+1) K U ∧ newmanVertexLink U v = T ∧
      newmanDeleteVertex U v = newmanDeleteVertex K v := by
  induction h generalizing K with
  | refl L => exact ⟨K,.refl _,he,rfl⟩
  | @cons L T ρ τ hp hd tail ih =>
    have hp' : FreePair (newmanVertexLink K v) ρ τ := he ▸ hp
    have hpair := hp'.lift_newmanVertexLink
    have he' := newmanVertexLink_erasePair_lift (K := K) hp'.lower_mem.1 hp'.upper_mem.1
    rw [he] at he'
    obtain ⟨U,hU,hl,hdel⟩ := ih he'
    refine ⟨U,.cons hpair (by rw [Finset.card_insert_of_notMem hp'.lower_mem.1]; omega) hU,hl,?_⟩
    exact hdel.trans (newmanDeleteVertex_erasePair_lift K v ρ τ)

/-- Lift a collapse sequence directly from the link. -/
theorem HighCollapses.lift_newmanVertexLink {d : ℕ} {K T : Set (Finset α)} {v : α}
    (h : HighCollapses d (newmanVertexLink K v) T) :
    ∃ U, HighCollapses (d+1) K U ∧ newmanVertexLink U v = T ∧
      newmanDeleteVertex U v = newmanDeleteVertex K v :=
  h.lift_newmanVertexLink_aux v rfl

/-- After collapsing around a vertex completely in high degrees, every high
face is in the unchanged deletion. -/
theorem HighCollapsible.link_erase_high {d : ℕ} {K : Set (Finset α)} {v : α}
    (h : HighCollapsible d (newmanVertexLink K v)) :
    ∃ U, HighCollapses (d+1) K U ∧ ActiveAgree (d+1) (newmanDeleteVertex K v) U := by
  obtain ⟨T,hT,hcard⟩ := h
  obtain ⟨U,hU,he,hdel⟩ := hT.lift_newmanVertexLink
  have huv : ∀ s ∈ U, d+1 < s.card → v ∉ s := by
    intro s hs hd hv
    have hlink : s.erase v ∈ newmanVertexLink U v :=
      ⟨Finset.notMem_erase _ _, by rwa [Finset.insert_erase hv]⟩
    have hc := hcard _ (he ▸ hlink)
    rw [Finset.card_erase_of_mem hv] at hc
    omega
  refine ⟨U,hU,?_⟩
  constructor
  · intro s hs
    rw [← hdel,mem_newmanDeleteVertex]
    exact ⟨fun h => h.1,fun h => ⟨h,huv s h hs⟩⟩
  · intro s t hs hsK _ _
    exact (mem_newmanDeleteVertex.mp (hdel.symm ▸ hsK)).1

/-- If the link high-collapses, a local almost-collapse of the deletion lifts
to an almost-collapse of the original complex. -/
theorem almostHighCollapsible_of_link_and_delete {d : ℕ} {K : Set (Finset α)} {v : α}
    (hlink : HighCollapsible d (newmanVertexLink K v))
    (hdel : AlmostHighCollapsible (d+1) (newmanDeleteVertex K v)) :
    AlmostHighCollapsible (d+1) K := by
  obtain ⟨U,hU,ha⟩ := hlink.link_erase_high
  obtain ⟨T,hT,hcross⟩ := hdel
  obtain ⟨S,hS,hagree⟩ := hT.transport ha
  exact ⟨S,hU.trans_seq hS,hcross.of_agreeAbove hagree.1⟩

/-- If the link and the deletion high-collapse, so does the original complex. -/
theorem highCollapsible_of_link_and_delete {d : ℕ} {K : Set (Finset α)} {v : α}
    (hlink : HighCollapsible d (newmanVertexLink K v))
    (hdel : HighCollapsible (d+1) (newmanDeleteVertex K v)) : HighCollapsible (d+1) K := by
  obtain ⟨U,hU,ha⟩ := hlink.link_erase_high
  obtain ⟨T,hT,hcard⟩ := hdel
  obtain ⟨S,hS,hagree⟩ := hT.transport ha
  refine ⟨S,hU.trans_seq hS,?_⟩
  intro s hs
  by_contra! h
  exact (not_lt_of_ge (hcard s ((hagree.1 s h).2 hs)) h)

end TopComb.RandomGraph
