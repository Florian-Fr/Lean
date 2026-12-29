module

public import TopComb.Probability.RandomGraph.CollapseCommutation

/-! # Normalizing and localizing collapse sequences

Low-dimensional pairs may be omitted from an elementary collapse sequence
without changing its final high faces. For a peeling sequence of exact
ridge pairs, restriction to an induced vertex subset has the same high
faces as the globally peeled complex restricted to those vertices. Skipped
moves can leave isolated ridges only. If the initial induced complex had
an almost high-collapse sequence, the restricted residue still does.
-/

@[expose] public section
noncomputable section

open Set

namespace TopComb.RandomGraph

variable {α : Type*}

/-- Omitting a low pair can change no high face, and cannot remove an active
lower face needed by the rest of the sequence. -/
theorem ActiveAgree.skip_low {d : ℕ} {K L : Set (Finset α)}
    (h : ActiveAgree d K L) {ρ τ : Finset α} (hp : FreePair K ρ τ)
    (hd : ρ.card < d) : ActiveAgree d (erasePair K ρ τ) L := by
  have ht : τ.card ≤ d := by rw [hp.card_succ]; omega
  constructor
  · intro s hs
    have hρ : s ≠ ρ := fun he => by rw [he] at hs; omega
    have hτ : s ≠ τ := fun he => by rw [he] at hs; omega
    exact (show s ∈ erasePair K ρ τ ↔ s ∈ K by simp [hρ,hτ]).trans (h.1 s hs)
  · intro σ υ hσ hσK hυK hproper
    exact h.2 σ υ hσ hσK.1 hυK.1 hproper

/-- Any elementary collapse sequence can be normalized to high collapses,
possibly retaining some lower-dimensional faces. -/
theorem HighCollapses.normalize_transport {d : ℕ} {K T : Set (Finset α)}
    (h : HighCollapses 0 K T) {L : Set (Finset α)} (ha : ActiveAgree d K L) :
    ∃ U, HighCollapses d L U ∧ ActiveAgree d T U := by
  induction h generalizing L with
  | refl K => exact ⟨L,.refl _,ha⟩
  | @cons K T ρ τ hp _ tail ih =>
    by_cases hd : d ≤ ρ.card
    · obtain ⟨U,hU,hagree⟩ := ih (ha.erase ρ τ)
      exact ⟨U,.cons (activeAgree_freePair ha hp hd) hd hU,hagree⟩
    · exact ih (ha.skip_low hp (by omega))

/-- Normalization, starting from the original complex. -/
theorem HighCollapses.normalize {d : ℕ} {K T : Set (Finset α)}
    (h : HighCollapses 0 K T) :
    ∃ U, HighCollapses d K U ∧ AgreeAbove d T U := by
  obtain ⟨U,hU,hagree⟩ := h.normalize_transport (d := d)
    ⟨fun _ _ => Iff.rfl,fun _ _ _ h _ _ => h⟩
  exact ⟨U,hU,hagree.1⟩

/-- An exact d-ridge peeling sequence, deleting pairs whose lower face has d vertices. -/
inductive RidgePeels (d : ℕ) : Set (Finset α) → Set (Finset α) → Prop
  | refl (K) : RidgePeels d K K
  | cons {K L ρ τ} (hp : FreePair K ρ τ) (ridge : ρ.card = d)
      (tail : RidgePeels d (erasePair K ρ τ) L) : RidgePeels d K L

theorem RidgePeels.toHighCollapses {d : ℕ} {K L : Set (Finset α)}
    (h : RidgePeels d K L) : HighCollapses d K L := by
  induction h with
  | refl K => exact .refl _
  | cons hp hd _ ih => exact .cons hp hd.ge ih

/-- The induced subcomplex on a subset of the vertices. -/
def inducedFaces (K : Set (Finset α)) (W : Set α) : Set (Finset α) :=
  {s | s ∈ K ∧ (↑s : Set α) ⊆ W}

@[simp] theorem mem_inducedFaces {K : Set (Finset α)} {W : Set α} {s : Finset α} :
    s ∈ inducedFaces K W ↔ s ∈ K ∧ (↑s : Set α) ⊆ W := Iff.rfl

theorem inducedFaces_subset (K : Set (Finset α)) (W : Set α) :
    inducedFaces K W ⊆ K := fun _ h => h.1

theorem inducedFaces_downwardClosed (K : Set (Finset α)) (W : Set α)
    (hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K) :
    ∀ a ∈ inducedFaces K W, ∀ b ⊆ a, b ∈ inducedFaces K W :=
  fun a ha b hab => ⟨hK a ha.1 b hab, (Finset.coe_subset.2 hab).trans ha.2⟩

theorem inducedFaces_erasePair (K : Set (Finset α)) (W : Set α) (ρ τ : Finset α) :
    inducedFaces (erasePair K ρ τ) W = erasePair (inducedFaces K W) ρ τ := by
  ext s
  simp only [mem_inducedFaces,mem_erasePair]
  tauto

/-- A free pair with upper face supported on W is a free pair in the induced complex. -/
theorem FreePair.inducedFaces {K : Set (Finset α)} {ρ τ : Finset α} {W : Set α}
    (hp : FreePair K ρ τ) (hτ : (↑τ : Set α) ⊆ W) :
    FreePair (inducedFaces K W) ρ τ :=
  hp.mono (inducedFaces_subset K W)
    ⟨hp.lower_mem,(Finset.coe_subset.2 hp.proper.subset).trans hτ⟩
    ⟨hp.upper_mem,hτ⟩

/-- If the upper d-face is not supported on W, skipping this global pair in
the induced sequence preserves symmetric active agreement. A surviving lower
ridge on W cannot have a proper coface there. -/
theorem activeAgree_skip_outside_ridge {d : ℕ} {K L : Set (Finset α)}
    {W : Set α} {ρ τ : Finset α} (hp : FreePair K ρ τ) (hd : ρ.card = d)
    (hτ : ¬ (↑τ : Set α) ⊆ W)
    (ha : ActiveAgree d (inducedFaces K W) L)
    (hb : ActiveAgree d L (inducedFaces K W)) :
    ActiveAgree d (inducedFaces (erasePair K ρ τ) W) L ∧
      ActiveAgree d L (inducedFaces (erasePair K ρ τ) W) := by
  have hg : AgreeAbove d (inducedFaces (erasePair K ρ τ) W) (inducedFaces K W) := by
    intro s hs
    constructor
    · intro h
      exact ⟨h.1.1,h.2⟩
    · intro h
      have hneρ : s ≠ ρ := fun he => by rw [he,hd] at hs; omega
      have hneτ : s ≠ τ := fun he => hτ (he ▸ h.2)
      exact ⟨⟨h.1,hneρ,hneτ⟩,h.2⟩
  constructor
  · refine ⟨fun s hs => (hg s hs).trans (ha.1 s hs),?_⟩
    intro a b hda haK hbK hab
    exact ha.2 a b hda ⟨haK.1.1,haK.2⟩ ⟨hbK.1.1,hbK.2⟩ hab
  · refine ⟨fun s hs => (hb.1 s hs).trans (hg s hs).symm,?_⟩
    intro a b hda haL hbL hab
    have haK := hb.2 a b hda haL hbL hab
    have hdb : d < b.card := hda.trans_lt (Finset.card_lt_card hab)
    have hbK := (hb.1 b hdb).1 hbL
    have hneρ : a ≠ ρ := by
      intro he
      subst a
      exact hτ (hp.unique b hbK.1 hab ▸ hbK.2)
    have hneτ : a ≠ τ := fun he => hτ (he ▸ haK.2)
    exact ⟨⟨haK.1,hneρ,hneτ⟩,haK.2⟩

/-- Transfer the exact ridge peel to an induced vertex subset, maintaining
symmetric active agreement at each step. -/
theorem RidgePeels.induced_transport {d : ℕ} {K T : Set (Finset α)}
    (h : RidgePeels d K T) (W : Set α) {L : Set (Finset α)}
    (ha : ActiveAgree d (inducedFaces K W) L)
    (hb : ActiveAgree d L (inducedFaces K W)) :
    ∃ U, RidgePeels d L U ∧ ActiveAgree d (inducedFaces T W) U ∧
      ActiveAgree d U (inducedFaces T W) := by
  induction h generalizing L with
  | refl K => exact ⟨L,.refl _,ha,hb⟩
  | @cons K T ρ τ hp hd tail ih =>
    by_cases hτ : (↑τ : Set α) ⊆ W
    · have hpair := activeAgree_freePair ha (hp.inducedFaces hτ) hd.ge
      have ha' := ha.erase ρ τ
      have hb' := hb.erase ρ τ
      rw [← inducedFaces_erasePair] at ha' hb'
      obtain ⟨U,hU,hagree,hagree'⟩ := ih ha' hb'
      exact ⟨U,.cons hpair hd hU,hagree,hagree'⟩
    · obtain ⟨ha',hb'⟩ := activeAgree_skip_outside_ridge hp hd hτ ha hb
      exact ih ha' hb'

/-- Restriction of a global exact ridge peel to the original induced complex. -/
theorem RidgePeels.induced_restrict {d : ℕ} {K T : Set (Finset α)}
    (h : RidgePeels d K T) (W : Set α) :
    ∃ U, RidgePeels d (inducedFaces K W) U ∧
      ActiveAgree d (inducedFaces T W) U ∧ ActiveAgree d U (inducedFaces T W) := by
  have hr : ActiveAgree d (inducedFaces K W) (inducedFaces K W) :=
    ⟨fun _ _ => Iff.rfl,fun _ _ _ h _ _ => h⟩
  exact h.induced_transport W hr hr

/-- The restricted endpoints agree on every face except possibly isolated
ridges of cardinality d, with no loss or addition of high faces. -/
theorem RidgePeels.induced_restrict_exact {d : ℕ} {K T : Set (Finset α)}
    (h : RidgePeels d K T) (W : Set α) :
    ∃ U, RidgePeels d (inducedFaces K W) U ∧
      (∀ s : Finset α, s.card ≠ d → (s ∈ inducedFaces T W ↔ s ∈ U)) ∧
      (∀ s ∈ inducedFaces T W, s ∉ U → s.card = d ∧
        ∀ t ∈ inducedFaces T W, ¬s ⊂ t) ∧
      (∀ s ∈ U, s ∉ inducedFaces T W → s.card = d ∧ ∀ t ∈ U, ¬s ⊂ t) := by
  obtain ⟨U,hU,ha,hb⟩ := h.induced_restrict W
  have hsame (s : Finset α) (hs : s.card ≠ d) : s ∈ inducedFaces T W ↔ s ∈ U := by
    rcases lt_or_gt_of_ne hs with hs' | hs'
    · have hglobal := h.toHighCollapses.mem_iff_of_card_lt hs'
      exact (show s ∈ inducedFaces T W ↔ s ∈ inducedFaces K W by
        simp [hglobal]).trans (hU.toHighCollapses.mem_iff_of_card_lt hs')
    · exact ha.1 s hs'
  refine ⟨U,hU,hsame,?_,?_⟩
  · intro s hs ht
    have hc : s.card = d := by
      by_contra hn
      exact ht ((hsame s hn).1 hs)
    exact ⟨hc,fun t ht' hst => ht (ha.2 s t hc.ge hs ht' hst)⟩
  · intro s hs ht
    have hc : s.card = d := by
      by_contra hn
      exact ht ((hsame s hn).2 hs)
    exact ⟨hc,fun t ht' hst => ht (hb.2 s t hc.ge hs ht' hst)⟩

variable [DecidableEq α]

/-- A usual collapse sequence ending in a vertex-disjoint crosspolytope
top-family witnesses almost high-collapsibility after normalization. -/
theorem almostVertexDisjointHighCollapsible_of_any_sequence {d : ℕ}
    {K T : Set (Finset α)} (h : HighCollapses 0 K T)
    (hT : VertexDisjointCrosspolytopeTopFamily d T) :
    AlmostVertexDisjointHighCollapsible d K := by
  obtain ⟨U,hU,hagree⟩ := h.normalize (d := d)
  exact ⟨U,hU,hT.of_agreeAbove hagree⟩

/-- Vertex-disjoint almost high-collapsibility transfers across active agreement. -/
theorem AlmostVertexDisjointHighCollapsible.of_activeAgree {d : ℕ}
    {K L : Set (Finset α)} (h : AlmostVertexDisjointHighCollapsible d K)
    (ha : ActiveAgree d K L) : AlmostVertexDisjointHighCollapsible d L := by
  obtain ⟨T,hT,hcross⟩ := h
  obtain ⟨U,hU,hagree⟩ := hT.transport ha
  exact ⟨U,hU,hcross.of_agreeAbove hagree.1⟩

/-- Every exact ridge-peeling sequence preserves vertex-disjoint almost
high-collapsibility. -/
theorem RidgePeels.preserve_almostVertexDisjoint {d : ℕ} {K T : Set (Finset α)}
    (h : RidgePeels d K T) (hK : AlmostVertexDisjointHighCollapsible d K) :
    AlmostVertexDisjointHighCollapsible d T := by
  induction h with
  | refl K => exact hK
  | cons hp hd _ ih => exact ih (hK.erase_free_ridge hp hd)

/-- **Localization after peeling.** If the original induced complex on W
is almost high-collapsible with a vertex-disjoint crosspolytope top-family,
then the induced complex of the global residue on W is also. This does not
require that the global residue remain flag. -/
theorem RidgePeels.induced_preserve_almostVertexDisjoint {d : ℕ}
    {K T : Set (Finset α)} (h : RidgePeels d K T) (W : Set α)
    (hK : AlmostVertexDisjointHighCollapsible d (inducedFaces K W)) :
    AlmostVertexDisjointHighCollapsible d (inducedFaces T W) := by
  obtain ⟨U,hU,_,hb⟩ := h.induced_restrict W
  exact (hU.preserve_almostVertexDisjoint hK).of_activeAgree hb

/-- Every exact ridge peel preserves the unrestricted almost high-collapse condition. -/
theorem RidgePeels.preserve_almostHigh {d : ℕ} {K T : Set (Finset α)}
    (h : RidgePeels d K T) (hK : AlmostHighCollapsible d K) :
    AlmostHighCollapsible d T := by
  induction h with
  | refl K => exact hK
  | cons hp hd _ ih => exact ih (hK.erase_free_ridge hp hd)

/-- The same localization theorem for the unrestricted union of crosspolytope
top-face blocks, allowing intersections of their lower-dimensional faces. -/
theorem RidgePeels.induced_preserve_almostHigh {d : ℕ}
    {K T : Set (Finset α)} (h : RidgePeels d K T) (W : Set α)
    (hK : AlmostHighCollapsible d (inducedFaces K W)) :
    AlmostHighCollapsible d (inducedFaces T W) := by
  obtain ⟨U,hU,_,hb⟩ := h.induced_restrict W
  have h' := hU.preserve_almostHigh hK
  obtain ⟨S,hS,hcross⟩ := h'
  obtain ⟨V,hV,hagree⟩ := hS.transport hb
  exact ⟨V,hV,hcross.of_agreeAbove hagree.1⟩

end TopComb.RandomGraph
