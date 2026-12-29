module

public import TopComb.Probability.RandomGraph.CollapseRestriction
public import Mathlib.Data.Fintype.Powerset

/-! # Transferring a normalized collapse through strong components

A strong block consists of high faces of the original complex and is closed
under adjacency across a common ridge. Every high pair with upper face in
the block has both faces in its footprint. The indicated pairs of a local
collapse can be executed in the original complex and change nothing outside
the footprint. Distinct blocks have disjoint footprints, so their sequences
can be combined. Crosspolytope top families restrict to whole blocks, by
flipping opposite-pair coordinates along common ridges.
-/

@[expose] public section
noncomputable section
open Set

namespace TopComb.RandomGraph

variable {α : Type*}

/-- All faces of dimension at least d-1 belonging to a high-face block. -/
def componentFootprint (d : ℕ) (C : Set (Finset α)) : Set (Finset α) :=
  {s | d ≤ s.card ∧ ∃ t ∈ C, s ⊆ t}

/-- A block of high faces, closed under sharing a ridge in the original complex.
The closure includes larger faces incident to that same ridge. -/
structure ComponentBlock (d : ℕ) (K C : Set (Finset α)) : Prop where
  high : ∀ s ∈ C, s ∈ K ∧ d < s.card
  closed : ∀ t ∈ C, ∀ u ∈ K, d < u.card →
    ∀ r : Finset α, r ⊆ t → r ⊆ u → d ≤ r.card → u ∈ C

theorem ComponentBlock.footprint_subset {d : ℕ} {K C : Set (Finset α)}
    (hC : ComponentBlock d K C) (hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K) :
    componentFootprint d C ⊆ K := by
  rintro s ⟨_,t,ht,hst⟩
  exact hK t (hC.high t ht).1 s hst

theorem ComponentBlock.footprints_disjoint {d : ℕ} {K C D : Set (Finset α)}
    (hC : ComponentBlock d K C) (hD : ComponentBlock d K D)
    (hCD : Disjoint C D) : Disjoint (componentFootprint d C) (componentFootprint d D) := by
  rw [Set.disjoint_left]
  rintro r ⟨hd,t,ht,hst⟩ ⟨_,u,hu,hsu⟩
  obtain ⟨huK,hud⟩ := hD.high u hu
  exact Set.disjoint_left.1 hCD (hC.closed t ht u huK hud r hst hsu hd) hu

/-- Local and global complexes agree on the block's high faces, and any
active lower face of a local high pair in the block is available globally. -/
def ComponentAgree (d : ℕ) (C F G : Set (Finset α)) : Prop :=
  (∀ s ∈ C, s ∈ F ↔ s ∈ G) ∧
    ∀ σ υ : Finset α, d ≤ σ.card → σ ∈ F → υ ∈ F → υ ∈ C → σ ⊂ υ → σ ∈ G

/-- Restrict a high collapse sequence to the pairs whose upper face is in
a designated component. All exterior faces of the global complex survive
unchanged; the high faces of the block agree with the local residue. -/
theorem HighCollapses.transfer_component {d : ℕ} {K C F T : Set (Finset α)}
    (h : HighCollapses d F T) (hC : ComponentBlock d K C)
    (hF : F ⊆ K) {G : Set (Finset α)} (hG : G ⊆ K)
    (ha : ComponentAgree d C F G) :
    ∃ U, HighCollapses d G U ∧ ComponentAgree d C T U ∧
      ∀ s ∉ componentFootprint d C, s ∈ G ↔ s ∈ U := by
  induction h generalizing G with
  | refl F => exact ⟨G,.refl _,ha,fun _ _ => Iff.rfl⟩
  | @cons F T ρ τ hp hd tail ih =>
    have ht : d < τ.card := by rw [hp.card_succ]; omega
    by_cases hτC : τ ∈ C
    · have hτG := (ha.1 τ hτC).1 hp.upper_mem
      have hρG := ha.2 ρ τ hd hp.lower_mem hp.upper_mem hτC hp.proper
      have hpG : FreePair G ρ τ := by
        refine ⟨hρG,hτG,hp.proper,hp.card_succ,?_⟩
        intro u hu hproper
        have huC := hC.closed τ hτC u (hG hu)
          (hd.trans_lt (Finset.card_lt_card hproper)) ρ hp.proper.subset hproper.subset hd
        exact hp.unique u ((ha.1 u huC).2 hu) hproper
      have ha' : ComponentAgree d C (erasePair F ρ τ) (erasePair G ρ τ) := by
        constructor
        · intro s hs
          simp only [mem_erasePair,ha.1 s hs]
        · intro a b hda haF hbF hbC hab
          exact ⟨ha.2 a b hda haF.1 hbF.1 hbC hab,haF.2⟩
      obtain ⟨U,hU,hagree,houtside⟩ := ih
        ((erasePair_subset _ _ _).trans hF) ((erasePair_subset _ _ _).trans hG) ha'
      refine ⟨U,.cons hpG hd hU,hagree,?_⟩
      intro s hs
      have hneρ : s ≠ ρ := fun he => hs (he.symm ▸ ⟨hd,τ,hτC,hp.proper.subset⟩)
      have hneτ : s ≠ τ := fun he => hs (he.symm ▸ ⟨ht.le,τ,hτC,Finset.Subset.refl _⟩)
      exact (show s ∈ G ↔ s ∈ erasePair G ρ τ by simp [hneρ,hneτ]).trans (houtside s hs)
    · have hρC : ρ ∉ C := fun hρ =>
        hτC (hC.closed ρ hρ τ (hF hp.upper_mem) ht ρ
          (Finset.Subset.refl _) hp.proper.subset hd)
      have ha' : ComponentAgree d C (erasePair F ρ τ) G := by
        constructor
        · intro s hs
          have hneρ : s ≠ ρ := fun he => hρC (he ▸ hs)
          have hneτ : s ≠ τ := fun he => hτC (he ▸ hs)
          simpa [hneρ,hneτ] using ha.1 s hs
        · intro a b hda haF hbF hbC hab
          exact ha.2 a b hda haF.1 hbF.1 hbC hab
      exact ih ((erasePair_subset _ _ _).trans hF) hG ha'

/-- Concatenation of normalized sequences. -/
theorem HighCollapses.trans_seq {d : ℕ} {A B C : Set (Finset α)}
    (h₁ : HighCollapses d A B) (h₂ : HighCollapses d B C) : HighCollapses d A C := by
  induction h₁ with
  | refl _ => exact h₂
  | cons hp hd _ ih => exact .cons hp hd (ih h₂)

variable [DecidableEq α]

/-- Flipping one coordinate in a crosspolytope facet keeps the other d
vertices, so the two facets belong to the same component. -/
theorem ComponentBlock.update_crosspolytopeFacet {d : ℕ} {K C : Set (Finset α)}
    (hC : ComponentBlock d K C) (e : Fin (d+1) × Bool ↪ α)
    (hK : ∀ c, crosspolytopeFacet e c ∈ K)
    {c : Fin (d+1) → Bool} (hc : crosspolytopeFacet e c ∈ C)
    (i : Fin (d+1)) (v : Bool) :
    crosspolytopeFacet e (Function.update c i v) ∈ C := by
  classical
  let r := (crosspolytopeFacet e c).erase (e (i,c i))
  have hm : e (i,c i) ∈ crosspolytopeFacet e c :=
    Finset.mem_image.2 ⟨i,Finset.mem_univ _,rfl⟩
  have hr : r.card = d := by
    dsimp [r]
    rw [Finset.card_erase_of_mem hm,crosspolytopeFacet_card]
    omega
  refine hC.closed _ hc _ (hK _) (by rw [crosspolytopeFacet_card]; omega)
    r (Finset.erase_subset _ _) ?_ hr.ge
  intro x hx
  obtain ⟨hn,hmem⟩ := Finset.mem_erase.1 hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.1 hmem
  have hji : j ≠ i := fun he => hn (he ▸ rfl)
  exact Finset.mem_image.2 ⟨j,Finset.mem_univ _,by simp [Function.update_of_ne hji]⟩

/-- Every crosspolytope boundary has connected facet-ridge adjacency: if
one facet belongs to a strong block, then all its facets do. -/
theorem ComponentBlock.whole_crosspolytope {d : ℕ} {K C : Set (Finset α)}
    (hC : ComponentBlock d K C) (e : Fin (d+1) × Bool ↪ α)
    (hK : ∀ c, crosspolytopeFacet e c ∈ K)
    {c : Fin (d+1) → Bool} (hc : crosspolytopeFacet e c ∈ C)
    (b : Fin (d+1) → Bool) : crosspolytopeFacet e b ∈ C := by
  classical
  let mix : Finset (Fin (d+1)) → Fin (d+1) → Bool :=
    fun S j => if j ∈ S then b j else c j
  have hm (S : Finset (Fin (d+1))) : crosspolytopeFacet e (mix S) ∈ C := by
    induction S using Finset.induction_on with
    | empty => simpa [mix] using hc
    | insert i S hi ih =>
      have he : mix (insert i S) = Function.update (mix S) i (b i) := by
        funext j
        by_cases hj : j=i
        · subst j
          simp [mix]
        · simp [mix,hj]
      rw [he]
      exact hC.update_crosspolytopeFacet e hK ih i (b i)
  simpa [mix] using hm Finset.univ

/-- The high faces of this block are now unions of entire crosspolytope boundaries. -/
def ComponentDone (d : ℕ) (C G : Set (Finset α)) : Prop :=
  ∀ s ∈ C, s ∈ G →
    ∃ (e : Fin (d+1) × Bool ↪ α) (c : Fin (d+1) → Bool),
      s = crosspolytopeFacet e c ∧ ∀ b, crosspolytopeFacet e b ∈ C ∧
        crosspolytopeFacet e b ∈ G

theorem ComponentDone.of_agree {d : ℕ} {C G U : Set (Finset α)}
    (h : ComponentDone d C G) (ha : ∀ s ∈ C, s ∈ G ↔ s ∈ U) :
    ComponentDone d C U := by
  intro s hsC hsU
  obtain ⟨e,c,hc,he⟩ := h s hsC ((ha s hsC).2 hsU)
  exact ⟨e,c,hc,fun b => ⟨(he b).1,(ha _ (he b).1).1 (he b).2⟩⟩

/-- Process a single block using an almost-collapse sequence in a local
subcomplex that contains the block. The block's whole footprint must
still be available globally. -/
theorem collapse_component_from_local {d : ℕ} {K C F G : Set (Finset α)}
    (hC : ComponentBlock d K C) (hF : F ⊆ K) (hCF : C ⊆ F)
    (hG : G ⊆ K) (hCG : componentFootprint d C ⊆ G)
    (hlocal : AlmostHighCollapsible d F) :
    ∃ U, HighCollapses d G U ∧ ComponentDone d C U ∧
      ∀ s ∉ componentFootprint d C, s ∈ G ↔ s ∈ U := by
  obtain ⟨T,hT,hcross⟩ := hlocal
  have hA : ComponentAgree d C F G := by
    refine ⟨fun s hs => iff_of_true (hCF hs) (hCG
      ⟨(hC.high s hs).2.le,s,hs,Finset.Subset.refl _⟩),?_⟩
    intro a b hda _ _ hb hab
    exact hCG ⟨hda,b,hb,hab.subset⟩
  obtain ⟨U,hU,ha,houtside⟩ := hT.transfer_component hC hF hG hA
  refine ⟨U,hU,?_,houtside⟩
  intro s hsC hsU
  obtain ⟨e,c,hc,he⟩ := hcross s ((ha.1 s hsC).2 hsU) (hC.high s hsC).2
  have hK (b) := hF (hT.subset (he b))
  have heC (b) := hC.whole_crosspolytope e hK (hc ▸ hsC) b
  exact ⟨e,c,hc,fun b => ⟨heC b,(ha.1 _ (heC b)).1 (he b)⟩⟩

/-- Reassemble all local sequences over a finite family of disjoint strong
blocks. Their footprints are disjoint, so a block can be processed without
damaging any remaining block or one already processed. -/
theorem collapse_finite_components {ι : Type*} [DecidableEq ι] {d : ℕ}
    {K : Set (Finset α)} (C F : ι → Set (Finset α)) (I : Finset ι)
    (hC : ∀ i ∈ I, ComponentBlock d K (C i))
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j))
    (hF : ∀ i ∈ I, F i ⊆ K ∧ C i ⊆ F i ∧ AlmostHighCollapsible d (F i))
    {G : Set (Finset α)} (hG : G ⊆ K)
    (hCG : ∀ i ∈ I, componentFootprint d (C i) ⊆ G) :
    ∃ U, HighCollapses d G U ∧ (∀ i ∈ I, ComponentDone d (C i) U) ∧
      ∀ s, (∀ i ∈ I, s ∉ componentFootprint d (C i)) → (s ∈ G ↔ s ∈ U) := by
  classical
  induction I using Finset.induction_on generalizing G with
  | empty =>
    exact ⟨G,.refl _,fun i hi => by simp at hi,fun _ _ => Iff.rfl⟩
  | insert i I hi ih =>
    have him : i ∈ insert i I := Finset.mem_insert_self _ _
    obtain ⟨V,hV,hdone,ho⟩ := collapse_component_from_local (hC i him)
      (hF i him).1 (hF i him).2.1 hG (hCG i him) (hF i him).2.2
    have hCG' (j : ι) (hj : j ∈ I) : componentFootprint d (C j) ⊆ V := by
      intro s hs
      have hj' : j ∈ insert i I := Finset.mem_insert_of_mem hj
      have hfp := (hC i him).footprints_disjoint (hC j hj')
        (hdis i him j hj' (fun he => hi (he.symm ▸ hj)))
      have hout : s ∉ componentFootprint d (C i) := fun hh => Set.disjoint_left.1 hfp hh hs
      exact (ho s hout).1 (hCG j hj' hs)
    obtain ⟨U,hU,hfinished,hout⟩ := ih (fun j hj => hC j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk hne => hdis j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hne)
      (fun j hj => hF j (Finset.mem_insert_of_mem hj))
      (hV.subset.trans hG) hCG'
    refine ⟨U,hV.trans_seq hU,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · refine hdone.of_agree (fun s hs => hout s (fun k hk => ?_))
        have hk' : k ∈ insert j I := Finset.mem_insert_of_mem hk
        have hfp := (hC j (Finset.mem_insert_self _ _)).footprints_disjoint (hC k hk')
          (hdis j (Finset.mem_insert_self _ _) k hk' (fun he => hi (he.symm ▸ hk)))
        exact fun h => Set.disjoint_left.1 hfp
          ⟨(hC j (Finset.mem_insert_self _ _) |>.high s hs).2.le,s,hs,Finset.Subset.refl _⟩ h
      · exact hfinished j hj
    · intro s hs
      exact (ho s (hs i him)).trans (hout s (fun j hj => hs j (Finset.mem_insert_of_mem hj)))

/-- If the disjoint blocks cover every high face, local almost collapse
sequences combine into a global almost high collapse sequence. -/
theorem almostHighCollapsible_of_component_cover {ι : Type*} [DecidableEq ι]
    {d : ℕ} {K : Set (Finset α)} (C F : ι → Set (Finset α)) (I : Finset ι)
    (hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K)
    (hC : ∀ i ∈ I, ComponentBlock d K (C i))
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j))
    (hcov : ∀ s ∈ K, d < s.card → ∃ i ∈ I, s ∈ C i)
    (hF : ∀ i ∈ I, F i ⊆ K ∧ C i ⊆ F i ∧ AlmostHighCollapsible d (F i)) :
    AlmostHighCollapsible d K := by
  obtain ⟨U,hU,hDone,_⟩ := collapse_finite_components C F I hC hdis hF
    (G := K) Subset.rfl (fun i hi => (hC i hi).footprint_subset hK)
  refine ⟨U,hU,?_⟩
  intro s hsU hs
  obtain ⟨i,hi,hsC⟩ := hcov s (hU.subset hsU) hs
  obtain ⟨e,c,hc,he⟩ := hDone i hi s hsC hsU
  exact ⟨e,c,hc,fun b => (he b).2⟩


/-- The high faces of a complex, with adjacency given by a shared ridge. -/
abbrev HighFace (d : ℕ) (K : Set (Finset α)) :=
  {s : Finset α // s ∈ K ∧ d < s.card}

/-- The equivalence relation on high faces that is generated by the relation of having a common face
of cardinality at least `d`. -/
def strongBlockSetoid (d : ℕ) (K : Set (Finset α)) : Setoid (HighFace d K) :=
  Relation.EqvGen.setoid fun s t =>
    ∃ r : Finset α, r ⊆ s.val ∧ r ⊆ t.val ∧ d ≤ r.card

/-- Actual strong components of the high-face adjacency relation. -/
abbrev StrongBlockIndex (d : ℕ) (K : Set (Finset α)) := Quotient (strongBlockSetoid d K)

/-- The high faces of one such component. -/
def strongBlock (d : ℕ) (K : Set (Finset α)) (i : StrongBlockIndex d K) :
    Set (Finset α) :=
  {s | ∃ h : s ∈ K ∧ d < s.card,
    Quotient.mk (strongBlockSetoid d K) ⟨s,h⟩ = i}

omit [DecidableEq α] in
theorem strongBlock_componentBlock (d : ℕ) (K : Set (Finset α))
    (i : StrongBlockIndex d K) : ComponentBlock d K (strongBlock d K i) := by
  refine ⟨fun s hs => hs.choose,?_⟩
  intro t ht u huK hud r hrt hru hd
  obtain ⟨htK,hti⟩ := ht
  refine ⟨⟨huK,hud⟩,?_⟩
  exact (Quotient.sound (Relation.EqvGen.rel _ _ ⟨r,hru,hrt,hd⟩)).trans hti

omit [DecidableEq α] in
theorem strongBlock_disjoint {d : ℕ} {K : Set (Finset α)}
    {i j : StrongBlockIndex d K} (h : i ≠ j) :
    Disjoint (strongBlock d K i) (strongBlock d K j) := by
  rw [Set.disjoint_left]
  rintro s ⟨hi,hei⟩ ⟨hj,hej⟩
  exact h (hei.symm.trans hej)

omit [DecidableEq α] in
theorem strongBlock_cover {d : ℕ} {K : Set (Finset α)} {s : Finset α}
    (hs : s ∈ K) (hd : d < s.card) : ∃ i, s ∈ strongBlock d K i :=
  ⟨Quotient.mk (strongBlockSetoid d K) ⟨s,hs,hd⟩,⟨⟨hs,hd⟩,rfl⟩⟩

/-- The vertex support of a high-face block. -/
def blockSupport (C : Set (Finset α)) : Set α := {x | ∃ s ∈ C, x ∈ s}

omit [DecidableEq α] in
/-- Every face in a block is supported on its vertex support. -/
theorem ComponentBlock.subset_induced_support {d : ℕ} {K C : Set (Finset α)}
    (hC : ComponentBlock d K C) : C ⊆ inducedFaces K (blockSupport C) :=
  fun s hs => ⟨(hC.high s hs).1, fun _ hx => ⟨s,hs,hx⟩⟩

/-- If K is downward closed, each vertex of a component lies in a simplex
of cardinality d+1 in that same component. Thus its support is already
the union of the vertices of its d-simplices. -/
theorem ComponentBlock.support_eq_dFaces {d : ℕ} {K C : Set (Finset α)}
    (hC : ComponentBlock d K C) (hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K) :
    blockSupport C = {x | ∃ s ∈ C, s.card = d+1 ∧ x ∈ s} := by
  ext x
  constructor
  · rintro ⟨t,ht,hx⟩
    obtain ⟨htK,htd⟩ := hC.high t ht
    have hcard : d ≤ (t.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨r,hrt,hrd⟩ := Finset.exists_subset_card_eq hcard
    have hxr : x ∉ r := fun he => Finset.notMem_erase x t (hrt he)
    let s := insert x r
    have hsT : s ⊆ t := Finset.insert_subset hx (hrt.trans (Finset.erase_subset _ _))
    have hsD : s.card = d+1 := by dsimp [s]; rw [Finset.card_insert_of_notMem hxr,hrd]
    have hsK := hK t htK s hsT
    have hsC := hC.closed t ht s hsK (by omega) s hsT (Finset.Subset.refl _) (by omega)
    exact ⟨s,hsC,hsD,Finset.mem_insert_self _ _⟩
  · rintro ⟨s,hs,_,hx⟩
    exact ⟨s,hs,hx⟩

/-- **Local-to-global transfer after peeling.** If every strong component of the
residue has an almost-collapse sequence in the original induced complex on its
vertex support, the original complex is almost high-collapsible. Strong blocks
are the actual equivalence classes of shared-ridge adjacency among high faces. -/
theorem RidgePeels.almostHighCollapsible_of_local_strong_components [Finite α]
    {d : ℕ} {K T : Set (Finset α)} (h : RidgePeels d K T)
    (hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K)
    (hlocal : ∀ i : StrongBlockIndex d T,
      AlmostHighCollapsible d (inducedFaces K (blockSupport (strongBlock d T i)))) :
    AlmostHighCollapsible d K := by
  classical
  let := Fintype.ofFinite α
  have : Finite (StrongBlockIndex d T) :=
    Finite.of_surjective (Quotient.mk (strongBlockSetoid d T)) Quotient.mk_surjective
  let := Fintype.ofFinite (StrongBlockIndex d T)
  let C := strongBlock d T
  let F := fun i => inducedFaces T (blockSupport (C i))
  have hT := h.toHighCollapses.downwardClosed hK
  have hA : AlmostHighCollapsible d T := almostHighCollapsible_of_component_cover
    C F Finset.univ hT (fun i _ => strongBlock_componentBlock d T i)
    (fun _ _ _ _ hne => strongBlock_disjoint hne)
    (fun s hs hd => by
      obtain ⟨i,hi⟩ := strongBlock_cover hs hd
      exact ⟨i,Finset.mem_univ _,hi⟩)
    (fun i _ => ⟨inducedFaces_subset _ _,
      (strongBlock_componentBlock d T i).subset_induced_support,
      h.induced_preserve_almostHigh _ (hlocal i)⟩)
  obtain ⟨U,hU,hcross⟩ := hA
  exact ⟨U,h.toHighCollapses.trans_seq hU,hcross⟩

end TopComb.RandomGraph
