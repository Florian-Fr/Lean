module

public import TopComb.Probability.RandomGraph.CollapseComponentTransfer

/-! # Flag closure and induced links in strong components

The `(d-1)`-flag closure in Newman's Lemmas 3.2 and 3.3
(arXiv:2108.04299v2) is specified by requiring every subface of cardinality
at most `d` to be present. The high faces of the closure of the pure
d-part of a strong component are exactly that component. Its codimension-two
links are induced in the ambient flag complex, as required in Lemma 3.5.
The verified local-to-global collapse transfer therefore applies to the
actual flag closures of the strong components.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb.RandomGraph

variable {α : Type*} [DecidableEq α]

/-- Every subset of a face, including the empty face, belongs to the complex. -/
def DownwardFaces (K : Set (Finset α)) : Prop := ∀ a ∈ K, ∀ b ⊆ a, b ∈ K

/-- The `(d-1)`-flag closure, where `d` is the cardinality of a ridge. -/
def newmanFlagClosure (d : ℕ) (H : Set (Finset α)) : Set (Finset α) :=
  {s | ∀ t ⊆ s, t.card ≤ d → t ∈ H}

omit [DecidableEq α] in
@[simp] theorem mem_newmanFlagClosure {d : ℕ} {H : Set (Finset α)} {s : Finset α} :
    s ∈ newmanFlagClosure d H ↔ ∀ t ⊆ s, t.card ≤ d → t ∈ H := Iff.rfl

/-- A flag complex in the face-set model is the closure of its edges and vertices. -/
def IsFlagFaces (K : Set (Finset α)) : Prop := newmanFlagClosure 2 K ⊆ K

omit [DecidableEq α] in
theorem newmanFlagClosure_downward (d : ℕ) (H : Set (Finset α)) :
    DownwardFaces (newmanFlagClosure d H) :=
  fun _ ha _ hab _ htb htc => ha _ (htb.trans hab) htc

omit [DecidableEq α] in
theorem subset_newmanFlagClosure {d : ℕ} {H : Set (Finset α)}
    (hH : DownwardFaces H) : H ⊆ newmanFlagClosure d H :=
  fun _ hs _ hts _ => hH _ hs _ hts

omit [DecidableEq α] in
/-- Taking a closure does not alter faces at or below its specified skeleton. -/
theorem newmanFlagClosure_mem_iff_of_card_le {d : ℕ} {H : Set (Finset α)}
    (hH : DownwardFaces H) {s : Finset α} (hs : s.card ≤ d) :
    s ∈ newmanFlagClosure d H ↔ s ∈ H :=
  ⟨fun h => h s (Finset.Subset.refl _) hs, fun h => subset_newmanFlagClosure hH h⟩

omit [DecidableEq α] in
/-- The closure of a subcomplex of a flag complex stays in the flag complex
when at least its graph is prescribed. -/
theorem newmanFlagClosure_subset_flag {d : ℕ} {H K : Set (Finset α)}
    (hd : 2 ≤ d) (hHK : H ⊆ K) (hflag : IsFlagFaces K) :
    newmanFlagClosure d H ⊆ K :=
  fun s hs => hflag (show s ∈ newmanFlagClosure 2 K from
    fun t hts ht => hHK (hs t hts (ht.trans hd)))

/-- The pure d-dimensional part of a block is the down-closure of its `d+1`
vertex faces, not the induced complex on its entire vertex set. -/
def newmanComponentPart (d : ℕ) (C : Set (Finset α)) : Set (Finset α) :=
  {s | ∃ t ∈ C, t.card = d+1 ∧ s ⊆ t}

omit [DecidableEq α] in
@[simp] theorem mem_newmanComponentPart {d : ℕ} {C : Set (Finset α)} {s : Finset α} :
    s ∈ newmanComponentPart d C ↔ ∃ t ∈ C, t.card = d+1 ∧ s ⊆ t := Iff.rfl

omit [DecidableEq α] in
theorem newmanComponentPart_downward (d : ℕ) (C : Set (Finset α)) :
    DownwardFaces (newmanComponentPart d C) := by
  intro a ha b hab
  obtain ⟨t,ht,hd,hat⟩ := ha
  exact ⟨t,ht,hd,hab.trans hat⟩

omit [DecidableEq α] in
theorem newmanComponentPart_subset {d : ℕ} {K C : Set (Finset α)}
    (hK : DownwardFaces K) (hC : ComponentBlock d K C) : newmanComponentPart d C ⊆ K := by
  rintro s ⟨t,ht,_,hst⟩
  exact hK _ (hC.high t ht).1 s hst

omit [DecidableEq α] in
/-- All faces in the component belong to the flag closure of its pure d-part. -/
theorem ComponentBlock.subset_newmanFlagClosure_part {d : ℕ} {K C : Set (Finset α)}
    (hC : ComponentBlock d K C) (hK : DownwardFaces K) :
    C ⊆ newmanFlagClosure d (newmanComponentPart d C) := by
  intro s hs t hts ht
  obtain ⟨u,htu,hus,hu⟩ := Finset.exists_subsuperset_card_eq hts
    (show t.card ≤ d+1 by omega) (show d+1 ≤ s.card by have := (hC.high s hs).2; omega)
  have huK := hK s (hC.high s hs).1 u hus
  have huC := hC.closed s hs u huK (by omega) u hus (Finset.Subset.refl _) (by omega)
  exact ⟨u,huC,hu,htu⟩

omit [DecidableEq α] in
/-- Every high face of the flag closure belongs to the original strong block.
This is the partition assertion of Lemma 3.2, in the face-set model. -/
theorem ComponentBlock.mem_of_newmanFlagClosure_part {d : ℕ} {K C : Set (Finset α)}
    (hd : 2 ≤ d) (hK : DownwardFaces K) (hflag : IsFlagFaces K)
    (hC : ComponentBlock d K C) {s : Finset α}
    (hs : s ∈ newmanFlagClosure d (newmanComponentPart d C)) (hds : d < s.card) : s ∈ C := by
  have hsK := newmanFlagClosure_subset_flag hd (newmanComponentPart_subset hK hC) hflag hs
  obtain ⟨r,hrs,hr⟩ := Finset.exists_subset_card_eq (show d ≤ s.card by omega)
  obtain ⟨t,htC,_,hrt⟩ := hs r hrs hr.le
  exact hC.closed t htC s hsK hds r hrt hrs hr.ge

omit [DecidableEq α] in
/-- The high faces of a block and the closure of its d-part agree exactly. -/
theorem ComponentBlock.newmanFlagClosure_part_high_iff {d : ℕ} {K C : Set (Finset α)}
    (hd : 2 ≤ d) (hK : DownwardFaces K) (hflag : IsFlagFaces K)
    (hC : ComponentBlock d K C) {s : Finset α} (hs : d < s.card) :
    s ∈ newmanFlagClosure d (newmanComponentPart d C) ↔ s ∈ C :=
  ⟨fun h => hC.mem_of_newmanFlagClosure_part hd hK hflag h hs,
    fun h => hC.subset_newmanFlagClosure_part hK h⟩

/-- The induced-link condition from Lemma 3.5. A codimension-two face has a
link edge whenever its two link vertices are adjacent in the prescribed ambient graph. -/
def NewmanStarIn (d : ℕ) (H K : Set (Finset α)) : Prop :=
  ∀ s : Finset α, s.card = d-1 → ∀ u v : α, u ∉ s → v ∉ s → u ≠ v →
    insert u s ∈ H → insert v s ∈ H → ({u,v} : Finset α) ∈ K →
      insert u (insert v s) ∈ H

/-- The local induced-link condition of Lemma 3.5 for the d-part of every
strong component of a flag complex, even in the ambient graph. -/
theorem ComponentBlock.newmanStarIn_part {d : ℕ} {K C : Set (Finset α)}
    (hd : 2 ≤ d) (hK : DownwardFaces K) (hflag : IsFlagFaces K)
    (hC : ComponentBlock d K C) : NewmanStarIn d (newmanComponentPart d C) K := by
  intro s hs u v hu hv huv hsu hsv huvK
  let T := insert u (insert v s)
  have hTcard : T.card = d+1 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem (by simp [hu,huv]), Finset.card_insert_of_notMem hv,hs]
    omega
  have hsuK := newmanComponentPart_subset hK hC hsu
  have hsvK := newmanComponentPart_subset hK hC hsv
  have hT : T ∈ K := by
    apply hflag
    intro t ht htc
    by_cases hut : u ∈ t
    · by_cases hvt : v ∈ t
      · have hsub : ({u,v} : Finset α) ⊆ t :=
          Finset.insert_subset hut (Finset.singleton_subset_iff.mpr hvt)
        have he : t = {u,v} := Finset.eq_of_subset_of_card_le hsub (by simpa [huv] using htc) |>.symm
        exact he.symm ▸ huvK
      · apply hK _ hsuK t
        intro a ha
        have ha' := ht ha
        simp only [T, Finset.mem_insert] at ha' ⊢
        exact ha'.elim Or.inl fun h => h.elim (fun he => (hvt (he ▸ ha)).elim) Or.inr
    · apply hK _ hsvK t
      intro a ha
      have ha' := ht ha
      simp only [T, Finset.mem_insert] at ha'
      simpa only [Finset.mem_insert] using ha'.resolve_left (fun he => hut (he ▸ ha))
  obtain ⟨Q,hQ,_,hsub⟩ := hsu
  have hS : (insert u s).card = d := by rw [Finset.card_insert_of_notMem hu,hs]; omega
  have hST : insert u s ⊆ T := by
    intro a ha
    change a ∈ insert u (insert v s)
    simp only [Finset.mem_insert] at ha ⊢
    exact ha.elim Or.inl (Or.inr ∘ Or.inr)
  have hTC := hC.closed Q hQ T hT (by omega) (insert u s) hsub hST hS.ge
  exact ⟨T,hTC,hTcard,Finset.Subset.refl _⟩

/-- **Newman Lemma 3.3**, in the face-set model with crosspolytope top-family
terminal condition. The local complexes are the actual `(d-1)`-flag closures
of the pure d-parts of the strong blocks. -/
theorem almostHighCollapsible_of_newmanFlagClosure_components [Finite α]
    {d : ℕ} {K : Set (Finset α)} (hd : 2 ≤ d) (hK : DownwardFaces K)
    (hflag : IsFlagFaces K)
    (hlocal : ∀ i : StrongBlockIndex d K, AlmostHighCollapsible d
      (newmanFlagClosure d (newmanComponentPart d (strongBlock d K i)))) :
    AlmostHighCollapsible d K := by
  classical
  let := Fintype.ofFinite α
  have : Finite (StrongBlockIndex d K) :=
    Finite.of_surjective (Quotient.mk (strongBlockSetoid d K)) Quotient.mk_surjective
  let := Fintype.ofFinite (StrongBlockIndex d K)
  let C := strongBlock d K
  let F := fun i => newmanFlagClosure d (newmanComponentPart d (C i))
  apply almostHighCollapsible_of_component_cover C F Finset.univ hK
    (fun i _ => strongBlock_componentBlock d K i)
    (fun _ _ _ _ hne => strongBlock_disjoint hne)
  · intro s hs hds
    obtain ⟨i,hi⟩ := strongBlock_cover hs hds
    exact ⟨i,Finset.mem_univ _,hi⟩
  · intro i _
    let hi := strongBlock_componentBlock d K i
    exact ⟨newmanFlagClosure_subset_flag hd (newmanComponentPart_subset hK hi) hflag,
      hi.subset_newmanFlagClosure_part hK,hlocal i⟩

end TopComb.RandomGraph
