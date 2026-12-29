module

public import TopComb.Probability.RandomGraph.NewmanPairIndex

/-! # Small flag complexes

An actual flag complex with at most (2d+2) supported vertices,
minimum degree (2d), and no cone vertex, is the boundary of the
((d+1))-dimensional crosspolytope. Inducting on dimension and support
gives the small-vertex collapse dichotomy.
-/

@[expose] public section
noncomputable section
open Finset Set
open scoped Classical

namespace TopComb.RandomGraph

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The actual crosspolytope boundary, including its lower faces. -/
def NewmanCrosspolytopeFaces (d : ℕ) (K : Set (Finset α)) : Prop :=
  ∃ e : Fin (d+1) × Bool ↪ α, ∀ s, s ∈ K ↔ ∃ c, s ⊆ crosspolytopeFacet e c

/-- A flag complex contains any finite nonempty set of supported pairwise
adjacent vertices. The empty set is also a face if the support is nonempty. -/
theorem IsFlagFaces.mem_of_edges {K : Set (Finset α)} (hflag : IsFlagFaces K)
    (hK : DownwardFaces K) (hne : (newmanVertices K).Nonempty)
    {s : Finset α} (hs : s ⊆ newmanVertices K)
    (he : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → b ∈ newmanNeighbors K a) : s ∈ K := by
  apply hflag
  intro t ht hc
  by_cases h0 : t.card = 0
  · obtain ⟨v,hv⟩ := hne
    rw [Finset.card_eq_zero.mp h0]
    exact hK _ (mem_newmanVertices.mp hv) _ (empty_subset _)
  · by_cases h1 : t.card = 1
    · obtain ⟨v,rfl⟩ := card_eq_one.mp h1
      exact mem_newmanVertices.mp (hs (ht (mem_singleton_self _)))
    · obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (by omega : t.card = 2)
      exact (mem_newmanNeighbors.mp (he a (ht (by simp)) b (ht (by simp)) hab)).2

/-- The opposite-pair graph characterizes a genuine crosspolytope boundary. -/
theorem crosspolytopeFaces_of_pair_equiv {d : ℕ} {K : Set (Finset α)}
    (hflag : IsFlagFaces K) (hK : DownwardFaces K)
    (e : Fin (d+1) × Bool ≃ ↥(newmanVertices K))
    (hopp : ∀ i b, (e (i,!b)).1 ∉ newmanNeighbors K (e (i,b)).1)
    (hedge : ∀ i j : Fin (d+1), i ≠ j → ∀ b c, (e (j,c)).1 ∈ newmanNeighbors K (e (i,b)).1) :
    NewmanCrosspolytopeFaces d K := by
  let E := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hE (i : Fin (d+1)) (b : Bool) : E (i,b) = (e (i,b)).1 := rfl
  have hv (i : Fin (d+1)) (b : Bool) : E (i,b) ∈ newmanVertices K := (e (i,b)).2
  have hne : (newmanVertices K).Nonempty := ⟨E (0,false),hv 0 false⟩
  refine ⟨E,fun s => ⟨?_,?_⟩⟩
  · intro hs
    let c (i : Fin (d+1)) : Bool := decide (E (i,true) ∈ s)
    refine ⟨c,?_⟩
    intro v hvs
    let q := e.symm ⟨v,face_subset_newmanVertices hK hs hvs⟩
    have hvq : E q = v := by
      change (e q).1 = v
      simp [q]
    have hv' : E (q.1,q.2) ∈ s := hvq.symm ▸ hvs
    have hc : c q.1 = q.2 := by
      rcases q with ⟨i,b⟩
      cases b
      · have hn : E (i,true) ∉ s := by
          intro ht
          have hs2 : ({E (i,false),E (i,true)} : Finset α) ⊆ s :=
            insert_subset hv' (singleton_subset_iff.mpr ht)
          have he := hK _ hs _ hs2
          have hne : E (i,true) ≠ E (i,false) := fun h => by
            have h' := congrArg Prod.snd (E.injective h)
            contradiction
          exact hopp i false (mem_newmanNeighbors.mpr ⟨hne,he⟩)
        simp [c,hn]
      · simp [c,hv']
    exact mem_image.mpr ⟨q.1,mem_univ _,by rw [hc]; exact hvq⟩
  · rintro ⟨c,hsub⟩
    apply hK _ ?_ _ hsub
    apply hflag.mem_of_edges hK hne
    · intro v hvs
      obtain ⟨i,_,rfl⟩ := mem_image.mp hvs
      exact hv i (c i)
    · intro a ha b hb hne'
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      have hij : i ≠ j := fun h => hne' (by rw [h])
      exact hedge i j hij (c i) (c j)

/-- No cone vertex and minimum degree (2d) on at most (2d+2)
vertices force a unique nonneighbor at every supported vertex. -/
theorem crosspolytopeFaces_of_min_degree {d : ℕ} {K : Set (Finset α)}
    (hflag : IsFlagFaces K) (hK : DownwardFaces K)
    (hsize : (newmanVertices K).card ≤ 2*d+2)
    (hne : (newmanVertices K).Nonempty)
    (hmin : ∀ v ∈ newmanVertices K, 2*d ≤ newmanDegree K v)
    (hmiss : ∀ v ∈ newmanVertices K, ∃ w ∈ (newmanVertices K).erase v,
      w ∉ newmanNeighbors K v) : NewmanCrosspolytopeFaces d K := by
  let V := newmanVertices K
  change V.card ≤ 2*d+2 at hsize
  let M (v : α) := V.erase v \ newmanNeighbors K v
  have hm (v : α) (hv : v ∈ V) : (M v).card = 1 := by
    obtain ⟨w,hw,hwn⟩ := hmiss v hv
    have hpos : 0 < (M v).card := card_pos.mpr ⟨w,mem_sdiff.mpr ⟨hw,hwn⟩⟩
    have hc := card_sdiff_add_card_eq_card (newmanNeighbors_subset_erase hK v)
    change (M v).card + newmanDegree K v = (V.erase v).card at hc
    rw [card_erase_of_mem hv] at hc
    have hd := hmin v hv
    omega
  obtain ⟨v,hv⟩ := hne
  change v ∈ V at hv
  have hcard : V.card = 2*(d+1) := by
    have hpos : 0 < V.card := card_pos.mpr ⟨v,hv⟩
    have hc := card_sdiff_add_card_eq_card (newmanNeighbors_subset_erase hK v)
    change (M v).card + newmanDegree K v = (V.erase v).card at hc
    rw [hm v hv,card_erase_of_mem hv] at hc
    change 1 + newmanDegree K v = V.card - 1 at hc
    have hd := hmin v hv
    have hl : 2*d+2 ≤ V.card := by omega
    have hh : V.card = 2*d+2 := le_antisymm hsize hl
    simpa [Nat.mul_add] using hh
  have hex (v : ↥V) : ∃! w : α, w ∈ M v.1 := card_eq_one_iff_existsUnique.mp (hm v.1 v.2)
  let f (v : ↥V) : ↥V := ⟨(hex v).choose,mem_of_mem_erase (mem_sdiff.mp (hex v).choose_spec.1).1⟩
  have hfmem (v : ↥V) : (f v).1 ∈ M v.1 := (hex v).choose_spec.1
  have huniq (v w : ↥V) (hw : w.1 ∈ M v.1) : f v = w := by
    apply Subtype.ext
    exact ((hex v).choose_spec.2 _ hw).symm
  have hfn (v : ↥V) : f v ≠ v := fun h =>
    (mem_erase.mp (mem_sdiff.mp (hfmem v)).1).1 (congrArg Subtype.val h)
  have hfinv : Function.Involutive f := by
    intro v
    apply huniq
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun he => hfn v (Subtype.ext he.symm),v.2⟩,?_⟩
    exact fun h => (mem_sdiff.mp (hfmem v)).2 (newmanNeighbors_symm.mp h)
  have hvcard : Fintype.card ↥V = 2*(d+1) := by simpa using hcard
  obtain ⟨e,he⟩ := exists_pair_equiv f hfinv hfn hvcard
  apply crosspolytopeFaces_of_pair_equiv hflag hK e
  · intro i b
    rw [← he i b]
    exact (mem_sdiff.mp (hfmem (e (i,b)))).2
  · intro i j hij b c
    by_contra hn
    have hneq : (e (j,c)).1 ≠ (e (i,b)).1 := fun h =>
      hij (congrArg Prod.fst (e.injective (Subtype.ext h))).symm
    have hh : (e (j,c)).1 ∈ M (e (i,b)).1 :=
      mem_sdiff.mpr ⟨mem_erase.mpr ⟨hneq,(e (j,c)).2⟩,hn⟩
    have heq := huniq (e (i,b)) (e (j,c)) hh
    rw [he i b] at heq
    exact hij (congrArg Prod.fst (e.injective heq))

/-- The vertex count of any actual crosspolytope boundary. -/
theorem NewmanCrosspolytopeFaces.card_vertices {d : ℕ} {K : Set (Finset α)}
    (h : NewmanCrosspolytopeFaces d K) : (newmanVertices K).card = 2*(d+1) := by
  obtain ⟨e,he⟩ := h
  have heq : newmanVertices K = univ.map e := by
    ext v
    constructor
    · intro hv
      obtain ⟨c,hc⟩ := (he {v}).mp (mem_newmanVertices.mp hv)
      obtain ⟨i,_,hi⟩ := mem_image.mp (hc (mem_singleton_self _))
      exact mem_map.mpr ⟨(i,c i),mem_univ _,hi⟩
    · intro hv
      obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_map.mp hv
      exact mem_newmanVertices.mpr ((he _).mpr ⟨fun _ => b,
        singleton_subset_iff.mpr (mem_image.mpr ⟨i,mem_univ _,rfl⟩)⟩)
  rw [heq,card_map,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm]

omit [Fintype α] in
/-- An actual crosspolytope boundary is already a valid high-collapse residue. -/
theorem NewmanCrosspolytopeFaces.almostHigh {d : ℕ} {K : Set (Finset α)}
    (h : NewmanCrosspolytopeFaces d K) : AlmostHighCollapsible d K := by
  obtain ⟨e,he⟩ := h
  refine ⟨K,.refl _,?_⟩
  intro s hs hd
  obtain ⟨c,hc⟩ := (he _).mp hs
  refine ⟨e,c,eq_of_subset_of_card_le hc (by rw [crosspolytopeFacet_card]; omega),?_⟩
  intro b
  exact (he _).mpr ⟨b,Finset.Subset.rfl⟩


/-- The actual small-flag-complex collapse dichotomy, i.e. the ordinary
flag case of Newman's Lemma 4.1, including dimension zero. -/
theorem small_flag_highCollapsible_or_crosspolytope {d : ℕ} {K : Set (Finset α)}
    (hflag : IsFlagFaces K) (hK : DownwardFaces K)
    (hsize : (newmanVertices K).card ≤ 2*d+2) :
    HighCollapsible d K ∨ NewmanCrosspolytopeFaces d K := by
  classical
  induction d generalizing K with
  | zero =>
    by_cases hne : (newmanVertices K).Nonempty
    · by_cases hcone : ∃ v ∈ newmanVertices K,
          ∀ w ∈ newmanVertices K, w ≠ v → w ∈ newmanNeighbors K v
      · obtain ⟨v,hv,hu⟩ := hcone
        exact Or.inl (highCollapsible_of_coneAt hK (coneAt_of_universal hflag hK hv hu))
      · push Not at hcone
        apply Or.inr
        apply crosspolytopeFaces_of_min_degree hflag hK hsize hne (fun _ _ => Nat.zero_le _)
        intro v hv
        obtain ⟨w,hw,hneq,hn⟩ := hcone v hv
        exact ⟨w,mem_erase.mpr ⟨hneq,hw⟩,hn⟩
    · apply Or.inl
      apply highCollapsible_of_card_le
      intro s hs
      have hz := Finset.not_nonempty_iff_eq_empty.mp hne
      exact (card_le_card (face_subset_newmanVertices hK hs)).trans (by simp [hz])
  | succ d ih =>
    generalize hn : (newmanVertices K).card = n
    induction n using Nat.strong_induction_on generalizing K with
    | ind n ihN =>
      by_cases hne : (newmanVertices K).Nonempty
      · by_cases hcone : ∃ v ∈ newmanVertices K,
            ∀ w ∈ newmanVertices K, w ≠ v → w ∈ newmanNeighbors K v
        · obtain ⟨v,hv,hu⟩ := hcone
          exact Or.inl (highCollapsible_of_coneAt hK (coneAt_of_universal hflag hK hv hu))
        · by_cases hmin : ∀ v ∈ newmanVertices K, 2*(d+1) ≤ newmanDegree K v
          · push Not at hcone
            apply Or.inr
            apply crosspolytopeFaces_of_min_degree hflag hK hsize hne hmin
            intro v hv
            obtain ⟨w,hw,hneq,hn'⟩ := hcone v hv
            exact ⟨w,mem_erase.mpr ⟨hneq,hw⟩,hn'⟩
          · push Not at hmin
            obtain ⟨v,hv,hlo⟩ := hmin
            have hlinkcard : (newmanVertices (newmanVertexLink K v)).card < 2*d+2 := by
              rwa [← newmanDegree_eq_linkCard]
            have hlink : HighCollapsible d (newmanVertexLink K v) := by
              rcases ih (hflag.vertexLink hK v) (newmanVertexLink_downward hK v) hlinkcard.le with hc|hc
              · exact hc
              · have hh := hc.card_vertices
                omega
            have hdelflag : IsFlagFaces (newmanDeleteVertex K v) := hflag.induced _
            have hdownDel : DownwardFaces (newmanDeleteVertex K v) :=
              inducedFaces_downwardClosed _ _ hK
            have hdelcard : (newmanVertices (newmanDeleteVertex K v)).card < n := by
              rw [newmanVertices_delete,card_erase_of_mem hv,← hn]
              have hh := card_pos.mpr hne
              omega
            have hdelsize : (newmanVertices (newmanDeleteVertex K v)).card ≤ 2*(d+1)+2 := by
              omega
            rcases ihN _ hdelcard hdelflag hdownDel hdelsize rfl with hc|hc
            · exact Or.inl (highCollapsible_of_link_and_delete hlink hc)
            · have hh := hc.card_vertices
              omega
      · apply Or.inl
        apply highCollapsible_of_card_le
        intro s hs
        have hz := Finset.not_nonempty_iff_eq_empty.mp hne
        exact (card_le_card (face_subset_newmanVertices hK hs)).trans (by simp [hz])

end TopComb.RandomGraph
