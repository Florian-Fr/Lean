module

public import TopComb.StellarMoves.CliqueFlips

/-!
# Barycentric subdivisions and subdivisions of edges

Let `Δ'` be the subdivision of a finite complex `Δ` at an edge. This file shows that the barycentric
subdivisions of `Δ` and `Δ'` are connected, through flag complexes, by subdivisions of edges and
their inverses. The complex `Δ` is not assumed to be a flag complex.

Let `c false` and `c true` be the ends of the edge. The complexes of the sequence are the clique
complexes of graphs on the following vertices:

* `face X` for the faces `X` that do not contain the edge,
* `center G` for the sets `G` disjoint from the edge whose union with the edge is a face,
* `side t G` for the same sets `G` and the two ends `c t`.

In the barycentric subdivision of `Δ` the vertex `center G` stands for the face
`G ∪ {c false, c true}`, and there are no vertices `side t G`. In the barycentric subdivision of
`Δ'` with the vertex `v` the vertex `center G` stands for `G ∪ {v}` and `side t G` for
`G ∪ {c t, v}`. The relations `A t H G` and `B t H G`, for `H ⊆ G`, record which pairs have been
changed on the way:

* the vertex `side t G` is inserted by the subdivision of the edge between `face (G ∪ {c t})` and
  `center G` (`insert_side`);
* for `H ⊂ G` the edge between `face (H ∪ {c t})` and `center G` is exchanged for the edge between
  `side t H` and `side t G` (`side_flip`), and then the edge between `side t H` and `center G` is
  replaced by the edge between `center H` and `side t G` (`center_flip`).

The pairs `(H, G)` are treated in the order of decreasing size of `G`, and of `H` for equal sizes.

* `TopComb.StellarMoves.faceChains`: the complex of the chains of faces, as a complex on finite
  sets.
* `TopComb.StellarMoves.sameEdgeType_faceChains`: the main result of this file.

## References

* F. H. Lutz, E. Nevo, *Stellar theory for flag complexes*, arXiv:1302.5197.
-/

@[expose] public section

open PreAbstractSimplicialComplex SimpleGraph

namespace TopComb.StellarMoves

/-- The vertices of the complexes between the two barycentric subdivisions; the vertex `extra` is
used for the subdivisions. -/
inductive FlipVertex (ι : Type*)
  | face (X : Finset ι)
  | center (G : Finset ι)
  | side (t : Bool) (G : Finset ι)
  | extra
  deriving DecidableEq

namespace FlipVertex

variable {ι : Type*} [DecidableEq ι]

/-- The relation that generates the graphs. The relation `A t H G` says that the pair of the
vertices `face (H ∪ {c t})` and `center G` is no edge and, for `H ≠ G`, that `side t H` and
`side t G` are joined. The relation `B t H G` decides for `H ⊂ G` between the edge from `center H`
to `side t G` and the edge from `center G` to `side t H`. -/
def rel (c : Bool → ι) (A B : Bool → Finset ι → Finset ι → Prop) :
    FlipVertex ι → FlipVertex ι → Prop
  | face X, face Y => X ⊆ Y
  | face X, center G => X ⊆ G ∨ ∃ t H, X = insert (c t) H ∧ H ⊆ G ∧ ¬ A t H G
  | face X, side t G => X ⊆ insert (c t) G
  | center H, center G => H ⊆ G
  | center H, side t G => H = G ∨ (G ⊂ H ∧ ¬ B t G H) ∨ (H ⊂ G ∧ B t H G)
  | side t H, side t' G => t = t' ∧ H ⊂ G ∧ A t H G
  | _, _ => False

/-- The graph for the relations `A` and `B`. -/
def graph (c : Bool → ι) (A B : Bool → Finset ι → Finset ι → Prop) : SimpleGraph (FlipVertex ι) :=
  .fromRel (rel c A B)

/-- The vertices that occur: the vertex `side t G` occurs if `A t G G` holds. -/
def support (c : Bool → ι) (Δ : PreAbstractSimplicialComplex ι)
    (A : Bool → Finset ι → Finset ι → Prop) : Set (FlipVertex ι) := {v | match v with
  | face X => X ∈ Δ ∧ ¬ (c false ∈ X ∧ c true ∈ X)
  | center G => c false ∉ G ∧ c true ∉ G ∧ insert (c false) (insert (c true) G) ∈ Δ
  | side t G => c false ∉ G ∧ c true ∉ G ∧ insert (c false) (insert (c true) G) ∈ Δ ∧ A t G G
  | extra => False}

variable {c : Bool → ι} {Δ : PreAbstractSimplicialComplex ι}
  {A B A' B' : Bool → Finset ι → Finset ι → Prop} {b : Prop}

theorem insert_eq_insert_iff' {a : ι} {H K : Finset ι} (hH : a ∉ H) (hK : a ∉ K) :
    insert a H = insert a K ↔ H = K :=
  ⟨fun h => by rw [← Finset.erase_insert hH, h, Finset.erase_insert hK], fun h => h ▸ rfl⟩

theorem adj_iff {u w : FlipVertex ι} :
    (graph c A B).Adj u w ↔ u ≠ w ∧ (rel c A B u w ∨ rel c A B w u) := fromRel_adj _ _ _

/-- The position of a set relative to two nested sets. -/
theorem cases_of_ssubset {H G : Finset ι} (hHG : H ⊂ G) (K : Finset ι) :
    K = G ∨ K = H ∨ G ⊂ K ∨ (H ⊂ K ∧ K ⊂ G) ∨ K ⊂ H ∨ (¬ K ⊆ G ∧ ¬ G ⊆ K) ∨
      (K ⊂ G ∧ ¬ K ⊆ H ∧ ¬ H ⊆ K) := by
  simp only [Finset.ssubset_iff_subset_ne]
  have h1 : K ⊆ H → K ⊆ G := fun h => h.trans hHG.subset
  by_cases e1 : K = G
  · exact .inl e1
  by_cases e2 : K = H
  · exact .inr (.inl e2)
  have := Ne.symm e1
  have := Ne.symm e2
  tauto

theorem insert_eq_insert_side_iff (hc : c false ≠ c true) {t t' : Bool} {H K : Finset ι}
    (hH : ∀ t, c t ∉ H) (hK : ∀ t, c t ∉ K) :
    insert (c t) H = insert (c t') K ↔ t' = t ∧ K = H := by
  constructor
  · intro h
    have ht : t' = t := by
      by_contra hne
      have h3 : c t' ∈ insert (c t) H := h ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.1 h3 with h3 | h3
      · cases t <;> cases t' <;> simp_all
      · exact hH _ h3
    subst ht
    exact ⟨rfl, ((insert_eq_insert_iff' (hH _) (hK _)).1 h).symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem rel_face_center {t : Bool} {H K : Finset ι} (hc : c false ≠ c true)
    (hH : ∀ t, c t ∉ H) (hK : ∀ t, c t ∉ K) :
    (insert (c t) H ⊆ K ∨ ∃ t' H', insert (c t) H = insert (c t') H' ∧ H' ⊆ K ∧ ¬ A t' H' K) ↔
      H ⊆ K ∧ ¬ A t H K := by
  constructor
  · rintro (h | ⟨t', H', h, h1, h2⟩)
    · exact absurd (h (Finset.mem_insert_self _ _)) (hK t)
    · obtain ⟨rfl, rfl⟩ := (insert_eq_insert_side_iff hc hH fun t h => hK t (h1 h)).1 h
      exact ⟨h1, h2⟩
  · exact fun h => .inr ⟨t, H, rfl, h⟩

theorem insert_side_mem (hc : c false ≠ c true) {H : Finset ι}
    (hH : insert (c false) (insert (c true) H) ∈ Δ) (hHc : ∀ t, c t ∉ H) (t : Bool) :
    face (insert (c t) H) ∈ support c Δ A := by
  refine ⟨(Δ.isRelLowerSet_faces hH).2 ?_ (Finset.insert_nonempty _ _), ?_⟩
  · cases t
    · exact Finset.insert_subset_insert _ (Finset.subset_insert _ _)
    · exact Finset.subset_insert _ _
  · rintro ⟨h, h'⟩
    cases t
    · exact (Finset.mem_insert.1 h').elim (fun h => hc h.symm) (hHc _)
    · exact (Finset.mem_insert.1 h).elim hc (hHc _)

theorem rel_update (hc : c false ≠ c true) {t : Bool} {H G : Finset ι} (hH : ∀ t, c t ∉ H)
    (hG : ∀ t, c t ∉ G) (X L : Finset ι) :
    ((X ⊆ L ∨ ∃ t H, X = insert (c t) H ∧ H ⊆ L ∧ ¬ A t H L) ∧
      (X = insert (c t) H → ¬ L = G)) ↔ X ⊆ L ∨ ∃ t₁ H₁, X = insert (c t₁) H₁ ∧ H₁ ⊆ L ∧
        ¬ (A t₁ H₁ L ∨ t₁ = t ∧ H₁ = H ∧ L = G) := by
  constructor
  · rintro ⟨h | ⟨t₁, J, rfl, hJ, hAJ⟩, h'⟩
    · exact .inl h
    · refine .inr ⟨t₁, J, rfl, hJ, ?_⟩
      rintro (h | ⟨rfl, rfl, h⟩)
      · exact hAJ h
      · exact h' rfl h
  · rintro (h | ⟨t₁, J, rfl, hJ, hAJ⟩)
    · refine ⟨.inl h, ?_⟩
      rintro rfl rfl
      exact hG _ (h (Finset.mem_insert_self _ _))
    · refine ⟨.inr ⟨t₁, J, rfl, hJ, fun h => hAJ (.inl h)⟩, ?_⟩
      rintro h rfl
      obtain ⟨rfl, rfl⟩ := (insert_eq_insert_side_iff hc (fun t h => hG t (hJ h)) hH).1 h
      exact hAJ (.inr ⟨rfl, rfl, rfl⟩)

/-- The exchange of the edge between `face (H ∪ {c t})` and `center G` for the edge between
`side t H` and `side t G`. -/
theorem side_flip (hc : c false ≠ c true) {t : Bool} {H G : Finset ι} (hHG : H ⊂ G)
    (hG : center G ∈ support c Δ A) (hdiag : ∀ t G, center G ∈ support c Δ A → A t G G)
    (hA : ¬ A t H G) (hB : ¬ B t H G)
    (hA' : ∀ t' H' G', A' t' H' G' ↔ A t' H' G' ∨ (t' = t ∧ H' = H ∧ G' = G))
    (h1 : ∀ K, center K ∈ support c Δ A → G ⊂ K → A t H K ∧ A t G K ∧ B t H K ∧ B t G K)
    (h2 : ∀ K, H ⊂ K → K ⊂ G → A t K G ∧ B t K G ∧ ¬ A t H K ∧ ¬ B t H K)
    (h3 : ∀ J, J ⊂ H → ¬ A t J G ∧ ¬ A t J H ∧ ¬ B t J G ∧ ¬ B t J H) :
    EdgeConnected b ((graph c A B).supportedCliqueComplex (support c Δ A))
      ((graph c A' B).supportedCliqueComplex (support c Δ A)) := by
  have hGH : G ≠ H := hHG.ne'
  have hct : c t ∉ G := by cases t; exacts [hG.1, hG.2.1]
  have hctH : c t ∉ H := fun h => hct (hHG.subset h)
  have hc' : ∀ t', t' ≠ t → c t' ≠ c t := by
    intro t' h
    cases t <;> cases t' <;> simp_all [Ne.symm]
  have hH : center H ∈ support c Δ A :=
    ⟨fun h => hG.1 (hHG.subset h), fun h => hG.2.1 (hHG.subset h),
      (Δ.isRelLowerSet_faces hG.2.2).2 (Finset.insert_subset_insert _
        (Finset.insert_subset_insert _ hHG.subset)) (Finset.insert_nonempty _ _)⟩
  have hdG := fun t => hdiag t G hG
  have hdH := fun t => hdiag t H hH
  have hGc : ∀ t, c t ∉ G := by intro t; cases t; exacts [hG.1, hG.2.1]
  have hHc : ∀ t, c t ∉ H := fun t h => hGc t (hHG.subset h)
  refine edgeConnected_of_exchange (q := face (insert (c t) H)) (r := side t G)
    (s := side t H) (v := extra) hG ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact insert_side_mem hc ((Δ.isRelLowerSet_faces hG.2.2).2 (Finset.insert_subset_insert _
      (Finset.insert_subset_insert _ hHG.subset)) (Finset.insert_nonempty _ _)) hHc t
  · exact ⟨hG.1, hG.2.1, hG.2.2, hdG _⟩
  · exact ⟨hHc _, hHc _, (Δ.isRelLowerSet_faces hG.2.2).2 (Finset.insert_subset_insert _
      (Finset.insert_subset_insert _ hHG.subset)) (Finset.insert_nonempty _ _), hdH _⟩
  · simp only [adj_iff, rel, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    exact .inr (.inr ⟨t, H, rfl, hHG.subset, hA⟩)
  · simp only [adj_iff, rel, ne_eq, true_and]
    refine ⟨by simpa using hGH, .inr ⟨hHG, (hA' _ _ _).2 (.inr ⟨rfl, rfl, rfl⟩)⟩⟩
  · exact fun h => h
  · rintro (X | K | ⟨t', K⟩ | -) hu (Y | L | ⟨t'', L⟩ | -) hw <;>
      simp only [adj_iff, rel, or_false, false_or, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
        false_and, and_false, and_true, not_and, hA', face.injEq, center.injEq, side.injEq]
    · exact rel_update hc hHc hGc X L
    · rw [← rel_update hc hHc hGc Y K]
      exact and_congr_right fun _ => ⟨fun h h1 h2 => h h2 h1, fun h h1 h2 => h h2 h1⟩
    · grind
  · rintro (X | K | ⟨t', K⟩ | -) hu <;>
      simp only [adj_iff, rel, or_false, false_or, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
        and_false, and_true, not_and, hA', face.injEq, center.injEq, side.injEq]
    · have hsub : ∀ {J : Finset ι}, J ⊆ H → J ⊆ G := fun h => h.trans hHG.subset
      constructor
      · rintro ⟨h, h'⟩
        have key : X ⊆ insert (c t) H := by
          rcases h' with rfl | ⟨hne, h' | h'⟩
          · exact subset_rfl
          · exact h'
          · have hX : c t ∈ X := h' (Finset.mem_insert_self _ _)
            rcases h with h | ⟨t', J, rfl, hJ, hAJ⟩
            · exact absurd (h hX) hct
            · have ht : t' = t := by
                by_contra hne
                rcases Finset.mem_insert.1 hX with h | h
                · exact hc' t' hne h.symm
                · exact hct (hJ h)
              subst ht
              rw [Finset.insert_subset_insert_iff hctH] at h'
              rcases h'.eq_or_ssubset with rfl | h'
              · exact subset_rfl
              rcases hJ.eq_or_ssubset with rfl | hJ
              · exact absurd (hdG _) hAJ
              · exact absurd (h2 J h' hJ).1 hAJ
        exact ⟨key.trans (Finset.insert_subset_insert _ hHG.subset), key⟩
      · rintro ⟨-, h⟩
        refine ⟨?_, ?_⟩
        · by_cases hX : c t ∈ X
          · refine .inr ⟨t, X.erase (c t), (Finset.insert_erase hX).symm, ?_, ?_⟩
            · exact hsub (Finset.subset_insert_iff.1 h)
            · rcases (Finset.subset_insert_iff.1 h).eq_or_ssubset with h | h
              · rwa [h]
              · exact (h3 _ h).1
          · exact .inl (hsub ((Finset.subset_insert_iff_of_notMem hX).1 h))
        · by_cases e : X = insert (c t) H
          · exact .inl e
          · exact .inr ⟨e, .inl h⟩
    · rw [rel_face_center hc hHc (by intro t; cases t; exacts [hu.1, hu.2.1])]
      rcases cases_of_ssubset hHG K with rfl | rfl | h | ⟨h, h'⟩ | h | ⟨h, h'⟩ | ⟨h, h', h''⟩
      · simp [hHG, hHG.subset, hA, hB]
      · simp [hdH, hHG, hHG.not_subset, hHG.ne, hB, hHG.asymm]
      · have := h1 K hu h
        simp [this, h.ne', h.not_subset, h.asymm]
      · have := h2 K h h'
        simp [this, h, h', h.subset, h'.subset, em]
      · have := h3 K h
        have h5 := h.trans hHG
        simp [this, h, h5.ne, h5.asymm, h.not_subset]
      · have : K ≠ G := fun e => h e.subset
        have e1 : ¬ G ⊂ K := fun e => h' e.subset
        have e2 : ¬ K ⊂ G := fun e => h e.subset
        simp [this, h, h', e1, e2]
      · have : K ≠ H := fun e => h' e.subset
        have e1 : ¬ H ⊂ K := fun e => h'' e.subset
        have e2 : ¬ K ⊂ H := fun e => h' e.subset
        simp [this, h'', e1, e2]
    · by_cases ht : t' = t
      · subst ht
        have hK : c t' ∉ K := by cases t'; exacts [hu.1, hu.2.1]
        rw [Finset.insert_subset_insert_iff hctH]
        rcases cases_of_ssubset hHG K with rfl | rfl | h | ⟨h, h'⟩ | h | ⟨h, h'⟩ | ⟨h, h', h''⟩
        · simp [hHG, hHG.subset, em]
        · simp [hHG, hHG.ne, hGH, hB]
        · have := h1 K ⟨hu.1, hu.2.1, hu.2.2.1⟩ h
          have h5 := hHG.trans h
          simp [this, h, h5, h.ne, h.ne', h5.subset, h5.ne', h.asymm]
        · have := h2 K h h'
          simp [this, h, h', h.ne', h'.ne, h'.ne', h.asymm, h'.asymm]
        · have := h3 K h
          have h5 := h.trans hHG
          simp [this, h.not_subset, h5.ne, h.ne, h5.asymm]
        · have : K ≠ G := fun e => h e.subset
          have e1 : ¬ G ⊂ K := fun e => h' e.subset
          have e2 : ¬ K ⊂ G := fun e => h e.subset
          simp [this, this.symm, e1, e2]
        · have : K ≠ H := fun e => h' e.subset
          have e1 : ¬ H ⊂ K := fun e => h'' e.subset
          have e2 : ¬ K ⊂ H := fun e => h' e.subset
          simp [this, h'', e1, e2]
      · have : ¬ insert (c t) H ⊆ insert (c t') K := by
          intro h
          rcases Finset.mem_insert.1 (h (Finset.mem_insert_self _ _)) with h | h
          · exact hc' t' ht h.symm
          · cases t
            exacts [hu.1 h, hu.2.1 h]
        simp [ht, Ne.symm ht, this]

/-- The exchange of the edge between `side t H` and `center G` for the edge between `center H` and
`side t G`. -/
theorem center_flip (hc : c false ≠ c true) {t : Bool} {H G : Finset ι} (hHG : H ⊂ G)
    (hG : center G ∈ support c Δ A) (hdiag : ∀ t G, center G ∈ support c Δ A → A t G G)
    (hA : A t H G) (hB : ¬ B t H G)
    (hB' : ∀ t' H' G', B' t' H' G' ↔ B t' H' G' ∨ (t' = t ∧ H' = H ∧ G' = G))
    (h1 : ∀ K, center K ∈ support c Δ A → G ⊂ K → A t H K ∧ A t G K ∧ B t H K ∧ B t G K)
    (h2 : ∀ K, H ⊂ K → K ⊂ G → A t K G ∧ B t K G ∧ ¬ A t H K ∧ ¬ B t H K)
    (h3 : ∀ J, J ⊂ H → ¬ A t J G ∧ ¬ A t J H ∧ ¬ B t J G ∧ ¬ B t J H) :
    EdgeConnected b ((graph c A B).supportedCliqueComplex (support c Δ A))
      ((graph c A B').supportedCliqueComplex (support c Δ A)) := by
  have hGH : G ≠ H := hHG.ne'
  have hct : c t ∉ G := by cases t; exacts [hG.1, hG.2.1]
  have hctH : c t ∉ H := fun h => hct (hHG.subset h)
  have hc' : ∀ t', t' ≠ t → c t' ≠ c t := by
    intro t' h
    cases t <;> cases t' <;> simp_all [Ne.symm]
  have hGc : ∀ t, c t ∉ G := by intro t; cases t; exacts [hG.1, hG.2.1]
  have hHc : ∀ t, c t ∉ H := fun t h => hGc t (hHG.subset h)
  have hH : insert (c false) (insert (c true) H) ∈ Δ := (Δ.isRelLowerSet_faces hG.2.2).2
    (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ hHG.subset))
    (Finset.insert_nonempty _ _)
  have hdG := fun t => hdiag t G hG
  have hdH := fun t => hdiag t H ⟨hHc false, hHc true, hH⟩
  have hside : ∀ {t' : Bool} {J K : Finset ι}, c t' ∉ G → insert (c t') J ⊆ insert (c t) K →
      K ⊆ G → t' = t := by
    intro t' J K h h' hK
    by_contra hne
    rcases Finset.mem_insert.1 (h' (Finset.mem_insert_self _ _)) with h1 | h1
    · exact hc' t' hne h1
    · exact h (hK h1)
  refine edgeConnected_of_exchange (q := side t H) (r := side t G)
    (s := center H) (v := extra) hG ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨hHc _, hHc _, hH, hdH _⟩
  · exact ⟨hG.1, hG.2.1, hG.2.2, hdG _⟩
  · exact ⟨hHc _, hHc _, hH⟩
  · simp only [adj_iff, rel, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    exact .inl (.inr (.inl ⟨hHG, hB⟩))
  · simp only [adj_iff, rel, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    exact .inr (.inr (.inr ⟨hHG, (hB' _ _ _).2 (.inr ⟨rfl, rfl, rfl⟩)⟩))
  · exact fun h => h
  · rintro (X | K | ⟨t', K⟩ | -) hu (Y | L | ⟨t'', L⟩ | -) hw <;>
      simp only [adj_iff, rel, or_false, false_or, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
        false_and, and_false, and_true, not_and, hB', face.injEq, center.injEq, side.injEq]
    · have := hHG.asymm
      grind
    · have := hHG.asymm
      grind
  · rintro (X | K | ⟨t', K⟩ | -) hu <;>
      simp only [adj_iff, rel, or_false, false_or, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
        and_false, and_true, not_and, hB', center.injEq, side.injEq]
    · constructor
      · rintro ⟨h, h'⟩
        refine ⟨h'.trans (Finset.insert_subset_insert _ hHG.subset), ?_⟩
        rcases h with h | ⟨t', J, rfl, hJ, hAJ⟩
        · exact .inl ((Finset.subset_insert_iff_of_notMem fun hX => hct (h hX)).1 h')
        · obtain rfl := hside (hGc t') h' hHG.subset
          rw [Finset.insert_subset_insert_iff fun h => hct (hJ h)] at h'
          rcases h'.eq_or_ssubset with rfl | h'
          · exact absurd hA hAJ
          · exact .inr ⟨t', J, rfl, h'.subset, (h3 J h').2.1⟩
      · rintro ⟨h, h' | ⟨t', J, rfl, hJ, hAJ⟩⟩
        · exact ⟨.inl (h'.trans hHG.subset), h'.trans (Finset.subset_insert _ _)⟩
        · obtain rfl := hside (hGc t') h subset_rfl
          rcases hJ.eq_or_ssubset with rfl | hJ
          · exact absurd (hdH _) hAJ
          · exact ⟨.inr ⟨t', J, rfl, (hJ.trans hHG).subset, (h3 J hJ).1⟩,
              Finset.insert_subset_insert _ hJ.subset⟩
    · rcases cases_of_ssubset hHG K with rfl | rfl | h | ⟨h, h'⟩ | h | ⟨h, h'⟩ | ⟨h, h', h''⟩
      · simp [hHG, hHG.subset, hB, em]
      · simp [hHG, hHG.subset, hHG.ne]
      · have := h1 K hu h
        have h5 := hHG.trans h
        simp [this, h.ne', h5.ne', h5.asymm, h.asymm]
      · have := h2 K h h'
        simp [this, h, h', h.subset, h'.subset, em]
      · have := h3 K h
        have h5 := h.trans hHG
        simp [this, h.ne, h5.ne, h5.asymm, h.asymm]
      · have : K ≠ G := fun e => h e.subset
        have e1 : ¬ G ⊂ K := fun e => h' e.subset
        have e2 : ¬ K ⊂ G := fun e => h e.subset
        simp [this, h, h', e1, e2]
      · have : K ≠ H := fun e => h' e.subset
        have e1 : ¬ H ⊂ K := fun e => h'' e.subset
        have e2 : ¬ K ⊂ H := fun e => h' e.subset
        simp [this, h'', h', e1, e2]
    · by_cases ht : t' = t
      · subst ht
        rcases cases_of_ssubset hHG K with rfl | rfl | h | ⟨h, h'⟩ | h | ⟨h, h'⟩ | ⟨h, h', h''⟩
        · simp [hHG, hA, em]
        · simp [hHG, hHG.ne, hA, hB]
        · have := h1 K ⟨hu.1, hu.2.1, hu.2.2.1⟩ h
          have h5 := hHG.trans h
          simp [this, h, h5, h.ne, h.ne', h5.ne', h.asymm]
        · have := h2 K h h'
          simp [this, h, h', h.ne, h.ne', h'.ne, h'.ne', h.asymm, h'.asymm]
        · have := h3 K h
          have h5 := h.trans hHG
          simp [this, h.ne, h.ne', h5.ne, h5.asymm, h.asymm]
        · have : K ≠ G := fun e => h e.subset
          have e1 : ¬ G ⊂ K := fun e => h' e.subset
          have e2 : ¬ K ⊂ G := fun e => h e.subset
          simp [this, this.symm, e1, e2]
        · have : K ≠ H := fun e => h' e.subset
          have e1 : ¬ H ⊂ K := fun e => h'' e.subset
          have e2 : ¬ K ⊂ H := fun e => h' e.subset
          simp [this, this.symm, e1, e2]
      · simp [ht, Ne.symm ht]

/-- The insertion of the vertex `side t G` is the subdivision of the edge between
`face (G ∪ {c t})` and `center G`. -/
theorem insert_side (hc : c false ≠ c true) {t : Bool} {G : Finset ι}
    (hG : center G ∈ support c Δ A) (hdiag : ∀ t H G, A t H G → H = G) (hA : ¬ A t G G)
    (hB : ∀ t H G, ¬ B t H G)
    (hA' : ∀ t' H' G', A' t' H' G' ↔ A t' H' G' ∨ (t' = t ∧ H' = G ∧ G' = G)) :
    EdgeConnected b ((graph c A B).supportedCliqueComplex (support c Δ A))
      ((graph c A' B).supportedCliqueComplex (support c Δ A')) := by
  have hGc : ∀ t, c t ∉ G := by intro t; cases t; exacts [hG.1, hG.2.1]
  have hc' : ∀ t', t' ≠ t → c t' ≠ c t := by
    intro t' h
    cases t <;> cases t' <;> simp_all [Ne.symm]
  have hS : support c Δ A' = insert (side t G) (support c Δ A) := by
    ext (X | K | ⟨t', K⟩ | -)
    · simp [support]
    · simp [support]
    · simp only [support, Set.mem_insert_iff, side.injEq, hA']
      change _ ∧ _ ∧ _ ∧ _ ↔ _ ∨ (_ ∧ _ ∧ _ ∧ _)
      constructor
      · rintro ⟨h1, h2, h3, h | ⟨rfl, rfl, -⟩⟩
        · exact .inr ⟨h1, h2, h3, h⟩
        · exact .inl ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨h1, h2, h3, h⟩)
        · exact ⟨hG.1, hG.2.1, hG.2.2, .inr ⟨rfl, rfl, rfl⟩⟩
        · exact ⟨h1, h2, h3, .inl h⟩
    · simp [support]
  rw [hS]
  refine edgeConnected_of_insert (q := face (insert (c t) G)) hG ?_ ?_ ?_ ?_ ?_
  · exact insert_side_mem hc hG.2.2 hGc t
  · simp only [adj_iff, rel, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    exact .inr (.inr ⟨t, G, rfl, subset_rfl, hA⟩)
  · exact fun h => hA h.2.2.2
  · rintro (X | K | ⟨t', K⟩ | -) hu (Y | L | ⟨t'', L⟩ | -) hw <;>
      simp only [adj_iff, rel, or_false, false_or, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
        false_and, and_false, and_true, not_and, hA', face.injEq, center.injEq, side.injEq]
    · exact (rel_update hc hGc hGc X L).symm
    · rw [← rel_update hc hGc hGc Y K]
      exact and_congr_right fun _ => ⟨fun h h1 h2 => h h2 h1, fun h h1 h2 => h h2 h1⟩
    · grind
  · rintro (X | K | ⟨t', K⟩ | -) hu <;>
      simp only [adj_iff, rel, or_false, false_or, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
        and_false, and_true, not_and, hA', face.injEq, center.injEq, side.injEq]
    · constructor
      · intro h
        refine ⟨?_, ?_⟩
        · by_cases hX : c t ∈ X
          · refine .inr ⟨t, X.erase (c t), (Finset.insert_erase hX).symm,
              Finset.subset_insert_iff.1 h, fun h' => hA ?_⟩
            rwa [hdiag _ _ _ h'] at h'
          · exact .inl ((Finset.subset_insert_iff_of_notMem hX).1 h)
        · by_cases e : X = insert (c t) G
          · exact .inl e
          · exact .inr ⟨e, .inl h⟩
      · rintro ⟨h | ⟨t', J, rfl, hJ, -⟩, h' | ⟨-, h' | h'⟩⟩
        · exact h'.subset
        · exact h'
        · exact absurd (h (h' (Finset.mem_insert_self _ _))) (hGc t)
        · exact h'.subset
        · exact h'
        · rcases Finset.mem_insert.1 (h' (Finset.mem_insert_self _ _)) with h | h
          · rw [h]
            exact Finset.insert_subset_insert _ hJ
          · exact absurd (hJ h) (hGc t)
    · rw [rel_face_center hc hGc (by intro t; cases t; exacts [hu.1, hu.2.1])]
      simp only [hB, not_false_eq_true, and_true, and_false, or_false]
      constructor
      · rintro (rfl | h)
        · exact ⟨.inl rfl, subset_rfl, hA⟩
        · exact ⟨.inr ⟨h.ne', .inr h.subset⟩, h.subset, fun h' => h.ne (hdiag _ _ _ h')⟩
      · rintro ⟨-, h, -⟩
        exact h.eq_or_ssubset.imp Eq.symm id
    · have hu' : A t' K K := hu.2.2.2
      simp only [hB, not_false_eq_true, and_true, and_false, or_false]
      constructor
      · rintro ⟨h1, ⟨rfl, h2, h3 | h3⟩ | ⟨rfl, h2, h3 | ⟨-, h3⟩⟩⟩
        · exact absurd (hdiag _ _ _ h3) h2.ne
        · exact absurd h3 h2.ne'
        · exact absurd (hdiag _ _ _ h3) h2.ne
        · exact absurd h3 h2.ne
      · rintro ⟨h1, h2⟩
        have hK : ∀ t, c t ∉ K := by intro t; cases t; exacts [hu.1, hu.2.1]
        have ht : t = t' := by
          by_contra hne
          rcases Finset.mem_insert.1 (h2 (Finset.mem_insert_self _ _)) with h | h
          · exact hc' t' (Ne.symm hne) h.symm
          · exact hK _ h
        subst ht
        rw [Finset.insert_subset_insert_iff (hGc t)] at h2
        obtain rfl : G = K := h1.elim id fun h => (h.not_subset h2).elim
        exact absurd hu' hA

/-- The relation `A` after the insertion of the vertices `side t G` with `(t, G) ∈ I` and the
exchanges for the triples in `D`. -/
def stateA (I : Finset (Bool × Finset ι)) (D : Finset (Bool × Finset ι × Finset ι)) (t : Bool)
    (H G : Finset ι) : Prop := (H = G ∧ (t, G) ∈ I) ∨ (t, H, G) ∈ D

/-- The relation `B` after the exchanges for the triples in `D`. -/
def stateB (D : Finset (Bool × Finset ι × Finset ι)) (t : Bool) (H G : Finset ι) : Prop :=
  (t, H, G) ∈ D

/-- The clique complex of the graph for the relations `A` and `B`. -/
def stateComplex (c : Bool → ι) (Δ : PreAbstractSimplicialComplex ι)
    (A B : Bool → Finset ι → Finset ι → Prop) : PreAbstractSimplicialComplex (FlipVertex ι) :=
  (graph c A B).supportedCliqueComplex (support c Δ A)

/-- The insertion of all vertices `side t G` with `(t, G) ∈ I`. -/
theorem edgeConnected_insert_sides (hc : c false ≠ c true) (I : Finset (Bool × Finset ι))
    (hI : ∀ p ∈ I, center p.2 ∈ support c Δ (stateA ∅ ∅)) :
    EdgeConnected b (stateComplex c Δ (stateA ∅ ∅) (stateB ∅))
      (stateComplex c Δ (stateA I ∅) (stateB ∅)) := by
  induction I using Finset.induction_on with
  | empty => exact .refl _
  | insert p I hp ih =>
    refine (ih fun q hq => hI q (Finset.mem_insert_of_mem hq)).trans ?_
    obtain ⟨t, G⟩ := p
    refine insert_side hc (t := t) (G := G) (hI _ (Finset.mem_insert_self _ _)) ?_ ?_ ?_ ?_
    · rintro t H G (h | h)
      exacts [h.1, absurd h (Finset.notMem_empty _)]
    · rintro (h | h)
      exacts [hp h.2, absurd h (Finset.notMem_empty _)]
    · exact fun t H G h => absurd h (Finset.notMem_empty _)
    · intro t' H' G'
      simp only [stateA, Finset.notMem_empty, or_false, Finset.mem_insert, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, ⟨rfl, rfl⟩ | h⟩
        exacts [.inr ⟨rfl, rfl, rfl⟩, .inl ⟨rfl, h⟩]
      · rintro (⟨rfl, h⟩ | ⟨rfl, rfl, rfl⟩)
        exacts [⟨rfl, .inr h⟩, ⟨rfl, .inl ⟨rfl, rfl⟩⟩]

/-- The exchanges for a set `D` of triples that contains with `(t, H, G)` all triples which come
before it. -/
theorem edgeConnected_flips (hc : c false ≠ c true) {I : Finset (Bool × Finset ι)}
    (hI : ∀ t G, center G ∈ support c Δ (stateA ∅ ∅) → (t, G) ∈ I)
    (D : Finset (Bool × Finset ι × Finset ι))
    (hD : ∀ t H G, (t, H, G) ∈ D → H ⊂ G ∧ center G ∈ support c Δ (stateA ∅ ∅))
    (hinv : ∀ t H G, (t, H, G) ∈ D → ∀ t' H' G', H' ⊂ G' →
      center G' ∈ support c Δ (stateA ∅ ∅) →
      (G.card < G'.card ∨ (G.card = G'.card ∧ H.card < H'.card)) → (t', H', G') ∈ D) :
    EdgeConnected b (stateComplex c Δ (stateA I ∅) (stateB ∅))
      (stateComplex c Δ (stateA I D) (stateB D)) := by
  induction hn : D.card generalizing D with
  | zero =>
    rw [Finset.card_eq_zero.1 hn]
    exact .refl _
  | succ n ih =>
    obtain ⟨⟨t, H, G⟩, hp, hmin⟩ := D.exists_min_image
      (fun p => toLex (p.2.2.card, p.2.1.card)) (Finset.card_pos.1 (by omega))
    have hmin' : ∀ t' H' G', (t', H', G') ∈ D →
        G.card < G'.card ∨ (G.card = G'.card ∧ H.card ≤ H'.card) := fun t' H' G' h => by
      have := hmin _ h
      rwa [Prod.Lex.toLex_le_toLex] at this
    obtain ⟨hHG, hG⟩ := hD _ _ _ hp
    set D' := D.erase (t, H, G) with hD'
    have hmem : ∀ {q}, q ∈ D' ↔ q ≠ (t, H, G) ∧ q ∈ D := Finset.mem_erase
    refine (ih D' (fun t H G h => hD _ _ _ (hmem.1 h).2) ?_ ?_).trans ?_
    · intro t₁ H₁ G₁ h₁ t₂ H₂ G₂ h₂ h₃ h₄
      refine hmem.2 ⟨?_, hinv _ _ _ (hmem.1 h₁).2 _ _ _ h₂ h₃ h₄⟩
      rintro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have := hmin' _ _ _ (hmem.1 h₁).2
      omega
    · rw [hD', Finset.card_erase_of_mem hp, hn]
      rfl
    -- the conditions of the two exchanges
    have hsub : ∀ {K}, center K ∈ support c Δ (stateA I D') → G ⊂ K → ∀ J, J ⊂ K →
        (t, J, K) ∈ D' := by
      intro K hK h J hJ
      refine hmem.2 ⟨?_, hinv _ _ _ hp _ _ _ hJ hK (.inl (Finset.card_lt_card h))⟩
      intro h'
      simp only [Prod.mk.injEq] at h'
      exact h.ne h'.2.2.symm
    have hnot : ∀ J K, (K.card < G.card ∨ (K.card = G.card ∧ J.card < H.card)) →
        (t, J, K) ∉ D' := by
      intro J K h h'
      have := hmin' _ _ _ (hmem.1 h').2
      omega
    have hself : (t, H, G) ∉ D' := fun h => (hmem.1 h).1 rfl
    have hDD : ∀ t' H' G', (t', H', G') ∈ D ↔ (t', H', G') ∈ D' ∨ (t' = t ∧ H' = H ∧ G' = G) := by
      intro t' H' G'
      rw [hmem]
      simp only [ne_eq, Prod.mk.injEq]
      constructor
      · intro h
        by_cases e : t' = t ∧ H' = H ∧ G' = G
        exacts [.inr e, .inl ⟨e, h⟩]
      · rintro (h | ⟨rfl, rfl, rfl⟩)
        exacts [h.2, hp]
    have hsupp : ∀ D : Finset (Bool × Finset ι × Finset ι),
        (∀ t G, (t, G, G) ∉ D) → support c Δ (stateA I D) = support c Δ (stateA I ∅) := by
      intro D hD
      ext (X | K | ⟨t', K⟩ | -)
      · rfl
      · rfl
      · refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
        simp [stateA, hD]
      · rfl
    have h1 : ∀ K, center K ∈ support c Δ (stateA I D') → G ⊂ K →
        (t, H, K) ∈ D' ∧ (t, G, K) ∈ D' :=
      fun K hK h => ⟨hsub hK h _ (hHG.trans h), hsub hK h _ h⟩
    have h2 : ∀ K, H ⊂ K → K ⊂ G → (t, K, G) ∈ D' ∧ (t, H, K) ∉ D' := by
      intro K h h'
      refine ⟨hmem.2 ⟨?_, hinv _ _ _ hp _ _ _ h' hG (.inr ⟨rfl, Finset.card_lt_card h⟩)⟩,
        hnot _ _ (.inl (Finset.card_lt_card h'))⟩
      intro h''
      simp only [Prod.mk.injEq] at h''
      exact h.ne h''.2.1.symm
    have h3 : ∀ J, J ⊂ H → (t, J, G) ∉ D' ∧ (t, J, H) ∉ D' := fun J h =>
      ⟨hnot _ _ (.inr ⟨rfl, Finset.card_lt_card h⟩), hnot _ _ (.inl (Finset.card_lt_card hHG))⟩
    have hdiag : ∀ D t G, center G ∈ support c Δ (stateA I D') → stateA I D t G G :=
      fun D t G h => .inl ⟨rfl, hI t G h⟩
    have s1 := side_flip (b := b) (A := stateA I D') (B := stateB D') (A' := stateA I D) hc hHG hG
      (hdiag _) (by rintro (h | h); exacts [hHG.ne h.1, hself h]) hself
      (fun t' H' G' => by
        simp only [stateA, hDD]
        tauto)
      (fun K hK h => ⟨.inr (h1 K hK h).1, .inr (h1 K hK h).2, h1 K hK h⟩)
      (fun K h h' => ⟨.inr (h2 K h h').1, (h2 K h h').1,
        by rintro (e | e); exacts [h.ne e.1, (h2 K h h').2 e], (h2 K h h').2⟩)
      (fun J h => ⟨by rintro (e | e); exacts [(h.trans hHG).ne e.1, (h3 J h).1 e],
        by rintro (e | e); exacts [h.ne e.1, (h3 J h).2 e], h3 J h⟩)
    have s2 := center_flip (b := b) (A := stateA I D) (B := stateB D') (B' := stateB D) (Δ := Δ)
      hc hHG hG (hdiag _) (.inr hp) hself (fun t' H' G' => hDD t' H' G')
      (fun K hK h => ⟨.inr (hmem.1 (h1 K hK h).1).2, .inr (hmem.1 (h1 K hK h).2).2, h1 K hK h⟩)
      (fun K h h' => ⟨.inr (hmem.1 (h2 K h h').1).2, (h2 K h h').1, by
        rintro (e | e)
        · exact h.ne e.1
        · rcases (hDD _ _ _).1 e with e | e
          exacts [(h2 K h h').2 e, h'.ne e.2.2], (h2 K h h').2⟩)
      (fun J h => ⟨by
        rintro (e | e)
        · exact (h.trans hHG).ne e.1
        · rcases (hDD _ _ _).1 e with e | e
          exacts [(h3 J h).1 e, h.ne e.2.1], by
        rintro (e | e)
        · exact h.ne e.1
        · rcases (hDD _ _ _).1 e with e | e
          exacts [(h3 J h).2 e, h.ne e.2.1], h3 J h⟩)
    have e1 : support c Δ (stateA I D') = support c Δ (stateA I D) :=
      (hsupp D' fun t G h => (hD _ _ _ (hmem.1 h).2).1.ne rfl).trans
        (hsupp D fun t G h => (hD _ _ _ h).1.ne rfl).symm
    rw [e1] at s1
    rw [stateComplex, stateComplex, e1]
    exact s1.trans s2

/-- The complex of the chains of faces of `Δ`, with the faces as vertices: the image of the
barycentric subdivision in the type of all finite sets. -/
def _root_.TopComb.StellarMoves.faceChains (Δ : PreAbstractSimplicialComplex ι) :
    PreAbstractSimplicialComplex (Finset ι) :=
  (SimpleGraph.fromRel fun X Y : Finset ι => X ⊆ Y).supportedCliqueComplex {X | X ∈ Δ}

/-- The image of a clique complex under an injective relabeling. -/
theorem map_supportedCliqueComplex {α β : Type*} [DecidableEq β] {G : SimpleGraph α}
    {G' : SimpleGraph β} {S : Set α} {T : Set β} {f : α → β} (hf : S.InjOn f) (hT : f '' S = T)
    (h : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → (G.Adj u w ↔ G'.Adj (f u) (f w))) :
    (G.supportedCliqueComplex S).map f = G'.supportedCliqueComplex T := by
  subst hT
  ext τ
  change τ ∈ (G.supportedCliqueComplex S).map f ↔ τ ∈ G'.supportedCliqueComplex _
  rw [mem_map_iff, mem_supportedCliqueComplex_iff]
  constructor
  · rintro ⟨σ, ⟨hne, hS, hcl⟩, rfl⟩
    refine ⟨hne.image f, by rw [Finset.coe_image]; exact Set.image_mono hS, ?_⟩
    rw [Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have hne : x ≠ y := fun e => hxy (e ▸ rfl)
    exact (h x (hS hx) y (hS hy) hne).1 (hcl hx hy hne)
  · rintro ⟨hne, hS, hcl⟩
    classical
    obtain ⟨σ, hσ, rfl⟩ := Finset.subset_set_image_iff.1 hS
    refine ⟨σ, ⟨by simpa using hne, hσ, fun x hx y hy hxy => ?_⟩, rfl⟩
    exact (h x (hσ hx) y (hσ hy) hxy).2 (hcl (by simpa using ⟨x, hx, rfl⟩)
      (by simpa using ⟨y, hy, rfl⟩) (hf.ne (hσ hx) (hσ hy) hxy))

/-- The faces of `Δ` for the vertices of the first complex. -/
def coarse (c : Bool → ι) : FlipVertex ι → Finset ι
  | face X => X
  | center G => insert (c false) (insert (c true) G)
  | _ => ∅

/-- The faces of the subdivision with the vertex `v` for the vertices of the last complex. -/
def fine (c : Bool → ι) (v : ι) : FlipVertex ι → Finset ι
  | face X => X
  | center G => insert v G
  | side t G => insert v (insert (c t) G)
  | extra => ∅

theorem side_notMem_support (t : Bool) (G : Finset ι) : side t G ∉ support c Δ (stateA ∅ ∅) :=
  fun h => by
    rcases h.2.2.2 with h | h
    exacts [Finset.notMem_empty _ h.2, Finset.notMem_empty _ h]

theorem injOn_coarse (hc : c false ≠ c true) :
    (support c Δ (stateA ∅ ∅)).InjOn (coarse c) := by
  have hside := side_notMem_support (c := c) (Δ := Δ)
  have hextra : extra ∉ support c Δ (stateA ∅ ∅) := fun h => h
  rintro (X | K | ⟨t', K⟩ | -) hu (Y | L | ⟨t'', L⟩ | -) hw h
  all_goals try exact absurd hu (hside _ _)
  all_goals try exact absurd hw (hside _ _)
  all_goals try exact absurd hu hextra
  all_goals try exact absurd hw hextra
  · exact congrArg _ h
  · obtain rfl : X = insert (c false) (insert (c true) L) := h
    exact absurd ⟨by simp, by simp⟩ hu.2
  · obtain rfl : insert (c false) (insert (c true) K) = Y := h
    exact absurd ⟨by simp, by simp⟩ hw.2
  · have h : insert (c false) (insert (c true) K) = insert (c false) (insert (c true) L) := h
    have h1 : ∀ {K : Finset ι}, center K ∈ support c Δ (stateA ∅ ∅) →
        c false ∉ insert (c true) K := fun hK h =>
      (Finset.mem_insert.1 h).elim hc hK.1
    rw [insert_eq_insert_iff' (h1 hu) (h1 hw), insert_eq_insert_iff' hu.2.1 hw.2.1] at h
    rw [h]

/-- The first complex is the barycentric subdivision of `Δ`. -/
theorem map_coarse (hc : c false ≠ c true) :
    (stateComplex c Δ (stateA ∅ ∅) (stateB ∅)).map (coarse c) = faceChains Δ := by
  have hside := side_notMem_support (c := c) (Δ := Δ)
  have hextra : extra ∉ support c Δ (stateA ∅ ∅) := fun h => h
  refine map_supportedCliqueComplex (injOn_coarse hc) ?_ ?_
  · ext X
    constructor
    · rintro ⟨X | K | ⟨t', K⟩ | -, hu, rfl⟩
      exacts [hu.1, hu.2.2, absurd hu (hside _ _), hu.elim]
    · intro hX
      by_cases h : c false ∈ X ∧ c true ∈ X
      · have e : insert (c false) (insert (c true) ((X.erase (c false)).erase (c true))) = X := by
          rw [Finset.insert_erase (Finset.mem_erase.2 ⟨hc.symm, h.2⟩), Finset.insert_erase h.1]
        refine ⟨center ((X.erase (c false)).erase (c true)), ⟨by simp, by simp, ?_⟩, e⟩
        rwa [e]
      · exact ⟨face X, ⟨hX, h⟩, rfl⟩
  · have key : ∀ X G, face X ∈ support c Δ (stateA ∅ ∅) → center G ∈ support c Δ (stateA ∅ ∅) →
        ((X ⊆ G ∨ ∃ t H, X = insert (c t) H ∧ H ⊆ G ∧ ¬ stateA ∅ ∅ t H G) ↔
          X ⊆ insert (c false) (insert (c true) G) ∨ insert (c false) (insert (c true) G) ⊆ X) := by
      intro X G hX hG
      have h1 : ¬ insert (c false) (insert (c true) G) ⊆ X := fun h =>
        hX.2 ⟨h (by simp), h (by simp)⟩
      have h2 : ∀ t H G, ¬ stateA (ι := ι) ∅ ∅ t H G := by
        rintro t H G (h | h)
        exacts [Finset.notMem_empty _ h.2, Finset.notMem_empty _ h]
      simp only [h1, or_false, h2, not_false_eq_true, and_true]
      constructor
      · rintro (h | ⟨t, H, rfl, h⟩)
        · exact h.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
        · cases t
          · exact Finset.insert_subset_insert _ (h.trans (Finset.subset_insert _ _))
          · exact (Finset.insert_subset_insert _ h).trans (Finset.subset_insert _ _)
      · intro h
        by_cases h3 : c false ∈ X
        · refine .inr ⟨false, X.erase (c false), (Finset.insert_erase h3).symm, ?_⟩
          have h4 := Finset.subset_insert_iff.1 h
          exact (Finset.subset_insert_iff_of_notMem fun h5 =>
            hX.2 ⟨h3, (Finset.mem_erase.1 h5).2⟩).1 h4
        · have h4 := (Finset.subset_insert_iff_of_notMem h3).1 h
          by_cases h5 : c true ∈ X
          · exact .inr ⟨true, X.erase (c true), (Finset.insert_erase h5).symm,
              Finset.subset_insert_iff.1 h4⟩
          · exact .inl ((Finset.subset_insert_iff_of_notMem h5).1 h4)
    have key' : ∀ K G, center K ∈ support c Δ (stateA ∅ ∅) → (K ⊆ G ↔
        insert (c false) (insert (c true) K) ⊆ insert (c false) (insert (c true) G)) := by
      intro K G hK
      rw [Finset.insert_subset_insert_iff fun h => (Finset.mem_insert.1 h).elim hc hK.1,
        Finset.insert_subset_insert_iff hK.2.1]
    have hinj : ∀ K G, center K ∈ support c Δ (stateA ∅ ∅) → center G ∈ support c Δ (stateA ∅ ∅) →
        K ≠ G → insert (c false) (insert (c true) K) ≠ insert (c false) (insert (c true) G) :=
      fun K G hK hG h e => h (((key' K G hK).2 e.subset).antisymm ((key' G K hG).2 e.superset))
    have hne : ∀ X G, face X ∈ support c Δ (stateA ∅ ∅) →
        X ≠ insert (c false) (insert (c true) G) := by
      rintro X G hX rfl
      exact hX.2 ⟨by simp, by simp⟩
    rintro (X | K | ⟨t', K⟩ | -) hu (Y | L | ⟨t'', L⟩ | -) hw h
    all_goals try exact absurd hu (hside _ _)
    all_goals try exact absurd hw (hside _ _)
    all_goals try exact absurd hu hextra
    all_goals try exact absurd hw hextra
    · simp only [adj_iff, rel, coarse, SimpleGraph.fromRel_adj, ne_eq, face.injEq]
    · simp only [adj_iff, rel, coarse, SimpleGraph.fromRel_adj, ne_eq, reduceCtorEq,
        not_false_eq_true, true_and, or_false, key X L hu hw, hne X L hu]
    · simp only [adj_iff, rel, coarse, SimpleGraph.fromRel_adj, ne_eq, reduceCtorEq,
        not_false_eq_true, true_and, false_or, key Y K hw hu, (hne Y K hw).symm]
      exact or_comm
    · have h' : K ≠ L := fun e => h (e ▸ rfl)
      simp only [adj_iff, rel, coarse, SimpleGraph.fromRel_adj, ne_eq, center.injEq, h',
        not_false_eq_true, true_and, ← key' K L hu, ← key' L K hw, hinj K L hu hw h']

/-- The last complex is the barycentric subdivision of the subdivision of `Δ`. -/
theorem map_fine (hc : c false ≠ c true) {v : ι} (hv : ({v} : Finset ι) ∉ Δ)
    (hA : ∀ t H G, H ⊆ G → center G ∈ support c Δ (stateA ∅ ∅) → A t H G)
    (hB : ∀ t H G, H ⊂ G → center G ∈ support c Δ (stateA ∅ ∅) → B t H G) :
    (support c Δ A).InjOn (fine c v) ∧ (stateComplex c Δ A B).map (fine c v) =
      faceChains (stellarSubdivision Δ {c false, c true} v) := by
  have hvΔ : ∀ σ ∈ Δ, v ∉ σ := fun σ hσ h => hv (singleton_mem_of_mem hσ h)
  have hcen : ∀ {G : Finset ι}, center G ∈ support c Δ A →
      v ∉ insert (c false) (insert (c true) G) := fun h => hvΔ _ h.2.2
  have hvG : ∀ {G : Finset ι}, center G ∈ support c Δ A → v ∉ G := fun h h' =>
    hcen h (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h'))
  have hvc : ∀ {G : Finset ι}, center G ∈ support c Δ A → ∀ t, v ≠ c t := fun h t e =>
    hcen h (by cases t <;> simp [e])
  have hsc : ∀ {t} {G : Finset ι}, side t G ∈ support c Δ A → center G ∈ support c Δ A :=
    fun h => ⟨h.1, h.2.1, h.2.2.1⟩
  have hcG : ∀ {G : Finset ι}, center G ∈ support c Δ A → ∀ t, c t ∉ G := fun h t => by
    cases t; exacts [h.1, h.2.1]
  have hvs : ∀ {G : Finset ι}, center G ∈ support c Δ A → ∀ t, v ∉ insert (c t) G :=
    fun h t h' => (Finset.mem_insert.1 h').elim (hvc h t) (hvG h)
  have hct : ∀ t t', c t = c t' → t = t' := by
    intro t t' h
    cases t <;> cases t' <;> simp_all
  -- the inclusions between the labels
  have i1 : ∀ X G, face X ∈ support c Δ A → ¬ insert v G ⊆ X := fun X G hX h =>
    hvΔ X hX.1 (h (Finset.mem_insert_self _ _))
  have i2 : ∀ X G, face X ∈ support c Δ A → (X ⊆ insert v G ↔ X ⊆ G) := fun X G hX =>
    Finset.subset_insert_iff_of_notMem (hvΔ X hX.1)
  have i3 : ∀ H G, center H ∈ support c Δ A → (insert v H ⊆ insert v G ↔ H ⊆ G) :=
    fun H G hH => Finset.insert_subset_insert_iff (hvG hH)
  have i4 : ∀ t H G, center H ∈ support c Δ A →
      (insert v (insert (c t) H) ⊆ insert v G ↔ insert (c t) H ⊆ G) :=
    fun t H G hH => Finset.insert_subset_insert_iff (hvs hH t)
  have i5 : ∀ t H G, center H ∈ support c Δ A → (H ⊆ insert (c t) G ↔ H ⊆ G) :=
    fun t H G hH => Finset.subset_insert_iff_of_notMem (hcG hH t)
  have i6 : ∀ t H G, center G ∈ support c Δ A → ¬ insert (c t) H ⊆ G :=
    fun t H G hG h => hcG hG t (h (Finset.mem_insert_self _ _))
  have i7 : ∀ t t' H G, center H ∈ support c Δ A → center G ∈ support c Δ A →
      (insert (c t) H ⊆ insert (c t') G ↔ t = t' ∧ H ⊆ G) := by
    intro t t' H G hH hG
    constructor
    · intro h
      have : t = t' := by
        rcases Finset.mem_insert.1 (h (Finset.mem_insert_self _ _)) with h' | h'
        exacts [hct _ _ h', absurd h' (hcG hG t)]
      subst this
      exact ⟨rfl, (Finset.insert_subset_insert_iff (hcG hH t)).1 h⟩
    · rintro ⟨rfl, h⟩
      exact Finset.insert_subset_insert _ h
  have hadj : ∀ u ∈ support c Δ A, ∀ w ∈ support c Δ A, u ≠ w →
      (rel c A B u w ∨ rel c A B w u ↔ fine c v u ⊆ fine c v w ∨ fine c v w ⊆ fine c v u) := by
    have a1 : ∀ X G, center G ∈ support c Δ A →
        ((X ⊆ G ∨ ∃ t H, X = insert (c t) H ∧ H ⊆ G ∧ ¬ A t H G) ↔ X ⊆ G) := by
      refine fun X G hG => or_iff_left ?_
      rintro ⟨t, H, -, h, h'⟩
      exact h' (hA t H G h hG)
    have a2 : ∀ t H G, center H ∈ support c Δ A → center G ∈ support c Δ A →
        (H = G ∨ (G ⊂ H ∧ ¬ B t G H) ∨ (H ⊂ G ∧ B t H G) ↔ H ⊆ G) := by
      intro t H G hH hG
      constructor
      · rintro (rfl | ⟨h, h'⟩ | ⟨h, -⟩)
        exacts [subset_rfl, absurd (hB t G H h hH) h', h.subset]
      · exact fun h => h.eq_or_ssubset.imp id fun h => .inr ⟨h, hB t H G h hG⟩
    rintro (X | K | ⟨t', K⟩ | -) hu (Y | L | ⟨t'', L⟩ | -) hw h
    all_goals try exact absurd hu id
    all_goals try exact absurd hw id
    · rfl
    · simp only [rel, fine, a1 X L hw, i1 X L hu, i2 X L hu]
    · simp only [rel, fine, i1 X _ hu, i2 X _ hu]
    · simp only [rel, fine, a1 Y K hu, i1 Y K hw, i2 Y K hw, false_or]
    · simp only [rel, fine, i3 K L hu, i3 L K hw]
    · simp only [rel, fine, a2 t'' K L hu (hsc hw), i3 K _ hu, i4 t'' L _ (hsc hw), i5 t'' K L hu,
        i6 t'' L K hu]
    · simp only [rel, fine, i1 Y _ hw, i2 Y _ hw, false_or]
    · simp only [rel, fine, a2 t' L K hw (hsc hu), i3 L _ hw, i4 t' K _ (hsc hu), i5 t' L K hw,
        i6 t' K L hw, false_or]
    · simp only [rel, fine, i4 _ _ _ (hsc hu), i4 _ _ _ (hsc hw), i7 _ _ _ _ (hsc hu) (hsc hw),
        i7 _ _ _ _ (hsc hw) (hsc hu)]
      have h1 : ∀ {t t' : Bool} {H G : Finset ι}, side t H ≠ side t' G →
          center G ∈ support c Δ A → (t = t' ∧ H ⊂ G ∧ A t H G ↔ t = t' ∧ H ⊆ G) := by
        intro t t' H G h hG
        constructor
        · exact fun h => ⟨h.1, h.2.1.subset⟩
        · rintro ⟨rfl, h'⟩
          exact ⟨rfl, h'.ssubset_of_ne fun e => h (e ▸ rfl), hA t H G h' hG⟩
      rw [h1 h (hsc hw), h1 h.symm (hsc hu)]
  have hinj : (support c Δ A).InjOn (fine c v) := by
    rintro (X | K | ⟨t', K⟩ | -) hu (Y | L | ⟨t'', L⟩ | -) hw h
    all_goals try exact absurd hu id
    all_goals try exact absurd hw id
    all_goals have h1 := Eq.subset h
    all_goals have h2 := Eq.superset h
    all_goals simp only [fine] at h1 h2
    · rw [h1.antisymm h2]
    · exact absurd h2 (i1 X L hu)
    · exact absurd h2 (i1 X _ hu)
    · exact absurd h1 (i1 Y K hw)
    · rw [((i3 K L hu).1 h1).antisymm ((i3 L K hw).1 h2)]
    · exact absurd ((i4 _ _ _ (hsc hw)).1 h2) (i6 _ _ _ hu)
    · exact absurd h1 (i1 Y _ hw)
    · exact absurd ((i4 _ _ _ (hsc hu)).1 h1) (i6 _ _ _ hw)
    · obtain ⟨rfl, h3⟩ := (i7 _ _ _ _ (hsc hu) (hsc hw)).1 ((i4 _ _ _ (hsc hu)).1 h1)
      rw [h3.antisymm ((i7 _ _ _ _ (hsc hw) (hsc hu)).1 ((i4 _ _ _ (hsc hw)).1 h2)).2]
  refine ⟨hinj, map_supportedCliqueComplex hinj ?_ fun u hu w hw h => ?_⟩
  · have hpair : ∀ X : Finset ι, ({c false, c true} : Finset ι) ⊆ X ↔ c false ∈ X ∧ c true ∈ X :=
      fun X => by rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    have hun : ∀ G : Finset ι, G ∪ {c false, c true} = insert (c false) (insert (c true) G) := by
      intro G
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    ext σ
    change _ ↔ σ ∈ stellarSubdivision _ _ _
    rw [mem_stellarSubdivision_iff, hpair, hpair, hun]
    constructor
    · rintro ⟨X | K | ⟨t', K⟩ | -, hu, rfl⟩
      · exact .inl ⟨hvΔ X hu.1, hu.1, hu.2⟩
      · refine .inr ⟨Finset.mem_insert_self _ _, ?_⟩
        rw [fine, Finset.erase_insert (hvG hu)]
        exact ⟨fun h => hu.1 h.1, hu.2.2⟩
      · refine .inr ⟨Finset.mem_insert_self _ _, ?_⟩
        rw [fine, Finset.erase_insert (hvs (hsc hu) t')]
        constructor
        · rintro ⟨h, h'⟩
          cases t'
          · exact (Finset.mem_insert.1 h').elim (fun h => hc h.symm) hu.2.1
          · exact (Finset.mem_insert.1 h).elim hc hu.1
        · convert hu.2.2.1 using 1
          cases t'
          · ext x
            simp only [Finset.mem_insert]
            tauto
          · ext x
            simp only [Finset.mem_insert]
            tauto
      · exact absurd hu id
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨face σ, ⟨h2, h3⟩, rfl⟩
      · obtain ⟨ρ, hρ, rfl⟩ : ∃ ρ, v ∉ ρ ∧ insert v ρ = σ :=
          ⟨σ.erase v, Finset.notMem_erase _ _, Finset.insert_erase h1⟩
        rw [Finset.erase_insert hρ] at h2 h3
        by_cases h4 : ∃ t, c t ∈ ρ
        · obtain ⟨t, ht⟩ := h4
          have e : insert (c t) (ρ.erase (c t)) = ρ := Finset.insert_erase ht
          have hcen' : center (ρ.erase (c t)) ∈ support c Δ A := by
            cases t
            · refine ⟨Finset.notMem_erase _ _, fun h => h2 ⟨ht, Finset.mem_of_mem_erase h⟩, ?_⟩
              convert h3 using 1
              ext x
              simp only [Finset.mem_insert, Finset.mem_erase]
              tauto
            · refine ⟨fun h => h2 ⟨Finset.mem_of_mem_erase h, ht⟩, Finset.notMem_erase _ _, ?_⟩
              convert h3 using 1
              ext x
              simp only [Finset.mem_insert, Finset.mem_erase]
              tauto
          refine ⟨side t (ρ.erase (c t)), ⟨hcen'.1, hcen'.2.1, hcen'.2.2,
            hA _ _ _ subset_rfl hcen'⟩, ?_⟩
          rw [fine, e]
        · push Not at h4
          exact ⟨center ρ, ⟨h4 _, h4 _, h3⟩, rfl⟩
  · rw [adj_iff, SimpleGraph.fromRel_adj, hadj u hu w hw h, and_iff_right h,
      and_iff_right (hinj.ne hu hw h)]

instance [Countable ι] : Countable (FlipVertex ι) := by
  let f : FlipVertex ι → Option (Option Bool × Finset ι) ⊕ Finset ι := fun
    | face X => .inr X
    | center G => .inl (some (none, G))
    | side t G => .inl (some (some t, G))
    | extra => .inl none
  refine Function.Injective.countable (f := f) ?_
  rintro (X | K | ⟨t', K⟩ | -) (Y | L | ⟨t'', L⟩ | -) h <;> simp_all [f]

/-- **Subdivisions of edges and barycentric subdivisions.** The barycentric subdivisions of a finite
complex and of its subdivision at an edge are connected by subdivisions of edges and their inverses,
and all complexes of the sequence are flag complexes. -/
theorem _root_.TopComb.StellarMoves.sameEdgeType_faceChains [Countable ι] (hΔ : Δ.faces.Finite)
    {a a' v : ι} (ha : a ≠ a') (hv : ({v} : Finset ι) ∉ Δ) :
    SameEdgeType b (faceChains Δ) (faceChains (stellarSubdivision Δ {a, a'} v)) := by
  classical
  let c : Bool → ι := fun t => cond t a' a
  have hc : c false ≠ c true := ha
  have hfin : {G | center G ∈ support c Δ (stateA ∅ ∅)}.Finite := by
    refine Set.Finite.of_finite_image (f := fun G => insert (c false) (insert (c true) G))
      (hΔ.subset ?_) ?_
    · rintro _ ⟨G, hG, rfl⟩
      exact hG.2.2
    · intro G hG K hK h
      have h1 : ∀ {K : Finset ι}, center K ∈ support c Δ (stateA ∅ ∅) →
          c false ∉ insert (c true) K := fun hK h => (Finset.mem_insert.1 h).elim hc hK.1
      exact (insert_eq_insert_iff' hG.2.1 hK.2.1).1 ((insert_eq_insert_iff' (h1 hG) (h1 hK)).1 h)
  let S := hfin.toFinset
  have hS : ∀ {G}, G ∈ S ↔ center G ∈ support c Δ (stateA ∅ ∅) := hfin.mem_toFinset
  let I : Finset (Bool × Finset ι) := Finset.univ ×ˢ S
  let D : Finset (Bool × Finset ι × Finset ι) :=
    (Finset.univ ×ˢ (S.biUnion Finset.powerset) ×ˢ S).filter fun p => p.2.1 ⊂ p.2.2
  have hD : ∀ t H G, (t, H, G) ∈ D ↔ H ⊂ G ∧ center G ∈ support c Δ (stateA ∅ ∅) := by
    intro t H G
    simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_powerset, hS]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨⟨G, h.2, h.1.subset⟩, h.2⟩, h.1⟩⟩
  have h1 := edgeConnected_insert_sides (b := b) (Δ := Δ) hc I fun p hp =>
    hS.1 (Finset.mem_product.1 hp).2
  have h2 := edgeConnected_flips (b := b) (Δ := Δ) hc (I := I)
    (fun t G hG => Finset.mem_product.2 ⟨Finset.mem_univ _, hS.2 hG⟩) D
    (fun t H G h => (hD t H G).1 h) fun t H G _ t' H' G' h h' _ => (hD _ _ _).2 ⟨h, h'⟩
  have hsupp : ∀ A, (support c Δ A).Finite := by
    intro A
    refine (((hΔ.image face).union (hfin.image center)).union
      (((Set.finite_univ (α := Bool)).prod hfin).image fun p => side p.1 p.2)).subset ?_
    rintro (X | K | ⟨t, K⟩ | -) hu
    · exact .inl (.inl ⟨X, hu.1, rfl⟩)
    · exact .inl (.inr ⟨K, hu, rfl⟩)
    · exact .inr ⟨(t, K), ⟨trivial, hu.1, hu.2.1, hu.2.2.1⟩, rfl⟩
    · exact absurd hu id
  have e : ({a, a'} : Finset ι) = {c false, c true} := rfl
  have hA : ∀ t H G, H ⊆ G → center G ∈ support c Δ (stateA ∅ ∅) → stateA I D t H G := by
    intro t H G h hG
    rcases h.eq_or_ssubset with rfl | h
    · exact .inl ⟨rfl, Finset.mem_product.2 ⟨Finset.mem_univ _, hS.2 hG⟩⟩
    · exact .inr ((hD _ _ _).2 ⟨h, hG⟩)
  obtain ⟨hinj, hmap⟩ := map_fine (v := v) (A := stateA I D) (B := stateB D) hc hv hA
    fun t H G h hG => (hD _ _ _).2 ⟨h, hG⟩
  rw [e, ← map_coarse hc, ← hmap]
  have hf : ∀ A B, (stateComplex c Δ A B).faces.Finite := fun A B =>
    finite_faces_supportedCliqueComplex (hsupp A)
  refine ((SameEdgeType.of_map (hf _ _) ?_).symm.trans (hf _ _)
    (.of_edgeConnected (h1.trans h2))).trans (hf _ _) (.of_map (hf _ _) ?_)
  · exact (injOn_coarse hc).mono fun x hx => hx.2.1 (by simp)
  · exact hinj.mono fun x hx => hx.2.1 (by simp)

end FlipVertex

end TopComb.StellarMoves
