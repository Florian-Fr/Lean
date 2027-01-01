module

public import TopComb.CohenMacaulay.Join
public import TopComb.TverbergCounts.Counts

/-!
# Complexes given by relations on the pairs of a matching

Let `M` be an oriented matching on the vertices of `Δ_n`, and let a relation `R_e` on the labels be
given for every pair `e ∈ M`. The faces `J` of the deleted join such that the labels of the two
vertices of every pair `e` are related by `R_e` form a complex. It is the join of the bipartite
graphs of the relations and of the `0`-dimensional complexes `Q_j` for the vertices that are not
covered by `M`. If the graphs are connected, all reduced homology groups below the top dimension
vanish. For the relations `R_Γ` on the labels `(𝔽_p^α × [k]) ⊔ {∞_1, …, ∞_s}` these are the
difference complexes of Section 4.1 of arXiv:2610.32086.

* `TopComb.TverbergCounts.isAcyclicBelow_of_filter`: the connectivity of a join, for a partition of
  the vertices of a complex into two sets;
* `TopComb.TverbergCounts.relationComplex`: the complex for a family of relations;
* `TopComb.TverbergCounts.HasNeighbours`, `TopComb.TverbergCounts.HasPaths`: the conditions on a set
  `U` of vertices which say that the bipartite graphs induced on `U` are connected;
* `TopComb.TverbergCounts.exists_labeling_extending`: every face extends to a facet;
* `TopComb.TverbergCounts.isAcyclicBelow_relationComplex`: the reduced homology groups of the
  subcomplex induced on `U` vanish in the degrees below `n`.
-/

@[expose] public section

noncomputable section

open Finset TauCeti TopComb.Nerve

namespace TopComb

/-! ### Joins of induced subcomplexes -/

section Join

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R] {K : PreAbstractSimplicialComplex ι}

theorem preAbstractSimplicialComplex_ext_augFaces {κ : Type*}
    {K L : PreAbstractSimplicialComplex κ} (h : augFaces K = augFaces L) : K = L := by
  refine SetLike.ext fun σ => ⟨fun hσ => ?_, fun hσ => ?_⟩
  · have h1 := (K.isRelLowerSet_faces hσ).1
    rwa [← mem_augFaces_of_nonempty h1, ← h, mem_augFaces_of_nonempty h1]
  · have h1 := (L.isRelLowerSet_faces hσ).1
    rwa [← mem_augFaces_of_nonempty h1, h, mem_augFaces_of_nonempty h1]

omit [DecidableEq ι] in
theorem mem_augFaces_fullSub {s : Set ι} {σ : Finset ι} :
    σ ∈ augFaces (fullSub K s) ↔ σ ∈ augFaces K ∧ (σ : Set ι) ⊆ s := by
  rcases σ.eq_empty_or_nonempty with rfl | h
  · simp [empty_mem_augFaces]
  · rw [mem_augFaces_of_nonempty h, mem_augFaces_of_nonempty h, mem_fullSub]

/-- Let `P` be a set of vertices of the complex `K` such that a set of vertices is a face if its
parts in `P` and in the complement of `P` are faces, so that `K` is the join of the induced
subcomplexes `K[P]` and `K[Pᶜ]`. If the reduced homology groups of `K[P]` vanish in the degrees
below `m - 1` and those of `K[Pᶜ]` vanish in the degrees below `n - 1`, then those of `K` vanish in
the degrees below `m + n - 1`. -/
theorem isAcyclicBelow_of_filter {P : Set ι} [DecidablePred (· ∈ P)] {m n : ℕ}
    (h : ∀ σ : Finset ι, {v ∈ σ | v ∈ P} ∈ augFaces K → {v ∈ σ | v ∉ P} ∈ augFaces K →
      σ ∈ augFaces K)
    (h₁ : IsAcyclicBelow R (fullSub K P) m) (h₂ : IsAcyclicBelow R (fullSub K Pᶜ) n) :
    IsAcyclicBelow R K (m + n) := by
  let f : ι → ι ⊕ ι := fun v => if v ∈ P then .inl v else .inr v
  have hf1 {v : ι} (hv : v ∈ P) : f v = .inl v := ite_eq_left hv
  have hf2 {v : ι} (hv : v ∉ P) : f v = .inr v := ite_eq_right hv
  have hf : Function.Injective f := by
    intro v w hvw
    by_cases hv : v ∈ P <;> by_cases hw : w ∈ P <;> simp_all
  have himg (s : Finset ι) : s.image f = disjSum {v ∈ s | v ∈ P} {v ∈ s | v ∉ P} := by
    ext x
    rw [mem_image, mem_disjSum]
    constructor
    · rintro ⟨v, hv, rfl⟩
      by_cases hP : v ∈ P
      · exact .inl ⟨v, mem_filter.2 ⟨hv, hP⟩, (hf1 hP).symm⟩
      · exact .inr ⟨v, mem_filter.2 ⟨hv, hP⟩, (hf2 hP).symm⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨v, (mem_filter.1 hv).1, hf1 (mem_filter.1 hv).2⟩
      · exact ⟨v, (mem_filter.1 hv).1, hf2 (mem_filter.1 hv).2⟩
  have hK : K.map f = (fullSub K P).join (fullSub K Pᶜ) := by
    refine preAbstractSimplicialComplex_ext_augFaces (Set.ext fun t => ?_)
    rw [mem_augFaces_map_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [himg, disjSum_mem_augFaces_join, mem_augFaces_fullSub, mem_augFaces_fullSub]
      exact ⟨⟨augFaces_down s hs _ (filter_subset _ _), fun v hv => (mem_filter.1 hv).2⟩,
        augFaces_down s hs _ (filter_subset _ _), fun v hv => (mem_filter.1 hv).2⟩
    · intro ht
      rw [← toLeft_disjSum_toRight (u := t), disjSum_mem_augFaces_join, mem_augFaces_fullSub,
        mem_augFaces_fullSub] at ht
      obtain ⟨⟨h1, h1'⟩, h2, h2'⟩ := ht
      have e1 : {v ∈ t.toLeft ∪ t.toRight | v ∈ P} = t.toLeft := by
        ext v
        rw [mem_filter, mem_union]
        exact ⟨fun hv => hv.1.resolve_right fun h' => h2' h' hv.2, fun hv => ⟨.inl hv, h1' hv⟩⟩
      have e2 : {v ∈ t.toLeft ∪ t.toRight | v ∉ P} = t.toRight := by
        ext v
        rw [mem_filter, mem_union]
        exact ⟨fun hv => hv.1.resolve_left fun h' => hv.2 (h1' h'), fun hv => ⟨.inr hv, h2' hv⟩⟩
      exact ⟨t.toLeft ∪ t.toRight, h _ (by rwa [e1]) (by rwa [e2]), by
        rw [himg, e1, e2, toLeft_disjSum_toRight]⟩
  rw [← isAcyclicBelow_map_iff (R := R) (K := K) hf, hK]
  exact h₁.join h₂

end Join

namespace TverbergCounts

variable {n : ℕ} {Λ : Type} {M : Finset (Fin (n + 1) × Fin (n + 1))}

/-! ### Complexes given by relations -/

/-- The complex of the faces of the deleted join such that for every pair `e` of the matching the
labels `c`, `c'` of the first and the second vertex of `e` satisfy `R_e c c'`. -/
def relationComplex (R : M → Λ → Λ → Prop) : PreAbstractSimplicialComplex (Vertex n Λ) where
  faces := {σ | (σ ∈ indexedJoin fun _ : Fin (n + 1) => Λ) ∧
    ∀ (e : M) (c c' : Λ), ⟨e.1.1, c⟩ ∈ σ → ⟨e.1.2, c'⟩ ∈ σ → R e c c'}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, h⟩
    refine ⟨(mem_indexedJoin_iff.1 hσ).1, fun τ hτ hne => ⟨mem_indexedJoin_iff.2 ⟨hne, ?_⟩, ?_⟩⟩
    · exact (mem_indexedJoin_iff.1 hσ).2.mono (coe_subset.2 hτ)
    · exact fun e c c' hc hc' => h e c c' (hτ hc) (hτ hc')

variable {R : M → Λ → Λ → Prop} {U : Set (Vertex n Λ)}

theorem mem_relationComplex {σ : Finset (Vertex n Λ)} : σ ∈ relationComplex R ↔
    (σ ∈ indexedJoin fun _ : Fin (n + 1) => Λ) ∧
      ∀ (e : M) (c c' : Λ), ⟨e.1.1, c⟩ ∈ σ → ⟨e.1.2, c'⟩ ∈ σ → R e c c' := Iff.rfl

theorem mem_indexedJoin_iff_labels {σ : Finset (Vertex n Λ)} :
    (σ ∈ indexedJoin fun _ : Fin (n + 1) => Λ) ↔
      σ.Nonempty ∧ ∀ j c c', (⟨j, c⟩ : Vertex n Λ) ∈ σ → (⟨j, c'⟩ : Vertex n Λ) ∈ σ → c = c' := by
  rw [mem_indexedJoin_iff]
  refine and_congr_right fun _ => ⟨fun h j c c' hc hc' => ?_, fun h => ?_⟩
  · exact eq_of_heq (Sigma.mk.inj (h (mem_coe.2 hc) (mem_coe.2 hc') rfl)).2
  · rintro ⟨j, c⟩ hc ⟨j', c'⟩ hc' (rfl : j = j')
    rw [h j c c' hc hc']

/-- Every column contains a vertex of `U`, and for every pair `e = (v, v')` of the matching every
vertex of `U` in one of the columns of `v`, `v'` is related by `R_e` to a vertex of `U` in the other
column. -/
structure HasNeighbours (R : M → Λ → Λ → Prop) (U : Set (Vertex n Λ)) : Prop where
  /-- Every column contains a vertex of `U`. -/
  nonempty : ∀ j, ∃ c, ⟨j, c⟩ ∈ U
  /-- A vertex in the first column of a pair has a neighbour in the second column. -/
  right : ∀ (e : M) (c : Λ), ⟨e.1.1, c⟩ ∈ U → ∃ c', ⟨e.1.2, c'⟩ ∈ U ∧ R e c c'
  /-- A vertex in the second column of a pair has a neighbour in the first column. -/
  left : ∀ (e : M) (c' : Λ), ⟨e.1.2, c'⟩ ∈ U → ∃ c, ⟨e.1.1, c⟩ ∈ U ∧ R e c c'

/-- The labels `a`, `b` in the first column of the pair `e` have a common neighbour in the bipartite
graph of `R_e` induced on `U`. -/
def Linked (R : M → Λ → Λ → Prop) (U : Set (Vertex n Λ)) (e : M) (a b : Λ) : Prop :=
  ⟨e.1.1, a⟩ ∈ U ∧ ⟨e.1.1, b⟩ ∈ U ∧ ∃ c', ⟨e.1.2, c'⟩ ∈ U ∧ R e a c' ∧ R e b c'

theorem Linked.symm {e : M} {a b : Λ} (h : Linked R U e a b) : Linked R U e b a := by
  obtain ⟨ha, hb, c', hc', h1, h2⟩ := h
  exact ⟨hb, ha, c', hc', h2, h1⟩

/-- For every pair `e` of the matching, two vertices of `U` in the first column of `e` are joined by
a path in the bipartite graph of `R_e` induced on `U`. -/
def HasPaths (R : M → Λ → Λ → Prop) (U : Set (Vertex n Λ)) : Prop :=
  ∀ (e : M) (a b : Λ), ⟨e.1.1, a⟩ ∈ U → ⟨e.1.1, b⟩ ∈ U → Relation.ReflTransGen (Linked R U e) a b

variable [DecidableEq Λ]

/-- A face of the subcomplex induced on `U` that has no vertex in the column `Q_j` can be extended
by a vertex of `Q_j`. -/
theorem exists_insert_mem (hM : IsOrientedMatching M) (hU : HasNeighbours R U)
    {τ : Finset (Vertex n Λ)} (hτ : τ ∈ fullSub (relationComplex R) U) {j : Fin (n + 1)}
    (hj : ∀ c, ⟨j, c⟩ ∉ τ) : ∃ c, insert ⟨j, c⟩ τ ∈ fullSub (relationComplex R) U := by
  obtain ⟨⟨hτJ, hτR⟩, hτU⟩ := hτ
  have hlab := (mem_indexedJoin_iff_labels.1 hτJ).2
  obtain ⟨c, hcU, hc1, hc2⟩ : ∃ c, (⟨j, c⟩ : Vertex n Λ) ∈ U ∧
      (∀ (e : M) (c' : Λ), e.1.1 = j → ⟨e.1.2, c'⟩ ∈ τ → R e c c') ∧
      ∀ (e : M) (c' : Λ), e.1.2 = j → ⟨e.1.1, c'⟩ ∈ τ → R e c' c := by
    by_cases h1 : ∃ (e : M) (c' : Λ), e.1.1 = j ∧ ⟨e.1.2, c'⟩ ∈ τ
    · obtain ⟨e, c', rfl, hc'⟩ := h1
      obtain ⟨c, hc, hR⟩ := hU.left e c' (hτU hc')
      refine ⟨c, hc, fun e₁ c₁ h₁ hc₁ => ?_, fun e₁ c₁ h₁ hc₁ => ?_⟩
      · obtain rfl : e₁ = e := Subtype.ext (hM.eq_of_mem _ e₁.2 _ e.2 _ (.inl rfl) (.inl h₁))
        rwa [hlab _ _ _ hc₁ hc']
      · obtain rfl : e₁ = e := Subtype.ext (hM.eq_of_mem _ e₁.2 _ e.2 _ (.inr rfl) (.inl h₁))
        exact absurd h₁.symm (hM.ne _ e₁.2)
    · by_cases h2 : ∃ (e : M) (c' : Λ), e.1.2 = j ∧ ⟨e.1.1, c'⟩ ∈ τ
      · obtain ⟨e, c', rfl, hc'⟩ := h2
        obtain ⟨c, hc, hR⟩ := hU.right e c' (hτU hc')
        refine ⟨c, hc, fun e₁ c₁ h₁ hc₁ => absurd ⟨e₁, c₁, h₁, hc₁⟩ h1, fun e₁ c₁ h₁ hc₁ => ?_⟩
        obtain rfl : e₁ = e := Subtype.ext (hM.eq_of_mem _ e₁.2 _ e.2 _ (.inr rfl) (.inr h₁))
        rwa [hlab _ _ _ hc₁ hc']
      · obtain ⟨c, hc⟩ := hU.nonempty j
        exact ⟨c, hc, fun e₁ c₁ h₁ hc₁ => absurd ⟨e₁, c₁, h₁, hc₁⟩ h1,
          fun e₁ c₁ h₁ hc₁ => absurd ⟨e₁, c₁, h₁, hc₁⟩ h2⟩
  have hnew {i : Fin (n + 1)} {b : Λ} (h : (⟨i, b⟩ : Vertex n Λ) ∈ insert ⟨j, c⟩ τ) :
      (i = j ∧ b = c) ∨ (⟨i, b⟩ : Vertex n Λ) ∈ τ := by
    refine (mem_insert.1 h).imp_left fun h => ?_
    cases h
    exact ⟨rfl, rfl⟩
  refine ⟨c, ⟨mem_indexedJoin_iff_labels.2 ⟨insert_nonempty _ _, fun i b b' hb hb' => ?_⟩,
    fun e b b' hb hb' => ?_⟩, ?_⟩
  · rcases hnew hb with ⟨rfl, rfl⟩ | ho <;> rcases hnew hb' with ⟨h, rfl⟩ | ho'
    · rfl
    · exact absurd ho' (hj _)
    · subst h
      exact absurd ho (hj _)
    · exact hlab _ _ _ ho ho'
  · rcases hnew hb with ⟨h, rfl⟩ | ho <;> rcases hnew hb' with ⟨h', rfl⟩ | ho'
    · exact absurd (h.trans h'.symm) (hM.ne _ e.2)
    · exact hc1 e b' h ho'
    · exact hc2 e b h' ho
    · exact hτR e b b' ho ho'
  · rw [coe_insert]
    exact Set.insert_subset hcU hτU

variable [Fintype Λ]

/-- Every face of the subcomplex induced on `U` extends to a labeling of all vertices of `Δ_n` with
labels in `U` that satisfies the constraints. -/
theorem exists_labeling_extending (hM : IsOrientedMatching M) (hU : HasNeighbours R U)
    {σ : Finset (Vertex n Λ)} (hσ : σ ∈ fullSub (relationComplex R) U) :
    ∃ J : Fin (n + 1) → Λ, (∀ e : M, R e (J e.1.1) (J e.1.2)) ∧ (∀ v ∈ σ, J v.1 = v.2) ∧
      ∀ j, ⟨j, J j⟩ ∈ U := by
  obtain ⟨τ, hστ, hτ⟩ := (Set.toFinite {τ | τ ∈ fullSub (relationComplex R) U}).exists_le_maximal hσ
  have h (j : Fin (n + 1)) : ∃ c, (⟨j, c⟩ : Vertex n Λ) ∈ τ := by
    by_contra! hj
    obtain ⟨c, hc⟩ := exists_insert_mem hM hU hτ.1 hj
    exact hj c (hτ.2 hc (subset_insert _ _) (mem_insert_self _ _))
  choose J hJ using h
  exact ⟨J, fun e => hτ.1.1.2 e _ _ (hJ _) (hJ _),
    fun v hv => (mem_indexedJoin_iff_labels.1 hτ.1.1.1).2 _ _ _ (hJ _) (hστ hv),
    fun j => hτ.1.2 (hJ j)⟩

/-- The subcomplex induced on `U` has a face with `n + 1` vertices and no larger faces, so its
dimension is `n`. -/
theorem exists_card_eq_and_card_le (hM : IsOrientedMatching M) (hU : HasNeighbours R U) :
    (∃ σ ∈ fullSub (relationComplex R) U, #σ = n + 1) ∧
      ∀ σ ∈ fullSub (relationComplex R) U, #σ ≤ n + 1 := by
  constructor
  · obtain ⟨c, hc⟩ := hU.nonempty 0
    have h0 : ({⟨0, c⟩} : Finset (Vertex n Λ)) ∈ fullSub (relationComplex R) U := by
      refine ⟨⟨mem_indexedJoin_iff_labels.2 ⟨singleton_nonempty _, fun j b b' hb hb' => ?_⟩,
        fun e b b' hb hb' => ?_⟩, by simpa using hc⟩
      · cases mem_singleton.1 hb
        cases mem_singleton.1 hb'
        rfl
      · have h1 := congrArg Sigma.fst (mem_singleton.1 hb)
        have h2 := congrArg Sigma.fst (mem_singleton.1 hb')
        exact absurd (h1.trans h2.symm) (hM.ne _ e.2)
    obtain ⟨J, hJ, -, hJU⟩ := exists_labeling_extending hM hU h0
    have hinj : Function.Injective fun j => (⟨j, J j⟩ : Vertex n Λ) :=
      fun i j hij => congrArg Sigma.fst hij
    have hmem {j c} : (⟨j, c⟩ : Vertex n Λ) ∈ univ.image (fun j => (⟨j, J j⟩ : Vertex n Λ)) ↔
        J j = c := by
      rw [mem_image]
      constructor
      · rintro ⟨i, -, hi⟩
        cases hi
        rfl
      · rintro rfl
        exact ⟨j, mem_univ _, rfl⟩
    refine ⟨univ.image fun j => ⟨j, J j⟩, ⟨⟨mem_indexedJoin_iff_labels.2
      ⟨univ_nonempty.image _, fun j b b' hb hb' => ?_⟩, fun e b b' hb hb' => ?_⟩, ?_⟩, ?_⟩
    · exact (hmem.1 hb).symm.trans (hmem.1 hb')
    · rw [← hmem.1 hb, ← hmem.1 hb']
      exact hJ e
    · intro v hv
      obtain ⟨j, -, rfl⟩ := mem_image.1 (mem_coe.1 hv)
      exact hJU j
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  · intro σ hσ
    rw [← card_image_of_injOn (mem_indexedJoin_iff.1 hσ.1.1).2]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)

/-! ### The homology of the induced subcomplexes -/

variable (k : Type*) [Field k]

omit [Fintype Λ] in
/-- The part of the induced subcomplex in the two columns of a pair is a connected graph. -/
theorem isAcyclicBelow_pair (hM : IsOrientedMatching M) (hU : HasNeighbours R U)
    (hP : HasPaths R U) (e : M) :
    IsAcyclicBelow k (fullSub (relationComplex R) (U ∩ {v | v.1 = e.1.1 ∨ v.1 = e.1.2})) 2 := by
  set W : Set (Vertex n Λ) := U ∩ {v | v.1 = e.1.1 ∨ v.1 = e.1.2}
  have hedge {c c' : Λ} (hc : ⟨e.1.1, c⟩ ∈ U) (hc' : ⟨e.1.2, c'⟩ ∈ U) (h : R e c c') :
      ({⟨e.1.1, c⟩, ⟨e.1.2, c'⟩} : Finset (Vertex n Λ)) ∈ fullSub (relationComplex R) W := by
    have hne := hM.ne _ e.2
    have hmem {i b} (hb : (⟨i, b⟩ : Vertex n Λ) ∈
        ({⟨e.1.1, c⟩, ⟨e.1.2, c'⟩} : Finset (Vertex n Λ))) :
        (i = e.1.1 ∧ b = c) ∨ (i = e.1.2 ∧ b = c') := by
      rcases mem_insert.1 hb with hb | hb
      · cases hb
        exact .inl ⟨rfl, rfl⟩
      · cases mem_singleton.1 hb
        exact .inr ⟨rfl, rfl⟩
    refine ⟨⟨mem_indexedJoin_iff_labels.2 ⟨insert_nonempty _ _, fun i b b' hb hb' => ?_⟩,
      fun e₁ b b' hb hb' => ?_⟩, ?_⟩
    · rcases hmem hb with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases hmem hb' with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
      · rfl
      · exact absurd (h1.symm.trans h2) hne
      · exact absurd (h2.symm.trans h1) hne
      · rfl
    · have hv : e₁.1.1 = e.1.1 ∨ e₁.1.1 = e.1.2 := (hmem hb).imp And.left And.left
      obtain rfl : e₁ = e := Subtype.ext (hM.eq_of_mem _ e₁.2 _ e.2 _ (.inl rfl) hv)
      rcases hmem hb with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases hmem hb' with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
      · exact absurd h2.symm hne
      · exact h
      · exact absurd h1 hne
      · exact absurd h1 hne
    · intro v hv
      rcases mem_insert.1 (mem_coe.1 hv) with rfl | hv
      · exact ⟨hc, .inl rfl⟩
      · rw [mem_singleton.1 hv]
        exact ⟨hc', .inr rfl⟩
  have hswap {v w : Vertex n Λ} (h : ({v, w} : Finset _) ∈ fullSub (relationComplex R) W) :
      ({w, v} : Finset _) ∈ fullSub (relationComplex R) W := by rwa [pair_comm]
  let E : Vertex n Λ → Vertex n Λ → Prop := fun a b =>
    ({a, b} : Finset _) ∈ fullSub (relationComplex R) W
  have hsymm : Std.Symm E := ⟨fun _ _ => hswap⟩
  have hfirst {a b : Λ} (ha : ⟨e.1.1, a⟩ ∈ U) (hb : ⟨e.1.1, b⟩ ∈ U) :
      Relation.ReflTransGen E ⟨e.1.1, a⟩ ⟨e.1.1, b⟩ := by
    induction hP e a b ha hb with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨h1, h2, c', hc', hac, hbc⟩ := h
      exact ((ih h1).tail (hedge h1 hc' hac)).tail (hswap (hedge h2 hc' hbc))
  have hall {v : Vertex n Λ} (hv : v ∈ W) :
      ∃ a, ⟨e.1.1, a⟩ ∈ U ∧ Relation.ReflTransGen E v ⟨e.1.1, a⟩ := by
    obtain ⟨i, c⟩ := v
    obtain ⟨hvU, (rfl : i = _) | (rfl : i = _)⟩ := hv
    · exact ⟨c, hvU, .refl⟩
    · obtain ⟨a, ha, hR⟩ := hU.left e c hvU
      exact ⟨a, ha, .single (hswap (hedge ha hvU hR))⟩
  refine isAcyclicBelow_two_iff.2 ⟨?_, fun v w hv hw => ?_⟩
  · obtain ⟨c, hc⟩ := hU.nonempty e.1.1
    obtain ⟨c', hc', hR⟩ := hU.right e c hc
    exact ⟨⟨e.1.1, c⟩, (PreAbstractSimplicialComplex.isRelLowerSet_faces _ (hedge hc hc' hR)).2
      (singleton_subset_iff.2 (mem_insert_self _ _)) (singleton_nonempty _)⟩
  · obtain ⟨a, ha, hva⟩ := hall (hv.2 (mem_coe.2 (mem_singleton_self v)))
    obtain ⟨b, hb, hwb⟩ := hall (hw.2 (mem_coe.2 (mem_singleton_self w)))
    exact (hva.trans (hfirst ha hb)).trans (Relation.ReflTransGen.stdSymm.symm _ _ hwb)

omit [DecidableEq Λ] [Fintype Λ] in
/-- The part of the induced subcomplex in one column is not empty. -/
theorem isAcyclicBelow_column (hM : IsOrientedMatching M) (hU : HasNeighbours R U)
    (j : Fin (n + 1)) :
    IsAcyclicBelow k (fullSub (relationComplex R) (U ∩ {v | v.1 = j})) 1 := by
  obtain ⟨c, hc⟩ := hU.nonempty j
  refine isAcyclicBelow_one_of_mem (s := {⟨j, c⟩}) ⟨⟨mem_indexedJoin_iff_labels.2
    ⟨singleton_nonempty _, fun i b b' hb hb' => ?_⟩, fun e b b' hb hb' => ?_⟩, ?_⟩
  · cases mem_singleton.1 hb
    cases mem_singleton.1 hb'
    rfl
  · have h1 := congrArg Sigma.fst (mem_singleton.1 hb)
    have h2 := congrArg Sigma.fst (mem_singleton.1 hb')
    exact absurd (h1.trans h2.symm) (hM.ne _ e.2)
  · rw [coe_singleton, Set.singleton_subset_iff]
    exact ⟨hc, rfl⟩

omit [DecidableEq Λ] [Fintype Λ] in
/-- A set `B` of columns that is a union of pairs and of columns not covered by the matching is a
join factor: a set of vertices is a face if its parts over `B` and over the complement of `B` are
faces. -/
theorem mem_of_filter_mem {W : Set (Vertex n Λ)} {B : Finset (Fin (n + 1))}
    (hB : ∀ e ∈ M, e.1 ∈ B ↔ e.2 ∈ B) {σ : Finset (Vertex n Λ)}
    (h1 : {v ∈ σ | v.1 ∈ B} ∈ augFaces (fullSub (relationComplex R) W))
    (h2 : {v ∈ σ | v.1 ∉ B} ∈ augFaces (fullSub (relationComplex R) W)) :
    σ ∈ augFaces (fullSub (relationComplex R) W) := by
  have hlab {τ : Finset (Vertex n Λ)} (hτ : τ ∈ augFaces (fullSub (relationComplex R) W)) :
      (∀ j c c', (⟨j, c⟩ : Vertex n Λ) ∈ τ → (⟨j, c'⟩ : Vertex n Λ) ∈ τ → c = c') ∧
      (∀ (e : M) (c c' : Λ), ⟨e.1.1, c⟩ ∈ τ → ⟨e.1.2, c'⟩ ∈ τ → R e c c') ∧ ∀ v ∈ τ, v ∈ W := by
    rcases hτ with rfl | hτ
    · simp
    · exact ⟨(mem_indexedJoin_iff_labels.1 hτ.1.1).2, hτ.1.2, fun v hv => hτ.2 (mem_coe.2 hv)⟩
  obtain ⟨a1, b1, c1⟩ := hlab h1
  obtain ⟨a2, b2, c2⟩ := hlab h2
  rcases σ.eq_empty_or_nonempty with rfl | hne
  · exact empty_mem_augFaces
  refine .inr ⟨⟨mem_indexedJoin_iff_labels.2 ⟨hne, fun j c c' hc hc' => ?_⟩,
    fun e c c' hc hc' => ?_⟩, fun v hv => ?_⟩
  · by_cases hj : j ∈ B
    · exact a1 j c c' (mem_filter.2 ⟨hc, hj⟩) (mem_filter.2 ⟨hc', hj⟩)
    · exact a2 j c c' (mem_filter.2 ⟨hc, hj⟩) (mem_filter.2 ⟨hc', hj⟩)
  · by_cases hj : e.1.1 ∈ B
    · exact b1 e c c' (mem_filter.2 ⟨hc, hj⟩) (mem_filter.2 ⟨hc', (hB _ e.2).1 hj⟩)
    · exact b2 e c c' (mem_filter.2 ⟨hc, hj⟩) (mem_filter.2 ⟨hc', fun h => hj ((hB _ e.2).2 h)⟩)
  · by_cases hj : v.1 ∈ B
    · exact c1 v (mem_filter.2 ⟨hv, hj⟩)
    · exact c2 v (mem_filter.2 ⟨hv, hj⟩)

omit [Fintype Λ] in
/-- **The homology of a join of connected bipartite graphs and nonempty `0`-dimensional complexes.**
If the bipartite graphs of the relations induced on `U` are connected and `U` meets every column,
the reduced homology groups of the complex induced on `U` vanish in the degrees below `n`. -/
theorem isAcyclicBelow_relationComplex (hM : IsOrientedMatching M) (hU : HasNeighbours R U)
    (hP : HasPaths R U) : IsAcyclicBelow k (fullSub (relationComplex R) U) (n + 1) := by
  suffices h : ∀ (m : ℕ) (A : Finset (Fin (n + 1))), #A = m → (∀ e ∈ M, e.1 ∈ A ↔ e.2 ∈ A) →
      IsAcyclicBelow k (fullSub (relationComplex R) (U ∩ {v | v.1 ∈ A})) m by
    have := h (n + 1) univ (by simp) (by simp)
    simpa using this
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro A hAm hA
  rcases A.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · rw [card_empty] at hAm
    subst hAm
    exact isAcyclicBelow_zero
  -- a join factor over a set `B` of columns
  have key (B : Finset (Fin (n + 1))) (hBA : B ⊆ A) (hB0 : B.Nonempty)
      (hB : ∀ e ∈ M, e.1 ∈ B ↔ e.2 ∈ B)
      (h1 : IsAcyclicBelow k (fullSub (relationComplex R) (U ∩ {v | v.1 ∈ B})) #B) :
      IsAcyclicBelow k (fullSub (relationComplex R) (U ∩ {v | v.1 ∈ A})) m := by
    have hcard := card_sdiff_add_card_eq_card hBA
    have hpos := hB0.card_pos
    have h2 := ih #(A \ B) (by omega) (A \ B) rfl fun e he => by
      rw [mem_sdiff, mem_sdiff, hA e he, hB e he]
    have hm : m = #B + #(A \ B) := by omega
    rw [hm]
    classical
    refine isAcyclicBelow_of_filter (P := {v : Vertex n Λ | v.1 ∈ B}) (fun σ h1 h2 =>
      mem_of_filter_mem hB (by convert h1) (by convert h2)) ?_ ?_
    · convert h1 using 1
      refine SetLike.ext fun σ => ?_
      rw [mem_fullSub, mem_fullSub, mem_fullSub, and_assoc, ← Set.subset_inter_iff]
      refine and_congr_right fun _ => ?_
      rw [show U ∩ {v : Vertex n Λ | v.1 ∈ A} ∩ {v | v.1 ∈ B} = U ∩ {v | v.1 ∈ B} from
        Set.ext fun v => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hBA h.2⟩, h.2⟩⟩]
    · convert h2 using 1
      refine SetLike.ext fun σ => ?_
      rw [mem_fullSub, mem_fullSub, mem_fullSub, and_assoc, ← Set.subset_inter_iff]
      refine and_congr_right fun _ => ?_
      rw [show U ∩ {v : Vertex n Λ | v.1 ∈ A} ∩ {v | v.1 ∈ B}ᶜ = U ∩ {v | v.1 ∈ A \ B} from
        Set.ext fun v => ⟨fun h => ⟨h.1.1, mem_sdiff.2 ⟨h.1.2, h.2⟩⟩,
          fun h => ⟨⟨h.1, (mem_sdiff.1 h.2).1⟩, (mem_sdiff.1 h.2).2⟩⟩]
  by_cases hcov : ∃ e ∈ M, j = e.1 ∨ j = e.2
  · obtain ⟨e, he, hje⟩ := hcov
    have h1 : e.1 ∈ A := by
      rcases hje with rfl | rfl
      · exact hj
      · exact (hA e he).2 hj
    refine key {e.1, e.2} (insert_subset h1 (singleton_subset_iff.2 ((hA e he).1 h1)))
      (insert_nonempty _ _) (fun e' he' => ?_) ?_
    · simp only [mem_insert, mem_singleton]
      constructor <;> intro h
      · rw [hM.eq_of_mem e' he' e he _ (.inl rfl) h]
        exact .inr rfl
      · rw [hM.eq_of_mem e' he' e he _ (.inr rfl) h]
        exact .inl rfl
    · rw [card_pair (hM.ne e he)]
      simpa only [mem_insert, mem_singleton] using isAcyclicBelow_pair k hM hU hP ⟨e, he⟩
  · push Not at hcov
    refine key {j} (singleton_subset_iff.2 hj) (singleton_nonempty _) (fun e' he' => ?_) ?_
    · rw [mem_singleton, mem_singleton]
      exact iff_of_false (hcov e' he').1.symm (hcov e' he').2.symm
    · rw [card_singleton]
      simpa only [mem_singleton] using isAcyclicBelow_column k hM hU j

end TverbergCounts

end TopComb
