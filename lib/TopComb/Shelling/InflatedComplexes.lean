module

public import TopComb.Shelling.DecomposabilityCriteria
public import TopComb.Shelling.EchoComplexes
public import TopComb.Shelling.ConedComplexes

/-!
# Inflated complexes

Let `Γ` be a complex on the finite set `M` and `C` a family of pairwise disjoint finite sets, the
*classes*, indexed by `M`. The *inflation* of `Γ` is obtained by replacing every vertex `i` by the
simplex on `C i`: its faces are the sets of elements of the classes whose support is a face of `Γ`,
where the support of `F` is the set of the indices `i` such that `F` meets `C i`.

* `TopComb.classSupport`, `TopComb.shellingInflation`, `TopComb.inflationSkeleton`: Definition 4.2 of
  arXiv:2609.32721.
* `TopComb.isPure_inflationSkeleton`: a criterion for purity.
* `TopComb.minimal_nonface_inflationSkeleton_iff`,
  `TopComb.exists_minimal_nonfaces_inflationSkeleton`: **the minimal nonfaces of the `d`-dimensional
  inflation of a quiet complex** (Lemma 4.4 of arXiv:2609.32721).
* `TopComb.link_inflationSkeleton`, `TopComb.deletion_inflationSkeleton`: **links and deletions of
  vertices** (Lemma 4.7 of arXiv:2609.32721).
* `TopComb.inflationSkeleton_eq_echo`: the inflation of dimension three with classes of two elements
  is the echo of arXiv:2605.24732.

## References

* S. Oh, *Completing shellings with `d - 2` extra vertices*, arXiv:2609.32721, Section 4.
* D. Bolognini, P. Sentinelli, *Non-extendably shellable skeleta of simplices*, arXiv:2605.24732.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb

variable {M V : Type*} [Fintype M] [DecidableEq V]

/-- The **support** of the set `F` with respect to the family `C` of classes: the indices of the
classes that `F` meets. -/
def classSupport (C : M → Finset V) (F : Finset V) : Finset M := {i | ¬ Disjoint F (C i)}

/-- The set of all elements of the classes. -/
def classUnion (C : M → Finset V) : Finset V := univ.biUnion C

/-- **The inflation** of the complex `Γ` with respect to the family `C` of classes (Definition 4.2
of arXiv:2609.32721): the sets of elements of the classes whose support is a face of `Γ`. -/
def shellingInflation (C : M → Finset V) (Γ : PreAbstractSimplicialComplex M) :
    PreAbstractSimplicialComplex V where
  faces := {F | F ⊆ classUnion C ∧ classSupport C F ∈ Γ}
  isRelLowerSet_faces := by
    rintro F ⟨h1, h2⟩
    obtain ⟨i, hi⟩ := (Γ.isRelLowerSet_faces h2).1
    obtain ⟨x, hx, -⟩ := not_disjoint_iff.1 (mem_filter.1 hi).2
    refine ⟨⟨x, hx⟩, fun G hGF hG => ⟨hGF.trans h1, (Γ.isRelLowerSet_faces h2).2 ?_ ?_⟩⟩
    · exact fun j hj => mem_filter.2 ⟨mem_univ j, fun h => (mem_filter.1 hj).2 (h.mono_left hGF)⟩
    · obtain ⟨y, hy⟩ := hG
      obtain ⟨j, -, hj⟩ := mem_biUnion.1 (h1 (hGF hy))
      exact ⟨j, mem_filter.2 ⟨mem_univ j, not_disjoint_iff.2 ⟨y, hy, hj⟩⟩⟩

/-- **The `t`-dimensional inflation** (Definition 4.2 of arXiv:2609.32721): the `t`-skeleton of the
inflation. -/
def inflationSkeleton (t : ℕ) (C : M → Finset V) (Γ : PreAbstractSimplicialComplex M) :
    PreAbstractSimplicialComplex V := (shellingInflation C Γ).skeleton t

/-- The family of classes that is obtained by removing the element `p`. -/
def eraseClass (C : M → Finset V) (p : V) : M → Finset V := fun i => (C i).erase p

variable {C : M → Finset V} {Γ : PreAbstractSimplicialComplex M} {F G N : Finset V} {i j l : M}
  {p x : V} {d t : ℕ}

/-! ### Supports -/

theorem mem_classSupport : i ∈ classSupport C F ↔ ∃ x ∈ F, x ∈ C i := by
  rw [classSupport, mem_filter, and_iff_right (mem_univ i), not_disjoint_iff]

theorem mem_classUnion : x ∈ classUnion C ↔ ∃ i, x ∈ C i := by simp [classUnion]

theorem classSupport_mono (h : F ⊆ G) : classSupport C F ⊆ classSupport C G := fun _ hi =>
  let ⟨x, hx, hxi⟩ := mem_classSupport.1 hi
  mem_classSupport.2 ⟨x, h hx, hxi⟩

theorem classSupport_empty : classSupport C ∅ = ∅ :=
  eq_empty_iff_forall_notMem.2 fun i hi => by simpa using mem_classSupport.1 hi

theorem classSupport_nonempty (hF : F ⊆ classUnion C) (hne : F.Nonempty) :
    (classSupport C F).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_classUnion.1 (hF hx)
  exact ⟨i, mem_classSupport.2 ⟨x, hx, hi⟩⟩

omit [Fintype M] [DecidableEq V] in
/-- An element belongs to at most one class. -/
theorem class_unique (hC : Pairwise fun i j => Disjoint (C i) (C j)) (hi : x ∈ C i)
    (hj : x ∈ C j) : i = j := by
  by_contra h
  exact disjoint_left.1 (hC h) hi hj

theorem classSupport_insert (hC : Pairwise fun i j => Disjoint (C i) (C j)) [DecidableEq M]
    (hx : x ∈ C i) : classSupport C (insert x F) = insert i (classSupport C F) := by
  ext j
  rw [mem_insert, mem_classSupport, mem_classSupport]
  constructor
  · rintro ⟨y, hy, hyj⟩
    rcases mem_insert.1 hy with rfl | hy
    exacts [.inl (class_unique hC hyj hx), .inr ⟨y, hy, hyj⟩]
  · rintro (rfl | ⟨y, hy, hyj⟩)
    exacts [⟨x, mem_insert_self _ _, hx⟩, ⟨y, mem_insert_of_mem hy, hyj⟩]

/-- The sets with support in `σ`. -/
theorem classSupport_subset_iff (hC : Pairwise fun i j => Disjoint (C i) (C j))
    (hF : F ⊆ classUnion C) {σ : Finset M} : classSupport C F ⊆ σ ↔ F ⊆ σ.biUnion C := by
  constructor
  · intro h x hx
    obtain ⟨i, hi⟩ := mem_classUnion.1 (hF hx)
    exact mem_biUnion.2 ⟨i, h (mem_classSupport.2 ⟨x, hx, hi⟩), hi⟩
  · intro h i hi
    obtain ⟨x, hx, hxi⟩ := mem_classSupport.1 hi
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.1 (h hx)
    exact class_unique hC hxi hxj ▸ hj

theorem biUnion_subset_classUnion (σ : Finset M) : σ.biUnion C ⊆ classUnion C :=
  biUnion_subset_biUnion_of_subset_left _ (subset_univ σ)

/-! ### Faces -/

theorem mem_inflation : F ∈ shellingInflation C Γ ↔ F ⊆ classUnion C ∧ classSupport C F ∈ Γ := Iff.rfl

theorem mem_inflationSkeleton :
    F ∈ inflationSkeleton t C Γ ↔ (F ⊆ classUnion C ∧ classSupport C F ∈ Γ) ∧ #F ≤ t + 1 := by
  rw [inflationSkeleton, mem_skeleton, mem_inflation]

theorem inflationSkeleton_mono {Γ' : PreAbstractSimplicialComplex M} (h : Γ ≤ Γ') :
    inflationSkeleton t C Γ ≤ inflationSkeleton t C Γ' := fun _ hF =>
  have hF' := mem_inflationSkeleton.1 hF
  mem_inflationSkeleton.2 ⟨⟨hF'.1.1, h hF'.1.2⟩, hF'.2⟩

theorem singleton_mem_inflationSkeleton (hC : Pairwise fun i j => Disjoint (C i) (C j))
    (hx : x ∈ C i) : {x} ∈ inflationSkeleton t C Γ ↔ {i} ∈ Γ := by
  classical
  have h : classSupport C {x} = {i} := by
    rw [← insert_empty_eq, classSupport_insert hC hx, classSupport_empty]
    rfl
  rw [mem_inflationSkeleton, h, card_singleton, and_iff_left (by omega),
    and_iff_right (singleton_subset_iff.2 (mem_classUnion.2 ⟨i, hx⟩))]

/-- The inflation of a simplex is a skeleton of a simplex. -/
theorem inflationSkeleton_simplex (hC : Pairwise fun i j => Disjoint (C i) (C j)) (σ : Finset M) :
    inflationSkeleton t C (simplex σ) = (simplex (σ.biUnion C)).skeleton t := by
  refine SetLike.ext fun F => ?_
  rw [mem_inflationSkeleton, mem_skeleton, mem_simplex, mem_simplex]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨nonempty_iff_ne_empty.2 ?_, (classSupport_subset_iff hC h1).1 h3⟩
    rintro rfl
    rw [classSupport_empty] at h2
    simp at h2
  · rintro ⟨h1, h2⟩
    have h3 := h2.trans (biUnion_subset_classUnion σ)
    exact ⟨h3, classSupport_nonempty h3 h1, (classSupport_subset_iff hC h3).2 h2⟩

/-- **Purity of inflations.** If every face of `Γ` is contained in a face whose classes have
altogether at least `t + 1` elements, then the `t`-dimensional inflation is pure of dimension
`t`. -/
theorem isPure_inflationSkeleton (hC : Pairwise fun i j => Disjoint (C i) (C j))
    (h : ∀ T ∈ Γ, ∃ σ ∈ Γ, T ⊆ σ ∧ t + 1 ≤ #(σ.biUnion C)) :
    (inflationSkeleton t C Γ).IsPure t := by
  refine isPure_iff.2 fun F hF => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_inflationSkeleton.1 hF
  obtain ⟨σ, hσ, h4, h5⟩ := h _ h2
  obtain ⟨H, h6, h7, h8⟩ :=
    exists_subsuperset_card_eq ((classSupport_subset_iff hC h1).1 h4) h3 h5
  have h9 := h7.trans (biUnion_subset_classUnion σ)
  refine ⟨H, mem_inflationSkeleton.2 ⟨⟨h9, ?_⟩, h8.le⟩, h6, h8⟩
  exact (Γ.isRelLowerSet_faces hσ).2 ((classSupport_subset_iff hC h9).2 h7)
    (classSupport_nonempty h9 (card_pos.1 (by omega)))

theorem inflationSkeleton_ne_bot (hC : Pairwise fun i j => Disjoint (C i) (C j)) (hx : x ∈ C i)
    (hi : {i} ∈ Γ) : inflationSkeleton t C Γ ≠ ⊥ := fun h => by
  have h1 := (singleton_mem_inflationSkeleton (t := t) (Γ := Γ) hC hx).2 hi
  rw [h] at h1
  exact h1

/-! ### Links and deletions of vertices -/

omit [Fintype M] in
theorem pairwise_eraseClass (hC : Pairwise fun i j => Disjoint (C i) (C j)) (p : V) :
    Pairwise fun i j => Disjoint (eraseClass C p i) (eraseClass C p j) := fun _ _ h =>
  (hC h).mono (erase_subset _ _) (erase_subset _ _)

omit [Fintype M] in
/-- Removing an element of the class of `l` does not change the other classes. -/
theorem eraseClass_of_ne (hC : Pairwise fun i j => Disjoint (C i) (C j)) (hp : p ∈ C l)
    (hi : i ≠ l) : eraseClass C p i = C i :=
  erase_eq_of_notMem fun h => hi (class_unique hC h hp)

theorem subset_classUnion_eraseClass : F ⊆ classUnion (eraseClass C p) ↔
    F ⊆ classUnion C ∧ p ∉ F := by
  simp only [subset_iff, mem_classUnion, eraseClass, mem_erase]
  constructor
  · intro h
    refine ⟨fun x hx => (h hx).imp fun _ h => h.2, fun hp => ?_⟩
    obtain ⟨i, hi⟩ := h hp
    exact hi.1 rfl
  · exact fun h x hx => (h.1 hx).imp fun _ h' => ⟨fun h'' => h.2 (h'' ▸ hx), h'⟩

theorem classSupport_eraseClass (hp : p ∉ F) :
    classSupport (eraseClass C p) F = classSupport C F := by
  ext i
  rw [mem_classSupport, mem_classSupport]
  refine exists_congr fun x => and_congr_right fun hx => ?_
  have h : x ≠ p := fun h => hp (h ▸ hx)
  exact mem_erase.trans (and_iff_right h)

/-- **Deletions of vertices of an inflation** (Lemma 4.7 of arXiv:2609.32721). -/
theorem deletion_inflationSkeleton : deletion (inflationSkeleton t C Γ) {p} =
    inflationSkeleton t (eraseClass C p) Γ := by
  refine SetLike.ext fun F => ?_
  rw [mem_deletion, singleton_subset_iff, mem_inflationSkeleton, mem_inflationSkeleton,
    subset_classUnion_eraseClass]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨⟨⟨h1, h4⟩, by rwa [classSupport_eraseClass h4]⟩, h3⟩
  · rintro ⟨⟨⟨h1, h4⟩, h2⟩, h3⟩
    exact ⟨⟨⟨h1, by rwa [classSupport_eraseClass h4] at h2⟩, h3⟩, h4⟩

/-- The faces of the link of the vertex `p` in the class of `l`. -/
theorem mem_link_inflationSkeleton [DecidableEq M]
    (hC : Pairwise fun i j => Disjoint (C i) (C j)) (hp : p ∈ C l) :
    F ∈ link (inflationSkeleton t C Γ) {p} ↔ F.Nonempty ∧ p ∉ F ∧ F ⊆ classUnion C ∧
      insert l (classSupport C F) ∈ Γ ∧ #F ≤ t := by
  rw [mem_link_nonempty, disjoint_singleton_right]
  refine and_congr_right fun _ => and_congr_right fun hpF => ?_
  rw [union_comm, ← insert_eq, mem_inflationSkeleton, classSupport_insert hC hp,
    card_insert_of_notMem hpF, insert_subset_iff, and_iff_right (mem_classUnion.2 ⟨l, hp⟩),
    and_assoc, Nat.succ_le_succ_iff]

/-- **Links of vertices of an inflation** (Lemma 4.7 of arXiv:2609.32721). Let `t ≥ 1` and let `p`
be a vertex of the `t`-dimensional inflation of `Γ` in the class of `l`. The link of `p` is the
`(t - 1)`-dimensional inflation of the join of the link of `l` with `l`, where `p` is removed from
the class of `l`. -/
theorem link_inflationSkeleton [DecidableEq M] (hC : Pairwise fun i j => Disjoint (C i) (C j))
    (ht : 1 ≤ t) (hp : p ∈ C l) (hpK : {p} ∈ inflationSkeleton t C Γ) :
    link (inflationSkeleton t C Γ) {p} =
      inflationSkeleton (t - 1) (eraseClass C p) (joinVertices (link Γ {l}) {l}) := by
  have hl : {l} ∈ Γ := (singleton_mem_inflationSkeleton hC hp).1 hpK
  have hdisj : ∀ T ∈ link Γ {l}, Disjoint T {l} := fun T hT => (mem_link_nonempty.1 hT).2.1
  refine SetLike.ext fun F => ?_
  rw [mem_link_inflationSkeleton hC hp, mem_inflationSkeleton, mem_joinVertices hdisj,
    subset_classUnion_eraseClass]
  have key : ∀ T : Finset M, T \ {l} ∈ augFaces (link Γ {l}) ↔ insert l T ∈ Γ := by
    intro T
    have h1 : T \ {l} ∪ {l} = insert l T := by
      rw [sdiff_union_self_eq_union, union_comm]
      rfl
    rcases (T \ {l}).eq_empty_or_nonempty with h | h
    · rw [h, empty_union] at h1
      rw [h, ← h1]
      exact iff_of_true empty_mem_augFaces hl
    · rw [mem_augFaces_of_nonempty h, mem_link_nonempty, h1, and_iff_right h,
        and_iff_right sdiff_disjoint]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    rw [classSupport_eraseClass h2, key]
    exact ⟨⟨⟨h3, h2⟩, classSupport_nonempty h3 h1, h4⟩, by omega⟩
  · rintro ⟨⟨⟨h3, h2⟩, h1, h4⟩, h5⟩
    rw [classSupport_eraseClass h2] at h1 h4
    refine ⟨nonempty_iff_ne_empty.2 ?_, h2, h3, (key _).1 h4, by omega⟩
    rintro rfl
    rw [classSupport_empty] at h1
    simp at h1

/-! ### Minimal nonfaces of inflations of quiet complexes -/

section Quiet

variable [DecidableEq M]

omit [DecidableEq M] in
/-- The faces of an inflation, with the empty face, that have at most `d + 1` elements. -/
theorem mem_augFaces_inflationSkeleton (hF : F ⊆ classUnion C) (hFd : #F ≤ d + 1) :
    F ∈ augFaces (inflationSkeleton d C Γ) ↔ classSupport C F ∈ augFaces Γ := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rw [classSupport_empty]
    exact iff_of_true empty_mem_augFaces empty_mem_augFaces
  · rw [mem_augFaces_of_nonempty hne, mem_augFaces_of_nonempty (classSupport_nonempty hF hne),
      mem_inflationSkeleton, and_iff_left hFd, and_iff_right hF]

omit [DecidableEq M] in
/-- The inflation of a pure two-dimensional complex is pure if the classes of the vertices have
`d - 1` elements and `d ≥ 2`. -/
theorem isPure_inflationSkeleton_of_card (hC : Pairwise fun i j => Disjoint (C i) (C j))
    (hΓ : Γ.IsPure 2) (hd : 2 ≤ d) (hCd : ∀ i, {i} ∈ Γ → #(C i) = d - 1) :
    (inflationSkeleton d C Γ).IsPure d := by
  refine isPure_inflationSkeleton hC fun T hT => ?_
  obtain ⟨σ, h1, h2, h3⟩ := hΓ.exists_coface hT
  refine ⟨σ, h1, h2, ?_⟩
  rw [card_biUnion fun i _ j _ hij => hC hij, sum_congr rfl fun i hi => hCd i
    ((Γ.isRelLowerSet_faces h1).2 (singleton_subset_iff.2 hi) (singleton_nonempty i)), sum_const,
    h3, smul_eq_mul]
  omega

/-- A minimal nonface of the inflation with support of three elements. -/
theorem minimal_nonface_triple (hC : Pairwise fun i j => Disjoint (C i) (C j)) (hd : 2 ≤ d)
    (hgraph : ∀ T : Finset M, T.Nonempty → #T ≤ 2 → T ∈ Γ) {p q r : V} {a b c : M}
    (hp : p ∈ C a) (hq : q ∈ C b) (hr : r ∈ C c) (h : {a, b, c} ∉ Γ) :
    Minimal (· ∉ augFaces (inflationSkeleton d C Γ)) {p, q, r} := by
  have hsub : ({p, q, r} : Finset V) ⊆ classUnion C := by
    simp only [insert_subset_iff, singleton_subset_iff, mem_classUnion]
    exact ⟨⟨a, hp⟩, ⟨b, hq⟩, ⟨c, hr⟩⟩
  have hsupp : classSupport C {p, q, r} = {a, b, c} := by
    rw [classSupport_insert hC hp, classSupport_insert hC hq, ← insert_empty_eq,
      classSupport_insert hC hr, classSupport_empty]
    rfl
  have h3 : #({p, q, r} : Finset V) ≤ d + 1 := card_le_three.trans (by omega)
  constructor
  · change _ ∉ augFaces _
    rw [mem_augFaces_inflationSkeleton hsub h3, hsupp,
      mem_augFaces_of_nonempty (insert_nonempty _ _)]
    exact h
  · intro N hN hNs
    by_contra hcon
    refine hN ?_
    have hNs' : N ⊆ {p, q, r} := hNs
    have h4 : #N < #({p, q, r} : Finset V) := card_lt_card ⟨hNs', hcon⟩
    rw [mem_augFaces_inflationSkeleton (hNs'.trans hsub) ((card_le_card hNs').trans h3)]
    refine (classSupport C N).eq_empty_or_nonempty.imp id fun h5 => hgraph _ h5 ?_
    have h6 : classSupport C N ⊆ N.biUnion fun x => {i | x ∈ C i} := fun i hi => by
      obtain ⟨x, hx, hxi⟩ := mem_classSupport.1 hi
      exact mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨mem_univ i, hxi⟩⟩
    have h7 : #(N.biUnion fun x => ({i | x ∈ C i} : Finset M)) ≤ #N * 1 :=
      card_biUnion_le_card_mul _ _ _ fun x _ => card_le_one.2 fun i hi j hj =>
        class_unique hC (mem_filter.1 hi).2 (mem_filter.1 hj).2
    have h8 := card_le_card h6
    have h9 : #({p, q, r} : Finset V) ≤ 3 := card_le_three
    omega

omit [Fintype M] [DecidableEq M] in
/-- Four indices contain two different triples that are not faces of a quiet complex. -/
theorem exists_two_nonfaces
    (hquad : ∀ S : Finset M, #S = 4 → {T | T ∈ Γ ∧ #T = 3 ∧ T ⊆ S}.ncard ≤ 2) {S : Finset M}
    (hS : #S = 4) : ∃ T₁ T₂ : Finset M, T₁ ≠ T₂ ∧ T₁ ⊆ S ∧ T₂ ⊆ S ∧ #T₁ = 3 ∧ #T₂ = 3 ∧
      T₁ ∉ Γ ∧ T₂ ∉ Γ := by
  classical
  have h1 : #((S.powersetCard 3).filter (· ∈ Γ)) ≤ 2 := by
    have h2 := hquad S hS
    rwa [show {T | T ∈ Γ ∧ #T = 3 ∧ T ⊆ S} =
      (((S.powersetCard 3).filter (· ∈ Γ) : Finset _) : Set (Finset M)) from Set.ext fun T => by
        simp only [Set.mem_ofPred_eq, coe_filter, mem_powersetCard]
        tauto, Set.ncard_coe_finset] at h2
  have h2 : 1 < #((S.powersetCard 3).filter (· ∉ Γ)) := by
    have h3 := card_filter_add_card_filter_not (s := S.powersetCard 3) (· ∈ Γ)
    rw [card_powersetCard, hS, show Nat.choose 4 3 = 4 from rfl] at h3
    omega
  obtain ⟨T₁, h3, T₂, h4, h5⟩ := one_lt_card.1 h2
  simp only [mem_filter, mem_powersetCard] at h3 h4
  exact ⟨T₁, T₂, h5, h3.1.1, h4.1.1, h3.1.2, h4.1.2, h3.2, h4.2⟩

/-- For a triple in the support of `N` that is not a face there is a minimal nonface in `N` with
this support. -/
theorem exists_minimal_nonface_subset (hC : Pairwise fun i j => Disjoint (C i) (C j)) (hd : 2 ≤ d)
    (hgraph : ∀ T : Finset M, T.Nonempty → #T ≤ 2 → T ∈ Γ) {T : Finset M} (hT : #T = 3)
    (hTΓ : T ∉ Γ) (hTN : T ⊆ classSupport C N) :
    ∃ p q r a b c, p ∈ C a ∧ q ∈ C b ∧ r ∈ C c ∧ T = {a, b, c} ∧ {p, q, r} ⊆ N ∧
      classSupport C {p, q, r} = T ∧
      Minimal (· ∉ augFaces (inflationSkeleton d C Γ)) {p, q, r} := by
  obtain ⟨a, b, c, -, -, -, rfl⟩ := card_eq_three.1 hT
  simp only [insert_subset_iff, singleton_subset_iff, mem_classSupport] at hTN
  obtain ⟨⟨p, hpN, hp⟩, ⟨q, hqN, hq⟩, ⟨r, hrN, hr⟩⟩ := hTN
  refine ⟨p, q, r, a, b, c, hp, hq, hr, rfl, ?_, ?_,
    minimal_nonface_triple hC hd hgraph hp hq hr hTΓ⟩
  · simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨hpN, hqN, hrN⟩
  · rw [classSupport_insert hC hp, classSupport_insert hC hq, ← insert_empty_eq,
      classSupport_insert hC hr, classSupport_empty]
    rfl

/-- **The minimal nonfaces of the inflation of a quiet complex** (Lemma 4.4 (1) of
arXiv:2609.32721). Let `Γ` be a complex that contains all vertices and edges and at most two of the
triangles of any four vertices, for example a quiet complex. For `d ≥ 2` the minimal nonfaces of the
`d`-dimensional inflation with at most `d + 1` elements are the sets `{p, q, r}`, where `p`, `q`,
`r` belong to the classes of `a`, `b`, `c` and `{a, b, c}` is a triple that is not a face of `Γ`. -/
theorem minimal_nonface_inflationSkeleton_iff (hC : Pairwise fun i j => Disjoint (C i) (C j))
    (hgraph : ∀ T : Finset M, T.Nonempty → #T ≤ 2 → T ∈ Γ)
    (hquad : ∀ S : Finset M, #S = 4 → {T | T ∈ Γ ∧ #T = 3 ∧ T ⊆ S}.ncard ≤ 2) (hd : 2 ≤ d)
    (hN : N ⊆ classUnion C) (hNd : #N ≤ d + 1) :
    Minimal (· ∉ augFaces (inflationSkeleton d C Γ)) N ↔ ∃ p q r a b c, p ∈ C a ∧ q ∈ C b ∧
      r ∈ C c ∧ #{a, b, c} = 3 ∧ {a, b, c} ∉ Γ ∧ N = {p, q, r} := by
  constructor
  · intro h
    have h1 := h.prop
    rw [mem_augFaces_inflationSkeleton hN hNd] at h1
    have h2 : 3 ≤ #(classSupport C N) := by
      by_contra hcon
      exact h1 ((classSupport C N).eq_empty_or_nonempty.imp id fun h3 => hgraph _ h3 (by omega))
    obtain ⟨T, hT, hTc, hTΓ⟩ : ∃ T ⊆ classSupport C N, #T = 3 ∧ T ∉ Γ := by
      rcases h2.eq_or_lt with h3 | h3
      · exact ⟨_, Subset.rfl, h3.symm, fun h4 => h1 (.inr h4)⟩
      · obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h3)
        obtain ⟨T, -, -, h4, -, h5, -, h6, -⟩ := exists_two_nonfaces hquad hSc
        exact ⟨T, h4.trans hS, h5, h6⟩
    obtain ⟨p, q, r, a, b, c, hp, hq, hr, rfl, h4, -, h5⟩ :=
      exists_minimal_nonface_subset hC hd hgraph hTc hTΓ hT
    exact ⟨p, q, r, a, b, c, hp, hq, hr, hTc, hTΓ, Subset.antisymm (h.le_of_le h5.prop h4) h4⟩
  · rintro ⟨p, q, r, a, b, c, hp, hq, hr, -, h2, rfl⟩
    exact minimal_nonface_triple hC hd hgraph hp hq hr h2

/-- **Nonfaces of the inflation of a quiet complex** (Lemma 4.4 (2) of arXiv:2609.32721). Under the
hypotheses of `TopComb.minimal_nonface_inflationSkeleton_iff` every nonface with at least four and
at most `d + 1` elements contains two different minimal nonfaces. -/
theorem exists_minimal_nonfaces_inflationSkeleton
    (hC : Pairwise fun i j => Disjoint (C i) (C j))
    (hgraph : ∀ T : Finset M, T.Nonempty → #T ≤ 2 → T ∈ Γ)
    (hquad : ∀ S : Finset M, #S = 4 → {T | T ∈ Γ ∧ #T = 3 ∧ T ⊆ S}.ncard ≤ 2) (hd : 2 ≤ d)
    (hN : N ⊆ classUnion C) (h4 : 4 ≤ #N) (hNd : #N ≤ d + 1) (h : N ∉ inflationSkeleton d C Γ) :
    ∃ N₁ N₂ : Finset V, N₁ ≠ N₂ ∧ N₁ ⊆ N ∧ N₂ ⊆ N ∧
      Minimal (· ∉ augFaces (inflationSkeleton d C Γ)) N₁ ∧
      Minimal (· ∉ augFaces (inflationSkeleton d C Γ)) N₂ := by
  have h1 : classSupport C N ∉ augFaces Γ := by
    rwa [← mem_augFaces_inflationSkeleton hN hNd,
      mem_augFaces_of_nonempty (card_pos.1 (by omega))]
  have h2 : 3 ≤ #(classSupport C N) := by
    by_contra hcon
    exact h1 ((classSupport C N).eq_empty_or_nonempty.imp id fun h3 => hgraph _ h3 (by omega))
  rcases h2.eq_or_lt with h3 | h3
  · obtain ⟨p, q, r, a, b, c, hp, hq, hr, h5, h6, h7, h8⟩ :=
      exists_minimal_nonface_subset hC hd hgraph h3.symm (fun h => h1 (.inr h)) Subset.rfl
    -- an element of `N` that is not `p`, `q` or `r`
    obtain ⟨x, hxN, hx⟩ := exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt (card_le_three (a := p) (b := q) (c := r)) (Nat.lt_of_succ_le h4))
    have hΓ' : {a, b, c} ∉ Γ := fun h => h1 (.inr (h5 ▸ h))
    simp only [mem_insert, mem_singleton, not_or] at hx
    simp only [insert_subset_iff, singleton_subset_iff] at h6
    obtain ⟨i, hi⟩ := mem_classUnion.1 (hN hxN)
    have hi' : i ∈ ({a, b, c} : Finset M) := h5 ▸ mem_classSupport.2 ⟨x, hxN, hi⟩
    have hsub : ∀ {u v w : V}, u ∈ N → v ∈ N → w ∈ N → ({u, v, w} : Finset V) ⊆ N :=
      fun hu hv hw => by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨hu, hv, hw⟩
    refine ⟨{p, q, r}, ?_⟩
    simp only [mem_insert, mem_singleton] at hi'
    rcases hi' with rfl | rfl | rfl
    · refine ⟨{x, q, r}, fun h => ?_, hsub h6.1 h6.2.1 h6.2.2, hsub hxN h6.2.1 h6.2.2, h8,
        minimal_nonface_triple hC hd hgraph hi hq hr hΓ'⟩
      have h9 : x ∈ ({p, q, r} : Finset V) := h ▸ mem_insert_self _ _
      simp only [mem_insert, mem_singleton] at h9
      tauto
    · refine ⟨{p, x, r}, fun h => ?_, hsub h6.1 h6.2.1 h6.2.2, hsub h6.1 hxN h6.2.2, h8,
        minimal_nonface_triple hC hd hgraph hp hi hr hΓ'⟩
      have h9 : x ∈ ({p, q, r} : Finset V) := h ▸ by simp
      simp only [mem_insert, mem_singleton] at h9
      tauto
    · refine ⟨{p, q, x}, fun h => ?_, hsub h6.1 h6.2.1 h6.2.2, hsub h6.1 h6.2.1 hxN, h8,
        minimal_nonface_triple hC hd hgraph hp hq hi hΓ'⟩
      have h9 : x ∈ ({p, q, r} : Finset V) := h ▸ by simp
      simp only [mem_insert, mem_singleton] at h9
      tauto
  · obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h3)
    obtain ⟨T₁, T₂, h5, h6, h7, h8, h9, h10, h11⟩ := exists_two_nonfaces hquad hSc
    obtain ⟨p, q, r, -, -, -, -, -, -, -, h12, h13, h14⟩ :=
      exists_minimal_nonface_subset hC hd hgraph h8 h10 (h6.trans hS)
    obtain ⟨p', q', r', -, -, -, -, -, -, -, h15, h16, h17⟩ :=
      exists_minimal_nonface_subset hC hd hgraph h9 h11 (h7.trans hS)
    exact ⟨_, _, fun h => h5 (by rw [← h13, h, h16]), h12, h15, h14, h17⟩

end Quiet

/-! ### The echo -/

/-- **The echo is an inflation** (Section 4.2 of arXiv:2609.32721). For a pure two-dimensional
complex `Γ` the three-dimensional inflation with the classes `{(i, false), (i, true)}` is the echo
of `Γ` in the sense of Definition 3.9 of arXiv:2605.24732. -/
theorem inflationSkeleton_eq_echo [DecidableEq M] (hΓ : Γ.IsPure 2) :
    inflationSkeleton 3 (fun i : M => ({i} ×ˢ univ : Finset (M × Bool))) Γ = echo Γ := by
  refine SetLike.ext fun F => ?_
  have h1 : F ⊆ classUnion fun i : M => ({i} ×ˢ univ : Finset (M × Bool)) := fun x _ =>
    mem_classUnion.2 ⟨x.1, mem_product.2 ⟨mem_singleton_self _, mem_univ _⟩⟩
  have h2 : classSupport (fun i : M => ({i} ×ˢ univ : Finset (M × Bool))) F = F.image Prod.fst := by
    ext i
    simp only [mem_classSupport, mem_product, mem_singleton, mem_univ, and_true, mem_image]
  rw [mem_inflationSkeleton, mem_echo_iff hΓ, and_iff_right h1, h2]
  exact and_comm

end TopComb
