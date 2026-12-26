module

public import TopComb.CohenMacaulay.Poset
public import TopComb.Leray.VertexSequence
public import TopComb.Nerve.MappingCylinder

/-!
# The homology of induced subcomplexes

Let `K` be a simplicial complex and `A` a set of vertices such that the links of the faces that
have no vertex in `A` are acyclic below a degree. Then `K` and the subcomplex `fullSub K A` that is
induced on `A` have the same homology below that degree. The complex may be infinite; only the faces
without vertices in `A` need a bounded number of vertices.

`IsAcyclicBelow R K n` says that the reduced homology groups `H̃_i(K; R)` vanish for `i < n - 1`,
that is, `K` is `(n - 2)`-acyclic over `R`.

* `TopComb.InducedSubcomplexes.isAcyclicBelow_fullSub_iff`: `K` is `(n - 2)`-acyclic if and only if
  `fullSub K A` is, if the links are `(n - 2)`-acyclic.
* `TopComb.InducedSubcomplexes.isAcyclicBelow_of_fullSub`: from the subcomplex to `K` the conclusion
  holds in one more degree.
* `TopComb.InducedSubcomplexes.isAcyclicBelow_orderComplex_iff`: the version for a subset `A` of a
  poset `P`, where the sets `P_{> x}` for `x ∉ A` are `(n - 2)`-acyclic.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Lemmas 11.11 and 11.12.
-/

@[expose] public section

open Finset TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex
  TauCeti.AbstractSimplicialComplex
  TopComb.SetChain TopComb.Leray TopComb.Nerve

namespace TopComb.InducedSubcomplexes

variable {ι : Type*} {R : Type*} [CommRing R] {K : PreAbstractSimplicialComplex ι} {A B : Set ι}
  {n : ℕ}

theorem mem_augFaces_fullSub {s : Finset ι} :
    s ∈ augFaces (fullSub K A) ↔ s ∈ augFaces K ∧ ∀ v ∈ s, v ∈ A := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [empty_mem_augFaces]
  · rw [mem_augFaces_of_nonempty hs, mem_augFaces_of_nonempty hs]
    rfl

theorem fullSub_eq_map_restrict [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (A : Set ι) :
    fullSub K A = (K.restrict A).map Subtype.val :=
  SetLike.ext fun σ => (mem_map_restrict_iff K A σ).symm

/-- The induced subcomplex as a complex on all vertices or on the vertices in `A`. -/
theorem isAcyclicBelow_fullSub_iff_restrict :
    IsAcyclicBelow R (fullSub K A) n ↔ IsAcyclicBelow R (K.restrict A) n := by
  classical
  rw [fullSub_eq_map_restrict, isAcyclicBelow_map_iff Subtype.val_injective]

section Links

variable [DecidableEq ι]

/-- The link of a face in an induced subcomplex is the induced subcomplex of the link. -/
theorem link_fullSub {σ : Finset ι} (hσ : ∀ v ∈ σ, v ∈ A) :
    link (fullSub K A) σ = fullSub (link K σ) A := by
  refine SetLike.ext fun τ => ?_
  rw [mem_link_nonempty, mem_fullSub, mem_fullSub, mem_link_nonempty, coe_union,
    Set.union_subset_iff, and_iff_left (show (σ : Set ι) ⊆ A from hσ), and_assoc, and_assoc]

variable (R K A n) in
/-- The links of the faces of `K` without vertices in `A` are `(n - 2)`-acyclic over `R`. -/
def HasAcyclicLinksOutside : Prop :=
  ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) → IsAcyclicBelow R (link K σ) n

theorem HasAcyclicLinksOutside.mono {m : ℕ} (h : HasAcyclicLinksOutside R K A n) (hm : m ≤ n) :
    HasAcyclicLinksOutside R K A m := fun σ hσ hA => (h σ hσ hA).mono hm

theorem HasAcyclicLinksOutside.link (h : HasAcyclicLinksOutside R K A n) {x : ι} (hx : x ∉ A) :
    HasAcyclicLinksOutside R (link K {x}) A n := by
  intro σ hσ hA
  obtain ⟨-, hd, hσK⟩ := mem_link_nonempty.1 hσ
  rw [link_link hd.symm]
  refine h _ (by rwa [union_comm]) fun v hv => ?_
  rcases mem_union.1 hv with hv | hv
  · exact mem_singleton.1 hv ▸ hx
  · exact hA v hv

theorem card_le_of_mem_link_singleton {N : ℕ} (hN : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) → σ.card ≤ N + 1)
    {x : ι} (hx : x ∉ A) : ∀ σ ∈ link K {x}, (∀ v ∈ σ, v ∉ A) → σ.card ≤ N := by
  intro σ hσ hA
  obtain ⟨-, hd, hσK⟩ := mem_link_nonempty.1 hσ
  have h := hN _ hσK fun v hv => ?_
  · rw [card_union_of_disjoint hd, card_singleton] at h
    omega
  · rcases mem_union.1 hv with hv | hv
    · exact hA v hv
    · exact mem_singleton.1 hv ▸ hx

end Links

/-- The link of a vertex `x` in the subcomplex on `B ∪ {x}`, as a family of sets. -/
theorem vertexLink_augFaces_fullSub [LinearOrder ι] {x : ι} (hx : x ∉ B) (hxK : {x} ∈ K) :
    vertexLink (augFaces (fullSub K (insert x B))) x = augFaces (fullSub (link K {x}) B) := by
  ext t
  rw [mem_vertexLink, mem_augFaces_fullSub, mem_augFaces_fullSub, mem_augFaces_link (.inr hxK),
    disjoint_singleton_right, union_comm, singleton_union, and_assoc]
  refine and_congr_right fun hxt => and_congr_right fun _ => ⟨fun h v hv => ?_, fun h v hv => ?_⟩
  · refine (h v (mem_insert_of_mem hv)).resolve_left ?_
    rintro rfl
    exact hxt hv
  · rcases mem_insert.1 hv with rfl | hv
    · exact .inl rfl
    · exact .inr (h v hv)

theorem vertexDeletion_augFaces_fullSub {x : ι} (hx : x ∉ B) :
    vertexDeletion (augFaces (fullSub K (insert x B))) x = augFaces (fullSub K B) := by
  ext t
  rw [mem_vertexDeletion, mem_augFaces_fullSub, mem_augFaces_fullSub, and_assoc]
  refine and_congr_right fun _ => ⟨fun h v hv => (h.1 v hv).resolve_left ?_,
    fun h => ⟨fun v hv => .inr (h v hv), fun hxt => hx (h x hxt)⟩⟩
  rintro rfl
  exact h.2 hv

/-- A vertex that does not belong to the complex may be left out. -/
theorem fullSub_insert_of_notMem {x : ι} (hxK : {x} ∉ K) :
    fullSub K (insert x B) = fullSub K B := by
  refine SetLike.ext fun σ => and_congr_right fun hσ => ⟨fun h v hv => (h hv).resolve_left ?_,
    fun h => h.trans (Set.subset_insert _ _)⟩
  rintro rfl
  exact hxK (singleton_mem_of_mem hσ hv)

/-- A chain of `K` whose faces have their vertices in `A` or in a finite set. -/
theorem exists_finset_supp [LinearOrder ι] {S : Set (Finset ι)} {j : ℕ} {y : Finset ι →₀ R}
    (hy : supp R S j y) : ∃ F : Finset ι, ∀ s, y s ≠ 0 → s ∈ S ∧ s.card = j ∧ ∀ v ∈ s, v ∈ F :=
  ⟨y.support.biUnion id, fun s hs => ⟨((supp_iff R).1 hy s hs).1, ((supp_iff R).1 hy s hs).2,
    fun _ hv => mem_biUnion.2 ⟨s, Finsupp.mem_support_iff.2 hs, hv⟩⟩⟩

/-! ### From the complex to the induced subcomplexes -/

variable [DecidableEq ι]

/-- **Induced subcomplexes, homology** (A. Björner, *Topological methods*, Handbook of
Combinatorics, 1995, Lemma 11.11, one implication). Let the links of the faces of `K` without
vertices in `A` be `(n - 2)`-acyclic, and let these faces have at most `N` vertices. If `K` is
`(n - 2)`-acyclic, then so is the subcomplex that is induced on any set `B ⊇ A` of vertices. -/
theorem isAcyclicBelow_fullSub {N : ℕ} (hN : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) → σ.card ≤ N)
    (hlk : HasAcyclicLinksOutside R K A n) (hK : IsAcyclicBelow R K n) (hAB : A ⊆ B) :
    IsAcyclicBelow R (fullSub K B) n := by
  induction N generalizing K B with
  | zero =>
    have : fullSub K B = K := SetLike.ext fun σ => by
      refine and_iff_left_of_imp fun hσ v hv => hAB ?_
      by_contra hvA
      have := hN {v} (singleton_mem_of_mem hσ hv) fun w hw => mem_singleton.1 hw ▸ hvA
      simp at this
    rwa [this]
  | succ N ih =>
    intro o j hj
    obtain rfl := Subsingleton.elim ‹DecidableEq ι› o.toDecidableEq
    intro z hz hbz
    -- the vertices outside of `B` are removed one after the other
    have key : ∀ (F : Finset ι) (y : Finset ι →₀ R),
        supp R (augFaces (fullSub K (B ∪ F))) (j + 1) y → bd R y = z →
          ∃ y, supp R (augFaces (fullSub K B)) (j + 1) y ∧ bd R y = z := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        intro y hy hby
        rw [coe_empty, Set.union_empty] at hy
        exact ⟨y, hy, hby⟩
      | insert x F _ ihF =>
        intro y hy hby
        rw [coe_insert, Set.union_insert] at hy
        by_cases hxB : x ∈ B ∪ F
        · rw [Set.insert_eq_of_mem hxB] at hy
          exact ihF y hy hby
        by_cases hxK : {x} ∈ K
        · have hxA : x ∉ A := fun h => hxB (.inl (hAB h))
          have hx := ih (card_le_of_mem_link_singleton hN hxA) (hlk.link hxA)
            (hlk {x} hxK fun v hv => mem_singleton.1 hv ▸ hxA)
            (hAB.trans (Set.subset_union_left (t := (F : Set ι)))) o j hj
          rw [← vertexLink_augFaces_fullSub hxB hxK] at hx
          obtain ⟨y', hy', hby', h⟩ := exists_bd_eq_of_link augFaces_down (x := x) hx
            (fun t ht hxt => hxB (.inl ((mem_augFaces_fullSub.1
              ((supp_iff R).1 hz t ht).1).2 x hxt))) hy hby
          refine ihF y' ((supp_iff R).2 fun t ht => ⟨?_, ((supp_iff R).1 hy' t ht).2⟩) hby'
          rw [← vertexDeletion_augFaces_fullSub hxB]
          exact ⟨((supp_iff R).1 hy' t ht).1, (h t ht).1⟩
        · rw [fullSub_insert_of_notMem hxK] at hy
          exact ihF y hy hby
    obtain ⟨y, hy, hby⟩ := hK o j hj z ((supp_iff R).2 fun t ht =>
      ⟨(mem_augFaces_fullSub.1 ((supp_iff R).1 hz t ht).1).1, ((supp_iff R).1 hz t ht).2⟩) hbz
    obtain ⟨F, hF⟩ := exists_finset_supp hy
    exact key F y ((supp_iff R).2 fun t ht => ⟨mem_augFaces_fullSub.2
      ⟨(hF t ht).1, fun v hv => .inr ((hF t ht).2.2 v hv)⟩, (hF t ht).2.1⟩) hby

/-! ### From an induced subcomplex to the complex -/

/-- **Induced subcomplexes, homology** (A. Björner, *Topological methods*, Handbook of
Combinatorics, 1995, Lemma 11.11, the other implication, with one more degree). Let the links of the
faces of `K` without vertices in `A` be `(n - 2)`-acyclic, and let these faces have at most `N`
vertices. If the subcomplex that is induced on `A` is `(n - 1)`-acyclic, then so is `K`. -/
theorem isAcyclicBelow_of_fullSub {N : ℕ} (hN : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) → σ.card ≤ N)
    (hlk : HasAcyclicLinksOutside R K A n) (hA : IsAcyclicBelow R (fullSub K A) (n + 1)) :
    IsAcyclicBelow R K (n + 1) := by
  intro o j hj
  obtain rfl := Subsingleton.elim ‹DecidableEq ι› o.toDecidableEq
  -- the vertices outside of `A` are added one after the other
  have key : ∀ F : Finset ι, Acyc R (augFaces (fullSub K (A ∪ F))) j := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      rw [coe_empty, Set.union_empty]
      exact hA o j hj
    | insert x F _ ihF =>
      rw [coe_insert, Set.union_insert]
      by_cases hxB : x ∈ A ∪ F
      · rwa [Set.insert_eq_of_mem hxB]
      by_cases hxK : {x} ∈ K
      · rcases j with _ | j
        · refine acyc_zero R (w := x) (mem_augFaces_fullSub.2 ⟨.inr hxK, fun v hv => ?_⟩)
          exact .inl (mem_singleton.1 hv)
        · have hxA : x ∉ A := fun h => hxB (.inl h)
          have hx := isAcyclicBelow_fullSub
            (fun σ hσ h => hN σ (link_le hσ) h) (hlk.link hxA)
            (hlk {x} hxK fun v hv => mem_singleton.1 hv ▸ hxA)
            (Set.subset_union_left (t := (F : Set ι))) o j (by omega)
          refine acyc_of_boundsIn (v := x) (fun s t hts hs => augFaces_down s hs t hts) ?_ ?_
          · rwa [vertexDeletion_augFaces_fullSub hxB]
          · rw [vertexLink_augFaces_fullSub hxB hxK]
            exact Acyc.boundsIn hx _
      · rwa [fullSub_insert_of_notMem hxK]
  intro z hz hbz
  obtain ⟨F, hF⟩ := exists_finset_supp hz
  obtain ⟨y, hy, hby⟩ := key F z ((supp_iff R).2 fun t ht => ⟨mem_augFaces_fullSub.2
    ⟨(hF t ht).1, fun v hv => .inr ((hF t ht).2.2 v hv)⟩, (hF t ht).2.1⟩) hbz
  exact ⟨y, (supp_iff R).2 fun t ht => ⟨(mem_augFaces_fullSub.1
    ((supp_iff R).1 hy t ht).1).1, ((supp_iff R).1 hy t ht).2⟩, hby⟩

/-- **Induced subcomplexes, homology** (A. Björner, *Topological methods*, Handbook of
Combinatorics, 1995, the homology version of Lemma 11.11). Let `A` be a set of vertices of a
simplicial complex `K` such that the faces of `K` without vertices in `A` have at most `N` vertices
and `(n - 2)`-acyclic links. Then the subcomplex that is induced on `A` is `(n - 2)`-acyclic if and
only if `K` is. -/
theorem isAcyclicBelow_fullSub_iff {N : ℕ} (hN : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) → σ.card ≤ N)
    (hlk : HasAcyclicLinksOutside R K A n) :
    IsAcyclicBelow R (fullSub K A) n ↔ IsAcyclicBelow R K n := by
  refine ⟨fun h => ?_, fun h => isAcyclicBelow_fullSub hN hlk h subset_rfl⟩
  rcases n with _ | n
  · exact isAcyclicBelow_zero
  · exact isAcyclicBelow_of_fullSub hN (hlk.mono n.le_succ) h

/-! ### Posets -/

section Poset

variable {P : Type*} [PartialOrder P]

theorem isAcyclicBelow_fullSub_orderComplex_iff {S : Set P} :
    IsAcyclicBelow R (fullSub (orderComplex P).toPreAbstractSimplicialComplex S) n ↔
      IsAcyclicBelow R (orderComplex S).toPreAbstractSimplicialComplex n := by
  classical
  have h := map_orderComplex_eq_fullSub (OrderEmbedding.subtype (· ∈ S))
  rw [show Set.range (OrderEmbedding.subtype (· ∈ S)) = S from Subtype.range_coe] at h
  rw [← h]
  exact isAcyclicBelow_map_iff Subtype.val_injective

variable [DecidableEq P]

/-- If the elements above the largest element of a chain form an `(n - 2)`-acyclic poset, then the
link of the chain in the order complex is `(n - 2)`-acyclic. -/
theorem isAcyclicBelow_link_orderComplex {σ : Finset P} {x : P} (hσ : σ ∈ orderComplex P)
    (hx : x ∈ σ) (hmax : ∀ y ∈ σ, y ≤ x)
    (h : IsAcyclicBelow R (orderComplex (Set.Ioi x)).toPreAbstractSimplicialComplex n) :
    IsAcyclicBelow R (link (orderComplex P).toPreAbstractSimplicialComplex σ) n := by
  have hσ' : σ ∈ augFaces (fullSub (orderComplex P).toPreAbstractSimplicialComplex Set.univ) := by
    rw [fullSub_univ]
    exact .inr hσ
  have h₁ := link_fullSub_orderComplex_eq hσ'
  have h₂ : strictlyComparable Set.univ σ = strictlyComparable (Set.Iio x) σ ∪ Set.Ioi x := by
    ext y
    constructor
    · rintro ⟨-, hy⟩
      rcases hy x hx with h | h
      · exact .inl ⟨h, hy⟩
      · exact .inr h
    · rintro (⟨-, hy⟩ | hy)
      · exact ⟨trivial, hy⟩
      · exact ⟨trivial, fun t ht => .inr ((hmax t ht).trans_lt hy)⟩
  have hlt : ∀ a ∈ strictlyComparable (Set.Iio x) σ, ∀ b ∈ Set.Ioi x, a < b := fun a ha b hb =>
    lt_trans (b := x) ha.1 hb
  rw [fullSub_univ, h₂] at h₁
  rw [h₁, ← map_join_restrict fun s hs t ht hsA htB => ?_, isAcyclicBelow_map_iff
    (sumElim_val_injective (Set.disjoint_left.2 fun a ha hb => (hlt a ha a hb).false))]
  · have := (isAcyclicBelow_zero (R := R)
      (K := (orderComplex P).toPreAbstractSimplicialComplex.restrict
      (strictlyComparable (Set.Iio x) σ))).join (isAcyclicBelow_fullSub_iff_restrict.1
        (isAcyclicBelow_fullSub_orderComplex_iff.2 h))
    rwa [zero_add] at this
  · refine mem_orderComplex_iff'.2 ⟨(mem_orderComplex_iff'.1 hs).1.mono subset_union_left,
      fun p hp q hq => ?_⟩
    rcases mem_union.1 hp with hp | hp <;> rcases mem_union.1 hq with hq | hq
    · exact (mem_orderComplex_iff'.1 hs).2 p hp q hq
    · exact .inl (hlt p (hsA hp) q (htB hq)).le
    · exact .inr (hlt q (hsA hq) p (htB hp)).le
    · exact (mem_orderComplex_iff'.1 ht).2 p hp q hq

variable {A : Set P}

/-- The hypothesis on links for an order complex: it is enough to consider the sets `P_{> x}`. -/
theorem hasAcyclicLinksOutside_orderComplex
    (h : ∀ x ∉ A, IsAcyclicBelow R (orderComplex (Set.Ioi x)).toPreAbstractSimplicialComplex n) :
    HasAcyclicLinksOutside R (orderComplex P).toPreAbstractSimplicialComplex A n := by
  intro σ hσ hA
  obtain ⟨x, hx, hmax⟩ := σ.exists_maximal (mem_orderComplex_iff'.1 hσ).1
  refine isAcyclicBelow_link_orderComplex hσ hx (fun y hy => ?_) (h x (hA x hx))
  exact ((mem_orderComplex_iff'.1 hσ).2 y hy x hx).elim id fun h => hmax hy h

/-- **Subposets, homology** (A. Björner, *Topological methods*, Handbook of Combinatorics, 1995, the
homology version of Lemma 11.12). Let `A` be a subset of a poset `P` such that the chains outside of
`A` have at most `N` elements and `P_{> x}` is `(n - 2)`-acyclic for every `x ∉ A`. Then `A` is
`(n - 2)`-acyclic if and only if `P` is. -/
theorem isAcyclicBelow_orderComplex_iff {N : ℕ}
    (hN : ∀ σ ∈ orderComplex P, (∀ v ∈ σ, v ∉ A) → σ.card ≤ N)
    (h : ∀ x ∉ A, IsAcyclicBelow R (orderComplex (Set.Ioi x)).toPreAbstractSimplicialComplex n) :
    IsAcyclicBelow R (orderComplex A).toPreAbstractSimplicialComplex n ↔
      IsAcyclicBelow R (orderComplex P).toPreAbstractSimplicialComplex n := by
  rw [← isAcyclicBelow_fullSub_orderComplex_iff]
  exact isAcyclicBelow_fullSub_iff hN (hasAcyclicLinksOutside_orderComplex h)

/-- **Subposets, homology**: the implication from `A` to `P` in one more degree. -/
theorem isAcyclicBelow_orderComplex_of_subset {N : ℕ}
    (hN : ∀ σ ∈ orderComplex P, (∀ v ∈ σ, v ∉ A) → σ.card ≤ N)
    (h : ∀ x ∉ A, IsAcyclicBelow R (orderComplex (Set.Ioi x)).toPreAbstractSimplicialComplex n)
    (hA : IsAcyclicBelow R (orderComplex A).toPreAbstractSimplicialComplex (n + 1)) :
    IsAcyclicBelow R (orderComplex P).toPreAbstractSimplicialComplex (n + 1) :=
  isAcyclicBelow_of_fullSub hN (hasAcyclicLinksOutside_orderComplex h)
    (isAcyclicBelow_fullSub_orderComplex_iff.2 hA)

end Poset

end TopComb.InducedSubcomplexes
