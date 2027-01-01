module

public import TopComb.Shelling.InflatedComplexes
public import TopComb.Shelling.TreeComplexes

/-!
# Removing a vertex or an edge from the base of an inflation

Let `Γ` be a pure two-dimensional complex on `M` and `C` a family of pairwise disjoint classes with
`d - 1` elements, `d ≥ 3`. Removing a gluable vertex or edge of `Γ` corresponds to the removal of a
bundle of vertices or edges of the `d`-dimensional inflation of `Γ`.

* `TopComb.isDecomposable_inflationSkeleton_cone`: **the inflation of a cone over a tree is vertex
  decomposable** (Lemma 4.8 of arXiv:2609.32721).
* `TopComb.isGluableFace_vertexBundle`, `TopComb.shedsTo_vertexBundle`: **the vertex bundle**
  (Lemma 4.9 of arXiv:2609.32721).

The edge bundle is in `TopComb.Shelling.InflationDecomposability`.

## References

* S. Oh, *Completing shellings with `d - 2` extra vertices*, arXiv:2609.32721, Section 4.3.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb

/-- The complex `L` is obtained from the pure `d`-dimensional complex `K` by the removal of gluable
faces of dimension at most `k` with vertex decomposable links, one at a time. -/
def ShedsTo {V : Type*} [DecidableEq V] (k d : ℕ) :
    PreAbstractSimplicialComplex V → PreAbstractSimplicialComplex V → Prop :=
  Relation.ReflTransGen fun K L => ∃ F, K.IsPure d ∧ IsGluableFace k d K F ∧
    IsDecomposable 0 (link K F) ∧ L = deletion K F

/-- If a complex can be reduced to a `k`-decomposable complex by the removal of gluable faces of
dimension at most `k` with vertex decomposable links, then it is `k`-decomposable. -/
theorem ShedsTo.isDecomposable {V : Type*} [DecidableEq V] {k d : ℕ}
    {K L : PreAbstractSimplicialComplex V} (h : ShedsTo k d K L) (hL : IsDecomposable k L) :
    IsDecomposable k K := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hL
  | head h _ ih =>
    obtain ⟨F, h1, h2, h3, rfl⟩ := h
    exact .shed h1 h2 ih (h3.mono (Nat.zero_le k))

/-- **A criterion for gluable faces.** The face `F` is gluable if in every facet that contains `F`
every element of `F` can be exchanged for an element outside of the facet. -/
theorem isGluableFace_of_exchange {V : Type*} [DecidableEq V] {k d : ℕ}
    {K : PreAbstractSimplicialComplex V} {F : Finset V} (hK : K.IsPure d) (hF : F ∈ K)
    (hFk : #F ≤ k + 1) (h : ∀ H ∈ K, #H = d + 1 → F ⊆ H → ∀ f ∈ F, ∃ y ∉ H,
      insert y (H.erase f) ∈ K) : IsGluableFace k d K F := by
  refine (isGluableFace_iff hK hF hFk).2 fun f hf H hH hHd hFH => ?_
  obtain ⟨y, hy, h1⟩ := h H hH hHd hFH f hf
  refine ⟨_, h1, ?_, ?_⟩
  · rw [card_insert_of_notMem fun h => hy (mem_of_mem_erase h), card_erase_of_mem (hFH hf), hHd]
    rfl
  · rw [inter_insert_of_notMem hy]
    exact inter_eq_right.2 (erase_subset f H)

variable {M V : Type*} [Fintype M] [DecidableEq M] [DecidableEq V] {C : M → Finset V}
  {Γ Δ : PreAbstractSimplicialComplex M} {F H : Finset V} {a b c l : M} {p q : V} {d t : ℕ}

omit [Fintype M] in
theorem mem_joinVertices_singleton (ha : {a} ∉ Δ) {T : Finset M} :
    T ∈ joinVertices Δ {a} ↔ T.Nonempty ∧ T.erase a ∈ augFaces Δ := by
  rw [mem_joinVertices, sdiff_singleton_eq_erase]
  exact fun T hT => disjoint_singleton_right.2 fun h =>
    ha ((Δ.isRelLowerSet_faces hT).2 (singleton_subset_iff.2 h) (singleton_nonempty a))

omit [Fintype M] in
theorem mem_joinVertices_of_insert (ha : {a} ∉ Δ) {S T : Finset M} (hS : S ∈ Δ)
    (hT : T ⊆ insert a S) (hne : T.Nonempty) : T ∈ joinVertices Δ {a} := by
  refine (mem_joinVertices_singleton ha).2 ⟨hne, augFaces_down _ (.inr hS) _ fun x hx => ?_⟩
  exact (mem_insert.1 (hT (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)

/-! ### Cones over trees -/

omit [Fintype M] in
/-- The number of elements in the classes of two different indices. -/
theorem card_biUnion_pair (hC : Pairwise fun i j => Disjoint (C i) (C j)) {x y : M} (h : x ≠ y) :
    #(({x, y} : Finset M).biUnion C) = #(C x) + #(C y) := by
  rw [biUnion_insert, singleton_biUnion, card_union_of_disjoint (hC h)]

/-- One step of the induction: the element `p` of the class of a leaf is removed. -/
theorem isGluableFace_leaf (hC : Pairwise fun i j => Disjoint (C i) (C j)) (ht : 1 ≤ t)
    (ha : {a} ∉ Δ) {w : M} (hne : l ≠ w) (hw : {l, w} ∈ Δ)
    (hl : ∀ T ∈ Δ, l ∈ T → T ⊆ {l, w}) (hΔ : IsLeafTree (deletion Δ {l}))
    (hCt : ∀ v, {v} ∈ Δ → v ≠ l → #(C v) = t) (hp : p ∈ C l) :
    (inflationSkeleton t C (joinVertices Δ {a})).IsPure t ∧
      IsGluableFace 0 t (inflationSkeleton t C (joinVertices Δ {a})) {p} ∧
      IsDecomposable 0 (link (inflationSkeleton t C (joinVertices Δ {a})) {p}) := by
  have hsingle : ∀ {T : Finset M} {x : M}, T ∈ Δ → x ∈ T → {x} ∈ Δ := fun hT hx =>
    (Δ.isRelLowerSet_faces hT).2 (singleton_subset_iff.2 hx) (singleton_nonempty _)
  have hlΔ : {l} ∈ Δ := hsingle hw (by simp)
  have hwΔ : {w} ∈ Δ := hsingle hw (by simp)
  have hla : l ≠ a := fun h => ha (h ▸ hlΔ)
  have hwa : w ≠ a := fun h => ha (h ▸ hwΔ)
  have hCw : #(C w) = t := hCt w hwΔ hne.symm
  set J := joinVertices Δ {a} with hJ
  have hlJ : {l} ∈ J := mem_joinVertices_of_insert ha hlΔ (subset_insert _ _) (singleton_nonempty l)
  have hpure : (inflationSkeleton t C J).IsPure t := by
    refine isPure_inflationSkeleton hC fun T hT => ?_
    obtain ⟨h1, h2⟩ := (mem_joinVertices_singleton ha).1 hT
    obtain ⟨x, y, hxy, h3, h4, h5⟩ : ∃ x y, x ≠ y ∧ {x, y} ∈ Δ ∧ T.erase a ⊆ {x, y} ∧
        t + 1 ≤ #(C x) + #(C y) := by
      by_cases hlT : l ∈ T
      · have h3 : l ∈ T.erase a := mem_erase.2 ⟨hla, hlT⟩
        refine ⟨l, w, hne, hw, hl _ ((mem_augFaces_of_nonempty ⟨l, h3⟩).1 h2) h3, ?_⟩
        have := card_pos.2 ⟨p, hp⟩
        omega
      · obtain ⟨x, y, h3, h4, h5⟩ := hΔ.exists_edge (T.erase a) (h2.imp id fun h =>
          mem_deletion.2 ⟨h, fun h' => hlT (mem_of_mem_erase (singleton_subset_iff.1 h'))⟩)
        obtain ⟨h6, h7⟩ := mem_deletion.1 h4
        rw [singleton_subset_iff, mem_insert, mem_singleton, not_or] at h7
        refine ⟨x, y, h3, h6, h5, ?_⟩
        rw [hCt x (hsingle h6 (by simp)) (Ne.symm h7.1),
          hCt y (hsingle h6 (by simp)) (Ne.symm h7.2)]
        omega
    refine ⟨insert a {x, y}, mem_joinVertices_of_insert ha h3 Subset.rfl (insert_nonempty _ _),
      subset_insert_iff.2 h4, h5.trans ?_⟩
    rw [← card_biUnion_pair hC hxy]
    exact card_le_card (biUnion_subset_biUnion_of_subset_left _ (subset_insert _ _))
  have hpK : {p} ∈ inflationSkeleton t C J := (singleton_mem_inflationSkeleton hC hp).2 hlJ
  refine ⟨hpure, isGluableFace_of_exchange hpure hpK (by simp) ?_, ?_⟩
  · intro H hH hHt hpH f hf
    rw [mem_singleton] at hf
    subst hf
    rw [singleton_subset_iff] at hpH
    obtain ⟨⟨h1, h2⟩, -⟩ := mem_inflationSkeleton.1 hH
    have h3 : (classSupport C H).erase a ⊆ {l, w} := by
      have h4 : l ∈ (classSupport C H).erase a :=
        mem_erase.2 ⟨hla, mem_classSupport.2 ⟨f, hpH, hp⟩⟩
      exact hl _ ((mem_augFaces_of_nonempty ⟨l, h4⟩).1
        ((mem_joinVertices_singleton ha).1 h2).2) h4
    have hcard : #(H.erase f) = t := by
      rw [card_erase_of_mem hpH, hHt]
      rfl
    have key : ∀ y i, y ∈ C i → y ∉ H → insert i (classSupport C (H.erase f)) ∈ J →
        insert y (H.erase f) ∈ inflationSkeleton t C J := by
      intro y i hy hyH h
      refine mem_inflationSkeleton.2 ⟨⟨insert_subset (mem_classUnion.2 ⟨i, hy⟩)
        ((erase_subset _ _).trans h1), by rwa [classSupport_insert hC hy]⟩, ?_⟩
      rw [card_insert_of_notMem fun h => hyH (mem_of_mem_erase h), hcard]
    by_cases h4 : C w ⊆ H
    · -- the facet consists of `p` and the class of `w`
      have h5 : H.erase f = C w := (eq_of_subset_of_card_le (subset_erase.2 ⟨h4, fun h =>
        hne (class_unique hC hp h)⟩) (by rw [hcard, hCw])).symm
      obtain ⟨v, hvw, hvl, hv⟩ := hΔ.exists_neighbor_deletion hne hw
      obtain ⟨y, hy⟩ : (C v).Nonempty := card_pos.1 (by
        rw [hCt v (hsingle hv (by simp)) hvl]
        omega)
      have hyH : y ∉ H := fun h => by
        by_cases hyf : y = f
        · exact hvl (class_unique hC hy (hyf ▸ hp))
        · exact hvw (class_unique hC hy (h5 ▸ mem_erase.2 ⟨hyf, h⟩))
      refine ⟨y, hyH, key y v hy hyH ?_⟩
      refine mem_joinVertices_of_insert ha hv ?_ (insert_nonempty _ _)
      refine insert_subset (by simp) (fun i hi => ?_)
      rw [h5] at hi
      obtain ⟨x, hx, hxi⟩ := mem_classSupport.1 hi
      simp [class_unique hC hxi hx]
    · obtain ⟨y, hy, hyH⟩ := not_subset.1 h4
      refine ⟨y, hyH, key y w hy hyH ?_⟩
      refine mem_joinVertices_of_insert ha hw (insert_subset (by simp) ?_) (insert_nonempty _ _)
      exact (classSupport_mono (erase_subset _ _)).trans (subset_insert_iff.2 h3)
  · have hjoin : joinVertices (link J {l}) {l} = simplex {w, a, l} := by
      refine SetLike.ext fun T => ?_
      rw [mem_joinVertices fun T hT => (mem_link_nonempty.1 hT).2.1, mem_simplex]
      refine and_congr_right fun hT => ?_
      have h1 : T \ {l} ∪ {l} = insert l T := by
        rw [sdiff_union_self_eq_union, union_comm]
        rfl
      have h2 : T \ {l} ∈ augFaces (link J {l}) ↔ insert l T ∈ J := by
        rcases (T \ {l}).eq_empty_or_nonempty with h | h
        · rw [h, empty_union] at h1
          rw [h, ← h1]
          exact iff_of_true empty_mem_augFaces hlJ
        · rw [mem_augFaces_of_nonempty h, mem_link_nonempty, h1, and_iff_right h,
            and_iff_right sdiff_disjoint]
      rw [h2, mem_joinVertices_singleton ha, and_iff_right (insert_nonempty _ _)]
      have h3 : l ∈ (insert l T).erase a := mem_erase.2 ⟨hla, mem_insert_self _ _⟩
      rw [mem_augFaces_of_nonempty ⟨l, h3⟩]
      constructor
      · intro h4 x hx
        by_cases hxa : x = a
        · simp [hxa]
        have h5 := hl _ h4 h3 (mem_erase.2 ⟨hxa, mem_insert_of_mem hx⟩)
        simp only [mem_insert, mem_singleton] at h5 ⊢
        tauto
      · intro h4
        refine (Δ.isRelLowerSet_faces hw).2 (fun x hx => ?_) ⟨l, h3⟩
        obtain ⟨hxa, hx⟩ := mem_erase.1 hx
        rcases mem_insert.1 hx with rfl | hx
        · simp
        · have h5 := h4 hx
          simp only [mem_insert, mem_singleton] at h5 ⊢
          tauto
    rw [link_inflationSkeleton hC ht hp hpK, hjoin,
      inflationSkeleton_simplex (pairwise_eraseClass hC p)]
    exact IsDecomposable.skeleton (.simplex _) _

omit [Fintype M] in
theorem mem_joinVertices_mono {Δ' : PreAbstractSimplicialComplex M} (h : Δ' ≤ Δ) {A T : Finset M}
    (hT : T ∈ joinVertices Δ' A) : T ∈ joinVertices Δ A := by
  obtain ⟨h1, S, h2, h3⟩ := hT
  exact ⟨h1, S, h2.imp id fun h' => h h', h3⟩

/-- **The inflation of a cone over a tree** (Lemma 4.8 of arXiv:2609.32721). Let `Δ` be a tree with
at least one edge and `a` an element that is not a vertex of `Δ`. If the class of every vertex of
`Δ` has `t ≥ 1` elements and the class of `a` is arbitrary, then the `t`-dimensional inflation of
the join of `Δ` with `a` is vertex decomposable. The statement of the paper is the case
`t = d - 1`. -/
theorem isDecomposable_inflationSkeleton_cone (hΔ : IsLeafTree Δ) (ha : {a} ∉ Δ)
    (hC : Pairwise fun i j => Disjoint (C i) (C j)) (ht : 1 ≤ t)
    (hCt : ∀ v, {v} ∈ Δ → #(C v) = t) :
    IsDecomposable 0 (inflationSkeleton t C (joinVertices Δ {a})) := by
  induction hΔ generalizing C with
  | @edge u w h =>
    have h1 : joinVertices (simplex {u, w}) {a} = simplex (insert a {u, w}) := by
      refine SetLike.ext fun T => ?_
      rw [mem_joinVertices_singleton ha, mem_simplex, subset_insert_iff]
      refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
      · rintro (h | h)
        exacts [h ▸ empty_subset _, (mem_simplex.1 h).2]
      · exact (T.erase a).eq_empty_or_nonempty.imp id fun h' => mem_simplex.2 ⟨h', h⟩
    rw [h1, inflationSkeleton_simplex hC]
    exact IsDecomposable.skeleton (.simplex _) _
  | @leaf Δ l w hne hw hl h ih =>
    have ha' : {a} ∉ deletion Δ {l} := fun h' => ha (mem_deletion.1 h').1
    have hCt' : ∀ v, {v} ∈ Δ → v ≠ l → #(C v) = t := fun v hv _ => hCt v hv
    clear hCt
    -- the elements of the class of `l` are removed one at a time
    obtain ⟨n, hn⟩ : ∃ n, #(C l) = n := ⟨_, rfl⟩
    induction n generalizing C with
    | zero =>
      have h1 : inflationSkeleton t C (joinVertices Δ {a}) =
          inflationSkeleton t C (joinVertices (deletion Δ {l}) {a}) := by
        refine SetLike.ext fun F => ?_
        rw [mem_inflationSkeleton, mem_inflationSkeleton]
        refine and_congr_left fun _ => and_congr_right fun _ => ⟨fun h2 => ?_,
          mem_joinVertices_mono fun T hT => (mem_deletion.1 hT).1⟩
        obtain ⟨h3, h4⟩ := (mem_joinVertices_singleton ha).1 h2
        refine (mem_joinVertices_singleton ha').2 ⟨h3, h4.imp id fun h5 =>
          mem_deletion.2 ⟨h5, fun h6 => ?_⟩⟩
        obtain ⟨x, -, hx⟩ :=
          mem_classSupport.1 (mem_of_mem_erase (singleton_subset_iff.1 h6))
        rw [card_eq_zero.1 hn] at hx
        simp at hx
      rw [h1]
      refine ih ha' hC fun v hv => ?_
      obtain ⟨h2, h3⟩ := mem_deletion.1 hv
      exact hCt' v h2 fun h => h3 (by rw [h])
    | succ n ihn =>
      obtain ⟨p, hp⟩ := card_pos.1 (by omega : 0 < #(C l))
      obtain ⟨h1, h2, h3⟩ := isGluableFace_leaf hC ht ha hne hw hl h hCt' hp
      refine .shed h1 h2 ?_ h3
      rw [deletion_inflationSkeleton]
      refine ihn (pairwise_eraseClass hC p) (fun v hv hvl => ?_) ?_
      · rw [eraseClass_of_ne hC hp hvl]
        exact hCt' v hv hvl
      · rw [eraseClass, card_erase_of_mem hp, hn]
        rfl

/-! ### The vertex bundle -/

/-- **The vertex bundle** (Lemma 4.9 of arXiv:2609.32721). Let `Γ` be a pure two-dimensional complex
and `a` a vertex whose link is a tree. Let `C` be a family of classes such that the classes of all
vertices different from `a` have `d - 1` elements, `d ≥ 3`. Then every element `p` of the class of
`a` is a gluable vertex of the `d`-dimensional inflation of `Γ` with vertex decomposable link, and
its deletion is the inflation with respect to the family without `p`. -/
theorem isGluableFace_vertexBundle (hC : Pairwise fun i j => Disjoint (C i) (C j)) (hd : 3 ≤ d)
    (hΓ : Γ.IsPure 2) (ha : {a} ∈ Γ) (htree : IsTreeComplex (link Γ {a}))
    (hCd : ∀ i, {i} ∈ Γ → i ≠ a → #(C i) = d - 1) (hp : p ∈ C a) :
    (inflationSkeleton d C Γ).IsPure d ∧ IsGluableFace 0 d (inflationSkeleton d C Γ) {p} ∧
      IsDecomposable 0 (link (inflationSkeleton d C Γ) {p}) ∧
      deletion (inflationSkeleton d C Γ) {p} = inflationSkeleton d (eraseClass C p) Γ := by
  -- the classes of two vertices of a triangle that are different from `a`
  have hcard : ∀ σ ∈ Γ, #σ = 3 → d + 1 ≤ #((σ.erase a).biUnion C) := by
    intro σ hσ hσ3
    rw [card_biUnion fun i _ j _ hij => hC hij, sum_congr rfl fun i hi =>
      hCd i ((Γ.isRelLowerSet_faces hσ).2 (singleton_subset_iff.2 (mem_of_mem_erase hi))
        (singleton_nonempty i)) (ne_of_mem_erase hi), sum_const, smul_eq_mul]
    have h1 := pred_card_le_card_erase (a := a) (s := σ)
    have h2 : 2 * (d - 1) ≤ #(σ.erase a) * (d - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hpure : (inflationSkeleton d C Γ).IsPure d := by
    refine isPure_inflationSkeleton hC fun T hT => ?_
    obtain ⟨σ, h1, h2, h3⟩ := hΓ.exists_coface hT
    exact ⟨σ, h1, h2, (hcard σ h1 h3).trans
      (card_le_card (biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)))⟩
  have hpK : {p} ∈ inflationSkeleton d C Γ := (singleton_mem_inflationSkeleton hC hp).2 ha
  refine ⟨hpure, isGluableFace_of_exchange hpure hpK (by simp) ?_, ?_, deletion_inflationSkeleton⟩
  · intro H hH hHd hpH f hf
    rw [mem_singleton] at hf
    subst hf
    rw [singleton_subset_iff] at hpH
    obtain ⟨⟨h1, h2⟩, -⟩ := mem_inflationSkeleton.1 hH
    obtain ⟨σ, h3, h4, h5⟩ := hΓ.exists_coface h2
    have h6 : #(H.erase f) < #((σ.erase a).biUnion C) := by
      have := hcard σ h3 h5
      rw [card_erase_of_mem hpH, hHd]
      omega
    obtain ⟨y, hy, hyH⟩ := exists_mem_notMem_of_card_lt_card h6
    obtain ⟨i, hi, hyi⟩ := mem_biUnion.1 hy
    have hyf : y ≠ f := by
      rintro rfl
      exact ne_of_mem_erase hi (class_unique hC hyi hp)
    refine ⟨y, fun h => hyH (mem_erase.2 ⟨hyf, h⟩), mem_inflationSkeleton.2 ⟨⟨insert_subset
      (mem_classUnion.2 ⟨i, hyi⟩) ((erase_subset _ _).trans h1), ?_⟩, ?_⟩⟩
    · rw [classSupport_insert hC hyi]
      exact (Γ.isRelLowerSet_faces h3).2 (insert_subset (mem_of_mem_erase hi)
        ((classSupport_mono (erase_subset _ _)).trans h4)) (insert_nonempty _ _)
    · refine (card_insert_le _ _).trans ?_
      rw [card_erase_of_mem hpH, hHd]
      rfl
  · have hlink : (link Γ {a}).IsPure 1 := hΓ.link (σ := {a})
    have hleaf : IsLeafTree (link Γ {a}) :=
      htree.isLeafTree_of_isPure hlink Subtype.finite
    have ha' : {a} ∉ link Γ {a} := fun h => by simpa using (mem_link_nonempty.1 h).2.1
    rw [link_inflationSkeleton hC (by omega) hp hpK]
    refine isDecomposable_inflationSkeleton_cone hleaf ha' (pairwise_eraseClass hC p) (by omega)
      fun v hv => ?_
    obtain ⟨-, h1, h2⟩ := mem_link_nonempty.1 hv
    have hva : v ≠ a := by simpa using h1
    rw [eraseClass_of_ne hC hp hva]
    exact hCd v ((Γ.isRelLowerSet_faces h2).2 subset_union_left (singleton_nonempty v)) hva

omit [DecidableEq M] in
/-- If the class of `a` is empty, then the inflation does not depend on the faces that contain
`a`. -/
theorem inflationSkeleton_of_class_eq_empty (h : C a = ∅) :
    inflationSkeleton d C Γ = inflationSkeleton d C (deletion Γ {a}) := by
  refine SetLike.ext fun F => ?_
  rw [mem_inflationSkeleton, mem_inflationSkeleton, mem_deletion]
  refine and_congr_left fun _ => and_congr_right fun _ => (and_iff_left fun h1 => ?_).symm
  obtain ⟨x, -, hx⟩ := mem_classSupport.1 (singleton_subset_iff.1 h1)
  simp [h] at hx

/-- **The vertex bundle** (Lemma 4.9 of arXiv:2609.32721). Under the hypotheses of
`TopComb.isGluableFace_vertexBundle` the removal of the elements of the class of `a`, one at a time
and in any order, leads from the inflation of `Γ` to the inflation of the deletion of `a` through
gluable vertices with vertex decomposable links. -/
theorem shedsTo_vertexBundle (hC : Pairwise fun i j => Disjoint (C i) (C j)) (hd : 3 ≤ d)
    (hΓ : Γ.IsPure 2) (ha : {a} ∈ Γ) (htree : IsTreeComplex (link Γ {a}))
    (hCd : ∀ i, {i} ∈ Γ → i ≠ a → #(C i) = d - 1) :
    ShedsTo 0 d (inflationSkeleton d C Γ) (inflationSkeleton d C (deletion Γ {a})) := by
  obtain ⟨n, hn⟩ : ∃ n, #(C a) = n := ⟨_, rfl⟩
  induction n generalizing C with
  | zero =>
    rw [inflationSkeleton_of_class_eq_empty (card_eq_zero.1 hn)]
    exact .refl
  | succ n ih =>
    obtain ⟨p, hp⟩ := card_pos.1 (by omega : 0 < #(C a))
    obtain ⟨h1, h2, h3, h4⟩ := isGluableFace_vertexBundle hC hd hΓ ha htree hCd hp
    have h5 := ih (pairwise_eraseClass hC p) (fun i hi hia => by
      rw [eraseClass_of_ne hC hp hia]
      exact hCd i hi hia) (by
        rw [eraseClass, card_erase_of_mem hp, hn]
        rfl)
    have h6 : inflationSkeleton d (eraseClass C p) (deletion Γ {a}) =
        inflationSkeleton d C (deletion Γ {a}) := by
      rw [← deletion_inflationSkeleton]
      refine SetLike.ext fun F => ?_
      rw [mem_deletion, and_iff_left_iff_imp, mem_inflationSkeleton, mem_deletion]
      intro h h'
      exact h.1.2.2 (singleton_subset_iff.2
        (mem_classSupport.2 ⟨p, singleton_subset_iff.1 h', hp⟩))
    rw [h6] at h5
    exact .head ⟨{p}, h1, h2, h3, h4.symm⟩ h5

end TopComb
