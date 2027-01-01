module

public import TopComb.Shelling.InflationBundles

/-!
# Decomposable inflations

* `TopComb.IsSimplyDecomposable`: simply 1-decomposable complexes of dimension two (Definition 4.5
  of arXiv:2609.32721).
* `TopComb.withoutPairs K P`: the faces of `K` that contain no edge of the family `P`.
* `TopComb.isGluableFace_edgeBundle`, `TopComb.shedsTo_edgeBundle`: **the edge bundle** (Lemma 4.10
  of arXiv:2609.32721).
* `TopComb.IsSimplyDecomposable.isDecomposable_inflationSkeleton`: **if `Γ` is simply
  1-decomposable, then its `d`-dimensional inflation with classes of `d - 1` elements is
  1-decomposable for every `d ≥ 3`** (Proposition 4.11 of arXiv:2609.32721).

## References

* S. Oh, *Completing shellings with `d - 2` extra vertices*, arXiv:2609.32721, Section 4.3.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb

/-- **Simply 1-decomposable complexes** (Definition 4.5 of arXiv:2609.32721). A pure two-dimensional
complex `Γ` is simply 1-decomposable if it is a simplex, or if it has a shedding face `F` such that
the deletion of `F` is simply 1-decomposable and `F` is an edge that is contained in exactly one
facet or a vertex whose link is a tree. -/
inductive IsSimplyDecomposable {M : Type*} [DecidableEq M] : PreAbstractSimplicialComplex M → Prop
  /-- A triangle. -/
  | simplex {s : Finset M} (hs : #s = 3) : IsSimplyDecomposable (simplex s)
  /-- The shedding face is an edge that is contained in exactly one facet. -/
  | edge {Γ : PreAbstractSimplicialComplex M} (hΓ : Γ.IsPure 2) {a b : M} (hab : a ≠ b)
      (hF : IsSheddingFace 1 2 Γ {a, b}) (hu : ∃! H, H ∈ Γ ∧ #H = 3 ∧ {a, b} ⊆ H)
      (h : IsSimplyDecomposable (deletion Γ {a, b})) : IsSimplyDecomposable Γ
  /-- The shedding face is a vertex whose link is a tree. -/
  | vertex {Γ : PreAbstractSimplicialComplex M} (hΓ : Γ.IsPure 2) {a : M}
      (hF : IsSheddingFace 1 2 Γ {a}) (htree : IsTreeComplex (link Γ {a}))
      (h : IsSimplyDecomposable (deletion Γ {a})) : IsSimplyDecomposable Γ

/-- Simply 1-decomposable complexes are 1-decomposable. -/
theorem IsSimplyDecomposable.isDecomposable {M : Type*} [DecidableEq M]
    {Γ : PreAbstractSimplicialComplex M} (h : IsSimplyDecomposable Γ) : IsDecomposable 1 Γ := by
  cases h with
  | simplex hs => exact .simplex _
  | edge hΓ hab hF hu h => exact .shed hΓ hF.1 hF.2.1 hF.2.2
  | vertex hΓ hF htree h => exact .shed hΓ hF.1 hF.2.1 hF.2.2

/-- The faces of `K` that do not contain both members of a pair in `P`. -/
def withoutPairs {V : Type*} (K : PreAbstractSimplicialComplex V) (P : Finset (V × V)) :
    PreAbstractSimplicialComplex V where
  faces := {T | T ∈ K ∧ ∀ e ∈ P, e.1 ∈ T → e.2 ∉ T}
  isRelLowerSet_faces := fun _ hT => ⟨(K.isRelLowerSet_faces hT.1).1, fun _ hS hne =>
    ⟨(K.isRelLowerSet_faces hT.1).2 hS hne, fun e he h1 h2 => hT.2 e he (hS h1) (hS h2)⟩⟩

theorem mem_withoutPairs {V : Type*} {K : PreAbstractSimplicialComplex V} {P : Finset (V × V)}
    {T : Finset V} : T ∈ withoutPairs K P ↔ T ∈ K ∧ ∀ e ∈ P, e.1 ∈ T → e.2 ∉ T := Iff.rfl

variable {M V : Type*} [Fintype M] [DecidableEq M] [DecidableEq V] {C : M → Finset V}
  {Γ : PreAbstractSimplicialComplex M} {H R : Finset V} {P : Finset (V × V)} {a b c i j : M}
  {f g p q : V} {d : ℕ}

omit [Fintype M] [DecidableEq M] in
theorem deletion_withoutPairs {K : PreAbstractSimplicialComplex V} :
    deletion (withoutPairs K P) {p, q} = withoutPairs K (insert (p, q) P) := by
  refine SetLike.ext fun T => ?_
  rw [mem_deletion, mem_withoutPairs, mem_withoutPairs, forall_mem_insert, insert_subset_iff,
    singleton_subset_iff]
  tauto

/-- One of the two elements of an edge of the bundle can be exchanged. -/
theorem exists_exchange_edgeBundle (hC : Pairwise fun i j => Disjoint (C i) (C j)) (hd : 3 ≤ d)
    (hcΓ : {i, j, c} ∈ Γ) (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c)
    (hu : ∀ T ∈ Γ, i ∈ T → j ∈ T → T ⊆ {i, j, c}) (hCj : #(C j) = d - 1) (hCc : #(C c) = d - 1)
    (hP : ∀ e ∈ P, e.1 ∈ C i ∧ e.2 ∈ C j ∨ e.1 ∈ C j ∧ e.2 ∈ C i) (hf : f ∈ C i) (hg : g ∈ C j)
    (hH : H ∈ withoutPairs (inflationSkeleton d C Γ) P) (hHd : #H = d + 1) (hfH : f ∈ H)
    (hgH : g ∈ H) : ∃ y ∉ H, insert y (H.erase f) ∈ withoutPairs (inflationSkeleton d C Γ) P := by
  obtain ⟨hHK, hHP⟩ := hH
  obtain ⟨⟨h1, h2⟩, -⟩ := mem_inflationSkeleton.1 hHK
  have hsupp : classSupport C H ⊆ {i, j, c} :=
    hu _ h2 (mem_classSupport.2 ⟨f, hfH, hf⟩) (mem_classSupport.2 ⟨g, hgH, hg⟩)
  have hfg : f ≠ g := fun h => hij (class_unique hC hf (h ▸ hg))
  have key : ∀ y l, y ∈ C l → l ∈ ({i, j, c} : Finset M) → y ∉ H →
      insert y (H.erase f) ∈ inflationSkeleton d C Γ := by
    intro y l hy hl hyH
    refine mem_inflationSkeleton.2 ⟨⟨insert_subset (mem_classUnion.2 ⟨l, hy⟩)
      ((erase_subset _ _).trans h1), ?_⟩, ?_⟩
    · rw [classSupport_insert hC hy]
      exact (Γ.isRelLowerSet_faces hcΓ).2 (insert_subset hl
        ((classSupport_mono (erase_subset _ _)).trans hsupp)) (insert_nonempty _ _)
    · refine (card_insert_le _ _).trans ?_
      rw [card_erase_of_mem hfH, hHd]
      rfl
  by_cases h3 : C c ⊆ H
  · -- the facet consists of `f`, `g` and the class of `c`
    have h4 : H = insert f (insert g (C c)) := by
      refine (eq_of_subset_of_card_le (insert_subset hfH (insert_subset hgH h3)) ?_).symm
      rw [card_insert_of_notMem, card_insert_of_notMem, hCc]
      · omega
      · exact fun h => hjc (class_unique hC hg h)
      · intro h
        rcases mem_insert.1 h with h | h
        exacts [hfg h, hic (class_unique hC hf h)]
    obtain ⟨y, hy, hyg⟩ := exists_mem_ne (by omega : 1 < #(C j)) g
    have hyH : y ∉ H := by
      rw [h4, mem_insert, mem_insert]
      rintro (h | h | h)
      exacts [hij (class_unique hC hf (h ▸ hy)), hyg h, hjc (class_unique hC hy h)]
    refine ⟨y, hyH, key y j hy (by simp) hyH, ?_⟩
    -- there are no elements of the class of `i`
    have h5 : ∀ x ∈ insert y (H.erase f), x ∉ C i := by
      intro x hx hxi
      rcases mem_insert.1 hx with rfl | hx
      · exact hij (class_unique hC hxi hy)
      obtain ⟨hxf, hx⟩ := mem_erase.1 hx
      rw [h4, mem_insert, mem_insert] at hx
      rcases hx with h | rfl | h
      exacts [hxf h, hij (class_unique hC hxi hg), hic (class_unique hC hxi h)]
    intro e he h6 h7
    rcases hP e he with h | h
    exacts [h5 _ h6 h.1, h5 _ h7 h.2]
  · obtain ⟨y, hy, hyH⟩ := not_subset.1 h3
    refine ⟨y, hyH, key y c hy (by simp) hyH, fun e he h6 h7 => ?_⟩
    have h8 : ∀ x ∈ insert y (H.erase f), x ∈ C i ∨ x ∈ C j → x ∈ H := by
      intro x hx hxij
      rcases mem_insert.1 hx with rfl | hx
      · rcases hxij with h | h
        exacts [absurd (class_unique hC h hy) hic, absurd (class_unique hC h hy) hjc]
      · exact mem_of_mem_erase hx
    refine hHP e he (h8 _ h6 ?_) (h8 _ h7 ?_)
    · exact (hP e he).imp And.left And.left
    · exact ((hP e he).imp And.right And.right).symm

/-- The link of an edge of the bundle is a coned complex. -/
theorem isConed_link_edgeBundle (hC : Pairwise fun i j => Disjoint (C i) (C j)) (hd : 3 ≤ d)
    (hcΓ : {a, b, c} ∈ Γ) (hac : a ≠ c) (hbc : b ≠ c)
    (hu : ∀ T ∈ Γ, a ∈ T → b ∈ T → T ⊆ {a, b, c}) (hP : P ⊆ C a ×ˢ C b) (hp : p ∈ C a)
    (hq : q ∈ C b) (hpq : p ≠ q) (hmem : {p, q} ∈ withoutPairs (inflationSkeleton d C Γ) P) :
    IsConed (d - 2) (link (withoutPairs (inflationSkeleton d C Γ) P) {p, q}) (C c) := by
  set K := withoutPairs (inflationSkeleton d C Γ) P with hK
  set L := link K {p, q} with hL
  refine SetLike.ext fun R => ?_
  rw [mem_coning disjoint_of_mem_baseComplex]
  constructor
  · intro hR
    obtain ⟨h1, h2, h3⟩ := mem_link_nonempty.1 hR
    refine ⟨⟨h1, (R \ C c).eq_empty_or_nonempty.imp id fun h4 =>
      ⟨(L.isRelLowerSet_faces hR).2 sdiff_subset h4, sdiff_disjoint⟩⟩, ?_⟩
    have h5 := (mem_inflationSkeleton.1 h3.1).2
    rw [card_union_of_disjoint h2, card_pair hpq] at h5
    omega
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hS : R \ C c ∪ {p, q} ∈ K ∧ Disjoint (R \ C c) {p, q} := by
      rcases h2 with h2 | h2
      · rw [h2, empty_union]
        exact ⟨hmem, disjoint_empty_left _⟩
      · obtain ⟨-, h4, h5⟩ := mem_link_nonempty.1 h2.1
        exact ⟨h5, h4⟩
    obtain ⟨⟨hSK, hSP⟩, hSd⟩ := hS
    obtain ⟨⟨h4, h5⟩, -⟩ := mem_inflationSkeleton.1 hSK
    have hsupp := hu _ h5 (mem_classSupport.2 ⟨p, by simp, hp⟩)
      (mem_classSupport.2 ⟨q, by simp, hq⟩)
    have hsub : ∀ x ∈ R ∪ {p, q}, x ∈ R \ C c ∪ {p, q} ∨ x ∈ C c := fun x hx => by
      by_cases hxc : x ∈ C c
      · exact .inr hxc
      · refine .inl ((mem_union.1 hx).elim (fun h => ?_) fun h => mem_union_right _ h)
        exact mem_union_left _ (mem_sdiff.2 ⟨h, hxc⟩)
    refine mem_link_nonempty.2 ⟨h1, disjoint_left.2 fun x hx hx' => ?_,
      mem_inflationSkeleton.2 ⟨⟨fun x hx => ?_, ?_⟩, ?_⟩, fun e he h6 h7 => ?_⟩
    · refine disjoint_left.1 hSd (mem_sdiff.2 ⟨hx, fun hxc => ?_⟩) hx'
      rcases mem_insert.1 hx' with rfl | hx'
      · exact hac (class_unique hC hp hxc)
      · exact hbc (class_unique hC hq (mem_singleton.1 hx' ▸ hxc))
    · exact (hsub x hx).elim (fun h => h4 h) fun h => mem_classUnion.2 ⟨c, h⟩
    · refine (Γ.isRelLowerSet_faces hcΓ).2 (fun i hi => ?_)
        ⟨a, mem_classSupport.2 ⟨p, by simp, hp⟩⟩
      obtain ⟨x, hx, hxi⟩ := mem_classSupport.1 hi
      rcases hsub x hx with h | h
      · exact hsupp (mem_classSupport.2 ⟨x, h, hxi⟩)
      · simp [class_unique hC hxi h]
    · refine (card_union_le _ _).trans ?_
      rw [card_pair hpq]
      omega
    · obtain ⟨h8, h9⟩ := mem_product.1 (hP he)
      refine hSP e he ((hsub _ h6).resolve_right fun h => hac (class_unique hC h8 h))
        ((hsub _ h7).resolve_right fun h => hbc (class_unique hC h9 h))

/-- **The edge bundle** (Lemma 4.10 of arXiv:2609.32721). Let `Γ` be a pure two-dimensional complex
and `{a, b}` an edge that is contained in exactly one facet. Let `C` be a family of classes such
that the class of every vertex has `d - 1` elements, `d ≥ 3`, and let `P` be a set of pairs `(p, q)`
with `p` in the class of `a` and `q` in the class of `b`. Let `Δ_P` be the complex of the faces of
the `d`-dimensional inflation of `Γ` that contain no edge of `P`. Then `Δ_P` is pure, every other
edge `{p, q}` of this kind is a gluable face of `Δ_P` with vertex decomposable link, and its
deletion is `Δ_{P ∪ {(p, q)}}`. -/
theorem isGluableFace_edgeBundle (hC : Pairwise fun i j => Disjoint (C i) (C j)) (hd : 3 ≤ d)
    (hΓ : Γ.IsPure 2) (hab : a ≠ b) (hu : ∃! H, H ∈ Γ ∧ #H = 3 ∧ {a, b} ⊆ H)
    (hCd : ∀ i, {i} ∈ Γ → #(C i) = d - 1) (hP : P ⊆ C a ×ˢ C b) :
    (withoutPairs (inflationSkeleton d C Γ) P).IsPure d ∧
      ∀ p ∈ C a, ∀ q ∈ C b, (p, q) ∉ P →
        IsGluableFace 1 d (withoutPairs (inflationSkeleton d C Γ) P) {p, q} ∧
        IsDecomposable 0 (link (withoutPairs (inflationSkeleton d C Γ) P) {p, q}) ∧
        deletion (withoutPairs (inflationSkeleton d C Γ) P) {p, q} =
          withoutPairs (inflationSkeleton d C Γ) (insert (p, q) P) := by
  -- the facet that contains the edge
  obtain ⟨c, hac, hbc, hcΓ, hu'⟩ : ∃ c, a ≠ c ∧ b ≠ c ∧ {a, b, c} ∈ Γ ∧
      ∀ T ∈ Γ, a ∈ T → b ∈ T → T ⊆ {a, b, c} := by
    obtain ⟨H, ⟨h1, h2, h3⟩, h4⟩ := hu
    obtain ⟨c, hc⟩ : ∃ c, H \ {a, b} = {c} := card_eq_one.1 (by
      rw [card_sdiff_of_subset h3, h2, card_pair hab])
    have h5 : H = {a, b, c} := by
      rw [← sdiff_union_of_subset h3, hc, union_comm]
      ext x
      simp
    have h6 : c ∉ ({a, b} : Finset M) := (mem_sdiff.1 (hc.ge (mem_singleton_self c))).2
    simp only [mem_insert, mem_singleton, not_or] at h6
    refine ⟨c, Ne.symm h6.1, Ne.symm h6.2, h5 ▸ h1, fun T hT haT hbT => ?_⟩
    obtain ⟨σ, h7, h8, h9⟩ := hΓ.exists_coface hT
    rw [← h5, ← h4 σ ⟨h7, h9, (insert_subset haT (singleton_subset_iff.2 hbT)).trans h8⟩]
    exact h8
  have hvert : ∀ i ∈ ({a, b, c} : Finset M), #(C i) = d - 1 := fun i hi =>
    hCd i ((Γ.isRelLowerSet_faces hcΓ).2 (singleton_subset_iff.2 hi) (singleton_nonempty i))
  have hCa := hvert a (by simp)
  have hCb := hvert b (by simp)
  have hCc := hvert c (by simp)
  have habΓ : {a, b} ∈ Γ := (Γ.isRelLowerSet_faces hcΓ).2
    (by intro x; simp only [mem_insert, mem_singleton]; tauto) (insert_nonempty _ _)
  have hpermΓ : ({b, a, c} : Finset M) = {a, b, c} := insert_comm b a {c}
  -- the statement for a set of pairs such that the complex is pure
  have key : ∀ P ⊆ C a ×ˢ C b, (withoutPairs (inflationSkeleton d C Γ) P).IsPure d →
      ∀ p ∈ C a, ∀ q ∈ C b, (p, q) ∉ P →
        IsGluableFace 1 d (withoutPairs (inflationSkeleton d C Γ) P) {p, q} ∧
        IsDecomposable 0 (link (withoutPairs (inflationSkeleton d C Γ) P) {p, q}) := by
    intro P hP hpure p hp q hq hpqP
    have hpq : p ≠ q := fun h => hab (class_unique hC hp (h ▸ hq))
    have hmem : {p, q} ∈ withoutPairs (inflationSkeleton d C Γ) P := by
      refine ⟨mem_inflationSkeleton.2 ⟨⟨insert_subset (mem_classUnion.2 ⟨a, hp⟩)
        (singleton_subset_iff.2 (mem_classUnion.2 ⟨b, hq⟩)), ?_⟩, ?_⟩, fun e he h1 h2 => ?_⟩
      · rw [classSupport_insert hC hp, ← insert_empty_eq, classSupport_insert hC hq,
          classSupport_empty]
        exact habΓ
      · exact card_le_two.trans (by omega)
      · obtain ⟨h3, h4⟩ := mem_product.1 (hP he)
        have h5 : e.1 = p := (mem_insert.1 h1).resolve_right fun h =>
          hab (class_unique hC h3 (mem_singleton.1 h ▸ hq))
        have h6 : e.2 = q := mem_singleton.1 ((mem_insert.1 h2).resolve_left fun h =>
          hab (class_unique hC hp (h ▸ h4)))
        exact hpqP (h5 ▸ h6 ▸ he)
    refine ⟨isGluableFace_of_exchange hpure hmem card_le_two fun H hH hHd hpqH f hf => ?_, ?_⟩
    · have hpH : p ∈ H := hpqH (by simp)
      have hqH : q ∈ H := hpqH (by simp)
      rcases mem_insert.1 hf with rfl | hf
      · exact exists_exchange_edgeBundle hC hd hcΓ hab hac hbc hu' hCb hCc
          (fun e he => .inl (mem_product.1 (hP he))) hp hq hH hHd hpH hqH
      · rw [mem_singleton] at hf
        subst hf
        exact exists_exchange_edgeBundle hC hd (hpermΓ ▸ hcΓ) hab.symm hbc hac
          (fun T hT hb ha => hpermΓ ▸ hu' T hT ha hb) hCa hCc
          (fun e he => .inr (mem_product.1 (hP he))) hq hp hH hHd hqH hpH
    · have hcon := isConed_link_edgeBundle hC hd hcΓ hac hbc hu' hP hp hq hpq hmem
      set K := withoutPairs (inflationSkeleton d C Γ) P with hK
      have hlink : (link K {p, q}).IsPure (d - 2) := by
        have h1 := hpure.link (σ := {p, q})
        rwa [card_pair hpq] at h1
      have hne : link K {p, q} ≠ ⊥ := fun h => by
        have h1 := (hpure.link_eq_bot_iff hmem).1 h
        rw [card_pair hpq] at h1
        omega
      refine hcon.isDecomposable_zero hlink hne (W := C a ∪ C b) (j := 0)
        (disjoint_union_left.2 ⟨hC hac, hC hbc⟩) (fun T hT x hx => ?_)
        (fun T _ hT0 hT1 => absurd hT0.card_pos (by omega)) (by omega)
      obtain ⟨-, -, h1⟩ := mem_link_nonempty.1 hT
      obtain ⟨⟨h2, h3⟩, -⟩ := mem_inflationSkeleton.1 h1.1
      have hxT : x ∈ T ∪ {p, q} := mem_union_left _ hx
      obtain ⟨i, hi⟩ := mem_classUnion.1 (h2 hxT)
      have h4 := hu' _ h3 (mem_classSupport.2 ⟨p, by simp, hp⟩)
        (mem_classSupport.2 ⟨q, by simp, hq⟩) (mem_classSupport.2 ⟨x, hxT, hi⟩)
      simp only [mem_insert, mem_singleton] at h4
      simp only [mem_union]
      rcases h4 with rfl | rfl | rfl
      exacts [.inl (.inl hi), .inl (.inr hi), .inr hi]
  have hpure : (withoutPairs (inflationSkeleton d C Γ) P).IsPure d := by
    induction P using Finset.induction_on with
    | empty =>
      have h1 : withoutPairs (inflationSkeleton d C Γ) ∅ = inflationSkeleton d C Γ :=
        SetLike.ext fun T => by simp [mem_withoutPairs]
      rw [h1]
      exact isPure_inflationSkeleton_of_card hC hΓ (by omega) hCd
    | insert e P he ih =>
      obtain ⟨heP, hP'⟩ := insert_subset_iff.1 hP
      obtain ⟨h1, h2⟩ := mem_product.1 heP
      rw [← Prod.mk.eta (p := e), ← deletion_withoutPairs]
      exact (key P hP' (ih hP') e.1 h1 e.2 h2 he).1.2.2.1
  exact ⟨hpure, fun p hp q hq h => ⟨(key P hP hpure p hp q hq h).1, (key P hP hpure p hp q hq h).2,
    deletion_withoutPairs⟩⟩

/-- **The edge bundle** (Lemma 4.10 of arXiv:2609.32721). Under the hypotheses of
`TopComb.isGluableFace_edgeBundle` the removal of all edges between the classes of `a` and `b`, one
at a time and in any order, leads from the inflation of `Γ` to the inflation of the deletion of
`{a, b}` through gluable edges with vertex decomposable links. -/
theorem shedsTo_edgeBundle (hC : Pairwise fun i j => Disjoint (C i) (C j)) (hd : 3 ≤ d)
    (hΓ : Γ.IsPure 2) (hab : a ≠ b) (hu : ∃! H, H ∈ Γ ∧ #H = 3 ∧ {a, b} ⊆ H)
    (hCd : ∀ i, {i} ∈ Γ → #(C i) = d - 1) :
    ShedsTo 1 d (inflationSkeleton d C Γ) (inflationSkeleton d C (deletion Γ {a, b})) := by
  have h1 : ∀ P ⊆ C a ×ˢ C b,
      ShedsTo 1 d (inflationSkeleton d C Γ) (withoutPairs (inflationSkeleton d C Γ) P) := by
    intro P hP
    induction P using Finset.induction_on with
    | empty =>
      have h1 : withoutPairs (inflationSkeleton d C Γ) ∅ = inflationSkeleton d C Γ :=
        SetLike.ext fun T => by simp [mem_withoutPairs]
      rw [h1]
      exact .refl
    | insert e P he ih =>
      obtain ⟨heP, hP'⟩ := insert_subset_iff.1 hP
      obtain ⟨h1, h2⟩ := mem_product.1 heP
      obtain ⟨h3, h4⟩ := isGluableFace_edgeBundle hC hd hΓ hab hu hCd hP'
      obtain ⟨h5, h6, h7⟩ := h4 e.1 h1 e.2 h2 he
      exact .tail (ih hP') ⟨{e.1, e.2}, h3, h5, h6, h7.symm⟩
  have h2 : withoutPairs (inflationSkeleton d C Γ) (C a ×ˢ C b) =
      inflationSkeleton d C (deletion Γ {a, b}) := by
    refine SetLike.ext fun T => ?_
    rw [mem_withoutPairs, mem_inflationSkeleton, mem_inflationSkeleton, mem_deletion,
      insert_subset_iff, singleton_subset_iff, mem_classSupport, mem_classSupport]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨⟨h1, h2, ?_⟩, h3⟩
      rintro ⟨⟨x, hx, hxa⟩, y, hy, hyb⟩
      exact h4 (x, y) (mem_product.2 ⟨hxa, hyb⟩) hx hy
    · rintro ⟨⟨h1, h2, h4⟩, h3⟩
      refine ⟨⟨⟨h1, h2⟩, h3⟩, fun e he hx hy => h4 ?_⟩
      obtain ⟨h5, h6⟩ := mem_product.1 he
      exact ⟨⟨e.1, hx, h5⟩, e.2, hy, h6⟩
  exact h2 ▸ h1 _ Subset.rfl

/-- **Inflations of simply 1-decomposable complexes** (Proposition 4.11 of arXiv:2609.32721). If the
two-dimensional complex `Γ` is simply 1-decomposable, then its `d`-dimensional inflation, where
every class has `d - 1` elements, is 1-decomposable for every `d ≥ 3`. -/
theorem IsSimplyDecomposable.isDecomposable_inflationSkeleton (h : IsSimplyDecomposable Γ)
    (hC : Pairwise fun i j => Disjoint (C i) (C j)) (hd : 3 ≤ d)
    (hCd : ∀ i, {i} ∈ Γ → #(C i) = d - 1) : IsDecomposable 1 (inflationSkeleton d C Γ) := by
  induction h with
  | simplex hs =>
    rw [inflationSkeleton_simplex hC]
    exact IsDecomposable.skeleton (.simplex _) _
  | edge hΓ hab hF hu _ ih =>
    exact (shedsTo_edgeBundle hC hd hΓ hab hu hCd).isDecomposable
      (ih fun i hi => hCd i (mem_deletion.1 hi).1)
  | vertex hΓ hF htree _ ih =>
    have h1 := shedsTo_vertexBundle hC hd hΓ hF.1.1 htree fun i hi _ => hCd i hi
    refine ShedsTo.isDecomposable (k := 1) (d := d) (Relation.ReflTransGen.mono ?_ _ _ h1)
      (ih fun i hi => hCd i (mem_deletion.1 hi).1)
    rintro K L ⟨F, h2, h3, h4⟩
    exact ⟨F, h2, ⟨h3.1, h3.2.1.trans (by omega), h3.2.2⟩, h4⟩

end TopComb
