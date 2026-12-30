module

public import TopComb.GNumbers.LowerBound
public import TopComb.GNumbers.SphereGluing
public import TopComb.StellarMoves.FlagSpheres

/-!
# The contraction of an edge of a homology sphere

Let `X` be a homology sphere of dimension `d`, that is, a Gorenstein* complex over a field, and let
`{a, b}` be an edge that is contained in no missing face of `X`. The contraction moves the vertex
`a` to `b`; the resulting complex is `X.map (StellarMoves.contractTo a b)`.

* `TopComb.GNumbers.isGorensteinStar_map_contractTo`: **the contraction is a homology sphere of
  dimension `d`**. The faces of `X` without `a` and `b` form a ball. Its boundary is the union of
  the deletion of `b` in the link of `a` and the deletion of `a` in the link of `b`, two balls that
  meet in the link of the edge. The contraction is the union of this ball and the cone with the apex
  `b` over its boundary.
* `TopComb.GNumbers.faceCount_zero_map_contractTo`,
  `TopComb.GNumbers.faceCount_one_map_contractTo`, `TopComb.GNumbers.gNumber_two_map_contractTo`:
  the numbers of vertices and edges, and `g_2(X') = g_2(X) - g_1(link {a, b})`.
* `TopComb.GNumbers.IsSphereInClass.gNumber_two_map_contractTo_add_one_le`: the number `g_2`
  decreases if the missing faces of `X` have dimension at most `d - 2`.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905, Section 4.1.
* E. Nevo, E. Novinsky, *A characterization of simplicial polytopes with g_2 = 1*, J. Combin. Theory
  Ser. A 118 (2011), Proposition 2.3.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex
  TopComb.SetChain TopComb.FaceRingLocalCohomology TopComb.GTheorem TopComb.StellarMoves

namespace TopComb.GNumbers

/-! ### Families of finite sets -/

section Sets

variable {ι : Type*} [LinearOrder ι] {k : Type*} [Field k] {S : Set (Finset ι)} {N : ℕ}

/-- **The contraction of an edge**, for families of finite sets: let the family `S` be a homology
sphere, `{a, b} ∈ S`, and suppose that `s ∪ {a, b} ∈ S` for all `s` with `s ∪ {a} ∈ S` and
`s ∪ {b} ∈ S`. Then the sets without `a` that are in `S`, or contain `b` and are in `S` after the
replacement of `b` by `a`, form a homology sphere of the same dimension. -/
theorem isSphereLike_contraction [Fintype ι] (h : IsSphereLike k S (N + 2)) {a b : ι} (hab : a ≠ b)
    (he : {a, b} ∈ S) (hm : ∀ s, a ∉ s → b ∉ s → insert a s ∈ S → insert b s ∈ S →
      insert a (insert b s) ∈ S) :
    IsSphereLike k {s | a ∉ s ∧ (s ∈ S ∨ b ∈ s ∧ insert a (s.erase b) ∈ S)} (N + 2) := by
  have hS := h.isLowerSet
  -- The two halves of the boundary.
  have hball : ∀ a b : ι, a ≠ b → {a, b} ∈ S → IsBallLike k {s | s ∈ Leray.link S {a} ∧ b ∉ s}
      (Leray.link S {a, b}) N ∧ IsSphereLike k (Leray.link S {a, b}) N := by
    intro a b hab he
    have ha : {a} ∈ S := hS (singleton_subset_iff.mpr (mem_insert_self a _)) he
    have h1 := h.link ha
    rw [card_singleton, show N + 2 - 1 = N + 1 by omega] at h1
    have hb : {b} ∈ Leray.link S {a} :=
      ⟨disjoint_singleton.mpr hab.symm, by rwa [union_comm, ← insert_eq]⟩
    have h2 := isBallLike_deletion h1 hb
    rw [FaceRingLocalCohomology.link_link (disjoint_singleton.mpr hab.symm), union_comm,
      ← insert_eq] at h2
    have h3 := h.link he
    rw [card_pair hab, Nat.add_sub_cancel] at h3
    exact ⟨h2, h3⟩
  have hA := (hball a b hab he).1
  have hL := (hball a b hab he).2
  have hB := (hball b a hab.symm (pair_comm a b ▸ he)).1
  rw [pair_comm b a] at hB
  set A : Set (Finset ι) := {s | s ∈ Leray.link S {a} ∧ b ∉ s} with hAdef
  set B : Set (Finset ι) := {s | s ∈ Leray.link S {b} ∧ a ∉ s} with hBdef
  have hmemA : ∀ s, s ∈ A ↔ a ∉ s ∧ b ∉ s ∧ insert a s ∈ S := fun s => by
    rw [hAdef, Set.mem_ofPred_eq, Leray.mem_link, disjoint_singleton_right, union_comm, insert_eq]
    tauto
  have hmemB : ∀ s, s ∈ B ↔ a ∉ s ∧ b ∉ s ∧ insert b s ∈ S := fun s => by
    rw [hBdef, Set.mem_ofPred_eq, Leray.mem_link, disjoint_singleton_right, union_comm, insert_eq]
    tauto
  have hAB : A ∩ B = Leray.link S {a, b} := by
    ext s
    rw [Set.mem_inter_iff, hmemA, hmemB, Leray.mem_link, disjoint_insert_right,
      disjoint_singleton_right, union_comm, insert_union, ← insert_eq]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, -, -, h4⟩
      exact ⟨⟨h1, h2⟩, hm s h1 h2 h3 h4⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h2, hS (insert_subset_insert a (subset_insert b s)) h3⟩, h1, h2,
        hS (subset_insert _ _) h3⟩
  have hG : IsSphereLike k (A ∪ B) (N + 1) := hA.union hB hL hAB
  have hmemG : ∀ s, s ∈ A ∪ B ↔ a ∉ s ∧ b ∉ s ∧ (insert a s ∈ S ∨ insert b s ∈ S) := fun s => by
    rw [Set.mem_union, hmemA, hmemB]
    tauto
  -- The faces without `a` and `b`, and the other part of the sphere.
  let C : Set (Finset ι) := {s | s ∈ S ∧ a ∉ s ∧ b ∉ s}
  let C' : Set (Finset ι) := {s | insert a s ∈ S ∨ insert b s ∈ S}
  have hmemC : ∀ s, s ∈ C ↔ s ∈ S ∧ a ∉ s ∧ b ∉ s := fun _ => Iff.rfl
  have hmemC' : ∀ s, s ∈ C' ↔ insert a s ∈ S ∨ insert b s ∈ S := fun _ => Iff.rfl
  have hCC : C ∪ C' = S := by
    ext s
    rw [Set.mem_union, hmemC, hmemC']
    constructor
    · rintro (h1 | h1 | h1)
      · exact h1.1
      · exact hS (subset_insert _ _) h1
      · exact hS (subset_insert _ _) h1
    · intro hs
      by_cases ha : a ∈ s
      · exact .inr (.inl (by rwa [insert_eq_of_mem ha]))
      by_cases hb : b ∈ s
      · exact .inr (.inr (by rwa [insert_eq_of_mem hb]))
      exact .inl ⟨hs, ha, hb⟩
  have hinter : C ∩ C' = A ∪ B := by
    ext s
    rw [Set.mem_inter_iff, hmemC, hmemC', hmemG]
    constructor
    · rintro ⟨⟨-, h1, h2⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h3.elim (hS (subset_insert _ _)) (hS (subset_insert _ _)), h1, h2⟩, h3⟩
  have hball : IsBallLike k C (A ∪ B) (N + 1) := by
    refine isBallLike_of_union (S₂ := C') (by rwa [hCC]) hG
      (fun s t hts hs => ⟨hS hts hs.1, fun h => hs.2.1 (hts h), fun h => hs.2.2 (hts h)⟩)
      (fun s t hts hs => hs.imp (hS (insert_subset_insert a hts))
        (hS (insert_subset_insert b hts))) hinter (fun σ hσ hc => ?_) fun σ hσ hc => ?_
    · obtain ⟨h1, h2, h3⟩ := (hmemG σ).mp hσ
      have hσS := h3.elim (hS (subset_insert _ _)) (hS (subset_insert _ _))
      obtain ⟨v, w, hvw, h4⟩ := exists_pair_insert h hσS hc
      -- Not both sets `σ ∪ {a}` and `σ ∪ {b}` are in the family.
      have h5 : ¬ (insert a σ ∈ S ∧ insert b σ ∈ S) := fun h5 => by
        have h6 := h.card_le _ (hm σ h1 h2 h5.1 h5.2)
        rw [card_insert_of_notMem (by simp [hab, h1]), card_insert_of_notMem h2, hc] at h6
        omega
      obtain ⟨x, hxa, hxb, hx⟩ : ∃ x, x ≠ a ∧ x ≠ b ∧ (x ∉ σ ∧ insert x σ ∈ S) := by
        have hv := (h4 v).mpr (.inl rfl)
        have hw := (h4 w).mpr (.inr rfl)
        by_cases hva : v = a
        · subst hva
          exact ⟨w, hvw.symm, fun h6 => h5 ⟨hv.2, h6 ▸ hw.2⟩, hw⟩
        by_cases hvb : v = b
        · subst hvb
          exact ⟨w, fun h6 => h5 ⟨h6 ▸ hw.2, hv.2⟩, hvw.symm, hw⟩
        exact ⟨v, hva, hvb, hv⟩
      exact ⟨insert x σ, ⟨hx.2, by simp [hxa.symm, h1], by simp [hxb.symm, h2]⟩,
        subset_insert _ _, by rw [card_insert_of_notMem hx.1, hc]⟩
    · obtain ⟨h1, h2, h3 | h3⟩ := (hmemG σ).mp hσ
      · exact ⟨insert a σ, .inl (by rwa [insert_idem]), subset_insert _ _, by
          rw [card_insert_of_notMem h1, hc]⟩
      · exact ⟨insert b σ, .inr (by rwa [insert_idem]), subset_insert _ _, by
          rw [card_insert_of_notMem h2, hc]⟩
  have hbG : ∀ s ∈ A ∪ B, b ∉ s := fun s hs => ((hmemG s).mp hs).2.1
  have key := hball.union (isBallLike_cone hG hbG) hG (by
    ext s
    constructor
    · rintro ⟨h1, h2⟩
      rwa [Set.mem_ofPred_eq, erase_eq_of_notMem h1.2.2] at h2
    · intro h1
      refine ⟨hball.subset h1, ?_⟩
      rwa [Set.mem_ofPred_eq, erase_eq_of_notMem (hbG s h1)])
  convert key using 1
  ext s
  rw [Set.mem_union, hmemC]
  change a ∉ s ∧ (s ∈ S ∨ b ∈ s ∧ insert a (s.erase b) ∈ S) ↔ _ ∨ s.erase b ∈ A ∪ B
  rw [hmemG]
  by_cases hb : b ∈ s
  · simp only [hb, true_and, not_true_eq_false, and_false, false_or, insert_erase hb,
      notMem_erase, not_false_eq_true, mem_erase, ne_eq, hab, or_comm]
  · simp only [hb, false_and, or_false, not_false_eq_true, and_true, true_and,
      erase_eq_of_notMem hb]
    constructor
    · exact fun h1 => .inl ⟨h1.2, h1.1⟩
    · rintro (h1 | h1)
      · exact ⟨h1.2, h1.1⟩
      · exact ⟨h1.1, h1.2.elim (hS (subset_insert _ _)) (hS (subset_insert _ _))⟩

end Sets

/-! ### Complexes -/

section Complexes

variable {ι : Type*} [DecidableEq ι] {X : PreAbstractSimplicialComplex ι} {d j : ℕ} {a b : ι}

/-- If the edge `{a, b}` is contained in no missing face, a set that forms a face with `a` and a
face with `b` forms a face with the edge. -/
theorem insert_insert_mem
    (hm : ∀ t, Leray.IsMissingFace (augFaces X) t → ¬ {a, b} ⊆ t) {s : Finset ι}
    (ha : insert a s ∈ X) (hb : insert b s ∈ X) : insert a (insert b s) ∈ X := by
  by_contra h
  obtain ⟨t, hts, ht⟩ := Leray.exists_isMissingFace_subset (S := augFaces X)
    (s := insert a (insert b s)) fun h1 =>
      h ((mem_augFaces_of_nonempty (insert_nonempty _ _)).mp h1)
  have h1 := hm t ht
  rw [insert_subset_iff, singleton_subset_iff, not_and_or] at h1
  rcases h1 with h1 | h1
  · exact ht.1 (augFaces_down _ (.inr hb) t ((subset_insert_iff_of_notMem h1).mp hts))
  · rw [insert_comm] at hts
    exact ht.1 (augFaces_down _ (.inr ha) t ((subset_insert_iff_of_notMem h1).mp hts))

/-- **The contraction of an edge of a homology sphere** (Proposition 2.3 of E. Nevo and E. Novinsky,
quoted in Section 4.1 of arXiv:2604.16905). If the edge `{a, b}` is contained in no missing face of
the homology sphere `X`, the contraction of this edge is a homology sphere of the same
dimension. -/
theorem isGorensteinStar_map_contractTo {k : Type*} [Field k] [Finite ι]
    (hX : IsGorensteinStar k X d) (hab : a ≠ b) (he : {a, b} ∈ X)
    (hm : ∀ t, Leray.IsMissingFace (augFaces X) t → ¬ {a, b} ⊆ t) :
    IsGorensteinStar k (X.map (contractTo a b)) d := by
  have := Fintype.ofFinite ι
  obtain ⟨N, rfl⟩ : ∃ N, d = N + 1 := by
    have := hX.1 _ he
    rw [card_pair hab] at this
    exact ⟨d - 1, by omega⟩
  obtain ⟨o⟩ := exists_linearOrder ι
  obtain rfl := Subsingleton.elim ‹DecidableEq ι› o.toDecidableEq
  rw [← isSphereLike_augFaces_iff] at hX ⊢
  have h1 : ∀ {x : ι} {s : Finset ι}, insert x s ∈ augFaces X ↔ insert x s ∈ X :=
    fun {x s} => mem_augFaces_of_nonempty (insert_nonempty x s)
  have key := isSphereLike_contraction hX hab (.inr he) fun s _ _ h2 h3 =>
    h1.mpr (insert_insert_mem hm (h1.mp h2) (h1.mp h3))
  convert key using 1
  ext s
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [empty_mem_augFaces]
  · rw [mem_augFaces_of_nonempty hs, mem_map_contractTo hab, Set.mem_ofPred_eq,
      mem_augFaces_of_nonempty hs, h1]

/-- The contraction of an edge has one vertex less. -/
theorem faceCount_zero_map_contractTo [Finite ι] (hab : a ≠ b) (he : {a, b} ∈ X) :
    (X.map (contractTo a b)).faceCount 0 + 1 = X.faceCount 0 := by
  have ha : {a} ∈ X := (X.isRelLowerSet_faces he).2 (by simp) (singleton_nonempty a)
  have hb : {b} ∈ X := (X.isRelLowerSet_faces he).2 (by simp) (singleton_nonempty b)
  rw [faceCount_def, faceCount_def]
  have h1 : {s | s ∈ X ∧ #s = 0 + 1} =
      insert {a} {s | s ∈ X.map (contractTo a b) ∧ #s = 0 + 1} := by
    ext s
    change s ∈ X ∧ _ ↔ s = {a} ∨ s ∈ X.map (contractTo a b) ∧ _
    rw [mem_map_contractTo hab]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨x, rfl⟩ := card_eq_one.mp h2
      by_cases hx : x = a
      · exact .inl (by rw [hx])
      · exact .inr ⟨⟨by simpa using Ne.symm hx, .inl h1⟩, h2⟩
    · rintro (rfl | ⟨⟨-, h1 | ⟨h1, -⟩⟩, h2⟩)
      · exact ⟨ha, card_singleton a⟩
      · exact ⟨h1, h2⟩
      · obtain ⟨x, rfl⟩ := card_eq_one.mp h2
        rw [mem_singleton.mp h1] at hb
        exact ⟨hb, card_singleton x⟩
  rw [h1, Set.ncard_insert_of_notMem ?_ (Set.toFinite _)]
  exact fun h2 : _ ∧ _ => ((mem_map_contractTo hab).mp h2.1).1 (mem_singleton_self a)

/-- **The number of edges after a contraction.** The edge `{a, b}` disappears, and for each vertex
`x` of its link the edges `{a, x}` and `{b, x}` are identified. -/
theorem faceCount_one_map_contractTo [Finite ι] (hab : a ≠ b) (he : {a, b} ∈ X)
    (hm : ∀ t, Leray.IsMissingFace (augFaces X) t → ¬ {a, b} ⊆ t) :
    (X.map (contractTo a b)).faceCount 1 + 1 + (link X {a, b}).faceCount 0 = X.faceCount 1 := by
  -- The vertices joined to `a` but not to `b`, and the edges without `a`.
  let P : Set ι := {x | x ≠ b ∧ x ≠ a ∧ {a, x} ∈ X ∧ {b, x} ∉ X}
  let Q : Set ι := {x | x ≠ b ∧ x ≠ a ∧ {a, x} ∈ X ∧ {b, x} ∈ X}
  let E : Set (Finset ι) := {s | s ∈ X ∧ #s = 2 ∧ a ∉ s}
  have hinj : ∀ (c : ι) (R : Set ι), (∀ x ∈ R, x ≠ c) →
      Set.InjOn (fun x => ({c, x} : Finset ι)) R := by
    intro c R hR x hx y hy (hxy : ({c, x} : Finset ι) = {c, y})
    have h1 : x ∈ ({c, y} : Finset ι) := hxy ▸ mem_insert_of_mem (mem_singleton_self x)
    exact mem_singleton.mp ((mem_insert.mp h1).resolve_left (hR x hx))
  -- The edges of the contraction.
  have e1 : (X.map (contractTo a b)).faceCount 1 = E.ncard + P.ncard := by
    have h1 : {s | s ∈ X.map (contractTo a b) ∧ #s = 1 + 1} =
        E ∪ (fun x => ({b, x} : Finset ι)) '' P := by
      ext s
      change s ∈ X.map (contractTo a b) ∧ _ ↔ (_ ∧ _ ∧ _) ∨ _
      rw [mem_map_contractTo hab]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        by_cases hs : s ∈ X
        · exact .inl ⟨hs, h3, h1⟩
        obtain ⟨h4, h5⟩ := h2.resolve_left hs
        obtain ⟨x, hx⟩ := card_eq_one.mp (show #(s.erase b) = 1 by
          rw [card_erase_of_mem h4, h3])
        have h6 : x ∈ s.erase b := hx ▸ mem_singleton_self x
        have h7 : {b, x} = s := by rw [← insert_erase h4, hx]
        refine .inr ⟨x, ⟨ne_of_mem_erase h6, fun h => h1 (h ▸ mem_of_mem_erase h6), ?_, ?_⟩, h7⟩
        · rwa [hx] at h5
        · rwa [h7]
      · rintro (⟨h1, h2, h3⟩ | ⟨x, ⟨h1, h2, h3, h4⟩, rfl⟩)
        · exact ⟨⟨h3, .inl h1⟩, h2⟩
        · refine ⟨⟨by simp [hab, h2.symm], .inr ⟨mem_insert_self _ _, ?_⟩⟩, card_pair h1.symm⟩
          rwa [erase_insert (by simpa using h1.symm)]
    rw [faceCount_def, h1, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _),
      (hinj b P fun x hx => hx.1).ncard_image]
    refine Set.disjoint_left.mpr ?_
    rintro s hs ⟨x, hx, rfl⟩
    exact hx.2.2.2 hs.1
  -- The edges of the complex.
  have e2 : X.faceCount 1 = E.ncard + (insert b (P ∪ Q)).ncard := by
    have h1 : {s | s ∈ X ∧ #s = 1 + 1} =
        E ∪ (fun x => ({a, x} : Finset ι)) '' insert b (P ∪ Q) := by
      ext s
      change _ ∧ _ ↔ (_ ∧ _ ∧ _) ∨ _
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hs : a ∈ s
        swap
        · exact .inl ⟨h1, h2, hs⟩
        obtain ⟨x, hx⟩ := card_eq_one.mp (show #(s.erase a) = 1 by
          rw [card_erase_of_mem hs, h2])
        have h6 : x ∈ s.erase a := hx ▸ mem_singleton_self x
        have h7 : {a, x} = s := by rw [← insert_erase hs, hx]
        refine .inr ⟨x, ?_, h7⟩
        by_cases hxb : x = b
        · exact .inl hxb
        by_cases h8 : {b, x} ∈ X
        · exact .inr (.inr ⟨hxb, ne_of_mem_erase h6, h7 ▸ h1, h8⟩)
        · exact .inr (.inl ⟨hxb, ne_of_mem_erase h6, h7 ▸ h1, h8⟩)
      · rintro (⟨h1, h2, h3⟩ | ⟨x, rfl | hx | hx, rfl⟩)
        · exact ⟨h1, h2⟩
        · exact ⟨he, card_pair hab⟩
        · exact ⟨hx.2.2.1, card_pair hx.2.1.symm⟩
        · exact ⟨hx.2.2.1, card_pair hx.2.1.symm⟩
    rw [faceCount_def, h1, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _),
      (hinj a _ ?_).ncard_image]
    · rintro x (rfl | hx | hx)
      · exact hab.symm
      · exact hx.2.1
      · exact hx.2.1
    · refine Set.disjoint_left.mpr ?_
      rintro s hs ⟨x, hx, rfl⟩
      exact hs.2.2 (mem_insert_self _ _)
  -- The vertices of the link.
  have e3 : (link X {a, b}).faceCount 0 = Q.ncard := by
    have h1 : {s | s ∈ link X {a, b} ∧ #s = 0 + 1} = singleton '' Q := by
      ext s
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨x, rfl⟩ := card_eq_one.mp h2
        obtain ⟨-, h3, h4⟩ := mem_link.mp h1
        rw [disjoint_singleton_left, mem_insert, mem_singleton, not_or] at h3
        refine ⟨x, ⟨h3.2, h3.1, ?_, ?_⟩, rfl⟩ <;>
        · refine (X.isRelLowerSet_faces h4).2 (fun y hy => ?_) (insert_nonempty _ _)
          simp only [mem_insert, mem_singleton, mem_union] at hy ⊢
          tauto
      · rintro ⟨x, ⟨h1, h2, h3, h4⟩, rfl⟩
        have h5 := insert_insert_mem hm h3 h4
        have h6 : ({x} : Finset ι) ∪ {a, b} = insert a {b, x} := by
          ext y
          simp only [mem_insert, mem_singleton, mem_union]
          tauto
        exact ⟨mem_link.mpr ⟨(X.isRelLowerSet_faces h3).2 (by simp) (singleton_nonempty x), by
          simp [h1, h2], h6 ▸ h5⟩, card_singleton x⟩
    rw [faceCount_def, h1, Set.ncard_image_of_injective _ singleton_injective]
  have e4 : (insert b (P ∪ Q)).ncard = P.ncard + Q.ncard + 1 := by
    rw [Set.ncard_insert_of_notMem ?_ (Set.toFinite _),
      Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _)]
    · exact Set.disjoint_left.mpr fun x h1 h2 => h1.2.2.2 h2.2.2.2
    · rintro (h1 | h1)
      · exact h1.1 rfl
      · exact h1.1 rfl
  omega

/-- **The number `g_2` after a contraction**: `g_2(X') = g_2(X) - g_1(link {a, b})`, where `X` has
dimension `d` and `g_1(link {a, b}) = f_0(link {a, b}) - d`. -/
theorem gNumber_two_map_contractTo [Finite ι] (hd : 1 ≤ d) (hab : a ≠ b) (he : {a, b} ∈ X)
    (hm : ∀ t, Leray.IsMissingFace (augFaces X) t → ¬ {a, b} ⊆ t) :
    gNumber (X.map (contractTo a b)) (d + 1) 2 =
      gNumber X (d + 1) 2 - ((link X {a, b}).faceCount 0 - d) := by
  rw [gNumber_two_eq _ (by omega), gNumber_two_eq _ (by omega),
    ← faceCount_one_map_contractTo hab he hm, ← faceCount_zero_map_contractTo hab he]
  push_cast
  ring

/-- **The contraction decreases `g_2`.** Let `X` be a homology sphere of dimension `d ≥ 3` over a
field of characteristic two whose missing faces have dimension at most `j ≤ d - 2`. The contraction
of an edge that is contained in no missing face decreases `g_2` by at least one. For the
four-dimensional spheres with `j = 2` this is used in Section 4.1 of arXiv:2604.16905. -/
theorem IsSphereInClass.gNumber_two_map_contractTo_add_one_le {k : Type*} [Field k] [CharP k 2]
    [Finite ι] (h : IsSphereInClass k j d X) (hjd : j + 2 ≤ d) (hd : 3 ≤ d) (hab : a ≠ b)
    (he : {a, b} ∈ X) (hm : ∀ t, Leray.IsMissingFace (augFaces X) t → ¬ {a, b} ⊆ t) :
    gNumber (X.map (contractTo a b)) (d + 1) 2 + 1 ≤ gNumber X (d + 1) 2 := by
  have h1 := h.link he (by rw [card_pair hab]; omega)
  rw [card_pair hab] at h1
  have h2 := h1.one_le_gNumber (i := 1) (by omega) (by omega)
  rw [gNumber, hNumber_zero, hNumber_one (by omega)] at h2
  rw [gNumber_two_map_contractTo (by omega) hab he hm]
  push_cast [Nat.sub_add_eq] at h2
  omega

end Complexes

end TopComb.GNumbers
