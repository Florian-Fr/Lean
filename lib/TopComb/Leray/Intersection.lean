module

public import TopComb.Leray.Join

/-!
# Leray numbers of intersections and unions

The Leray number is subadditive for intersections and, up to one, for unions (Kalai and Meshulam):
for complexes `X`, `Y` on the same set of vertices and coefficients in a field

`L(X ∩ Y) ≤ L(X) + L(Y)`,  `L(X ∪ Y) ≤ L(X) + L(Y) + 1`.

* `TopComb.Leray.identify S v w`: the complex obtained from `S` by the *identification of `w` with
  `v`*. It has the faces `s` of `S` without `w` such that, if `v ∈ s`, also `s ∪ {w}` is a face. In
  the language of ideals of nonfaces, `x_w` is replaced by `x_v`;
* `TopComb.Leray.IsLeray.identify`: the identification of two vertices of a `d`-Leray complex is
  `d`-Leray, over every commutative ring;
* `TopComb.Leray.IsLeray.inter`, `TopComb.Leray.lerayNumber_inter_le`: **intersections**;
* `TopComb.Leray.IsLeray.union`, `TopComb.Leray.lerayNumber_union_le`: **unions**;
* `TopComb.Leray.lerayNumber_biInter_le`, `TopComb.Leray.lerayNumber_biUnion_le`: finitely many
  complexes.

The intersection `X ∩ Y` is obtained from the join `X * Y` on two disjoint copies of the vertex set
by identifying the two copies of every vertex. So the first inequality follows from `L(X * Y) ≤ L(X)
+ L(Y)`. The second one follows from the first one and the Mayer–Vietoris sequence.

## References

* G. Kalai, R. Meshulam, *Intersections of Leray complexes and regularity of monomial ideals*,
  J. Combin. Theory Ser. A 113 (2006), 1586–1592, arXiv:math/0601745.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Leray

/-! ### Identification of two vertices -/

section Identify

variable {α : Type*} [LinearOrder α] {R : Type*} [CommRing R]

/-- The complex obtained from `S` by identifying the vertex `w` with the vertex `v`: the faces `s`
of `S` that do not contain `w` and such that `s ∪ {w}` is a face if `v ∈ s`. -/
def identify (S : Set (Finset α)) (v w : α) : Set (Finset α) :=
  {s | s ∈ S ∧ w ∉ s ∧ (v ∈ s → insert w s ∈ S)}

theorem isLowerSet_identify {S : Set (Finset α)} (hS : IsLowerSet S) (v w : α) :
    IsLowerSet (identify S v w) := fun _ _ hba ha =>
  ⟨hS hba ha.1, fun h => ha.2.1 (hba h), fun h => hS (insert_subset_insert w hba) (ha.2.2 (hba h))⟩

/-- **Identification of two vertices.** The identification of two vertices of a `d`-Leray complex is
`d`-Leray. -/
theorem IsLeray.identify {S : Set (Finset α)} (hS : IsLowerSet S) {d : ℕ} (h : IsLeray R d S)
    {v w : α} (hvw : v ≠ w) : IsLeray R d (identify S v w) := by
  rw [isLeray_iff_acyc]
  intro W n hn
  by_cases hv : v ∈ W
  swap
  · have h1 : Leray.induced (Leray.identify S v w) W = Leray.induced S (W.erase w) := by
      ext s
      simp only [mem_induced, Leray.identify, Set.mem_ofPred_eq, subset_erase]
      constructor
      · exact fun h => ⟨h.1.1, h.2, h.1.2.1⟩
      · exact fun h => ⟨⟨h.1, h.2.2, fun h' => absurd (h.2.1 h') hv⟩, h.2.1⟩
    rw [h1]
    exact h.acyc _ hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- `L` is the induced subcomplex of `S` on `W ∪ {w}`
  let L := Leray.induced S (insert w W)
  have hL : IsLowerSet L := isLowerSet_induced hS _
  have hLe : IsLeray R d L := h.induced _
  have hT : IsLowerSet (Leray.induced (Leray.identify S v w) W) :=
    isLowerSet_induced (isLowerSet_identify hS v w) W
  have hdel : Leray.vertexDeletion (Leray.induced (Leray.identify S v w) W) v =
      Leray.vertexDeletion (Leray.vertexDeletion L w) v := by
    ext s
    simp only [mem_vertexDeletion, mem_induced, Leray.identify, Set.mem_ofPred_eq, L]
    constructor
    · exact fun h => ⟨⟨⟨h.1.1.1, h.1.2.trans (subset_insert w W)⟩, h.1.1.2.1⟩, h.2⟩
    · exact fun h => ⟨⟨⟨h.1.1.1, h.1.2, fun h' => absurd h' h.2⟩, fun x hx =>
        (mem_insert.1 (h.1.1.2 hx)).resolve_left fun h' => h.1.2 (h' ▸ hx)⟩, h.2⟩
  have hlk : Leray.vertexLink (Leray.induced (Leray.identify S v w) W) v =
      Leray.vertexLink (Leray.vertexLink L v) w := by
    ext s
    simp only [mem_vertexLink, mem_induced, Leray.identify, Set.mem_ofPred_eq, L, mem_insert,
      not_or, insert_subset_iff, true_or, forall_const, true_and, hv, or_true]
    rw [insert_comm w v s]
    constructor
    · rintro ⟨h1, ⟨-, h3, h4⟩, h5⟩
      exact ⟨h3.2, ⟨hvw, h1⟩, h4, h5.trans (subset_insert w W)⟩
    · rintro ⟨h1, ⟨-, h2⟩, h3, h4⟩
      refine ⟨h2, ⟨hS ?_ h3, ⟨hvw.symm, h1⟩, h3⟩, fun x hx =>
        (mem_insert.1 (h4 hx)).resolve_left fun h' => h1 (h' ▸ hx)⟩
      exact insert_subset_insert v (subset_insert w s)
  refine acyc_of_boundsIn (v := v) hT ?_ ?_
  · rw [hdel]
    exact ((hLe.vertexDeletion w).vertexDeletion v).hZero (Nat.le_of_lt_succ hn)
  · rw [hdel, hlk]
    -- `lk(lk v, w) → lk v ∖ w = lk(L ∖ w, v) → (L ∖ w) ∖ v`
    have h1 := boundsIn_of_acyc (v := w) ((hLe.vertexLink hL v).hZero (Nat.le_of_lt_succ hn))
    have h2 := boundsIn_of_acyc (v := v) ((hLe.vertexDeletion w).hZero (Nat.le_of_lt_succ hn))
    rw [vertexLink_vertexDeletion L hvw.symm] at h2
    exact h1.trans h2 (vertexLink_subset_vertexDeletion (isLowerSet_vertexLink hL))

end Identify

/-! ### Intersections -/

section Intersection

variable {α : Type*} [LinearOrder α] {K : Type*} [Field K]

/-- The complex obtained from the join `X * Y` by identifying the two copies of the vertices in `A`.
-/
def partialInter (X Y : Set (Finset α)) (A : Finset α) : Set (Finset (α ⊕ₗ α)) :=
  {u | leftPart u ∈ X ∧ Disjoint (rightPart u) A ∧ rightPart u ∪ (leftPart u ∩ A) ∈ Y}

theorem partialInter_empty (X Y : Set (Finset α)) : partialInter X Y ∅ = join X Y := by
  ext u
  simp [partialInter, mem_join]

theorem partialInter_insert {X Y : Set (Finset α)} (hY : IsLowerSet Y) {A : Finset α} {a : α}
    (ha : a ∉ A) :
    partialInter X Y (insert a A) = identify (partialInter X Y A) (inlLex a) (inrLex a) := by
  ext u
  simp only [identify, partialInter, Set.mem_ofPred_eq, leftPart_insert_inrLex,
    rightPart_insert_inrLex, disjoint_insert_right,
    disjoint_insert_left, ha, not_false_eq_true, true_and, mem_rightPart, ← mem_leftPart (u := u)]
  by_cases hau : a ∈ leftPart u
  · have h3 : rightPart u ∪ (leftPart u ∩ insert a A) =
        insert a (rightPart u) ∪ (leftPart u ∩ A) := by
      rw [inter_insert_of_mem hau, union_insert, insert_union]
    rw [h3]
    have h4 : rightPart u ∪ (leftPart u ∩ A) ⊆ insert a (rightPart u) ∪ (leftPart u ∩ A) :=
      union_subset_union_left (subset_insert _ _)
    simp only [hau, forall_const]
    constructor
    · exact fun h => ⟨⟨h.1, h.2.1.2, hY h4 h.2.2⟩, h.2.1.1, h.1, h.2.1.2, h.2.2⟩
    · exact fun h => ⟨h.1.1, ⟨h.2.1, h.1.2.1⟩, h.2.2.2.2⟩
  · rw [inter_insert_of_notMem hau]
    simp only [hau, false_imp_iff, and_true]
    tauto

theorem isLowerSet_partialInter {X Y : Set (Finset α)} (hX : IsLowerSet X) (hY : IsLowerSet Y)
    (A : Finset α) : IsLowerSet (partialInter X Y A) := by
  induction A using Finset.induction_on with
  | empty => rw [partialInter_empty]; exact isLowerSet_join hX hY
  | insert a A ha ih => rw [partialInter_insert hY ha]; exact isLowerSet_identify ih _ _

/-- **Intersections of Leray complexes** (G. Kalai and R. Meshulam, *Intersections of Leray
complexes and regularity of monomial ideals* (2006)). Over a field, the intersection of a `d`-Leray
and an `e`-Leray complex on the same set of vertices is `(d + e)`-Leray. -/
theorem IsLeray.inter {X Y : Set (Finset α)} (hX : IsLowerSet X) (hY : IsLowerSet Y) {d e : ℕ}
    (hd : IsLeray K d X) (he : IsLeray K e Y) : IsLeray K (d + e) (X ∩ Y) := by
  have key : ∀ A, IsLeray K (d + e) (partialInter X Y A) := by
    intro A
    induction A using Finset.induction_on with
    | empty => rw [partialInter_empty]; exact hd.join hX hY he
    | insert a A ha ih =>
      rw [partialInter_insert hY ha]
      exact ih.identify (isLowerSet_partialInter hX hY A) (inlLex_ne_inrLex a a)
  intro W i hi
  have h1 := ((key W).preimage inlLex_injective) W i hi
  have h2 : Leray.induced (Leray.preimage inlLex (partialInter X Y W)) W =
      Leray.induced (X ∩ Y) W := by
    ext s
    refine and_congr_left fun hs => ?_
    rw [mem_preimage, partialInter, Set.mem_ofPred_eq, leftPart_image_inlLex,
      rightPart_image_inlLex, empty_union, inter_eq_left.2 hs]
    simp
  rwa [h2] at h1

/-- **The Leray number of an intersection** over a field: `L(X ∩ Y) ≤ L(X) + L(Y)` (Kalai and
Meshulam). -/
theorem lerayNumber_inter_le {X Y : Set (Finset α)} (hX : IsLowerSet X) (hY : IsLowerSet Y) :
    lerayNumber K (X ∩ Y) ≤ lerayNumber K X + lerayNumber K Y := by
  by_cases h1 : lerayNumber K X = ⊤
  · rw [h1, top_add]; exact le_top
  by_cases h2 : lerayNumber K Y = ⊤
  · rw [h2, add_top]; exact le_top
  obtain ⟨d, hd, hd'⟩ := exists_lerayNumber_eq h1
  obtain ⟨e, he, he'⟩ := exists_lerayNumber_eq h2
  rw [hd, he, ← Nat.cast_add]
  exact (hd'.inter hX hY he').lerayNumber_le

/-- **Unions of Leray complexes** (Kalai and Meshulam). Over a field, the union of a `d`-Leray and
an `e`-Leray complex on the same set of vertices is `(d + e + 1)`-Leray. -/
theorem IsLeray.union {X Y : Set (Finset α)} (hX : IsLowerSet X) (hY : IsLowerSet Y) {d e : ℕ}
    (hd : IsLeray K d X) (he : IsLeray K e Y) : IsLeray K (d + e + 1) (X ∪ Y) := by
  intro W i hi
  have hI := (hd.inter hX hY he).acyc W (n := i) (by omega)
  rw [induced_inter] at hI
  rw [induced_union]
  exact acyc_union K (isLowerSet_iff_forall_subset.1 (isLowerSet_induced hX W))
    (isLowerSet_iff_forall_subset.1 (isLowerSet_induced hY W)) (hd.acyc W (by omega))
    (he.acyc W (by omega)) hI

/-- **The Leray number of a union** over a field: `L(X ∪ Y) ≤ L(X) + L(Y) + 1` (Kalai and
Meshulam). -/
theorem lerayNumber_union_le {X Y : Set (Finset α)} (hX : IsLowerSet X) (hY : IsLowerSet Y) :
    lerayNumber K (X ∪ Y) ≤ lerayNumber K X + lerayNumber K Y + 1 := by
  by_cases h1 : lerayNumber K X = ⊤
  · rw [h1, top_add, top_add]; exact le_top
  by_cases h2 : lerayNumber K Y = ⊤
  · rw [h2, add_top, top_add]; exact le_top
  obtain ⟨d, hd, hd'⟩ := exists_lerayNumber_eq h1
  obtain ⟨e, he, he'⟩ := exists_lerayNumber_eq h2
  rw [hd, he]
  exact_mod_cast (hd'.union hX hY he').lerayNumber_le

/-- **The Leray number of the intersection of finitely many complexes** over a field is at most the
sum of the Leray numbers. -/
theorem lerayNumber_biInter_le {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {X : ι → Set (Finset α)} (hX : ∀ i ∈ I, IsLowerSet (X i)) :
    lerayNumber K (⋂ i ∈ I, X i) ≤ ∑ i ∈ I, lerayNumber K (X i) := by
  classical
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    have h1 : ⋂ i ∈ Finset.cons a s ha, X i = X a ∩ ⋂ i ∈ s, X i := by
      simp [Finset.cons_eq_insert]
    rw [h1, Finset.sum_cons]
    refine (lerayNumber_inter_le (hX a (mem_cons_self a s))
      (isLowerSet_iInter₂ fun i hi => hX i (mem_cons_of_mem hi))).trans ?_
    exact add_le_add_right (ih fun i hi => hX i (mem_cons_of_mem hi)) _

/-- **The Leray number of the union of `m` complexes** over a field is at most the sum of the Leray
numbers plus `m - 1`. -/
theorem lerayNumber_biUnion_le {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {X : ι → Set (Finset α)} (hX : ∀ i ∈ I, IsLowerSet (X i)) :
    lerayNumber K (⋃ i ∈ I, X i) ≤ ∑ i ∈ I, lerayNumber K (X i) + ((#I - 1 : ℕ) : ℕ∞) := by
  classical
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    have h1 : ⋃ i ∈ Finset.cons a s ha, X i = X a ∪ ⋃ i ∈ s, X i := by
      simp [Finset.cons_eq_insert]
    rw [h1, Finset.sum_cons, card_cons]
    refine (lerayNumber_union_le (hX a (mem_cons_self a s))
      (isLowerSet_iUnion₂ fun i hi => hX i (mem_cons_of_mem hi))).trans ?_
    refine (add_le_add_left (add_le_add_right (ih fun i hi => hX i (mem_cons_of_mem hi)) _)
      _).trans (le_of_eq ?_)
    have h2 : ((#s + 1 - 1 : ℕ) : ℕ∞) = ((#s - 1 : ℕ) : ℕ∞) + 1 := by
      have := hs.card_pos
      rw [show #s + 1 - 1 = (#s - 1) + 1 by omega, Nat.cast_add, Nat.cast_one]
    rw [h2]
    ring

end Intersection

end TopComb.Leray
