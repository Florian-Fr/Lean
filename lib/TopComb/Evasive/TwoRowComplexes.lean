module

public import Mathlib.Data.Fintype.Prod
public import TopComb.Evasive.WeaklyDecomposable

/-!
# Complexes on tables with two rows

The vertices of the complex `twoRowComplex N r` are the cells of a table with two rows and `N`
columns. A nonempty set of cells is a face if it has at most one cell in every column and at most
`r i` cells in the row `i`. If `r 0, r 1 ≥ 2` and `r 0 + r 1 + 1 = N`, the complex is not weakly
vertex-decomposable: after the deletion of at most three vertices, two of them in the same row, the
complex is not pure. These are the boundary complexes of the simplicial polytopes that are polar to
certain transportation polytopes.

* `TopComb.twoRowComplex`: the complex.
* `TopComb.not_isWeaklyVertexDecomposable_twoRowComplex`: the theorem.

## References

* J. A. De Loera, S. Klee, *Not all simplicial polytopes are weakly vertex-decomposable*,
  arXiv:1203.1676, proofs of Theorems 3.1 and 3.2.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb

variable {N : ℕ} {r : Fin 2 → ℕ}

/-- **The complex of a table with two rows and `N` columns**: a nonempty set of cells is a face if
no two of its cells are in the same column, and at most `r i` of its cells are in the row `i`. -/
def twoRowComplex (N : ℕ) (r : Fin 2 → ℕ) : PreAbstractSimplicialComplex (Fin 2 × Fin N) where
  faces := {S | S.Nonempty ∧ (∀ s ∈ S, ∀ t ∈ S, s.2 = t.2 → s = t) ∧
    ∀ i, #(S.filter fun s => s.1 = i) ≤ r i}
  isRelLowerSet_faces := by
    rintro S ⟨hS, h1, h2⟩
    exact ⟨hS, fun T hT hne => ⟨hne, fun s hs t ht => h1 s (hT hs) t (hT ht),
      fun i => (card_le_card (filter_subset_filter _ hT)).trans (h2 i)⟩⟩

theorem mem_twoRowComplex {S : Finset (Fin 2 × Fin N)} : S ∈ twoRowComplex N r ↔ S.Nonempty ∧
    (∀ s ∈ S, ∀ t ∈ S, s.2 = t.2 → s = t) ∧ ∀ i, #(S.filter fun s => s.1 = i) ≤ r i := Iff.rfl

theorem card_eq_add_card_filter (S : Finset (Fin 2 × Fin N)) :
    #S = #(S.filter fun s => s.1 = 0) + #(S.filter fun s => s.1 = 1) := by
  rw [← card_filter_add_card_filter_not (s := S) (fun s => s.1 = 0)]
  congr 2
  ext s
  have : s.1 = 0 ∨ s.1 = 1 := by omega
  simp only [mem_filter]
  refine and_congr_right fun _ => ?_
  omega

/-- A face has at most `r 0 + r 1` cells. -/
theorem card_le_of_mem_twoRowComplex {S : Finset (Fin 2 × Fin N)} (hS : S ∈ twoRowComplex N r) :
    #S ≤ r 0 + r 1 :=
  (card_eq_add_card_filter S).trans_le (add_le_add (hS.2.2 0) (hS.2.2 1))

/-- **A ridge that lies only in two facets**: if `x` and `y` are cells of the same row and `z` is a
further cell, there is a face `R` with `r 0 + r 1 - 1` cells that contains none of `x`, `y`, `z`,
such that every larger face over `R` contains `x` or `y`. -/
theorem exists_ridge_twoRowComplex (h2 : ∀ i, 2 ≤ r i) (hN : r 0 + r 1 + 1 = N)
    {x y z : Fin 2 × Fin N} (hxy : x.1 = y.1) (hne : x ≠ y) (hzx : z.1 ≠ x.1) :
    ∃ R ∈ twoRowComplex N r, #R + 1 = r 0 + r 1 ∧ x ∉ R ∧ y ∉ R ∧ z ∉ R ∧
      ∀ T ∈ twoRowComplex N r, R ⊆ T → #R < #T → x ∈ T ∨ y ∈ T := by
  obtain ⟨i, a⟩ := x
  obtain ⟨i', b⟩ := y
  obtain ⟨i'', c⟩ := z
  dsimp only at hxy hzx
  subst hxy
  have hab : a ≠ b := fun h => hne (by rw [h])
  have hrow : ∀ s : Fin 2, s = i ∨ s = i'' := by omega
  have hr : r i + r i'' = r 0 + r 1 := by
    rcases (by omega : i = 0 ∧ i'' = 1 ∨ i = 1 ∧ i'' = 0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact add_comm _ _
  -- the columns without a cell of `R`, and the columns with a cell of `R` in the row `i`
  let C : Finset (Fin N) := (univ.erase a).erase b
  have hC : #C = r 0 + r 1 - 1 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hab.symm, mem_univ b⟩), card_erase_of_mem (mem_univ a),
      card_univ, Fintype.card_fin]
    omega
  have hmC : ∀ j, j ∈ C ↔ j ≠ b ∧ j ≠ a := fun j => by simp [C]
  obtain ⟨A, hcA, hAC, hA⟩ := exists_subsuperset_card_eq (n := r i - 1)
    (inter_subset_left : C ∩ {c} ⊆ C)
    ((card_le_card inter_subset_right).trans (by rw [card_singleton]; have := h2 i; omega))
    (by have := h2 i''; omega)
  let R : Finset (Fin 2 × Fin N) := A.image (fun j => (i, j)) ∪ (C \ A).image fun j => (i'', j)
  have hR : ∀ s j, (s, j) ∈ R ↔ s = i ∧ j ∈ A ∨ s = i'' ∧ j ∈ C ∧ j ∉ A := by
    intro s j
    simp only [R, mem_union, mem_image, Prod.mk.injEq, mem_sdiff]
    constructor
    · rintro (⟨j', hj, rfl, rfl⟩ | ⟨j', hj, rfl, rfl⟩)
      exacts [.inl ⟨rfl, hj⟩, .inr ⟨rfl, hj⟩]
    · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩)
      exacts [.inl ⟨j, hj, rfl, rfl⟩, .inr ⟨j, hj, rfl, rfl⟩]
  have hRC : ∀ s j, (s, j) ∈ R → j ∈ C := fun s j h => by
    rcases (hR s j).1 h with ⟨-, h⟩ | ⟨-, h, -⟩
    exacts [hAC h, h]
  have hinj : ∀ s : Fin 2, Function.Injective fun j : Fin N => (s, j) := fun s j j' h =>
    (Prod.ext_iff.1 h).2
  have hRi : R.filter (fun s => s.1 = i) = A.image fun j => (i, j) := by
    ext ⟨s, j⟩
    rw [mem_filter, hR, mem_image]
    constructor
    · rintro ⟨⟨-, h⟩ | ⟨h, -⟩, rfl⟩
      exacts [⟨j, h, rfl⟩, absurd h.symm hzx]
    · rintro ⟨j', hj, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨.inl ⟨rfl, hj⟩, rfl⟩
  have hRi' : R.filter (fun s => s.1 = i'') = (C \ A).image fun j => (i'', j) := by
    ext ⟨s, j⟩
    rw [mem_filter, hR, mem_image]
    constructor
    · rintro ⟨⟨h, -⟩ | ⟨-, h⟩, rfl⟩
      exacts [absurd h hzx, ⟨j, mem_sdiff.2 h, rfl⟩]
    · rintro ⟨j', hj, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨.inr ⟨rfl, mem_sdiff.1 hj⟩, rfl⟩
  have hci : #(R.filter fun s => s.1 = i) = r i - 1 := by
    rw [hRi, card_image_of_injective _ (hinj i), hA]
  have hci' : #(R.filter fun s => s.1 = i'') = r i'' := by
    rw [hRi', card_image_of_injective _ (hinj i''), card_sdiff_of_subset hAC, hC, hA]
    have := h2 i
    omega
  have hcard : #R + 1 = r 0 + r 1 := by
    have h3 : #R = #(R.filter fun s => s.1 = i) + #(R.filter fun s => s.1 = i'') := by
      rw [card_eq_add_card_filter]
      rcases (by omega : i = 0 ∧ i'' = 1 ∨ i = 1 ∧ i'' = 0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact add_comm _ _
    have := h2 i
    omega
  refine ⟨R, ⟨card_pos.1 (by have := h2 0; omega), ?_, fun s => ?_⟩, hcard,
    fun h => ((hmC a).1 (hRC _ _ h)).2 rfl, fun h => ((hmC b).1 (hRC _ _ h)).1 rfl, fun h => ?_, ?_⟩
  · rintro ⟨s, j⟩ hs ⟨t, j'⟩ ht h
    dsimp only at h
    subst h
    rcases (hR _ _).1 hs with ⟨rfl, h1⟩ | ⟨rfl, -, h1⟩ <;>
      rcases (hR _ _).1 ht with ⟨rfl, h2⟩ | ⟨rfl, -, h2⟩
    exacts [rfl, absurd h1 h2, absurd h2 h1, rfl]
  · rcases hrow s with rfl | rfl
    · omega
    · omega
  · rcases (hR _ _).1 h with ⟨h, -⟩ | ⟨-, hc, hcA'⟩
    · exact hzx h
    · exact hcA' (hcA (mem_inter.2 ⟨hc, mem_singleton_self c⟩))
  · intro T hT hRT hlt
    obtain ⟨⟨s, j⟩, htT, htR⟩ := exists_mem_notMem_of_card_lt_card hlt
    -- a cell of `T` outside `R` is in one of the columns `a` and `b`
    have hj : j ∉ C := fun hj => htR <| by
      by_cases hjA : j ∈ A
      · have h3 := (hR i j).2 (.inl ⟨rfl, hjA⟩)
        rwa [hT.2.1 _ htT _ (hRT h3) rfl]
      · have h3 := (hR i'' j).2 (.inr ⟨rfl, hj, hjA⟩)
        rwa [hT.2.1 _ htT _ (hRT h3) rfl]
    have hs : s = i := by
      refine (hrow s).resolve_right fun hs => ?_
      subst hs
      have h3 : insert (s, j) (R.filter fun t => t.1 = s) ⊆ T.filter fun t => t.1 = s :=
        insert_subset (mem_filter.2 ⟨htT, rfl⟩) (filter_subset_filter _ hRT)
      have h4 := (card_le_card h3).trans (hT.2.2 s)
      rw [card_insert_of_notMem fun h => htR (mem_filter.1 h).1, hci'] at h4
      omega
    subst hs
    rw [hmC, not_and_or, not_not, not_not] at hj
    rcases hj with rfl | rfl
    exacts [.inr htT, .inl htT]

/-- If at most two cells are deleted, the complex is not a simplex. -/
theorem ne_simplex_of_deletion (h1 : ∀ i, 1 ≤ r i) (hN : 3 ≤ N) (Z : Finset (Fin 2 × Fin N))
    (hZ : #Z ≤ 2) {K : PreAbstractSimplicialComplex (Fin 2 × Fin N)}
    (hK : ∀ S, S ∈ K ↔ S ∈ twoRowComplex N r ∧ ∀ z ∈ Z, z ∉ S) (V : Finset (Fin 2 × Fin N)) :
    K ≠ simplex V := by
  rintro rfl
  obtain ⟨j, -, hj⟩ : ∃ j ∈ (univ : Finset (Fin N)), j ∉ Z.image Prod.snd :=
    exists_mem_notMem_of_card_lt_card (card_image_le.trans_lt (by simp; omega))
  have hV : ∀ s : Fin 2, (s, j) ∈ V := fun s => by
    have h2 : ({(s, j)} : Finset (Fin 2 × Fin N)) ∈ simplex V := by
      refine (hK _).2 ⟨⟨singleton_nonempty _, by simp, fun i => ?_⟩, fun z hz h => ?_⟩
      · exact (card_le_card (filter_subset _ _)).trans (by rw [card_singleton]; exact h1 i)
      · rw [mem_singleton] at h
        exact hj (mem_image.2 ⟨z, hz, by rw [h]⟩)
    exact singleton_subset_iff.1 (mem_simplex.1 h2).2
  have h3 : ({(0, j), (1, j)} : Finset (Fin 2 × Fin N)) ∈ simplex V :=
    mem_simplex.2 ⟨insert_nonempty _ _, insert_subset (hV 0) (singleton_subset_iff.2 (hV 1))⟩
  have h4 := ((hK _).1 h3).1.2.1 (0, j) (by simp) (1, j) (by simp) rfl
  simp at h4

/-- If two cells of a row and possibly a cell of the other row are deleted, the complex is not pure
of any dimension `d` for which the original complex is pure. -/
theorem not_isPure_of_deletion (h2 : ∀ i, 2 ≤ r i) (hN : r 0 + r 1 + 1 = N) {d : ℕ}
    (hd : d + 1 = r 0 + r 1) {x y z : Fin 2 × Fin N} (hxy : x.1 = y.1) (hne : x ≠ y)
    (hzx : z.1 ≠ x.1) {Z : Finset (Fin 2 × Fin N)} (hx : x ∈ Z) (hy : y ∈ Z)
    (hZ : ∀ w ∈ Z, w = x ∨ w = y ∨ w = z) {K : PreAbstractSimplicialComplex (Fin 2 × Fin N)}
    (hK : ∀ S, S ∈ K ↔ S ∈ twoRowComplex N r ∧ ∀ w ∈ Z, w ∉ S) : ¬ K.IsPure d := by
  intro hpure
  obtain ⟨R, hR, hcard, hxR, hyR, hzR, h⟩ := exists_ridge_twoRowComplex h2 hN hxy hne hzx
  obtain ⟨T, hT, hRT, hTcard⟩ := hpure.exists_coface ((hK R).2 ⟨hR, fun w hw => by
    rcases hZ w hw with rfl | rfl | rfl <;> assumption⟩)
  obtain ⟨hT, hTZ⟩ := (hK T).1 hT
  rcases h T hT hRT (by omega) with h | h
  exacts [hTZ x hx h, hTZ y hy h]

/-- If the complex is pure of dimension `d`, then `d = r 0 + r 1 - 1`. -/
theorem dim_eq_of_isPure_twoRowComplex (h2 : ∀ i, 2 ≤ r i) (hN : r 0 + r 1 + 1 = N) {d : ℕ}
    (h : (twoRowComplex N r).IsPure d) : d + 1 = r 0 + r 1 := by
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := r 0)
    (by simp; omega)
  obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq (s := Aᶜ) (n := r 1)
    (by rw [card_compl, Fintype.card_fin]; omega)
  have hAB : ∀ j ∈ B, j ∉ A := fun j hj => mem_compl.1 (hBA hj)
  let S : Finset (Fin 2 × Fin N) := univ.filter fun s => s.1 = 0 ∧ s.2 ∈ A ∨ s.1 = 1 ∧ s.2 ∈ B
  have hS : ∀ s j, (s, j) ∈ S ↔ s = 0 ∧ j ∈ A ∨ s = 1 ∧ j ∈ B := by simp [S]
  have hS0 : S.filter (fun s => s.1 = 0) = A.image fun j => (0, j) := by
    ext ⟨s, j⟩
    rw [mem_filter, hS, mem_image]
    constructor
    · rintro ⟨⟨-, h⟩ | ⟨h, -⟩, rfl⟩
      exacts [⟨j, h, rfl⟩, absurd h (by decide)]
    · rintro ⟨j', hj, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨.inl ⟨rfl, hj⟩, rfl⟩
  have hS1 : S.filter (fun s => s.1 = 1) = B.image fun j => (1, j) := by
    ext ⟨s, j⟩
    rw [mem_filter, hS, mem_image]
    constructor
    · rintro ⟨⟨h, -⟩ | ⟨-, h⟩, rfl⟩
      exacts [absurd h (by decide), ⟨j, h, rfl⟩]
    · rintro ⟨j', hj, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨.inr ⟨rfl, hj⟩, rfl⟩
  have hinj : ∀ s : Fin 2, Function.Injective fun j : Fin N => (s, j) := fun s j j' h =>
    (Prod.ext_iff.1 h).2
  have hc0 : #(S.filter fun s => s.1 = 0) = r 0 := by
    rw [hS0, card_image_of_injective _ (hinj 0), hA]
  have hc1 : #(S.filter fun s => s.1 = 1) = r 1 := by
    rw [hS1, card_image_of_injective _ (hinj 1), hB]
  have hc : #S = r 0 + r 1 := by rw [card_eq_add_card_filter, hc0, hc1]
  have hSK : S ∈ twoRowComplex N r := by
    refine ⟨card_pos.1 (by have := h2 0; omega), ?_, fun i => ?_⟩
    · rintro ⟨s, j⟩ hs ⟨t, j'⟩ ht h
      dsimp only at h
      subst h
      rcases (hS _ _).1 hs with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
        rcases (hS _ _).1 ht with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      exacts [rfl, absurd h1 (hAB _ h2), absurd h2 (hAB _ h1), rfl]
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      exacts [hc0.le, hc1.le]
  obtain ⟨T, hT, hST, hcard⟩ := h.exists_coface hSK
  have h3 := card_le_card hST
  have h4 := card_le_of_mem_twoRowComplex hT
  omega

/-- **The complex of a table with two rows and `r 0 + r 1 + 1` columns is not weakly
vertex-decomposable** if `r 0, r 1 ≥ 2` (J. A. De Loera and S. Klee, arXiv:1203.1676, proofs of
Theorems 3.1 and 3.2). -/
theorem not_isWeaklyVertexDecomposable_twoRowComplex (h2 : ∀ i, 2 ≤ r i)
    (hN : r 0 + r 1 + 1 = N) : ¬ IsWeaklyVertexDecomposable (twoRowComplex N r) := by
  rintro ⟨d, h⟩
  have hd := dim_eq_of_isPure_twoRowComplex h2 hN h.isPure
  have h1 : ∀ i, 1 ≤ r i := fun i => (h2 i).trans' one_le_two
  have hN3 : 3 ≤ N := by have := h2 0; have := h2 1; omega
  have hother : ∀ x : Fin 2 × Fin N, ∃ z : Fin 2 × Fin N, z.1 ≠ x.1 := fun x =>
    ⟨(x.1 + 1, x.2), by simp⟩
  -- the first vertex
  rcases h.eq_simplex_or_exists_vertex with ⟨V, hV⟩ | ⟨x, hx, h⟩
  · exact ne_simplex_of_deletion h1 hN3 ∅ (by simp) (by simp) V hV
  have hK1 : ∀ S, S ∈ deletion (twoRowComplex N r) {x} ↔
      S ∈ twoRowComplex N r ∧ ∀ w ∈ ({x} : Finset (Fin 2 × Fin N)), w ∉ S := by simp
  -- the second vertex
  rcases h.eq_simplex_or_exists_vertex with ⟨V, hV⟩ | ⟨y, hy, h⟩
  · exact ne_simplex_of_deletion h1 hN3 {x} (by simp) hK1 V hV
  have hxy : x ≠ y := fun h => by simp [h] at hy
  have hK2 : ∀ S, S ∈ deletion (deletion (twoRowComplex N r) {x}) {y} ↔
      S ∈ twoRowComplex N r ∧ ∀ w ∈ ({x, y} : Finset (Fin 2 × Fin N)), w ∉ S := by
    simp [and_assoc]
  by_cases hrow : x.1 = y.1
  · obtain ⟨z, hz⟩ := hother x
    exact not_isPure_of_deletion h2 hN hd hrow hxy hz (by simp) (by simp)
      (by simp +contextual [or_imp]) hK2 h.isPure
  -- the third vertex
  rcases h.eq_simplex_or_exists_vertex with ⟨V, hV⟩ | ⟨z, hz, h⟩
  · exact ne_simplex_of_deletion h1 hN3 {x, y} card_le_two hK2 V hV
  have hxz : x ≠ z := fun h => by simp [h] at hz
  have hyz : y ≠ z := fun h => by simp [h] at hz
  have hK3 : ∀ S, S ∈ deletion (deletion (deletion (twoRowComplex N r) {x}) {y}) {z} ↔
      S ∈ twoRowComplex N r ∧ ∀ w ∈ ({x, y, z} : Finset (Fin 2 × Fin N)), w ∉ S := by
    simp [and_assoc]
  rcases (by omega : x.1 = z.1 ∨ y.1 = z.1) with hrow' | hrow'
  · exact not_isPure_of_deletion h2 hN hd hrow' hxz (z := y) (Ne.symm hrow) (by simp) (by simp)
      (by simp) hK3 h.isPure
  · exact not_isPure_of_deletion h2 hN hd hrow' hyz (z := x) hrow (by simp) (by simp)
      (by simp) hK3 h.isPure

end TopComb
