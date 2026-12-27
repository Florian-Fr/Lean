module

public import TopComb.Combinatorics.KovariSosTuran
public import TopComb.Convex.DualIncidences
public import TopComb.Incidences.SzemerediTrotter

/-!
# The largest number of incidences

The largest number of incidences between `m` points and `n` lines in the plane, as a natural number.

* `TopComb.Incidences.maxIncidencesOf`: the largest number of related pairs between a set of `m`
  elements and a set of `n` elements of a set `B`, for an arbitrary relation, for example for points
  and curves of a given kind. The maximum is attained
  (`TopComb.Incidences.exists_card_eq_maxIncidencesOf`), monotone
  (`TopComb.Incidences.maxIncidencesOf_mono`) and a bound for smaller sets as well
  (`TopComb.Incidences.card_le_maxIncidencesOf`).
* `TopComb.Incidences.maxIncidences`: the number `I(m, n)` for points and lines in the plane.
* `TopComb.Incidences.maxIncidences_comm`: `I(m, n) = I(n, m)`, by duality.
* `TopComb.Incidences.maxIncidences_eq_mul_iff`: `I(m, n) = m n` if and only if `m ≤ 1` or `n ≤ 1`.
  `TopComb.Incidences.maxIncidences_three_three`: `I(3, 3) = 6`.
* `TopComb.Incidences.maxIncidences_le_mul_sqrt_add`,
  `TopComb.Incidences.maxIncidences_le_mul_sqrt_add'`: the elementary bounds
  `I(m, n) ≤ m √n + n` and `I(m, n) ≤ n √m + m`, from the theorem of Kővári, Sós and Turán.
* `TopComb.Incidences.maxIncidences_le`: the bound of Szemerédi and Trotter for `I(m, n)`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Sections 4.1 and 4.5.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace TopComb.Incidences

/-! ### Arbitrary relations -/

section General

variable {α β γ : Type*} {R : α → β → Prop} {B : Set β} {m n k : ℕ}

open scoped Classical in
/-- The largest number of pairs `(p, b)` with `R p b` for `p` in a set of `m` elements of `α` and
`b` in a set of `n` elements of `B`. -/
def maxIncidencesOf (R : α → β → Prop) (B : Set β) (m n : ℕ) : ℕ :=
  sSup {k | ∃ (P : Finset α) (L : Finset β), #P = m ∧ #L = n ∧ (L : Set β) ⊆ B ∧
    #{q ∈ P ×ˢ L | R q.1 q.2} = k}

variable (R B m n) in
open scoped Classical in
theorem bddAbove_maxIncidencesOf : BddAbove {k | ∃ (P : Finset α) (L : Finset β),
    #P = m ∧ #L = n ∧ (L : Set β) ⊆ B ∧ #{q ∈ P ×ˢ L | R q.1 q.2} = k} := by
  refine ⟨m * n, ?_⟩
  rintro _ ⟨P, L, rfl, rfl, -, rfl⟩
  exact (card_filter_le _ _).trans_eq (card_product _ _)

variable (R) in
open scoped Classical in
theorem card_le_maxIncidencesOf_of_card_eq {P : Finset α} {L : Finset β} (hP : #P = m)
    (hL : #L = n) (hB : (L : Set β) ⊆ B) :
    #{q ∈ P ×ˢ L | R q.1 q.2} ≤ maxIncidencesOf R B m n :=
  le_csSup (bddAbove_maxIncidencesOf R B m n) ⟨P, L, hP, hL, hB, rfl⟩

variable (R m n) in
open scoped Classical in
/-- The maximum is attained. -/
theorem exists_card_eq_maxIncidencesOf [Infinite α] (hB : B.Infinite) :
    ∃ (P : Finset α) (L : Finset β), #P = m ∧ #L = n ∧ (L : Set β) ⊆ B ∧
      #{q ∈ P ×ˢ L | R q.1 q.2} = maxIncidencesOf R B m n := by
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq α m
  obtain ⟨L, hL, hn⟩ := hB.exists_subset_card_eq n
  have h : {k | ∃ (P : Finset α) (L : Finset β), #P = m ∧ #L = n ∧ (L : Set β) ⊆ B ∧
      #{q ∈ P ×ˢ L | R q.1 q.2} = k}.Nonempty := ⟨_, P, L, hP, hn, hL, rfl⟩
  exact Nat.sSup_mem h (bddAbove_maxIncidencesOf R B m n)

open scoped Classical in
/-- An upper bound for the maximum is an upper bound for each configuration. -/
theorem maxIncidencesOf_le_iff : maxIncidencesOf R B m n ≤ k ↔ ∀ (P : Finset α) (L : Finset β),
    #P = m → #L = n → (L : Set β) ⊆ B → #{q ∈ P ×ˢ L | R q.1 q.2} ≤ k := by
  refine ⟨fun h P L hP hL hB => (card_le_maxIncidencesOf_of_card_eq R hP hL hB).trans h,
    fun h => ?_⟩
  rcases Set.eq_empty_or_nonempty {k | ∃ (P : Finset α) (L : Finset β), #P = m ∧ #L = n ∧
    (L : Set β) ⊆ B ∧ #{q ∈ P ×ˢ L | R q.1 q.2} = k} with h0 | h0
  · rw [maxIncidencesOf, h0]
    simp
  · refine csSup_le h0 ?_
    rintro _ ⟨P, L, hP, hL, hB, rfl⟩
    exact h P L hP hL hB

variable (R B m n) in
theorem maxIncidencesOf_le_mul : maxIncidencesOf R B m n ≤ m * n := by
  classical
  refine maxIncidencesOf_le_iff.2 fun P L hP hL _ => ?_
  rw [← hP, ← hL, ← card_product]
  exact card_filter_le _ _

variable (R) in
open scoped Classical in
/-- The maximum bounds the number of related pairs for at most `m` and at most `n` elements. -/
theorem card_le_maxIncidencesOf [Infinite α] (hB : B.Infinite) {P : Finset α} {L : Finset β}
    (hP : #P ≤ m) (hL : #L ≤ n) (hLB : (L : Set β) ⊆ B) :
    #{q ∈ P ×ˢ L | R q.1 q.2} ≤ maxIncidencesOf R B m n := by
  obtain ⟨P', hPP', hP'⟩ := Infinite.exists_superset_card_eq P m hP
  obtain ⟨L₁, hL₁, hn⟩ := (hB.sdiff L.finite_toSet).exists_subset_card_eq (n - #L)
  have hd : Disjoint L L₁ := by
    rw [← disjoint_coe]
    exact Set.disjoint_left.2 fun b hb hb' => (hL₁ hb').2 hb
  refine le_trans (card_le_card (filter_subset_filter _
    (product_subset_product hPP' (subset_union_left (s₂ := L₁)))))
    (card_le_maxIncidencesOf_of_card_eq R hP' ?_ ?_)
  · rw [card_union_of_disjoint hd]
    omega
  · rw [coe_union]
    exact Set.union_subset hLB (hL₁.trans Set.sdiff_subset)

/-- The maximum is monotone in both numbers. -/
theorem maxIncidencesOf_mono [Infinite α] (hB : B.Infinite) {m' n' : ℕ} (hm : m ≤ m')
    (hn : n ≤ n') : maxIncidencesOf R B m n ≤ maxIncidencesOf R B m' n' := by
  classical
  exact maxIncidencesOf_le_iff.2 fun P L hP hL hLB =>
    card_le_maxIncidencesOf R hB (hP.trans_le hm) (hL.trans_le hn) hLB

/-- The maximum does not depend on the parametrization of the set `B`. -/
theorem maxIncidencesOf_image {f : γ → β} (hf : f.Injective) (C : Set γ) :
    maxIncidencesOf R (f '' C) m n = maxIncidencesOf (fun a c => R a (f c)) C m n := by
  classical
  have key (P : Finset α) (M : Finset γ) : #{q ∈ P ×ˢ M.map ⟨f, hf⟩ | R q.1 q.2} =
      #{q ∈ P ×ˢ M | R q.1 (f q.2)} := by
    simp_rw [card_filter]
    rw [sum_product, sum_product]
    exact sum_congr rfl fun a _ => sum_map _ _ _
  refine le_antisymm (maxIncidencesOf_le_iff.2 fun P L hP hL hLB => ?_)
    (maxIncidencesOf_le_iff.2 fun P M hP hM hMC => ?_)
  · obtain ⟨M, hM, rfl⟩ := subset_set_image_iff.1 hLB
    have h : M.image f = M.map ⟨f, hf⟩ := by
      ext
      simp
    rw [h, card_map] at hL
    rw [h, key]
    exact card_le_maxIncidencesOf_of_card_eq (fun a c => R a (f c)) hP hL hM
  · rw [← key]
    refine card_le_maxIncidencesOf_of_card_eq R hP (by rwa [card_map]) ?_
    rw [coe_map]
    exact Set.image_mono hMC

/-- Exchanging the two sides of a relation. -/
theorem maxIncidencesOf_swap (R : α → β → Prop) (m n : ℕ) :
    maxIncidencesOf (fun b a => R a b) Set.univ n m = maxIncidencesOf R Set.univ m n := by
  classical
  refine le_antisymm (maxIncidencesOf_le_iff.2 fun L P hL hP _ => ?_)
    (maxIncidencesOf_le_iff.2 fun P L hP hL _ => ?_)
  · rw [RectangleFree.card_filter_product_swap R P L]
    exact card_le_maxIncidencesOf_of_card_eq R hP hL (Set.subset_univ _)
  · rw [← RectangleFree.card_filter_product_swap R P L]
    exact card_le_maxIncidencesOf_of_card_eq (fun b a => R a b) hL hP (Set.subset_univ _)

end General

/-! ### Points and lines -/

/-- The Euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The horizontal line at height `t`. -/
private def horizontal (t : ℝ) : AffineSubspace ℝ ℝ² :=
  AffineSubspace.mk' !₂[0, t] (ℝ ∙ (!₂[1, 0] : ℝ²))

private theorem finrank_horizontal (t : ℝ) : finrank ℝ (horizontal t).direction = 1 := by
  rw [horizontal, AffineSubspace.direction_mk']
  refine finrank_span_singleton fun h => ?_
  simpa using congrArg (fun x : ℝ² => x 0) h

private theorem mem_horizontal {t : ℝ} {x : ℝ²} : x ∈ horizontal t ↔ x 1 = t := by
  rw [horizontal, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    have := congrArg (fun x : ℝ² => x 1) ha
    simp only [PiLp.smul_apply, vsub_eq_sub, PiLp.sub_apply] at this
    simpa [sub_eq_zero] using this.symm
  · intro h
    refine ⟨x 0, PiLp.ext fun i => ?_⟩
    fin_cases i <;> simp [h]

/-- There are infinitely many lines in the plane. -/
theorem infinite_setOf_lines :
    {ℓ : AffineSubspace ℝ ℝ² | finrank ℝ ℓ.direction = 1}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := horizontal) (fun s t h => ?_) finrank_horizontal
  have : (!₂[0, s] : ℝ²) ∈ horizontal t := h ▸ mem_horizontal.2 (by simp)
  simpa using mem_horizontal.1 this

/-- **The largest number of incidences** `I(m, n)` between `m` points and `n` lines in the plane:
the maximum of the number of pairs of a point of `P` and a line of `L` that contains it, for a set
`P` of `m` points and a set `L` of `n` lines. -/
def maxIncidences (m n : ℕ) : ℕ :=
  maxIncidencesOf (fun (p : ℝ²) (ℓ : AffineSubspace ℝ ℝ²) => p ∈ ℓ)
    {ℓ | finrank ℝ ℓ.direction = 1} m n

variable {m n k m' n' : ℕ} {P : Finset ℝ²} {L : Finset (AffineSubspace ℝ ℝ²)}

open scoped Classical in
/-- `I(m, n)` bounds the incidences of at most `m` points and at most `n` lines. -/
theorem card_le_maxIncidences (hP : #P ≤ m) (hL : #L ≤ n) (h : ∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) :
    #{q ∈ P ×ˢ L | q.1 ∈ q.2} ≤ maxIncidences m n :=
  card_le_maxIncidencesOf (fun (p : ℝ²) (ℓ : AffineSubspace ℝ ℝ²) => p ∈ ℓ) infinite_setOf_lines
    hP hL h

variable (m n) in
open scoped Classical in
/-- The maximum `I(m, n)` is attained. -/
theorem exists_card_eq_maxIncidences :
    ∃ (P : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)), #P = m ∧ #L = n ∧
      (∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) ∧ #{q ∈ P ×ˢ L | q.1 ∈ q.2} = maxIncidences m n :=
  exists_card_eq_maxIncidencesOf (fun (p : ℝ²) (ℓ : AffineSubspace ℝ ℝ²) => p ∈ ℓ) m n
    infinite_setOf_lines

open scoped Classical in
theorem maxIncidences_le_iff : maxIncidences m n ≤ k ↔
    ∀ (P : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)), #P = m → #L = n →
      (∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) → #{q ∈ P ×ˢ L | q.1 ∈ q.2} ≤ k :=
  maxIncidencesOf_le_iff

theorem maxIncidences_mono (hm : m ≤ m') (hn : n ≤ n') :
    maxIncidences m n ≤ maxIncidences m' n' :=
  maxIncidencesOf_mono infinite_setOf_lines hm hn

variable (m n) in
theorem maxIncidences_le_mul : maxIncidences m n ≤ m * n := maxIncidencesOf_le_mul _ _ m n

/-- **Points and lines can be exchanged**: `I(m, n) = I(n, m)`. -/
theorem maxIncidences_comm (m n : ℕ) : maxIncidences m n = maxIncidences n m := by
  classical
  have key (m n : ℕ) : maxIncidences m n ≤ maxIncidences n m := by
    refine maxIncidences_le_iff.2 fun P L hP hL h => ?_
    obtain ⟨Q, M, hQ, hM, hd, he⟩ := exists_dual_incidences_plane P L h
    rw [← he]
    exact card_le_maxIncidences (hQ.trans hL).le (hM.trans hP).le hd
  exact (key m n).antisymm (key n m)

/-- The incidence relation of points and lines contains no `K_{2,2}`: two points lie on at most one
common line. -/
theorem rectangleFree_mem_line (P : Finset ℝ²) (h : ∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) :
    RectangleFree (fun (p : ℝ²) (ℓ : AffineSubspace ℝ ℝ²) => p ∈ ℓ) P L 2 2 := by
  refine RectangleFree.of_forall_eq_or_eq fun x _ y _ ℓ hℓ ℓ' hℓ' h1 h2 h3 h4 => ?_
  by_contra hcon
  push Not at hcon
  exact hcon.1 (subsingleton_inter_of_finrank_direction_eq_one (h ℓ hℓ) (h ℓ' hℓ') hcon.2
    ⟨h1, h2⟩ ⟨h3, h4⟩)

/-- One line contains any number of points. -/
@[simp]
theorem maxIncidences_one_right (m : ℕ) : maxIncidences m 1 = m := by
  classical
  refine le_antisymm (by simpa using maxIncidences_le_mul m 1) ?_
  let f : ℝ ↪ ℝ² := ⟨fun t => !₂[t, 0], fun s t h => by simpa using congrArg (fun x : ℝ² => x 0) h⟩
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq ℝ m
  refine le_trans (le_of_eq ?_) (card_le_maxIncidences (P := S.map f) (L := {horizontal 0})
    (by rw [card_map, hS]) (by simp) (by simpa using finrank_horizontal 0))
  rw [filter_true_of_mem, card_product, card_map, card_singleton, hS, mul_one]
  rintro ⟨x, ℓ⟩ hq
  obtain ⟨hx, hℓ⟩ := mem_product.1 hq
  obtain ⟨t, -, rfl⟩ := mem_map.1 hx
  rw [mem_singleton] at hℓ
  simp only at hℓ ⊢
  rw [hℓ, mem_horizontal]
  exact (rfl : (!₂[t, 0] : ℝ²) 1 = 0)

/-- One point lies on any number of lines. -/
@[simp]
theorem maxIncidences_one_left (n : ℕ) : maxIncidences 1 n = n := by
  rw [maxIncidences_comm, maxIncidences_one_right]

/-- `I(m, n) ≥ max(m, n)` for `m, n ≥ 1`. -/
theorem max_le_maxIncidences (hm : 1 ≤ m) (hn : 1 ≤ n) : max m n ≤ maxIncidences m n :=
  max_le ((maxIncidences_one_right m).symm.trans_le (maxIncidences_mono le_rfl hn))
    ((maxIncidences_one_left n).symm.trans_le (maxIncidences_mono hm le_rfl))

/-- Between at least two points and at least two lines not every pair is an incidence. -/
theorem maxIncidences_lt_mul (hm : 2 ≤ m) (hn : 2 ≤ n) : maxIncidences m n < m * n := by
  classical
  obtain ⟨P, L, rfl, rfl, h, he⟩ := exists_card_eq_maxIncidences m n
  rw [← he, ← card_product]
  refine (card_filter_le _ _).lt_of_ne fun hcon => ?_
  obtain ⟨S, hS, hS2⟩ := exists_subset_card_eq hm
  obtain ⟨T, hT, hT2⟩ := exists_subset_card_eq hn
  exact rectangleFree_mem_line P h S hS T hT hS2 hT2 fun p hp ℓ hℓ =>
    card_filter_eq_iff.1 hcon (p, ℓ) (mem_product.2 ⟨hS hp, hT hℓ⟩)

/-- **The trivial bound** `I(m, n) ≤ m n` is an equality if and only if `m ≤ 1` or `n ≤ 1`. -/
theorem maxIncidences_eq_mul_iff : maxIncidences m n = m * n ↔ m ≤ 1 ∨ n ≤ 1 := by
  constructor
  · intro h
    by_contra! hcon
    exact (maxIncidences_lt_mul hcon.1 hcon.2).ne h
  · have key (n : ℕ) {m : ℕ} (hm : m ≤ 1) : maxIncidences m n = m * n := by
      interval_cases m
      · simpa using maxIncidences_le_mul 0 n
      · simp
    rintro (h | h)
    · exact key n h
    · rw [maxIncidences_comm, key m h, mul_comm]

/-- `I(m, n) ≤ C(m, 2) + n`: a line with `d ≥ 1` points contains at least `d - 1` pairs. -/
theorem maxIncidences_le_choose_add (m n : ℕ) : maxIncidences m n ≤ m.choose 2 + n := by
  classical
  refine maxIncidences_le_iff.2 fun P L hP hL h => ?_
  have h1 := (rectangleFree_mem_line P h).sum_choose_le
  rw [hP, Nat.add_sub_cancel (n := 1) (m := 1), one_mul] at h1
  rw [RectangleFree.card_filter_product_eq_sum fun (p : ℝ²) (ℓ : AffineSubspace ℝ ℝ²) => p ∈ ℓ]
  calc
    _ ≤ ∑ ℓ ∈ L, ((#{p ∈ P | p ∈ ℓ}).choose 2 + 1) := sum_le_sum fun ℓ _ => by
      generalize #{p ∈ P | p ∈ ℓ} = d
      rcases d with _ | d
      · simp
      · rw [Nat.choose_succ_succ, Nat.choose_one_right]
        omega
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, hL, smul_eq_mul, mul_one]
      exact Nat.add_le_add_right h1 _

/-- `I(3, 3) = 6`: the vertices and the lines through the sides of a triangle. -/
theorem maxIncidences_three_three : maxIncidences 3 3 = 6 := by
  classical
  refine le_antisymm (maxIncidences_le_choose_add 3 3) ?_
  let a : ℝ² := !₂[0, 0]
  let b : ℝ² := !₂[1, 0]
  let c : ℝ² := !₂[0, 1]
  have hab : a ≠ b := fun h => by simpa [a, b] using congrArg (fun x : ℝ² => x 0) h
  have hac : a ≠ c := fun h => by simpa [a, c] using congrArg (fun x : ℝ² => x 1) h
  have hbc : b ≠ c := fun h => by simpa [b, c] using congrArg (fun x : ℝ² => x 1) h
  have h1 : c ∉ line[ℝ, a, b] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    rintro ⟨r, hr⟩
    simpa [a, b, c, AffineMap.lineMap_apply] using congrArg (fun x : ℝ² => x 1) hr
  have h2 : b ∉ line[ℝ, a, c] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    rintro ⟨r, hr⟩
    simpa [a, b, c, AffineMap.lineMap_apply] using congrArg (fun x : ℝ² => x 0) hr
  have h3 : a ∉ line[ℝ, b, c] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    rintro ⟨r, hr⟩
    have e0 := congrArg (fun x : ℝ² => x 0) hr
    have e1 := congrArg (fun x : ℝ² => x 1) hr
    simp [a, b, c, AffineMap.lineMap_apply] at e0 e1
    linarith
  have hd {x y : ℝ²} (h : x ≠ y) : finrank ℝ (line[ℝ, x, y]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair_rev]
    exact finrank_span_singleton (vsub_ne_zero.2 h.symm)
  have l1 : line[ℝ, a, b] ≠ line[ℝ, a, c] := fun h => h1 (h ▸ right_mem_affineSpan_pair ℝ a c)
  have l2 : line[ℝ, a, b] ≠ line[ℝ, b, c] := fun h => h1 (h ▸ right_mem_affineSpan_pair ℝ b c)
  have l3 : line[ℝ, a, c] ≠ line[ℝ, b, c] := fun h => h2 (h ▸ left_mem_affineSpan_pair ℝ b c)
  refine le_trans ?_ (card_le_maxIncidences (P := {a, b, c})
    (L := {line[ℝ, a, b], line[ℝ, a, c], line[ℝ, b, c]}) card_le_three card_le_three
    (by simp [hd hab, hd hac, hd hbc]))
  have two {x y : ℝ²} (hxy : x ≠ y) (hx : x ∈ ({a, b, c} : Finset ℝ²))
      (hy : y ∈ ({a, b, c} : Finset ℝ²)) :
      2 ≤ #{p ∈ ({a, b, c} : Finset ℝ²) | p ∈ line[ℝ, x, y]} := by
    refine (card_pair hxy).symm.trans_le (card_le_card fun z hz => ?_)
    rw [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_filter.2 ⟨hx, left_mem_affineSpan_pair ℝ _ _⟩
    · exact mem_filter.2 ⟨hy, right_mem_affineSpan_pair ℝ _ _⟩
  rw [RectangleFree.card_filter_product_eq_sum fun (p : ℝ²) (ℓ : AffineSubspace ℝ ℝ²) => p ∈ ℓ,
    sum_insert (by simp [l1, l2]), sum_insert (by simp [l3]), sum_singleton]
  have := two hab (by simp) (by simp)
  have := two hac (by simp) (by simp)
  have := two hbc (by simp) (by simp)
  omega

/-- **An elementary bound**, `I(m, n) ≤ m √n + n`; J. Matoušek, *Lectures on Discrete Geometry*,
Lemma 4.5.1. -/
theorem maxIncidences_le_mul_sqrt_add (m n : ℕ) : (maxIncidences m n : ℝ) ≤ m * √n + n := by
  classical
  obtain ⟨P, L, rfl, rfl, h, he⟩ := exists_card_eq_maxIncidences m n
  rw [← he, Real.sqrt_eq_rpow]
  refine ((rectangleFree_mem_line P h).card_le one_le_two one_le_two).trans_eq ?_
  norm_num

/-- **An elementary bound**, `I(m, n) ≤ n √m + m`; J. Matoušek, *Lectures on Discrete Geometry*,
Lemma 4.5.1. -/
theorem maxIncidences_le_mul_sqrt_add' (m n : ℕ) : (maxIncidences m n : ℝ) ≤ n * √m + m := by
  rw [maxIncidences_comm]
  exact maxIncidences_le_mul_sqrt_add n m

/-- **The theorem of Szemerédi and Trotter** for the largest number of incidences:
`I(m, n) ≤ 2^(5/3) (m n)^(2/3) + 4 m + n`. -/
theorem maxIncidences_le (m n : ℕ) :
    (maxIncidences m n : ℝ) ≤
      (2 : ℝ) ^ (5 / 3 : ℝ) * (m * n : ℝ) ^ (2 / 3 : ℝ) + 4 * m + n := by
  classical
  obtain ⟨P, L, rfl, rfl, h, he⟩ := exists_card_eq_maxIncidences m n
  rw [← he]
  exact szemeredi_trotter P L h

end TopComb.Incidences
