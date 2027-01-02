module

public import HypercubeRips.Matching

@[expose] public section

/-!
# The escape lemma

Lemma 5.4 of arXiv:2611.20820: for a set `A` of at most three points and a point `u` outside `A`,
all at distance at most `r`, there is a point at distance at most `r` from the points of `A` and at
distance more than `r` from `u`.

* `HypercubeRips.lemma_5_4`: the statement.
* `HypercubeRips.exists_escape`: the statement for three points, which may coincide. The coordinates
  are divided by the set of those of the three points that differ there from `u`.
-/

open Finset HypercubeRips.Point

namespace HypercubeRips

variable {n r : ℕ}

/-- The number of the coordinates in which exactly those of the points `a`, `b`, `c` differ from `u`
that are marked by `true` in `s`. -/
def regionCard (u a b c : Point n) (s : Bool × Bool × Bool) : ℕ :=
  #{i | (a i != u i, b i != u i, c i != u i) = s}

theorem hammingDist_eq_regionCard (u a b c : Point n) :
    hammingDist u a = regionCard u a b c (true, false, false) +
      regionCard u a b c (true, true, false) + regionCard u a b c (true, false, true) +
      regionCard u a b c (true, true, true) := by
  simp only [hammingDist_eq_card, regionCard, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases u i <;> cases a i <;> cases b i <;> cases c i <;> decide

theorem hammingDist_eq_regionCard' (u a b c : Point n) :
    hammingDist a b = regionCard u a b c (true, false, false) +
      regionCard u a b c (true, false, true) + regionCard u a b c (false, true, false) +
      regionCard u a b c (false, true, true) := by
  simp only [hammingDist_eq_card, regionCard, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases u i <;> cases a i <;> cases b i <;> cases c i <;> decide

theorem regionCard_swap₁₂ (u a b c : Point n) (x y z : Bool) :
    regionCard u b a c (x, y, z) = regionCard u a b c (y, x, z) := by
  refine congrArg card (filter_congr fun i _ => ?_)
  simp only [Prod.mk.injEq]
  tauto

theorem regionCard_swap₂₃ (u a b c : Point n) (x y z : Bool) :
    regionCard u a c b (x, y, z) = regionCard u a b c (x, z, y) := by
  refine congrArg card (filter_congr fun i _ => ?_)
  simp only [Prod.mk.injEq]
  tauto

/-- The point that differs from `u` in the coordinates in which `a`, `b` or `c` differs from `u`,
without those in `D`. -/
def unionPoint (u a b c : Point n) (D : Finset (Fin n)) : Point n := fun i =>
  if ((a i != u i) || (b i != u i) || (c i != u i)) && decide (i ∉ D) then !u i else u i

/-- The distances of `unionPoint u a b c (D ∪ E)`, where `D` and `E` consist of coordinates in which
only `b`, respectively only `c`, differs from `u`. -/
theorem hammingDist_unionPoint (u a b c : Point n) {D E : Finset (Fin n)}
    (hD : D ⊆ ({i | (a i != u i, b i != u i, c i != u i) = (false, true, false)} : Finset (Fin n)))
    (hE : E ⊆ ({i | (a i != u i, b i != u i, c i != u i) = (false, false, true)} :
      Finset (Fin n))) :
    (hammingDist (unionPoint u a b c (D ∪ E)) u + #D + #E =
      hammingDist u a + regionCard u a b c (false, true, false) +
        regionCard u a b c (false, false, true) + regionCard u a b c (false, true, true)) ∧
    (hammingDist (unionPoint u a b c (D ∪ E)) a + #D + #E =
      regionCard u a b c (false, true, false) + regionCard u a b c (false, false, true) +
        regionCard u a b c (false, true, true)) ∧
    (hammingDist (unionPoint u a b c (D ∪ E)) b + #E =
      regionCard u a b c (true, false, false) + regionCard u a b c (false, false, true) +
        regionCard u a b c (true, false, true) + #D) ∧
    (hammingDist (unionPoint u a b c (D ∪ E)) c + #D =
      regionCard u a b c (true, false, false) + regionCard u a b c (false, true, false) +
        regionCard u a b c (true, true, false) + #E) := by
  have hD' : #D = ∑ i, if i ∈ D then 1 else 0 := by simp
  have hE' : #E = ∑ i, if i ∈ E then 1 else 0 := by simp
  have key : ∀ i, (i ∈ D → a i = u i ∧ b i ≠ u i ∧ c i = u i) ∧
      (i ∈ E → a i = u i ∧ b i = u i ∧ c i ≠ u i) := fun i =>
    ⟨fun h => by simpa using (mem_filter.1 (hD h)).2, fun h => by
      simpa using (mem_filter.1 (hE h)).2⟩
  simp only [hammingDist_eq_card, regionCard, card_filter, hD', hE', ← sum_add_distrib]
  refine ⟨sum_congr rfl fun i _ => ?_, sum_congr rfl fun i _ => ?_, sum_congr rfl fun i _ => ?_,
    sum_congr rfl fun i _ => ?_⟩ <;>
  · have h := key i
    simp only [unionPoint, mem_union]
    by_cases h1 : i ∈ D <;> by_cases h2 : i ∈ E <;> simp only [h1, h2] at h ⊢ <;>
      revert h <;> cases u i <;> cases a i <;> cases b i <;> cases c i <;> decide

/-- The escape lemma when the region of the coordinates outside the first point is the largest and
has more than `r` elements. -/
theorem exists_escape_of_lt {u a b c : Point n} (hb : hammingDist u b ≤ r)
    (hc : hammingDist u c ≤ r) (ha0 : a ≠ u)
    (hab : hammingDist a b ≤ r) (hac : hammingDist a c ≤ r) (hbc : hammingDist b c ≤ r)
    (h1 : r < regionCard u a b c (false, true, false) + regionCard u a b c (false, false, true) +
      regionCard u a b c (false, true, true))
    (h2 : regionCard u a b c (true, false, false) + regionCard u a b c (false, false, true) +
      regionCard u a b c (true, false, true) ≤ regionCard u a b c (false, true, false) +
      regionCard u a b c (false, false, true) + regionCard u a b c (false, true, true))
    (h3 : regionCard u a b c (true, false, false) + regionCard u a b c (false, true, false) +
      regionCard u a b c (true, true, false) ≤ regionCard u a b c (false, true, false) +
      regionCard u a b c (false, false, true) + regionCard u a b c (false, true, true)) :
    ∃ z, r < hammingDist z u ∧ hammingDist z a ≤ r ∧ hammingDist z b ≤ r ∧ hammingDist z c ≤ r := by
  have e1 := hammingDist_eq_regionCard u a b c
  have e2 := hammingDist_eq_regionCard u b a c
  have e3 := hammingDist_eq_regionCard u c a b
  have e4 := hammingDist_eq_regionCard' u a b c
  have e5 := hammingDist_eq_regionCard' u a c b
  have e6 := hammingDist_eq_regionCard' u b c a
  simp only [regionCard_swap₁₂ u a b c, regionCard_swap₂₃ u a b c, regionCard_swap₁₂ u a c b,
    regionCard_swap₂₃ u b a c] at e2 e3 e5 e6
  have e7 := hammingDist_pos.2 ha0.symm
  obtain ⟨y, hy1, hy2, hy3, hy4⟩ : ∃ y, y ≤ regionCard u a b c (false, true, false) ∧
      y + r ≤ regionCard u a b c (false, true, false) + regionCard u a b c (false, false, true) +
        regionCard u a b c (false, true, true) ∧
      regionCard u a b c (false, true, false) + regionCard u a b c (false, false, true) +
        regionCard u a b c (false, true, true) + (regionCard u a b c (true, false, false) +
        regionCard u a b c (false, true, false) + regionCard u a b c (true, true, false)) ≤
        2 * r + 2 * y ∧
      (regionCard u a b c (true, false, false) + regionCard u a b c (false, false, true) +
        regionCard u a b c (true, false, true)) + 2 * y ≤ regionCard u a b c (false, true, false) +
        regionCard u a b c (false, false, true) + regionCard u a b c (false, true, true) :=
    ⟨(regionCard u a b c (false, true, false) + regionCard u a b c (false, false, true) +
      regionCard u a b c (false, true, true) + (regionCard u a b c (true, false, false) +
      regionCard u a b c (false, true, false) + regionCard u a b c (true, true, false)) + 1 -
      2 * r) / 2, by omega, by omega, by omega, by omega⟩
  obtain ⟨D, hD, hD'⟩ := exists_subset_card_eq (s := ({i | (a i != u i, b i != u i, c i != u i) =
    (false, true, false)} : Finset (Fin n))) hy1
  obtain ⟨E, hE, hE'⟩ := exists_subset_card_eq (s := ({i | (a i != u i, b i != u i, c i != u i) =
    (false, false, true)} : Finset (Fin n))) (n := regionCard u a b c (false, true, false) +
      regionCard u a b c (false, false, true) + regionCard u a b c (false, true, true) - (y + r))
      (by
        change _ ≤ regionCard u a b c (false, false, true)
        omega)
  obtain ⟨f1, f2, f3, f4⟩ := hammingDist_unionPoint u a b c hD hE
  rw [hD', hE'] at f1 f2
  rw [hE', hD'] at f3 f4
  clear hb hc hab hac hbc h1 h2 h3 e2 e3 e4 e5 e6 hD' hE' hD hE
  exact ⟨unionPoint u a b c (D ∪ E), by omega, by omega, by omega, by omega⟩

/-- The escape lemma when the points `a`, `b`, `c` differ from `u` in at most `r + 1` coordinates in
total. -/
theorem exists_escape_of_le (h : r < n) {u a b c : Point n} (ha0 : a ≠ u) (hb0 : b ≠ u)
    (hc0 : c ≠ u) (hU : #(diff u a ∪ diff u b ∪ diff u c) ≤ r + 1) :
    ∃ z, r < hammingDist z u ∧ hammingDist z a ≤ r ∧ hammingDist z b ≤ r ∧ hammingDist z c ≤ r := by
  obtain ⟨Z, hUZ, -, hZ⟩ := exists_subsuperset_card_eq
    (subset_univ (diff u a ∪ diff u b ∪ diff u c)) hU (by rw [card_univ, Fintype.card_fin]; omega)
  have key : ∀ x, x ≠ u → diff u x ⊆ Z → hammingDist (flip Z u) x ≤ r := fun x hx hxZ => by
    have h1 : diff (flip Z u) x = Z \ diff u x := by
      ext i
      have h2 := @hxZ i
      rw [mem_diff] at h2
      rw [mem_diff, mem_sdiff, mem_diff, flip_apply]
      by_cases h3 : i ∈ Z
      · cases h4 : u i <;> cases h5 : x i <;> simp [h3]
      · have h4 : u i = x i := by_contra fun h4 => h3 (h2 h4)
        simp [h3, h4]
    rw [← card_diff, h1, card_sdiff_of_subset hxZ, hZ]
    have := hammingDist_pos.2 hx.symm
    rw [card_diff]
    omega
  refine ⟨flip Z u, ?_, key a ha0 ?_, key b hb0 ?_, key c hc0 ?_⟩
  · rw [hammingDist_comm, hammingDist_flip, hZ]
    exact r.lt_succ_self
  · exact (subset_union_left.trans subset_union_left).trans hUZ
  · exact (subset_union_right.trans subset_union_left).trans hUZ
  · exact subset_union_right.trans hUZ

/-- The escape lemma for three points, which may coincide. -/
theorem exists_escape (h : r < n) {u a b c : Point n} (ha0 : a ≠ u) (hb0 : b ≠ u) (hc0 : c ≠ u)
    (ha : hammingDist u a ≤ r) (hb : hammingDist u b ≤ r) (hc : hammingDist u c ≤ r)
    (hab : hammingDist a b ≤ r) (hac : hammingDist a c ≤ r) (hbc : hammingDist b c ≤ r) :
    ∃ z, r < hammingDist z u ∧ hammingDist z a ≤ r ∧ hammingDist z b ≤ r ∧ hammingDist z c ≤ r := by
  rcases le_or_gt #(diff u a ∪ diff u b ∪ diff u c) (r + 1) with hU | hU
  · exact exists_escape_of_le h ha0 hb0 hc0 hU
  have hU' : #(diff u a ∪ diff u b ∪ diff u c) = hammingDist (unionPoint u a b c ∅) u := by
    rw [hammingDist_comm, ← card_diff]
    congr 1
    ext i
    simp only [mem_union, mem_diff, unionPoint]
    cases u i <;> cases a i <;> cases b i <;> cases c i <;> simp
  obtain ⟨f1, f2, f3, f4⟩ := hammingDist_unionPoint u a b c (D := ∅) (E := ∅) (empty_subset _)
    (empty_subset _)
  rw [union_empty, card_empty] at f1 f2 f3 f4
  by_cases h1 : hammingDist (unionPoint u a b c ∅) a ≤ r ∧
      hammingDist (unionPoint u a b c ∅) b ≤ r ∧ hammingDist (unionPoint u a b c ∅) c ≤ r
  · exact ⟨unionPoint u a b c ∅, by omega, h1⟩
  have h2 : (hammingDist (unionPoint u a b c ∅) b ≤ hammingDist (unionPoint u a b c ∅) a ∧
        hammingDist (unionPoint u a b c ∅) c ≤ hammingDist (unionPoint u a b c ∅) a) ∨
      (hammingDist (unionPoint u a b c ∅) a ≤ hammingDist (unionPoint u a b c ∅) b ∧
        hammingDist (unionPoint u a b c ∅) c ≤ hammingDist (unionPoint u a b c ∅) b) ∨
      (hammingDist (unionPoint u a b c ∅) a ≤ hammingDist (unionPoint u a b c ∅) c ∧
        hammingDist (unionPoint u a b c ∅) b ≤ hammingDist (unionPoint u a b c ∅) c) := by omega
  rcases h2 with h2 | h2 | h2
  · exact exists_escape_of_lt hb hc ha0 hab hac hbc (by omega) (by omega) (by omega)
  · obtain ⟨z, h3, h4, h5, h6⟩ := exists_escape_of_lt ha hc hb0 (hammingDist_comm a b ▸ hab) hbc
      hac (by simp only [regionCard_swap₁₂ u a b c]; omega)
      (by simp only [regionCard_swap₁₂ u a b c]; omega)
      (by simp only [regionCard_swap₁₂ u a b c]; omega)
    exact ⟨z, h3, h5, h4, h6⟩
  · obtain ⟨z, h3, h4, h5, h6⟩ := exists_escape_of_lt ha hb hc0 (hammingDist_comm a c ▸ hac)
      (hammingDist_comm b c ▸ hbc) hab
      (by simp only [regionCard_swap₁₂ u a c b, regionCard_swap₂₃ u a b c]; omega)
      (by simp only [regionCard_swap₁₂ u a c b, regionCard_swap₂₃ u a b c]; omega)
      (by simp only [regionCard_swap₁₂ u a c b, regionCard_swap₂₃ u a b c]; omega)
    exact ⟨z, h3, h5, h6, h4⟩

/-- **The escape lemma** (Lemma 5.4 of arXiv:2611.20820). Let `n > r`, let `u` be a point and `A` a
set of at most three points different from `u` such that `A ∪ {u}` has diameter at most `r`. Then
there is a point `z` with `d(z, u) ≥ r + 1` and `d(z, a) ≤ r` for all `a ∈ A`. -/
theorem lemma_5_4 (h : r < n) {u : Point n} {A : Finset (Point n)} (hu : u ∉ A) (hA : #A ≤ 3)
    (hd : ∀ x ∈ insert u A, ∀ y ∈ insert u A, hammingDist x y ≤ r) :
    ∃ z, r < hammingDist z u ∧ ∀ a ∈ A, hammingDist z a ≤ r := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨s, hs⟩ := exists_card_eq h
    exact ⟨flip s u, by rw [hammingDist_comm, hammingDist_flip, hs]; exact r.lt_succ_self, by simp⟩
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, A = {a, b, c} := by
    have h1 : #A = 1 ∨ #A = 2 ∨ #A = 3 := by
      have := card_pos.2 hne
      omega
    rcases h1 with h1 | h1 | h1
    · obtain ⟨a, rfl⟩ := card_eq_one.1 h1
      exact ⟨a, a, a, by simp⟩
    · obtain ⟨a, b, -, rfl⟩ := card_eq_two.1 h1
      exact ⟨a, b, b, by simp⟩
    · obtain ⟨a, b, c, -, -, -, rfl⟩ := card_eq_three.1 h1
      exact ⟨a, b, c, rfl⟩
  simp only [mem_insert, mem_singleton, not_or] at hu
  obtain ⟨z, h1, h2, h3, h4⟩ := exists_escape h (Ne.symm hu.1) (Ne.symm hu.2.1) (Ne.symm hu.2.2)
    (hd u (by simp) a (by simp)) (hd u (by simp) b (by simp)) (hd u (by simp) c (by simp))
    (hd a (by simp) b (by simp)) (hd a (by simp) c (by simp)) (hd b (by simp) c (by simp))
  refine ⟨z, h1, fun x hx => ?_⟩
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

end HypercubeRips
