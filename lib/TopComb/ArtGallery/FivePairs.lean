module

public import TopComb.ArtGallery.Visibility
import Mathlib.Tactic.FieldSimp
import TopComb.ConvexPosition.SignedAreas
import TopComb.KSets.Planar

/-!
# Five pairs of points in an art gallery without holes

Let `X` be a bounded set in the plane whose complement is connected. Let `P 0, …, P 4` and
`Q 0, …, Q 4` be points such that all points `Q j` lie on the same side of the line through any two
of the points `P i`, and all points `P i` lie on the same side of the line through any two of the
points `Q j`. Then it is not possible that `P i` sees `Q j` exactly for `i ≠ j`.

If three of the points in question lie on a line, this follows from the transitivity of visibility
on a line. Otherwise the points `P i` are ordered by the angle at the points `Q j` and conversely.
At most two indices are extremal in each of the two orders, so there is an index `k` that is not
extremal in both of them. The points `P k`, `Q k` with a neighbour on every side in both orders give
a convex quadrilateral with sides in `X` and the diagonal from `P k` to `Q k`.

## Main results

* `TopComb.ArtGallery.segment_subset_of_six_points`: the configuration of `P k`, `Q k` and four
  further points.
* `TopComb.ArtGallery.not_forall_segment_subset_iff_ne`: the statement on five pairs.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 10.3, proof of Theorem 10.3.5.
-/

public section

open Set TopComb.Incidences TopComb.ConvexPosition TopComb.KSets

namespace TopComb.ArtGallery

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {X : Set ℝ²}

/-- The signed area is an affine function of the third point. -/
private theorem signedArea_add_smul (u v p q : ℝ²) (t : ℝ) : signedArea u v (p + t • (q - p)) =
    (1 - t) * signedArea u v p + t * signedArea u v q := by
  simp only [signedArea, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- The diagonals of a convex quadrilateral `a s q p` intersect in interior points. -/
private theorem exists_crossing {a s p q : ℝ²} (h1 : 0 < signedArea a s p)
    (h2 : 0 < signedArea a s q) (h3 : 0 < signedArea s q p) (h4 : 0 < signedArea a q p) :
    ∃ t r : ℝ, 0 < t ∧ t < 1 ∧ 0 < r ∧ r < 1 ∧ a + t • (q - a) = s + r • (p - s) := by
  have hD : signedArea a s p + signedArea s q p = signedArea a s q + signedArea a q p := by
    unfold signedArea
    ring
  have h0 : 0 < signedArea a s p + signedArea s q p := by linarith
  refine ⟨signedArea a s p / (signedArea a s p + signedArea s q p),
    signedArea a s q / (signedArea a s p + signedArea s q p), by positivity,
    (div_lt_one h0).2 (by linarith), by positivity, (div_lt_one h0).2 (by linarith), ?_⟩
  refine smul_right_injective ℝ² h0.ne' ?_
  simp only [smul_add, smul_smul, mul_div_cancel₀ _ h0.ne']
  ext i
  fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
      smul_eq_mul, signedArea]
    ring

/-- A point of the line through `a` and `s`. -/
private theorem exists_eq_add_smul {a s x : ℝ²} (has : a ≠ s) (h : signedArea a s x = 0) :
    ∃ u : ℝ, x = a + u • (s - a) := by
  obtain ⟨u, hu⟩ := (collinear_iff_of_mem (p₀ := a) (by simp)).1
    (collinear_of_signedArea_eq_zero has h)
  obtain ⟨r, hr⟩ := hu s (by simp)
  obtain ⟨t, ht⟩ := hu x (by simp)
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact has (by simp [hr])
  refine ⟨t / r, ?_⟩
  rw [ht, hr, vadd_eq_add, vadd_eq_add, add_sub_cancel_right, smul_smul, div_mul_cancel₀ _ hr0,
    add_comm]

private theorem segment_left_subset {p q : ℝ²} {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (h : segment ℝ p q ⊆ X) : segment ℝ p (p + t • (q - p)) ⊆ X :=
  ((convex_segment p q).segment_subset (left_mem_segment ℝ p q) (by
    rw [segment_eq_image']
    exact ⟨t, ⟨h0.le, h1.le⟩, rfl⟩)).trans h

/-- **Two crossings on the two sides of a segment.** Let the points `p`, `q` lie to the left of the
directed line from `a` to `s`, and `p'`, `q'` to the right. Let `a`, `s` and `p`, as well as `p'`,
lie on corresponding sides of the lines through `s`, `q` and `s`, `q'`, and similarly for the lines
through `a`, `p` and `a`, `p'`. If `s` sees `p` and `p'` and `a` sees `q` and `q'` in a bounded set
whose complement is connected, then `a` sees `s`. -/
theorem segment_subset_of_six_points (hX : Bornology.IsBounded X) (hc : IsPreconnected Xᶜ)
    {a s p q p' q' : ℝ²} (h1 : 0 < signedArea a s p) (h2 : 0 < signedArea a s q)
    (h3 : 0 < signedArea s q p) (h4 : 0 < signedArea a q p) (h1' : signedArea a s p' < 0)
    (h2' : signedArea a s q' < 0) (h3' : signedArea s q' p' < 0) (h4' : signedArea a q' p' < 0)
    (h5 : signedArea a p q' < 0) (h6 : 0 < signedArea s q p')
    (hp : segment ℝ s p ⊆ X) (hp' : segment ℝ s p' ⊆ X) (hq : segment ℝ a q ⊆ X)
    (hq' : segment ℝ a q' ⊆ X) : segment ℝ a s ⊆ X := by
  have has : a ≠ s := by
    rintro rfl
    simp [signedArea] at h1
  obtain ⟨t, r, ht0, ht1, hr0, hr1, hx⟩ := exists_crossing h1 h2 h3 h4
  obtain ⟨r', t', hr0', hr1', ht0', ht1', hx'⟩ := exists_crossing (a := s) (s := a) (p := q')
    (q := p') (by rw [signedArea_swap]; linarith) (by rw [signedArea_swap]; linarith)
    (by rw [signedArea_swap_right]; linarith) (by rw [signedArea_swap_right]; linarith)
  obtain ⟨x, hxa⟩ : ∃ x, x = a + t • (q - a) := ⟨_, rfl⟩
  obtain ⟨y, hys⟩ : ∃ y, y = s + r' • (p' - s) := ⟨_, rfl⟩
  rw [← hxa] at hx
  rw [← hys] at hx'
  -- the intersection of the two diagonals
  have hgx : signedArea a s x = t * signedArea a s q := by
    rw [hxa, signedArea_add_smul]
    simp
  have hgy : signedArea a s y = t' * signedArea a s q' := by
    rw [hx', signedArea_add_smul]
    simp
  have hgx0 : 0 < signedArea a s x := by
    rw [hgx]
    positivity
  have hgy0 : signedArea a s y < 0 := by
    rw [hgy]
    exact mul_neg_of_pos_of_neg ht0' h2'
  set w := signedArea a s x / (signedArea a s x - signedArea a s y) with hw
  have hD : 0 < signedArea a s x - signedArea a s y := by linarith
  have hw0 : 0 < w := div_pos hgx0 hD
  have hw1 : w < 1 := (div_lt_one hD).2 (by linarith)
  obtain ⟨u, hu⟩ := exists_eq_add_smul has (x := x + w • (y - x)) (by
    rw [signedArea_add_smul, hw]
    field_simp
    ring)
  have hu0 : 0 < u := by
    have h7 := congrArg (signedArea a p) hu
    rw [signedArea_add_smul, signedArea_add_smul, hx', signedArea_add_smul, hxa,
      signedArea_add_smul, signedArea_self_left, signedArea_swap_right a s p,
      signedArea_swap_right a q p] at h7
    have h8 := mul_pos (mul_pos (sub_pos.2 hw1) ht0) h4
    have h9 := mul_pos (mul_pos hw0 ht0') (neg_pos.2 h5)
    refine pos_of_mul_pos_left (b := signedArea a s p) ?_ h1.le
    linarith
  have hu1 : 0 < 1 - u := by
    have h7 := congrArg (signedArea s q) hu
    rw [signedArea_add_smul, signedArea_add_smul, hx, hys, signedArea_add_smul,
      signedArea_add_smul, signedArea_self_left, signedArea_rotate a s q] at h7
    have h8 := mul_pos (mul_pos (sub_pos.2 hw1) hr0) h3
    have h9 := mul_pos (mul_pos hw0 hr0') h6
    refine pos_of_mul_pos_left (b := signedArea a s q) ?_ h2.le
    linarith
  -- the two directions are independent
  have hind : LinearIndependent ℝ ![s - a, y - x] := by
    rw [LinearIndependent.pair_iff]
    intro α β h
    have h7 := signedArea_add_smul a s x y β
    have h8 : x + β • (y - x) = x + -α • (s - a) := by
      rw [neg_smul, eq_neg_of_add_eq_zero_right h]
    rw [h8] at h7
    have h9 : signedArea a s (x + -α • (s - a)) = signedArea a s x := by
      simp only [signedArea, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    have h10 : β * (signedArea a s x - signedArea a s y) = 0 := by linarith
    have hβ := (mul_eq_zero.1 h10).resolve_right hD.ne'
    rw [hβ, zero_smul, add_zero] at h
    exact ⟨(smul_eq_zero.1 h).resolve_right (sub_ne_zero.2 has.symm), hβ⟩
  set o := x + w • (y - x) with ho
  have ea : a = o + -(u • (s - a)) := by rw [hu, add_neg_cancel_right]
  have es : s = o + (1 - u) • (s - a) := by
    rw [hu, add_assoc, ← add_smul, add_sub_cancel, one_smul, add_sub_cancel]
  have ex : x = o + -(w • (y - x)) := by rw [ho, add_neg_cancel_right]
  have ey : y = o + (1 - w) • (y - x) := by
    rw [ho, add_assoc, ← add_smul, add_sub_cancel, one_smul, add_sub_cancel]
  have h11 : segment ℝ s x ⊆ X := by
    rw [hx]
    exact segment_left_subset hr0 hr1 hp
  have h12 : segment ℝ a y ⊆ X := by
    rw [hx']
    exact segment_left_subset ht0' ht1' hq'
  have h13 : segment ℝ s y ⊆ X := by
    rw [hys]
    exact segment_left_subset hr0' hr1' hp'
  have h14 : segment ℝ a x ⊆ X := by
    rw [hxa]
    exact segment_left_subset ht0 ht1 hq
  have key := segment_subset_of_sides_subset (by simp) hX hc (o := o) hind hu1 hu0
    (sub_pos.2 hw1) hw0
  rw [← ea, ← es, ← ex, ← ey] at key
  rw [segment_symm]
  exact key h13 h11 h12 h14

/-- In two tournaments on five vertices there is a vertex that has a predecessor and a successor in
both of them. -/
private theorem exists_forall_not_extremal {L M : Fin 5 → Fin 5 → Prop}
    (hL : ∀ i j, i ≠ j → L i j ∨ L j i) (hM : ∀ i j, i ≠ j → M i j ∨ M j i) :
    ∃ k, (∃ i, L i k) ∧ (∃ i, L k i) ∧ (∃ i, M i k) ∧ ∃ i, M k i := by
  classical
  have key (R : Fin 5 → Fin 5 → Prop) (hR : ∀ i j, i ≠ j → R i j ∨ R j i) :
      (Finset.univ.filter fun k => ∀ i, ¬ R i k).card ≤ 1 := by
    refine Finset.card_le_one.2 fun k hk k' hk' => ?_
    by_contra hne
    rcases hR k k' hne with h | h
    · exact (Finset.mem_filter.1 hk').2 _ h
    · exact (Finset.mem_filter.1 hk).2 _ h
  have h1 := key L hL
  have h2 := key (fun i j => L j i) fun i j h => hL j i h.symm
  have h3 := key M hM
  have h4 := key (fun i j => M j i) fun i j h => hM j i h.symm
  by_contra! h
  have h5 : (Finset.univ : Finset (Fin 5)) ⊆ (((Finset.univ.filter fun k => ∀ i, ¬ L i k) ∪
      Finset.univ.filter fun k => ∀ i, ¬ L k i) ∪ Finset.univ.filter fun k => ∀ i, ¬ M i k) ∪
      Finset.univ.filter fun k => ∀ i, ¬ M k i := by
    intro k _
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra! h6
    obtain ⟨⟨⟨h7, h8⟩, h9⟩, i, h10⟩ := h6
    exact h k h7 h8 h9 i h10
  have h6 := Finset.card_le_card h5
  have h7 := Finset.card_union_le (((Finset.univ.filter fun k => ∀ i, ¬ L i k) ∪
      Finset.univ.filter fun k => ∀ i, ¬ L k i) ∪ Finset.univ.filter fun k => ∀ i, ¬ M i k)
      (Finset.univ.filter fun k => ∀ i, ¬ M k i)
  have h8 := Finset.card_union_le ((Finset.univ.filter fun k => ∀ i, ¬ L i k) ∪
      Finset.univ.filter fun k => ∀ i, ¬ L k i) (Finset.univ.filter fun k => ∀ i, ¬ M i k)
  have h9 := Finset.card_union_le (Finset.univ.filter fun k => ∀ i, ¬ L i k)
      (Finset.univ.filter fun k => ∀ i, ¬ L k i)
  rw [Finset.card_univ, Fintype.card_fin] at h6
  omega

private theorem signedArea_ne_zero_of_pairs {P Q : Fin 5 → ℝ²}
    (h : ∀ i j, segment ℝ (P i) (Q j) ⊆ X ↔ i ≠ j)
    (hP : ∀ i i' j j', SignType.sign (signedArea (P i) (P i') (Q j)) =
      SignType.sign (signedArea (P i) (P i') (Q j'))) {i i' : Fin 5} (hi : i ≠ i') (j : Fin 5) :
    signedArea (P i) (P i') (Q j) ≠ 0 := by
  intro h0
  have h1 (l : Fin 5) : signedArea (P i) (P i') (Q l) = 0 :=
    sign_eq_zero_iff.1 ((hP i i' l j).trans (sign_eq_zero_iff.2 h0))
  have hne : P i ≠ P i' := fun he => ((h i i).1 (by rw [he]; exact (h i' i).2 hi.symm)) rfl
  obtain ⟨k, hk, hk'⟩ : ∃ k, k ≠ i ∧ k ≠ i' := by
    clear * -
    decide +revert
  have h2 : segment ℝ (P i) (P i') ⊆ X := by
    refine segment_subset_of_collinear (y := Q k) ?_ ((h i k).2 hk.symm) ?_
    · have := collinear_of_signedArea_eq_zero hne (h1 k)
      rwa [pair_comm] at this
    · rw [segment_symm]
      exact (h i' k).2 hk'.symm
  exact (h i i).1 (segment_subset_of_collinear (collinear_of_signedArea_eq_zero hne (h1 i)) h2
    ((h i' i).2 hi.symm)) rfl

/-- **Five pairs of points.** Let `X` be a bounded set in the plane whose complement is connected.
Let `P 0, …, P 4` and `Q 0, …, Q 4` be points such that all points `Q j` have the same position with
respect to the line through any two of the points `P i`, and conversely. Then it does not hold that
`P i` sees `Q j` exactly for `i ≠ j`. -/
theorem not_forall_segment_subset_iff_ne (hX : Bornology.IsBounded X) (hc : IsPreconnected Xᶜ)
    {P Q : Fin 5 → ℝ²}
    (hP : ∀ i i' j j', SignType.sign (signedArea (P i) (P i') (Q j)) =
      SignType.sign (signedArea (P i) (P i') (Q j')))
    (hQ : ∀ i i' j j', SignType.sign (signedArea (Q i) (Q i') (P j)) =
      SignType.sign (signedArea (Q i) (Q i') (P j'))) :
    ¬ ∀ i j, segment ℝ (P i) (Q j) ⊆ X ↔ i ≠ j := by
  intro h
  have h' (i j : Fin 5) : segment ℝ (Q i) (P j) ⊆ X ↔ i ≠ j := by
    rw [segment_symm, h, ne_comm]
  have hP0 {i i' : Fin 5} (hi : i ≠ i') (j) := signedArea_ne_zero_of_pairs h hP hi j
  have hQ0 {i i' : Fin 5} (hi : i ≠ i') (j) := signedArea_ne_zero_of_pairs h' hQ hi j
  have hP1 {i i' j : Fin 5} (j') (h : 0 < signedArea (P i) (P i') (Q j)) :
      0 < signedArea (P i) (P i') (Q j') :=
    sign_eq_one_iff.1 ((hP i i' j' j).trans (sign_eq_one_iff.2 h))
  have hQ1 {i i' j : Fin 5} (j') (h : 0 < signedArea (Q i) (Q i') (P j)) :
      0 < signedArea (Q i) (Q i') (P j') :=
    sign_eq_one_iff.1 ((hQ i i' j' j).trans (sign_eq_one_iff.2 h))
  obtain ⟨k, ⟨i, hi⟩, ⟨i', hi'⟩, ⟨j, hj⟩, j', hj'⟩ := exists_forall_not_extremal
    (L := fun i i' => 0 < signedArea (P i) (P i') (Q 0))
    (M := fun j j' => 0 < signedArea (Q j) (Q j') (P 0))
    (fun i i' hne => by
      rcases (hP0 hne 0).lt_or_gt with h1 | h1
      · right
        rw [signedArea_swap]
        linarith
      · exact .inl h1)
    (fun i i' hne => by
      rcases (hQ0 hne 0).lt_or_gt with h1 | h1
      · right
        rw [signedArea_swap]
        linarith
      · exact .inl h1)
  have hne {i i' j : Fin 5} (h : 0 < signedArea (P i) (P i') (Q j)) : i ≠ i' := by
    rintro rfl
    simp [signedArea] at h
  have hne' {i i' j : Fin 5} (h : 0 < signedArea (Q i) (Q i') (P j)) : i ≠ i' := by
    rintro rfl
    simp [signedArea] at h
  -- `P i` and `Q j'` lie to the left of the directed line from `P k` to `Q k`
  refine (h k k).1 (segment_subset_of_six_points hX hc (p := P i) (q := Q j') (p' := P i')
    (q' := Q j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ((h' _ _).2 (hne hi).symm) ((h' _ _).2 (hne hi'))
    ((h _ _).2 (hne' hj')) ((h _ _).2 (hne' hj).symm)) rfl
  · rw [signedArea_rotate]
    exact hP1 _ hi
  · rw [← signedArea_rotate]
    exact hQ1 _ hj'
  · exact hQ1 _ hj'
  · rw [signedArea_rotate]
    exact hP1 _ hi
  · rw [signedArea_swap_right]
    exact neg_neg_of_pos (hP1 _ hi')
  · rw [← signedArea_rotate, signedArea_swap]
    exact neg_neg_of_pos (hQ1 _ hj)
  · rw [signedArea_swap]
    exact neg_neg_of_pos (hQ1 _ hj)
  · rw [signedArea_swap_right]
    exact neg_neg_of_pos (hP1 _ hi')
  · rw [signedArea_swap]
    exact neg_neg_of_pos (hP1 _ hi)
  · exact hQ1 _ hj'

end TopComb.ArtGallery
