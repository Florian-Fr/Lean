module

public import TopComb.HomPlus.CriticalPictures

/-!
# Signs in the complex of arc pictures

A full arc picture with `t` arcs and `m - t - 1` vertices has exactly one gap `{w, w + 1}` with two
vertices. It is a face of two pictures with `m - t` vertices, and this file compares the two
incidence numbers.

* `JoinComplex.arcIncidence_add_right`, `JoinComplex.arcIncidence_add_left`: the incidence numbers
  for the addition of `w` and of `w + 1`.
* `JoinComplex.arcWeight`: weights `1, -1` of the pictures with `m - t` vertices.
* `JoinComplex.sum_arcWeight_mul_arcIncidence`: the weighted sum of the two incidence numbers is
  zero if the gap is not `{m - 1, 0}`. For this gap it is `±(1 - (-1)^{(m + t + 1) (n + 1)})`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.6.3, pp. 372–373.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.JoinComplex

variable {m : ℕ} [NeZero m] {n t s : ℕ} {i j : ArcPicture m} {w : Fin m}

/-- The sign `(-1)^{arcSign n S V}` is determined by one comparison of cocycles with integral
coefficients. -/
theorem neg_one_pow_arcSign (hm : 3 ≤ m) (hn : 3 ≤ n) (hS : insert w i.verts ≠ univ)
    (hcard : #(i.reps.image (arcRoot (insert w i.verts))) = #i.reps)
    (h : ∀ ω : Fin n, ω.val + 1 = n → Cohomologous (cyclePlus m (Fin n)) (insert w i.verts)
      (arcCochain (cyclePlus m (Fin n)) (insert w i.verts) ω i.reps (1 : ℤ))
      ((-1 : ℤ) ^ s • arcCochain (cyclePlus m (Fin n)) (insert w i.verts) ω
        (i.reps.image (arcRoot (insert w i.verts))) (1 : ℤ))) :
    (-1 : ℤ) ^ arcSign n (insert w i.verts) i.reps = (-1) ^ s := by
  let ω : Fin n := ⟨n - 1, by omega⟩
  have hω : ω.val + 1 = n := Nat.sub_add_cancel (by omega)
  set T := insert w i.verts with hT
  set Q := i.reps.image (arcRoot T) with hQ
  have hex : ∃ s : ℕ, ∀ ω : Fin n, ω.val + 1 = n → ∀ (M : Type) [AddCommGroup M] (x : M),
      Cohomologous (cyclePlus m (Fin n)) T (arcCochain (cyclePlus m (Fin n)) T ω i.reps x)
        ((-1 : ℤ) ^ s • arcCochain (cyclePlus m (Fin n)) T ω Q x) := by
    obtain ⟨s, hs⟩ := (cohomologous_image_arcRoot.{0} (by omega) hn hω hS i.reps_subset).2 hcard
    refine ⟨s, fun ω' hω' => ?_⟩
    obtain rfl : ω' = ω := Fin.ext (by omega)
    exact hs
  have h₁ := hex.choose_spec ω hω ℤ 1
  have hsign : arcSign n T i.reps = hex.choose := dite_eq_left hex
  rw [← hsign] at h₁
  obtain ⟨g, hg, h₂⟩ := h₁.symm.trans (h ω hω)
  have hQs : Q ⊆ leftEnds T := (i.add w hS).reps_subset
  have h₃ := (hasArcBasis_cyclePlus ℤ ω hm (by rwa [Fintype.card_fin]) hS).2
    (fun Q' => if Q' = Q then (-1) ^ arcSign n T i.reps - (-1) ^ s else 0) g hg (by
      rw [sum_eq_single_of_mem Q (mem_powerset.2 hQs) fun Q' _ hne => by
        rw [ite_eq_right hne, map_zero], ite_eq_left rfl]
      have e : ∀ z : ℤ, arcCochain (cyclePlus m (Fin n)) T ω Q z =
          z • arcCochain (cyclePlus m (Fin n)) T ω Q (1 : ℤ) := fun z => by
        rw [← map_zsmul, smul_eq_mul, mul_one]
      rw [e, sub_smul, h₂, add_sub_cancel_left]) Q (mem_powerset.2 hQs)
  rw [ite_eq_left rfl] at h₃
  exact sub_eq_zero.1 h₃

/-- The incidence number for the addition of the first vertex of a gap with two vertices. -/
theorem arcIncidence_add_right (hm : 3 ≤ m) (hn : 3 ≤ n) (hS : insert w i.verts ≠ univ)
    (hw : w ∉ i.verts) (h₂ : w + 1 ∉ i.verts) :
    IsEnlargement (i.add w hS) i w ∧
      arcIncidence n (i.add w hS) i = (-1) ^ enlargeExponent n i.verts i.reps w := by
  have hfix : i.reps.image (arcRoot (insert w i.verts)) = i.reps :=
    (image_congr fun v hv => arcRoot_of_notMem fun h => (mem_insert.1 h).elim (fun h' => h₂ (by
      rw [← h', sub_add_cancel]
      exact leftEnds_subset _ (i.reps_subset hv)))
      (mem_leftEnds.1 (i.reps_subset hv)).2.1).trans image_id'
  have h : IsEnlargement (i.add w hS) i w := ⟨hw, rfl, rfl, congrArg card hfix⟩
  refine ⟨h, ?_⟩
  rw [arcIncidence_eq h, pow_add]
  have h₃ := neg_one_pow_arcSign (s := 0) hm hn hS (congrArg card hfix) fun ω _ => by
    rw [hfix, pow_zero, one_smul]
    exact .refl _
  rw [show arcSign n (i.add w hS).verts i.reps = arcSign n (insert w i.verts) i.reps from rfl, h₃,
    pow_zero, mul_one]

/-- The incidence number for the addition of the second vertex of a gap with two vertices, if the
next arc is marked. -/
theorem arcIncidence_add_left (hm : 3 ≤ m) (hn : 3 ≤ n) (hS : insert w i.verts ≠ univ)
    (hw : w ∉ i.verts) (h₁ : w - 1 ∉ i.verts) (h₂ : w + 1 ∈ i.reps) :
    IsEnlargement (i.add w hS) i w ∧
      arcIncidence n (i.add w hS) i = (-1) ^ (enlargeExponent n i.verts i.reps w +
        moveExponent n (insert w i.verts) (i.reps.erase (w + 1)) (w + 1)) := by
  have hcard := card_image_arcRoot hS hw h₁ i.reps_subset
  have h : IsEnlargement (i.add w hS) i w := ⟨hw, rfl, rfl, hcard⟩
  refine ⟨h, ?_⟩
  set Q := i.reps.erase (w + 1) with hQ
  have hrepsS : i.reps ⊆ i.verts := i.reps_subset.trans (leftEnds_subset _)
  have hVQ : insert (w + 1) Q = i.reps := insert_erase h₂
  have hw1 : w - 1 ∉ insert w i.verts := fun h => (mem_insert.1 h).elim
    (fun h => fin_sub_one_ne (by omega) w h) h₁
  have himage : i.reps.image (arcRoot (insert w i.verts)) = insert w Q := by
    rw [← hVQ, image_insert, arcRoot_of_mem hS (by
      rw [add_sub_cancel_right]
      exact mem_insert_self _ _), add_sub_cancel_right, arcRoot_of_notMem hw1]
    congr 1
    refine (image_congr fun v hv => ?_).trans image_id'
    refine arcRoot_of_notMem fun h => (mem_insert.1 h).elim (fun h' => ?_)
      (mem_leftEnds.1 (i.reps_subset (mem_of_mem_erase hv))).2.1
    exact ne_of_mem_erase hv (by rw [← h', sub_add_cancel])
  have hsign := neg_one_pow_arcSign (s := moveExponent n (insert w i.verts) Q (w + 1)) hm hn hS
      hcard
    fun ω hω => by
      have h₃ := cohomologous_arcCochain_sub_one (S := insert w i.verts) (Q := Q) (v := w + 1)
        (by omega) hn hω (mem_insert_of_mem (hrepsS h₂)) (by
          rw [add_sub_cancel_right]
          exact mem_insert_self _ _) (notMem_erase _ _) (by
          rw [add_sub_cancel_right]
          exact fun h => hw (hrepsS (mem_of_mem_erase h))) (fun u hu => Or.inr (mem_insert_of_mem
            (mem_leftEnds.1 (i.reps_subset (mem_of_mem_erase hu))).2.2)) (1 : ℤ)
      rwa [hVQ, add_sub_cancel_right, ← himage] at h₃
  rw [arcIncidence_eq h, pow_add, pow_add]
  exact congrArg _ hsign

/-! ### The weights -/

theorem enlargeExponent_zero (n : ℕ) (S Q : Finset (Fin m)) : enlargeExponent n S Q 0 = 0 := by
  have h : ∀ T : Finset (Fin m), #{u ∈ T | u < 0} = 0 := fun T => by
    rw [card_eq_zero]
    exact filter_eq_empty_iff.2 fun u _ => not_lt.2 (Fin.zero_le u)
  rw [enlargeExponent, h, h, mul_zero, add_zero]

variable {S Q : Finset (Fin m)}

theorem lt_last_iff (hm : 2 ≤ m) {u : Fin m} : u < 0 - 1 ↔ u ≠ 0 - 1 := by
  refine ⟨ne_of_lt, fun h => ?_⟩
  have h₁ := val_zero_sub_one hm
  have h₂ : u.val ≠ (0 - 1 : Fin m).val := fun h' => h (Fin.ext h')
  rw [Fin.lt_def]
  omega

theorem enlargeExponent_last (hm : 2 ≤ m) (hQ : Q ⊆ S) (h : 0 - 1 ∉ S) :
    enlargeExponent n S Q (0 - 1) = #S + n * #Q := by
  have h' : ∀ T ⊆ S, #{u ∈ T | u < 0 - 1} = #T := fun T hT => by
    rw [filter_eq_self.2]
    exact fun u hu => (lt_last_iff hm).2 fun hu' => h (hu' ▸ hT hu)
  rw [enlargeExponent, h' S subset_rfl, h' Q hQ]

theorem enlargeExponent_add_one (hm : 2 ≤ m) (hQ : Q ⊆ S) (hw : w ∉ S) (hw0 : w + 1 ≠ 0) :
    enlargeExponent n S Q (w + 1) = enlargeExponent n S Q w := by
  have hval : (w + 1).val = w.val + 1 := by
    have h := val_add_one' hm w
    split_ifs at h
    · exact absurd (Fin.ext (by rw [h]; simp)) hw0
    · exact h
  have h' : ∀ T ⊆ S, ({u ∈ T | u < w + 1} : Finset (Fin m)) = {u ∈ T | u < w} := fun T hT => by
    refine filter_congr fun u hu => ?_
    have hne : u.val ≠ w.val := fun h => hw (Fin.ext h ▸ hT hu)
    rw [Fin.lt_def, Fin.lt_def]
    omega
  rw [enlargeExponent, enlargeExponent, h' S subset_rfl, h' Q hQ]

/-- The number of vertices between the vertices `0` and `m - 1` of the cycle. -/
theorem sizeBetween_last (hn : 2 ≤ n) (hm : 2 ≤ m) (hQ : Q ⊆ S) (h0 : 0 ∈ Q) (h : 0 - 1 ∉ S) :
    sizeBetween n (insert (0 - 1) S) (Q.erase 0) 0 (0 - 1) = #S - 1 + (n - 2) * (#Q - 1) := by
  have h₁ : ∀ T ⊆ S, 0 ∈ T → #{u ∈ ({u | 0 < u ∧ u < 0 - 1} : Finset (Fin m)) | u ∈ T} = #T - 1 :=
      by
    intro T hT h0T
    rw [← card_erase_of_mem h0T]
    congr 1
    ext u
    rw [mem_filter, mem_filter, mem_erase, and_iff_right (mem_univ u), Fin.pos_iff_ne_zero,
      lt_last_iff hm]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h' => ⟨⟨h'.1, fun hu => h (hu ▸ hT h'.2)⟩, h'.2⟩⟩
  rw [← h₁ S subset_rfl (hQ h0), ← h₁ Q hQ h0, card_filter, card_filter, mul_sum, ← sum_add_distrib,
    sizeBetween]
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨hu₁, hu₂⟩ := (mem_filter.1 hu).2
  have hu0 : u ≠ 0 := (Fin.pos_iff_ne_zero).1 hu₁
  have e₁ : u ∈ Q.erase 0 ↔ u ∈ Q := by rw [mem_erase, and_iff_right hu0]
  have e₂ : u ∈ insert (0 - 1) S ↔ u ∈ S := by rw [mem_insert, or_iff_right hu₂.ne]
  rw [if_congr e₁ rfl (if_congr e₂ rfl rfl)]
  by_cases hq : u ∈ Q
  · rw [ite_eq_left hq, ite_eq_left (hQ hq), ite_eq_left hq]
    omega
  · rw [ite_eq_right hq, ite_eq_right hq, mul_zero, add_zero]

open scoped Classical in
/-- The weight of an arc picture without gaps with two vertices: it is `(-1)^{n (m + 1)}` if the
last vertex of the cycle does not belong to the picture, and `1` otherwise. -/
def arcWeight (n : ℕ) (j : ArcPicture m) : ℤ :=
  if 0 - 1 ∉ j.verts then (-1) ^ (n * (m + 1)) else 1

/-- A full picture with `t` arcs and `m - t - 1` vertices has exactly one gap `{w, w + 1}` with two
vertices. -/
theorem ArcPicture.IsFull.exists_gap (hi : i.IsFull) (h : #i.verts + #i.reps + 1 = m) :
    ∃ w, w ∉ i.verts ∧ w - 1 ∈ i.verts ∧ w + 1 ∉ i.verts ∧
      ∀ y, y ∉ i.verts → y - 1 ∉ i.verts → y = w + 1 := by
  obtain ⟨-, hT⟩ := ArcPicture.isFull_iff.1 hi
  have h₁ : #{x ∈ i.vertsᶜ | ¬ x - 1 ∈ i.verts} = 1 := by
    have h₂ := card_filter_add_card_filter_not (s := i.vertsᶜ) (fun x => x - 1 ∈ i.verts)
    have h₃ : ({x ∈ i.vertsᶜ | x - 1 ∈ i.verts} : Finset (Fin m)) = gapStarts i.verts := by
      ext x
      rw [mem_filter, mem_compl, mem_gapStarts]
    rw [h₃, hi.card_gapStarts, card_compl, Fintype.card_fin] at h₂
    omega
  obtain ⟨z, hz⟩ := card_eq_one.1 h₁
  have hz' : ∀ y, y ∉ i.verts → y - 1 ∉ i.verts → y = z := fun y hy hy' =>
    mem_singleton.1 (hz ▸ mem_filter.2 ⟨mem_compl.2 hy, hy'⟩)
  obtain ⟨hz₁, hz₂⟩ := mem_filter.1 (hz ▸ mem_singleton_self z :
    z ∈ ({x ∈ i.vertsᶜ | ¬ x - 1 ∈ i.verts} : Finset (Fin m)))
  rw [mem_compl] at hz₁
  refine ⟨z - 1, hz₂, hT.sub_one_mem (by rwa [sub_add_cancel]), by rwa [sub_add_cancel], ?_⟩
  rwa [sub_add_cancel]

theorem even_weight_iff (l a b : ℕ) :
    Even ((l + 2) * (b + l * a)) ↔ Even ((l + 2) * (b + 1 + (a + 1) + 1 + 1)) := by
  by_cases h₁ : Even l <;> by_cases h₂ : Even a <;> by_cases h₃ : Even b <;>
    simp [Nat.even_add, Nat.even_mul, h₁, h₂, h₃]

/-- **The weighted sum of the incidence numbers** for a full picture with `t` arcs and one gap with
two vertices. It is zero if this gap is not `{m - 1, 0}`. -/
theorem sum_arcWeight_mul_arcIncidence (hm : 3 ≤ m) (hn : 3 ≤ n) (hi : i.IsFull)
    (ht : #i.reps = t) (h : #i.verts + t + 1 = m) :
    ∑ j, arcWeight n j * arcIncidence n j i =
      if (0 - 1 ∉ i.verts ∧ (0 : Fin m) ∉ i.verts) then
        -(-1) ^ (n * (m + 1)) * (1 - (-1) ^ ((m + t + 1) * (n + 1))) else 0 := by
  subst ht
  have hm2 : 2 ≤ m := by omega
  obtain ⟨hV, hT⟩ := ArcPicture.isFull_iff.1 hi
  obtain ⟨w, hw, hw₁, hw₂, huniq⟩ := hi.exists_gap h
  have hw₃ : w + 1 + 1 ∈ i.reps := by
    rw [hV, mem_leftEnds, add_sub_cancel_right]
    have h₁ : w + 1 + 1 ∈ i.verts := hT.add_one_mem (by rwa [add_sub_cancel_right])
    exact ⟨h₁, hw₂, hT.add_one_mem (by rwa [add_sub_cancel_right])⟩
  have hS₀ : insert w i.verts ≠ univ := fun h' =>
    (mem_insert.1 (h' ▸ mem_univ (w + 1))).elim (fin_add_one_ne hm2 w) hw₂
  have hS₁ : insert (w + 1) i.verts ≠ univ := fun h' =>
    (mem_insert.1 (h' ▸ mem_univ w)).elim (fun h => fin_add_one_ne hm2 w h.symm) hw
  obtain ⟨h₀, e₀⟩ := arcIncidence_add_right (n := n) hm hn hS₀ hw hw₂
  obtain ⟨h₁, e₁⟩ := arcIncidence_add_left (n := n) hm hn hS₁ hw₂ (by rwa [add_sub_cancel_right])
      hw₃
  have hne : i.add w hS₀ ≠ i.add (w + 1) hS₁ := fun h' => by
    have : w ∈ (i.add (w + 1) hS₁).verts := h' ▸ mem_insert_self _ _
    exact (mem_insert.1 this).elim (fun h => fin_add_one_ne hm2 w h.symm) hw
  rw [Fintype.sum_eq_add _ _ hne, e₀, e₁]
  swap
  · rintro j ⟨hj₀, hj₁⟩
    by_cases hj : ∃ y, IsEnlargement j i y
    · exfalso
      obtain ⟨y, hy⟩ := hj
      have hyj : ∀ (z : Fin m) (hz : insert z i.verts ≠ univ), IsEnlargement (i.add z hz) i z →
          y = z → j = i.add z hz := by
        rintro z hz hzi rfl
        refine ArcPicture.ext_iff'.2 ⟨hy.2.1.symm, ?_⟩
        rw [← hy.2.2.1, ← hy.2.1]
        rfl
      have hnot := hy.not_both hi
      by_cases hy1 : y - 1 ∈ i.verts
      · have hy2 : y + 1 ∉ i.verts := fun h => hnot ⟨hy1, h⟩
        refine hj₀ (hyj w hS₀ h₀ ?_)
        exact add_right_cancel (huniq (y + 1) hy2 (by rw [add_sub_cancel_right]; exact hy.1))
      · exact hj₁ (hyj (w + 1) hS₁ h₁ (huniq y hy.1 hy1))
    · rw [arcIncidence_eq_zero (not_exists.1 hj), mul_zero]
  have hsum : i.reps ⊆ i.verts := i.reps_subset.trans (leftEnds_subset _)
  have hv₀ : 0 - 1 ∉ (i.add w hS₀).verts ↔ 0 - 1 ≠ w ∧ 0 - 1 ∉ i.verts := by
    change 0 - 1 ∉ insert w i.verts ↔ _
    rw [mem_insert, not_or]
  have hv₁ : 0 - 1 ∉ (i.add (w + 1) hS₁).verts ↔ 0 - 1 ≠ w + 1 ∧ 0 - 1 ∉ i.verts := by
    change 0 - 1 ∉ insert (w + 1) i.verts ↔ _
    rw [mem_insert, not_or]
  rw [arcWeight, arcWeight, if_congr hv₀ rfl rfl, if_congr hv₁ rfl rfl]
  by_cases hw0 : w + 1 = 0
  · -- the gap `{m - 1, 0}`
    have hwl : 0 - 1 = w := by rw [← hw0, add_sub_cancel_right]
    have h2 : w + 1 + 1 ≠ 0 := fun h => fin_one_ne_zero hm2 (by rwa [hw0, zero_add] at h)
    have hwS : 0 - 1 ∉ i.verts := hwl.symm ▸ hw
    have hwl' : 0 - 1 ≠ w + 1 := fun h => fin_add_one_ne hm2 w (h.symm.trans hwl)
    rw [ite_eq_right fun h => h.1 hwl, ite_eq_left ⟨hwl', hwS⟩, ite_eq_left ⟨hwS, hw0 ▸ hw₂⟩,
      moveExponent, ite_eq_right h2, hw0, enlargeExponent_zero, ← hwl,
      enlargeExponent_last hm2 hsum hwS]
    · obtain ⟨s, hs⟩ : ∃ s, s = #i.verts := ⟨_, rfl⟩
      obtain ⟨t, ht⟩ : ∃ t, t = #i.reps := ⟨_, rfl⟩
      rw [← hs, ← ht] at h ⊢
      have e : (-1 : ℤ) ^ (n * (m + 1)) * (-1) ^ ((m + t + 1) * (n + 1)) = (-1) ^ (s + n * t) := by
        rw [← pow_add]
        refine neg_one_pow_congr ?_
        have : n * (m + 1) + (m + t + 1) * (n + 1) =
            s + n * t + 2 * (n * s + 2 * n + n * t + t + 1) := by
          rw [← h]
          ring
        rw [this]
        simp only [Nat.even_iff]
        omega
      rw [mul_sub, mul_one, neg_mul, e]
      ring
  · have hcond : ¬ (0 - 1 ∉ i.verts ∧ (0 : Fin m) ∉ i.verts) := fun h' =>
      hw0 (huniq 0 h'.2 h'.1).symm
    have hw0' : 0 - 1 ≠ w := fun h => hw0 (by rw [← h, sub_add_cancel])
    rw [ite_eq_right hcond, enlargeExponent_add_one hm2 hsum hw hw0, moveExponent]
    by_cases hw1 : w + 1 + 1 = 0
    · -- the gap `{m - 2, m - 1}`
      have hwl : 0 - 1 = w + 1 := by rw [← hw1, add_sub_cancel_right]
      rw [ite_eq_left ⟨hw0', hwl.symm ▸ hw₂⟩, ite_eq_right fun h => h.1 hwl, ite_eq_left hw1,
        one_mul,
        hw1]
      rw [hw1] at hw₃
      have hB := sizeBetween_last (n := n) (by omega) hm2 hsum hw₃ (hwl.symm ▸ hw₂)
      rw [← hwl]
      have e : (-1 : ℤ) ^ (n * sizeBetween n (insert (0 - 1) i.verts) (i.reps.erase 0) 0 (0 - 1)) =
          (-1) ^ (n * (m + 1)) := by
        refine neg_one_pow_congr ?_
        have h₂ : 0 < #i.reps := card_pos.2 ⟨0, hw₃⟩
        have h₃ : 0 < #i.verts := card_pos.2 ⟨0, hsum hw₃⟩
        obtain ⟨l, rfl⟩ : ∃ l, n = l + 2 := ⟨n - 2, by omega⟩
        obtain ⟨a, ha⟩ : ∃ a, #i.reps = a + 1 := ⟨#i.reps - 1, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, #i.verts = b + 1 := ⟨#i.verts - 1, by omega⟩
        rw [ha, hb] at hB h
        rw [hB, ← h, show l + 2 - 2 = l by omega, show b + 1 - 1 = b by omega,
          show a + 1 - 1 = a by omega]
        exact even_weight_iff l a b
      rw [pow_add _ _ (_ + 1), pow_add _ _ 1, e]
      ring
    · -- the other gaps
      have hw1' : 0 - 1 ≠ w + 1 := fun h => hw1 (by rw [← h, sub_add_cancel])
      rw [ite_eq_right hw1]
      by_cases hlast : 0 - 1 ∈ i.verts
      · rw [ite_eq_right fun h => h.2 hlast, ite_eq_right fun h => h.2 hlast]
        ring
      · rw [ite_eq_left ⟨hw0', hlast⟩, ite_eq_left ⟨hw1', hlast⟩]
        ring

end TopComb.JoinComplex
