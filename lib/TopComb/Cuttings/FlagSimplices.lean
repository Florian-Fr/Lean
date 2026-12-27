module

public import TopComb.Arrangement.FaceCounts.LowestVertices
public import TopComb.Polytopes.BottomVertexTriangulations

@[expose] public section

/-!
# Simplices of flags in a simple arrangement

Let `f k`, `k ∈ κ`, be affine forms in general position on a space of dimension `d`, and let `ℓ` be
a linear form, the height, that is not constant on any line of the arrangement. For a subset `T` of
the hyperplanes consider points `v 0, …, v n` in a closed cell of the arrangement of `T`, such that
for every `i` some hyperplane of `T` contains `v 0, …, v i`, but not `v (i + 1)`, and `v i` is the
lowest point of the smallest closed face that contains `v 0, …, v i`. For `n = d` these are the
simplices of the bottom-vertex triangulations of the cells, see
`TopComb.Cuttings.BottomVertexScheme`.

## Main definition

* `IsFlagSimplex f T ℓ v`: the conditions above.

## Main results

* `IsFlagSimplex.of_forall_mem`: **locality**. If `v` belongs to the arrangement of `T'`, all
  hyperplanes of `T'` through a point `v i` belong to `T`, and the points `v i` lie in a closed cell
  of the arrangement of `T`, then `v` belongs to the arrangement of `T`. The reason is that a point
  of a convex set is the lowest one if this holds near the point.
* `IsFlagSimplex.card_zeroIndices`: every point `v i` is a vertex, and the `d` hyperplanes through
  it belong to `T`.
* `IsFlagSimplex.card_filter_exists_le`: **at most `d (d + 3) / 2` hyperplanes contain one of the
  points** `v 0, …, v d`.
* `IsFlagSimplex.eq_of_forall`: `v` is determined by the hyperplanes that contain `v 0, …, v i` and
  not `v (i + 1)`, and the sides on which the points `v (i + 1)` lie.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  pp. 160–161.
* B. Chazelle, J. Friedman, *A deterministic view of random sampling and its use in geometry*,
  Combinatorica 10 (1990).
-/

open Module Filter Topology

namespace TopComb.Cuttings

open AffineArrangement

variable {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : κ → E →ᵃ[ℝ] ℝ}
  {T T' : Finset κ} {ℓ : E →ₗ[ℝ] ℝ} {n : ℕ} {v w : Fin (n + 1) → E}

/-- The points `v 0, …, v n` lie in a closed cell of the arrangement of the hyperplanes `f k = 0`,
`k ∈ T`, for every `i` some hyperplane contains `v 0, …, v i`, but not `v (i + 1)`, and `v i` is the
only lowest point of the smallest closed face that contains `v 0, …, v i`. -/
structure IsFlagSimplex (f : κ → E →ᵃ[ℝ] ℝ) (T : Finset κ) (ℓ : E →ₗ[ℝ] ℝ) {n : ℕ}
    (v : Fin (n + 1) → E) : Prop where
  /-- No hyperplane separates two of the points. -/
  sameSide : ∀ k ∈ T, ∀ i j, 0 ≤ f k (v i) * f k (v j)
  /-- The smallest faces that contain `v 0, …, v i` increase strictly. -/
  drop : ∀ i : Fin n, ∃ k ∈ T, (∀ j ≤ i.castSucc, f k (v j) = 0) ∧ f k (v i.succ) ≠ 0
  /-- The point `v i` is the lowest point of the face. -/
  lowest : ∀ i x, (∀ k ∈ T, ∀ j, 0 ≤ f k (v j) * f k x) →
    (∀ k ∈ T, (∀ j ≤ i, f k (v j) = 0) → f k x = 0) → x ≠ v i → ℓ (v i) < ℓ x

namespace IsFlagSimplex

/-- **Locality.** -/
theorem of_forall_mem (h : IsFlagSimplex f T' ℓ v) (hT : ∀ k ∈ T', ∀ i, f k (v i) = 0 → k ∈ T)
    (hs : ∀ k ∈ T, ∀ i j, 0 ≤ f k (v i) * f k (v j)) : IsFlagSimplex f T ℓ v where
  sameSide := hs
  drop i := by
    obtain ⟨k, hk, h1, h2⟩ := h.drop i
    exact ⟨k, hT k hk 0 (h1 0 (Fin.zero_le _)), h1, h2⟩
  lowest i x h1 h2 hx := by
    have hval : ∀ k (t : ℝ), f k (v i + t • (x - v i)) = f k (v i) + t * (f k x - f k (v i)) :=
      fun k t => by rw [map_add_smul, linear_sub]
    -- close to `v i` the segment to `x` lies in the face for the arrangement of `T'`
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k ∈ T', ∀ j, 0 ≤ f k (v j) * f k (v i + t • (x - v i)) := by
      refine (eventually_all_finset T').2 fun k hk => eventually_all.2 fun j => ?_
      by_cases h0 : f k (v i) = 0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [hval, h0, sub_zero, zero_add, mul_left_comm]
        exact mul_nonneg (le_of_lt ht) (h1 k (hT k hk i h0) j)
      · rcases eq_or_ne (f k (v j)) 0 with h3 | h3
        · exact .of_forall fun t => by rw [h3, zero_mul]
        · have h4 : 0 < f k (v j) * f k (v i) :=
            (h.sameSide k hk j i).lt_of_ne' (mul_ne_zero h3 h0)
          have h5 : Tendsto (fun t : ℝ => f k (v j) * f k (v i + t • (x - v i))) (𝓝 0)
              (𝓝 (f k (v j) * f k (v i))) := by
            simp only [hval]
            have h6 : Continuous fun t : ℝ =>
              f k (v j) * (f k (v i) + t * (f k x - f k (v i))) := by fun_prop
            simpa using h6.tendsto 0
          exact ((h5.mono_left nhdsWithin_le_nhds).eventually_const_lt h4).mono fun _ => le_of_lt
    obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
    have ht0 : 0 < t := ht0
    have h3 := h.lowest i (v i + t • (x - v i)) ht (fun k hk h4 => by
      have h5 := h4 i le_rfl
      rw [hval, h5, h2 k (hT k hk i h5) h4]
      ring) (by
        intro h4
        rw [add_eq_left, smul_eq_zero, sub_eq_zero] at h4
        exact h4.elim ht0.ne' hx)
    rw [map_add, map_smul, map_sub, smul_eq_mul, lt_add_iff_pos_right] at h3
    linarith [(mul_pos_iff_of_pos_left ht0).1 h3]

/-- At least `d` hyperplanes of `T` contain the point `v i`. -/
theorem finrank_le_card (hl : IsGenericHeight f ℓ) (h : IsFlagSimplex f T ℓ v) (i : Fin (n + 1)) :
    finrank ℝ E ≤ (T.filter fun k => f k (v i) = 0).card := by
  by_contra! hlt
  obtain ⟨u, hu, hℓ⟩ := hl _ hlt
  -- a direction in which the height decreases
  obtain ⟨u, hu, hℓ⟩ : ∃ u, (∀ k ∈ T.filter fun k => f k (v i) = 0, (f k).linear u = 0) ∧
      ℓ u < 0 := by
    rcases lt_or_gt_of_ne hℓ with h1 | h1
    · exact ⟨u, hu, h1⟩
    · exact ⟨-u, fun k hk => by rw [map_neg, hu k hk, neg_zero], by simpa using h1⟩
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k ∈ T, ∀ j, 0 ≤ f k (v j) * f k (v i + t • u) := by
    refine (eventually_all_finset T).2 fun k hk => eventually_all.2 fun j => ?_
    by_cases h0 : f k (v i) = 0
    · refine .of_forall fun t => ?_
      rw [map_add_smul, h0, hu k (Finset.mem_filter.2 ⟨hk, h0⟩), mul_zero, add_zero, mul_zero]
    · rcases eq_or_ne (f k (v j)) 0 with h3 | h3
      · exact .of_forall fun t => by rw [h3, zero_mul]
      · have h4 : 0 < f k (v j) * f k (v i) :=
          (h.sameSide k hk j i).lt_of_ne' (mul_ne_zero h3 h0)
        have h5 : Tendsto (fun t : ℝ => f k (v j) * f k (v i + t • u)) (𝓝 0)
            (𝓝 (f k (v j) * f k (v i))) := by
          simp only [map_add_smul]
          have h6 : Continuous fun t : ℝ => f k (v j) * (f k (v i) + t * (f k).linear u) := by
            fun_prop
          simpa using h6.tendsto 0
        exact ((h5.mono_left nhdsWithin_le_nhds).eventually_const_lt h4).mono fun _ => le_of_lt
  obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht0
  have h3 := h.lowest i (v i + t • u) ht (fun k hk h4 => by
    have h5 := h4 i le_rfl
    rw [map_add_smul, h5, hu k (Finset.mem_filter.2 ⟨hk, h5⟩), mul_zero, add_zero]) (by
      intro h4
      rw [add_eq_left, smul_eq_zero] at h4
      rcases h4 with h4 | h4
      · exact ht0.ne' h4
      · rw [h4, map_zero] at hℓ
        exact lt_irrefl _ hℓ)
  rw [map_add, map_smul, smul_eq_mul] at h3
  nlinarith

variable [Fintype κ]

/-- **The points `v i` are vertices**: exactly `d` hyperplanes contain `v i`. -/
theorem card_zeroIndices (hf : IsGeneralPosition f) (hl : IsGenericHeight f ℓ)
    (h : IsFlagSimplex f T ℓ v) (i : Fin (n + 1)) :
    (zeroIndices f (v i)).card = finrank ℝ E := by
  refine le_antisymm (hf.card_le mem_flat_zeroIndices) ((h.finrank_le_card hl i).trans ?_)
  exact Finset.card_le_card fun k hk => mem_zeroIndices.2 (Finset.mem_filter.1 hk).2

/-- The hyperplanes through a point `v i` belong to `T`. -/
theorem mem_of_eq_zero (hf : IsGeneralPosition f) (hl : IsGenericHeight f ℓ)
    (h : IsFlagSimplex f T ℓ v) {i : Fin (n + 1)} {k : κ} (hk : f k (v i) = 0) : k ∈ T := by
  have h1 : T.filter (fun k => f k (v i) = 0) = zeroIndices f (v i) :=
    Finset.eq_of_subset_of_card_le
      (fun k hk => mem_zeroIndices.2 (Finset.mem_filter.1 hk).2)
      ((h.card_zeroIndices hf hl i).trans_le (h.finrank_le_card hl i))
  exact (Finset.mem_filter.1 (h1 ▸ mem_zeroIndices.2 hk)).1

omit [Fintype κ] in
/-- The hyperplanes that contain `v 0, …, v i`, but not `v (i + 1)`, are different for
different `i`. -/
theorem injective_of_drop {K : Fin n → κ} (h1 : ∀ i, ∀ j ≤ i.castSucc, f (K i) (v j) = 0)
    (h2 : ∀ i : Fin n, f (K i) (v i.succ) ≠ 0) : Function.Injective K := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact h2 i (hij ▸ h1 j i.succ (Fin.succ_le_castSucc_iff.2 h))
  · exact h2 j (hij ▸ h1 i j.succ (Fin.succ_le_castSucc_iff.2 h))

/-- The hyperplanes through `v 0` are those that contain `v 0, …, v i`, but not `v (i + 1)`, for
some `i`, if `n = d`. -/
theorem exists_eq_of_eq_zero (hf : IsGeneralPosition f) (hn : finrank ℝ E = n)
    {K : Fin n → κ} (h1 : ∀ i, ∀ j ≤ i.castSucc, f (K i) (v j) = 0)
    (h2 : ∀ i : Fin n, f (K i) (v i.succ) ≠ 0) {k : κ} (hk : f k (v 0) = 0) : ∃ i, k = K i := by
  classical
  have h3 : Finset.univ.image K = zeroIndices f (v 0) := by
    refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hk
      exact mem_zeroIndices.2 (h1 i 0 (Fin.zero_le _))
    · rw [Finset.card_image_of_injective _ (injective_of_drop h1 h2), Finset.card_fin]
      exact (hf.card_le mem_flat_zeroIndices).trans_eq hn
  have h4 := mem_zeroIndices.2 hk
  rw [← h3] at h4
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h4
  exact ⟨i, hi.symm⟩

/-- **The number of hyperplanes through the vertices of a simplex** is at most `d (d + 3) / 2`. -/
theorem card_filter_exists_le (hf : IsGeneralPosition f) (hl : IsGenericHeight f ℓ)
    (hn : finrank ℝ E = n) (h : IsFlagSimplex f T ℓ v) :
    (Finset.univ.filter fun k => ∃ i, f k (v i) = 0).card ≤ n * (n + 3) / 2 := by
  classical
  choose K hK h1 h2 using h.drop
  have hinj := injective_of_drop h1 h2
  let Z : Fin (n + 1) → Finset κ := fun i => zeroIndices f (v i)
  have hZ : ∀ i, (Z i).card = n := fun i => (h.card_zeroIndices hf hl i).trans hn
  have h3 : ∀ i : Fin (n + 1), (Z i \ Z 0).card ≤ i := by
    intro i
    let A : Finset κ := (Finset.univ.filter fun m : Fin n => (i : ℕ) ≤ m).image K
    have hA : A ⊆ Z i ∩ Z 0 := by
      intro k hk
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hk
      have hm := (Finset.mem_filter.1 hm).2
      exact Finset.mem_inter.2 ⟨mem_zeroIndices.2 (h1 m i hm),
        mem_zeroIndices.2 (h1 m 0 (Fin.zero_le _))⟩
    have hAc : A.card = n - i := by
      rw [Finset.card_image_of_injective _ hinj]
      have h4 : (Finset.univ.filter fun m : Fin n => (i : ℕ) ≤ m) =
          Finset.univ \ Finset.univ.filter fun m : Fin n => (m : ℕ) < i := by
        ext m
        simp
      rw [h4, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_fin,
        Fin.card_filter_val_lt, min_eq_right (Nat.lt_succ_iff.1 i.2)]
    have h5 := Finset.card_le_card hA
    have h6 := Finset.card_sdiff_add_card_inter (Z i) (Z 0)
    have h7 := hZ i
    have h8 := Nat.lt_succ_iff.1 i.2
    omega
  have h4 : (Finset.univ.filter fun k => ∃ i, f k (v i) = 0) ⊆
      Z 0 ∪ Finset.univ.biUnion fun i : Fin n => Z i.succ \ Z 0 := by
    intro k hk
    obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hk).2
    by_cases h0 : k ∈ Z 0
    · exact Finset.mem_union_left _ h0
    · refine Finset.mem_union_right _ ?_
      have hi' : k ∈ Z i := mem_zeroIndices.2 hi
      have hne : i ≠ 0 := fun h => h0 (h ▸ hi')
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hne
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_sdiff.2 ⟨hi', h0⟩⟩
  have h5 : ∑ i : Fin n, ((i : ℕ) + 1) = n * (n + 1) / 2 := by
    have h6 := Finset.sum_range_id_mul_two (n + 1)
    rw [Finset.sum_range_succ', add_zero, Nat.add_sub_cancel, mul_comm (n + 1)] at h6
    rw [Fin.sum_univ_eq_sum_range fun i => i + 1]
    omega
  calc _ ≤ _ := Finset.card_le_card h4
    _ ≤ (Z 0).card + ∑ i : Fin n, (Z i.succ \ Z 0).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    _ ≤ n + ∑ i : Fin n, ((i : ℕ) + 1) :=
      Nat.add_le_add (hZ 0).le (Finset.sum_le_sum fun i _ => by simpa using h3 i.succ)
    _ = n * (n + 3) / 2 := by
      rw [h5, show n * (n + 3) = n * (n + 1) + n * 2 by ring, Nat.add_mul_div_right _ _ two_pos,
        add_comm]

/-- **A simplex is determined by a flag of faces**, that is, by hyperplanes `K i` that contain
`v 0, …, v i`, but not `v (i + 1)`, together with the sides of the points `v (i + 1)`. -/
theorem eq_of_forall [FiniteDimensional ℝ E] (hf : IsGeneralPosition f) (hl : IsGenericHeight f ℓ)
    (hn : finrank ℝ E = n) (hv : IsFlagSimplex f T ℓ v) (hw : IsFlagSimplex f T ℓ w)
    {K : Fin n → κ} (h1 : ∀ i, ∀ j ≤ i.castSucc, f (K i) (v j) = 0)
    (h1' : ∀ i, ∀ j ≤ i.castSucc, f (K i) (w j) = 0)
    (h2 : ∀ i : Fin n, 0 < f (K i) (v i.succ) * f (K i) (w i.succ)) : v = w := by
  have h3 : ∀ i : Fin n, f (K i) (v i.succ) ≠ 0 := fun i h => by simpa [h] using h2 i
  have h3' : ∀ i : Fin n, f (K i) (w i.succ) ≠ 0 := fun i h => by simpa [h] using h2 i
  have h0 : v 0 = w 0 := hf.eq_of_zeroIndices (hv.card_zeroIndices hf hl 0) fun k hk => by
    obtain ⟨i, rfl⟩ := exists_eq_of_eq_zero hf hn h1 h3 hk
    exact h1' i 0 (Fin.zero_le _)
  -- the same hyperplanes contain the first points of `v` and of `w`
  have key : ∀ {v w : Fin (n + 1) → E}, (∀ i, ∀ j ≤ i.castSucc, f (K i) (v j) = 0) →
      (∀ i, ∀ j ≤ i.castSucc, f (K i) (w j) = 0) → (∀ i : Fin n, f (K i) (v i.succ) ≠ 0) →
      ∀ k i, (∀ j ≤ i, f k (v j) = 0) → ∀ j ≤ i, f k (w j) = 0 := by
    intro v w h1 h1' h3 k i h j hj
    obtain ⟨m, rfl⟩ := exists_eq_of_eq_zero hf hn h1 h3 (h 0 (Fin.zero_le _))
    refine h1' m j (hj.trans ?_)
    by_contra hlt
    exact h3 m (h m.succ (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hlt)))
  -- the points of `v` and of `w` lie in the same cell
  have hside : ∀ k ∈ T, ∀ i j, 0 ≤ f k (v i) * f k (w j) := by
    intro k hk i j
    have aux : ∀ a b c d : ℝ, 0 < a * b → 0 ≤ a * c → 0 ≤ b * d → 0 ≤ c * d := by
      intro a b c d hab hac hbd
      by_contra! hcd
      nlinarith [mul_nonneg hac hbd, mul_pos_of_neg_of_neg (neg_neg_of_pos hab) hcd]
    by_cases hk0 : f k (v 0) = 0
    · obtain ⟨m, rfl⟩ := exists_eq_of_eq_zero hf hn h1 h3 hk0
      exact aux _ _ _ _ (h2 m) (hv.sameSide _ hk _ _) (hw.sameSide _ hk _ _)
    · refine aux (f k (v 0)) (f k (w 0)) _ _ ?_ (hv.sameSide _ hk _ _) (hw.sameSide _ hk _ _)
      rw [← h0]
      exact mul_self_pos.2 hk0
  funext i
  by_contra hne
  have h4 := hv.lowest i (w i) (fun k hk j => hside k hk j i)
    (fun k _ h => key h1 h1' h3 k i h i le_rfl) (Ne.symm hne)
  have h5 := hw.lowest i (v i) (fun k hk j => by rw [mul_comm]; exact hside k hk i j)
    (fun k _ h => key h1' h1 h3' k i h i le_rfl) hne
  exact lt_asymm h4 h5

omit [Fintype κ] in
/-- The points are affinely independent. -/
theorem affineIndependent (h : IsFlagSimplex f T ℓ v) : AffineIndependent ℝ v := by
  obtain ⟨-, hd, -⟩ := h
  induction n with
  | zero =>
    have : Subsingleton (Fin (0 + 1)) := ⟨fun i j => Fin.ext (by omega)⟩
    exact affineIndependent_of_subsingleton ℝ v
  | succ n ih =>
    refine Polytopes.affineIndependent_of_init (ih (v := Fin.init v) fun i => ?_) fun h => ?_
    · obtain ⟨k, hk, h1, h2⟩ := hd i.castSucc
      exact ⟨k, hk, fun j hj => h1 j.castSucc (Fin.castSucc_le_castSucc_iff.2 hj), h2⟩
    · obtain ⟨k, -, h1, h2⟩ := hd (Fin.last n)
      refine h2 ?_
      have h3 : affineSpan ℝ (Set.range (Fin.init v : Fin (n + 1) → E)) ≤ hyperplane (f k) := by
        rw [affineSpan_le]
        rintro _ ⟨j, rfl⟩
        exact mem_hyperplane.2 (h1 j.castSucc (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last j)))
      exact mem_hyperplane.1 (h3 h)

end IsFlagSimplex

end TopComb.Cuttings
