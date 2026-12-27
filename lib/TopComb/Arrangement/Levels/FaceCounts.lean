module

public import TopComb.Arrangement.Levels.VertexCounts

/-!
# The number of faces of level at most `k`

An arrangement of `n ≥ 1` nonvertical hyperplanes in dimension `d` has at most
`6 · 3 ^ d n ^ ⌊d/2⌋ (k + 1) ^ ⌈d/2⌉` faces of level at most `k`, where faces of all dimensions are
counted. In a simple arrangement of at least `d` hyperplanes every closed face contains a vertex,
the level of this vertex is at most the level of the face, and a vertex belongs to `3 ^ d` closed
faces.

## Main results

* `AffineArrangement.IsGeneralPosition.exists_vertex_mem_closedFace`: every closed face of a simple
  arrangement of at least `d` hyperplanes contains a vertex.
* `AffineArrangement.IsGeneralPosition.ncard_faces_closedFace_le`: a vertex belongs to at most
  `3 ^ d` closed faces.
* `AffineArrangement.IsNonvertical.ncard_faces_level_le`: **the bound for all faces**, with a
  binomial coefficient, for `n ≥ d`; `AffineArrangement.IsNonvertical.ncard_faces_level_le_pow`: the
  bound with powers, for `n ≥ 1`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.3.
-/

@[expose] public section

open Module

namespace TopComb.AffineArrangement

variable {ι K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [Fintype ι] {f : ι → V →ᵃ[K] K} {u v x : V} {σ : ι → SignType}

namespace IsGeneralPosition

/-- From a point of a closed face that is not a vertex one can move to a point of the closed face on
more hyperplanes. -/
private theorem exists_more_zeros [FiniteDimensional K V] (hf : IsGeneralPosition f)
    (hn : finrank K V ≤ Fintype.card ι) (hx : x ∈ closedFace f σ)
    (hd : (zeroIndices f x).card < finrank K V) :
    ∃ y ∈ closedFace f σ, (zeroIndices f x).card < (zeroIndices f y).card := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, i ∉ zeroIndices f x := by
    by_contra! h
    rw [Finset.eq_univ_of_forall h, Finset.card_univ] at hd
    omega
  have hix : f i x ≠ 0 := fun h => hi (mem_zeroIndices.2 h)
  obtain ⟨v, hv⟩ := exists_forall_linear_eq (hf.linearIndepOn (t := insert i (zeroIndices f x)) (by
    rw [Finset.card_insert_of_notMem hi]
    omega)) (Pi.single i (-f i x))
  have hvi : (f i).linear v = -f i x := by
    rw [hv i (Finset.mem_insert_self _ _), Pi.single_eq_same]
  have hv0 : ∀ j ∈ zeroIndices f x, (f j).linear v = 0 := fun j hj => by
    rw [hv j (Finset.mem_insert_of_mem hj), Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj hi)]
  rw [mem_closedFace_iff] at hx
  -- the hyperplanes that are met in the direction `v`
  let A : Finset ι := Finset.univ.filter fun j => f j x * (f j).linear v < 0
  have hneg : ∀ j ∈ A, f j x * (f j).linear v < 0 := fun j hj => by simpa [A] using hj
  have hiA : i ∈ A := by
    rw [Finset.mem_filter_univ, hvi, mul_neg, neg_lt_zero]
    exact mul_self_pos.2 hix
  obtain ⟨j, hj, hmin⟩ := A.exists_min_image (fun j => -f j x / (f j).linear v) ⟨i, hiA⟩
  have hpos : ∀ j ∈ A, 0 < -f j x / (f j).linear v := fun j hj => by
    have h1 := hneg j hj
    have h2 : (f j).linear v ≠ 0 := fun h => by simp [h] at h1
    rw [show -f j x / (f j).linear v =
      -(f j x * (f j).linear v) / ((f j).linear v * (f j).linear v) by field_simp]
    exact div_pos (by linarith) (mul_self_pos.2 h2)
  set t : K := -f j x / (f j).linear v with ht
  have hlj : (f j).linear v ≠ 0 := fun h => by simpa [h] using hneg j hj
  have hjx : f j x ≠ 0 := fun h => by simpa [h] using hneg j hj
  refine ⟨x + t • v, mem_closedFace_iff.2 fun m hm => ?_, Finset.card_lt_card ?_⟩
  · by_cases h0 : f m x = 0
    · rw [map_add_smul, h0, hv0 m (mem_zeroIndices.2 h0), mul_zero, add_zero] at hm
      exact absurd rfl hm
    · rw [← hx m h0]
      by_cases hmA : m ∈ A
      · have h2 := hpos m hmA
        have h3 : (f m).linear v ≠ 0 := fun h => by simpa [h] using hneg m hmA
        have h4 : f m (x + t • v) = f m x * (1 - t / (-f m x / (f m).linear v)) := by
          rw [map_add_smul]
          field_simp
          ring
        have h5 := sub_nonneg.2 ((div_le_one h2).2 (hmin m hmA))
        have h6 : 1 - t / (-f m x / (f m).linear v) ≠ 0 := fun h => hm (by rw [h4, h, mul_zero])
        rw [h4, sign_mul, sign_pos (lt_of_le_of_ne h5 h6.symm), mul_one]
      · have h1 : 0 ≤ f m x * (f m).linear v := by simpa [A] using hmA
        rw [map_add_smul]
        refine sign_add_of_mul_nonneg h0 ?_
        rw [mul_left_comm]
        refine mul_nonneg (hpos j hj).le ?_
        rcases lt_or_gt_of_ne h0 with h | h
        · rw [sign_neg h, SignType.coe_neg_one, neg_one_mul, neg_nonneg]
          exact nonpos_of_mul_nonneg_right h1 h
        · rw [sign_pos h, SignType.coe_one, one_mul]
          exact nonneg_of_mul_nonneg_right h1 h
  · refine Finset.ssubset_iff_of_subset (fun m hm => ?_) |>.2 ⟨j, mem_zeroIndices.2 ?_, fun h =>
      hjx (mem_zeroIndices.1 h)⟩
    · have h1 := mem_zeroIndices.1 hm
      rw [mem_zeroIndices, map_add_smul, h1, hv0 m hm, mul_zero, add_zero]
    · rw [map_add_smul, ht, div_mul_cancel₀ _ hlj, add_neg_cancel]

/-- **Every closed face contains a vertex**, in a simple arrangement of at least `d` hyperplanes. -/
theorem exists_vertex_mem_closedFace [FiniteDimensional K V] (hf : IsGeneralPosition f)
    (hn : finrank K V ≤ Fintype.card ι) (hσ : σ ∈ faces f) :
    ∃ v ∈ closedFace f σ, (zeroIndices f v).card = finrank K V := by
  obtain ⟨x, hx⟩ : ∃ x, x ∈ closedFace f σ := hσ.imp fun x hx => faceSet_subset_closedFace hx
  induction hk : finrank K V - (zeroIndices f x).card using Nat.strong_induction_on
    generalizing x with
  | _ k ih =>
    rcases (hf.card_le (mem_flat_zeroIndices (f := f) (x := x))).eq_or_lt with h | h
    · exact ⟨x, hx, h⟩
    · obtain ⟨y, hy, hc⟩ := hf.exists_more_zeros hn hx h
      exact ih (finrank K V - (zeroIndices f y).card) (by omega) y hy rfl

omit [IsStrictOrderedRing K] in
/-- A vertex of a simple arrangement belongs to at most `3 ^ d` closed faces. -/
theorem ncard_faces_closedFace_le (hv : (zeroIndices f v).card = finrank K V) :
    {σ | v ∈ closedFace f σ}.ncard ≤ 3 ^ finrank K V := by
  classical
  have h1 : (Set.univ : Set (zeroIndices f v → SignType)).ncard = 3 ^ finrank K V := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, hv]
    rfl
  rw [← h1]
  refine Set.ncard_le_ncard_of_injOn (fun σ i => σ i) (fun _ _ => Set.mem_univ _)
    fun σ hσ τ hτ h => funext fun i => ?_
  by_cases hi : i ∈ zeroIndices f v
  · exact congrFun h ⟨i, hi⟩
  · have hi' : f i v ≠ 0 := fun h => hi (mem_zeroIndices.2 h)
    rw [← mem_closedFace_iff.1 hσ i hi', ← mem_closedFace_iff.1 hτ i hi']

/-- In a simple arrangement of at least `d` hyperplanes, the number of all faces of level at most
`k` is at most `3 ^ d` times the number of vertices of level at most `k`. -/
theorem ncard_faces_level_le_mul [FiniteDimensional K V] (hf : IsGeneralPosition f)
    (hn : finrank K V ≤ Fintype.card ι) (k : ℕ) :
    {σ ∈ faces f | faceLevel f u σ ≤ k}.ncard ≤
      3 ^ finrank K V * {v | (zeroIndices f v).card = finrank K V ∧ level f u v ≤ k}.ncard := by
  classical
  have hfin : {v | (zeroIndices f v).card = finrank K V ∧ level f u v ≤ k}.Finite :=
    hf.finite_vertices.subset fun v hv => hv.1
  have key : ∀ σ, σ ∈ faces f → ∃ v ∈ closedFace f σ, (zeroIndices f v).card = finrank K V :=
    fun σ hσ => hf.exists_vertex_mem_closedFace hn hσ
  choose! p hp1 hp2 using key
  rw [Set.ncard_eq_toFinset_card' {σ ∈ faces f | faceLevel f u σ ≤ k},
    Set.ncard_eq_toFinset_card _ hfin]
  refine Finset.card_le_mul_card_image_of_maps_to (f := p) (fun σ hσ => ?_) _ fun v hv => ?_
  · rw [Set.mem_toFinset] at hσ
    rw [Set.Finite.mem_toFinset]
    exact ⟨hp2 σ hσ.1, (level_le_faceLevel (hp1 σ hσ.1)).trans hσ.2⟩
  · rw [Set.Finite.mem_toFinset] at hv
    refine le_trans ?_ (ncard_faces_closedFace_le hv.1)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard fun σ hσ => ?_
    obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hσ)
    exact hp1 σ (Set.mem_toFinset.1 h1).1

end IsGeneralPosition

namespace IsNonvertical

/-- **All faces of small level**: an arrangement of `n ≥ d` nonvertical hyperplanes in dimension `d`
has at most `6 · 3 ^ d C(n, ⌊d/2⌋) (k + 1) ^ ⌈d/2⌉` faces of level at most `k`. The arrangement need
not be simple. -/
theorem ncard_faces_level_le [FiniteDimensional K V] (hu : IsNonvertical f u)
    (hn : finrank K V ≤ Fintype.card ι) (k : ℕ) :
    {σ ∈ faces f | faceLevel f u σ ≤ k}.ncard ≤
      6 * 3 ^ finrank K V * (Fintype.card ι).choose (finrank K V / 2) *
        (k + 1) ^ (finrank K V - finrank K V / 2) := by
  obtain ⟨g, hg, hgu, h⟩ := exists_simple_forall_ncard_faces_level_le hu
  refine (h fun _ m => m ≤ k).trans ((hg.ncard_faces_level_le_mul hn k).trans ?_)
  have h1 := hgu.ncard_vertex_points_level_le k
  simp only [hg.faceDim_signVector_eq_zero_iff] at h1
  refine (Nat.mul_le_mul_left _ h1).trans (le_of_eq ?_)
  ring

/-- **All faces of small level**: an arrangement of `n ≥ 1` nonvertical hyperplanes in dimension `d`
has at most `6 · 3 ^ d n ^ ⌊d/2⌋ (k + 1) ^ ⌈d/2⌉` faces of level at most `k`. The arrangement need
not be simple. -/
theorem ncard_faces_level_le_pow [FiniteDimensional K V] (hu : IsNonvertical f u)
    (hn : 0 < Fintype.card ι) (k : ℕ) :
    {σ ∈ faces f | faceLevel f u σ ≤ k}.ncard ≤
      6 * 3 ^ finrank K V * Fintype.card ι ^ (finrank K V / 2) *
        (k + 1) ^ (finrank K V - finrank K V / 2) := by
  rcases le_or_gt (finrank K V) (Fintype.card ι) with h | h
  · refine (hu.ncard_faces_level_le h k).trans ?_
    gcongr
    exact Nat.choose_le_pow _ _
  · -- fewer than `d` hyperplanes have at most `3 ^ n` faces
    have h1 : {σ ∈ faces f | faceLevel f u σ ≤ k}.ncard ≤ 3 ^ Fintype.card ι := by
      classical
      have h2 : (Set.univ : Set (ι → SignType)).ncard = 3 ^ Fintype.card ι := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun]
        rfl
      rw [← h2]
      exact Set.ncard_le_ncard (Set.subset_univ _)
    calc _ ≤ 3 ^ Fintype.card ι := h1
      _ ≤ 3 ^ finrank K V := Nat.pow_le_pow_right (by norm_num) h.le
      _ ≤ 3 ^ finrank K V * (6 * Fintype.card ι ^ (finrank K V / 2) *
          (k + 1) ^ (finrank K V - finrank K V / 2)) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring

end IsNonvertical

end TopComb.AffineArrangement
