module

public import TopComb.Arrangement.FaceCounts.IndependentForms
public import TopComb.Arrangement.Zaslavsky.Faces

/-!
# The faces of simple arrangements

An arrangement of `n` hyperplanes in general position in a space of dimension `d` is called simple.
A face of dimension `k` of a simple arrangement lies on exactly `d - k` of the hyperplanes, and the
faces with a given set `t` of hyperplanes are the regions of the simple arrangement that the other
hyperplanes cut out in the intersection of the hyperplanes in `t`. This gives all face numbers.

## Main results

* `AffineArrangement.regionsOn_flat_compl`: for every arrangement, the faces with the set `t` of
  zero signs are the regions of the other forms on the flat of `t`.
* `AffineArrangement.IsGeneralPosition.ncard_regionsOn_flat`: the number of regions on a flat.
* `AffineArrangement.IsGeneralPosition.faceDim_add_card`: a face of dimension `k` lies on `d - k`
  hyperplanes.
* `AffineArrangement.IsGeneralPosition.ncard_faces_dim`: **the number of faces of dimension `k`** of
  a simple arrangement is `C(n, d - k) * ∑_{j ≤ k} C(n - (d - k), j)`.
* `AffineArrangement.IsGeneralPosition.ncard_faces`: **the number of all faces** of a simple
  arrangement is `∑_{i ≤ d} 2 ^ i C(n, i)`; this is at most `(2 n + 1) ^ d`
  (`AffineArrangement.sum_two_pow_mul_choose_le`).

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.1 and Exercise 6.1.1.
-/

@[expose] public section

open Module

namespace TopComb.AffineArrangement

/-! ### Sums of binomial coefficients -/

theorem sum_range_choose_succ (m k : ℕ) :
    ∑ j ∈ Finset.range (k + 2), (m + 1).choose j =
      ∑ j ∈ Finset.range (k + 2), m.choose j + ∑ j ∈ Finset.range (k + 1), m.choose j := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun j => m.choose j)]
  simp only [Nat.choose_succ_succ, Finset.sum_add_distrib, Nat.choose_zero_right]
  ring

theorem sum_choose_mul_sum_choose (n d : ℕ) :
    ∑ m ∈ Finset.range (d + 1), n.choose m * ∑ j ∈ Finset.range (d - m + 1), (n - m).choose j =
      ∑ i ∈ Finset.range (d + 1), 2 ^ i * n.choose i := by
  have h1 := Finset.sum_range_diag_flip (d + 1) fun m j => n.choose m * (n - m).choose j
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun m hm => by
    rw [show d - m + 1 = d + 1 - m by have := Finset.mem_range.1 hm; omega], ← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun m hm =>
    (Nat.choose_mul (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))).symm, ← Finset.mul_sum,
    Nat.sum_range_choose, mul_comm]

/-- `∑_{i ≤ d} 2 ^ i C(n, i) ≤ (2 n + 1) ^ d`. -/
theorem sum_two_pow_mul_choose_le (n d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), 2 ^ i * n.choose i ≤ (2 * n + 1) ^ d := by
  rw [add_pow]
  refine Finset.sum_le_sum fun i hi => ?_
  have h1 : 1 ≤ d.choose i := Nat.choose_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  calc 2 ^ i * n.choose i ≤ 2 ^ i * n ^ i := Nat.mul_le_mul_left _ (Nat.choose_le_pow n i)
    _ = (2 * n) ^ i * 1 ^ (d - i) * 1 := by rw [mul_pow, one_pow, mul_one, mul_one]
    _ ≤ (2 * n) ^ i * 1 ^ (d - i) * d.choose i := Nat.mul_le_mul_left _ h1

section Field

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V] {f : ι → V →ᵃ[K] K}
  {E : AffineSubspace K V} {s t : Finset ι}

theorem flat_inf_hyperplane [DecidableEq ι] {i : ι} :
    flat f E t ⊓ hyperplane (f i) = flat f E (insert i t) := by
  ext x
  rw [AffineSubspace.mem_inf_iff, mem_flat, mem_flat, mem_hyperplane, Finset.forall_mem_insert]
  tauto

end Field

variable {ι K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] {f : ι → V →ᵃ[K] K} {σ : ι → SignType} {s t : Finset ι}

omit [IsStrictOrderedRing K] in
/-- **The faces with the set `t` of zero signs** are the regions of the arrangement of the other
forms on the intersection of the hyperplanes in `t`. -/
theorem regionsOn_flat_compl [Fintype ι] [DecidableEq ι] (t : Finset ι) :
    regionsOn f (flat f ⊤ t) tᶜ = {σ ∈ faces f | Finset.univ.filter (fun i => σ i = 0) = t} := by
  have key : ∀ x ∈ flat f ⊤ t, signsOn f tᶜ x = signVector f x := fun x hx => funext fun i => by
    by_cases hi : i ∈ t
    · rw [signsOn_of_notMem (by simpa using hi), eq_comm, signVector_eq_zero_iff]
      exact (mem_flat.1 hx).2 i hi
    · exact signsOn_of_mem (by simpa using hi)
  ext σ
  constructor
  · rintro ⟨x, hx, h, rfl⟩
    rw [key x hx]
    refine ⟨⟨x, rfl⟩, Finset.ext fun i => ?_⟩
    rw [Finset.mem_filter_univ, signVector_eq_zero_iff]
    refine ⟨fun h0 => ?_, (mem_flat.1 hx).2 i⟩
    by_contra hi
    exact h i (Finset.mem_compl.2 hi) h0
  · rintro ⟨⟨x, rfl⟩, h⟩
    have h' : ∀ i, i ∈ t ↔ f i x = 0 := fun i => by
      rw [← h, Finset.mem_filter_univ, signVector_eq_zero_iff]
    have hx : x ∈ flat f ⊤ t :=
      mem_flat.2 ⟨AffineSubspace.mem_top K V x, fun i hi => (h' i).1 hi⟩
    exact ⟨x, hx, fun i hi h0 => Finset.mem_compl.1 hi ((h' i).2 h0), key x hx⟩

namespace IsGeneralPosition

/-- **The regions on a flat of a simple arrangement**: `m` other hyperplanes cut the intersection of
the hyperplanes in `t` into `∑_{j ≤ d - #t} C(m, j)` regions. -/
theorem ncard_regionsOn_flat (hf : IsGeneralPosition f) (hst : Disjoint s t)
    (ht : t.card ≤ finrank K V) : (regionsOn f (flat f ⊤ t) s).ncard =
      ∑ j ∈ Finset.range (finrank K V - t.card + 1), s.card.choose j := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
    rw [regionsOn_empty ((hf t).1 ht).1, Set.ncard_singleton, Finset.sum_range_succ',
      Finset.card_empty, Nat.choose_zero_right]
    simp
  | insert i s hi ih =>
    rw [Finset.disjoint_insert_left] at hst
    obtain ⟨x, hx⟩ := ((hf t).1 ht).1
    rw [ncard_regionsOn_insert hi (hf.not_flat_le hx hst.1), flat_inf_hyperplane, ih hst.2 ht,
      Finset.card_insert_of_notMem hi]
    have h1 := Finset.card_insert_of_notMem hst.1
    rcases ht.lt_or_eq with h | h
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
      rw [ih (Finset.disjoint_insert_right.2 ⟨hi, hst.2⟩) (by omega), h1,
        show finrank K V - t.card = k + 1 by omega, show finrank K V - (t.card + 1) = k by omega,
        sum_range_choose_succ]
    · have h2 : flat f ⊤ (insert i t) = ⊥ := by
        by_contra h2
        exact (hf _).2 (by omega) (coe_nonempty_of_ne_bot h2)
      rw [h2, regionsOn_bot, h]
      simp

variable [Fintype ι]

omit [IsStrictOrderedRing K] in
/-- A face of dimension `k` of a simple arrangement lies on exactly `d - k` hyperplanes. -/
theorem faceDim_add_card (hf : IsGeneralPosition f) (hσ : σ ∈ faces f) :
    faceDim f σ + (Finset.univ.filter fun i => σ i = 0).card = finrank K V := by
  obtain ⟨x, hx⟩ := hσ
  have hx' : x ∈ faceSpan f σ := faceSet_subset_faceSpan hx
  exact ((hf _).1 (hf.card_le hx')).2

omit [IsStrictOrderedRing K] in
theorem faceDim_le (hf : IsGeneralPosition f) (hσ : σ ∈ faces f) : faceDim f σ ≤ finrank K V := by
  have := hf.faceDim_add_card hσ
  omega

/-- The number of the faces of a simple arrangement with a given set `t` of zero signs. -/
theorem ncard_faces_zeros [DecidableEq ι] (hf : IsGeneralPosition f) (ht : t.card ≤ finrank K V) :
    {σ ∈ faces f | Finset.univ.filter (fun i => σ i = 0) = t}.ncard =
      ∑ j ∈ Finset.range (finrank K V - t.card + 1), (Fintype.card ι - t.card).choose j := by
  rw [← regionsOn_flat_compl, hf.ncard_regionsOn_flat disjoint_compl_left ht, Finset.card_compl]

/-- **The number of faces of dimension `k` of a simple arrangement** of `n` hyperplanes in dimension
`d` is `C(n, d - k) * ∑_{j ≤ k} C(n - (d - k), j)`
(J. Matoušek, *Lectures on Discrete Geometry*, Exercise 6.1.1(b)). -/
theorem ncard_faces_dim (hf : IsGeneralPosition f) {k : ℕ} (hk : k ≤ finrank K V) :
    {σ ∈ faces f | faceDim f σ = k}.ncard = (Fintype.card ι).choose (finrank K V - k) *
      ∑ j ∈ Finset.range (k + 1), (Fintype.card ι - (finrank K V - k)).choose j := by
  classical
  have h1 : {σ ∈ faces f | faceDim f σ = k} =
      ((faces f).toFinset.filter fun σ => faceDim f σ = k : Finset (ι → SignType)) := by
    ext σ
    simp
  rw [h1, Set.ncard_coe_finset, Finset.card_eq_sum_card_fiberwise
    (f := fun σ => Finset.univ.filter fun i => σ i = 0)
    (t := Finset.powersetCard (finrank K V - k) Finset.univ)]
  · rw [Finset.sum_congr rfl fun t ht => ?_, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, smul_eq_mul]
    have ht := (Finset.mem_powersetCard.1 ht).2
    have h2 := hf.ncard_faces_zeros (t := t) (by omega)
    rw [ht, show finrank K V - (finrank K V - k) = k by omega] at h2
    rw [← h2, ← Set.ncard_coe_finset]
    congr 1
    ext σ
    simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    have h3 := hf.faceDim_add_card h.1
    rw [h.2] at h3
    omega
  · intro σ hσ
    rw [Finset.mem_coe, Finset.mem_filter, Set.mem_toFinset] at hσ
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    have h3 := hf.faceDim_add_card hσ.1
    refine ⟨Finset.subset_univ _, ?_⟩
    change (Finset.univ.filter fun i => σ i = 0).card = _
    omega

/-- **The number of vertices of a simple arrangement** of `n` hyperplanes in dimension `d` is
`C(n, d)`. -/
theorem ncard_vertices (hf : IsGeneralPosition f) :
    {σ ∈ faces f | faceDim f σ = 0}.ncard = (Fintype.card ι).choose (finrank K V) := by
  rw [hf.ncard_faces_dim (Nat.zero_le _)]
  simp

/-- **The number of all faces of a simple arrangement** of `n` hyperplanes in dimension `d` is
`∑_{i ≤ d} 2 ^ i C(n, i)`. -/
theorem ncard_faces (hf : IsGeneralPosition f) : (faces f).ncard =
    ∑ i ∈ Finset.range (finrank K V + 1), 2 ^ i * (Fintype.card ι).choose i := by
  classical
  rw [Set.ncard_eq_toFinset_card', Finset.card_eq_sum_card_fiberwise (f := faceDim f)
    (t := Finset.range (finrank K V + 1)), ← sum_choose_mul_sum_choose, ← Finset.sum_range_reflect]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    have h2 := hf.ncard_faces_dim (k := finrank K V + 1 - 1 - k) (by omega)
    rw [show finrank K V - (finrank K V + 1 - 1 - k) = k by omega,
      show finrank K V + 1 - 1 - k + 1 = finrank K V - k + 1 by omega] at h2
    rw [← h2, ← Set.ncard_coe_finset]
    congr 1
    ext σ
    simp
  · intro σ hσ
    rw [Finset.mem_coe, Set.mem_toFinset] at hσ
    exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (hf.faceDim_le hσ)))

end IsGeneralPosition

end TopComb.AffineArrangement
