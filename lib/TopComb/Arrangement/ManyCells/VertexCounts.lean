module

public import TopComb.Arrangement.FaceCounts.LowestVertices
public import TopComb.Arrangement.ManyCells.Basic

/-!
# The vertices of the cells of an arrangement of lines

In an arrangement in general position a face `σ` belongs to exactly `2 ^ k` cells if it lies on `k`
of the hyperplanes. In particular, every vertex of an arrangement of `n` lines in general position
is a vertex of four cells, and the numbers of vertices of all cells have the sum `4 C(n, 2)`.

A cell in the plane has at most as many vertices as sides: going around the cell in the positive
direction, every vertex is followed by a side, and different vertices by different sides.

## Main results

* `AffineArrangement.IsGeneralPosition.ncard_regions_conforms`: the number of cells at a face.
* `AffineArrangement.IsGeneralPosition.sum_ncard_cellFaces_zero`: **the sum of the numbers of
  vertices of all cells**.
* `AffineArrangement.IsGeneralPosition.ncard_cellFaces_zero_le`: **a cell has at most as many
  vertices as sides**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 4.1.
-/

@[expose] public section

open Module
open scoped TopComb.SignVector

namespace TopComb.AffineArrangement

variable {ι K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [Fintype ι] {f : ι → V →ᵃ[K] K} {σ τ : ι → SignType} {i j : ι} {x y : V}

/-- The parallelogram form of two linear forms with respect to two vectors. -/
private def cross (u v : V) (a b : V →ₗ[K] K) : K := a u * b v - a v * b u

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- In the plane, the kernel of a linear form `a ≠ 0` is spanned by a vector at which every form `b`
has the value `cross u v a b`. -/
private theorem exists_turn (hd : finrank K V = 2) : ∃ u v : V, ∀ a : V →ₗ[K] K, a ≠ 0 →
    (∀ b, b (a u • v - a v • u) = cross u v a b) ∧
      ∀ w, a w = 0 → ∃ t : K, w = t • (a u • v - a v • u) := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  let e := Module.finBasisOfFinrankEq K V hd
  refine ⟨e 0, e 1, fun a ha => ⟨fun b => ?_, fun w hw => ?_⟩⟩
  · simp [cross]
  · have h1 := e.sum_repr w
    rw [Fin.sum_univ_two] at h1
    set p := e.repr w 0
    set q := e.repr w 1
    have h2 : p * a (e 0) + q * a (e 1) = 0 := by
      rw [← hw, ← h1]
      simp
    by_cases h3 : a (e 0) = 0
    · have h4 : a (e 1) ≠ 0 := fun h4 => ha (e.ext fun i => by fin_cases i <;> simpa)
      have hq : q = 0 := by simpa [h3, h4] using h2
      refine ⟨-p / a (e 1), ?_⟩
      rw [← h1, h3, hq, smul_sub, smul_smul, smul_smul]
      field_simp
      simp
    · have hp : p = -(q * a (e 1)) / a (e 0) := by
        field_simp
        linear_combination h2
      refine ⟨q / a (e 0), ?_⟩
      rw [← h1, smul_sub, smul_smul, smul_smul, div_mul_cancel₀ _ h3, hp, sub_eq_add_neg,
        ← neg_smul, add_comm]
      congr 2
      ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem coe_mul_self {s : SignType} (hs : s ≠ 0) : ((s : SignType) : K) * s = 1 := by
  cases s <;> simp at hs ⊢

private theorem sign_eq_iff {s : SignType} (hs : s ≠ 0) {a : K} :
    SignType.sign a = s ↔ 0 < (s : K) * a := by
  cases s
  · simp at hs
  · simp [sign_eq_neg_one_iff]
  · simp [sign_eq_one_iff]

namespace IsGeneralPosition

/-- **The cells at a face** of an arrangement in general position: a face that lies on `k` of the
hyperplanes belongs to `2 ^ k` cells. -/
theorem ncard_regions_conforms [FiniteDimensional K V] (hf : IsGeneralPosition f)
    (hσ : σ ∈ faces f) : {τ ∈ regions f | σ ≤ₛ τ}.ncard =
      2 ^ (Finset.univ.filter fun i => σ i = 0).card := by
  classical
  obtain ⟨x, rfl⟩ := hσ
  set Z := Finset.univ.filter fun i => signVector f x i = 0 with hZ
  have hmZ : ∀ i, i ∈ Z ↔ f i x = 0 := fun i => by
    rw [hZ, Finset.mem_filter_univ, signVector_eq_zero_iff]
  rw [← Finset.card_powerset, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun τ _ => Z.filter fun i => τ i = 1) (fun τ _ => ?_)
    (fun τ τ' h h' he => ?_) fun B hB => ?_
  · exact Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _))
  · have h0 := (mem_regions_iff.1 h.1).2
    have h0' := (mem_regions_iff.1 h'.1).2
    funext i
    by_cases hi : f i x = 0
    · have h1 := congrArg (i ∈ ·) he
      simp only [Finset.mem_filter, (hmZ i).2 hi, true_and, eq_iff_iff] at h1
      have h2 := h0 i
      have h3 := h0' i
      revert h1 h2 h3
      generalize τ i = a
      generalize τ' i = b
      revert a b
      decide
    · have h1 : signVector f x i ≠ 0 := fun h => hi (signVector_eq_zero_iff.1 h)
      exact (h.2 i h1).symm.trans (h'.2 i h1)
  · have hB : B ⊆ Z := Finset.mem_powerset.1 (Finset.mem_coe.1 hB)
    have hxZ : x ∈ flat f ⊤ Z := mem_flat.2 ⟨AffineSubspace.mem_top K V x, fun i hi => (hmZ i).1 hi⟩
    obtain ⟨v, hv⟩ := exists_forall_linear_eq (hf.linearIndepOn (hf.card_le hxZ))
      fun i => if i ∈ B then (1 : K) else -1
    obtain ⟨ε, hε, h1⟩ := exists_pos_signsOn (f := f) (s := Finset.univ.filter fun i => f i x ≠ 0)
      (x := x) (by simp) v
    have h2 := signsOn_eq_iff.1 (h1 ε (abs_of_pos hε).le)
    have h3 : ∀ i ∈ Z, f i (x + ε • v) = ε * if i ∈ B then (1 : K) else -1 := fun i hi => by
      rw [map_add_smul, (hmZ i).1 hi, hv i hi, zero_add]
    refine ⟨signVector f (x + ε • v), ⟨mem_regions_iff.2 ⟨⟨_, rfl⟩, fun i hi => ?_⟩,
      fun i hi => ?_⟩, ?_⟩
    · rw [signVector_eq_zero_iff] at hi
      by_cases h4 : f i x = 0
      · rw [h3 i ((hmZ i).2 h4)] at hi
        split_ifs at hi <;> simp [hε.ne'] at hi
      · have h5 := h2 i (by simpa using h4)
        rw [hi, sign_zero, eq_comm, sign_eq_zero_iff] at h5
        exact h4 h5
    · exact (h2 i (by simpa [signVector_eq_zero_iff] using hi)).symm
    · ext i
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨h4, h5⟩
        rw [signVector, h3 i h4] at h5
        by_contra h6
        rw [ite_eq_right h6, mul_neg, mul_one, Left.sign_neg, sign_pos hε] at h5
        exact absurd h5 (by decide)
      · intro h4
        refine ⟨hB h4, ?_⟩
        rw [signVector, h3 i (hB h4), ite_eq_left h4, mul_one, sign_pos hε]

/-- **The sum of the numbers of vertices of all cells** of an arrangement of `n` lines in general
position in the plane is `4 C(n, 2)`. -/
theorem sum_ncard_cellFaces_zero (hd : finrank K V = 2) (hf : IsGeneralPosition f)
    {C : Finset (ι → SignType)} (hC : (C : Set (ι → SignType)) = regions f) :
    ∑ τ ∈ C, (cellFaces f 0 τ).ncard = 4 * (Fintype.card ι).choose 2 := by
  classical
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨S, hS⟩ : ∃ S : Finset (ι → SignType),
      (S : Set (ι → SignType)) = {σ ∈ faces f | faceDim f σ = 0} :=
    (Set.toFinite _).exists_finset_coe
  have hmS : ∀ σ, σ ∈ S ↔ σ ∈ faces f ∧ faceDim f σ = 0 := fun σ => by
    rw [← Finset.mem_coe, hS]
    rfl
  have h1 : ∀ τ ∈ C, (cellFaces f 0 τ).ncard = (S.filter fun σ => σ ≤ₛ τ).card := fun τ _ => by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext σ
    rw [mem_cellFaces, Finset.coe_filter]
    change _ ↔ σ ∈ S ∧ σ ≤ₛ τ
    rw [hmS]
    tauto
  have h2 : ∀ σ ∈ S, (C.filter fun τ => σ ≤ₛ τ).card = 4 := fun σ hσ => by
    obtain ⟨h3, h4⟩ := (hmS σ).1 hσ
    have h5 := hf.faceDim_add_card h3
    rw [h4, hd, zero_add] at h5
    have h6 := hf.ncard_regions_conforms h3
    rw [h5] at h6
    rw [← Set.ncard_coe_finset, ← show (2 : ℕ) ^ 2 = 4 by norm_num, ← h6]
    congr 1
    ext τ
    rw [Finset.coe_filter]
    change τ ∈ C ∧ σ ≤ₛ τ ↔ τ ∈ regions f ∧ σ ≤ₛ τ
    rw [← hC, Finset.mem_coe]
  rw [Finset.sum_congr rfl h1]
  have h3 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := C) (t := S)
    fun τ σ => σ ≤ₛ τ
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h3
  rw [h3, Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm,
    ← Set.ncard_coe_finset, hS, hf.ncard_vertices, hd]

/-- **A cell of an arrangement of lines in general position has at most as many vertices as
sides.** -/
theorem ncard_cellFaces_zero_le (hd : finrank K V = 2) (hf : IsGeneralPosition f)
    (hτ : τ ∈ regions f) : (cellFaces f 0 τ).ncard ≤ (sides f τ).card := by
  classical
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have h0 := (mem_regions_iff.1 hτ).2
  obtain ⟨u, v, huv⟩ := exists_turn (K := K) (V := V) hd
  let a : ι → V →ₗ[K] K := fun i => ((τ i : SignType) : K) • (f i).linear
  have hai : ∀ i w, a i w = (τ i : K) * (f i).linear w := fun _ _ => rfl
  have hτ0 : ∀ i, ((τ i : SignType) : K) ≠ 0 := fun i h =>
    one_ne_zero ((coe_mul_self (K := K) (h0 i)).symm.trans (by rw [h, zero_mul]))
  have hflin : ∀ i, (f i).linear ≠ 0 := fun i => by
    have h1 := hf.linearIndepOn (t := {i}) (by simp [hd])
    rw [Finset.coe_singleton] at h1
    exact h1.ne_zero (Set.mem_singleton i)
  have ha0 : ∀ i, a i ≠ 0 := fun i => smul_ne_zero (hτ0 i) (hflin i)
  let J : ι → V := fun i => a i u • v - a i v • u
  -- two lines are not parallel
  have hcr : ∀ i j, i ≠ j → a j (J i) ≠ 0 := fun i j hij h => by
    have h1 := hf.linearIndepOn (t := {i, j}) (by rw [Finset.card_pair hij, hd])
    obtain ⟨w, hw⟩ := exists_forall_linear_eq h1 fun k => if k = i then (0 : K) else 1
    have h2 := hw i (by simp)
    have h3 := hw j (by simp)
    rw [ite_eq_left rfl] at h2
    rw [ite_eq_right hij.symm] at h3
    obtain ⟨t, ht⟩ := (huv (a i) (ha0 i)).2 w (by rw [hai, h2, mul_zero])
    have h4 : a j w = 0 := by
      rw [ht, map_smul]
      change t • a j (J i) = 0
      rw [h, smul_zero]
    rw [hai, h3, mul_one] at h4
    exact hτ0 j h4
  have hanti : ∀ i j, a j (J i) = -a i (J j) := fun i j => by
    change a j (a i u • v - a i v • u) = -a i (a j u • v - a j v • u)
    rw [(huv (a i) (ha0 i)).1, (huv (a j) (ha0 j)).1, cross, cross]
    ring
  have hJ0 : ∀ i, a i (J i) = 0 := fun i => by
    change a i (a i u • v - a i v • u) = 0
    rw [(huv (a i) (ha0 i)).1, cross]
    ring
  -- points of the closed cell
  have hcl : ∀ x, signVector f x ≤ₛ τ → ∀ i, 0 ≤ (τ i : K) * f i x := fun x hx i => by
    by_cases hi : f i x = 0
    · rw [hi, mul_zero]
    · exact ((sign_eq_iff (h0 i)).1 (hx i fun h => hi (signVector_eq_zero_iff.1 h))).le
  -- the first side after a vertex
  have key : ∀ σ ∈ cellFaces f 0 τ, ∃ x i j, signVector f x = σ ∧ f i x = 0 ∧ f j x = 0 ∧
      0 < a j (J i) ∧ ∀ k, f k x = 0 → k = i ∨ k = j := by
    rintro σ ⟨⟨x, rfl⟩, -, h1⟩
    have h2 := hf.faceDim_add_card (σ := signVector f x) ⟨x, rfl⟩
    rw [h1, hd, zero_add, Finset.card_eq_two] at h2
    obtain ⟨i, j, hij, h3⟩ := h2
    have h4 : ∀ k, f k x = 0 ↔ k = i ∨ k = j := fun k => by
      have h5 := congrArg (k ∈ ·) h3
      simpa [signVector_eq_zero_iff] using h5
    rcases lt_or_gt_of_ne (hcr i j hij) with h5 | h5
    · refine ⟨x, j, i, rfl, (h4 j).2 (.inr rfl), (h4 i).2 (.inl rfl), ?_, fun k hk =>
        ((h4 k).1 hk).symm⟩
      rw [hanti]
      linarith
    · exact ⟨x, i, j, rfl, (h4 i).2 (.inl rfl), (h4 j).2 (.inr rfl), h5, fun k => (h4 k).1⟩
  rcases (cellFaces f 0 τ).eq_empty_or_nonempty with h | ⟨σ₀, hσ₀⟩
  · rw [h, Set.ncard_empty]
    exact Nat.zero_le _
  have : Nonempty ι := ⟨(key σ₀ hσ₀).choose_spec.choose⟩
  choose! X i j hX hi hj hpos hk using key
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn i (fun σ hσ => ?_) (fun σ hσ σ' hσ' he => ?_)
    (Finset.finite_toSet _)
  · obtain ⟨ε, hε, h1⟩ := exists_pos_signsOn (f := f)
      (s := Finset.univ.filter fun i => f i (X σ) ≠ 0) (x := X σ) (by simp) (J (i σ))
    have h2 := signsOn_eq_iff.1 (h1 ε (abs_of_pos hε).le)
    refine Finset.mem_coe.2 (mem_sides.2 ⟨X σ + ε • J (i σ), ?_, fun k hki => ?_⟩)
    · have h3 := hJ0 (i σ)
      rw [hai] at h3
      rw [map_add_smul, hi σ hσ, (mul_eq_zero.1 h3).resolve_left (hτ0 _)]
      simp
    · by_cases h3 : f k (X σ) = 0
      · obtain rfl := (hk σ hσ k h3).resolve_left hki
        rw [sign_eq_iff (h0 _), map_add_smul, h3, zero_add]
        have h4 := mul_pos hε (hpos σ hσ)
        rw [hai] at h4
        linarith
      · have h4 := hσ.2.1 k (by
          rw [← hX σ hσ]
          exact fun h => h3 (signVector_eq_zero_iff.1 h))
        rw [← h4]
        exact (h2 k (by simpa using h3)).trans (congrFun (hX σ hσ) k)
  · -- two vertices of the cell on the same side
    obtain ⟨t, ht⟩ := (huv (a (i σ)) (ha0 _)).2 (X σ' - X σ) (by
      rw [hai, linear_sub, hi σ hσ, he, hi σ' hσ', sub_zero, mul_zero])
    have hx' : X σ' = X σ + t • J (i σ) := by
      rw [← sub_eq_iff_eq_add', ht]
    have hval : ∀ k y s, (τ k : K) * f k (y + s • J (i σ)) =
        (τ k : K) * f k y + s * a k (J (i σ)) := fun k y s => by
      rw [map_add_smul, hai]
      ring
    have h1 := hcl (X σ') (by rw [hX σ' hσ']; exact hσ'.2.1) (j σ)
    have h2 := hcl (X σ) (by rw [hX σ hσ]; exact hσ.2.1) (j σ')
    rw [hx', hval, hj σ hσ, mul_zero, zero_add] at h1
    have h3 := hval (j σ') (X σ) t
    rw [← hx', hj σ' hσ', mul_zero] at h3
    have h4 := hpos σ hσ
    have h5 := hpos σ' hσ'
    rw [← he] at h5
    have ht0 : t = 0 := by
      refine le_antisymm ?_ (nonneg_of_mul_nonneg_left h1 h4)
      by_contra! h6
      linarith [mul_pos h6 h5]
    rw [← hX σ hσ, ← hX σ' hσ', hx', ht0, zero_smul, add_zero]

end IsGeneralPosition

end TopComb.AffineArrangement
