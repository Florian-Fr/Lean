module

public import TopComb.DavisComplex.HomologyManifold
public import TopComb.GNumbers.Basic

/-!
# The join of the boundaries of three simplices

* `TopComb.GNumbers.joinBoundary a b c`: the join of the boundaries of simplices with `a`, `b` and
  `c` vertices, on the vertex set `Fin a ⊕ Fin b ⊕ Fin c`. A nonempty set of vertices is a face if
  it does not contain one of the three blocks (`TopComb.GNumbers.mem_joinBoundary`).
* `TopComb.GNumbers.isMissingFace_joinBoundary_iff`: the missing faces are the three blocks.
* `TopComb.GNumbers.isSphereInClass_joinBoundary`: the join is a homology sphere over every field,
  and it is in the class `S(j, d)` if the blocks have at most `j + 1` vertices.
* `TopComb.GNumbers.gNumber_joinBoundary`: **the g-numbers of
  `K(u - k, 2u - 1) = ∂σ^{u-k} * ∂σ^{u-k} * ∂σ^{2k}`** for `u ≥ 3 k`: they are `j + 1` for
  `j ≤ 2 k`, `2 k + 1` for `2 k + 1 ≤ j ≤ u - k`, and `2 u + 1 - 2 j` for `u - k + 1 ≤ j ≤ u`. This
  is Example 6.8 of arXiv:2604.16905.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.GTheorem Finset
  Polynomial

namespace TopComb.GNumbers

/-! ### The complex and its missing faces -/

/-- **The join of the boundaries of three simplices** with `a`, `b` and `c` vertices. In the
notation of arXiv:2604.16905 this is `∂σ^{a-1} * ∂σ^{b-1} * ∂σ^{c-1}`. -/
def joinBoundary (a b c : ℕ) : PreAbstractSimplicialComplex (Fin a ⊕ Fin b ⊕ Fin c) :=
  (simplexBoundary (univ : Finset (Fin a))).join
    ((simplexBoundary (univ : Finset (Fin b))).join (simplexBoundary (univ : Finset (Fin c))))

variable {a b c : ℕ}

theorem mem_simplexBoundary_univ_iff {n : ℕ} (hn : 1 ≤ n) {σ : Finset (Fin n)} :
    σ = ∅ ∨ σ ∈ simplexBoundary (univ : Finset (Fin n)) ↔ ∃ x, x ∉ σ := by
  rw [mem_simplexBoundary, ssubset_univ_iff, Ne, eq_univ_iff_forall, not_forall]
  constructor
  · rintro (rfl | h)
    · exact ⟨⟨0, hn⟩, notMem_empty _⟩
    · exact h.2
  · exact fun h => σ.eq_empty_or_nonempty.imp id fun h' => ⟨h', h⟩

/-- The faces of the join: the nonempty sets that contain none of the three blocks. -/
theorem mem_joinBoundary (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    {σ : Finset (Fin a ⊕ Fin b ⊕ Fin c)} : σ ∈ joinBoundary a b c ↔ σ.Nonempty ∧
      (∃ x, Sum.inl x ∉ σ) ∧ (∃ y, Sum.inr (Sum.inl y) ∉ σ) ∧ ∃ z, Sum.inr (Sum.inr z) ∉ σ := by
  have h : σ.toRight = ∅ ∨ σ.toRight ∈ (simplexBoundary (univ : Finset (Fin b))).join
      (simplexBoundary (univ : Finset (Fin c))) ↔
        (∃ y, y ∉ σ.toRight.toLeft) ∧ ∃ z, z ∉ σ.toRight.toRight := by
    rw [mem_join_iff, mem_simplexBoundary_univ_iff hb, mem_simplexBoundary_univ_iff hc]
    refine ⟨?_, fun h => σ.toRight.eq_empty_or_nonempty.imp id fun h' => ⟨h', h⟩⟩
    rintro (h | h)
    · rw [h]
      exact ⟨⟨⟨0, hb⟩, by simp⟩, ⟨⟨0, hc⟩, by simp⟩⟩
    · exact h.2
  rw [joinBoundary, mem_join_iff, mem_simplexBoundary_univ_iff ha, h]
  simp only [mem_toLeft, mem_toRight]

theorem mem_augFaces_joinBoundary (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    {σ : Finset (Fin a ⊕ Fin b ⊕ Fin c)} : σ ∈ augFaces (joinBoundary a b c) ↔
      (∃ x, Sum.inl x ∉ σ) ∧ (∃ y, Sum.inr (Sum.inl y) ∉ σ) ∧ ∃ z, Sum.inr (Sum.inr z) ∉ σ := by
  rw [mem_augFaces, mem_joinBoundary ha hb hc]
  refine ⟨?_, fun h => σ.eq_empty_or_nonempty.imp id fun h' => ⟨h', h⟩⟩
  rintro (rfl | h)
  · exact ⟨⟨⟨0, ha⟩, notMem_empty _⟩, ⟨⟨0, hb⟩, notMem_empty _⟩, ⟨⟨0, hc⟩, notMem_empty _⟩⟩
  · exact h.2

variable (a b c) in
/-- The three blocks: the vertex sets of the simplices. -/
def joinBlock : Fin 3 → Finset (Fin a ⊕ Fin b ⊕ Fin c)
  | 0 => univ.map .inl
  | 1 => univ.map (.trans .inl .inr)
  | 2 => univ.map (.trans .inr .inr)

theorem joinBlock_zero_subset_iff {σ : Finset (Fin a ⊕ Fin b ⊕ Fin c)} :
    joinBlock a b c 0 ⊆ σ ↔ ∀ x, Sum.inl x ∈ σ := by
  simp [joinBlock, Finset.subset_iff]

theorem joinBlock_one_subset_iff {σ : Finset (Fin a ⊕ Fin b ⊕ Fin c)} :
    joinBlock a b c 1 ⊆ σ ↔ ∀ y, Sum.inr (Sum.inl y) ∈ σ := by
  simp [joinBlock, Finset.subset_iff]

theorem joinBlock_two_subset_iff {σ : Finset (Fin a ⊕ Fin b ⊕ Fin c)} :
    joinBlock a b c 2 ⊆ σ ↔ ∀ z, Sum.inr (Sum.inr z) ∈ σ := by
  simp [joinBlock, Finset.subset_iff]

theorem card_joinBlock (i : Fin 3) : (joinBlock a b c i).card = ![a, b, c] i := by
  fin_cases i <;> simp [joinBlock]

/-- The faces, including the empty set, are the sets that contain none of the blocks. -/
theorem mem_augFaces_joinBoundary_iff_forall (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    {σ : Finset (Fin a ⊕ Fin b ⊕ Fin c)} :
    σ ∈ augFaces (joinBoundary a b c) ↔ ∀ i, ¬ joinBlock a b c i ⊆ σ := by
  rw [mem_augFaces_joinBoundary ha hb hc, Fin.forall_fin_succ, Fin.forall_fin_two,
    joinBlock_zero_subset_iff, not_forall]
  exact and_congr_right fun _ => and_congr (by
    rw [← not_forall]
    exact not_congr joinBlock_one_subset_iff.symm) (by
    rw [← not_forall]
    exact not_congr joinBlock_two_subset_iff.symm)

/-- **The missing faces of the join are the three blocks.** -/
theorem isMissingFace_joinBoundary_iff (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    {t : Finset (Fin a ⊕ Fin b ⊕ Fin c)} :
    Leray.IsMissingFace (augFaces (joinBoundary a b c)) t ↔ ∃ i, t = joinBlock a b c i := by
  have hself (i : Fin 3) : joinBlock a b c i ∉ augFaces (joinBoundary a b c) := fun h =>
    (mem_augFaces_joinBoundary_iff_forall ha hb hc).mp h i subset_rfl
  have hinj : ∀ i j, joinBlock a b c i ⊆ joinBlock a b c j → i = j := by
    intro i j h
    have hx : ∃ x, x ∈ joinBlock a b c i := Finset.card_pos.mp (by
      rw [card_joinBlock]
      fin_cases i <;> assumption)
    obtain ⟨x, hx⟩ := hx
    have hx' := h hx
    revert hx hx'
    fin_cases i <;> fin_cases j <;> rcases x with x | x | x <;> simp [joinBlock]
  constructor
  · rintro ⟨h1, h2⟩
    rw [mem_augFaces_joinBoundary_iff_forall ha hb hc] at h1
    push Not at h1
    obtain ⟨i, hi⟩ := h1
    refine ⟨i, ?_⟩
    rcases hi.eq_or_ssubset with h | h
    · exact h.symm
    · exact absurd (h2 _ h) (hself i)
  · rintro ⟨i, rfl⟩
    refine ⟨hself i, fun s hs => ?_⟩
    rw [mem_augFaces_joinBoundary_iff_forall ha hb hc]
    intro j hj
    have hij := hinj j i (hj.trans hs.subset)
    subst hij
    exact hs.2 hj

/-- The join of the boundaries of simplices with `a + 2`, `b + 2` and `c + 2` vertices is a homology
sphere of dimension `a + b + c + 2`. -/
theorem isGorensteinStar_joinBoundary (k : Type) [Field k] (a b c : ℕ) :
    IsGorensteinStar k (joinBoundary (a + 2) (b + 2) (c + 2)) (a + b + c + 2) := by
  have h (n : ℕ) : IsGorensteinStar k (simplexBoundary (univ : Finset (Fin (n + 2)))) n :=
    DavisComplex.isGorensteinStar_of_isCombinatorialSphere
      (isCombinatorialSphere_simplexBoundary
        (V := univ) (by rw [card_univ, Fintype.card_fin]))
  have h1 := (h a).join ((h b).join (h c))
  rwa [show a + (b + c + 1) + 1 = a + b + c + 2 by omega] at h1

/-- **The class of the join.** If `a, b, c ≥ 2` and all blocks have at most `j + 1` vertices, then
the join is in the class `S(j, d)` for `d + 1 = (a - 1) + (b - 1) + (c - 1)`. -/
theorem isSphereInClass_joinBoundary (k : Type) [Field k] (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    {j d : ℕ} (haj : a ≤ j + 1) (hbj : b ≤ j + 1) (hcj : c ≤ j + 1) (hd : d + 4 = a + b + c) :
    IsSphereInClass k j d (joinBoundary a b c) := by
  refine ⟨?_, fun t ht => ?_⟩
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hc
    obtain rfl : d = a + b + c + 2 := by omega
    exact isGorensteinStar_joinBoundary k a b c
  · obtain ⟨i, rfl⟩ := (isMissingFace_joinBoundary_iff (by omega) (by omega) (by omega)).mp ht
    rw [card_joinBlock]
    fin_cases i <;> assumption

/-! ### The g-numbers -/

theorem card_le_of_mem_simplexBoundary_univ {n : ℕ} {σ : Finset (Fin (n + 1))}
    (hσ : σ ∈ simplexBoundary (univ : Finset (Fin (n + 1)))) : σ.card ≤ n := by
  have := card_lt_card (mem_simplexBoundary.mp hσ).2
  rw [card_univ, Fintype.card_fin] at this
  omega

/-- The h-polynomial of the join. -/
theorem hPolynomial_joinBoundary (a b c : ℕ) :
    (joinBoundary (a + 1) (b + 1) (c + 1)).hPolynomial (a + (b + c)) =
      (∑ i ∈ range (a + 1), Polynomial.X ^ i) * ((∑ i ∈ range (b + 1), Polynomial.X ^ i) *
        ∑ i ∈ range (c + 1), Polynomial.X ^ i) := by
  have h (n : ℕ) : (simplexBoundary (univ : Finset (Fin (n + 1)))).hPolynomial n =
      ∑ i ∈ range (n + 1), Polynomial.X ^ i :=
    hPolynomial_simplexBoundary (by rw [card_univ, Fintype.card_fin])
  rw [joinBoundary, hPolynomial_join (Set.toFinite _) (Set.toFinite _)
      (fun _ => card_le_of_mem_simplexBoundary_univ) (fun σ hσ => ?_),
    hPolynomial_join (Set.toFinite _) (Set.toFinite _)
      (fun _ => card_le_of_mem_simplexBoundary_univ) (fun _ => card_le_of_mem_simplexBoundary_univ),
    h, h, h]
  obtain ⟨-, h1, h2⟩ := mem_join_iff.mp hσ
  have h3 : σ.toLeft.card ≤ b := h1.elim (fun h => by simp [h]) card_le_of_mem_simplexBoundary_univ
  have h4 : σ.toRight.card ≤ c := h2.elim (fun h => by simp [h]) card_le_of_mem_simplexBoundary_univ
  have := card_toLeft_add_card_toRight (u := σ)
  omega

/-- The g-numbers are the coefficients of the product of the h-polynomial and `1 - X`. -/
theorem gNumber_eq_coeff {ι : Type*} (K : PreAbstractSimplicialComplex ι) (n j : ℕ) :
    gNumber K n j = (K.hPolynomial n * (1 - Polynomial.X)).coeff j := by
  rw [mul_sub, mul_one, coeff_sub]
  cases j with
  | zero => rw [mul_coeff_zero, coeff_X_zero, mul_zero, sub_zero, coeff_hPolynomial, gNumber]
  | succ j => rw [coeff_mul_X, coeff_hPolynomial, coeff_hPolynomial, gNumber]

theorem coeff_geomSum_mul_geomSum (s c n : ℕ) :
    ((∑ i ∈ range (s + 1), Polynomial.X ^ i) *
      ∑ i ∈ range (c + 1), Polynomial.X ^ i : ℤ[X]).coeff n =
      ((min n c + 1 - (n - s) : ℕ) : ℤ) := by
  have h (j : ℕ) : ((∑ i ∈ range (s + 1), Polynomial.X ^ i) * Polynomial.X ^ j : ℤ[X]).coeff n =
      if j ≤ n ∧ n - j ≤ s then 1 else 0 := by
    rw [coeff_mul_X_pow', finsetSum_coeff]
    simp only [coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
    by_cases hj : j ≤ n <;> simp [hj]
  rw [Finset.mul_sum, finsetSum_coeff]
  simp only [h]
  rw [Finset.sum_boole]
  have h1 : {j ∈ range (c + 1) | j ≤ n ∧ n - j ≤ s} = Icc (n - s) (min n c) := by
    ext j
    rw [mem_filter, Finset.mem_range, mem_Icc]
    omega
  rw [h1, Nat.card_Icc]

/-- **The g-numbers of `K(u - k, 2u - 1)`**, Example 6.8 of arXiv:2604.16905. Let `u ≥ 3 k`,
`k ≥ 1`. The numbers `g_j` of the join of the boundaries of two simplices of dimension `u - k` and a
simplex of dimension `2 k` are `j + 1` for `j ≤ 2 k`, `2 k + 1` for `2 k + 1 ≤ j ≤ u - k`, and
`2 u + 1 - 2 j` for `u - k + 1 ≤ j ≤ u`. -/
theorem gNumber_joinBoundary {u k : ℕ} (hu : 3 * k ≤ u) {j : ℕ} (hj : j ≤ u) :
    gNumber (joinBoundary (u - k + 1) (u - k + 1) (2 * k + 1)) (2 * u) j =
      if j ≤ 2 * k then (j : ℤ) + 1
      else if j ≤ u - k then 2 * k + 1
      else 2 * u + 1 - 2 * j := by
  have h1 := hPolynomial_joinBoundary (u - k) (u - k) (2 * k)
  rw [show u - k + (u - k + 2 * k) = 2 * u by omega] at h1
  rw [gNumber_eq_coeff, h1, mul_right_comm, geom_sum_mul_neg, sub_mul, one_mul, coeff_sub,
    mul_comm (Polynomial.X ^ _), coeff_mul_X_pow', coeff_geomSum_mul_geomSum,
    coeff_geomSum_mul_geomSum]
  split_ifs <;> omega

/-- **The class of `K(u - k, 2u - 1)`**: the sphere of Example 6.8 of arXiv:2604.16905 is in the
class `S(u - k, 2u - 1)`. -/
theorem isSphereInClass_joinBoundary_sub (F : Type) [Field F] {u k : ℕ} (hk : 1 ≤ k)
    (hu : 3 * k ≤ u) : IsSphereInClass F (u - k) (2 * u - 1)
      (joinBoundary (u - k + 1) (u - k + 1) (2 * k + 1)) :=
  isSphereInClass_joinBoundary F (by omega) (by omega) (by omega) le_rfl le_rfl (by omega)
    (by omega)

end TopComb.GNumbers
