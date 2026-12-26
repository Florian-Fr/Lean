module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.DehnSommerville
public import TopComb.LocalHomology.GorensteinStar

/-!
# Klee's formula for semi-Eulerian complexes

A complex `K` with at most `D` vertices in each face is semi-Eulerian if the link of every nonempty
face has the Euler characteristic of a sphere of the same dimension. Triangulated closed manifolds
are examples.

* `TopComb.ManifoldFaceNumbers.IsSemiEulerian`: semi-Eulerian complexes.
* `TopComb.ManifoldFaceNumbers.IsSemiEulerian.hNumber_sub_sub`: **Klee's formula**
  `h_{D-i} - h_i = (-1)^i (D choose i) (χ(K) - χ(S^{D-1}))`.
* `TopComb.ManifoldFaceNumbers.IsSemiEulerian.eulerChar_eq_zero`: for even `D` the Euler
  characteristic vanishes.

## References

* V. Klee, *A combinatorial analogue of Poincaré's duality theorem*, Canad. J. Math. 16 (1964),
  517–531.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex

namespace TopComb.ManifoldFaceNumbers

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {D : ℕ}

/-- A complex with at most `D` vertices in each face is **semi-Eulerian** if the link of each
nonempty face `σ` has the Euler characteristic of a sphere of dimension `D - |σ| - 1`. The complex
is not required to be pure of dimension `D - 1`, which is often a part of the definition. -/
def IsSemiEulerian (K : PreAbstractSimplicialComplex ι) (D : ℕ) : Prop :=
  (∀ σ ∈ K, σ.card ≤ D) ∧ ∀ σ ∈ K, 1 - (link K σ).eulerChar = (-1 : ℤ) ^ (D - σ.card)

omit [DecidableEq ι] in
private theorem sum_powerset_X_mul_one_sub_X (τ : Finset ι) :
    ∑ σ ∈ τ.powerset,
        (Polynomial.X : Polynomial ℤ) ^ σ.card * (1 - Polynomial.X) ^ (τ.card - σ.card) = 1 := by
  classical
  have hprod :=
    Finset.prod_add (fun _ ↦ (Polynomial.X : Polynomial ℤ)) (fun _ ↦ 1 - Polynomial.X) τ
  simp only [add_sub_cancel, Finset.prod_const_one, Finset.prod_const] at hprod
  refine (Finset.sum_congr rfl fun σ hσ ↦ ?_).trans hprod.symm
  rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hσ)]

private theorem neg_one_pow_sub_eq_mul {a b : ℕ} (hba : b ≤ a) :
    (-1 : ℤ) ^ (a - b) = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b := by
  calc (-1 : ℤ) ^ (a - b) = (-1 : ℤ) ^ (a - b) * ((-1 : ℤ) * (-1 : ℤ)) ^ b := by norm_num
    _ = ((-1 : ℤ) ^ (a - b) * (-1 : ℤ) ^ b) * (-1 : ℤ) ^ b := by rw [mul_pow, mul_assoc]
    _ = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b := by rw [← pow_add, Nat.sub_add_cancel hba]

/-- **Klee's formula for the h-polynomial.** For a semi-Eulerian complex the polynomials
`∑ f_{j-1} (X - 1)^{D-j}` and `∑ f_{j-1} X^j (1 - X)^{D-j}` differ by a multiple of
`(1 - X)^D`. -/
theorem IsSemiEulerian.sum_eq_hPolynomial_add [Finite ι] (h : IsSemiEulerian K D) :
    ∑ j ∈ Finset.range (D + 1),
        Polynomial.C (K.augFaceCount j : ℤ) * (Polynomial.X - 1) ^ (D - j) =
      K.hPolynomial D + Polynomial.C ((-1 : ℤ) ^ D * (1 - K.eulerChar) - 1) *
        (1 - Polynomial.X) ^ D := by
  obtain ⟨hd, hlk⟩ := h
  have hK : K.faces.Finite := Set.toFinite _
  let A : Finset (Finset ι) := insert ∅ hK.toFinset
  have hA : ∀ σ, σ ∈ A ↔ σ = ∅ ∨ σ ∈ K := fun σ ↦ by
    simp [A, Set.Finite.mem_toFinset, show ∀ σ, σ ∈ K.faces ↔ σ ∈ K from fun _ => Iff.rfl]
  have hrhs : ∑ j ∈ Finset.range (D + 1),
      Polynomial.C (K.augFaceCount j : ℤ) * (Polynomial.X - 1) ^ (D - j) =
      ∑ τ ∈ A, (Polynomial.X - 1 : Polynomial ℤ) ^ (D - τ.card) := by
    rw [sum_augFaces_eq_sum_range hA hd (fun j ↦ (Polynomial.X - 1 : Polynomial ℤ) ^ (D - j))]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.C_eq_natCast, ← nsmul_eq_mul]
  rw [hrhs, hPolynomial_eq_sum_augFaces hA hd]
  symm
  let term (σ τ : Finset ι) : Polynomial ℤ :=
    Polynomial.X ^ σ.card * (1 - Polynomial.X) ^ (D - σ.card) *
      Polynomial.C ((-1 : ℤ) ^ (D - σ.card) * (-1 : ℤ) ^ (τ.card - σ.card))
  have hexpand : ∀ τ ∈ A, (Polynomial.X - 1 : Polynomial ℤ) ^ (D - τ.card) =
      ∑ σ ∈ A, if σ ⊆ τ then term σ τ else 0 := fun τ hτ ↦ by
    have hτle : τ.card ≤ D := ((hA τ).mp hτ).elim (fun h0 ↦ by simp [h0]) (hd τ)
    have hpowset : τ.powerset = A.filter (· ⊆ τ) := by
      ext σ; simp only [Finset.mem_powerset, Finset.mem_filter, hA]
      refine ⟨fun hsub ↦ ⟨?_, hsub⟩, fun hsub ↦ hsub.2⟩
      rcases σ.eq_empty_or_nonempty with rfl | hσne
      · exact Or.inl rfl
      · exact ((hA τ).mp hτ).elim (fun h0 ↦ absurd (Finset.subset_empty.mp (h0 ▸ hsub))
          hσne.ne_empty) (fun hτK ↦ Or.inr ((K.isRelLowerSet_faces hτK).2 hsub hσne))
    have hsub1 : (Polynomial.X - 1 : Polynomial ℤ) ^ (D - τ.card) =
        Polynomial.C ((-1 : ℤ) ^ (D - τ.card)) * (1 - Polynomial.X) ^ (D - τ.card) := by
      rw [show (Polynomial.X - 1 : Polynomial ℤ) = Polynomial.C (-1) * (1 - Polynomial.X) by
        simp [sub_eq_add_neg, add_comm], mul_pow, ← map_pow]
    calc (Polynomial.X - 1 : Polynomial ℤ) ^ (D - τ.card)
        = (Polynomial.X - 1) ^ (D - τ.card) *
            ∑ σ ∈ τ.powerset, Polynomial.X ^ σ.card * (1 - Polynomial.X) ^ (τ.card - σ.card) := by
          rw [sum_powerset_X_mul_one_sub_X, mul_one]
      _ = ∑ σ ∈ A, if σ ⊆ τ then term σ τ else 0 := by
          rw [hpowset, Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr rfl fun σ hσf ↦ ?_
          have hστ : σ ⊆ τ := (Finset.mem_filter.mp hσf).2
          have hσle : σ.card ≤ τ.card := Finset.card_le_card hστ
          have hsign : (-1 : ℤ) ^ (D - τ.card) =
              (-1 : ℤ) ^ (D - σ.card) * (-1 : ℤ) ^ (τ.card - σ.card) := by
            rw [show D - τ.card = (D - σ.card) - (τ.card - σ.card) by omega,
              neg_one_pow_sub_eq_mul (by omega)]
          have hp : (1 - Polynomial.X : Polynomial ℤ) ^ (D - τ.card) *
              (1 - Polynomial.X) ^ (τ.card - σ.card) = (1 - Polynomial.X) ^ (D - σ.card) := by
            rw [← pow_add, show (D - τ.card) + (τ.card - σ.card) = D - σ.card by omega]
          dsimp only [term]; rw [hsub1, hsign, ← hp]; ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  have h1 : ∀ σ ∈ A, (∑ τ ∈ A, if σ ⊆ τ then term σ τ else 0) =
      Polynomial.X ^ σ.card * (1 - Polynomial.X) ^ (D - σ.card) *
        Polynomial.C ((-1 : ℤ) ^ (D - σ.card) * (1 - (link K σ).eulerChar)) := fun σ hσ => by
    rw [← Finset.sum_filter]
    dsimp only [term]
    rw [← Finset.mul_sum, ← map_sum, ← Finset.mul_sum,
      sum_cofaces_neg_one_pow_eq_one_sub_eulerChar_link hK ((hA σ).mp hσ)]
  have he : ∅ ∉ hK.toFinset := fun h0 =>
    Finset.not_nonempty_empty (K.isRelLowerSet_faces ((Set.Finite.mem_toFinset _).mp h0)).1
  rw [Finset.sum_congr rfl h1]
  dsimp only [A]
  rw [Finset.sum_insert he, Finset.sum_insert he, link_empty, Finset.card_empty, Nat.sub_zero,
    pow_zero, one_mul]
  have h2 : ∑ σ ∈ hK.toFinset, Polynomial.X ^ σ.card * (1 - Polynomial.X) ^ (D - σ.card) *
      Polynomial.C ((-1 : ℤ) ^ (D - σ.card) * (1 - (link K σ).eulerChar)) =
        ∑ σ ∈ hK.toFinset, (Polynomial.X : Polynomial ℤ) ^ σ.card *
          (1 - Polynomial.X) ^ (D - σ.card) := by
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [hlk σ ((Set.Finite.mem_toFinset _).mp hσ), ← mul_pow]
    norm_num
  rw [h2, map_sub, map_one]
  ring

/-- The difference of the h-numbers of a semi-Eulerian complex in complementary degrees. -/
theorem IsSemiEulerian.hNumber_sub_sub' [Finite ι] (h : IsSemiEulerian K D) {i : ℕ} (hi : i ≤ D) :
    K.hNumber D (D - i) - K.hNumber D i =
      (-1) ^ i * D.choose i * ((-1) ^ D * (1 - K.eulerChar) - 1) := by
  have h1 := congrArg (fun p : Polynomial ℤ => p.coeff i) h.sum_eq_hPolynomial_add
  have h2 : ((1 - Polynomial.X : Polynomial ℤ) ^ D).coeff i = (-1) ^ i * D.choose i := by
    rw [sub_eq_add_neg, (Commute.all (1 : Polynomial ℤ) (-Polynomial.X)).add_pow,
      Polynomial.finsetSum_coeff, Finset.sum_eq_single (D - i)]
    · rw [one_pow, one_mul, Nat.sub_sub_self hi, Nat.choose_symm hi, ← Polynomial.C_eq_natCast,
        Polynomial.coeff_mul_C, neg_pow, ← Polynomial.C_1, ← Polynomial.C_neg, ← map_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro j hj hne
      have := Finset.mem_range.mp hj
      rw [one_pow, one_mul, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C, neg_pow,
        ← Polynomial.C_1, ← Polynomial.C_neg, ← map_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero, zero_mul]
    · exact fun h' => absurd (Finset.mem_range.mpr (by omega)) h'
  rw [coeff_sum_augFaceCount_X_sub_one_pow hi, Polynomial.coeff_add, Polynomial.coeff_C_mul, h2,
    ← hNumber_def] at h1
  rw [h1]
  ring

/-- A semi-Eulerian complex of odd dimension `D - 1` has Euler characteristic zero. -/
theorem IsSemiEulerian.eulerChar_eq_zero [Finite ι] (h : IsSemiEulerian K D) (hD : Even D) :
    K.eulerChar = 0 := by
  have h1 := h.hNumber_sub_sub' (Nat.zero_le D)
  have h2 := h.hNumber_sub_sub' le_rfl
  rw [hD.neg_one_pow, Nat.sub_self, Nat.choose_self] at h2
  rw [hD.neg_one_pow, Nat.sub_zero, Nat.choose_zero_right] at h1
  push_cast at h1 h2
  linarith

/-- **Klee's formula** (V. Klee, 1964). For a semi-Eulerian complex `K` with at most `D` vertices in
each face, for example a pure one of dimension `D - 1`,
`h_{D-i} - h_i = (-1)^i (D choose i) (χ(K) - χ(S^{D-1}))`. The Euler characteristic of the sphere of
dimension `D - 1` is written `1 - (-1)^D`. -/
theorem IsSemiEulerian.hNumber_sub_sub [Finite ι] (h : IsSemiEulerian K D) {i : ℕ} (hi : i ≤ D) :
    K.hNumber D (D - i) - K.hNumber D i =
      (-1) ^ i * D.choose i * (K.eulerChar - (1 - (-1) ^ D)) := by
  rw [h.hNumber_sub_sub' hi]
  rcases Nat.even_or_odd D with hD | hD
  · rw [h.eulerChar_eq_zero hD, hD.neg_one_pow]
    ring
  · rw [hD.neg_one_pow]
    ring

end TopComb.ManifoldFaceNumbers
