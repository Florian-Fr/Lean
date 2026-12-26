module

public import TopComb.ManifoldFaceNumbers.Lefschetz
public import TopComb.SymmetricSpheres.QuotientHomology
public import TopComb.SymmetricSpheres.QuotientLinks
public import TopComb.SymmetricSpheres.QuotientNumbers

/-!
# Lower bounds for the face numbers of spheres with a separated involution

Let `K` be a triangulation of a homology sphere of dimension `d` over the field with two elements,
with an involution of the vertices that maps faces to faces, such that no vertex is joined both to a
vertex `v` and to its image, and no vertex is joined to its own image. Then the quotient `Q` of `K`
by the involution is a simplicial complex and a closed homology manifold with the Betti numbers of
the real projective space, and with `D = d + 1`

`2 h''_i(Q) = h_i(K) - binom D i` for `1 ≤ i ≤ d`.

The g-theorem for homology manifolds in characteristic two gives lower bounds for the differences
`h_{i+1}(K) - h_i(K)`.

* `TopComb.SymmetricSpheres.two_mul_novikSwartzNumber_quotient`: the numbers `h''_i(Q)`.
* `TopComb.SymmetricSpheres.exists_isMSequence_of_card_eq_two`: the numbers `1`,
  `(h_1(K) - D - 2) / 2` and `((h_i(K) - binom D i) - (h_{i-1}(K) - binom D (i - 1))) / 2` for
  `2 ≤ i ≤ D / 2` form an M-sequence.
* `TopComb.SymmetricSpheres.choose_sub_choose_le_of_card_eq_two`: the bounds
  `h_{i+1}(K) - h_i(K) ≥ binom D (i + 1) - binom D i` for `i + 1 ≤ D / 2`.

R. P. Stanley, *On the number of faces of centrally-symmetric simplicial polytopes*, Graphs and
Combinatorics 3 (1987), 55–66, proved these bounds for all centrally symmetric simplicial polytopes,
by the hard Lefschetz theorem for toric varieties. The proof here is restricted to separated
involutions, and does not need a polytope.
-/

@[expose] public section

open Finset Module PreAbstractSimplicialComplex AbstractSimplicialComplex TopComb.FaceRing
  TopComb.GTheorem TopComb.ManifoldFaceNumbers TopComb.Smith

namespace TopComb.SymmetricSpheres

/-- The alternating sums of the Betti numbers of the real projective space of dimension `d`. -/
theorem two_mul_sum_betti {d s : ℕ} (h1 : 1 ≤ s) (hs : s ≤ d) :
    2 * ∑ p ∈ range (s + 1), (-1 : ℤ) ^ (s - p) * ((if 2 ≤ p ∧ p ≤ d + 1 then 1 else 0 : ℕ) : ℤ) =
      1 + (-1) ^ s := by
  induction s, h1 using Nat.le_induction with
  | base => simp [sum_range_succ]
  | succ s h1 ih =>
    rw [sum_range_succ, Nat.sub_self, pow_zero,
      ite_eq_left (show 2 ≤ s + 1 ∧ s + 1 ≤ d + 1 by omega), mul_add]
    have h2 : ∀ p ∈ range (s + 1), (-1 : ℤ) ^ (s + 1 - p) *
        ((if 2 ≤ p ∧ p ≤ d + 1 then 1 else 0 : ℕ) : ℤ) =
          -((-1 : ℤ) ^ (s - p) * ((if 2 ≤ p ∧ p ≤ d + 1 then 1 else 0 : ℕ) : ℤ)) := fun p hp => by
      rw [Nat.succ_sub (by have := mem_range.mp hp; omega), pow_succ]
      ring
    rw [sum_congr rfl h2, sum_neg_distrib, mul_neg, ih (by omega), pow_succ]
    push_cast
    ring

section Quotient

variable {V : Type} [Finite V] [DecidableEq V] {K : AbstractSimplicialComplex V} {G : Type*}
  [Group G] [MulAction G V] [K.IsSimplicialAction G] {d : ℕ}

/-- **The numbers `h''_i` of the quotient by a free involution**:
`2 h''_i(K/G) = h_i(K) - binom D i` for `1 ≤ i ≤ d` and `D = d + 1`. -/
theorem two_mul_novikSwartzNumber_quotient [LinearOrder (MulAction.orbitRel.Quotient G V)]
    (hG : Nat.card G = 2) (hE : EdgeCondition K G) (hfree : ∀ (g : G) (v : V), g • v = v → g = 1)
    (hK : IsGorensteinStar (ZMod 2) K.toPreAbstractSimplicialComplex d) {i : ℕ} (h1 : 1 ≤ i)
    (hi : i ≤ d) :
    2 * novikSwartzNumber (ZMod 2) (K.quotient G).toPreAbstractSimplicialComplex (d + 1) i =
      K.toPreAbstractSimplicialComplex.hNumber (d + 1) i - ((d + 1).choose i : ℤ) := by
  have hreg := isRegularAction_of_edgeCondition hE
  have hfin : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have h2 := card_mul_hNumber_quotient (K := K) hfree (show i ≤ d + 1 by omega)
  rw [hG] at h2
  rw [novikSwartzNumber_eq (by omega)]
  simp only [finrank_homologyOfCard_quotient hG hfree hK]
  have h3 := two_mul_sum_betti h1 hi
  push_cast at h2 h3 ⊢
  linear_combination h2 - ((d + 1).choose i : ℤ) * h3

/-- **An M-sequence for homology spheres with a free involution** that satisfies the edge condition.
With `D = d + 1` and `h_i = h_i(K)` the numbers `g_0 = 1`, `g_1 = (h_1 - D - 2) / 2`,
`g_i = ((h_i - binom D i) - (h_{i-1} - binom D (i - 1))) / 2` for `2 ≤ i ≤ D / 2`, and `0` for
`i > D / 2` are an M-sequence. -/
theorem exists_isMSequence_of_card_eq_two (hd : d ≠ 0) (hG : Nat.card G = 2)
    (hE : EdgeCondition K G) (hfree : ∀ (g : G) (v : V), g • v = v → g = 1)
    (hK : IsGorensteinStar (ZMod 2) K.toPreAbstractSimplicialComplex d) :
    ∃ g : ℕ → ℕ, IsMSequence g ∧ g 0 = 1 ∧
      2 * (g 1 : ℤ) = K.toPreAbstractSimplicialComplex.hNumber (d + 1) 1 - (d + 1) - 2 ∧
      (∀ i, 1 ≤ i → 2 * (i + 1) ≤ d + 1 → 2 * (g (i + 1) : ℤ) =
        (K.toPreAbstractSimplicialComplex.hNumber (d + 1) (i + 1) - ((d + 1).choose (i + 1) : ℤ)) -
          (K.toPreAbstractSimplicialComplex.hNumber (d + 1) i - ((d + 1).choose i : ℤ))) ∧
      ∀ i, d + 1 < 2 * i → g i = 0 := by
  have hreg := isRegularAction_of_edgeCondition hE
  have hV : Finite (MulAction.orbitRel.Quotient G V) := Quotient.finite _
  let _ := orbitQuotientLinearOrder G V
  have hne : (K.quotient G).toPreAbstractSimplicialComplex ≠ ⊥ := by
    obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot hK.ne_bot
    intro h
    have h1 : σ.image (orbitQuotMk G) ∈ (K.quotient G).toPreAbstractSimplicialComplex :=
      mem_quotient_iff_image.mpr ⟨σ, hσ, rfl⟩
    rw [h] at h1
    exact notMem_bot h1
  have hQ : IsHomologyManifold (ZMod 2) (K.quotient G).toPreAbstractSimplicialComplex d :=
    isHomologyManifold_quotient hE hfree hK.isHomologyManifold
  obtain ⟨g, h1, h2, h3, h4⟩ := exists_isMSequence_of_isHomologyManifold hQ hne hd
  have key := fun {i : ℕ} => two_mul_novikSwartzNumber_quotient (i := i) hG hE hfree hK
  refine ⟨g, h1, h2, ?_, fun i hi hi' => ?_, h4⟩
  · have h5 := h3 0 (by omega)
    have h6 := key le_rfl (show 1 ≤ d by omega)
    have h7 : novikSwartzNumber (ZMod 2) (K.quotient G).toPreAbstractSimplicialComplex (d + 1) 0 =
        1 := by
      have := Fintype.ofFinite (MulAction.orbitRel.Quotient G V)
      rw [novikSwartzNumber, schenzelNumber_zero, finrank_homologyOfCard_zero hne]
      simp
    rw [zero_add, h7] at h5
    rw [Nat.choose_one_right] at h6
    push_cast at h6
    linarith
  · rw [← key hi (by omega), ← key (show 1 ≤ i + 1 by omega) (by omega), h3 i hi']
    ring

/-- **Lower bounds for the `h`-numbers of a homology sphere with a free involution** that satisfies
the edge condition: `h_{i+1} - h_i ≥ binom D (i + 1) - binom D i` for `i + 1 ≤ D / 2`, where
`D = d + 1`. -/
theorem choose_sub_choose_le_of_card_eq_two (hG : Nat.card G = 2)
    (hE : EdgeCondition K G) (hfree : ∀ (g : G) (v : V), g • v = v → g = 1)
    (hK : IsGorensteinStar (ZMod 2) K.toPreAbstractSimplicialComplex d) {i : ℕ}
    (hi : 2 * (i + 1) ≤ d + 1) :
    ((d + 1).choose (i + 1) : ℤ) - ((d + 1).choose i : ℤ) ≤
      K.toPreAbstractSimplicialComplex.hNumber (d + 1) (i + 1) -
        K.toPreAbstractSimplicialComplex.hNumber (d + 1) i := by
  obtain ⟨g, -, -, h1, h2, -⟩ := exists_isMSequence_of_card_eq_two (by omega) hG hE hfree hK
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [zero_add, Nat.choose_one_right, Nat.choose_zero_right, hNumber_zero]
    push_cast
    have := Int.natCast_nonneg (g 1)
    linarith
  · have := h2 i hi0 hi
    have := Int.natCast_nonneg (g (i + 1))
    linarith

end Quotient

end TopComb.SymmetricSpheres
