module

public import TopComb.ConfigurationCells.EuclideanHomology
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Finsupp.Weight

/-!
# The homology of the unordered configuration spaces (Section 4)

Corollary 4.15: the homology of `F(ℝ^d,k)/𝔖_k` with coefficients in `𝔽₂` in terms of the monomials
of weight `k` in the polynomial ring with the generators `u_L` and `Q_{i₁} ⋯ Q_{i_s} u_L`.

* `Generator`, `Generator.weight`, `Generator.degree`: the generators, their weights and degrees;
* `monomialSpan`: the space spanned by the monomials of a given weight and degree;
* `monomialBasis`: these monomials form a basis;
* `corollary_4_15`: the isomorphism of vector spaces;
* `corollary_4_15_cohomology`: the dimension of the cohomology.
-/

@[expose] public section

noncomputable section

open TopComb.Height (F H)
open TopComb.Geometry (UnorderedEuclidean)
open TopComb.ConfigurationCells
open Module

namespace ConfigurationSpacesModTwo

/-- The generators `u_L` and `Q_{i₁} Q_{i₂} ⋯ Q_{i_s} u_L` with `s ≥ 1` and
`1 ≤ i₁ ≤ i₂ ≤ ⋯ ≤ i_s ≤ d - 1`, given by the sequences `i₁, …, i_s`. The empty sequence stands for
`u_L`. -/
abbrev Generator (d : ℕ) : Type := {I : List ℕ // I.Pairwise (· ≤ ·) ∧ ∀ i ∈ I, 1 ≤ i ∧ i ≤ d - 1}

/-- The weight: `u_L` has the weight `1`, and each operation doubles the weight. -/
def Generator.weight {d : ℕ} (I : Generator d) : ℕ := I.1.foldr (fun _ w ↦ 2 * w) 1

/-- The degree: `u_L` has the degree `L`, and `Q_i x` has the degree `i + 2 |x|`. -/
def Generator.degree {d : ℕ} (L : ℕ) (I : Generator d) : ℕ := I.1.foldr (fun i e ↦ i + 2 * e) L

/-- The subspace of the polynomial ring `𝔽₂[{u_L} ∪ {Q_{i₁} ⋯ Q_{i_s} u_L}]` spanned by the
monomials of weight `k` and degree `m`. -/
def monomialSpan (d L k m : ℕ) : Submodule F (MvPolynomial (Generator d) F) :=
  Submodule.span F {p | ∃ e : Generator d →₀ ℕ, Finsupp.weight Generator.weight e = k ∧
    Finsupp.weight (Generator.degree L) e = m ∧ p = MvPolynomial.monomial e 1}

theorem Generator.weight_eq {d : ℕ} (I : Generator d) : I.weight = 2 ^ I.1.length := by
  unfold Generator.weight
  induction I.1 with
  | nil => rfl
  | cons i I ih =>
    rw [List.foldr_cons, ih, List.length_cons, pow_succ, mul_comm]

theorem Generator.degree_eq {d : ℕ} (L : ℕ) (I : Generator d) :
    I.degree L = lowerDegree I.1 + 2 ^ I.1.length * L := by
  unfold Generator.degree
  induction I.1 with
  | nil => simp [lowerDegree]
  | cons i I ih =>
    rw [List.foldr_cons, ih, List.length_cons, pow_succ, lowerDegree]
    ring

theorem weight_eq_sum {d : ℕ} (f : Generator d → ℕ) (e : Generator d →₀ ℕ) :
    Finsupp.weight f e = ((Finsupp.toMultiset e).map f).sum := by
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add e e' h h' => rw [map_add, map_add, Multiset.map_add, Multiset.sum_add, h, h']
  | single I n => simp [Finsupp.weight_apply, Multiset.map_nsmul, Multiset.sum_nsmul]

/-- The exponents of the monomials of weight `k` and degree `i + kL` as multisets of sequences. -/
def monomialEquiv (d L k i : ℕ) : {e : Generator d →₀ ℕ // Finsupp.weight Generator.weight e = k ∧
    Finsupp.weight (Generator.degree L) e = i + k * L} ≃ IndexMonomial (d - 1) k i :=
  Finsupp.orderIsoMultiset.toEquiv.subtypeEquiv fun e ↦ by
    rw [weight_eq_sum, weight_eq_sum, funext Generator.weight_eq,
      funext (Generator.degree_eq L), Multiset.sum_map_add, Multiset.sum_map_mul_right]
    refine and_congr_right fun h ↦ ?_
    rw [h, Nat.add_right_cancel_iff]
    rfl

/-- The monomials of weight `k` and degree `i + kL` form a basis of the space that they span. -/
def monomialBasis (d L k i : ℕ) :
    Basis (IndexMonomial (d - 1) k i) F (monomialSpan d L k (i + k * L)) :=
  let b : {e : Generator d →₀ ℕ // Finsupp.weight Generator.weight e = k ∧
      Finsupp.weight (Generator.degree L) e = i + k * L} → MvPolynomial (Generator d) F :=
    fun e ↦ MvPolynomial.monomial e.1 1
  have hb : LinearIndependent F b := by
    have := (MvPolynomial.basisMonomials (Generator d) F).linearIndependent.comp _
      (Subtype.val_injective (p := fun e : Generator d →₀ ℕ ↦
        Finsupp.weight Generator.weight e = k ∧
          Finsupp.weight (Generator.degree L) e = i + k * L))
    rwa [MvPolynomial.coe_basisMonomials] at this
  have h : Submodule.span F (Set.range b) = monomialSpan d L k (i + k * L) := by
    refine congrArg (Submodule.span F) (Set.ext fun p ↦ ⟨?_, ?_⟩)
    · rintro ⟨e, rfl⟩
      exact ⟨e.1, e.2.1, e.2.2, rfl⟩
    · rintro ⟨e, h₁, h₂, rfl⟩
      exact ⟨⟨e, h₁, h₂⟩, rfl⟩
  ((Basis.span hb).map (LinearEquiv.ofEq _ _ h)).reindex (monomialEquiv d L k i)

/-- **Corollary 4.15.** For `d ≥ 2`, `k ≥ 1`, `L ≥ 1` and `0 ≤ i ≤ (d - 1)(k - 1)` the homology
group `H_i(F(ℝ^d,k)/𝔖_k; 𝔽₂)` is isomorphic to the vector space spanned by all monomials of degree
`i + kL` of the polynomial ring `𝔽₂[{u_L} ∪ {Q_{i₁} ⋯ Q_{i_s} u_L}]` whose weights are `k`. -/
theorem corollary_4_15 {d k L i : ℕ} (hd : 2 ≤ d) (_hk : 1 ≤ k) (_hL : 1 ≤ L)
    (_hi : i ≤ (d - 1) * (k - 1)) :
    Nonempty (HomologyModTwo (UnorderedEuclidean d k) i ≃ₗ[F] monomialSpan d L k (i + k * L)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hd)
  have := Module.Finite.of_basis (monomialBasis (d + 1) L k i)
  refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
  rw [finrank_homology_unorderedEuclidean, finrank_eq_nat_card_basis (monomialBasis (d + 1) L k i)]
  rfl

/-- The dimension of `H^i(F(ℝ^d,k)/𝔖_k; 𝔽₂)` is the number of these monomials. -/
theorem corollary_4_15_cohomology {d k L i : ℕ} (hd : 2 ≤ d) :
    finrank F (H (UnorderedEuclidean d k) i) = finrank F (monomialSpan d L k (i + k * L)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hd)
  rw [finrank_unorderedEuclidean, finrank_eq_nat_card_basis (monomialBasis (d + 1) L k i)]
  rfl

end ConfigurationSpacesModTwo
