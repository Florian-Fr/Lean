module

public import TopComb.EquivariantHomotopy.CyclicSubgroupSums
public import TopComb.EquivariantHomotopy.CyclotomicDegreeSums
public import Mathlib.RepresentationTheory.Character

/-!
# Chapter II, Section 5: maps between complex representation spheres

T. tom Dieck, *Transformation Groups*, Section II.5, pp. 135–136, the algebraic statements for a
finite group `G`:

* the sum of the values of a character, `Σ_g a(g) = |G| dim a^G` (p. 135), and its regrouping
  (5.8) over conjugacy classes of cyclic subgroups, `a*(C)` being the sum of `a` over the
  generators of `C` (`TopComb.genSum`);
* Lemma (5.10) on the numbers `n(V − W, C) = Σ_{h ∈ C*} λ₋₁(W_C − V_C)(h)`
  (`TopComb.degreeSum`). A cyclic group `C` of order `c` with generator `γ` and a primitive
  `c`-th root of unity `ζ` are fixed; the nontrivial one-dimensional representations `V_i` of
  `V_C = ⊕ V_i` and `W_j` of `W_C = ⊕ W_j` are given by exponents, `V_i(γ) = ζ^{a i}`,
  `W_j(γ) = ζ^{b j}`, `c ∤ a i`, `c ∤ b j`, and the generators of `C` are `γ^k`, `k ∈ (ℤ/c)ˣ`.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open TopComb Finset Pointwise

/-- **II §5, p. 135**: for a finite-dimensional complex representation `V` of a finite group
`G` with character `a`, `Σ_g a(g) = |G| dim V^G`, hence `≡ 0 mod |G|`. -/
theorem unnumbered_II_5_p135_character_sum {G : Type*} [Group G] [Fintype G] (V : FDRep ℂ G) :
    ∑ g : G, V.character g = Nat.card G * Module.finrank ℂ (Representation.invariants V.ρ) := by
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hG
  rw [← FDRep.average_char_eq_finrank_invariants V, ← mul_assoc, mul_inv_cancel₀ hG, one_mul]

/-- **Display II(5.8)** (p. 135). For a class function `a` on a finite group `G`,
`Σ_{g ∈ G} a(g) = Σ_(C) |G| |NC|⁻¹ a*(C)`, the sum over the conjugacy classes `(C)` of subgroups
(a representative `C` of each), `a*(C)` the sum of `a` over the generators of `C`; only the
classes of cyclic subgroups contribute (`TopComb.genSum_eq_zero_of_not_isCyclic`). -/
theorem display_II_5_8 {G : Type*} [Group G] [Fintype G] (a : G → ℂ)
    (ha : ∀ g h : G, a (h * g * h⁻¹) = a g) :
    ∑ g, a g = ∑ᶠ ω : MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G),
      (Nat.card G : ℂ) / Nat.card (Subgroup.normalizer (ω.out : Set G)) * genSum a ω.out := by
  rw [sum_eq_sum_conjClasses_index_smul_genSum a ha]
  refine finsum_congr fun ω ↦ ?_
  set N := Subgroup.normalizer (ω.out : Set G)
  have hN : (Nat.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [nsmul_eq_mul, ← N.card_mul_index, Nat.cast_mul, mul_div_cancel_left₀ _ hN]

/-- **Lemma II(5.10)** (p. 136), first part: `n(V − W, C)` is a rational number. -/
theorem lemma_II_5_10_rat {ι κ : Type*} [Fintype ι] [Fintype κ] {c : ℕ} [NeZero c] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ c) (a : ι → ℕ) (b : κ → ℕ) : ∃ q : ℚ, degreeSum c ζ a b = q :=
  exists_rat_degreeSum hζ a b

/-- **Lemma II(5.10)** (p. 136), second part, under a hypothesis on the characters (see
"Differences from the book"): if each `V_i` has a power `W_{σ i}` among the `W_j`, for an
injective `σ` (so `dim V_C ≤ dim W_C`), then `n(V − W, C)` is an integer. This holds when
`dim V^D = dim W^D` for all subgroups `D` of `C`, as in (5.14). -/
theorem lemma_II_5_10_int {ι κ : Type*} [Fintype ι] [Fintype κ] {c : ℕ} [NeZero c] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ c) (a : ι → ℕ) (b : κ → ℕ) (ha : ∀ i, ¬ c ∣ a i) (σ : ι ↪ κ)
    (hσ : ∀ i, ∃ t : ℕ, b (σ i) ≡ t * a i [MOD c]) : ∃ z : ℤ, degreeSum c ζ a b = z :=
  exists_int_degreeSum hζ a b ha σ hσ

/-- **Lemma II(5.10)** (p. 136), third part: if `C` is the trivial group, `n(V − W, C) = 1`. -/
theorem lemma_II_5_10_trivial {ι κ : Type*} [Fintype ι] [Fintype κ] (ζ : ℂ) (a : ι → ℕ)
    (b : κ → ℕ) (ha : ∀ i, ¬ 1 ∣ a i) (hb : ∀ j, ¬ 1 ∣ b j) : degreeSum 1 ζ a b = 1 :=
  degreeSum_of_eq_one ζ a b ha hb

end TomDieck
