module

public import TopComb.Cech.FloydCircle
public import TopComb.Cech.FloydEuler
public import TopComb.Cech.OrbitCylinderAction
public import TopComb.Smith.InvariantBound.InvariantCohomology

/-!
# Chapter III, Section 6: the inequality with the invariants of the cohomology

tom Dieck, *Transformation Groups*, Proposition III (6.6), p. 220: under the hypotheses (6.1), for
each integer `k ≥ 0`,
`dim H^{k-d}(X/G, A/G ∪ X^G) + ∑_{k ≤ i} dim Hⁱ(X^G, A^G) ≤ ∑_{k ≤ i} dim Hⁱ(X, A)^G`, `d = dim G`;
for `p = 0` the sums are over the `i ≥ k` with `i ≡ k` mod `2`.

**Setting** (as in `TomDieck/ChapterIII/Section6.lean`). The spaces are finitistic paracompact
Hausdorff spaces with Čech cohomology (`TopComb.Cech.cohomology`), with coefficients `𝔽_p` for
`G = ℤ/p` and `ℚ` for `G = S¹`. Dimensions are `TopComb.rankENat` in `ℕ∞`. `Hⁱ(X, A)^G` is the
submodule of invariants of the representation `TopComb.Cech.cohomologyRep` of `G` on `Hⁱ(X, A)`,
in which `g` acts by the map of the translation by `g⁻¹`; a class is invariant exactly when the
maps of all translations fix it (`TopComb.Cech.mem_cohomologyRep_invariants_iff`). For `d = 1` the
first term is `TopComb.Cech.shiftRank`, which is `0` for `k = 0`.

* (6.6), `p ≠ 0`: `proposition_III_6_6_prime`.
* (6.6), `p = 0`: `proposition_III_6_6_circle`.

The proofs use the Smith sequences and the Smith–Gysin sequence, not the spectral sequence of
(6.2)–(6.5).
-/

@[expose] public section

noncomputable section

open MulAction TopComb TopComb.Cech Set
open scoped Pointwise

namespace TomDieck

universe u

/-- **Proposition (6.6)** (p. 220), `p ≠ 0`: let `G = ℤ/p`, `K = 𝔽_p`, and let `dim_K ⊕ Hⁱ(X, A)`
be finite. Then for each `k ≥ 0`
`dim Hᵏ(X/G, A/G ∪ X^G) + ∑_{k ≤ i} dim Hⁱ(X^G, A^G) ≤ ∑_{k ≤ i} dim Hⁱ(X, A)^G`,
and `dim_K ⊕ Hⁱ(X/G, A/G)` and `dim_K ⊕ Hⁱ(X^G, A^G)` are finite. -/
theorem proposition_III_6_6_prime {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p) {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (hX : Finitistic X) {A : Set X} (hAc : IsClosed A)
    (hA : ∀ g : G, g • A ⊆ A)
    (hfin : ∑' j, rankENat (ZMod p)
      (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) j) < ⊤) :
    (∀ k : ℕ, rankENat (ZMod p) (cohomology PUnit.{1} (orbitRel.Quotient G X)
          (Quotient.mk (orbitRel G X) '' A ∪ Quotient.mk (orbitRel G X) '' fixedPoints G X)
          (Smith.fieldCoeff.{0, u} (ZMod p)) k) +
        ∑' i : Set.Ici k, rankENat (ZMod p) (cohomology PUnit.{1} (fixedPoints G X)
          (Subtype.val ⁻¹' A) (Smith.fieldCoeff.{0, u} (ZMod p)) i) ≤
      ∑' i : Set.Ici k, rankENat (ZMod p)
        (cohomologyRep (Smith.fieldCoeff.{0, u} (ZMod p)) i hA).invariants) ∧
    ∑' j, rankENat (ZMod p) (cohomology PUnit.{1} (orbitRel.Quotient G X)
      (Quotient.mk (orbitRel G X) '' A) (Smith.fieldCoeff.{0, u} (ZMod p)) j) < ⊤ ∧
    ∑' j, rankENat (ZMod p) (cohomology PUnit.{1} (fixedPoints G X) (Subtype.val ⁻¹' A)
      (Smith.fieldCoeff.{0, u} (ZMod p)) j) < ⊤ := by
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ (Fact.out : p.Prime).ne_zero)
  have : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have h := floyd_euler hA (Smith.fieldCoeff.{0, u} (ZMod p)) hAc hG hg hX hfin
  refine ⟨fun k => ?_, h.2.1, h.1⟩
  rw [← image_union]
  exact rank_orbit_add_tsum_fixed_le_invariants hA _ hAc hG hg hX hfin k

/-- **Proposition (6.6)** (p. 220), `p = 0`: let `G = S¹` act with finitely many orbit types,
let `K = ℚ`, and let `⊕ Hⁱ(X, A)` be finite-dimensional. Then for each `k ≥ 0`
`dim H^{k-1}(X/G, A/G ∪ X^G) + ∑ dim Hⁱ(X^G, A^G) ≤ ∑ dim Hⁱ(X, A)^G`, the sums over the
`i = k + 2 j`, `j ≥ 0`, and `⊕ Hⁱ(X/G, A/G)` and `⊕ Hⁱ(X^G, A^G)` are finite-dimensional. -/
theorem proposition_III_6_6_circle {X : Type u} [TopologicalSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X] [T2Space X] [ParacompactSpace X]
    (hX : Finitistic (orbitRel.Quotient Circle X))
    (horb : (range fun x : X => stabilizer Circle x).Finite) {A : Set X} (hAc : IsClosed A)
    (hA : ∀ g : Circle, g • A ⊆ A) (hfin : CohomologyFG X A (Smith.fieldCoeff.{0, u} ℚ)) :
    (∀ k : ℕ, shiftRank (fun i => rankENat ℚ (cohomology PUnit.{1} (orbitRel.Quotient Circle X)
          (Quotient.mk (orbitRel Circle X) '' A ∪
            Quotient.mk (orbitRel Circle X) '' fixedPoints Circle X)
          (Smith.fieldCoeff.{0, u} ℚ) i)) k +
        ∑' j, rankENat ℚ (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A)
          (Smith.fieldCoeff.{0, u} ℚ) (k + 2 * j)) ≤
      ∑' j, rankENat ℚ
        (cohomologyRep (Smith.fieldCoeff.{0, u} ℚ) (k + 2 * j) hA).invariants) ∧
    CohomologyFG (orbitRel.Quotient Circle X) (Quotient.mk (orbitRel Circle X) '' A)
      (Smith.fieldCoeff.{0, u} ℚ) ∧
    CohomologyFG (fixedPoints Circle X) (Subtype.val ⁻¹' A) (Smith.fieldCoeff.{0, u} ℚ) := by
  have h := cohomologyFG_fixed_orbit_of_rational hX horb hA hAc _ hfin
  refine ⟨fun k => (shiftRank_add_tsum_fixed_le_of_finite hX horb hA hAc
    (Smith.fieldCoeff.{0, u} ℚ) k).trans (tsum_le_tsum fun j => ?_), h.2, h.1⟩
  -- the circle is path connected, so every class is invariant
  have htop : (cohomologyRep (Smith.fieldCoeff.{0, u} ℚ) (k + 2 * j) hA).invariants = ⊤ :=
    eq_top_iff.2 fun x _ => (mem_cohomologyRep_invariants_iff _ _ hA x).2 fun g => by
      rw [smulCohomologyMap_eq_one_of_joined _ _ hA (PathConnectedSpace.joined 1 g)]
      rfl
  rw [htop]
  exact (rankENat_congr Submodule.topEquiv).ge

end TomDieck
