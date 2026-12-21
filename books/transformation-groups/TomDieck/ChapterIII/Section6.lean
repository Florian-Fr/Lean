module

public import Mathlib.RepresentationTheory.Basic
public import TopComb.Cech.Acyclic
public import TopComb.Cech.FloydCircle
public import TopComb.Cech.FloydEuler
public import TopComb.Cech.GradedFinite
public import TopComb.GroupTheory.PGroupTrivialFiltration
public import TopComb.TransformationGroups.OrbitFundamentalGroup
public import TopComb.TransformationGroups.PathLifting

/-!
# Chapter III, Section 6: Euler characteristics, acyclic orbit spaces, path lifting

tom Dieck, *Transformation Groups*, III.6 (pp. 218–223): Theorem (6.7), the display (6.10),
Lemma (6.11), Theorem (6.12), Theorem (6.13) and Corollary (6.14).

**Setting** (as in `TomDieck/ChapterIII/Section4Smith.lean`). The book's standing hypotheses
(6.1) are finite-dimensional `G`-complexes of finite orbit type; here the spaces are finitistic
paracompact Hausdorff spaces with Čech cohomology (`TopComb.Cech.cohomology`), with coefficients
`𝔽_p` for `G = ℤ/p` and `ℚ` for `G = S¹`. Euler characteristics are
`TopComb.gradedEulerChar`, defined when the total rank is finite.
-/

@[expose] public section

noncomputable section

open MulAction TopComb TopComb.Cech Set
open scoped Pointwise

namespace TomDieck

universe u

section CyclicPrime

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p) (g : G)
  (hg : ∀ h : G, h ∈ Subgroup.zpowers g) {X : Type u} [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X] (hX : Finitistic X)
  {A : Set X} (hAc : IsClosed A) (hA : ∀ g : G, g • A ⊆ A)

include hG hg hX hAc hA in
/-- **Theorem (6.7)(i)** (p. 220), `p ≠ 0`: for `G = ℤ/p` and `K = 𝔽_p`, if `dim_K ⊕ Hⁱ(X, A)`
is finite, then the Euler characteristics of `(X^G, A^G)` and `(X/G, A/G)` are defined and
`χ(X, A) + (p − 1) χ(X^G, A^G) = p χ(X/G, A/G)`. -/
theorem theorem_III_6_7_i
    (hfin : ∑' j, rankENat (ZMod p)
      (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) j) < ⊤) :
    ∑' j, rankENat (ZMod p) (cohomology PUnit.{1} (fixedPoints G X) (Subtype.val ⁻¹' A)
        (Smith.fieldCoeff.{0, u} (ZMod p)) j) < ⊤ ∧
      ∑' j, rankENat (ZMod p) (cohomology PUnit.{1} (orbitRel.Quotient G X)
        (Quotient.mk (orbitRel G X) '' A) (Smith.fieldCoeff.{0, u} (ZMod p)) j) < ⊤ ∧
      gradedEulerChar (ZMod p)
          (fun j => (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) +
          ((p : ℤ) - 1) * gradedEulerChar (ZMod p) (fun j =>
            (cohomology PUnit.{1} (fixedPoints G X) (Subtype.val ⁻¹' A)
              (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) =
        (p : ℤ) * gradedEulerChar (ZMod p) (fun j => (cohomology PUnit.{1}
          (orbitRel.Quotient G X) (Quotient.mk (orbitRel G X) '' A)
            (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) := by
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ (Fact.out : p.Prime).ne_zero)
  exact floyd_euler hA _ hAc hG hg hX hfin

end CyclicPrime

section Circle

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] (hB : Finitistic (orbitRel.Quotient Circle X))
  (hfin : (range fun x : X => stabilizer Circle x).Finite)

include hB hfin in
/-- **Theorem (6.7)(ii)** (p. 220), `p = 0`: for `G = S¹` with finitely many orbit types and
`K = ℚ`, if `H*(X, A; ℚ)` is finite-dimensional, then `χ(X, A) = χ(X^G, A^G)`. -/
theorem theorem_III_6_7_ii {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A)
    (h : CohomologyFG X A (Smith.fieldCoeff.{0, u} ℚ)) :
    gradedEulerChar ℚ (fun i => cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} ℚ) i) =
      gradedEulerChar ℚ (fun i => cohomology PUnit.{1} (fixedPoints Circle X)
        (Subtype.val ⁻¹' A) (Smith.fieldCoeff.{0, u} ℚ) i) :=
  gradedEulerChar_eq_of_finite hB hfin hA hAc _ h

end Circle

section Additivity

variable {K : Type} [Field K] {U V W : ℕ → Type u} [∀ i, AddCommGroup (U i)]
  [∀ i, Module K (U i)] [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

/-- **Display (6.10)** (p. 220): additivity of Euler characteristics along the long exact
sequence `⋯ → bⁱ(M₁) → bⁱ(M₂) → bⁱ(M₃) → bⁱ⁺¹(M₁) → ⋯` of a short exact coefficient sequence.
Stated for every long exact sequence `U⁰ → V⁰ → W⁰ → U¹ → ⋯` of `K`-vector spaces starting
with an injection: if `χ(U)` and `χ(W)` are defined (finite total dimension), then `χ(V)` is
defined and `χ(V) = χ(U) + χ(W)`. -/
theorem display_III_6_10 (f : ∀ i, U i →ₗ[K] V i) (g : ∀ i, V i →ₗ[K] W i)
    (d : ∀ i, W i →ₗ[K] U (i + 1)) (hfg : ∀ i, Function.Exact (f i) (g i))
    (hgd : ∀ i, Function.Exact (g i) (d i)) (hdf : ∀ i, Function.Exact (d i) (f (i + 1)))
    (hf0 : Function.Injective (f 0)) (hU : GradedFG K U) (hW : GradedFG K W) :
    GradedFG K V ∧ gradedEulerChar K V =
      gradedEulerChar K U + gradedEulerChar K W := by
  have hV := GradedFG.of_longExact_middle f g hfg hU hW
  refine ⟨hV, ?_⟩
  obtain ⟨hUf, a, ha⟩ := hU
  obtain ⟨hVf, b, hb⟩ := hV
  obtain ⟨hWf, c, hc⟩ := hW
  have := hUf
  have := hVf
  have := hWf
  exact gradedEulerChar_of_exact_up f g d hfg hgd hdf hf0 (a + b + c + 1)
    (fun n hn => ha n (by omega)) (fun n hn => hb n (by omega)) (fun n hn => hc n (by omega))

end Additivity

section Filtration

variable (p : ℕ) [Fact p.Prime]

/-- **Lemma (6.11)** (p. 220): the group ring `K[G]`, `K = 𝔽_p`, `G = ℤ/p`, has a filtration
by `K[G]`-submodules `0 = M₀ ⊆ M₁ ⊆ ⋯ ⊆ M_p = K[G]` with `M_{i+1}/M_i ≅ K` the trivial module:
`M_{i+1} = M_i + K v` with `v ∉ M_i` and `g v − v ∈ M_i`. The group ring is the regular
representation `Representation.ofMulAction` on `MonoidAlgebra K G`. -/
theorem lemma_III_6_11 :
    ∃ M : ℕ → Submodule (ZMod p) (MonoidAlgebra (ZMod p) (Multiplicative (ZMod p))),
      IsTrivialFiltration
        (Representation.ofMulAction (ZMod p) (Multiplicative (ZMod p)) (Multiplicative (ZMod p)))
        ⊥ p M := by
  have hG : IsPGroup p (Multiplicative (ZMod p)) :=
    IsPGroup.of_card (n := 1) (by simp [Nat.card_eq_fintype_card])
  have hdim : Module.finrank (ZMod p) (MonoidAlgebra (ZMod p) (Multiplicative (ZMod p))) = p := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod p)) (ZMod p))]
    simp
  obtain ⟨M, hM⟩ := exists_trivialFiltration_of_isPGroup p hG
    (Representation.ofMulAction (ZMod p) (Multiplicative (ZMod p)) (Multiplicative (ZMod p)))
  refine ⟨M, ?_⟩
  rwa [hdim] at hM

end Filtration

section Acyclic

/-- **Theorem (6.12)** (p. 222): for a finite group `G` acting on a finite-dimensional
`G`-complex `X` with `H̃*(X; ℤ) = 0`, also `H̃*(X/G; ℤ) = 0`. Here `X` is a finitistic
paracompact Hausdorff space and `H̃*` is reduced integral Čech cohomology
(`TopComb.Cech.IsAcyclic`: `X` is nonempty and `Ȟ*(pt) → Ȟ*(X)` is an isomorphism). -/
theorem theorem_III_6_12 {G : Type*} [Group G] [Finite G] {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hX : Finitistic X) (hac : IsAcyclic X) : IsAcyclic (orbitRel.Quotient G X) :=
  hac.quotient hX

end Acyclic

section PathLifting

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {X : Type*} [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ContinuousSMul G X]

include hG

/-- **Theorem (6.13)** (p. 222): for a compact Lie group `G` and a `G`-space `X`, every path
`f : [0, 1] → X/G` lifts along the orbit map to a path `F : [0, 1] → X`. Stated for Hausdorff
`X`; a compact Lie group is a compact group with `TopologicalGroup.IsFiniteDimRealLieGroup`. -/
theorem theorem_III_6_13 (f : C(unitInterval, orbitRel.Quotient G X)) :
    ∃ F : C(unitInterval, X), ∀ t, Quotient.mk (orbitRel G X) (F t) = f t :=
  exists_lift_path hG f

/-- **Corollary (6.14)** (p. 222): if `X` is arcwise connected and some orbit is connected, then
the orbit map induces a surjection `π₁(X) → π₁(X/G)`. Stated for Hausdorff `X`. -/
theorem corollary_III_6_14 [PathConnectedSpace X] (h : ∃ x : X, IsConnected (orbit G x))
    (x : X) : Function.Surjective (FundamentalGroup.map (orbitMap G X) x) :=
  fundamentalGroup_map_orbitMap_surjective hG h x

end PathLifting

end TomDieck
