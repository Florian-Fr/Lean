module

public import TopComb.Volovikov.CohomologySphere
public import TopComb.Volovikov.Representation

import TopComb.Volovikov.SerreEdgeBorel

@[expose] public section

/-! # Volovikov's character-family and representation theorems for acyclic spaces -/

noncomputable section

open Module

namespace TopComb.Volovikov

/-- Vanishing reduced mod-`p` cohomology through degree `n` gives a Volovikov index
of at least `n + 2`. -/
theorem le_volovikovIndex_of_acyclicThrough {p : ℕ} [Fact p.Prime]
    {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {n : ℕ} (hX : AcyclicThrough (ZMod p) X n) :
    ((n + 2 : ℕ) : ℕ∞) ≤ volovikovIndex p G X := by
  let : PathConnectedSpace X :=
    pathConnectedSpace_of_finrank_singularCohomology_zero_eq_one (ZMod p) (TopCat.of X) hX.1
  exact le_volovikovIndex_of_isZero_positiveHomology fun j hj hjn =>
    isZero_singularHomology_of_subsingleton_singularCohomology (ZMod p) (TopCat.of X) j
      (hX.2 j (Nat.pos_of_ne_zero hj) hjn)

/-- A finite family of continuous functions transforming by nontrivial characters has a common zero
on a space acyclic through `Fintype.card ι * periodicityDegree p - 1` over `ZMod p`.
At `p = 2` the functions are required to be real-valued. -/
theorem exists_common_zero_of_acyclicThrough {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    {ι : Type} [Fintype ι] (χ : ι → (G →* Multiplicative (ZMod p))) (hχ : ∀ j, χ j ≠ 1)
    {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hX : AcyclicThrough (ZMod p) X (Fintype.card ι * periodicityDegree p - 1))
    (φ : ι → X → ℂ) (hφ : ∀ j, Continuous (φ j))
    (heq : ∀ j (g : G) x, φ j (g • x) = ζ p ^ (Multiplicative.toAdd (χ j g)).val * φ j x)
    (hreal : p = 2 → ∀ j x, (φ j x).im = 0) : ∃ x, ∀ j, φ j x = 0 := by
  by_contra! hno
  have hlower := le_volovikovIndex_of_acyclicThrough (G := G) hX
  have hupper := volovikovIndex_le_of_characters hcomm hexp χ hχ φ hφ heq hreal hno
  have h := Nat.cast_le.mp (hlower.trans hupper)
  omega

end TopComb.Volovikov

namespace TopComb

open Volovikov

/-- A continuous equivariant map into a real representation without nonzero fixed vectors
has a zero when the source is mod-`p` acyclic through one less than the real dimension of the
representation. -/
theorem exists_eq_zero_of_representation_of_acyclicThrough
    {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] (ρ : Representation ℝ G V)
    (hfix : ∀ v, (∀ g, ρ g v = v) → v = 0) {X : Type} [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (hX : AcyclicThrough (ZMod p) X (finrank ℝ V - 1))
    {Φ : X → V} (hΦ : Continuous Φ) (hΦe : ∀ (g : G) (x : X), Φ (g • x) = ρ g (Φ x)) :
    ∃ x, Φ x = 0 := by
  classical
  let := Fintype.ofFinite G
  let : Finite (G →* Multiplicative (ZMod p)) :=
    Finite.of_injective (fun χ : G →* Multiplicative (ZMod p) => (χ : G → _)) DFunLike.coe_injective
  let := Fintype.ofFinite (G →* Multiplicative (ZMod p))
  obtain ⟨m, χ, φ, hχ, hφ, hreal, hzero, hcount⟩ :=
    exists_charFamily ρ (fun g hg => exists_hom_ne_one_of_comm hcomm hexp hg) hfix ⊤
      fun _ _ _ => Submodule.mem_top
  rw [finrank_top] at hcount
  have hac : AcyclicThrough (ZMod p) X (Fintype.card (Fin m) * periodicityDegree p - 1) :=
    ⟨hX.1, fun j hj hjm => hX.2 j hj (by rw [Fintype.card_fin] at hjm; omega)⟩
  obtain ⟨x, hx⟩ := exists_common_zero_of_acyclicThrough hcomm hexp χ hχ hac (fun j x => φ j (Φ x))
    (fun j => (φ j).continuous_of_finiteDimensional.comp hΦ)
    (fun j g x => by
      rw [ζ_pow_val]
      exact (congrArg (φ j) (hΦe g x)).trans (hφ j g (Φ x)))
    (fun h2 j x => hreal h2 j _)
  exact ⟨x, hzero _ Submodule.mem_top hx⟩

end TopComb
