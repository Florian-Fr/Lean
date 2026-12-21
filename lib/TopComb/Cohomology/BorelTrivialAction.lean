module

public import PaperLib.AlgebraicTopology.Equivariant.BorelConstruction
public import TopComb.Cohomology.CyclicCohomologyRing
public import TopComb.Volovikov.Kunneth

/-!
# Borel cohomology of trivial actions

If a finite group `G` acts trivially on `X`, then `X_G = EG ×_G X ≅ BG × X`
(`AlgebraicTopology.borelTrivialHomeomorph`), and over a field `k` the Künneth theorem gives

`⨁_{p + q = n} Hᵖ(BG; k) ⊗ H^q(X; k) ≅ Hⁿ_G(X; k)`, `u ⊗ v ↦ pr₁^* u ⌣ pr₂^* v`

(`TopComb.bijective_borelTrivialKunneth`), because the homology of `BG` is finite-dimensional
in every degree. For `G = ℤ/p` and `k = 𝔽_p`, where `Hᵖ(BG; 𝔽_p)` is one-dimensional, this gives
`dim Hⁿ_G(X; 𝔽_p) = ∑_{i ≤ n} dim Hⁱ(X; 𝔽_p)` (`TopComb.finrank_borelCohomology_trivial_zmod`).

These are T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), III.1, p. 180, and III.(4.19),
p. 201.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology
open scoped DirectSum TensorProduct

namespace TopComb

section Kunneth

variable (k : Type) [Field k] {G X : Type} [Group G] [Finite G] [TopologicalSpace X]
  [MulAction G X] (hX : ∀ (g : G) (x : X), g • x = x)

/-- The homeomorphism `X_G ≅ BG × X` for a trivial action, as a map in `TopCat`. -/
def borelTrivialIso : TopCat.of (borelSpace G X) ≅
    TopCat.of (classifyingSpace G) ⊗ TopCat.of X :=
  TopCat.isoOfHomeo (borelTrivialHomeomorph hX)

/-- The Künneth map for a trivial action,
`⨁_{p + q = n} Hᵖ(BG; k) ⊗ H^q(X; k) → Hⁿ_G(X; k)`, `u ⊗ v ↦ pr₁^* u ⌣ pr₂^* v` pulled back to
`X_G ≅ BG × X`. -/
def borelTrivialKunneth (n : ℕ) :
    Volovikov.KSource k (TopCat.of (classifyingSpace G)) (TopCat.of X) n →ₗ[k]
      (TopCat.of (borelSpace G X)).singularCohomology (𝟙_ (ModuleCat.{0} k)) k
        (𝟙_ (ModuleCat.{0} k)) n :=
  (TopCat.singularCohomologyMap (borelTrivialIso hX).hom n).hom ∘ₗ
    Volovikov.kunnethCup k (TopCat.of (classifyingSpace G)) (TopCat.of X) n

/-- **The Künneth formula for trivial actions** (tom Dieck III.1, p. 180): for a finite group `G`
acting trivially on `X` and a field `k`, the Künneth map
`⨁_{p + q = n} Hᵖ(BG; k) ⊗ H^q(X; k) → Hⁿ_G(X; k)` is bijective. -/
theorem bijective_borelTrivialKunneth (n : ℕ) :
    Function.Bijective (borelTrivialKunneth k hX n) := by
  have hiso : IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} k)) (k := k)
      (M := 𝟙_ (ModuleCat.{0} k)) (borelTrivialIso hX).hom n) := by
    refine ⟨TopCat.singularCohomologyMap (borelTrivialIso hX).inv n, ?_, ?_⟩
    · rw [← TopCat.singularCohomologyMap_comp, Iso.inv_hom_id, TopCat.singularCohomologyMap_id]
    · rw [← TopCat.singularCohomologyMap_comp, Iso.hom_inv_id, TopCat.singularCohomologyMap_id]
  exact (ConcreteCategory.bijective_of_isIso (TopCat.singularCohomologyMap
      (R := 𝟙_ (ModuleCat.{0} k)) (k := k) (M := 𝟙_ (ModuleCat.{0} k))
      (borelTrivialIso hX).hom n)).comp
    (Volovikov.bijective_kunnethCup k _ _
      (fun p => Volovikov.finite_singularHomology_classifyingSpace k G p) n)

end Kunneth

section ZMod

variable (p : ℕ) [Fact p.Prime] {X : Type} [TopologicalSpace X]
  [MulAction (Multiplicative (ZMod p)) X] (hX : ∀ (g : Multiplicative (ZMod p)) (x : X), g • x = x)

/-- The pairs `(p, q)` with `p + q = n` are indexed by `q ∈ Fin (n + 1)`. -/
def antidiagonalEquivFin (n : ℕ) : {pq : ℕ × ℕ // pq.1 + pq.2 = n} ≃ Fin (n + 1) where
  toFun pq := ⟨pq.1.2, by have := pq.2; omega⟩
  invFun i := ⟨(n - i, i), by have := i.2; omega⟩
  left_inv pq := by
    obtain ⟨⟨a, b⟩, h⟩ := pq
    ext <;> simp only; omega
  right_inv i := rfl

include hX in
/-- **The Künneth count** (tom Dieck III.(4.19), p. 201): for `G = ℤ/p` acting trivially on `X`
with `Hⁱ(X; 𝔽_p)` finite-dimensional for `i ≤ n`,
`dim Hⁿ_G(X; 𝔽_p) = ∑_{i ≤ n} dim Hⁱ(X; 𝔽_p)`. -/
theorem finrank_borelCohomology_trivial_zmod (n : ℕ)
    (hfin : ∀ i ≤ n, FiniteDimensional (ZMod p) ((TopCat.of X).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p))) i)) :
    Module.finrank (ZMod p) ((TopCat.of (borelSpace (Multiplicative (ZMod p)) X)).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p))) n) =
      ∑ i ∈ Finset.range (n + 1), Module.finrank (ZMod p) ((TopCat.of X).singularCohomology
        (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p))) i) := by
  rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective _
    (bijective_borelTrivialKunneth (ZMod p) hX n)),
    LinearEquiv.finrank_eq (DirectSum.lequivCongrLeft (ZMod p) (antidiagonalEquivFin n))]
  have : ∀ i : Fin (n + 1), FiniteDimensional (ZMod p) ((TopCat.of X).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p)))
      ((antidiagonalEquivFin n).symm i).1.2) :=
    fun i => hfin i (Nat.lt_succ_iff.mp i.2)
  rw [Module.finrank_directSum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.finrank_tensorProduct]
  erw [CyclicCohomologyRing.finrank_coh p]
  rw [one_mul]
  rfl

end ZMod

end TopComb
