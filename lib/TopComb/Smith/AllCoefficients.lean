module

public import TopComb.Smith.TopVanishing

@[expose] public section

/-!
# Vanishing of simplicial cohomology with arbitrary abelian coefficients

For a finite simplicial pair, vanishing of integral cohomology above a given degree implies
vanishing with any abelian coefficient group in the same range. This applies in particular to
the higher obstruction groups in Theorem 6.3 of arXiv:1502.02975.

The proof is by descending induction on the degree. If the boundary `∂` in the next degree has
a partial inverse `s` with `∂s∂ = ∂`, then `1 − ∂s` is a cocycle with values in the free group
of chains. Each of its coordinates is an integral coboundary. Assembling primitives for these
coordinates gives a partial inverse for the boundary in the current degree and a primitive
for every cocycle in that degree.
-/

noncomputable section

open TauCeti AbstractSimplicialComplex

namespace TopComb.Smith

universe u

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  (L : PreAbstractSimplicialComplex ι)

/-- If integral cohomology vanishes in degree `m + 1`, a cocycle in that degree with
coefficients in a finite free abelian group has a primitive, coordinate by coordinate. -/
theorem exists_primitive_finsupp_of_int {α : Type*} [Finite α] {m : ℕ}
    (h : Subsingleton (relCohomology K L ℤ intCoeff.{u} (m + 1)))
    (f : RelChain K L ℤ (m + 1) →ₗ[ℤ] (α →₀ ℤ))
    (hf : f ∘ₗ RelChain.boundary ℤ (m + 1) = 0) :
    ∃ g : RelChain K L ℤ m →ₗ[ℤ] (α →₀ ℤ), g ∘ₗ RelChain.boundary ℤ m = f := by
  let coord : α → (α →₀ ℤ) →ₗ[ℤ] ULift.{u} ℤ := fun a =>
    ULift.moduleEquiv.symm.toLinearMap ∘ₗ Finsupp.lapply a
  have hex := fun a => (subsingleton_relCohomology_succ_iff K L ℤ intCoeff.{u} m).mp h
    (coord a ∘ₗ f) (by rw [LinearMap.comp_assoc, hf, LinearMap.comp_zero])
  choose g hg using hex
  let e := Finsupp.linearEquivFunOnFinite ℤ ℤ α
  refine ⟨e.symm.toLinearMap ∘ₗ LinearMap.pi (fun a =>
    ULift.moduleEquiv.toLinearMap ∘ₗ g a), LinearMap.ext fun x => ?_⟩
  apply e.injective
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply]
  exact funext fun a => congrArg ULift.down (LinearMap.congr_fun (hg a) x)

variable [Finite ι]

/-- **Integral chains split above the cohomological dimension.** If `H^i(K,L; ℤ) = 0` for
every `i > n`, then in each degree `m + 1 > n` the identity is of the form `s∂ + ∂t`. -/
theorem exists_relChain_splitting_of_int (n : ℕ)
    (h : ∀ i, n < i → Subsingleton (relCohomology K L ℤ intCoeff.{u} i)) (m : ℕ) (hm : n ≤ m) :
    ∃ (s : RelChain K L ℤ m →ₗ[ℤ] RelChain K L ℤ (m + 1))
      (t : RelChain K L ℤ (m + 1) →ₗ[ℤ] RelChain K L ℤ (m + 2)),
      ∀ x, s (RelChain.boundary ℤ m x) = x - RelChain.boundary ℤ (m + 1) (t x) := by
  classical
  induction hn : Nat.card ι - (m + 1) generalizing m with
  | zero =>
    have hN : ∀ c ∈ K, c.card ≤ Nat.card ι := by
      let _ := Fintype.ofFinite ι
      rw [Nat.card_eq_fintype_card]
      exact fun c _ => Finset.card_le_univ c
    have : Subsingleton (RelChain K L ℤ (m + 1)) :=
      subsingleton_relChain ℤ hN (by omega)
    exact ⟨0, 0, fun _ => Subsingleton.elim _ _⟩
  | succ k ih =>
    obtain ⟨t, u, ht⟩ := ih (m + 1) (by omega) (by omega)
    let f : Module.End ℤ (RelChain K L ℤ (m + 1)) :=
      LinearMap.id - RelChain.boundary ℤ (m + 1) ∘ₗ t
    have hf : f ∘ₗ RelChain.boundary ℤ (m + 1) = 0 := by
      refine LinearMap.ext fun x => ?_
      change RelChain.boundary ℤ (m + 1) x -
        RelChain.boundary ℤ (m + 1) (t (RelChain.boundary ℤ (m + 1) x)) = 0
      have hz := LinearMap.congr_fun (RelChain.boundary_boundary (K := K) (L := L) ℤ (m + 1))
        (u x)
      rw [LinearMap.comp_apply, LinearMap.zero_apply] at hz
      rw [ht, map_sub, hz, sub_zero, sub_self]
    have : Finite (RelCell K L (m + 1)) := Finite.of_injective (fun c => c.cell.1.1)
      fun _ _ heq => RelCell.cell_injective (RealizationCell.ext heq)
    obtain ⟨s, hs⟩ := exists_primitive_finsupp_of_int K L (h (m + 1) (by omega)) f hf
    exact ⟨s, t, fun x => LinearMap.congr_fun hs x⟩

/-- **Vanishing above a degree with arbitrary coefficients.** For a finite simplicial pair
`(K,L)`, if `H^i(K,L; ℤ) = 0` for every `i > n`, then `H^i(K,L; A) = 0` for every `i > n` and
every abelian group `A`, as used in Theorem 6.3 of arXiv:1502.02975. -/
theorem subsingleton_relCohomology_of_int (A : ModuleCat.{u} ℤ) (n : ℕ)
    (h : ∀ i, n < i → Subsingleton (relCohomology K L ℤ intCoeff.{u} i)) :
    ∀ i, n < i → Subsingleton (relCohomology K L ℤ A i) := by
  intro i hi
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  obtain ⟨s, t, hs⟩ := exists_relChain_splitting_of_int K L n h m (by omega)
  refine (subsingleton_relCohomology_succ_iff K L ℤ A m).mpr fun f hf =>
    ⟨f ∘ₗ s, LinearMap.ext fun x => ?_⟩
  have hz := LinearMap.congr_fun hf (t x)
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at hz
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hs, map_sub, hz, sub_zero]

end TopComb.Smith
