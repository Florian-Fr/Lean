module

public import TopComb.DavisComplex.GroupRingCohomology
public import TopComb.Smith.TopVanishing
public import TopComb.Smith.TripleSequence

/-!
# The formula in terms of the unions of mirrors

The chamber `K` of the Davis complex is contractible. So the groups `H^(n+2)(K, K^w)` in Davis's
formula for the cohomology of a Coxeter group with coefficients in the group ring are the groups
`H^(n+1)(K^w)`.

* `TopComb.DavisComplex.subsingleton_relCohomology_of_isAcyclic`: the cohomology of an acyclic
  complex vanishes in positive degrees, for all modules of coefficients.
* `TopComb.DavisComplex.nonempty_relCohomologyIso`: the cohomology of an acyclic complex relative to
  a subcomplex `L` is the cohomology of `L`, shifted by one.
* `TopComb.DavisComplex.nonempty_groupCohomologyIso_outComplex`: **the group `H^(n+2)(Γ; k Γ)` is
  the direct sum over all `w` in `W` of the groups `H^(n+1)(K^w; k)`.**

## References

* M. W. Davis, *The cohomology of a Coxeter group with group ring coefficients*, 1998.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti AbstractSimplicialComplex TopComb.Smith
open Finsupp DirectSum MulAction TopComb.Coxeter

universe u

namespace TopComb.DavisComplex

section Acyclic

variable {V : Type u} [LinearOrder V] {K : AbstractSimplicialComplex V} {k : Type u} [CommRing k]

/-- A linear map on a free module with prescribed values on the basis and a relation. -/
theorem exists_linearMap_of_forall_single {X N P : Type*} [AddCommGroup N] [Module k N]
    [AddCommGroup P] [Module k P] (d : N →ₗ[k] P) (g : (X →₀ k) →ₗ[k] P)
    (h : ∀ x, ∃ y, d y = g (single x 1)) : ∃ t : (X →₀ k) →ₗ[k] N, d ∘ₗ t = g := by
  choose t ht using h
  refine ⟨Finsupp.linearCombination k t, lhom_ext fun x r => ?_⟩
  have h₁ : single x r = r • single x (1 : k) := by simp
  rw [LinearMap.comp_apply, linearCombination_single, map_smul, ht, h₁, map_smul]

/-- The chains of an acyclic complex split. -/
theorem exists_boundary_splitting (h : IsAcyclic K k) (n : ℕ) :
    ∃ s : RelChain K ⊥ k n →ₗ[k] RelChain K ⊥ k (n + 1), ∀ y : RelChain K ⊥ k (n + 1),
      RelChain.boundary k n (s (RelChain.boundary k n y)) = RelChain.boundary k n y := by
  induction n with
  | zero =>
    obtain ⟨x₀, hx₀⟩ := h.2.2 1
    obtain ⟨t, ht⟩ := exists_linearMap_of_forall_single (RelChain.boundary (K := K) (L := ⊥) k 0)
      (LinearMap.id - (relAugmentation K ⊥ k).smulRight x₀) fun c => h.2.1 _ (by simp [hx₀])
    refine ⟨t, fun y => ?_⟩
    have h₁ := LinearMap.congr_fun ht (RelChain.boundary k 0 y)
    refine h₁.trans ?_
    simp [relAugmentation_boundary K k y]
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    have hd (y : RelChain K ⊥ k (n + 2)) :
        RelChain.boundary k n (RelChain.boundary k (n + 1) y) = 0 :=
      LinearMap.congr_fun (RelChain.boundary_boundary k n) y
    obtain ⟨t, ht⟩ := exists_linearMap_of_forall_single
      (RelChain.boundary (K := K) (L := ⊥) k (n + 1)) (LinearMap.id - s ∘ₗ RelChain.boundary k n)
      fun c => exists_boundary_eq h (by
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply]
        rw [map_sub, hs, sub_self])
    refine ⟨t, fun y => (LinearMap.congr_fun ht (RelChain.boundary k (n + 1) y)).trans ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply]
    rw [hd, map_zero, sub_zero]

/-- **The cohomology of an acyclic complex vanishes in positive degrees**, for all modules of
coefficients. -/
theorem subsingleton_relCohomology_of_isAcyclic (h : IsAcyclic K k) (A : ModuleCat.{u} k)
    (n : ℕ) : Subsingleton (relCohomology K ⊥ k A (n + 1)) := by
  refine (subsingleton_relCohomology_succ_iff K ⊥ k A n).mpr fun f hf => ?_
  obtain ⟨s, hs⟩ := exists_boundary_splitting h n
  refine ⟨f ∘ₗ s, LinearMap.ext fun x => ?_⟩
  obtain ⟨y, hy⟩ := exists_boundary_eq h (x := x - s (RelChain.boundary k n x))
    (by rw [map_sub, hs, sub_self])
  have h₁ := LinearMap.congr_fun hf y
  rw [LinearMap.comp_apply, hy, map_sub, LinearMap.zero_apply, sub_eq_zero] at h₁
  exact h₁.symm

/-- **The cohomology of an acyclic complex relative to a subcomplex** `L` in degree `n + 2` is the
cohomology of `L` in degree `n + 1`. -/
theorem nonempty_relCohomologyIso (h : IsAcyclic K k) (L : PreAbstractSimplicialComplex V)
    (A : ModuleCat.{u} k) (n : ℕ) :
    Nonempty (((preComplexChainComplex K k L).linearYonedaObj k A).homology (n + 1) ≅
      relCohomology K L k A (n + 2)) := by
  have h₁ := subsingleton_relCohomology_of_isAcyclic h A n
  have h₂ := subsingleton_relCohomology_of_isAcyclic h A (n + 1)
  let δ := tripleCohomologyConnecting (K := K) (L := ⊥) (L' := L) A bot_le (n + 1)
  refine ⟨(LinearEquiv.ofBijective δ.hom ⟨?_, fun y => ?_⟩).toModuleIso⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ :=
      (exact_tripleCohomology₃ (K := K) (L := ⊥) (L' := L) A bot_le (n + 1) x).mp hx
    rw [Subsingleton.elim y 0, map_zero]
  · exact (exact_tripleCohomology₁ (K := K) (L := ⊥) (L' := L) A bot_le (n + 1) y).mp
      (Subsingleton.elim _ _)

end Acyclic

variable {B W : Type u} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

open SphericalCoset

variable (cs) in
/-- The model of the chamber is contractible. -/
theorem contractibleSpace_sphericalComplex :
    ContractibleSpace (sphericalComplex cs).Realization :=
  let _ : OrderBot {T : Set B // IsSpherical cs T} :=
    { bot := ⟨∅, isSpherical_empty cs⟩, bot_le := fun T => Set.empty_subset T.1 }
  PaperLib.AbstractSimplicialComplex.contractibleSpace_realization_orderComplex_of_orderBot

/-- **Davis's formula in terms of the unions of the mirrors.** Under the hypotheses of
`TopComb.DavisComplex.nonempty_groupCohomologyIso` the group `H^(n+2)(Γ; k Γ)` is the direct sum
over all `w` in `W` of the groups `H^(n+1)(K^w; k)`, where `K^w` is the union of the mirrors of the
simple reflections that are not descents of `w`. -/
theorem nonempty_groupCohomologyIso_outComplex [Finite B]
    [LinearOrder {T : Set B // IsSpherical cs T}] (Γ : Subgroup W) [Γ.FiniteIndex] (k : Type u)
    [CommRing k] (hst : ∀ C : SphericalCoset cs, Finite (stabilizer Γ C) ∧
      IsUnit (Nat.card (stabilizer Γ C) : k)) (n : ℕ) :
    Nonempty (groupCohomology (Rep.leftRegular k Γ) (n + 2) ≅ ModuleCat.of k (⨁ w : W,
      ((preComplexChainComplex (sphericalComplex cs) k (outComplex cs w)).linearYonedaObj k
        (ModuleCat.of k k)).homology (n + 1))) := by
  classical
  have := contractibleSpace_sphericalComplex cs
  obtain ⟨e⟩ := nonempty_groupCohomologyIso (cs := cs) Γ k hst (n + 2)
  have h := fun w => nonempty_relCohomologyIso (isAcyclic_of_contractibleSpace
    (sphericalComplex cs) k) (outComplex cs w) (ModuleCat.of k k) n
  exact ⟨e ≪≫ (DFinsupp.mapRange.linearEquiv fun w => (h w).some.symm.toLinearEquiv).toModuleIso⟩

end TopComb.DavisComplex
