module

public import TopComb.GCW.FundamentalBijection
public import TauCeti.AlgebraicTopology.Cellular.Map

/-!
# The absolute cohomology class of a cellular cochain on the top skeleton

Let `(C, D)` be a relative CW complex with skeleta `Xₙ`. A cochain
`a : Hₙ(Xₙ, Xₙ₋₁) → M` of degree `n ≥ 1`, not necessarily a cocycle, gives a class in
`Hⁿ(Xₙ; M)`: the class on `(Xₙ, D)` of `TopComb.Fundamental.onSkeleton`, followed by the map
to absolute cohomology. It is the composition of the maps in the diagram on p. 125 of
T. tom Dieck, *Transformation Groups*, read on cochains.

* `TopComb.Fundamental.skeletalClass`: the class, an additive map in the cochain.
* `TopComb.Fundamental.skeletalClass_surjective`: it is onto if `Hⁿ(D; M) = 0`.
* `TopComb.Fundamental.exists_boundary_of_skeletalClass_eq_zero`: if `Hⁿ⁻¹(D; M) = 0`, a cochain
  with zero class is a coboundary.
* `TopComb.Fundamental.skeletalClass_map`: naturality for cellular maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology

namespace TopComb.Fundamental

variable {k : Type} [CommRing k] [∀ V : ModuleCat.{0} k, HasProjectiveDimensionLE V 1]
  {X : Type} [TopologicalSpace X] [T2Space X] {D : Set X}
  (C : Set X) [RelCWComplex C D] (R M : ModuleCat.{0} k) [Module.Projective k R]

theorem onSkeleton_add (n : ℕ) (a b : cellularChainGroup C R (n + 1) ⟶ M) :
    onSkeleton C R M n (a + b) = onSkeleton C R M n a + onSkeleton C R M n b := by
  unfold onSkeleton
  rw [map_add, map_add]

/-- The class in `Hⁿ⁺¹(Xₙ₊₁; M)` of a cellular cochain of degree `n + 1`. -/
def skeletalClass (n : ℕ) : (cellularChainGroup C R (n + 1) ⟶ M) →+
    (skeletonObj C (n + 2)).singularCohomology R k M (n + 1) :=
  AddMonoidHom.mk' (fun a ↦
    (skeletonBasePair C (n + 1)).singularCohomologyπ R k M (n + 1) (onSkeleton C R M n a))
    fun a b ↦ by
      rw [onSkeleton_add]
      exact map_add _ _ _

theorem skeletalClass_apply (n : ℕ) (a : cellularChainGroup C R (n + 1) ⟶ M) :
    skeletalClass C R M n a =
      (skeletonBasePair C (n + 1)).singularCohomologyπ R k M (n + 1) (onSkeleton C R M n a) :=
  rfl

/-- The class of a cellular coboundary vanishes. -/
theorem skeletalClass_boundary (n : ℕ) (b : cellularChainGroup C R (n + 1) ⟶ M) :
    skeletalClass C R M (n + 1) (cellularDifferential C R (n + 1) ≫ b) = 0 := by
  rw [skeletalClass_apply, onSkeleton_boundary]
  exact map_zero _

/-- If `Hⁿ⁺¹(D; M) = 0`, every class in `Hⁿ⁺¹(Xₙ₊₁; M)` comes from a cellular cochain. -/
theorem skeletalClass_surjective (n : ℕ)
    (hD : IsZero ((skeletonObj C 0).singularCohomology R k M (n + 1))) :
    Function.Surjective (skeletalClass C R M n) := by
  intro u
  let P := skeletonBasePair C (n + 1)
  have he : Epi (P.singularCohomologyπ R k M (n + 1)) :=
    (P.singularCohomology_exact_space R k M (n + 1)).epi_f (hD.eq_of_tgt _ _)
  obtain ⟨v, hv⟩ := (ModuleCat.epi_iff_surjective _).1 he u
  obtain ⟨a, rfl⟩ := onSkeleton_surjective C R M n v
  exact ⟨a, hv⟩

/-- If `Hⁿ(D; M) = 0`, a cellular cochain of degree `n + 1` with zero class in
`Hⁿ⁺¹(Xₙ₊₁; M)` is a cellular coboundary. -/
theorem exists_boundary_of_skeletalClass_eq_zero (n : ℕ)
    (hD : IsZero ((skeletonObj C 0).singularCohomology R k M n))
    (a : cellularChainGroup C R (n + 1) ⟶ M) (ha : skeletalClass C R M n a = 0) :
    ∃ b : cellularChainGroup C R n ⟶ M, cellularDifferential C R n ≫ b = a := by
  let P := skeletonBasePair C (n + 1)
  have hm : Mono (P.singularCohomologyπ R k M (n + 1)) :=
    (P.singularCohomology_exact_relative R k M n (n + 1)).mono_g (hD.eq_of_src _ _)
  apply boundary_of_onSkeleton_zero C R M n a
  apply (ModuleCat.mono_iff_injective _).1 hm
  exact ha.trans (map_zero _).symm

section Map

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {E : Set Y} (C' : Set Y) [RelCWComplex C' E]
  {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f)

/-- Naturality of the class on the pair `(Xₙ₊₁, D)`. -/
theorem onSkeleton_map (n : ℕ) (a : cellularChainGroup C' R (n + 1) ⟶ M) :
    onSkeleton C R M n (cellularChainGroupMap C C' hf R (n + 1) ≫ a) =
      TopPair.singularCohomologyMap (skeletonBasePairMap C C' hf (n + 1)) (n + 1)
        (onSkeleton C' R M n a) := by
  have h : (evaluation C R M n).symm (cellularChainGroupMap C C' hf R (n + 1) ≫ a) =
      TopPair.singularCohomologyMap (skeletonPairMap C C' hf (n + 1)) (n + 1)
        ((evaluation C' R M n).symm a) := by
    apply (evaluation C R M n).injective
    rw [LinearEquiv.apply_symm_apply, evaluation_apply, TopPair.singularKronecker_naturality,
      ← evaluation_apply, LinearEquiv.apply_symm_apply, cellularChainGroupMap_def]
  unfold onSkeleton
  rw [h, ← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply,
    skeletonBasePairMap_comp_toSkeletonPair]

/-- Naturality of the class of a cellular cochain. -/
theorem skeletalClass_map (n : ℕ) (a : cellularChainGroup C' R (n + 1) ⟶ M) :
    skeletalClass C R M n (cellularChainGroupMap C C' hf R (n + 1) ≫ a) =
      TopCat.singularCohomologyMap (skeletonMap C C' hf (n + 2)) (n + 1)
        (skeletalClass C' R M n a) := by
  have h := TopPair.singularCohomologyπ_naturality (R := R) (k := k)
    (M := M) (skeletonBasePairMap C C' hf (n + 1)) (n + 1)
  rw [skeletonBasePairMap_fst] at h
  rw [skeletalClass_apply, onSkeleton_map]
  exact (ConcreteCategory.congr_hom h (onSkeleton C' R M n a)).symm

end Map

end TopComb.Fundamental
