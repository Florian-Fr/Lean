module

public import PaperLib.AlgebraicTopology.Homotopy.HomologyWhitehead
public import TauCeti.AlgebraicTopology.Cellular.Dimension
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Singular
public import TauCeti.AlgebraicTopology.Cellular.Projective
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
public import TopComb.LoopHomology.PontryaginPowers
public import TopComb.LoopHomology.WordCells

@[expose] public section

/-!
# The homology of a word complex

Let `B` be a word complex for `χ : Iᵏ → B`, `2 ≤ k`: a topological monoid with one cell in each
dimension `kl` and no other cells.

* `IsWordComplex.simplyConnectedSpace`: `B` is simply connected if it is path connected.
* `IsWordComplex.subsingleton_homol`: `Hₙ(B; R) = 0` if `k` does not divide `n`.
* `IsWordComplex.exists_smul_eq`: the module `H_{kl}(B; R)` is cyclic for a principal ideal
  domain `R`.
* `IsWordComplex.isWeakHomotopyEquivalence`: let `θ : B → Y` be a continuous homomorphism to a
  simply connected topological monoid whose homology is the polynomial ring `ℤ[x]`, `|x| = k`. If
  `x` is in the image of `θ_*`, then `θ` is a weak homotopy equivalence.

## References

* A. Hatcher, *Algebraic Topology*, Proposition 3.22 and Corollary 4.33.
-/

noncomputable section

open CategoryTheory Limits Set TauCeti Module Topology Topology.RelCWComplex AlgebraicTopology
open ContinuousMap (singularHomologyMap)
open scoped unitInterval Topology.Homotopy

universe u

namespace TopComb.LoopHomology

section Pontryagin

variable {R : Type u} [CommRing R] {M N : Type u} [TopologicalSpace M] [Monoid M] [ContinuousMul M]
  [TopologicalSpace N] [Monoid N] [ContinuousMul N]

/-- A continuous homomorphism preserves the Pontryagin product. -/
theorem singularHomologyMap_pontryagin (θ : M →ₜ* N) {p q n : ℕ} (h : p + q = n)
    (a : Homol R M p) (b : Homol R M q) :
    singularHomologyMap R n θ.toContinuousMap (pontryagin p q n h a b) =
      pontryagin p q n h (singularHomologyMap R p θ.toContinuousMap a)
        (singularHomologyMap R q θ.toContinuousMap b) := by
  have h₁ := pontryagin_map_map (R := R) (ContinuousMap.id M) (ContinuousMap.id M) h a b
  rw [ContinuousMap.singularHomologyMap_id, ContinuousMap.singularHomologyMap_id] at h₁
  rw [h₁, pontryagin_map_map, ← ContinuousMap.singularHomologyMap_comp]
  congr 2
  exact ContinuousMap.ext fun q ↦ map_mul θ q.1 q.2

/-- A continuous homomorphism preserves the powers for the Pontryagin product. -/
theorem singularHomologyMap_pontryaginPow (θ : M →ₜ* N) {k : ℕ} (x : Homol R M k) (j : ℕ) :
    singularHomologyMap R (k * j) θ.toContinuousMap (pontryaginPow x j) =
      pontryaginPow (singularHomologyMap R k θ.toContinuousMap x) j := by
  induction j with
  | zero =>
    exact (singularHomologyMap_pointClass θ.toContinuousMap 1).trans
      (congrArg (pointClass R) (map_one θ))
  | succ j ih => rw [pontryaginPow_succ, pontryaginPow_succ, singularHomologyMap_pontryagin, ih]

end Pontryagin

/-- A submodule of a free module of rank one over a principal ideal ring is cyclic. -/
theorem exists_smul_eq_of_injective {R M : Type*} [CommRing R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M] (i : M →ₗ[R] R) (hi : Function.Injective i) :
    ∃ m : M, ∀ a, ∃ r : R, r • m = a := by
  obtain ⟨m, hm⟩ : Submodule.IsPrincipal.generator (LinearMap.range i) ∈ LinearMap.range i :=
    Submodule.IsPrincipal.generator_mem _
  refine ⟨m, fun a ↦ ?_⟩
  obtain ⟨r, hr⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator _).1
    (LinearMap.mem_range_self i a)
  exact ⟨r, hi (by rw [map_smul, hm, hr])⟩

/-- A homomorphism of a cyclic module to a free module with basis `x` is bijective if `x` is in the
image. -/
theorem bijective_of_exists_smul_eq {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (hM : ∃ m : M, ∀ a, ∃ r : R, r • m = a) {x : N}
    (hx : Function.Bijective fun r : R ↦ r • x) (hf : ∃ a, f a = x) : Function.Bijective f := by
  obtain ⟨m, hm⟩ := hM
  obtain ⟨a, ha⟩ := hf
  obtain ⟨r, rfl⟩ := hm a
  obtain ⟨s, hs⟩ := hx.surjective (f m)
  have hs' : s • x = f m := hs
  have hrs : r * s = 1 := hx.injective (by
    simp only [mul_smul, hs', one_smul]
    rw [← map_smul, ha])
  refine ⟨(injective_iff_map_eq_zero f).2 fun b hb ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := hm b
    have ht : t * s = 0 := hx.injective (by
      simp only [mul_smul, hs', zero_smul]
      rw [← map_smul, hb])
    have ht' : t = 0 := by rw [← mul_one t, ← hrs, mul_left_comm, ht, mul_zero]
    rw [ht', zero_smul]
  · obtain ⟨t, ht⟩ := hx.surjective y
    exact ⟨t • r • m, by rw [map_smul, ha]; exact ht⟩

/-- Over a principal ideal domain the homology of a CW complex with exactly one cell of dimension
`n` is cyclic in degree `n`. -/
theorem exists_smul_eq_homol_of_unique_cell (R : Type) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] (n : ℕ) [Unique (cell (univ : Set X) n)] :
    ∃ m : Homol R X n, ∀ a, ∃ r : R, r • m = a := by
  let K := cellularChainComplex (univ : Set X) (ModuleCat.of R R)
  have hfree : Module.Free R (K.X n) := by
    dsimp only [K]
    infer_instance
  have hrank : finrank R (K.X n) = 1 := by
    rw [finrank_cellularChainComplex_X, Nat.card_unique, one_mul]
    exact finrank_self R
  have hfin : Module.Finite R (K.X n) :=
    Module.finite_of_finrank_pos (by rw [hrank]; exact one_pos)
  obtain ⟨e⟩ : Nonempty (K.X n ≃ₗ[R] R) := by
    refine FiniteDimensional.nonempty_linearEquiv_of_finrank_eq ?_
    rw [hrank, finrank_self]
  obtain ⟨m, hm⟩ := exists_smul_eq_of_injective (e.toLinearMap ∘ₗ (K.iCycles n).hom)
    (e.injective.comp ((ModuleCat.mono_iff_injective (K.iCycles n)).1 inferInstance))
  let i : K.homology n ≃ₗ[R] Homol R X n :=
    (cellularSingularHomologyIsoOfCWComplex (univ : Set X) (ModuleCat.of R R) n ≪≫
      (Homeomorph.Set.univ X).toHomotopyEquiv.singularHomologyIso
        (ModuleCat.of R R) n).toLinearEquiv
  refine ⟨i ((K.homologyπ n).hom m), fun a ↦ ?_⟩
  obtain ⟨b, rfl⟩ := i.surjective a
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).1 inferInstance b
  obtain ⟨r, rfl⟩ := hm c
  exact ⟨r, by rw [map_smul]; exact (map_smul i r _).symm⟩

namespace IsWordComplex

variable {B : Type} [TopologicalSpace B] [T2Space B] [Monoid B] [ContinuousMul B]
  [CWComplex (univ : Set B)] {k : ℕ} {χ : C(Fin k → I, B)} (h : IsWordComplex χ)

include h

theorem subsingleton_homol (R : Type) [CommRing R] {n : ℕ} (hn : ¬k ∣ n) :
    Subsingleton (Homol R B n) := by
  have := h.isEmpty_cell n hn
  exact ModuleCat.isZero_iff_subsingleton.1
    ((Homeomorph.Set.univ B).symm.toHomotopyEquiv.isZero_singularHomology_of_isEmpty_cell
      (ModuleCat.of R R) n)

theorem exists_smul_eq (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (l : ℕ) :
    ∃ m : Homol R B (k * l), ∀ a, ∃ r : R, r • m = a := by
  obtain ⟨i, hi, -⟩ := h.exists_cell l
  let : Unique (cell (univ : Set B) (k * l)) := ⟨⟨i⟩, hi⟩
  exact exists_smul_eq_homol_of_unique_cell R (k * l)

/-- The `1`-skeleton of a word complex is a point. -/
theorem skeletonLT_two_eq (hk : 2 ≤ k) :
    (skeletonLT (univ : Set B) ((1 : ℕ) + 1) : Set B) = {1} := by
  have h₀ : (skeletonLT (univ : Set B) ((k * 0 + 1 : ℕ) : ℕ∞) : Set B) = {1} := by
    rw [h.skeletonLT_eq 0]
    exact Subset.antisymm (range_subset_iff.2 fun d ↦ rfl)
      (singleton_subset_iff.2 ⟨fun _ ↦ 0, rfl⟩)
  rw [← h₀]
  refine Subset.antisymm ?_ (skeletonLT_mono (by rw [mul_zero]; exact_mod_cast Nat.le_succ 1))
  rw [RelCWComplex.coe_skeletonLT, empty_union]
  refine iUnion₂_subset fun m hm ↦ iUnion_subset fun j ↦ ?_
  have hm' : m < 2 := by exact_mod_cast hm
  obtain ⟨l, rfl⟩ : k ∣ m := by
    by_contra hd
    exact (h.isEmpty_cell m hd).false j
  have hl : l = 0 := by
    by_contra hl
    have := Nat.mul_le_mul hk (Nat.one_le_iff_ne_zero.2 hl)
    omega
  subst hl
  exact (closedCell_subset_skeletonLT (k * 0) j).trans (skeletonLT_mono (by norm_cast))

/-- **A path connected word complex is simply connected**, if `2 ≤ k`. -/
theorem simplyConnectedSpace (hk : 2 ≤ k) [PathConnectedSpace B] : SimplyConnectedSpace B := by
  have hs := surjective_homotopyGroupMap_skeletonLT (C := (univ : Set B)) (n := 1) (N := Fin 1)
    (by simp) (h.skeletonLT_two_eq hk) (subset_univ _) ⟨1, rfl⟩
  have : Subsingleton (HomotopyGroup (Fin 1) ({1} : Set B) ⟨1, rfl⟩) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun p q ↦
      congrArg _ (GenLoop.ext _ _ fun _ ↦ Subsingleton.elim _ _)⟩
  have h₁ := hs.subsingleton
  have : Subsingleton (FundamentalGroup (univ : Set B) ⟨1, mem_univ _⟩) :=
    (HomotopyGroup.pi1EquivFundamentalGroup.symm.trans (Equiv.refl _)).subsingleton_congr.2 h₁
  have : PathConnectedSpace (univ : Set B) :=
    (Homeomorph.Set.univ B).symm.toHomotopyEquiv.pathConnectedSpace
  have := simplyConnectedSpace_of_subsingleton_fundamentalGroup (⟨1, mem_univ _⟩ : (univ : Set B))
  exact (Homeomorph.Set.univ B).symm.toHomotopyEquiv.simplyConnectedSpace

/-- **A homomorphism of a word complex to a monoid with the homology `ℤ[x]`** is a weak homotopy
equivalence if the generator `x` is in the image. -/
theorem isWeakHomotopyEquivalence (hk : 2 ≤ k) [PathConnectedSpace B] {Y : Type}
    [TopologicalSpace Y] [Monoid Y] [ContinuousMul Y] [SimplyConnectedSpace Y] (θ : B →ₜ* Y)
    {y : Homol ℤ B k}
    (hy : IsFreeGenerator (singularHomologyMap ℤ k θ.toContinuousMap y)) :
    θ.toContinuousMap.IsWeakHomotopyEquivalence := by
  have := h.simplyConnectedSpace hk
  refine (ContinuousMap.isWeakHomotopyEquivalence_iff_singularHomologyMap_int _).2 fun n ↦ ?_
  by_cases hn : k ∣ n
  · obtain ⟨j, rfl⟩ := hn
    exact bijective_of_exists_smul_eq (singularHomologyMap ℤ (k * j) θ.toContinuousMap)
      (h.exists_smul_eq ℤ j) (hy.bijective_smul_pow j)
      ⟨pontryaginPow y j, singularHomologyMap_pontryaginPow θ y j⟩
  · have h₁ := h.subsingleton_homol ℤ hn
    have h₂ := hy.subsingleton hn
    exact ⟨fun a b _ ↦ Subsingleton.elim (α := Homol ℤ B n) a b,
      fun b ↦ ⟨0, Subsingleton.elim (α := Homol ℤ Y n) _ b⟩⟩

end IsWordComplex

end TopComb.LoopHomology
