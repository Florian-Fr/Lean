module

public import Mathlib.LinearAlgebra.Dimension.Localization
public import TopComb.Trisp.Cohomology
public import TopComb.Trisp.EulerCharacteristic
public import TopComb.Trisp.HomologyExamples

/-!
# Cycles, boundaries and Betti numbers of trisps

The homology of a trisp with coefficients in a commutative ring `k` as the quotient of the module
of cycles by the submodule of boundaries, both inside the free module on the `n`-simplices.

## Main definitions and results

* `TopComb.GluingData.chainCycles`, `TopComb.GluingData.chainBoundaries`,
  `TopComb.GluingData.chainClass`;
* `TopComb.GluingData.reducedChainCycles`, `TopComb.GluingData.reducedChainClass`: reduced
  homology, with the kernel of the sum of the coefficients in degree `0`;
* `TopComb.GluingData.reducedHomologyNegOne`: the reduced homology in degree `-1`, which vanishes
  if the trisp has a vertex and is the ring otherwise;
* `TopComb.GluingData.sum_card_simplex_eq_sum_finrank`: the Euler–Poincaré formula for a trisp with
  finitely many simplices and coefficients in a domain;
* `TopComb.GluingData.trispEulerChar_eq_sum`: the Euler characteristic as the alternating sum of
  the numbers of simplices.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Sections 3.2–3.4.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits Opposite Module

open scoped Simplicial

namespace TopComb.GluingData

section ShortComplex

variable {k : Type u} [CommRing k] {K : ShortComplex (ModuleCat.{u} k)} {H : ModuleCat.{u} k}
  (e : K.homology ≅ H) {Z B : Submodule k K.X₂}
  (hZ : Z = LinearMap.ker K.g.hom) (hB : B = LinearMap.range K.f.hom)

/-- The map from a submodule equal to the kernel to a module isomorphic to the homology of a short
complex of modules. -/
def shortComplexClass : Z →ₗ[k] H :=
  ((shortComplexHomologyIso k K Z B hZ hB).symm ≪≫ e).toLinearEquiv.toLinearMap ∘ₗ
    (B.submoduleOf Z).mkQ

include hZ hB in
/-- Every homology class of a short complex of modules comes from the kernel. -/
theorem shortComplexClass_surjective : Function.Surjective (shortComplexClass e hZ hB) := by
  rw [shortComplexClass, LinearMap.coe_comp]
  exact (LinearEquiv.surjective _).comp (Submodule.mkQ_surjective _)

/-- An element of the kernel has the class zero if and only if it lies in the image. -/
theorem shortComplexClass_eq_zero_iff (z : Z) :
    shortComplexClass e hZ hB z = 0 ↔ (z : K.X₂) ∈ B := by
  rw [shortComplexClass, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

omit hZ in
/-- If the second map of a short complex of modules is zero, then its homology is the quotient of
the middle term by the image of the first map: the map from the middle term. -/
def shortComplexClassTop (hg : K.g = 0) : K.X₂ →ₗ[k] H :=
  shortComplexClass e (Z := ⊤) (by rw [hg, ModuleCat.hom_zero, LinearMap.ker_zero]) hB ∘ₗ
    LinearMap.id.codRestrict ⊤ fun _ => trivial

/-- If the second map is zero, then every homology class comes from the middle term. -/
theorem shortComplexClassTop_surjective (hg : K.g = 0) :
    Function.Surjective (shortComplexClassTop e hB hg) := by
  rw [shortComplexClassTop, LinearMap.coe_comp]
  exact (shortComplexClass_surjective _ _ _).comp fun x => ⟨x.1, rfl⟩

/-- If the second map is zero, then the class of an element vanishes if and only if the element
lies in the image of the first map. -/
theorem shortComplexClassTop_eq_zero_iff (hg : K.g = 0) (x : K.X₂) :
    shortComplexClassTop e hB hg x = 0 ↔ x ∈ B :=
  shortComplexClass_eq_zero_iff e _ hB _

end ShortComplex

/-- If a submodule `Z` of a finitely generated module maps onto a module with the kernel `B`, then
the ranks are additive. -/
theorem finrank_add_finrank_of_ker_eq {k M H : Type*} [CommRing k] [IsDomain k]
    [IsNoetherianRing k] [AddCommGroup M] [Module k M] [Module.Finite k M] [AddCommGroup H]
    [Module k H] {Z B : Submodule k M} (h : B ≤ Z) (π : Z →ₗ[k] H) (hπ : Function.Surjective π)
    (hB : ∀ z, π z = 0 ↔ (z : M) ∈ B) : finrank k H + finrank k B = finrank k Z := by
  have hk : LinearMap.ker π = B.submoduleOf Z := by
    ext z
    exact hB z
  have h' := π.finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.2 hπ, finrank_top, hk,
    (Submodule.submoduleOfEquivOfLe h).finrank_eq] at h'

variable (S : GluingData.{u}) (k : Type u) [CommRing k]

/-! ### Cycles and boundaries -/

/-- The module of `n`-cycles: the kernel of the boundary map on the `n`-chains. All `0`-chains are
cycles. -/
def chainCycles (n : ℕ) : Submodule k (S.Simplex n →₀ k) :=
  match n with
  | 0 => ⊤
  | n + 1 => LinearMap.ker (S.boundary k n)

/-- The module of `n`-boundaries: the image of the boundary map on the `(n + 1)`-chains. -/
def chainBoundaries (n : ℕ) : Submodule k (S.Simplex n →₀ k) := LinearMap.range (S.boundary k n)

/-- Boundaries are cycles. -/
theorem chainBoundaries_le_chainCycles (n : ℕ) : S.chainBoundaries k n ≤ S.chainCycles k n := by
  cases n with
  | zero => exact le_top
  | succ n => exact LinearMap.range_le_ker_iff.2 (S.boundary_comp k n)

/-- The boundaries are the image of the differential of the complex of free modules. -/
theorem range_freeChains_d (n : ℕ) :
    S.chainBoundaries k n = LinearMap.range ((S.freeChains k).sc n).f.hom := by
  have h : ∀ i, i = n + 1 → LinearMap.range ((S.freeChains k).d i n).hom =
      S.chainBoundaries k n := by
    rintro _ rfl
    rw [freeChains_d]
    rfl
  exact (h _ (ChainComplex.prev _ _)).symm

/-- The cycles are the kernel of the differential of the complex of free modules. -/
theorem ker_freeChains_d (n : ℕ) :
    S.chainCycles k n = LinearMap.ker ((S.freeChains k).sc n).g.hom := by
  cases n with
  | zero =>
    have h : (S.freeChains k).d 0 ((ComplexShape.down ℕ).next 0) = 0 :=
      (S.freeChains k).shape _ _ (by simp)
    exact ((congrArg (fun f => LinearMap.ker f.hom) h).trans LinearMap.ker_zero).symm
  | succ n =>
    have h : ∀ i, i = n → LinearMap.ker ((S.freeChains k).d (n + 1) i).hom =
        S.chainCycles k (n + 1) := by
      rintro _ rfl
      rw [freeChains_d]
      rfl
    exact (h _ (ChainComplex.next_nat_succ n)).symm

/-- The homology class of a cycle. This map identifies the homology of a trisp with the quotient of
the cycles by the boundaries: see `chainClass_surjective` and `chainClass_eq_zero_iff`. -/
def chainClass (n : ℕ) : S.chainCycles k n →ₗ[k] S.homologyModule k n :=
  shortComplexClass (HomologicalComplex.homologyMapIso (S.freeChainsIso k) n).symm
    (S.ker_freeChains_d k n) (S.range_freeChains_d k n)

/-- Every homology class of a trisp is the class of a cycle. -/
theorem chainClass_surjective (n : ℕ) : Function.Surjective (S.chainClass k n) :=
  shortComplexClass_surjective _ _ _

/-- The homology class of a cycle vanishes if and only if the cycle is a boundary. -/
theorem chainClass_eq_zero_iff {n : ℕ} (z : S.chainCycles k n) :
    S.chainClass k n z = 0 ↔ (z : S.Simplex n →₀ k) ∈ S.chainBoundaries k n :=
  shortComplexClass_eq_zero_iff (HomologicalComplex.homologyMapIso (S.freeChainsIso k) n).symm
    (S.ker_freeChains_d k n) (S.range_freeChains_d k n) z

/-- If a trisp has no `n`-simplices, then its homology in degree `n` vanishes. -/
theorem subsingleton_homologyModule_of_isEmpty {n : ℕ} [IsEmpty (S.Simplex n)] :
    Subsingleton (S.homologyModule k n) :=
  (S.chainClass_surjective k n).subsingleton

/-! ### Reduced homology -/

/-- The augmentation: the sum of the coefficients of a `0`-chain. -/
def freeAugmentation : (S.Simplex 0 →₀ k) →ₗ[k] k := Finsupp.linearCombination k fun _ => 1

/-- The augmentation vanishes on boundaries. -/
theorem freeAugmentation_comp_boundary : S.freeAugmentation k ∘ₗ S.boundary k 0 = 0 := by
  refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
  simp [freeAugmentation, Fin.sum_univ_two]

/-- The module of reduced `n`-cycles: in degree `0` the kernel of the augmentation, in positive
degrees the kernel of the boundary map. -/
def reducedChainCycles (n : ℕ) : Submodule k (S.Simplex n →₀ k) :=
  match n with
  | 0 => LinearMap.ker (S.freeAugmentation k)
  | n + 1 => LinearMap.ker (S.boundary k n)

/-- Boundaries are reduced cycles. -/
theorem chainBoundaries_le_reducedChainCycles (n : ℕ) :
    S.chainBoundaries k n ≤ S.reducedChainCycles k n := by
  cases n with
  | zero => exact LinearMap.range_le_ker_iff.2 (S.freeAugmentation_comp_boundary k)
  | succ n => exact LinearMap.range_le_ker_iff.2 (S.boundary_comp k n)

/-- The augmented simplicial chain complex over a ring `k`: the free modules on the simplices, and
`k` for the empty simplex. The degree is shifted by one. -/
def augmentedFreeChains : ChainComplex (ModuleCat.{u} k) ℕ :=
  ChainComplex.augment (S.freeChains k) (X := ModuleCat.of k k)
    (ModuleCat.ofHom (S.freeAugmentation k)) (by
      rw [freeChains_d]
      exact ModuleCat.hom_ext (S.freeAugmentation_comp_boundary k))

/-- The augmentation of the chain complex is the sum of the coefficients. -/
theorem chainXIso_hom_freeAugmentation :
    (S.chainXIso k 0).hom ≫ ModuleCat.ofHom (S.freeAugmentation k) =
      S.chainAugmentation (ModuleCat.of k k) := by
  refine chain_hom_ext _ fun s => ?_
  rw [← Category.assoc, ιChain_chainXIso_hom, ιChain_chainAugmentation]
  ext
  simp [freeAugmentation]

/-- The free modules on the simplices form the augmented chain complex of the trisp. -/
def augmentedFreeChainsIso :
    S.augmentedChainComplex (ModuleCat.of k k) ≅ S.augmentedFreeChains k :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => match n with
      | 0 => Iso.refl _
      | n + 1 => S.chainXIso k n) (by
    rintro i j (rfl : j + 1 = i)
    cases j with
    | zero => exact (S.chainXIso_hom_freeAugmentation k).trans (Category.comp_id _).symm
    | succ j =>
      have h := (S.freeChainsIso k).hom.comm (j + 1) j
      exact h)

/-- The boundaries are the image of the differential of the augmented complex. -/
theorem range_augmentedFreeChains_d (n : ℕ) :
    S.chainBoundaries k n = LinearMap.range ((S.augmentedFreeChains k).sc (n + 1)).f.hom := by
  have h : ∀ i, i = n + 1 + 1 → LinearMap.range ((S.augmentedFreeChains k).d i (n + 1)).hom =
      S.chainBoundaries k n := by
    rintro _ rfl
    exact congrArg (fun f => LinearMap.range f.hom) (S.freeChains_d k n)
  exact (h _ (ChainComplex.prev _ _)).symm

/-- The reduced cycles are the kernel of the differential of the augmented complex. -/
theorem ker_augmentedFreeChains_d (n : ℕ) :
    S.reducedChainCycles k n = LinearMap.ker ((S.augmentedFreeChains k).sc (n + 1)).g.hom := by
  have h : ∀ i, i = n → LinearMap.ker ((S.augmentedFreeChains k).d (n + 1) i).hom =
      S.reducedChainCycles k n := by
    intro i hi
    subst hi
    cases i with
    | zero => rfl
    | succ n => exact congrArg (fun f => LinearMap.ker f.hom) (S.freeChains_d k n)
  exact (h _ (ChainComplex.next_nat_succ n)).symm

/-- The reduced homology class of a reduced cycle. This map identifies the reduced homology of a
trisp in degrees `n ≥ 0` with the quotient of the reduced cycles by the boundaries. -/
def reducedChainClass (n : ℕ) :
    S.reducedChainCycles k n →ₗ[k] (S.reducedHomology (ModuleCat.of k k) n : ModuleCat.{u} k) :=
  shortComplexClass (HomologicalComplex.homologyMapIso (S.augmentedFreeChainsIso k) (n + 1)).symm
    (S.ker_augmentedFreeChains_d k n) (S.range_augmentedFreeChains_d k n)

/-- Every reduced homology class of a trisp is the class of a reduced cycle. -/
theorem reducedChainClass_surjective (n : ℕ) : Function.Surjective (S.reducedChainClass k n) :=
  shortComplexClass_surjective _ _ _

/-- The class of a reduced cycle vanishes if and only if the cycle is a boundary. -/
theorem reducedChainClass_eq_zero_iff {n : ℕ} (z : S.reducedChainCycles k n) :
    S.reducedChainClass k n z = 0 ↔ (z : S.Simplex n →₀ k) ∈ S.chainBoundaries k n :=
  shortComplexClass_eq_zero_iff
    (HomologicalComplex.homologyMapIso (S.augmentedFreeChainsIso k) (n + 1)).symm
    (S.ker_augmentedFreeChains_d k n) (S.range_augmentedFreeChains_d k n) z

/-- The reduced homology of a trisp in degree `-1`: the homology of the augmented chain complex at
the module of the empty simplex. -/
abbrev reducedHomologyNegOne : ModuleCat.{u} k :=
  (S.augmentedChainComplex (ModuleCat.of k k)).homology 0

/-- The image of the augmentation is the image of the differential of the augmented complex. -/
theorem range_augmentedFreeChains_d_zero : LinearMap.range (S.freeAugmentation k) =
    LinearMap.range ((S.augmentedFreeChains k).sc 0).f.hom := by
  have h : ∀ i, i = 1 → LinearMap.range ((S.augmentedFreeChains k).d i 0).hom =
      LinearMap.range (S.freeAugmentation k) := by
    rintro _ rfl
    rfl
  exact (h _ (ChainComplex.prev _ _)).symm

/-- The differential of the augmented complex vanishes on the module of the empty simplex. -/
theorem augmentedFreeChains_sc_zero_g : ((S.augmentedFreeChains k).sc 0).g = 0 :=
  (S.augmentedFreeChains k).shape 0 ((ComplexShape.down ℕ).next 0) (by simp)

/-- The class of an element of the ring in the reduced homology in degree `-1`. This map identifies
the reduced homology in degree `-1` with the quotient of the ring by the image of the
augmentation. -/
def reducedClassNegOne : ModuleCat.of k k →ₗ[k] S.reducedHomologyNegOne k :=
  shortComplexClassTop (K := (S.augmentedFreeChains k).sc 0)
    (HomologicalComplex.homologyMapIso (S.augmentedFreeChainsIso k) 0).symm
    (S.range_augmentedFreeChains_d_zero k) (S.augmentedFreeChains_sc_zero_g k)

/-- Every class of the reduced homology in degree `-1` comes from the ring. -/
theorem reducedClassNegOne_surjective : Function.Surjective (S.reducedClassNegOne k) :=
  shortComplexClassTop_surjective (K := (S.augmentedFreeChains k).sc 0)
    (HomologicalComplex.homologyMapIso (S.augmentedFreeChainsIso k) 0).symm
    (S.range_augmentedFreeChains_d_zero k) (S.augmentedFreeChains_sc_zero_g k)

/-- The class of an element of the ring vanishes in the reduced homology in degree `-1` if and only
if it is the sum of the coefficients of a `0`-chain. -/
theorem reducedClassNegOne_eq_zero_iff (r : k) :
    S.reducedClassNegOne k r = 0 ↔ r ∈ LinearMap.range (S.freeAugmentation k) :=
  shortComplexClassTop_eq_zero_iff (K := (S.augmentedFreeChains k).sc 0)
    (HomologicalComplex.homologyMapIso (S.augmentedFreeChainsIso k) 0).symm
    (S.range_augmentedFreeChains_d_zero k) (S.augmentedFreeChains_sc_zero_g k) r

/-- If a trisp has a vertex, then its reduced homology in degree `-1` vanishes. -/
theorem subsingleton_reducedHomologyNegOne [h : Nonempty (S.Simplex 0)] :
    Subsingleton (S.reducedHomologyNegOne k) := by
  obtain ⟨s⟩ := h
  refine ⟨fun x y => ?_⟩
  have : ∀ x : S.reducedHomologyNegOne k, x = 0 := fun x => by
    obtain ⟨r, rfl⟩ := S.reducedClassNegOne_surjective k x
    exact (S.reducedClassNegOne_eq_zero_iff k r).2
      ⟨Finsupp.single s r, by simp [freeAugmentation]⟩
  rw [this x, this y]

/-- For the trisp without simplices the reduced homology in degree `-1` is the ring. -/
def reducedHomologyNegOneEquivOfIsEmpty [IsEmpty (S.Simplex 0)] :
    ModuleCat.of k k ≃ₗ[k] S.reducedHomologyNegOne k :=
  LinearEquiv.ofBijective (S.reducedClassNegOne k) ⟨(injective_iff_map_eq_zero _).2 fun r hr => by
    obtain ⟨c, rfl⟩ := (S.reducedClassNegOne_eq_zero_iff k r).1 hr
    rw [Subsingleton.elim c 0, map_zero], S.reducedClassNegOne_surjective k⟩

/-- If a trisp has a vertex, then its homology in degree `0` is the product of the reduced homology
and the ring. -/
theorem nonempty_homologyModule_zero_equiv [h : Nonempty (S.Simplex 0)] :
    Nonempty (S.homologyModule k 0 ≃ₗ[k]
      (S.reducedHomology (ModuleCat.of k k) 0 : ModuleCat.{u} k) × k) := by
  obtain ⟨s⟩ := h
  -- a `0`-chain is the sum of a reduced cycle and of a multiple of the vertex `s`
  let q : (S.Simplex 0 →₀ k) →ₗ[k] S.reducedChainCycles k 0 :=
    (LinearMap.id - Finsupp.lsingle s ∘ₗ S.freeAugmentation k).codRestrict _ fun c => by
      change S.freeAugmentation k _ = 0
      simp [freeAugmentation]
  let F : (S.Simplex 0 →₀ k) →ₗ[k]
      (S.reducedHomology (ModuleCat.of k k) 0 : ModuleCat.{u} k) × k :=
    ((S.reducedChainClass k 0) ∘ₗ q).prod (S.freeAugmentation k)
  let π : (S.Simplex 0 →₀ k) →ₗ[k] S.homologyModule k 0 :=
    S.chainClass k 0 ∘ₗ Submodule.topEquiv.symm.toLinearMap
  have hπ : Function.Surjective π := (S.chainClass_surjective k 0).comp (LinearEquiv.surjective _)
  have hq : ∀ c, S.freeAugmentation k c = 0 → (q c : S.Simplex 0 →₀ k) = c := fun c hc => by
    simp [q, hc]
  have hF : Function.Surjective F := by
    rintro ⟨x, r⟩
    obtain ⟨z, rfl⟩ := S.reducedChainClass_surjective k 0 x
    have hz : S.freeAugmentation k z = 0 := z.2
    have h1 : S.freeAugmentation k (Finsupp.single s r) = r := by simp [freeAugmentation]
    refine ⟨z + Finsupp.single s r, Prod.ext (congrArg (S.reducedChainClass k 0)
      (Subtype.ext ?_)) ?_⟩
    · simp [q, hz, h1]
    · simp [F, hz, h1]
  have hker : LinearMap.ker π = LinearMap.ker F := by
    ext c
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Prod.ext_iff]
    refine (S.chainClass_eq_zero_iff k (Submodule.topEquiv.symm c)).trans
      ⟨fun hc => ?_, fun ⟨h₁, h₂⟩ => ?_⟩
    · have hc' : S.freeAugmentation k c = 0 := S.chainBoundaries_le_reducedChainCycles k 0 hc
      refine ⟨(S.reducedChainClass_eq_zero_iff k _).2 ?_, hc'⟩
      rw [hq c hc']
      exact hc
    · have := (S.reducedChainClass_eq_zero_iff k _).1 h₁
      rwa [hq c h₂] at this
  exact ⟨(π.quotKerEquivOfSurjective hπ).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
    F.quotKerEquivOfSurjective hF⟩

/-! ### Betti numbers and the Euler characteristic -/

section Rank

variable [IsDomain k] [IsNoetherianRing k]

/-- The rank of the homology is the difference of the ranks of the cycles and of the
boundaries. -/
theorem finrank_homologyModule_add (n : ℕ) [Finite (S.Simplex n)] :
    finrank k (S.homologyModule k n) + finrank k (S.chainBoundaries k n) =
      finrank k (S.chainCycles k n) := by
  exact finrank_add_finrank_of_ker_eq (M := S.Simplex n →₀ k)
    (S.chainBoundaries_le_chainCycles k n) (S.chainClass k n) (S.chainClass_surjective k n)
    (S.chainClass_eq_zero_iff k)

/-- **The Euler–Poincaré formula** for a trisp without simplices of dimension at least `N` and with
finitely many simplices in each dimension. -/
theorem sum_card_simplex_eq_sum_finrank [∀ n, Finite (S.Simplex n)] {N : ℕ}
    (hN : ∀ n, N ≤ n → IsEmpty (S.Simplex n)) :
    ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * Nat.card (S.Simplex n) =
      ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * finrank k (S.homologyModule k n) := by
  have key : ∀ m, ∑ n ∈ Finset.range (m + 1), (-1 : ℤ) ^ n * Nat.card (S.Simplex n) =
      ∑ n ∈ Finset.range (m + 1), (-1 : ℤ) ^ n * finrank k (S.homologyModule k n) +
        (-1) ^ m * finrank k (S.chainBoundaries k m) := by
    intro m
    induction m with
    | zero =>
      have h := S.finrank_homologyModule_add k 0
      have h' : finrank k (S.chainCycles k 0) = Nat.card (S.Simplex 0) := by
        have := Fintype.ofFinite (S.Simplex 0)
        exact (finrank_top k _).trans (by simp)
      simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul]
      omega
    | succ m ih =>
      have h := S.finrank_homologyModule_add k (m + 1)
      have h' : finrank k (S.chainBoundaries k m) + finrank k (S.chainCycles k (m + 1)) =
          Nat.card (S.Simplex (m + 1)) := by
        have := Fintype.ofFinite (S.Simplex (m + 1))
        exact (LinearMap.finrank_range_add_finrank_ker (S.boundary k m)).trans (by simp)
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (m + 1), ← h', ← h]
      push_cast
      ring
  cases N with
  | zero => simp
  | succ N =>
    have := hN (N + 1) le_rfl
    have h : S.chainBoundaries k N = ⊥ := by
      rw [chainBoundaries, LinearMap.range_eq_bot]
      exact LinearMap.ext fun c => by rw [Subsingleton.elim c 0, map_zero, map_zero]
    rw [key, h, finrank_bot]
    simp

end Rank

/-- The Euler characteristic of a trisp is the sum of the signs of its simplices, where the sum is
zero if there are infinitely many simplices. -/
theorem trispEulerChar_eq_finsum :
    trispEulerChar S.toSSet = ∑ᶠ p : Σ n, S.Simplex n, (-1 : ℤ) ^ p.1 := by
  have hb : Function.Bijective fun p : Σ n, S.Simplex n =>
      SSet.N.mk (ofSimplex p.2) (ofSimplex_mem_nonDegenerate p.2) := by
    constructor
    · rintro ⟨m, s⟩ ⟨n, t⟩ h
      have h' := (SSet.N.ext_iff _ _).1 h
      obtain rfl : m = n := congrArg SSet.S.dim h'
      exact congrArg _ (ofSimplex_injective (eq_of_heq (SSet.S.mk.inj h').2))
    · intro x
      obtain ⟨n, ⟨y, hy⟩, rfl⟩ := x.mk_surjective
      obtain ⟨s, rfl⟩ := (mem_nonDegenerate_iff y).1 hy
      exact ⟨⟨n, s⟩, rfl⟩
  exact (finsum_eq_of_bijective _ hb fun p => rfl).symm

/-- The Euler characteristic of a trisp with finitely many simplices is the alternating sum of the
numbers of simplices. -/
theorem trispEulerChar_eq_sum [∀ n, Finite (S.Simplex n)] {N : ℕ}
    (hN : ∀ n, N ≤ n → IsEmpty (S.Simplex n)) :
    trispEulerChar S.toSSet = ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * Nat.card (S.Simplex n) := by
  have hn : ∀ p : Σ n, S.Simplex n, p.1 < N := fun p => by
    by_contra h
    exact (hN p.1 (not_lt.1 h)).false p.2
  have (n : ℕ) := Fintype.ofFinite (S.Simplex n)
  have hs : Finite (Σ n, S.Simplex n) := by
    refine Finite.of_injective (fun p => (⟨⟨p.1, hn p⟩, p.2⟩ : Σ n : Fin N, S.Simplex n)) ?_
    rintro ⟨m, s⟩ ⟨n, t⟩ h
    simp only [Sigma.mk.injEq, Fin.mk.injEq] at h
    exact Sigma.ext h.1 h.2
  have := Fintype.ofFinite (Σ n, S.Simplex n)
  rw [trispEulerChar_eq_finsum, finsum_eq_sum_of_fintype,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range N) (g := Sigma.fst)
      fun p _ => Finset.mem_range.2 (hn p)]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hc : (Finset.univ.filter fun p : Σ n, S.Simplex n => p.1 = n).card =
      Nat.card (S.Simplex n) := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine (Finset.card_bij (fun s _ => (⟨n, s⟩ : Σ n, S.Simplex n)) ?_ ?_ ?_).symm
    · simp
    · intro s _ t _ h
      simpa using h
    · rintro ⟨m, s⟩ h
      obtain rfl : m = n := (Finset.mem_filter.1 h).2
      exact ⟨s, Finset.mem_univ _, rfl⟩
  rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2], Finset.sum_const, hc,
    nsmul_eq_mul, mul_comm]

end TopComb.GluingData
