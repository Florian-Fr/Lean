module

public import TopComb.ClassifyingSpaces.OrbitDimension.RelativeScalarGysin

/-!
# The low degrees of the Gysin sequences

Let `P` be a circle space over `ES¹`, let `B ⊆ P` be an invariant subset and let `F` be a complex
vector space of real dimension `r`. The Thom space of a vector bundle of rank `r` has no reduced
cohomology in degrees less than `r`. So the projection

`Hⁿ(P/S¹, B/S¹; M) → Hⁿ(P ×_{S¹} S(F), B ×_{S¹} S(F); M)`

is injective for `n < r` and onto for `n + 1 < r`, and similarly for `Hⁿ(P/S¹, B/S¹) → Hⁿ(P, B)`
with `r = 2`. With the exact Gysin sequences this gives the dimensions in T. tom Dieck,
*Transformation Groups* (de Gruyter 1987), III.(6.3)–(6.5), p. 219, in all degrees.

* `TopComb.CircleNumeration.injective_relScalarProj`, `surjective_relScalarProj_low`: the sphere
  bundles of `F`;
* `TopComb.CircleNumeration.surjective_relProj_zero`: the case `r = 2`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology MulAction TauCeti Bundle Module
open TopComb.PairLocalization (H R pull rel)

namespace TopComb

section VectorBundles

universe w

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {K : Type w} [CommRing K] (M : ModuleCat.{w} K)

/-- Pulling back to a space over the base equivalent to the bundle of nonzero vectors is onto in
degree `n` if the cohomology of `(E, E₀)` vanishes in degree `n + 1`. -/
theorem surjective_of_isZero_thomPair {n : ℕ} {S : Type w} [TopologicalSpace S]
    (hz : IsZero ((thomPair F E).singularCohomology (ModuleCat.of K K) K M (n + 1)))
    (a : ContinuousMap.HomotopyEquiv S (zeroSectionCompl F E))
    (q : TopCat.of S ⟶ TopCat.of B) (hq : TopCat.ofHom a.toFun ≫ puncturedProj F E = q) :
    Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
      q n) := by
  subst hq
  have := ModuleCat.subsingleton_of_isZero hz
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((thomPair F E).singularCohomology_exact_subspace (ModuleCat.of K K) K M n (n + 1))
  intro x
  obtain ⟨c, rfl⟩ := (homotopyPullback a M n).surjective x
  obtain ⟨y, hy⟩ := (hex c).1 (Subsingleton.elim _ _)
  refine ⟨TopCat.singularCohomologyMap (zeroSectionHom F E) n y, ?_⟩
  refine (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (TopCat.ofHom a.toFun)
    (puncturedProj F E) n) _).trans (congrArg (homotopyPullback a M n) ?_)
  refine (puncturedProj_apply F E M n _).trans (Eq.trans ?_ hy)
  exact congrArg (TopCat.singularCohomologyMap (thomPair F E).map n)
    (thomPairProj_zeroSection M n y)

end VectorBundles

namespace CircleNumeration

open RelativeDouble OrbitPairs

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K) {P : Type} [TopologicalSpace P]
  [MulAction Circle P] [ContinuousSMul Circle P] (N : CircleNumeration P)
  (l : C(P, MilnorJoin Circle)) (hl : ∀ (g : Circle) x, l (g • x) = g • l x)
  (B : SubMulAction Circle P)

/-! ### The line bundle -/

include N in
/-- The pullback `H⁰(P/S¹; M) → H⁰(P; M)` is onto. -/
theorem surjective_moduleProj_zero : Function.Surjective (moduleProj M P 0) := by
  have hz := isZero_singularCohomology_thomPair (F := ℂ) (E := (N.powerLine 1).Fiber)
    (ModuleCat.of K K) M (n := 1) (by rw [Complex.finrank_real_complex]; exact one_lt_two)
  exact surjective_of_isZero_thomPair (F := ℂ) (E := (N.powerLine 1).Fiber) M hz N.puncturedEquiv _
    N.puncturedEquiv_comp_proj

include l hl in
/-- The pullback `H⁰(P/S¹, B/S¹; M) → H⁰(P, B; M)` is onto. -/
theorem surjective_relProj_zero : Function.Surjective (relProj M B 0) := by
  have hs := surjective_moduleProj_zero M (doubleNumeration l hl B)
  have hex : Function.Exact (moduleProj M (Double (B : Set P)) 0)
      (0 : _ →ₗ[K] H M (TopCat.of P) 0) := fun y ↦ ⟨fun _ ↦ hs y, fun _ ↦ rfl⟩
  intro y
  obtain ⟨a, ha, hay⟩ := exists_preimage_of_split hex
    (toBottom_moduleProj M B 0) (moduleProj_orbitOfFold M B 0)
    (orbitToBottom_orbitOfFold M B 0) (toBottom_toDouble M (B : Set P) 0 y) rfl
  obtain ⟨z, rfl⟩ := (exact_orbitToDouble M B 0 a).1 ha
  exact ⟨z, injective_toDouble M (B : Set P) 0
    ((moduleProj_orbitToDouble M B 0 z).symm.trans hay)⟩

/-! ### The sphere bundles -/

variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {r : ℕ}

include N in
/-- The pullback `Hⁿ(P/S¹; M) → Hⁿ(P ×_{S¹} S(F); M)` is injective for `n < r`. -/
theorem injective_scalarProj (hr : finrank ℝ F = r) {n : ℕ} (hn : n < r) :
    Function.Injective (pull M (TopCat.ofHom (scalarProj P F)) n) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have hz := isZero_singularCohomology_thomPair (F := F) (E := (N.scalarBundle F).Fiber)
    (ModuleCat.of K K) M (n := n) (hr.symm ▸ hn)
  exact injective_of_isZero_thomPair (F := F) (E := (N.scalarBundle F).Fiber) hz
    (N.scalarPuncturedEquiv F) _ N.scalarPuncturedEquiv_comp_proj

include N in
/-- The pullback `Hⁿ(P/S¹; M) → Hⁿ(P ×_{S¹} S(F); M)` is onto for `n + 1 < r`. -/
theorem surjective_scalarProj (hr : finrank ℝ F = r) {n : ℕ} (hn : n + 1 < r) :
    Function.Surjective (pull M (TopCat.ofHom (scalarProj P F)) n) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have hz := isZero_singularCohomology_thomPair (F := F) (E := (N.scalarBundle F).Fiber)
    (ModuleCat.of K K) M (n := n + 1) (hr.symm ▸ hn)
  exact surjective_of_isZero_thomPair (F := F) (E := (N.scalarBundle F).Fiber) M hz
    (N.scalarPuncturedEquiv F) _ N.scalarPuncturedEquiv_comp_proj

omit [FiniteDimensional ℂ F] in
/-- The projection of doubles on the relative classes. -/
theorem orbitToDouble_relScalarProj (n : ℕ) (z : R M (pair (orbitSet B)) n) :
    orbitToDouble M (sphereSub F B) n (relScalarProj M B F n z) =
      doubleScalarProj M B n (orbitToDouble M B n z) :=
  orbitToDouble_rel M ContinuousMap.fst (fst_sphere_smul P F) (fun _ h ↦ h) n z

include l hl in
/-- **The projection** `Hⁿ(P/S¹, B/S¹; M) → Hⁿ(P ×_{S¹} S(F), B ×_{S¹} S(F); M)` is injective for
`n < r`. -/
theorem injective_relScalarProj (hr : finrank ℝ F = r) {n : ℕ} (hn : n < r) :
    Function.Injective (relScalarProj M B F n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ injective_orbitToDouble M B n ?_
  refine injective_scalarProj M (doubleNumeration l hl B) F hr hn ?_
  rw [← sphereSwap_doubleScalarProj, ← orbitToDouble_relScalarProj, hx, map_zero, map_zero,
    map_zero, map_zero]

include l hl in
/-- **The projection** `Hⁿ(P/S¹, B/S¹; M) → Hⁿ(P ×_{S¹} S(F), B ×_{S¹} S(F); M)` is onto for
`n + 1 < r`. -/
theorem surjective_relScalarProj_low (hr : finrank ℝ F = r) {n : ℕ} (hn : n + 1 < r) :
    Function.Surjective (relScalarProj M B F n) := by
  have hs := surjective_scalarProj M (doubleNumeration l hl B) F hr hn
  have hex : Function.Exact (doubleScalarProj (F := F) M B n)
      (0 : _ →ₗ[K] H M (TopCat.of P) 0) := fun y ↦ by
    refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    obtain ⟨x, hx⟩ := hs (sphereSwap M B F n y)
    exact ⟨x, (bijective_sphereSwap M B F n).1 ((sphereSwap_doubleScalarProj M B n x).trans hx)⟩
  intro y
  obtain ⟨a, ha, hay⟩ := exists_preimage_of_split hex
    (orbitToBottom_doubleScalarProj M B n) (doubleScalarProj_orbitOfFold M B n)
    (orbitToBottom_orbitOfFold M B n) ((exact_orbitToDouble M _ n _).2 ⟨y, rfl⟩) rfl
  obtain ⟨z, rfl⟩ := (exact_orbitToDouble M B n a).1 ha
  exact ⟨z, injective_orbitToDouble M (sphereSub F B) n
    ((orbitToDouble_relScalarProj M B F n z).trans hay)⟩

end CircleNumeration

end TopComb
