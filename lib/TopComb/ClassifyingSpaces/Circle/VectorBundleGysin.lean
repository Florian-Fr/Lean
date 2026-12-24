module

public import TopComb.ClassifyingSpaces.Circle.NumerableThom
public import TauCeti.Topology.VectorBundle.Smul

/-!
# The Gysin sequence of a vector bundle

Let `E → B` be a real vector bundle, `K` a commutative ring, `M` a `K`-module and
`u ∈ Hʳ(E, E₀; K)` a relative class for which the Thom map `a ↦ π^*a ⌣ u` is bijective in all
degrees. With the Euler class `e ∈ Hʳ(B; K)` of `u` and the projection `p : E₀ → B` of the nonzero
vectors, the exact sequence of the pair `(E, E₀)` becomes the **Gysin sequence**

`⋯ → Hᵖ(B; M) --(⌣ e)--> Hᵖ⁺ʳ(B; M) --p^*--> Hᵖ⁺ʳ(E₀; M) --ψ--> Hᵖ⁺¹(B; M) → ⋯`.

The bundle `E₀` is homotopy equivalent to the sphere bundle, so this is the sequence of
T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.2, p. 184.

* `TopComb.eulerCup`, `TopComb.puncturedProj`, `TopComb.gysinMap`: the three maps;
* `TopComb.exact_eulerCup_puncturedProj`, `TopComb.exact_puncturedProj_gysinMap`,
  `TopComb.exact_gysinMap_eulerCup`: exactness.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Topology Set Bundle Module TauCeti

universe w

namespace TopComb

variable {B : Type w} [TopologicalSpace B] (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The zero section and the projection of a vector bundle are homotopy inverses. -/
def zeroSectionEquiv : ContinuousMap.HomotopyEquiv B (TotalSpace F E) where
  toFun := ⟨zeroSection F E, Trivialization.continuous_zeroSection ℝ⟩
  invFun := ⟨π F E, FiberBundle.continuous_proj F E⟩
  left_inv := ContinuousMap.Homotopic.refl _
  right_inv := ⟨{
    toFun := fun z => TotalSpace.mk' F z.2.proj ((z.1 : ℝ) • z.2.2)
    continuous_toFun := (continuous_subtype_val.comp continuous_fst).smul_totalSpace continuous_snd
    map_zero_left := fun z => congrArg (TotalSpace.mk' F z.proj) (zero_smul ℝ z.2)
    map_one_left := fun z => congrArg (TotalSpace.mk' F z.proj) (one_smul ℝ z.2) }⟩

/-- The projection of the nonzero vectors of a vector bundle to the base. -/
def puncturedProj : TopCat.of (zeroSectionCompl F E) ⟶ TopCat.of B :=
  (thomPair F E).map ≫ thomPairProj F E

variable {K : Type w} [CommRing K] (M : ModuleCat.{w} K)

/-- The zero section as a morphism of spaces is the map of the homotopy equivalence. -/
theorem zeroSectionHom_eq :
    zeroSectionHom F E = TopCat.ofHom (zeroSectionEquiv F E).toFun :=
  TopCat.ext fun b ↦ zeroSectionHom_apply F E b

/-- The projection after the zero section is the identity. -/
theorem zeroSectionHom_comp_thomPairProj :
    zeroSectionHom F E ≫ thomPairProj F E = 𝟙 (TopCat.of B) :=
  TopCat.ext fun b ↦ (thomPairProj_apply F E _).trans
    (congrArg TotalSpace.proj (zeroSectionHom_apply F E b))

variable {F E} in
/-- Pulling back along the projection and then along the zero section is the identity. -/
theorem zeroSection_thomPairProj (m : ℕ)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M m) :
    TopCat.singularCohomologyMap (zeroSectionHom F E) m
      (TopCat.singularCohomologyMap (thomPairProj F E) m a) = a := by
  rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
    zeroSectionHom_comp_thomPairProj,
    TopCat.singularCohomologyMap_id]
  rfl

variable {F E} in
/-- Pulling back along the zero section is injective. -/
theorem injective_zeroSectionHom (m : ℕ) : Function.Injective
    (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
      (zeroSectionHom F E) m) := by
  have : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
      (zeroSectionHom F E) m) := by
    rw [zeroSectionHom_eq]
    exact (zeroSectionEquiv F E).isIso_singularCohomologyMap (ModuleCat.of K K) K M m
  exact ((ConcreteCategory.isIso_iff_bijective _).1 this).1

variable {F E} in
/-- Pulling back along the zero section and then along the projection is the identity. -/
theorem thomPairProj_zeroSection (m : ℕ)
    (a : (thomPair F E).fst.singularCohomology (ModuleCat.of K K) K M m) :
    TopCat.singularCohomologyMap (thomPairProj F E) m
      (TopCat.singularCohomologyMap (zeroSectionHom F E) m a) = a :=
  injective_zeroSectionHom M m (zeroSection_thomPairProj M m _)

variable {r : ℕ}
  (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r)

/-- The Euler class in `Hʳ(B; K)` of a relative class `u ∈ Hʳ(E, E₀; K)`. -/
abbrev eulerOf : (TopCat.of B).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r :=
  eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E r u

/-- The right cup product `Hᵖ(B; M) → Hᵐ(B; M)`, `a ↦ a ⌣ e`, by a class `e ∈ Hʳ(B; K)`,
`p + r = m`. -/
def cupRight (e : (TopCat.of B).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r)
    (p m : ℕ) (h : p + r = m) :
    (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p →ₗ[K]
      (TopCat.of B).singularCohomology (ModuleCat.of K K) K M m :=
  ((TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom p r m h).flip e

/-- **Forgetting supports in the Thom isomorphism**: the Euler class of `π^*a ⌣ u` is
`a ⌣ e(u)`. -/
theorem eulerClass_thomMap (p m : ℕ) (h : p + r = m)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p) :
    eulerClass (ModuleCat.of K K) K M F E m (thomMap F E M r p m h u a) =
      cupRight M (eulerOf F E u) p m h a := by
  rw [thomMap_apply, eulerClass_def, ConcreteCategory.comp_apply,
    TopPair.singularCohomologyπ_singularCup, ← TopCat.singularCup_naturality]
  refine (congrArg (fun x ↦ (TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv
    (ρ_ M).hom p r m h x _) (zeroSection_thomPairProj M p a)).trans ?_
  simp only [cupRight, LinearMap.flip_apply, eulerOf, eulerClass_def, ConcreteCategory.comp_apply]
  rfl

/-- The image in `Hᵐ(E; M)` of the Thom map of `a` is `π^*(a ⌣ e)`. -/
theorem singularCohomologyπ_thomMap (p m : ℕ) (h : p + r = m)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p) :
    (thomPair F E).singularCohomologyπ (ModuleCat.of K K) K M m (thomMap F E M r p m h u a) =
      TopCat.singularCohomologyMap (thomPairProj F E) m (cupRight M (eulerOf F E u) p m h a) := by
  apply injective_zeroSectionHom M m
  rw [zeroSection_thomPairProj, ← eulerClass_thomMap, eulerClass_def, ConcreteCategory.comp_apply]

omit [NormedSpace ℝ F] [∀ b, Module ℝ (E b)] [VectorBundle ℝ F E] in
/-- Pulling back to the nonzero vectors is pulling back to the total space and restricting. -/
theorem puncturedProj_apply (m : ℕ)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M m) :
    TopCat.singularCohomologyMap (puncturedProj F E) m a =
      TopCat.singularCohomologyMap (thomPair F E).map m
        (TopCat.singularCohomologyMap (thomPairProj F E) m a) :=
  ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (thomPair F E).map
    (thomPairProj F E) m) a

variable {F E u} {M}
  (ht : ∀ p m (h : p + r = m), Function.Bijective (thomMap F E M r p m h u))

/-- **The Gysin map** `ψ : Hⁿ(E₀; M) → Hᵖ(B; M)`, `n + 1 = p + r`: the connecting map of the pair
`(E, E₀)` followed by the inverse of the Thom isomorphism. -/
def gysinMap (n p : ℕ) (h : n + 1 = p + r) :
    (TopCat.of (zeroSectionCompl F E)).singularCohomology (ModuleCat.of K K) K M n →ₗ[K]
      (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p :=
  (LinearEquiv.ofBijective _ (ht p (n + 1) h.symm)).symm.toLinearMap ∘ₗ
    ((thomPair F E).singularCohomologyδ (ModuleCat.of K K) K M n (n + 1) rfl).hom

omit [NormedSpace ℝ F] [∀ b, Module ℝ (E b)] [VectorBundle ℝ F E] in
/-- The Thom map of the Gysin map is the connecting map. -/
theorem thomMap_gysinMap (n p : ℕ) (h : n + 1 = p + r)
    (c : (TopCat.of (zeroSectionCompl F E)).singularCohomology (ModuleCat.of K K) K M n) :
    thomMap F E M r p (n + 1) h.symm u (gysinMap ht n p h c) =
      (thomPair F E).singularCohomologyδ (ModuleCat.of K K) K M n (n + 1) rfl c :=
  (LinearEquiv.ofBijective _ (ht p (n + 1) h.symm)).apply_symm_apply _

include ht in
/-- **Exactness of the Gysin sequence at `Hᵐ(B)`**: `Hᵖ(B) --(⌣ e)--> Hᵐ(B) --p^*--> Hᵐ(E₀)`,
`p + r = m`. -/
theorem exact_eulerCup_puncturedProj (p m : ℕ) (h : p + r = m) :
    Function.Exact (cupRight M (eulerOf F E u) p m h)
      (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
        (puncturedProj F E) m) := by
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((thomPair F E).singularCohomology_exact_space (ModuleCat.of K K) K M m)
  intro b
  rw [puncturedProj_apply]
  refine (hex _).trans ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ⟨thomMap F E M r p m h u a, ?_⟩⟩
  · obtain ⟨a, rfl⟩ := (ht p m h).2 y
    refine ⟨a, ?_⟩
    have hy' := (singularCohomologyπ_thomMap F E M u p m h a).symm.trans hy
    exact ((zeroSection_thomPairProj M m _).symm.trans (congrArg
      (TopCat.singularCohomologyMap (zeroSectionHom F E) m) hy')).trans
        (zeroSection_thomPairProj M m _)
  · rw [← ha]
    exact singularCohomologyπ_thomMap F E M u p m h a

/-- **Exactness of the Gysin sequence at `Hᵐ(E₀)`**: `Hᵐ(B) --p^*--> Hᵐ(E₀) --ψ--> Hᵖ(B)`,
`m + 1 = p + r`. -/
theorem exact_puncturedProj_gysinMap (m p : ℕ) (h : m + 1 = p + r) :
    Function.Exact (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
      (puncturedProj F E) m) (gysinMap ht m p h) := by
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((thomPair F E).singularCohomology_exact_subspace (ModuleCat.of K K) K M m (m + 1))
  intro c
  rw [← map_eq_zero_iff _ (ht p (m + 1) h.symm).1, thomMap_gysinMap]
  refine (hex c).trans ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨b, hb⟩ ↦
    ⟨TopCat.singularCohomologyMap (thomPairProj F E) m b, ?_⟩⟩
  · refine ⟨TopCat.singularCohomologyMap (zeroSectionHom F E) m y, ?_⟩
    rw [puncturedProj_apply, thomPairProj_zeroSection]
    exact hy
  · rw [puncturedProj_apply] at hb
    exact hb

/-- **Exactness of the Gysin sequence at `Hᵖ(B)`**: `Hⁿ(E₀) --ψ--> Hᵖ(B) --(⌣ e)--> Hⁿ⁺¹(B)`,
`n + 1 = p + r`. -/
theorem exact_gysinMap_eulerCup (n p : ℕ) (hn : n + 1 = p + r) :
    Function.Exact (gysinMap ht n p hn) (cupRight M (eulerOf F E u) p (n + 1) hn.symm) := by
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((thomPair F E).singularCohomology_exact_relative (ModuleCat.of K K) K M n (n + 1))
  intro a
  have hinj : Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := M) (thomPairProj F E) (n + 1)) := fun x y hxy ↦ by
    rw [← zeroSection_thomPairProj (F := F) (E := E) M _ x, hxy, zeroSection_thomPairProj]
  rw [← map_eq_zero_iff _ hinj, ← singularCohomologyπ_thomMap]
  refine (hex _).trans ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · exact (ht p (n + 1) hn.symm).1 ((thomMap_gysinMap ht n p hn c).trans hc)
  · exact (thomMap_gysinMap ht n p hn c).symm.trans (congrArg _ hc)

/-- The linear equivalence in cohomology given by pulling back along a homotopy equivalence. -/
def homotopyPullback {S T : Type w} [TopologicalSpace S] [TopologicalSpace T]
    (a : ContinuousMap.HomotopyEquiv S T) (M : ModuleCat.{w} K) (n : ℕ) :
    (TopCat.of T).singularCohomology (ModuleCat.of K K) K M n ≃ₗ[K]
      (TopCat.of S).singularCohomology (ModuleCat.of K K) K M n :=
  LinearEquiv.ofBijective (TopCat.singularCohomologyMap (TopCat.ofHom a.toFun) n).hom
    ((ConcreteCategory.isIso_iff_bijective _).1
      (a.isIso_singularCohomologyMap (ModuleCat.of K K) K M n))

/-- The equivalence of a homotopy equivalence is the pullback. -/
@[simp] theorem homotopyPullback_apply {S T : Type w} [TopologicalSpace S] [TopologicalSpace T]
    (a : ContinuousMap.HomotopyEquiv S T) (M : ModuleCat.{w} K) (n : ℕ) (x) :
    homotopyPullback a M n x = TopCat.singularCohomologyMap (TopCat.ofHom a.toFun) n x := rfl

/-- **The Gysin sequence of a fibration equivalent to the bundle of nonzero vectors.** Let
`u ∈ Hʳ(E, E₀; K)` be a class whose Thom map is bijective, with Euler class `e`, and let `q : S → B`
be a map which is the projection `E₀ → B` up to a homotopy equivalence `S ≃ E₀`. Then there is a
long exact sequence

`⋯ → Hᵖ(B; M) --(⌣ e)--> Hᵖ⁺ʳ(B; M) --q^*--> Hᵖ⁺ʳ(S; M) --ψ--> Hᵖ⁺¹(B; M) → ⋯`,

and `q^*` is injective in the degrees where the relative cohomology of `(E, E₀)` vanishes. -/
theorem exists_gysin (ht : ∀ p m (h : p + r = m), Function.Bijective (thomMap F E M r p m h u))
    {S : Type w} [TopologicalSpace S] (a : ContinuousMap.HomotopyEquiv S (zeroSectionCompl F E))
    (q : TopCat.of S ⟶ TopCat.of B) (hq : TopCat.ofHom a.toFun ≫ puncturedProj F E = q) :
    ∃ ψ : ∀ n p, n + 1 = p + r →
      ((TopCat.of S).singularCohomology (ModuleCat.of K K) K M n →ₗ[K]
        (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p),
      (∀ p m (h : p + r = m), Function.Exact (cupRight M (eulerOf F E u) p m h)
        (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M) q m)) ∧
      (∀ m p (h : m + 1 = p + r), Function.Exact
        (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M) q m) (ψ m p h)) ∧
      ∀ n p (h : n + 1 = p + r),
        Function.Exact (ψ n p h) (cupRight M (eulerOf F E u) p (n + 1) h.symm) := by
  let A := homotopyPullback a M
  have hA (n : ℕ) (x) : TopCat.singularCohomologyMap q n x =
      A n (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
        (puncturedProj F E) n x) := by
    subst hq
    exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (TopCat.ofHom a.toFun)
      (puncturedProj F E) n) x
  refine ⟨fun n p h ↦ gysinMap ht n p h ∘ₗ (A n).symm.toLinearMap, fun p m h y ↦ ?_,
    fun m p h y ↦ ?_, fun n p h y ↦ ?_⟩
  · rw [hA, LinearEquiv.map_eq_zero_iff]
    exact exact_eulerCup_puncturedProj ht p m h y
  · refine (exact_puncturedProj_gysinMap ht m p h ((A m).symm y)).trans ?_
    refine exists_congr fun x ↦ ?_
    rw [hA, LinearEquiv.eq_symm_apply]
  · refine (exact_gysinMap_eulerCup ht n p h y).trans ⟨fun ⟨x, hx⟩ ↦ ⟨A n x, ?_⟩, fun ⟨x, hx⟩ ↦
      ⟨(A n).symm x, hx⟩⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hx]

/-- Pulling back to a space over the base equivalent to the bundle of nonzero vectors is injective
in every degree in which the relative cohomology of `(E, E₀)` vanishes. -/
theorem injective_of_isZero_thomPair {n : ℕ} {S : Type w} [TopologicalSpace S]
    (hz : IsZero ((thomPair F E).singularCohomology (ModuleCat.of K K) K M n))
    (a : ContinuousMap.HomotopyEquiv S (zeroSectionCompl F E))
    (q : TopCat.of S ⟶ TopCat.of B) (hq : TopCat.ofHom a.toFun ≫ puncturedProj F E = q) :
    Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
      q n) := by
  subst hq
  have := ModuleCat.subsingleton_of_isZero hz
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((thomPair F E).singularCohomology_exact_space (ModuleCat.of K K) K M n)
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have h₁ := (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (TopCat.ofHom a.toFun)
    (puncturedProj F E) n) x).symm.trans hx
  have h₂ := (homotopyPullback a M n).map_eq_zero_iff.1 h₁
  obtain ⟨y, hy⟩ := (hex _).1 ((puncturedProj_apply F E M n x).symm.trans h₂)
  have h₃ : TopCat.singularCohomologyMap (thomPairProj F E) n x = 0 := by
    rw [← map_zero (ConcreteCategory.hom ((thomPair F E).singularCohomologyπ
      (ModuleCat.of K K) K M n)), ← Subsingleton.elim y 0]
    exact hy.symm
  rw [← zeroSection_thomPairProj (F := F) (E := E) M n x, h₃, map_zero]

end TopComb
