module

public import TopComb.Cohomology.AlexanderDuality.LinkingCircle
public import TopComb.Cech.SphereHalves

@[expose] public section

/-!
# Alexander duality in homology spheres

Let `M` be a compact oriented `n`-manifold, second countable, that is an integral Čech cohomology
`n`-sphere, and `A ⊆ M` a closed set. The Alexander duality homomorphism
`Ȟ^p(A; ℤ) → H_q(M ∖ A; ℤ)`, `p + 1 + q = n`, gives `H̃_q(M ∖ A; ℤ) ≅ H̃^{n-q-1}(A; ℤ)`:

* `AlexanderDuality.bijective_alexanderDuality_sphere`: it is an isomorphism for `p, q > 0`;
* `AlexanderDuality.surjective_alexanderDuality_sphere`: it is surjective for `q > 0`; its kernel is
  the image of `Ȟ^p(M; ℤ)` (`AlexanderDuality.exact_alexanderDuality`), which consists of the
  constants for `p = 0`;
* `AlexanderDuality.injective_alexanderDuality_sphere`: it is injective for `p > 0`; its image is
  the kernel of `H_q(M ∖ A; ℤ) → H_q(M; ℤ)` (`AlexanderDuality.exact_alexanderDuality_complVal`),
  which is the reduced group for `q = 0`.

For a closed subset `A` that is a path-connected oriented `(n - 2)`-manifold, locally flat at one
point, a small circle around `A` induces an isomorphism `H₁(S¹; ℤ) ≅ H₁(M ∖ A; ℤ)`
(`AlexanderDuality.bijective_linkingCircle_sphere`).
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Set Topology Module TauCeti

namespace TopComb

namespace Cech

universe u v

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X] (k : NerveKind)
  (A : Set X) {R : Type v} [CommRing R] {M N P : ModuleCat.{max u v} R} (n : ℕ)

/-- Coefficient maps in Čech cohomology compose. -/
theorem coefficientMap_comp_linear (g : M ⟶ N) (g' : N ⟶ P) :
    coefficientMap (G := G) k A (g ≫ g') n =
      coefficientMap k A g n ≫ coefficientMap k A g' n := by
  refine cohomology_hom_ext fun 𝒰 => ?_
  rw [toCohomology_coefficientMap, toCohomology_coefficientMap_assoc, toCohomology_coefficientMap,
    ChainComplex.linearYonedaObjMap_comp, HomologicalComplex.homologyMap_comp, Category.assoc]

/-- The coefficient map of the identity. -/
theorem coefficientMap_id : coefficientMap (G := G) k A (𝟙 M) n = 𝟙 _ := by
  refine cohomology_hom_ext fun 𝒰 => ?_
  rw [toCohomology_coefficientMap, ChainComplex.linearYonedaObjMap_id,
    HomologicalComplex.homologyMap_id, Category.id_comp, Category.comp_id]

/-- **Isomorphic coefficients** give isomorphic Čech cohomology groups. -/
def coefficientIso (e : M ≅ N) : cohomology G X A M n k ≅ cohomology G X A N n k where
  hom := coefficientMap k A e.hom n
  inv := coefficientMap k A e.inv n
  hom_inv_id := by rw [← coefficientMap_comp_linear, e.hom_inv_id, coefficientMap_id]
  inv_hom_id := by rw [← coefficientMap_comp_linear, e.inv_hom_id, coefficientMap_id]

/-- **An integral Čech cohomology `n`-sphere has no cohomology in degrees `i ≠ 0, n`**, for the
coefficients `ℤ` in the first universe. -/
theorem IsIntCohomologySphere.subsingleton_intModule {X : Type} [TopologicalSpace X] {n : ℕ}
    (h : IsIntCohomologySphere X n) {i : ℕ} (hi0 : i ≠ 0) (hin : i ≠ n) :
    Subsingleton (cohomology PUnit.{1} X ∅ AlexanderDuality.intModule i) := by
  have := h.subsingleton hi0 hin
  exact (coefficientIso (G := PUnit.{1}) .rel (∅ : Set X) i
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).symm.toModuleIso).toLinearEquiv.injective.subsingleton

end Cech

namespace AlexanderDuality

open Cech

variable {M E : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
  {A : Set M} (hA : IsClosed A) (hM : IsIntCohomologySphere M n)

include hM

/-- **Alexander duality in a homology sphere**: for a closed subset `A` of an oriented
`n`-manifold `M` that is an integral Čech cohomology sphere, `Ȟ^p(A; ℤ) ≅ H_q(M ∖ A; ℤ)` for
`p + 1 + q = n` and `p, q > 0`. -/
theorem bijective_alexanderDuality_sphere {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : p + 1 + q = n) :
    Function.Bijective (alexanderDuality o hn intModule hA p q h) :=
  bijective_alexanderDuality o hn intModule hA p q h
    (hM.subsingleton_intModule hp (by lia)) (hM.subsingleton_intModule (by lia) (by lia))

/-- **Alexander duality in a homology sphere, `q > 0`**: the homomorphism
`Ȟ^p(A; ℤ) → H_q(M ∖ A; ℤ)` is surjective. -/
theorem surjective_alexanderDuality_sphere {p q : ℕ} (hq : q ≠ 0) (h : p + 1 + q = n) :
    Function.Surjective (alexanderDuality o hn intModule hA p q h) :=
  surjective_alexanderDuality o hn intModule hA p q h
    (hM.subsingleton_intModule (by lia) (by lia))

/-- **Alexander duality in a homology sphere, `p > 0`**: the homomorphism
`Ȟ^p(A; ℤ) → H_q(M ∖ A; ℤ)` is injective. -/
theorem injective_alexanderDuality_sphere {p q : ℕ} (hp : p ≠ 0) (h : p + 1 + q = n) :
    Function.Injective (alexanderDuality o hn intModule hA p q h) := by
  have := hM.subsingleton_intModule hp (by lia)
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := (exact_alexanderDuality o hn intModule hA p q h x).1 hx
  rw [Subsingleton.elim y 0, map_zero]

include o hn in
/-- **The linking circle of a codimension two submanifold of a homology sphere**: let `M` be an
oriented `(k + 2)`-manifold that is an integral Čech cohomology sphere, `k > 0`, and `A ⊆ M` a
closed subset that is a path-connected oriented `k`-manifold. For an open embedding
`e : E₁ × ℂ → M` with `e⁻¹(A) = E₁ × 0` the small circle `z ↦ e(v, z)` around `A` induces an
isomorphism `H₁(S¹; ℤ) ≅ H₁(M ∖ A; ℤ)`, both groups being isomorphic to `ℤ`. -/
theorem bijective_linkingCircle_sphere [CompactSpace A] [PathConnectedSpace A] {E' : Type}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' A] {k : ℕ}
    (oA : HomologicalOrientation A E' k) (hk : finrank ℝ E' = k) (hk₀ : k ≠ 0) (h : k + 1 + 1 = n)
    {E₁ : Type} [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
    [ContinuousAdd E₁] [ContinuousSMul ℝ E₁] {e : C(E₁ × ℂ, M)} (heo : IsOpenEmbedding e)
    (he : ∀ p, e p ∈ A ↔ p.2 = 0) (v : E₁) :
    Function.Bijective
      (singularHomologyMap intModule 1 (TopCat.ofHom (linkingCircle hA e he v))) :=
  bijective_linkingCircle o hn hA oA hk h (hM.subsingleton_intModule hk₀ (by lia))
    (hM.subsingleton_intModule (by lia) (by lia)) heo he v

end AlexanderDuality

end TopComb
