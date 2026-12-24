module

public import TopComb.EquivariantHomotopy.StableLocalization.LocalizationTheorem
public import TopComb.KTheory.EquivariantStable.CompactSpaces

/-!
# Euler classes and the localization theorem in equivariant K-theory

Let `G` be a finite group. In the stable theory of the groups `K̃_G^m(X)` the multiplication by the
Euler class of a complex representation `V` is the multiplication by the element
`λ₋₁(V) = Σ (-1)^i Λ^i V` of `R(G)`.

* `TopComb.EquivariantStable.stableK_eulerMap_apply`: the Euler maps of the theory.
* `TopComb.EquivariantStable.eulerElement_smul_eq_zero`: if there is a `G`-map `X → V ∖ {0}`, then
  `λ₋₁(V)` annihilates `K_G(X)`.
* `TopComb.EquivariantStable.exists_restriction_eq_eulerElement_smul` and
  `TopComb.EquivariantStable.eulerElement_smul_eq_zero_of_restriction`: if `B ⊆ X` is a pointed
  `G`-cofibration and `X → V` a `G`-map without zeros outside of `B`, then `λ₋₁(V)` annihilates the
  kernel and the cokernel of the restriction `K̃_G^{-n}(X) → K̃_G^{-n}(B)`.
* `TopComb.EquivariantStable.exists_localization`: the localization theorem for the subspace `X^S`
  of a pointed compact `G`-complex, in terms of elements.
* `TopComb.EquivariantStable.bijective_localizedRes_compactK`: the localization theorem as an
  isomorphism `S⁻¹K̃_G^*(X) ≅ S⁻¹K̃_G^*(X^S)`.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, III.(3.9), (3.10), p. 194.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set

namespace TopComb.EquivariantStable

open BurnsideRing EquivariantThom ExteriorCharacters PointedGSpace

universe u v

variable {G : Type u} [Group G] [Finite G]

/-- **The Euler class of a complex representation `V` in K-theory**, the element
`λ₋₁(V) = Σ (-1)^i Λ^i V` of `R(G)`. -/
def eulerElement (V : ComplexRep G) : repRing ℂ G :=
  lambda (FDRep.of (Representation.ofDistribMulAction ℂ G V))

omit [Finite G] in
/-- The character of `λ₋₁(V)` is `g ↦ det(1 - g | V)`; it vanishes at `g` if and only if `g` fixes a
non-zero vector of `V`. -/
theorem character_eulerElement_ne_zero (V : ComplexRep G) (g : G) :
    repRingCharacter ℂ G (eulerElement V) g ≠ 0 ↔ ∀ v : V, g • v = v → v = 0 :=
  character_lambda_ne_zero _ g

/-! ### The Euler maps -/

section Euler

variable (V : ComplexRep G) {Y : PointedGSpace.{v} G} (n : ℕ)

omit [Finite G] in
theorem suspension_zeroSection (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [DistribMulAction G A] (Y : PointedGSpace.{v} G) :
    (suspension A).map (zeroSection V Y) ≫ repTwist A V Y =
      zeroSection V ((suspension A).obj Y) :=
  Smash.map_ext fun a y ↦ repTwist_mk A V Y a _ y

/-- **The restriction of the Thom isomorphism along the zero section** is the multiplication by
`λ₋₁(V)`, in all degrees. -/
theorem reducedKMap_zeroSection_complexDegreeThom (hY : IsCompactT2 Y) (y) :
    reducedKMap ((suspension (TrivialRep G n)).map (zeroSection V Y))
      (complexDegreeThom V n hY y) = eulerElement V • y := by
  rw [complexDegreeThom_apply, reducedKMap_comp_apply, suspension_zeroSection]
  exact reducedKMap_zeroSection_complexThom V (hY.suspension n) y

variable {C : ObjectProperty (PointedGSpace.{v} G)} (hC : ∀ X, C X → IsCompactT2 X)
  (hS : IsSuspensionStable C)

/-- **The Euler classes of the theory `K̃_G^*`**: the multiplication by the Euler class of `V` is
the multiplication by `λ₋₁(V) ∈ R(G)`, up to the identification of the degrees `m` and `m + 0`. -/
theorem stableK_eulerMap_apply (a : repRing ℂ G × ℤ) (X : C.FullSubcategory)
    (y : reducedContinuousK ((suspension (TrivialRep G a.2.natAbs)).obj X.obj)) :
    (stableK C hC).eulerMap hS V a X y =
      (degreeShift C (congrArg Int.natAbs (add_zero a.2).symm)).app _
        (show (suspendedK C a.2.natAbs).obj (.op X) from eulerElement V • y) := by
  have h : ∀ {n n' : ℕ} (e : n = n') (z : (suspendedK C n).obj (.op (hS.obj V X))),
      (suspendedK C n').map (zeroHom hS V X).op
        ((degreeShift C e).app _ z) =
      (degreeShift C e).app _ ((suspendedK C n).map
        (zeroHom hS V X).op z) := by
    rintro n _ rfl z
    rfl
  refine (h _ _).trans (congrArg _ ?_)
  exact reducedKMap_zeroSection_complexDegreeThom V _ (hC _ X.property) y

end Euler

/-! ### Spaces with a map into `V ∖ {0}` -/

/-- **III.(3.10) for equivariant K-theory** (T. tom Dieck, *Transformation Groups*, p. 194): if
there is a `G`-map from the compact Hausdorff `G`-space `X` to `V ∖ {0}`, then `λ₋₁(V)` annihilates
`K_G(X)`. -/
theorem eulerElement_smul_eq_zero (V : ComplexRep G) {X : Type v} [TopologicalSpace X]
    [MulAction G X] [CompactSpace X] [T2Space X] [ContinuousConstSMul G X]
    (f : EquivariantMap G X V) (hf : ∀ x, f x ≠ 0) (x : ContinuousK G X) :
    eulerElement V • x = 0 := by
  have hX : IsCompactT2 (addBasepoint X : PointedGSpace.{v} G) := compactT2_addBasepoint X
  have := hX.compactSpace
  obtain ⟨y, rfl, hy⟩ := exists_extension_by_zero (isClopenDecomposition_withBasepoint G X) x
  let z : reducedContinuousK (addBasepoint X : PointedGSpace.{v} G) :=
    ⟨y, mem_reducedContinuousK.2 hy⟩
  have h : eulerElement V • z = 0 := by
    refine (reducedKMap_zeroSection_complexThom V hX z).symm.trans ?_
    rw [reducedKMap_homotopic (zeroSection_homotopic_const V f hf), reducedKMap_constHom]
    rfl
  refine (map_smul (pullContinuousKAlg (basepointIncl G X)
    (isClopenDecomposition_withBasepoint G X).left.continuous) (eulerElement V) y).symm.trans ?_
  exact (congrArg _ (congrArg Subtype.val h)).trans (map_zero (pullContinuousKAlg _ _))

/-! ### The kernel and the cokernel of a restriction -/

section Restriction

variable [TopologicalSpace G] {X : PointedGSpace.{v} G} [ContinuousSMul G X]
  (hX : IsCompactT2 X) (B : SubMulAction G X) (hB : X.pt ∈ B)
  (hcof : IsGCofibration G (B : Set X)) (V : ComplexRep G) (f : EquivariantMap G X V)
  (hf : ∀ x ∉ B, f x ≠ 0) (n : ℕ)

include hX hcof hf in
/-- **The cokernel of a restriction is annihilated by an Euler class.** Let `B` be a closed
subspace of `X`, for which the inclusion is a pointed `G`-cofibration, and `f : X → V` a `G`-map
without zeros outside of `B`. For `y ∈ K̃_G^{-n}(B)` the element `λ₋₁(V) y` is the restriction of an
element of `K̃_G^{-n}(X)`. -/
theorem exists_restriction_eq_eulerElement_smul (hBc : IsClosed (B : Set X))
    (y : reducedContinuousK ((suspension (TrivialRep G n)).obj (X.sub B hB))) :
    ∃ x, reducedKMap ((suspension (TrivialRep G n)).map (X.subIncl B hB)) x =
      eulerElement V • y := by
  have hB' := isCompactT2_sub hX B hB hBc
  obtain ⟨ψ, h1, -⟩ := X.exists_deformation_to_suspension B hB V hcof f hf
  refine ⟨reducedKMap ((suspension (TrivialRep G n)).map ψ) (complexDegreeThom V n hB' y), ?_⟩
  rw [reducedKMap_comp_apply, ← Functor.map_comp, reducedKMap_suspension_homotopic n hB' h1,
    reducedKMap_zeroSection_complexDegreeThom]

include hX hcof hf in
/-- **The kernel of a restriction is annihilated by an Euler class.** Let `B` be a closed subspace
of `X`, for which the inclusion is a pointed `G`-cofibration, and `f : X → V` a `G`-map without
zeros outside of `B`. If the restriction of `x ∈ K̃_G^{-n}(X)` to `B` is zero, then
`λ₋₁(V) x = 0`. -/
theorem eulerElement_smul_eq_zero_of_restriction (hBc : IsClosed (B : Set X))
    {x : reducedContinuousK ((suspension (TrivialRep G n)).obj X)}
    (hx : reducedKMap ((suspension (TrivialRep G n)).map (X.subIncl B hB)) x = 0) :
    eulerElement V • x = 0 := by
  have hB' := isCompactT2_sub hX B hB hBc
  obtain ⟨ψ, -, h2⟩ := X.exists_deformation_to_suspension B hB V hcof f hf
  rw [← reducedKMap_zeroSection_complexDegreeThom V n hX,
    ← reducedKMap_suspension_homotopic n hX h2, Functor.map_comp, ← reducedKMap_comp_apply,
    ← complexDegreeThom_natural V n hB' hX, hx, LinearEquiv.map_zero,
    LinearMap.map_zero]

end Restriction

/-! ### The localization theorem -/

section Localization

variable [TopologicalSpace G] [DiscreteTopology G] (S : AddSubmonoid (ComplexRepClass G))
  {X : PointedGSpace.{v} G} [ContinuousSMul G X]
  (K : RelGCWComplex G (univ : Set X) {X.pt}) {d : ℕ} (hd : K.skeletonLT d = univ)

include K hd in
omit [Finite G] [DiscreteTopology G] in
theorem isClosed_localizedSub : IsClosed (localizedSub S X : Set X) :=
  have ⟨K', _⟩ := exists_relGCWComplex_localizedSub S K hd
  K'.isClosed_base

include K hd in
/-- **The localization theorem for equivariant K-theory** (T. tom Dieck, *Transformation Groups*,
III.(3.9), p. 194), in terms of elements. Let `S` be a class of complex representations which
contains `0` and is closed under direct sums and isomorphisms, and let `X` be a pointed compact
`G`-complex of finite dimension. There is `V ∈ S` such that `λ₋₁(V)` annihilates the kernel and the
cokernel of the restriction `K̃_G^{-n}(X) → K̃_G^{-n}(X^S)`, for all `n`. -/
theorem exists_localization (hX : IsCompactT2 X) :
    ∃ V : ComplexRep G, ComplexRepClass.mk V ∈ S ∧ ∀ n : ℕ,
      (∀ x, reducedKMap ((suspension (TrivialRep G n)).map
        (X.subIncl (localizedSub S X) (pt_mem_localizedSub S X))) x = 0 →
          eulerElement V • x = 0) ∧
      ∀ y, ∃ x, reducedKMap ((suspension (TrivialRep G n)).map
        (X.subIncl (localizedSub S X) (pt_mem_localizedSub S X))) x = eulerElement V • y := by
  obtain ⟨K', hd'⟩ := exists_relGCWComplex_localizedSub S K hd
  obtain ⟨V, hV, f, hf⟩ := K'.exists_equivariantMap_zeroSet (S := S) hd' fun x hx ↦
    not_not.1 fun h ↦ hx (.inl h)
  have hf' : ∀ x ∉ localizedSub S X, f x ≠ 0 := fun x hx h ↦ hx ((hf x).1 h)
  exact ⟨V, hV, fun n ↦ ⟨fun x hx ↦ eulerElement_smul_eq_zero_of_restriction hX _ _
    K'.isGCofibration V f hf' n K'.isClosed_base hx, fun y ↦
      exists_restriction_eq_eulerElement_smul hX _ _ K'.isGCofibration V f hf' n
        K'.isClosed_base y⟩⟩

open scoped Classical in
/-- **The localization theorem for equivariant K-theory** (T. tom Dieck, *Transformation Groups*,
III.(3.9), p. 194) as an isomorphism `S⁻¹K̃_G^*(X) ≅ S⁻¹K̃_G^*(X^S)`, for pointed compact
`G`-complexes `X` of finite dimension. -/
theorem bijective_localizedRes_compactK (hX : IsCompactT2 X) :
    Function.Bijective ((compactK.{u, v} G).localizedRes isSuspensionStable_compactT2 S
      (subHom ⟨X, hX⟩ (localizedSub S X) (pt_mem_localizedSub S X)
        (isCompactT2_sub hX _ _ (isClosed_localizedSub S K hd)))) :=
  (compactK.{u, v} G).bijective_localizedRes_localizedSub isSuspensionStable_compactT2
    ⟨X, hX⟩ K hd _

end Localization

end TopComb.EquivariantStable
