module

public import TopComb.Cech.ExercisesIIITopVanishing
public import TopComb.Cech.IntegralSpheres
public import TopComb.Cech.OrientationIntegral
public import TopComb.EulerCharacteristicBundles.Compactification
public import TopComb.TransformationGroups.InvolutionCylinderCohomology

/-!
# Orientability from the absence of `2`-torsion

Bredon, *Introduction to Compact Transformation Groups*, Lemma VI.8.1 (p. 338), the last statement.

* `Cech.isOrientable_of_forall_two_smul`: a Hausdorff, second countable space `W`, locally Euclidean
  of dimension `n`, such that `Ȟⁿ(W⁺, ∞; ℤ)` has no element of order `2`, is `ℤ`-orientable. `W`
  need not be connected.
* `Cech.isOrientable_compl_of_forall_two_smul`: the same for the complement `W = X - B` of a closed
  set of a compact Hausdorff space, in terms of `Ȟⁿ(X, B; ℤ)`.
* `Cech.eq_zero_of_prime_smul_eq_zero_union`: if `Ȟ*(X, B; ℤ_p) = 0` and `Ȟᵏ(A; ℤ)` has no
  `p`-torsion, then `Ȟᵏ⁺¹(X, A ∪ B; ℤ)` has no `p`-torsion.
* `Cech.IsModCohomologySphere.eq_zero_of_prime_smul_eq_zero`: the top integral group of a mod `p`
  cohomology `k`-sphere has no `p`-torsion, for all `k ≥ 0`.
* `Cech.isOrientable_compl_union_of_sphere`: the conclusion for a compact space `X` with
  `Ȟ*(X, B; ℤ₂) = 0`, `A` a mod `2` cohomology `k`-sphere: `X - (A ∪ B)` is orientable if it is
  locally Euclidean of dimension `k + 1`.

Bredon uses the universal coefficient theorem for `k ≠ 1` and the classification of surfaces for
`k = 1`. The argument here is the same for all `k`: it uses the coefficient sequence and the
sequence of the triple `(X, A ∪ B, B)`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

universe u v

namespace TopComb.Cech

section Orientable

variable {W : Type u} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W] {n : ℕ}

/-- **Orientability from the absence of `2`-torsion** (Bredon, *Introduction to Compact
Transformation Groups*, p. 185 and p. 338): a Hausdorff, second countable space `W`, locally
Euclidean of dimension `n`, for which `Ȟⁿ(W⁺, ∞; ℤ)` has no element of order `2`, is
`ℤ`-orientable. -/
theorem isOrientable_of_forall_two_smul (hW : IsLocallyEuclidean n W)
    (h : ∀ c : cohomology PUnit.{1} (OnePoint W) {OnePoint.infty} intCoeff.{u} n,
      2 • c = 0 → c = 0) : IsOrientable ℤ n W := by
  have := hW.locallyConnectedSpace
  have := hW.locallyCompactSpace
  refine isOrientable_iff_connectedComponent.2 fun x => by_contra fun hx => ?_
  have hC : IsOpen (connectedComponent x) := isOpen_connectedComponent
  have : PreconnectedSpace (connectedComponent x) :=
    Subtype.preconnectedSpace isPreconnected_connectedComponent
  have hCn := hW.subtype hC
  obtain ⟨P, hP, -⟩ := hCn ⟨x, mem_connectedComponent⟩
  obtain ⟨c, hc0, hc⟩ := exists_two_torsion_of_not_isOrientable hC.isOpenEmbedding_subtypeVal hCn hx
    hP ((isOrientable_zmod_two hW).injective_toInftyMap hW
      (hP.image_of_isOpenEmbedding hC.isOpenEmbedding_subtypeVal))
  exact hc0 (h c hc)

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] {B : Set X}

/-- **The one-point compactification of a complement**: for a closed set `B` of a compact Hausdorff
space `X`, `Ȟⁱ((X - B)⁺, ∞; M) ≅ Ȟⁱ(X, B; M)`, along the collapse `X → (X - B)⁺`. -/
def complOnePointEquiv {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (i : ℕ)
    (hB : IsClosed B) : cohomology PUnit.{1} (OnePoint ↥Bᶜ) {OnePoint.infty} M i ≃ₗ[R]
      cohomology PUnit.{1} X B M i :=
  have : LocallyCompactSpace ↥Bᶜ := hB.isOpen_compl.locallyCompactSpace
  (relHomeomorphEquiv M i (continuous_collapseToOnePoint hB) isClosed_singleton
    (collapseToOnePoint_isRelHomeomorph B).1 (collapseToOnePoint_isRelHomeomorph B).2).trans
    (cohomologyIsoOfHomeomorph .rel M i (Homeomorph.refl X)
      (B := collapseToOnePoint B ⁻¹' {OnePoint.infty})
      (collapseToOnePoint_preimage_infty B)).toLinearEquiv

/-- **Orientability of a complement**: let `B` be a closed set of a compact Hausdorff, second
countable space `X` whose complement is locally Euclidean of dimension `n`. If
`Ȟⁿ(X, B; ℤ)` has no element of order `2`, then `X - B` is `ℤ`-orientable. -/
theorem isOrientable_compl_of_forall_two_smul [SecondCountableTopology X] (hB : IsClosed B)
    (hBn : IsLocallyEuclidean n ↥Bᶜ)
    (h : ∀ c : cohomology PUnit.{1} X B intCoeff.{u} n, 2 • c = 0 → c = 0) :
    IsOrientable ℤ n ↥Bᶜ :=
  isOrientable_of_forall_two_smul hBn fun c hc => by
    have h1 := h (complOnePointEquiv intCoeff.{u} n hB c) (by rw [← map_nsmul, hc, map_zero])
    exact (LinearEquiv.map_eq_zero_iff _).1 h1

end Orientable

section Torsion

variable {p : ℕ} [Fact p.Prime] {X : Type u} [TopologicalSpace X] {A B : Set X}

/-- **No `p`-torsion in the top group of a mod `p` cohomology sphere**: if `X` is a mod `p`
cohomology `k`-sphere, `k ≥ 0`, then multiplication by `p` is injective on `Ȟᵏ(X; ℤ)`. -/
theorem IsModCohomologySphere.eq_zero_of_prime_smul_eq_zero [Nonempty X] {k : ℕ}
    (h : IsModCohomologySphere p X k) (x : cohomology PUnit.{1} X ∅ intCoeff.{u} k)
    (hx : p • x = 0) : x = 0 := by
  rcases eq_or_ne k 1 with rfl | hk
  · exact eq_zero_of_prime_smul_eq_zero_one p h x hx
  · refine eq_zero_of_prime_smul_eq_zero_of_subsingleton p k (fun j hj => ?_) x hx
    refine rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp ((h j).trans ?_))
    simp [show j ≠ 0 by omega, show j ≠ k by omega]

/-- **`p`-torsion relative to two disjoint closed sets**: let `Ȟ*(X, B; ℤ_p) = 0`. If `Ȟᵏ(A; ℤ)`
has no `p`-torsion, then `Ȟᵏ⁺¹(X, A ∪ B; ℤ)` has no `p`-torsion. In the exact sequence
`Ȟᵏ(X, B) → Ȟᵏ(A) → Ȟᵏ⁺¹(X, A ∪ B) → Ȟᵏ⁺¹(X, B)` multiplication by `p` is bijective on the outer
groups. -/
theorem eq_zero_of_prime_smul_eq_zero_union [T2Space X] [ParacompactSpace X] (hA : IsClosed A)
    (hB : IsClosed B) (hAB : Disjoint A B)
    (h : ∀ i, Subsingleton (cohomology PUnit.{1} X B (Smith.fieldCoeff.{0, u} (ZMod p)) i)) {k : ℕ}
    (hk : ∀ x : cohomology PUnit.{1} A ∅ intCoeff.{u} k, p • x = 0 → x = 0)
    (x : cohomology PUnit.{1} X (A ∪ B) intCoeff.{u} (k + 1)) (hx : p • x = 0) : x = 0 := by
  have hD : (Subtype.val : A → X) ⁻¹' B = ∅ := Subtype.preimage_coe_eq_empty.2 hAB.inter_eq
  have hu := union_range_subtypeVal A B
  have e₂ := exact_closedUnion₂ hA.isClosedEmbedding_subtypeVal hB hu hD intCoeff.{u} k
  have e₃ := exact_closedUnion₃ hA.isClosedEmbedding_subtypeVal hB hu hD intCoeff.{u} k
  obtain ⟨a, rfl⟩ := (e₃ x).1 (eq_zero_of_prime_smul_eq_zero_of_subsingleton p (k + 1)
    (fun j _ => h j) _ (by rw [← map_nsmul, hx, map_zero]))
  obtain ⟨w, hw⟩ := (e₂ (p • a)).1 (by rw [map_nsmul, hx])
  obtain ⟨w', rfl⟩ := exists_prime_smul_eq_of_subsingleton p k (h k) w
  refine (e₂ a).2 ⟨w', ?_⟩
  rw [← sub_eq_zero]
  exact hk _ (by rw [smul_sub, ← map_nsmul, hw, sub_self])

/-- **Orientability of a space that looks like a cylinder over a sphere** (Bredon, *Introduction to
Compact Transformation Groups*, Lemma VI.8.1 (p. 338), the last statement). Let `X` be a compact
Hausdorff, second countable space, `A`, `B` disjoint closed sets with `Ȟ*(X, B; ℤ₂) = 0`, `A` a
mod `2` cohomology `k`-sphere, `k ≥ 0`. If `X - (A ∪ B)` is locally Euclidean of dimension `k + 1`,
it is `ℤ`-orientable. -/
theorem isOrientable_compl_union_of_sphere [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (h : ∀ i, Subsingleton (cohomology PUnit.{1} X B (Smith.fieldCoeff.{0, u} (ZMod 2)) i)) {k : ℕ}
    (hS : IsModCohomologySphere 2 A k) (hne : A.Nonempty)
    (hk : IsLocallyEuclidean (k + 1) ↥(A ∪ B)ᶜ) : IsOrientable ℤ (k + 1) ↥(A ∪ B)ᶜ := by
  have := hne.to_subtype
  exact isOrientable_compl_of_forall_two_smul (hA.union hB) hk
    (eq_zero_of_prime_smul_eq_zero_union hA hB hAB h fun x hx =>
      hS.eq_zero_of_prime_smul_eq_zero x hx)

end Torsion

end TopComb.Cech
