module

public import TopComb.ConfigurationBundle.EquivariantStiefel
public import TopComb.WreathSquare.EpicycleEmbedding
public import TopComb.WreathSquare.KeyLemmaConverse
public import TopComb.WreathSquare.TowerAssociatedBundles

/-!
# Complements to Sections 2, 5 and 6

* Propositions 2.4 and 2.5: the Ptolemaic epicycles embedding `ecy_{d,2^m}`, for finite `d` and for
  `d = ∞`.
* Lemma 5.3: equivariant maps `F(X,k) → V_k(ℝ^N)` and inverse bundles of `ξ_{X,k}`; Lemma 5.25: the
  complex inverse bundles that are given by complex `k`-regular and complex `l`-skew maps.
* Lemmas 6.1, 6.2 and 6.3: the decomposition of the representation `L_m` of `𝒮_{2^m}`, of the
  bundles `λ_{d,m}`, and the classes of the highest degree.
* Remark 6.7: the equivalence in the Key Lemma.

For finite `d` the space `Pe(ℝ^d,2^m)` is `WreathTower.SphereProduct (d - 1) m`; the theorems use
`k = d - 1`. The representation `M_m[j]` is `WreathTower.pieceRep m (m - j)`; the theorems use the
index `i = m - j`, so that `2^i` is the dimension.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Height TopComb.WreathTower TopComb.InverseBundle TopComb.ProjectionBundle
open TopComb.RegularMaps
open Module Topology

namespace ConfigurationSpacesModTwo

/-! ### Section 2 -/

/-- **Definition 2.1**, the points of `ecy_{d,2^m}`, `d = k + 1`, for finite `d`: the points of
`ecy(y₁, y₂, x)` are `x + ε ecyᵢ(y₁)` in the first block and `-x + ε ecyᵢ(y₂)` in the second block,
and `ecy_{d,1}` is the origin. -/
theorem definition_2_1_sphereEpicycles (ε : ℝ) {k m : ℕ} (y₁ y₂ : SphereProduct k m)
    (x : Examples.Sphere k) (i : Fin (2 ^ m)) :
    sphereEpicyclePoint ε k (m + 1) (join y₁ y₂ x) (blocks m (.inl i)) =
        sphereVec k x + ε • sphereEpicyclePoint ε k m y₁ i ∧
      sphereEpicyclePoint ε k (m + 1) (join y₁ y₂ x) (blocks m (.inr i)) =
        -sphereVec k x + ε • sphereEpicyclePoint ε k m y₂ i :=
  ⟨sphereEpicyclePoint_inl y₁ y₂ x i, sphereEpicyclePoint_inr y₁ y₂ x i⟩

/-- **Definition 2.1**: the map `ecy_{d,2^m} : Pe(ℝ^d,2^m) → F(ℝ^d,2^m)`, `d = k + 1`, is
equivariant along `ι_m : 𝒮_{2^m} → 𝔖_{2^m}`. -/
theorem definition_2_1_equivariant_finite {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 3) (k m : ℕ)
    (g : IteratedWreath m) (y : SphereProduct k m) :
    sphereEpicycles k h0 h1 m (g • y) = sylowHom m g • sphereEpicycles k h0 h1 m y :=
  sphereEpicycles_smul h0 h1 g y

/-- **Proposition 2.4** for finite `d = k + 1`: the image of `ecy_{d,2^m}` is contained in
`W_{2^m}^{⊕d}`. -/
theorem proposition_2_4 {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 3) (k m : ℕ) (y : SphereProduct k m) :
    ∑ i, (sphereEpicycles k h0 h1 m y).point i = 0 := sum_sphereEpicyclePoint ε k m y

/-- **Proposition 2.4** for `d = ∞`. -/
theorem proposition_2_4_infinite {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ)
    (y : InfiniteSphereProduct m) : ∑ i, (epicycles h0 h1 m y).point i = 0 :=
  sum_epicyclePoint ε m y

/-- **Proposition 2.5** for finite `d = k + 1`: the map `ecy_{d,2^m} : Pe(ℝ^d,2^m) → F(ℝ^d,2^m)` is
an embedding for `0 < ε < 1/3`. -/
theorem proposition_2_5 {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 3) (k m : ℕ) :
    IsEmbedding (sphereEpicycles k h0 h1 m) := isEmbedding_sphereEpicycles k h0 h1 m

/-- **Proposition 2.5** for `d = ∞`. -/
theorem proposition_2_5_infinite {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ) :
    IsEmbedding (epicycles h0 h1 m) := isEmbedding_epicycles h0 h1 m

/-! ### Section 5 -/

/-- **Lemma 5.3.** There is an `𝔖_k`-equivariant map `F(X,k) → V_k(ℝ^N)` to the space of the
linearly independent `k`-tuples if and only if the bundle `ξ_{X,k}` has an inverse of rank `N - k`.
Here `X` is any topological space. -/
theorem lemma_5_3 (X : Type*) [TopologicalSpace X] (k N : ℕ) :
    (∃ f : C(OrderedConfiguration X k,
        {v : Fin k → EuclideanSpace ℝ (Fin N) // LinearIndependent ℝ v}),
      ∀ (σ : Equiv.Perm (Fin k)) x i, (f (σ • x)).1 i = (f x).1 (σ.symm i)) ↔
    HasInverse (OrderedConfiguration X k) (EuclideanSpace ℝ (Fin N)) (coordinateRep ℝ k)
      (N - k) := exists_equivariant_linearIndependent_iff X k N

/-- **Lemma 5.25 (1).** If there is a complex `k`-regular map `X → ℂ^N`, then the complex bundle
`ξ_{X,k} ⊗ ℂ` has a complex inverse of rank `N - k`. In the text `X = ℝ^d`. -/
theorem lemma_5_25_1 {X : Type*} [TopologicalSpace X] {k N : ℕ}
    {f : X → EuclideanSpace ℂ (Fin N)} (hf : IsComplexRegular k f) :
    HasInverse (OrderedConfiguration X k) (EuclideanSpace ℂ (Fin N)) (coordinateRep ℂ k)
      (N - k) := hasInverse_of_isComplexRegular hf

/-- **Lemma 5.25 (2).** If there is a complex `l`-skew embedding `ℂ^d → ℂ^N`, then the sum of
`d + 1` copies of the complex bundle `ξ_{ℂ^d,l} ⊗ ℂ` has a complex inverse of rank
`N - (d + 1) l + 1`. -/
theorem lemma_5_25_2 {l d N : ℕ} (hl : 1 ≤ l)
    {f : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin N)} (hf : IsComplexSkewEmbedding l f) :
    HasInverse (OrderedConfiguration (EuclideanSpace ℂ (Fin d)) l)
      (EuclideanSpace ℂ (Fin (N + 1))) (coordinateRepCopies ℂ (d + 1) l)
      (N + 1 - (d + 1) * l) :=
  hasInverse_of_isComplexSkew finrank_euclideanSpace_fin finrank_euclideanSpace_fin
    (hf.isComplexSkew hl)

/-! ### Section 6 -/

/-- The representation `M_m[m]` of Section 6.1.1: the pairs `(h₁, h₂)` act trivially and the
generator `ω` of `ℤ/2` acts by `-1`. -/
theorem section_6_1_top {m : ℕ} (h₁ h₂ : IteratedWreath m) (v : EuclideanSpace ℝ (Fin (2 ^ 0))) :
    pieceRep (m + 1) 0 (pair h₁ h₂) v = v ∧ pieceRep (m + 1) 0 (swap m) v = -v :=
  ⟨pieceRep_pair_zero h₁ h₂ v, pieceRep_swap_zero v⟩

/-- The representation `M_{m+1}[j] = M_m[j] ⊕ M_m[j]`, `1 ≤ j ≤ m`, of Section 6.1.1, with
`i = m - j`. -/
theorem section_6_1_step {m i : ℕ} (h₁ h₂ : IteratedWreath m)
    (v₁ v₂ : EuclideanSpace ℝ (Fin (2 ^ i))) :
    pieceRep (m + 1) (i + 1) (pair h₁ h₂) (blockGlue v₁ v₂) =
        blockGlue (pieceRep m i h₁ v₁) (pieceRep m i h₂ v₂) ∧
      pieceRep (m + 1) (i + 1) (swap m * pair h₁ h₂) (blockGlue v₁ v₂) =
        blockGlue (pieceRep m i h₂ v₂) (pieceRep m i h₁ v₁) := by
  rw [pieceRep_pair, pieceRep_swap_mul_pair, blockFst_glue, blockSnd_glue]
  exact ⟨rfl, rfl⟩

/-- **Lemma 6.1.** There is an isomorphism `L_m ≅ M_m[1] ⊕ ⋯ ⊕ M_m[m]` of real representations of
`𝒮_{2^m}`. -/
theorem lemma_6_1 (m : ℕ) : ∃ e : sumZeroSpace m ≃ₗ[ℝ] PieceSum m,
    ∀ g v, e (sumZeroRep m g v) = pieceSumRep m g (e v) := ⟨sumZeroEquiv m, sumZeroEquiv_smul⟩

/-- **Lemma 6.2** for finite `d = k + 1`: an isomorphism `λ_{d,m} ≅ μ_{d,m}[1] ⊕ ⋯ ⊕ μ_{d,m}[m]`,
that is, a homeomorphism of the total spaces `Pe(ℝ^d,2^m) ×_{𝒮} L_m` and
`Pe(ℝ^d,2^m) ×_{𝒮} (M_m[1] ⊕ ⋯ ⊕ M_m[m])` over the base that is a linear isomorphism on every
fibre. -/
theorem lemma_6_2 (k m : ℕ) : ∃ (e : sumZeroSpace m ≃ₗ[ℝ] PieceSum m)
    (Φ : AssociatedSpace (SphereProduct k m) (sumZeroRep m) ≃ₜ
      AssociatedSpace (SphereProduct k m) (pieceSumRep m)),
    ∀ p v, Φ (associatedMk _ (p, v)) = associatedMk _ (p, e v) :=
  ⟨sumZeroEquiv m, sumZeroHomeomorph k m, sumZeroHomeomorph_mk⟩

/-- **Lemma 6.2** for `d = ∞`. -/
theorem lemma_6_2_infinite (m : ℕ) : ∃ (e : sumZeroSpace m ≃ₗ[ℝ] PieceSum m)
    (Φ : AssociatedSpace (InfiniteSphereProduct m) (sumZeroRep m) ≃ₜ
      AssociatedSpace (InfiniteSphereProduct m) (pieceSumRep m)),
    ∀ p v, Φ (associatedMk _ (p, v)) = associatedMk _ (p, e v) :=
  ⟨sumZeroEquiv m, infiniteSumZeroHomeomorph m, infiniteSumZeroHomeomorph_mk⟩

/-- Formula (94) for finite `d = k + 1`: the bundle `μ_{d,m}[m - i]`, `i < m`, is the bundle
`lineBundle k m i`, which is defined by recursion as a wreath square. -/
theorem formula_94 (k : ℕ) {m i : ℕ} (hi : i < m) :
    ∃ Φ : AssociatedSpace (SphereProduct k m) (pieceRep m i) ≃ₜ (lineBundle k m i).TotalSpace,
      ∀ p v, (Φ (associatedMk _ (p, v))).1 = (orbitProj k m p, (pieceFrame k hi).op p v) :=
  ⟨pieceHomeomorph k hi, fun _ _ ↦ rfl⟩

/-- The bundle `bundle k m` of rank `2^m` over `Pe(ℝ^d,2^m)/𝒮_{2^m}`, `d = k + 1`, is the sum of a
trivial line bundle and `λ_{d,m}`: its total space is `Pe(ℝ^d,2^m) ×_{𝒮} (ℝ ⊕ L_m)`, by a
homeomorphism over the base that is a linear isomorphism on every fibre. -/
theorem bundle_eq_trivial_sum (k m : ℕ) :
    ∃ Φ : AssociatedSpace (SphereProduct k m) (trivialSumRep m) ≃ₜ (bundle k m).TotalSpace,
      ∀ p z, (Φ (associatedMk _ (p, z))).1 =
        (orbitProj k m p, (permutationFrame k m).op p (trivialSumEquiv m z)) :=
  ⟨bundleHomeomorph k m, bundleHomeomorph_mk⟩

/-- **Lemma 6.3**, the first equation, for finite `d = k + 1`: `w_{2^m-1}(λ_{d,m}) = D_{m,0}`, where
`D_{m,0} = V_{m,1} ⋯ V_{m,m}`. Here `bundle k m` is the sum of `λ_{d,m}` and a trivial line bundle
(`bundle_eq_trivial_sum`), with the same Stiefel–Whitney classes. -/
theorem lemma_6_3_D (k m : ℕ) :
    cls (2 ^ m - 1) ((hasRank_bundle k m).sw (2 ^ m - 1)) = ∏ r, gen k m r :=
  cls_sw_bundle_pred k m

/-- **Lemma 6.3**, the second equation, for finite `d = k + 1`: `w_{2^{m-j}}(μ_{d,m}[j])` is the
class `V_{m,m-j+1}` of degree `2^{m-j}`, for `1 ≤ j ≤ m`; here `i = m - j`, and
`gen k m i = V_{m,i+1}`. In the text the class is denoted by `V_{m,m-j}`; by formulas
(39) and (40) the class `V_{m,r}` has the degree `2^{r-1}`. -/
theorem lemma_6_3_V (k : ℕ) {m : ℕ} (i : Fin m) :
    cls (2 ^ (i : ℕ)) ((hasRank_lineBundle k i.2).sw (2 ^ (i : ℕ))) = gen k m i :=
  cls_sw_lineBundle_top k i

/-- **Lemma 6.3**, the first equation, for `d = ∞`: the class of degree `2^m - 1` of the bundle over
`Pe(ℝ^∞,2^m)/𝒮_{2^m}` with the fibre `ℝ^{2^m} = ℝ ⊕ L_m`, on which `𝒮_{2^m}` acts by permutation of
the coordinates, is `D_{m,0} = V_{m,1} ⋯ V_{m,m}`. -/
theorem lemma_6_3_D_infinite (m : ℕ) :
    cls (2 ^ m - 1) (RepresentationBundle.sw ((permRep (Fin (2 ^ m))).comp (sylowHom m))
      (isQuotientCoveringMap_infiniteOrbitProj m) (2 ^ m - 1)) = ∏ r, infiniteGen m r :=
  cls_sw_permRep_infinite m

/-- **Lemma 6.3**, the second equation, for `d = ∞`: `w_{2^{m-j}}(μ_{∞,m}[j])` is the class
`V_{m,m-j+1}`, for `1 ≤ j ≤ m`; here `i = m - j`, and `infiniteGen m i = V_{m,i+1}`. -/
theorem lemma_6_3_V_infinite {m : ℕ} (i : Fin m) :
    cls (2 ^ (i : ℕ)) (RepresentationBundle.sw (pieceIsometries m i)
      (isQuotientCoveringMap_infiniteOrbitProj m) (2 ^ (i : ℕ))) = infiniteGen m i :=
  cls_sw_pieceIsometries i

/-- **Remark 6.7**: the condition in the Key Lemma 6.6 is necessary and sufficient. The class
`w(ξ^{⊕N}) ∏ⱼ w(μ_{d,m}[j])^{rⱼ}` of `Pe(ℝ^d,2^m)/𝒮_{2^m}`, `d = k + 1`, has a nonzero component in
the highest degree `(d - 1)(2^m - 1)` if and only if the binomial coefficients
`(2^i N + ∑_{j ≤ i} 2^{i-j} rⱼ + r_{i+1} - (d - 1)(2^i - 1) choose d - 1)` are odd for **all**
`0 ≤ i < m`. In the text `N = -ℓ`, and the coefficient is displayed for `i = m - 1`, the last step
of the induction. -/
theorem remark_6_7 (k : ℕ) (N : ℤ) (r : ℕ → ℕ) (m : ℕ) :
    (bundlePow k m N * lineProduct k m r) (topDegree k m) ≠ 0 ↔
      ∀ i < m, Odd (Ring.choose (N * 2 ^ i + ∑ j ∈ Finset.Icc 1 i, (r j : ℤ) * 2 ^ (i - j) +
        r (i + 1) - topDegree k i) k) :=
  bundlePow_mul_lineProduct_apply_ne_zero_iff k N r m

end ConfigurationSpacesModTwo
