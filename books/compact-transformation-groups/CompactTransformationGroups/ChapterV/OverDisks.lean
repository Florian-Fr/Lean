module

public import TopComb.TransformationGroups.OverHigherDisksFramePaths
public import TopComb.TransformationGroups.OverHigherDisksNormalizer
public import TopComb.TransformationGroups.OverHigherDisksTrivial
public import TopComb.TransformationGroups.OverHigherDisksTwisted

/-!
# `G`-spaces over higher disks: Exercises V.8 and V.9

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Exercises V.8 and V.9 (p. 295).

Encodings for Exercise V.8, with `n = r + 1 ≥ 2`.
* `O(n + 1)` is `Matrix.orthogonalGroup (Fin (r + 2)) ℝ`, and `K = O(n - 1)`, `H = O(n - 2)` are
  `TopComb.orthogonalStabilizer (r + 2) 2`, `TopComb.orthogonalStabilizer (r + 2) 3`, the subgroups
  fixing the first two, respectively the first three basis vectors (all, for `n = 2`).
* An `O(n + 1)`-space over `D^{k+1}` with orbit type `G/K` over `S^k` and `G/H` over
  `int D^{k+1}` is a Hausdorff `O(n + 1)`-space with a
  `TopComb.SpaceOver (TopComb.diskStructure k 2 (r + 2))`, a homeomorphism of its orbit space to
  `D^{k+1}` under which the orbit types correspond.
  `TopComb.OrthogonalDiskClasses k 2 (r + 2)` is the set of their equivalence classes over
  `D^{k+1}`.
* The space `X_φ` of a map `φ : S^k → S²` is
  `TopComb.DefectSpace (r + 2) (TopComb.sphereConeMap φ)`, the pairs `(x, M)` of a point
  `x ∈ D^{k+1}` and an `(n + 1) × 3` matrix `M` with `MᵀM = 1 - v vᵀ`, `v = |x| φ(x/|x|)`; its class
  is `TopComb.coneClass φ`.
* `π_k(S²)` is Mathlib's `HomotopyGroup (Fin k)`, `ℤ₊ = {0, 1, 2, …}` is `ℕ`, and
  `TopComb.absDegree φ` is `|deg φ|`.
* `O(n + 1) ⊆ O(n + 2)` and `O(n - 1) ⊆ O(n + 2)` are the subgroups of the matrices `1 ⊕ B` fixing
  the first one, respectively the first three basis vectors, `1 ⊕ B` acting as `B`
  (`TopComb.orthogonalSubgroupAction`); `G ×_K A` is `TopComb.TwistedProduct K A`; and
  `S^{n+k-1} ⊆ ℝ^{n-1} × ℝ^{k+1}` is `TopComb.BlockSphere r (k + 1)`, on which `B ∈ O(n - 1)` acts
  by `(v, y) ↦ (B v, y)`.

Encodings for Exercise V.9, `n ≥ 2`.
* `U(n)` is `Matrix.unitaryGroup (Fin n) ℂ`. The sphere `S^{4n-1} ⊆ ℂⁿ × ℂⁿ` is
  `TopComb.DiagonalSphere n`, the `n × 2` matrices with columns `z`, `w`, `|z|² + |w|² = 1`, and
  `U(n)` acts by left multiplication. Its orbit map to `D³` is
  `(z, w) ↦ (2 Re ⟨z, w⟩, -2 Im ⟨z, w⟩, |z|² - |w|²)`, `⟨z, w⟩ = ∑ z̄ᵢ wᵢ`, which makes it a
  `U(n)`-space over `D³` (`TopComb.diagonalSpaceOver`) for the orbit structure
  `TopComb.diagonalStructure`.
* `U(n-1)`, `U(n-2) ⊆ U(n)` are `TopComb.lineStabilizer n`, `TopComb.pairStabilizer n`, the
  subgroups fixing `e₀`, respectively `e₀` and `e₁`.
* The equivariant homotopy classes over `D³` of self-equivalences are
  `TopComb.SpaceOver.SelfEquivalenceClasses`, as for Theorem V.7.1.
* `π₃(U(2))` is Mathlib's `HomotopyGroup (Fin 3)`, and `[D³, S²; U(2), U(1) × U(1)]` is
  `TopComb.PairClasses`, `S² = TopComb.ballBoundary`, with `U(1) × U(1) = TopComb.diagonalTorus` the
  diagonal matrices.
* The collar of `S²` in `D³` is `(b, t) ↦ (1 - t/3) b` (`TopComb.ballCollar 2`); the data of
  Corollary V.7.3 are as in `corollary_V_7_3`.

* Exercise V.8: `exercise_V_8`.
* Exercise V.9: `exercise_V_9_diagonal` (the diagonal action), `exercise_V_9_trivial_invariant` (the
  `U(n)`-spaces over `D³` with the same orbit types and trivial invariant `[τ]*`),
  `exercise_V_9_trivial_invariant_exists` (such a space, for every `n ≥ 2`).
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Metric TopComb
open scoped TopComb.SecondClassification

namespace CompactTransformationGroups

/-- **Exercise V.8** (p. 295). Let `G = O(n + 1)`, `K = O(n - 1)` and `H = O(n - 2)`, `n ≥ 2`; here
`n = r + 1`. Consider the `G`-spaces over `D^{k+1}` with orbit type `G/K` over `S^k` and `G/H` over
`int D^{k+1}`.

For `k ≥ 3` they are classified, up to equivalence over `D^{k+1}`, by the elements of `π_k(S²)`,
the class of a map `φ : S^k → S²` corresponding to `X_φ`; for `k = 2` they are classified by `ℤ₊`,
`X_φ` corresponding to `|deg φ|`.

If `X` is any such `G`-space, `k ≥ 2`, then the `O(n + 2)`-space `O(n + 2) ×_{O(n + 1)} X` is
equivalent to `O(n + 2) ×_{O(n - 1)} S^{n + k - 1}`, where `O(n - 1)` acts on
`S^{n + k - 1} ⊆ ℝ^{n + k} = ℝ^{n - 1} × ℝ^{k + 1}` by the standard representation plus the trivial
representation: there is an equivariant homeomorphism over `D^{k+1}`, `[g, x]` going to a class
`[g', (v, y)]` with `y` the point of `D^{k+1}` under `x`. -/
theorem exercise_V_8 (r : ℕ) (hr : 1 ≤ r) :
    (∀ (k : ℕ) (hk : 3 ≤ k) (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ∃ Φ : HomotopyGroup (Fin k) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x ≃
          OrthogonalDiskClasses k 2 (r + 2),
        ∀ (a) (φ : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
            sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
          haveI : NeZero k := ⟨by omega⟩
          sphereClass x a = Quotient.mk _ φ → Φ a = coneClass (m := 2) (by omega) φ) ∧
    (∃ Φ : OrthogonalDiskClasses 2 2 (r + 2) ≃ ℕ,
      ∀ φ, Φ (coneClass (m := 2) (by omega) φ) = absDegree φ) ∧
    ∀ (k : ℕ), 2 ≤ k → ∀ (X : Type*) [TopologicalSpace X] [T2Space X]
      [MulAction (orthogonalGroup (Fin (r + 2)) ℝ) X]
      [ContinuousSMul (orthogonalGroup (Fin (r + 2)) ℝ) X]
      (s : SpaceOver (diskStructure k 2 (r + 2)) X),
      letI := orthogonalSubgroupAction (N := r + 2) (N' := r + 3) (l := 1) rfl X
      letI := orthogonalSubgroupAction (N := r) (N' := r + 3) (l := 3) rfl (BlockSphere r (k + 1))
      ∃ e : TwistedProduct (orthogonalStabilizer (r + 3) 1) X ≃ₜ
          TwistedProduct (orthogonalStabilizer (r + 3) 3) (BlockSphere r (k + 1)),
        (∀ (g : orthogonalGroup (Fin (r + 3)) ℝ) z, e (g • z) = g • e z) ∧
          ∀ g x g' p, e (TwistedProduct.mk g x) = TwistedProduct.mk g' p →
            p.1.2 = (s.proj x).1 := by
  refine ⟨fun k hk x => ⟨homotopyGroupEquivOrthogonalDiskClasses hk (by omega) x, fun a φ h => ?_⟩,
    ⟨orthogonalDiskClassesEquivNat (by omega), orthogonalDiskClassesEquivNat_coneClass _⟩,
    fun k hk X _ _ _ _ s => exists_twistedProduct_homeomorph_sphere hk hr s⟩
  rw [homotopyGroupEquivOrthogonalDiskClasses_apply, h, mapClassesToOrthogonalDisk_mk]

/-- **Exercise V.9** (p. 295), the diagonal action. For `n ≥ 2` consider the diagonal action of
`U(n)` on `S^{4n-1} ⊆ ℂⁿ × ℂⁿ`, which has `D³` as orbit space, with orbit type `U(n)/U(n-1)` over
`S²` and `U(n)/U(n-2)` over the interior.

`π₃(U(2)) ≅ ℤ`, and `π₃(U(2))` is in one-one correspondence with the set
`[D³, S²; U(2), U(1) × U(1)]` which Corollary V.7.3 attaches to these orbit types when the invariant
`[τ]*` is trivial (`exercise_V_9_trivial_invariant`). For the diagonal action itself, the
equivariant homotopy classes over `D³` of self-equivalences form a single class: every
self-equivalence over `D³` is homotopic to the identity through self-equivalences over `D³`. -/
theorem exercise_V_9_diagonal {n : ℕ} (hn : 2 ≤ n) :
    ((∀ x, ‖x.1‖ = 1 → diagonalStructure hn x = OrbitType.mk (lineStabilizer n)) ∧
      ∀ x, ‖x.1‖ < 1 → diagonalStructure hn x = OrbitType.mk (pairStabilizer n)) ∧
    Nonempty (HomotopyGroup (Fin 3) (unitaryGroup (Fin 2) ℂ) 1 ≃* Multiplicative ℤ) ∧
    Nonempty (HomotopyGroup (Fin 3) (unitaryGroup (Fin 2) ℂ) 1 ≃
      PairClasses (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (unitaryGroup (Fin 2) ℂ)
        ballBoundary (diagonalTorus : Set (unitaryGroup (Fin 2) ℂ))) ∧
    ∀ f : C(DiagonalSphere n, DiagonalSphere n), (diagonalSpaceOver hn).IsSelfEquivalence f →
      ContinuousMap.HomotopicWith f (ContinuousMap.id _)
        (diagonalSpaceOver hn).IsSelfEquivalence :=
  ⟨⟨fun _ => diagonalStructure_of_norm_eq_one hn, fun _ => diagonalStructure_of_norm_lt hn⟩,
    ⟨homotopyGroupUnitaryTwoEquiv.symm⟩, ⟨pairClassesUnitaryEquiv⟩,
    fun _ => homotopicWith_id_diagonal hn⟩

attribute [local instance] balancedProductSMulLeft

/-- **Exercise V.9** (p. 295), trivial invariant. Let `n ≥ 2` and let `Y(ρ, (Q, f))` be a
`U(n)`-space over `D³` with orbit type `U(n)/U(n-1)` over `S²` and `U(n)/U(n-2)` over the
interior, as in Corollary V.7.3: `ρ` is trivial, `e : N × X₁ ≅ P`, and `[τ]*` is trivial,
`e(1, b) ∈ f(Q)` for all `b ∈ B₁`. Then the equivariant homotopy classes over `D³` of
self-equivalences of `Y(ρ, (Q, f))` are in one-one correspondence with `π₃(U(2)) ≅ ℤ`. -/
theorem exercise_V_9_trivial_invariant {n : ℕ} (hn : 2 ≤ n)
    {P : Type*} [TopologicalSpace P] [T2Space P]
    [MulAction (NormalizerQuotient (pairStabilizer n)) P] {pP : P → (ballCollar 2).regular}
    (hP : HasEquivariantCharts (NormalizerQuotient (pairStabilizer n)) pP)
    {Q : Type*} [TopologicalSpace Q] [T2Space Q]
    [MulAction (normalizerInfQuotient (pairStabilizer_le (n := n))) Q]
    {pQ : Q → sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1}
    {f : Q → regularTop (ballCollar 2) hP}
    (hf : IsReduction (normalizerInfQuotient (pairStabilizer_le (n := n))) pQ
      (regularTopProj (ballCollar 2) hP) f)
    {τ : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → OrbitType (unitaryGroup (Fin n) ℂ)}
    (hτH : ∀ x, (∀ b, x ≠ (ballCollar 2).onI (b, 0)) → τ x = OrbitType.mk (pairStabilizer n))
    (hτK : ∀ b, τ ((ballCollar 2).onI (b, 0)) = OrbitType.mk (lineStabilizer n))
    (e : NormalizerQuotient (pairStabilizer n) × (ballCollar 2).regular ≃ₜ P)
    (he : ∀ a a' x, e (a * a', x) = a • e (a', x)) (hep : ∀ a x, pP (e (a, x)) = x)
    (hef : ∀ b, e (1, (ballCollar 2).top b) ∈ range fun q => (f q : P)) :
    Nonempty (SpaceOver.SelfEquivalenceClasses (secondClassSpaceOver pairStabilizer_le
        (ballCollar 2) hP hf (isFiniteDimRealLieGroup_unitaryGroup_fin n) isClosed_pairStabilizer
        isClosed_lineStabilizer hτK hτH) ≃
      HomotopyGroup (Fin 3) (unitaryGroup (Fin 2) ℂ) 1) :=
  (nonempty_homotopyGroup_equiv_selfEquivalenceClasses hP hf hτH hτK hn e he hep hef).map
    Equiv.symm

/-- **Exercise V.9** (p. 295), existence of a space with trivial invariant. For every `n ≥ 2` there
are data as in Corollary V.7.3 for `U(n) ⊇ U(n-1) ⊇ U(n-2)` over `D³` with trivial `ρ` and trivial
`[τ]*`: the bundles `P = N × X₁` and `Q = S × S²`, `N = N(U(n-2))/U(n-2)`, the inclusion
`f : Q → P|B₁` and the identity `e : N × X₁ ≅ P`. The space `Y(ρ, (Q, f))` is a Hausdorff
`U(n)`-space over `D³` with orbit type `U(n)/U(n-1)` over `S²` and `U(n)/U(n-2)` over the interior,
and the equivariant homotopy classes over `D³` of its self-equivalences are in one-one
correspondence with `π₃(U(2)) ≅ ℤ`. -/
theorem exercise_V_9_trivial_invariant_exists {n : ℕ} (hn : 2 ≤ n) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : T2Space P)
      (_ : MulAction (NormalizerQuotient (pairStabilizer n)) P) (pP : P → (ballCollar 2).regular)
      (hP : HasEquivariantCharts (NormalizerQuotient (pairStabilizer n)) pP)
      (Q : Type) (_ : TopologicalSpace Q) (_ : T2Space Q)
      (_ : MulAction (normalizerInfQuotient (pairStabilizer_le (n := n))) Q)
      (pQ : Q → sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)
      (f : Q → regularTop (ballCollar 2) hP)
      (hf : IsReduction (normalizerInfQuotient (pairStabilizer_le (n := n))) pQ
        (regularTopProj (ballCollar 2) hP) f)
      (τ : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → OrbitType (unitaryGroup (Fin n) ℂ))
      (hτH : ∀ x, (∀ b, x ≠ (ballCollar 2).onI (b, 0)) → τ x = OrbitType.mk (pairStabilizer n))
      (hτK : ∀ b, τ ((ballCollar 2).onI (b, 0)) = OrbitType.mk (lineStabilizer n))
      (e : NormalizerQuotient (pairStabilizer n) × (ballCollar 2).regular ≃ₜ P),
      (∀ a a' x, e (a * a', x) = a • e (a', x)) ∧ (∀ a x, pP (e (a, x)) = x) ∧
      (∀ b, e (1, (ballCollar 2).top b) ∈ range fun q => (f q : P)) ∧
      (∀ x, ‖x.1‖ = 1 → τ x = OrbitType.mk (lineStabilizer n)) ∧
      (∀ x, ‖x.1‖ < 1 → τ x = OrbitType.mk (pairStabilizer n)) ∧
      T2Space (secondClassSpace pairStabilizer_le (ballCollar 2) hP hf hτH) ∧
      ContinuousSMul (unitaryGroup (Fin n) ℂ)
        (secondClassSpace pairStabilizer_le (ballCollar 2) hP hf hτH) ∧
      Nonempty (SpaceOver.SelfEquivalenceClasses (secondClassSpaceOver pairStabilizer_le
          (ballCollar 2) hP hf (isFiniteDimRealLieGroup_unitaryGroup_fin n) isClosed_pairStabilizer
          isClosed_lineStabilizer hτK hτH) ≃
        HomotopyGroup (Fin 3) (unitaryGroup (Fin 2) ℂ) 1) :=
  have := t2Space_normalizerQuotient_pairStabilizer (n := n)
  ⟨ProductRegular (pairStabilizer n) (ballCollar 2), inferInstance, inferInstance, inferInstance,
    TrivialPrincipal.proj, hasEquivariantCharts_productRegular (pairStabilizer n) (ballCollar 2),
    TrivialPrincipal (normalizerInfQuotient (pairStabilizer_le (n := n)))
      (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1), inferInstance, inferInstance, inferInstance,
    TrivialPrincipal.proj, productReduction pairStabilizer_le (ballCollar 2),
    isReduction_productReduction pairStabilizer_le (ballCollar 2), diagonalStructure hn,
    diagonalStructure_of_ne hn, diagonalStructure_diskCollar_zero hn, TrivialPrincipal.homeomorph,
    TrivialPrincipal.homeomorph_mul, TrivialPrincipal.proj_homeomorph,
    one_mem_range_productReduction pairStabilizer_le (ballCollar 2),
    fun _ => diagonalStructure_of_norm_eq_one hn, fun _ => diagonalStructure_of_norm_lt hn,
    t2Space_trivialDiskSpace hn, continuousSMul_trivialDiskSpace hn,
    nonempty_selfEquivalenceClasses_trivialDiskSpaceOver hn⟩

end CompactTransformationGroups
