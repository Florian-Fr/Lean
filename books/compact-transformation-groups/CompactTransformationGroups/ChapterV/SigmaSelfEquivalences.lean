module

public import TopComb.TransformationGroups.SigmaSelfEquivalenceOrientation

/-!
# Example V.7.5: the self-equivalences of `Σ_k^{2n-1}`

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Example V.7.5 (p. 266), `n ≥ 2`, `k ≠ 0`.

Encodings. The `O(n)`-space `Σ_k^{2n-1}` is `TopComb.SigmaSpace n k`, the union of two copies of
`S^{n-1} × Dⁿ` (`SigmaSpace.inl`, `SigmaSpace.inr` on `TopComb.SigmaPiece n`) along `φ^k`; over
`D² = closedBall (0 : ℂ) 1` it is `TopComb.sigmaSpaceOver hn k` (see
`CompactTransformationGroups/ChapterV/HalfTurns.lean`).

* A self-equivalence of `Σ_k^{2n-1}` is an equivariant homeomorphism onto itself
  (`TopComb.EquivariantHomeomorph`; as a condition on maps, `TopComb.IsEquivariantSelfHomeomorph`).
  It is over `D²` if it commutes with the projection to `D²`
  (`TopComb.SpaceOver.IsSelfEquivalence`). The homeomorphism of `D²` that it covers is
  `TopComb.SpaceOver.inducedHomeomorph`.
* "Up to homotopy" and "isotopic" mean homotopic through self-equivalences (over `D²`, for
  self-equivalences over `D²`) or through homeomorphisms: `ContinuousMap.HomotopicWith`. The set of
  classes over `D²` is `TopComb.SpaceOver.SelfEquivalenceClasses`.
* A homeomorphism of `D²` preserves orientation if its restriction to the boundary circle
  (`TopComb.diskBoundary`) has degree `1`; the degree is `1` or `-1`.
* A homeomorphism of `Σ_k^{2n-1}` preserves or reverses orientation if it acts on the top Čech
  cohomology group `Ȟ^{2n-1}(Σ_k^{2n-1}; ℤ) ≅ ℤ` by `1` or by `-1` (`TopComb.Cech.ActsBy`).

The parts of the example:

* `example_V_7_5_overDisk`: the self-equivalences over `D²`.
* `example_V_7_5_reflection`: the homeomorphisms of `D²`, and the self-equivalences that cover them.
* `example_V_7_5_orientation`: orientation-reversing self-equivalences exist exactly for odd `n`.
-/

@[expose] public section

noncomputable section

open Metric Matrix TopComb

namespace CompactTransformationGroups

/-- **Example V.7.5, the self-equivalences over `D²`** (Bredon, *Introduction to Compact
Transformation Groups*, Example V.7.5, p. 266). For `n ≥ 2` and `k ≠ 0` there is, up to homotopy,
exactly one nontrivial self-equivalence of `Σ_k^{2n-1}` over `D²`. It is given by
`(x, y) ↦ (-x, -y)` on both copies of `S^{n-1} × Dⁿ`, and it is the right translation
`g · p ↦ g R(π) · p`, `R(π) = diag(-1, -1) ∈ O(2)`, on the orbits of the points `p` of the canonical
cross section. -/
theorem example_V_7_5_overDisk {n : ℕ} (hn : 2 ≤ n) {k : ℤ} (hk : k ≠ 0) :
    ∃ ν : C(SigmaSpace n k, SigmaSpace n k),
      (sigmaSpaceOver hn k).IsSelfEquivalence ν ∧
      (∀ p q : SigmaPiece n, q.fst = -p.fst → q.snd = -p.snd →
        ν (SigmaSpace.inl p) = SigmaSpace.inl q ∧ ν (SigmaSpace.inr p) = SigmaSpace.inr q) ∧
      (∀ (g : orthogonalGroup (Fin n) ℝ) (z : ℂ) (hz : z ∈ halfDisk),
        ν (g • SigmaSpace.inl (sigmaCrossSection hn z hz.1)) =
            (g * planeRotation hn Real.pi) • SigmaSpace.inl (sigmaCrossSection hn z hz.1) ∧
          ν (g • SigmaSpace.inr (sigmaCrossSection hn z hz.1)) =
            (g * planeRotation hn Real.pi) • SigmaSpace.inr (sigmaCrossSection hn z hz.1)) ∧
      ¬ ContinuousMap.HomotopicWith (ContinuousMap.id _) ν
        (sigmaSpaceOver hn k).IsSelfEquivalence ∧
      (∀ f : C(SigmaSpace n k, SigmaSpace n k), (sigmaSpaceOver hn k).IsSelfEquivalence f →
        ContinuousMap.HomotopicWith f (ContinuousMap.id _)
            (sigmaSpaceOver hn k).IsSelfEquivalence ∨
          ContinuousMap.HomotopicWith f ν (sigmaSpaceOver hn k).IsSelfEquivalence) ∧
      Nat.card (sigmaSpaceOver hn k).SelfEquivalenceClasses = 2 :=
  ⟨sigmaNeg hn k, isSelfEquivalence_sigmaNeg hn k,
    fun p q h1 h2 => by
      have h : p.neg = q :=
        SigmaPiece.ext ((SigmaPiece.neg_fst p).trans h1.symm) ((SigmaPiece.neg_snd p).trans h2.symm)
      rw [sigmaNeg_inl, sigmaNeg_inr, h]
      exact ⟨rfl, rfl⟩,
    fun g _ hz => sigmaNeg_smul_crossSection hn k g hz, sigmaSpace_not_homotopicWith_neg hn k,
    fun _ hf => sigmaSpace_homotopicWith_id_or_neg hn hk hf, card_selfEquivalenceClasses_sigmaSpace
      hn hk⟩

/-- **Example V.7.5, self-equivalences and homeomorphisms of `D²`** (Bredon, *Introduction to
Compact Transformation Groups*, Example V.7.5, p. 266). For `n ≥ 2`:
1. a homeomorphism of `D²` restricts to a homeomorphism of `S¹` of degree `1` or `-1`, and if the
degree is `1`, then it is isotopic to the identity;
2. a self-equivalence of `Σ_k^{2n-1}` that covers a homeomorphism of `D²` of degree `1` is isotopic,
through self-equivalences, to a self-equivalence over the identity;
3. `ψ(x, y) = (x, θ_x(y))`, together with the interchange of the two copies of `S^{n-1} × Dⁿ`, is a
self-equivalence `E` of `Σ_k^{2n-1}` that covers a reflection of `D²`, `z ↦ z̄`;
4. if `k ≠ 0`, every self-equivalence that covers a homeomorphism of `D²` of degree `-1` is
isotopic, through self-equivalences, to `E` or to the composite of `E` with
`ν : (x, y) ↦ (-x, -y)`. -/
theorem example_V_7_5_reflection {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    (∀ h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      ((diskBoundary h : C(Circle, Circle)).circleDegree = 1 ∨
        (diskBoundary h : C(Circle, Circle)).circleDegree = -1) ∧
      ((diskBoundary h : C(Circle, Circle)).circleDegree = 1 →
        ContinuousMap.HomotopicWith (h : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1))
          (ContinuousMap.id _) IsDiskHomeomorph)) ∧
    (∀ θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) (SigmaSpace n k),
      (diskBoundary ((sigmaSpaceOver hn k).inducedHomeomorph θ) :
        C(Circle, Circle)).circleDegree = 1 →
      ∃ g : C(SigmaSpace n k, SigmaSpace n k), (sigmaSpaceOver hn k).IsSelfEquivalence g ∧
        ContinuousMap.HomotopicWith ⟨θ, θ.continuous⟩ g
          (IsEquivariantSelfHomeomorph (orthogonalGroup (Fin n) ℝ))) ∧
    ∃ E : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) (SigmaSpace n k),
      (∀ p q : SigmaPiece n, q.fst = p.fst → q.snd = sigmaTheta p.fst p.snd →
        E (SigmaSpace.inl p) = SigmaSpace.inr q ∧ E (SigmaSpace.inr p) = SigmaSpace.inl q) ∧
      (∀ w, (((sigmaSpaceOver hn k).proj (E w) : closedBall (0 : ℂ) 1) : ℂ) =
        starRingEnd ℂ ((sigmaSpaceOver hn k).proj w : closedBall (0 : ℂ) 1)) ∧
      (k ≠ 0 → ∀ θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ)
          (SigmaSpace n k) (SigmaSpace n k),
        (diskBoundary ((sigmaSpaceOver hn k).inducedHomeomorph θ) :
          C(Circle, Circle)).circleDegree = -1 →
        ContinuousMap.HomotopicWith ⟨θ, θ.continuous⟩ ⟨E, E.continuous⟩
            (IsEquivariantSelfHomeomorph (orthogonalGroup (Fin n) ℝ)) ∨
          ContinuousMap.HomotopicWith ⟨θ, θ.continuous⟩
            ((⟨E, E.continuous⟩ : C(SigmaSpace n k, SigmaSpace n k)).comp (sigmaNeg hn k))
            (IsEquivariantSelfHomeomorph (orthogonalGroup (Fin n) ℝ))) :=
  ⟨fun h => ⟨circleDegree_homeomorph _, disk_homotopicWith_id h⟩,
    fun θ hθ => exists_homotopicWith_overDisk hn θ hθ, sigmaReflection n k,
    fun p q h1 h2 => by
      have h : sigmaPsi n p = q :=
        SigmaPiece.ext ((sigmaPsi_fst p).trans h1.symm) ((sigmaPsi_snd p).trans h2.symm)
      rw [sigmaReflection_inl, sigmaReflection_inr, h]
      exact ⟨rfl, rfl⟩,
    fun w => (congrArg Subtype.val (proj_sigmaReflection hn k w)).trans (coe_diskConj _),
    fun hk θ hθ => homotopicWith_sigmaReflection hn hk θ hθ⟩

/-- **Example V.7.5, orientation** (Bredon, *Introduction to Compact Transformation Groups*,
Example V.7.5, p. 266). For `n ≥ 2` and `k ≠ 0`, `Σ_k^{2n-1}` is a connected orientable compact
manifold of dimension `2n - 1`, so that a homeomorphism acts on its top cohomology group by at most
one integer, and
1. every self-equivalence over `D²` preserves orientation, `(x, y) ↦ (-x, -y)` in particular;
2. the self-equivalence `E` over a reflection of `D²` given by `ψ` and the interchange of the two
copies acts by `(-1)ⁿ`: it preserves orientation if and only if `n` is even;
3. a self-equivalence of `Σ_k^{2n-1}` that reverses orientation exists if and only if `n` is odd. -/
theorem example_V_7_5_orientation {n : ℕ} (hn : 2 ≤ n) {k : ℤ} (hk : k ≠ 0) :
    (ConnectedSpace (SigmaSpace n k) ∧ CompactSpace (SigmaSpace n k) ∧ T2Space (SigmaSpace n k) ∧
      SecondCountableTopology (SigmaSpace n k) ∧
      Cech.IsLocallyEuclidean (2 * n - 1) (SigmaSpace n k) ∧
      Cech.IsOrientable ℤ (2 * n - 1) (SigmaSpace n k) ∧
      ∀ (σ : SigmaSpace n k ≃ₜ SigmaSpace n k) (a b : ℤ),
        Cech.ActsBy (2 * n - 1) a σ → Cech.ActsBy (2 * n - 1) b σ → a = b) ∧
    (∀ θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) (SigmaSpace n k),
      (sigmaSpaceOver hn k).IsSelfEquivalence ⟨θ, θ.continuous⟩ →
        Cech.ActsBy (2 * n - 1) 1 θ.toHomeomorph) ∧
    Cech.ActsBy (2 * n - 1) ((-1) ^ n) (sigmaReflection n k).toHomeomorph ∧
    (Cech.ActsBy (2 * n - 1) 1 (sigmaReflection n k).toHomeomorph ↔ Even n) ∧
    ((∃ θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) (SigmaSpace n k),
      Cech.ActsBy (2 * n - 1) (-1) θ.toHomeomorph) ↔ Odd n) := by
  have hc := SigmaSpace.connectedSpace hn k
  have h2 := SigmaSpace.secondCountableTopology k hn
  have hL := SigmaSpace.isLocallyEuclidean k hn
  have hO := SigmaSpace.isOrientable k hn
  exact ⟨⟨hc, inferInstance, inferInstance, h2, hL, hO, fun _ _ _ ha hb => ha.unique hL hO hb⟩,
    fun θ hθ => actsBy_one_of_isSelfEquivalence hn hk θ hθ, actsBy_sigmaReflection hn k,
    actsBy_one_sigmaReflection_iff hn k, exists_orientationReversing_iff hn hk⟩

end CompactTransformationGroups
