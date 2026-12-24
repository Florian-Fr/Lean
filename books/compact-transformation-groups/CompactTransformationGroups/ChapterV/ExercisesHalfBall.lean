module

public import TopComb.TransformationGroups.KnotSpaceExamples.QuadricExamples

/-!
# Exercise V.5: examples for Theorem V.10.4

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Exercise V.5 (p. 294): the statements in the remarks after Theorem V.10.4 (p. 286).

Encodings, as in `CompactTransformationGroups/ChapterV/KnotSpaces.lean`: `D³₊` is
`TopComb.HalfBall`, `B²` is `TopComb.HalfBall.cap` and `D²` is `TopComb.HalfBall.flat`; an
`O(n)`-space over `(D³₊, B², A)` with the usual orbit structure is
`s : TopComb.SpaceOver (TopComb.knotStructure n TopComb.HalfBall.cap A) M`, and "locally smooth" is
`TopComb.IsLocallySmoothWithBoundary` for the part over `D²`.

The examples are the spaces `TopComb.QuadricSpace n f b`, the sets of the `(z₀, z) ∈ ℂ × ℂⁿ` with
`f(z₀) + z₁² + ⋯ + zₙ² = 0` and `|z₁|² + ⋯ + |zₙ|² ≤ b(z₀)`, on which `O(n)` acts by the coordinates
`z = (z₁, …, zₙ)`.

* `exercise_V_5_characterization`: Theorem V.10.4 characterizes `Σ_δ^{2n-1}` among the `O(n)`-spaces
  over `D²`: `δ` is the least number `k` of points of `A` for which the space bounds a locally
  smooth `O(n)`-space over `(D³₊, B², A)`.
* `exercise_V_5_quadric`: the example `{z₀^k + z₁² + ⋯ + zₙ² = 1, |z₀|² + ⋯ + |zₙ|² ≤ 2}` for
  `k = δ ≥ 1`; here `f(z) = z^k - 1` and `b(z) = 2 - |z|²`.
* `exercise_V_5_examples`: for all `k ≥ δ` with `k - δ` even, the example
  `{f(z₀) + z₁² + ⋯ + zₙ² = 0, |z₀|² + ⋯ + |zₙ|² ≤ 1 + |f(z₀)|}`, where
  `f(z) = ∏_{a ∈ P} (z - a) ∏_{c ∈ Q} conj(z - c)` for disjoint sets `P` and `Q` of `(k + δ)/2` and
  `(k - δ)/2` points of the open unit disk.
* `exercise_V_5_zero`: the member `P = Q = ∅` of this family.

The first example is stated for `k ≥ 1`; for `k = 0` the space is
`{1 + z₁² + ⋯ + zₙ² = 0, |z₀|² + ⋯ + |zₙ|² ≤ 2}`, a member of the explicit family. The plumbing
`P^{2n}(A_{k-1})` as an `O(n)`-space over `D³₊` is in
`CompactTransformationGroups/ChapterV/PlumbingOrbits.lean`.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Matrix Metric TopComb TopComb.HalfBall ComplexConjugate

namespace CompactTransformationGroups

/-- **Exercise V.5, the characterization of `Σ_δ^{2n-1}`** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise V.5 (p. 294), Remarks (p. 286)). Let `n ≥ 2`. The `O(n)`-space
`Σ_δ^{2n-1}` bounds a locally smooth `O(n)`-space over `(D³₊, B², A)` for a set `A` of `k` interior
points of `B²` if and only if `k ≥ δ` and `k - δ` is even. An `O(n)`-space `Y` over `D²`, with
orbit types `O(n)/O(n - 1)` on `S¹` and `O(n)/O(n - 2)` inside, is equivalent to `Σ_δ^{2n-1}` if and
only if `δ` is the least number `k` for which `Y` bounds such a space. -/
theorem exercise_V_5_characterization {n : ℕ} (hn : 2 ≤ n) (δ : ℕ) :
    (∀ k, IsHalfBallBoundary n (SigmaSpace n δ) k ↔ δ ≤ k ∧ Even (k - δ)) ∧
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [MulAction (orthogonalGroup (Fin n) ℝ) Y]
      [ContinuousSMul (orthogonalGroup (Fin n) ℝ) Y], SpaceOver (diskOrbitStructure n) Y →
      (Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) Y (SigmaSpace n δ)) ↔
        IsLeast {k | IsHalfBallBoundary n Y k} δ) :=
  ⟨isHalfBallBoundary_sigmaSpace_iff hn δ,
    fun _ _ _ _ _ s => nonempty_sigmaSpace_iff_isLeast hn s δ⟩

/-- **Exercise V.5, the example `k = δ`** (Bredon, *Introduction to Compact Transformation Groups*,
Exercise V.5 (p. 294), Remarks (p. 286)). Let `n ≥ 2` and `k ≥ 1`. The `O(n)`-space
`{z₀^k + z₁² + ⋯ + zₙ² = 1, |z₀|² + ⋯ + |zₙ|² ≤ 2}` is a locally smooth `O(n)`-space over
`(D³₊, B², A)` for a set `A` of `k` points in the interior of `B²`. Its boundary, the part over
`D²`, is the part with `|z₀|² + ⋯ + |zₙ|² = 2`, and is equivalent to `Σ_k^{2n-1}`. -/
theorem exercise_V_5_quadric {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (∀ p : ℂ × EuclideanSpace ℂ (Fin n), p ∈ quadricSet n (powSubOne k) (subNormSq 2) ↔
      p.1 ^ k + ∑ j, p.2 j ^ 2 = 1 ∧ ‖p.1‖ ^ 2 + ∑ j, ‖p.2 j‖ ^ 2 ≤ 2) ∧
    ∃ (A : Set HalfBall) (s : SpaceOver (knotStructure n cap A)
        (QuadricSpace n (powSubOne k) (subNormSq 2))),
      A ⊆ cap ∧ (∀ a ∈ A, 0 < a.1.2) ∧ A.Finite ∧ A.ncard = k ∧
      s.proj ⁻¹' flat = {w | ‖w.1.1‖ ^ 2 + ∑ j, ‖w.1.2 j‖ ^ 2 = 2} ∧
      IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ)
        (QuadricSpace n (powSubOne k) (subNormSq 2)) (s.proj ⁻¹' flat) ∧
      Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (s.part flat)
        (SigmaSpace n k)) := by
  refine ⟨fun p => ?_, ?_⟩
  · rw [← EuclideanSpace.norm_sq_eq]
    change p.1 ^ k - 1 + ∑ j, p.2 j ^ 2 = 0 ∧ ‖p.2‖ ^ 2 ≤ 2 - ‖p.1‖ ^ 2 ↔ _
    exact and_congr (by rw [sub_add_eq_add_sub, sub_eq_zero])
      (by constructor <;> intro h <;> linarith)
  · obtain ⟨A, s, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
      exists_spaceOver_powSubOne hn (Nat.one_le_iff_ne_zero.1 hk)
    refine ⟨A, s, h₁, h₂, h₃, h₄, h₅.trans (Set.ext fun w => ?_), h₆⟩
    change ‖w.1.2‖ ^ 2 = 2 - ‖w.1.1‖ ^ 2 ↔ ‖w.1.1‖ ^ 2 + ∑ j, ‖w.1.2 j‖ ^ 2 = 2
    rw [← EuclideanSpace.norm_sq_eq]
    constructor <;> intro h <;> linarith

/-- **Exercise V.5, explicit examples for all `k ≥ δ` with `k - δ` even** (Bredon, *Introduction to
Compact Transformation Groups*, Exercise V.5 (p. 294), Remarks (p. 286)). Let `n ≥ 2`, `k ≥ δ` and
`k - δ` even. There are disjoint sets `P` and `Q` of `(k + δ)/2` and `(k - δ)/2` points of the open
unit disk, and for all such sets the `O(n)`-space
`{f(z₀) + z₁² + ⋯ + zₙ² = 0, |z₀|² + ⋯ + |zₙ|² ≤ 1 + |f(z₀)|}`,
`f(z) = ∏_{a ∈ P} (z - a) ∏_{c ∈ Q} conj(z - c)`, is a locally smooth `O(n)`-space over
`(D³₊, B², A)` for a set `A` of `k` points in the interior of `B²`. Its boundary, the part over
`D²`, is the part with `|z₀|² + ⋯ + |zₙ|² = 1 + |f(z₀)|`, and is equivalent to `Σ_δ^{2n-1}`. -/
theorem exercise_V_5_examples {n k δ : ℕ} (hn : 2 ≤ n) (hδ : δ ≤ k) (he : Even (k - δ)) :
    (∃ P Q : Finset ℂ, Disjoint P Q ∧ (∀ a ∈ P, ‖a‖ < 1) ∧ (∀ c ∈ Q, ‖c‖ < 1) ∧
      P.card = (k + δ) / 2 ∧ Q.card = (k - δ) / 2) ∧
    ∀ P Q : Finset ℂ, Disjoint P Q → (∀ a ∈ P, ‖a‖ < 1) → (∀ c ∈ Q, ‖c‖ < 1) →
      P.card = (k + δ) / 2 → Q.card = (k - δ) / 2 →
      (∀ p : ℂ × EuclideanSpace ℂ (Fin n), p ∈ quadricSet n (conjPoly P Q) (conjPolyBound P Q) ↔
        (∏ a ∈ P, (p.1 - a)) * (∏ c ∈ Q, conj (p.1 - c)) + ∑ j, p.2 j ^ 2 = 0 ∧
        ‖p.1‖ ^ 2 + ∑ j, ‖p.2 j‖ ^ 2 ≤
          1 + ‖(∏ a ∈ P, (p.1 - a)) * ∏ c ∈ Q, conj (p.1 - c)‖) ∧
      ∃ (A : Set HalfBall) (s : SpaceOver (knotStructure n cap A)
          (QuadricSpace n (conjPoly P Q) (conjPolyBound P Q))),
        A ⊆ cap ∧ (∀ a ∈ A, 0 < a.1.2) ∧ A.Finite ∧ A.ncard = k ∧
        s.proj ⁻¹' flat = {w | ‖w.1.1‖ ^ 2 + ∑ j, ‖w.1.2 j‖ ^ 2 =
          1 + ‖(∏ a ∈ P, (w.1.1 - a)) * ∏ c ∈ Q, conj (w.1.1 - c)‖} ∧
        IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ)
          (QuadricSpace n (conjPoly P Q) (conjPolyBound P Q)) (s.proj ⁻¹' flat) ∧
        Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (s.part flat)
          (SigmaSpace n δ)) := by
  refine ⟨exists_disjoint_finset_disk _ _, fun P Q hPQ hP hQ hp hq => ⟨fun p => ?_, ?_⟩⟩
  · rw [← EuclideanSpace.norm_sq_eq]
    change conjPoly P Q p.1 + ∑ j, p.2 j ^ 2 = 0 ∧
      ‖p.2‖ ^ 2 ≤ 1 + ‖conjPoly P Q p.1‖ - ‖p.1‖ ^ 2 ↔ _ ∧ _ ≤ 1 + ‖conjPoly P Q p.1‖
    exact and_congr Iff.rfl (by constructor <;> intro h <;> linarith)
  · obtain ⟨m, hm⟩ := he
    obtain ⟨A, s, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := exists_spaceOver_conjPoly hn hPQ hP hQ
    rw [show ((P.card : ℤ) - Q.card).natAbs = δ by omega] at h₇
    refine ⟨A, s, h₁, h₂, h₃, by omega, h₅.trans (Set.ext fun w => ?_), h₆, h₇⟩
    change ‖w.1.2‖ ^ 2 = 1 + ‖conjPoly P Q w.1.1‖ - ‖w.1.1‖ ^ 2 ↔
      ‖w.1.1‖ ^ 2 + ∑ j, ‖w.1.2 j‖ ^ 2 = 1 + ‖conjPoly P Q w.1.1‖
    rw [← EuclideanSpace.norm_sq_eq]
    constructor <;> intro h <;> linarith

/-- **Exercise V.5, the example `k = δ = 0`** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise V.5 (p. 294), Remarks (p. 286)). For `n ≥ 2` the `O(n)`-space
`{1 + z₁² + ⋯ + zₙ² = 0, |z₀|² + ⋯ + |zₙ|² ≤ 2}` is a locally smooth `O(n)`-space over
`(D³₊, B², ∅)`, and its boundary, the part over `D²`, is equivalent to `Σ_0^{2n-1}`. -/
theorem exercise_V_5_zero {n : ℕ} (hn : 2 ≤ n) :
    (∀ p : ℂ × EuclideanSpace ℂ (Fin n), p ∈ quadricSet n (conjPoly ∅ ∅) (conjPolyBound ∅ ∅) ↔
      1 + ∑ j, p.2 j ^ 2 = 0 ∧ ‖p.1‖ ^ 2 + ∑ j, ‖p.2 j‖ ^ 2 ≤ 2) ∧
    ∃ s : SpaceOver (knotStructure n cap ∅)
        (QuadricSpace n (conjPoly ∅ ∅) (conjPolyBound ∅ ∅)),
      IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ)
        (QuadricSpace n (conjPoly ∅ ∅) (conjPolyBound ∅ ∅)) (s.proj ⁻¹' flat) ∧
      Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (s.part flat)
        (SigmaSpace n (0 : ℕ))) := by
  obtain ⟨h, A, s, -, -, h₃, h₄, -, h₆, h₇⟩ := (exercise_V_5_examples hn le_rfl
    (by simp : Even (0 - 0))).2 ∅ ∅ (Finset.disjoint_empty_left _) (by simp) (by simp) rfl rfl
  obtain rfl := (ncard_eq_zero h₃).1 h₄
  refine ⟨fun p => (h p).trans ?_, s, h₆, h₇⟩
  simp only [Finset.prod_empty, mul_one, norm_one, one_add_one_eq_two]

end CompactTransformationGroups
