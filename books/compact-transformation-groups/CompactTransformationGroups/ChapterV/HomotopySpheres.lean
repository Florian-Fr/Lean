module

public import TopComb.TransformationGroups.HomotopySpheres.KnotManifolds
public import TopComb.TransformationGroups.HomotopySpheres.Sigma
public import TopComb.TransformationGroups.PlumbingChainTheorem

/-!
# Homotopy spheres: Corollary V.9.3, Theorem V.11.4 without wild points, and remarks

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
in which a space is recognized as a sphere: Corollary V.9.3 (p. 275), the case of Theorem V.11.4
(p. 290) in which the submanifold has no wild points, the remark in Section I.7 (p. 52) that
`Σ_k^{4m+1}` is homeomorphic to `S^{4m+1}` for odd `k`, and the first two remarks after Theorem
V.8.1 (p. 272) on the boundaries of the plumbings `P^{4m}(A_k)` and `P^{4m+2}(A_k)`. The proofs use
the topological Poincaré theorem in the dimensions `≥ 5`: a simply connected closed `n`-manifold
with the integral homology of `Sⁿ` is homeomorphic to `Sⁿ`.

Encodings.
* `Sⁿ⁻¹` is the unit sphere of `ℝⁿ = EuclideanSpace ℝ (Fin n)`, and homology `H_i(X; ℤ)` is integral
  singular homology `TopComb.IntegralHomology i X`; `ℤ_k` is `ZMod k`.
* As in `ChapterV/LensSpaces.lean`, `W_k^{2n-1}`, `k ≥ 1`, is the Brieskorn variety
  `TopComb.Brieskorn a` of the exponents `a = (k, 2, …, 2)`, that is, the set of the points
  `z ∈ ℂⁿ⁺¹` with `|z| = 1` and `z₀^k + z₁² + ⋯ + zₙ² = 0`, and `L(k, 1)` is TauCeti's
  `LensSpace k ![1, 1]`.
* `Σ_k^{2n-1}` is `TopComb.SigmaSpace n k`, and `∂P^{2n}(A_k)` is `TopComb.PlumbingBoundary n k`
  (`ChapterV/Plumbing.lean`).
* The space `M^{2n+k}(Σ)` and the set `W = TopComb.wildPoints k A` of wild points are as in
  `ChapterV/KnotManifolds.lean`.

* Corollary V.9.3: `corollary_V_9_3`.
* Theorem V.11.4, the case without wild points: `theorem_V_11_4_locally_flat`.
* Section I.7, p. 52: `remark_I_7_homeomorphic_sphere`.
* Remarks on Theorem V.8.1, p. 272: `remark_V_8_1_homology`, `remark_V_8_1_sphere`.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Metric TopComb TauCeti

namespace CompactTransformationGroups

/-- **Corollary V.9.3** (Bredon, *Introduction to Compact Transformation Groups*, Corollary V.9.3
(p. 275)). Let `n ≥ 2` and `k ≥ 1`. For `n` and `k` both odd, `W_k^{2n-1}` is homeomorphic to
`S^{2n-1}`. For `n` even, `H_{n-1}(W_k^{2n-1}; ℤ) ≈ ℤ_k` and `H_i(W_k^{2n-1}; ℤ) = 0` for
`i ≠ 0, n - 1, 2n - 1`. Also `W_k^3 ≈ L(k, 1)`. -/
theorem corollary_V_9_3 {n k : ℕ} [NeZero k] (hn : 2 ≤ n) :
    (Odd n → Odd k → Nonempty (Brieskorn (Fin.cons k (fun _ => 2) : Fin (n + 1) → ℕ) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (2 * n))) 1)) ∧
    (Even n → Nonempty (IntegralHomology (n - 1)
        (Brieskorn (Fin.cons k (fun _ => 2) : Fin (n + 1) → ℕ)) ≃+ ZMod k) ∧
      ∀ i, i ≠ 0 → i ≠ n - 1 → i ≠ 2 * n - 1 → Subsingleton (IntegralHomology i
        (Brieskorn (Fin.cons k (fun _ => 2) : Fin (n + 1) → ℕ)))) ∧
    Nonempty (Brieskorn (![k, 2, 2] : Fin 3 → ℕ) ≃ₜ LensSpace k ![1, 1]) :=
  ⟨nonempty_homeomorph_brieskorn_sphere_of_odd hn,
    fun he => homology_brieskorn_of_even hn he (Nat.one_le_iff_ne_zero.2 (NeZero.ne k)),
    ⟨(lensSpaceHomeomorphBrieskorn k).symm⟩⟩

/-- **Theorem V.11.4, the case without wild points** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.11.4 (p. 290)). Let `Σ ⊂ S^{k+2}` be a closed oriented
`k`-manifold, `k ≥ 1`, let `n ≥ 2` be even, and let `M = M^{2n+k}(Σ)` be the amenable `O(n)`-space
over `D^{k+3}`. Assume that `Σ` is an integral cohomology `k`-sphere and that the set `W` of wild
points is empty, that is, `Σ` is locally flat in `S^{k+2}` at every point. Then `M` is homeomorphic
to `S^{2n+k}`.

The theorem in the book also allows one wild point, and finitely many wild points for `k = 1`; these
cases, for which the book uses a theorem of Siebenmann, are not part of this statement. -/
theorem theorem_V_11_4_locally_flat {k : ℕ} (hk : k ≠ 0)
    (oB : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)
      (EuclideanSpace ℝ (Fin (k + 2))) (k + 2))
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)} (hA : IsClosed A)
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
    (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) {n : ℕ} (hn : 2 ≤ n)
    (he : Even n)
    {M : Type} [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
    (s : SpaceOver (knotStructure n (range (closedBallCollar (EuclideanSpace ℝ
      (Fin (k + 2 + 1)))).bottom) ((closedBallCollar _).bottom '' A)) M)
    (hs : (closedBallCollar _).IsAmenable hA oB oA hn s) (hw : wildPoints k A = ∅)
    (hAs : Cech.IsIntCohomologySphere A k) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (2 * n + k + 1))) 1) :=
  nonempty_homeomorph_knotSpace_sphere oB hA oA hn s hs hw hk he hAs

/-- **`Σ_k^{4m+1}` is homeomorphic to `S^{4m+1}` for odd `k`** (Bredon, *Introduction to Compact
Transformation Groups*, Section I.7, p. 52), for all `m`; for `m = 0` it is a circle. -/
theorem remark_I_7_homeomorphic_sphere (m : ℕ) {k : ℤ} (hk : Odd k) :
    Nonempty (SigmaSpace (2 * m + 1) k ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (4 * m + 1 + 1))) 1) := by
  rw [show 4 * m + 1 + 1 = 2 * (2 * m + 1) by omega]
  exact SigmaSpace.nonempty_homeomorph_sphere (odd_two_mul_add_one m) hk

/-- **Remark on Theorem V.8.1** (Bredon, *Introduction to Compact Transformation Groups*, p. 272):
`H_{2m-1}(∂P^{4m}(A_k); ℤ) ≈ ℤ_{k+1}` for `m, k ≥ 1`. -/
theorem remark_V_8_1_homology {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    Nonempty (IntegralHomology (2 * m - 1) (PlumbingBoundary (2 * m) k) ≃+ ZMod (k + 1)) := by
  obtain ⟨e⟩ := nonempty_equivariantHomeomorph_plumbingBoundary_sigmaSpace (2 * m) hk
  obtain ⟨f⟩ := SigmaSpace.nonempty_addEquiv_zmod (by omega) (even_two_mul m) ((k + 1 : ℕ) : ℤ)
  exact ⟨(IntegralHomology.equivOfHomotopyEquiv _ e.toHomeomorph.toHomotopyEquiv).trans f⟩

/-- **Remark on Theorem V.8.1** (Bredon, *Introduction to Compact Transformation Groups*, p. 272):
`∂P^{4m+2}(A_k)` is homeomorphic to `S^{4m+1}`, for all `m`, when `k ≥ 1` is even. -/
theorem remark_V_8_1_sphere (m : ℕ) {k : ℕ} (hk : 1 ≤ k) (he : Even k) :
    Nonempty (PlumbingBoundary (2 * m + 1) k ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (4 * m + 1 + 1))) 1) := by
  obtain ⟨e⟩ := nonempty_equivariantHomeomorph_plumbingBoundary_sigmaSpace (2 * m + 1) hk
  obtain ⟨f⟩ := remark_I_7_homeomorphic_sphere m (k := ((k + 1 : ℕ) : ℤ))
    (by exact_mod_cast he.add_one)
  exact ⟨e.toHomeomorph.trans f⟩

end CompactTransformationGroups
