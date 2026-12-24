module

public import TopComb.TransformationGroups.HomotopySpheres.Recognition
public import TopComb.TransformationGroups.LensClassificationTheorem
public import TopComb.TransformationGroups.SigmaHomology.Homology
public import TopComb.TransformationGroups.SigmaHomology.Theta
public import TopComb.TransformationGroups.SigmaSelfEquivalenceManifold
public import TopComb.Homotopy.Sphere

/-!
# The spaces `Σ_k^{2n-1}` and `W_k^{2n-1}` for odd `n` and `k` are spheres

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section I.7
(p. 52) and Corollary V.9.3 (p. 275). For odd `n ≥ 3` and odd `k` the closed `(2n - 1)`-manifold
`Σ_k^{2n-1}` is simply connected with the homology of a sphere, so the topological Poincaré theorem
applies. The Brieskorn variety `W_k^{2n-1}` is homeomorphic to `Σ_k^{2n-1}` for `k ≥ 1`.

* `TopComb.SigmaSpace.nonempty_homeomorph_sphere`: `Σ_k^{2n-1} ≈ S^{2n-1}` for odd `n` and `k`;
* `TopComb.nonempty_homeomorph_brieskorn_sigmaSpace`: `W_k^{2n-1} ≈ Σ_k^{2n-1}`;
* `TopComb.nonempty_homeomorph_brieskorn_sphere_of_odd`: `W_k^{2n-1} ≈ S^{2n-1}` for odd `n`, `k`;
* `TopComb.homology_brieskorn_of_even`: for even `n`, `H_{n-1}(W_k^{2n-1}; ℤ) ≅ ℤ_k`, and the
  homology vanishes in the degrees `≠ 0, n - 1, 2n - 1`.
-/

@[expose] public section

noncomputable section

open Metric

namespace TopComb

/-- **`Σ_k^{2n-1}` is homeomorphic to `S^{2n-1}` for odd `n` and `k`** (Bredon, *Introduction to
Compact Transformation Groups*, Section I.7, p. 52). For `n = 1` it is a circle. -/
theorem SigmaSpace.nonempty_homeomorph_sphere {n : ℕ} (hn : Odd n) {k : ℤ} (hk : Odd k) :
    Nonempty (SigmaSpace n k ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (2 * n))) 1) := by
  obtain ⟨m, rfl⟩ := hn
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · obtain ⟨e⟩ := SigmaSpace.nonempty_homeomorph_circle hk
    let c : Circle ≃ₜ sphere (0 : ℂ) 1 := Homeomorph.refl _
    exact ⟨e.trans (c.trans (unitSphereHomeomorph (ContinuousLinearEquiv.ofFinrankEq (by simp))))⟩
  · have hn : 2 ≤ 2 * m + 1 := by omega
    have := SigmaSpace.simplyConnectedSpace (by omega : 3 ≤ 2 * m + 1) k
    let _ := (nonempty_chartedSpace_of_isLocallyEuclidean (SigmaSpace.isLocallyEuclidean k hn)).some
    exact nonempty_homeomorph_sphere_of_homology (n := 2 * (2 * m + 1) - 1) (by omega)
      (fun q => SigmaSpace.subsingleton_homology_of_odd hn (odd_two_mul_add_one m) hk)
      (SigmaSpace.nonempty_addEquiv_int_top hn k)

/-- **`W_k^{2n-1} ≈ Σ_k^{2n-1}`** for `n ≥ 2` and `k ≥ 1` (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.9.2 (p. 275)), for the Brieskorn variety
`z₀^k + z₁² + ⋯ + zₙ² = 0`, `|z| = 1`, in `ℂⁿ⁺¹`. -/
theorem nonempty_homeomorph_brieskorn_sigmaSpace {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    Nonempty (Brieskorn (Fin.cons k (fun _ => 2) : Fin (n + 1) → ℕ) ≃ₜ SigmaSpace n k) := by
  obtain ⟨e⟩ := nonempty_equivariantHomeomorph_sigmaSpace_orthBrieskorn hn hk
  exact ⟨(orthBrieskornHomeomorph n k).symm.trans e.toHomeomorph.symm⟩

/-- **`W_k^{2n-1} ≈ S^{2n-1}` for odd `n` and `k`**, `n ≥ 2` (Bredon, *Introduction to Compact
Transformation Groups*, Corollary V.9.3 (p. 275)). -/
theorem nonempty_homeomorph_brieskorn_sphere_of_odd {n k : ℕ} (hn : 2 ≤ n) (ho : Odd n)
    (hk : Odd k) :
    Nonempty (Brieskorn (Fin.cons k (fun _ => 2) : Fin (n + 1) → ℕ) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (2 * n))) 1) := by
  obtain ⟨e⟩ := nonempty_homeomorph_brieskorn_sigmaSpace hn hk.pos
  obtain ⟨f⟩ := SigmaSpace.nonempty_homeomorph_sphere ho (k := (k : ℤ)) (by exact_mod_cast hk)
  exact ⟨e.trans f⟩

/-- **The homology of `W_k^{2n-1}` for even `n`**, `n ≥ 2` and `k ≥ 1` (Bredon, *Introduction to
Compact Transformation Groups*, Corollary V.9.3 (p. 275)): `H_{n-1}(W_k^{2n-1}; ℤ) ≅ ℤ_k` and
`H_i(W_k^{2n-1}; ℤ) = 0` for `i ≠ 0, n - 1, 2n - 1`. -/
theorem homology_brieskorn_of_even {n k : ℕ} (hn : 2 ≤ n) (he : Even n) (hk : 1 ≤ k) :
    Nonempty (IntegralHomology (n - 1)
      (Brieskorn (Fin.cons k (fun _ => 2) : Fin (n + 1) → ℕ)) ≃+ ZMod k) ∧
    ∀ i, i ≠ 0 → i ≠ n - 1 → i ≠ 2 * n - 1 → Subsingleton (IntegralHomology i
      (Brieskorn (Fin.cons k (fun _ => 2) : Fin (n + 1) → ℕ))) := by
  obtain ⟨e⟩ := nonempty_homeomorph_brieskorn_sigmaSpace hn hk
  refine ⟨?_, fun i h₀ h₁ h₂ => ?_⟩
  · obtain ⟨f⟩ := SigmaSpace.nonempty_addEquiv_zmod hn he (k : ℤ)
    exact ⟨(IntegralHomology.equivOfHomotopyEquiv (n - 1) e.toHomotopyEquiv).trans f⟩
  · have : Subsingleton (IntegralHomology i (SigmaSpace n k)) := by
      obtain rfl | hi := eq_or_ne i n
      · exact SigmaSpace.subsingleton_homology_self hn he (by omega)
      · exact SigmaSpace.subsingleton_homology hn k h₀ h₁ hi h₂
    exact (IntegralHomology.equivOfHomotopyEquiv i e.toHomotopyEquiv).toEquiv.subsingleton

end TopComb
