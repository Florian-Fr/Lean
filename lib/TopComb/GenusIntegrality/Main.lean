module

public import TopComb.GenusIntegrality.PowerSumParity

/-!
# The index of almost framed manifolds

Let `C` be a closed connected oriented smooth manifold of dimension `4k`, `k ≥ 1`, and `P` an open
subset with a stable framing such that `H¹(C, P; ℤ/2) = 0`, `H²(C, P; ℤ/2) = 0`, and such that
`Hⁱ(C; ℝ) → Hⁱ(P; ℝ)` is injective for `0 < i < 4k`.

* `TopComb.exists_cupIndex_eq_of_dim`: the index of `C` is `2^{2k+1} (2^{2k-1} - 1) a` with an
  integer `a`, and `a` is even if `k` is odd, for each model space of `C`;
* `TopComb.exists_cupIndex_eq`: **the divisibility of the index**, for manifolds that are modelled
  on `ℝ^{4k}`.

For almost parallelizable manifolds `P` is the complement of a point. The statement with an open
subset `P` is used for Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.8.3
(p. 340).
-/

@[expose] public section

noncomputable section

open Module Function TauCeti Manifold TopologicalSpace
open TopComb.FramedManifolds TopComb.ChernCharacter

open scoped ContDiff

namespace TopComb

/-- **The divisibility of the index of an almost framed manifold.** Let `C` be a closed connected
oriented smooth manifold of dimension `d = 4k`, `k ≥ 1`, and `P` an open subset with a stable
framing, `H¹(C, P; ℤ/2) = 0` and `H²(C, P; ℤ/2) = 0`, such that `Hⁱ(C; ℝ) → Hⁱ(P; ℝ)` is injective
for `0 < i < 4k`. Then the index of `C` is `2^{2k+1} (2^{2k-1} - 1) a` with an integer `a`, and `a`
is even if `k` is odd. -/
theorem exists_cupIndex_eq_of_dim {F C : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
    [ChartedSpace F C] [IsManifold 𝓘(ℝ, F) ∞ C] {k d : ℕ} (hk : k ≠ 0) (h : 2 * k + 2 * k = d)
    (o : HomologicalOrientation C F d) (hF : finrank ℝ F = d)
    {P : Opens C} {F' W' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
    (hP : haveI : IsManifold 𝓘(ℝ, F) 1 P := .of_le (n := ∞) (by simp); HasFraming 𝓘(ℝ, F) P F' W')
    (h₁ : Subsingleton (PairH (ZMod 2) C (P : Set C) 1))
    (h₂ : Subsingleton (PairH (ZMod 2) C (P : Set C) 2))
    (hinj : ∀ i, 0 < i → i < d → Injective
      (absPull (k := ℝ) (⟨Subtype.val, continuous_subtype_val⟩ : C(P, C)) i)) :
    ∃ a : ℤ, cupIndex h (topEval (k := ℝ) o hF) = 2 ^ (2 * k + 1) * (2 ^ (2 * k - 1) - 1) * a ∧
      (Odd k → Even a) := by
  have : IsManifold 𝓘(ℝ, F) 1 C := .of_le (n := ∞) (by simp)
  obtain ⟨n, hn⟩ := exists_isSmoothEmbedding_of_le (F := F) (C := C)
  obtain ⟨θ, hθ⟩ := hn n le_rfl
  obtain ⟨T, R, -⟩ := exists_realTangentModel 𝓘(ℝ, F) hθ.contMDiff
    (hθ.isImmersion.mfderiv_injective (by simp))
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
  have hr := R.hasRank.complexify b
  obtain ⟨a, ha, ha'⟩ := exists_powerSum_eq_two_mul hk (by omega) o hF R b hr hP h₁ h₂ hinj
  refine ⟨a, ?_, ha'⟩
  have h₃ := (R.cupIndex_eq_powerSum hk h o hF b hr hP hinj).2
  rw [mul_assoc _ (logSinhCoeff ℝ k), ha] at h₃
  have h₄ : (cupIndex h (topEval (k := ℝ) o hF) : ℝ) =
      ((2 ^ (2 * k + 1) * (2 ^ (2 * k - 1) - 1) * a : ℤ) : ℝ) := by
    rw [h₃]
    push_cast
    ring
  exact_mod_cast h₄

/-- **The divisibility of the index of an almost framed manifold** of dimension `4k`, `k ≥ 1`,
modelled on `ℝ^{4k}`: the index is `2^{2k+1} (2^{2k-1} - 1) a` with an integer `a`, and `a` is even
if `k` is odd. -/
theorem exists_cupIndex_eq {k : ℕ} (hk : 1 ≤ k) {C : Type} [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin (4 * k))) C] [IsManifold (𝓡 (4 * k)) ∞ C] [T2Space C]
    [CompactSpace C] [ConnectedSpace C] {P : Opens C}
    (o : HomologicalOrientation C (EuclideanSpace ℝ (Fin (4 * k))) (4 * k))
    (hP : haveI : IsManifold (𝓡 (4 * k)) 1 P := .of_le (n := ∞) (by simp)
      HasFraming (𝓡 (4 * k)) P ℝ (EuclideanSpace ℝ (Fin (4 * k)) × ℝ))
    (h₁ : Subsingleton (PairH (ZMod 2) C (P : Set C) 1))
    (h₂ : Subsingleton (PairH (ZMod 2) C (P : Set C) 2))
    (hinj : ∀ i, 0 < i → i < 4 * k → Injective
      (absPull (k := ℝ) (⟨Subtype.val, continuous_subtype_val⟩ : C(P, C)) i)) :
    ∃ a : ℤ, cupIndex (show 2 * k + 2 * k = 4 * k by omega) (topEval (k := ℝ) o (by simp)) =
      2 ^ (2 * k + 1) * (2 ^ (2 * k - 1) - 1) * a ∧ (Odd k → Even a) :=
  exists_cupIndex_eq_of_dim (by omega) _ o _ hP h₁ h₂ hinj

end TopComb
