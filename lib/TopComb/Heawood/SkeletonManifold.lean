module

public import TopComb.Heawood.RadonNumbers
public import TopComb.Heawood.VanKampen.JoinBound

/-!
# Complete complexes, Radon numbers and Helly numbers of manifolds

Let `k ≥ 1`, and let `M` be a manifold of dimension `2k` without boundary, which need not be compact
or connected.  Suppose that `β = β_k(M)`, the dimension of `H_k(M; ℤ/2)`, is finite.

* `TopComb.Heawood.exists_skeleton_bounds`: if the complete complex `Δ_n^k` has a homological
  `ℤ/2`-embedding in `M`, then `β ≥ c' n^{k+1}` for `n ≥ 3k + 2`, `β ≥ 2^{-(k+1)^2} s^{k+1}` if
  `s = ⌊(n+1)/(k+1)⌋ ≥ (2k+3) 2^{(k+1)^2}`, and `n ≤ C (1 + β^{1/(k+1)})`.
* `TopComb.Heawood.exists_radon_bounds`: Radon and Helly type theorems for closure operators on `M`
  and for finite families of subsets of `M`, for all `r ≥ C' (β + 1)^{1/(k+1)}`.
* `TopComb.Heawood.exists_radon_bounds_homology`: the same under the weaker condition that the
  reduced homology modulo two of the sets vanishes in the degrees below `k`.

The constants are positive and depend only on `k`.
-/

@[expose] public section

noncomputable section

open Set TopComb TopComb.InvolutionDegree TopComb.EquivariantDiagonal

namespace TopComb.Heawood

variable {k : ℕ}

theorem joinComplex_eq_discreteJoin (k n : ℕ) :
    joinComplex k n = VanKampen.discreteJoin (k + 1) n := by
  ext s
  exact and_congr_right fun _ =>
    ⟨fun h v hv w hw e => h hv hw e, fun h v hv w hw e => h v hv w hw e⟩

/-- The bounds for joins of `k + 1` discrete sets in manifolds of dimension `2k`. -/
theorem joinBounds_of_manifold (hk : 1 ≤ k) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * k))) M] [Module.Finite (ZMod 2) (H M k)] :
    JoinBounds k M where
  four_le n hn h := by
    obtain ⟨a, ha⟩ := h
    rw [joinComplex_eq_discreteJoin] at ha
    have h1 := VanKampen.join_bound hk hn (E := EuclideanSpace ℝ (Fin (2 * k))) (by simp) ha
    have h2 : (2 : ℝ) ^ (1 - ((k : ℤ) + 1) ^ 2) = 2 / 2 ^ ((k + 1) ^ 2) := by
      rw [zpow_sub₀ two_ne_zero, zpow_one]
      norm_cast
    rwa [h2] at h1
  three h := by
    obtain ⟨a, ha⟩ := h
    rw [joinComplex_eq_discreteJoin] at ha
    exact VanKampen.one_le_of_join hk le_rfl (E := EuclideanSpace ℝ (Fin (2 * k))) (by simp) ha

/-- **Complete complexes in manifolds.** For every `k ≥ 1` there are constants `c' > 0` and `C > 0`
such that the following holds for every manifold `M` of dimension `2k` with finite `H_k(M; ℤ/2)` and
every `n` for which `Δ_n^k` has a homological `ℤ/2`-embedding in `M`.

1. If `n ≥ 3k + 2`, then `β_k(M) ≥ c' n^{k+1}`.
2. If `s = ⌊(n+1)/(k+1)⌋ ≥ (2k+3) 2^{(k+1)^2}`, then `β_k(M) ≥ 2^{-(k+1)^2} s^{k+1}`.
3. `n ≤ C (1 + β_k(M)^{1/(k+1)})`. -/
theorem exists_skeleton_bounds (hk : 1 ≤ k) : ∃ c' C : ℝ, 0 < c' ∧ 0 < C ∧
    ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin (2 * k))) M] [Module.Finite (ZMod 2) (H M k)]
      (n : ℕ) (a : ∀ q, Finset (Fin (n + 1)) → Chain M q),
      IsHomologicalEmbedding
        ((⊤ : PreAbstractSimplicialComplex (Fin (n + 1))).skeleton k) k a →
      (3 * k + 2 ≤ n → c' * (n : ℝ) ^ (k + 1) ≤ Module.finrank (ZMod 2) (H M k)) ∧
      ((2 * k + 3) * 2 ^ ((k + 1) ^ 2) ≤ (n + 1) / (k + 1) →
        1 / 2 ^ ((k + 1) ^ 2) * (((n + 1) / (k + 1) : ℕ) : ℝ) ^ (k + 1) ≤
          Module.finrank (ZMod 2) (H M k)) ∧
      (n : ℝ) ≤ C * (1 + (Module.finrank (ZMod 2) (H M k) : ℝ) ^ ((1 : ℝ) / (k + 1))) := by
  obtain ⟨c', C, hc, hC, h⟩ := skeleton_bounds k
  exact ⟨c', C, hc, hC, fun M _ _ _ _ n a ha => h M (joinBounds_of_manifold hk M) n ⟨a, ha⟩⟩

/-- **Radon and Helly type theorems for manifolds.** For every `k ≥ 1` there is a constant `C' > 0`
such that the following holds for every manifold `M` of dimension `2k` with finite `H_k(M; ℤ/2)` and
every `r ≥ C' (β_k(M) + 1)^{1/(k+1)}`.

1. Let `cl` be a closure operator on `M`, and let `P` be a set of `r` points such that `cl S` is
   `k`-connected for all nonempty `S ⊆ P` with at most `k + 1` points.  Then `P` has disjoint
   nonempty subsets whose closures intersect.
2. Let `A` be a finite family of subsets of `M` such that the intersection of every nonempty proper
   subfamily is empty or `k`-connected.  If every subfamily with fewer than `r` members has a common
   point, then `A` has a common point. -/
theorem exists_radon_bounds (hk : 1 ≤ k) : ∃ C' : ℝ, 0 < C' ∧
    ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin (2 * k))) M] [Module.Finite (ZMod 2) (H M k)]
      (r : ℕ), C' * ((Module.finrank (ZMod 2) (H M k) : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) ≤ r →
    (∀ (cl : ClosureOperator (Set M)) (P : Finset M), P.card = r →
      (∀ S ⊆ P, S.Nonempty → S.card ≤ k + 1 → ConnGE (cl (S : Set M)) k) →
      ∃ P₁ ⊆ P, ∃ P₂ ⊆ P, P₁.Nonempty ∧ P₂.Nonempty ∧ Disjoint P₁ P₂ ∧
        (cl (P₁ : Set M) ∩ cl (P₂ : Set M)).Nonempty) ∧
    ∀ (ι : Type) [Finite ι] (A : ι → Set M),
      (∀ I : Set ι, I.Nonempty → I ≠ univ → (⋂ i ∈ I, A i).Nonempty →
        ConnGE (⋂ i ∈ I, A i : Set M) k) →
      (∀ I : Finset ι, I.card < r → (⋂ i ∈ I, A i).Nonempty) → (⋂ i, A i).Nonempty := by
  obtain ⟨C', hC, h⟩ := radon_bounds k
  exact ⟨C', hC, fun M _ _ _ _ r hr => h M (joinBounds_of_manifold hk M) r hr⟩

/-- **Radon and Helly type theorems for manifolds, homological form.** The version of
`exists_radon_bounds` in which the reduced homology modulo two of the sets is only required to
vanish in the degrees below `k`. -/
theorem exists_radon_bounds_homology (hk : 1 ≤ k) : ∃ C' : ℝ, 0 < C' ∧
    ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin (2 * k))) M] [Module.Finite (ZMod 2) (H M k)]
      (r : ℕ), C' * ((Module.finrank (ZMod 2) (H M k) : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) ≤ r →
    (∀ (cl : ClosureOperator (Set M)) (P : Finset M), P.card = r →
      (∀ S ⊆ P, S.Nonempty → S.card ≤ k + 1 →
        HomologyConnGE (ZMod 2) (cl (S : Set M)) ((k : ℤ) - 1)) →
      ∃ P₁ ⊆ P, ∃ P₂ ⊆ P, P₁.Nonempty ∧ P₂.Nonempty ∧ Disjoint P₁ P₂ ∧
        (cl (P₁ : Set M) ∩ cl (P₂ : Set M)).Nonempty) ∧
    ∀ (ι : Type) [Finite ι] (A : ι → Set M),
      (∀ I : Set ι, I.Nonempty → I ≠ univ → (⋂ i ∈ I, A i).Nonempty →
        HomologyConnGE (ZMod 2) (⋂ i ∈ I, A i : Set M) ((k : ℤ) - 1)) →
      (∀ I : Finset ι, I.card < r → (⋂ i ∈ I, A i).Nonempty) → (⋂ i, A i).Nonempty := by
  obtain ⟨C', hC, h⟩ := radon_bounds_homology k
  exact ⟨C', hC, fun M _ _ _ _ r hr => h M (joinBounds_of_manifold hk M) r hr⟩

end TopComb.Heawood
