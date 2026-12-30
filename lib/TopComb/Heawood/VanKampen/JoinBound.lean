module

public import TopComb.EquivariantDiagonal.ManifoldDiagonal
public import TopComb.Heawood.VanKampen.Join

/-!
# Joins of discrete sets in manifolds

Let `k ≥ 1` and `n ≥ 4`, and let `M` be a topological manifold of dimension `2k` without boundary,
not necessarily compact or connected. If the join `[n]^{*(k+1)}` of `k + 1` copies of the discrete
set with `n` elements has a homological `ℤ/2`-embedding in `M`, then the dimension `β` of
`H_k(M; ℤ/2)` satisfies

`β ≥ 2^{1-(k+1)²} n^{k+1} - (2k+3) n^k`.

This is `TopComb.Heawood.VanKampen.join_bound`. The version
`TopComb.Heawood.VanKampen.join_bound_cardinal` does not assume that `β` is finite. For
`n ≥ (2k+3) 2^{(k+1)²}` the bound is at least `2^{-(k+1)²} n^{k+1}`
(`TopComb.Heawood.VanKampen.join_bound_large`), and there is a constant `c > 0`, depending only on
`k`, with `β ≥ c n^{k+1}` for all `n ≥ 3` (`TopComb.Heawood.VanKampen.exists_join_bound`).
-/

@[expose] public section

noncomputable section

open Finset TopComb TopComb.InvolutionDegree TopComb.EquivariantDiagonal
open scoped BigOperators

namespace TopComb.Heawood.VanKampen

open TopComb.Heawood.Geometric

variable {k m n : ℕ} {M : Type} [TopologicalSpace M]

/-- The rank of a matrix of values of a bilinear form is at most the dimension of the space. -/
theorem rank_gram_le {F H ι : Type} [Field F] [AddCommGroup H] [Module F H] [Fintype ι]
    (β : H →ₗ[F] H →ₗ[F] F) (v : ι → H) :
    ((Matrix.of fun i j ↦ β (v i) (v j)).rank : Cardinal) ≤ Module.rank F H := by
  classical
  let l : (ι → F) →ₗ[F] H := Fintype.linearCombination F v
  let g : H →ₗ[F] (ι → F) := LinearMap.pi fun i ↦ β (v i)
  have h1 : (Matrix.of fun i j ↦ β (v i) (v j)).mulVecLin = g ∘ₗ l := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    change ∑ j, β (v i) (v j) * x j = β (v i) (∑ j, x j • v j)
    rw [map_sum]
    exact sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  rw [Matrix.rank, h1, Module.finrank_eq_rank]
  exact (LinearMap.rank_comp_le_right l g).trans (LinearMap.rank_le_range l)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space M] [ChartedSpace E M]

/-- The equivariant class of the diagonal of a manifold of dimension `m`. -/
theorem exists_isEquivDiagonal (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] (hE : Module.finrank ℝ E = m) (hm : 0 < m) :
    ∃ f : ∀ q, Cochain (M × M) q, IsEquivDiagonal m f := by
  obtain ⟨f, h1, h2, h3⟩ := (isDiagonalCocycle_diagonalCocycle
    (EquivariantDiagonal.exists_isDiagonalCocycle
    (M := M) (E := E) hE hm)).exists_isEquivCocycle hE hm
  exact ⟨f, h1, h2, h3⟩

/-- **The octahedral matrix of a homological `ℤ/2`-embedding of a join.** The matrix of the
intersection numbers `Ω_M(a_*[P], a_*[Q])` of the images of the octahedra in `[m+1]^{*(k+1)}` is
additive in each pair of labels, symmetric, zero on pairs of octahedra without common vertices, and
nontrivial, and its rank is at most the dimension of `H_k(M; ℤ/2)`. -/
theorem octahedral_of_manifold (hk : 1 ≤ k) (hE : Module.finrank ℝ E = 2 * k)
    {a : ∀ q, Finset (Fin (k + 1) × Fin (m + 1)) → Chain M q}
    (ha : IsHomologicalEmbedding (discreteJoin (k + 1) (m + 1)) k a) :
    (OctAdditive (octMatrix a) ∧ (∀ P Q, octMatrix a P Q = octMatrix a Q P) ∧
      (∀ P Q, (∀ j, Geometric.disjoint (P j) (Q j)) → octMatrix a P Q = 0) ∧
        anchoredNontrivial (octMatrix a)) ∧
      ((octMatrix a).rank : Cardinal) ≤ Module.rank (ZMod 2) (H M k) := by
  have hE' : Module.finrank ℝ E = k + k := by omega
  obtain ⟨f, hf⟩ := exists_isEquivDiagonal (M := M) E hE' (by omega)
  refine ⟨octahedral hk hf ha, ?_⟩
  choose c hc using fun P ↦ (octChain_isCyc ha P).exists_isCls
  have h1 := EquivariantDiagonal.exists_isDiagonalCocycle (M := M) (E := E) hE' (by omega)
  have h2 : octMatrix a = Matrix.of fun P Q ↦ intersectionForm M k (c P) (c Q) := by
    ext P Q
    exact (intersectionForm_eq h1 (hc P) (hc Q)).symm
  rw [h2]
  exact rank_gram_le _ c

/-- **Joins in manifolds.** Let `k ≥ 1` and `n ≥ 4`, and let `M` be a manifold of dimension `2k`. If
the join of `k + 1` copies of the discrete set with `n` elements has a homological
`ℤ/2`-embedding in `M`, then `n^{k+1} ≤ 2^{(k+1)²-1} (β + (2k+3) n^k)` for the dimension `β` of
`H_k(M; ℤ/2)`, as cardinal numbers. -/
theorem join_bound_cardinal (hk : 1 ≤ k) (hn : 4 ≤ n) (hE : Module.finrank ℝ E = 2 * k)
    {a : ∀ q, Finset (Fin (k + 1) × Fin n) → Chain M q}
    (ha : IsHomologicalEmbedding (discreteJoin (k + 1) n) k a) :
    ((n ^ (k + 1) : ℕ) : Cardinal) ≤
      2 ^ ((k + 1) ^ 2 - 1) * (Module.rank (ZMod 2) (H M k) + (2 * k + 3) * n ^ k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := octahedral_of_manifold hk hE ha
  have h6 := Main.octahedron_rank_bound (by omega) hk (octMatrix a) h1 h2 h3 h4
  have h7 : ((m + 1) ^ (k + 1) : ℕ) ≤ 2 ^ ((k + 1) ^ 2 - 1) *
      ((octMatrix a).rank + (2 * k + 3) * (m + 1) ^ k) := by
    rwa [show 2 * k + 3 = 2 * (k + 1) + 1 by ring]
  refine (Nat.cast_le.2 h7).trans ?_
  push_cast
  gcongr

/-- **Joins in manifolds.** Let `k ≥ 1` and `n ≥ 4`, and let `M` be a manifold of dimension `2k` for
which `β = dim H_k(M; ℤ/2)` is finite. If the join of `k + 1` copies of the discrete set with `n`
elements has a homological `ℤ/2`-embedding in `M`, then
`β ≥ 2^{1-(k+1)²} n^{k+1} - (2k+3) n^k`. -/
theorem join_bound (hk : 1 ≤ k) (hn : 4 ≤ n) (hE : Module.finrank ℝ E = 2 * k)
    [Module.Finite (ZMod 2) (H M k)] {a : ∀ q, Finset (Fin (k + 1) × Fin n) → Chain M q}
    (ha : IsHomologicalEmbedding (discreteJoin (k + 1) n) k a) :
    (2 : ℝ) ^ (1 - ((k : ℤ) + 1) ^ 2) * n ^ (k + 1) - (2 * k + 3) * n ^ k ≤
      Module.finrank (ZMod 2) (H M k) := by
  have h1 := join_bound_cardinal hk hn hE ha
  rw [← Module.finrank_eq_rank] at h1
  have h2 : (n ^ (k + 1) : ℕ) ≤ 2 ^ ((k + 1) ^ 2 - 1) *
      (Module.finrank (ZMod 2) (H M k) + (2 * k + 3) * n ^ k) := by exact_mod_cast h1
  have h3 : (n : ℝ) ^ (k + 1) ≤ 2 ^ ((k + 1) ^ 2 - 1) *
      (Module.finrank (ZMod 2) (H M k) + (2 * k + 3) * n ^ k) := by exact_mod_cast h2
  have h4 : (2 : ℝ) ^ (1 - ((k : ℤ) + 1) ^ 2) = (2 ^ ((k + 1) ^ 2 - 1))⁻¹ := by
    rw [← zpow_natCast, ← zpow_neg]
    congr 1
    have : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    push_cast [this]
    ring
  rw [h4, sub_le_iff_le_add, inv_mul_le_iff₀ (by positivity)]
  exact h3

/-- For `n ≥ (2k+3) 2^{(k+1)²}` the bound is at least `2^{-(k+1)²} n^{k+1}`. -/
theorem join_bound_large (hk : 1 ≤ k) (hn : (2 * k + 3) * 2 ^ ((k + 1) ^ 2) ≤ n)
    (hE : Module.finrank ℝ E = 2 * k)
    [Module.Finite (ZMod 2) (H M k)] {a : ∀ q, Finset (Fin (k + 1) × Fin n) → Chain M q}
    (ha : IsHomologicalEmbedding (discreteJoin (k + 1) n) k a) :
    ((2 : ℝ) ^ ((k + 1) ^ 2))⁻¹ * n ^ (k + 1) ≤ Module.finrank (ZMod 2) (H M k) := by
  have h0 : 1 ≤ 2 ^ ((k + 1) ^ 2) := Nat.one_le_two_pow
  have h1 := join_bound hk (by nlinarith) hE ha
  have h2 : (2 : ℝ) ^ (1 - ((k : ℤ) + 1) ^ 2) = 2 * (2 ^ ((k + 1) ^ 2))⁻¹ := by
    rw [zpow_sub₀ two_ne_zero, zpow_one, div_eq_mul_inv]
    norm_cast
  have h3 : ((2 * k + 3) * 2 ^ ((k + 1) ^ 2) : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : ((2 : ℝ) * k + 3) * n ^ k ≤ (2 ^ ((k + 1) ^ 2))⁻¹ * n ^ (k + 1) := by
    rw [le_inv_mul_iff₀ (by positivity)]
    calc _ = (n : ℝ) ^ k * ((2 * k + 3) * 2 ^ ((k + 1) ^ 2)) := by ring
      _ ≤ (n : ℝ) ^ k * n := by gcongr
      _ = _ := (pow_succ _ _).symm
  rw [h2] at h1
  linarith

/-- If the join of `k + 1` copies of the discrete set with `n ≥ 3` elements has a homological
`ℤ/2`-embedding in `M`, then `H_k(M; ℤ/2) ≠ 0`. -/
theorem one_le_of_join (hk : 1 ≤ k) (hn : 3 ≤ n) (hE : Module.finrank ℝ E = 2 * k)
    [Module.Finite (ZMod 2) (H M k)] {a : ∀ q, Finset (Fin (k + 1) × Fin n) → Chain M q}
    (ha : IsHomologicalEmbedding (discreteJoin (k + 1) n) k a) :
    1 ≤ Module.finrank (ZMod 2) (H M k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := octahedral_of_manifold hk hE ha
  rw [← Module.finrank_eq_rank, Nat.cast_le] at h5
  refine le_trans ?_ h5
  rw [Nat.one_le_iff_ne_zero]
  intro h6
  have h7 : octMatrix a = 0 := by
    have h8 : (octMatrix a).mulVecLin = 0 :=
      LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h6)
    ext P Q
    have h9 := congrFun (LinearMap.congr_fun h8 (Pi.single Q 1)) P
    rwa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at h9
  have h8 := h4 0 (fun _ ↦ ⟨0, by omega⟩) (fun _ ↦ ⟨1, by omega⟩) (fun _ ↦ by simp)
  rw [h7] at h8
  simp at h8

/-- **The order of growth.** For every `k ≥ 1` there is a constant `c > 0` such that
`dim H_k(M; ℤ/2) ≥ c n^{k+1}` for all `n ≥ 3` and all manifolds `M` of dimension `2k` with
finite-dimensional `H_k(M; ℤ/2)` in which the join of `k + 1` copies of the discrete set with `n`
elements has a homological `ℤ/2`-embedding. -/
theorem exists_join_bound (hk : 1 ≤ k) : ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ), 3 ≤ n → ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin (2 * k))) M] [Module.Finite (ZMod 2) (H M k)]
      (a : ∀ q, Finset (Fin (k + 1) × Fin n) → Chain M q),
        IsHomologicalEmbedding (discreteJoin (k + 1) n) k a →
          c * n ^ (k + 1) ≤ Module.finrank (ZMod 2) (H M k) := by
  let N : ℕ := (2 * k + 3) * 2 ^ ((k + 1) ^ 2)
  have hN : 0 < N := by positivity
  refine ⟨min ((2 : ℝ) ^ ((k + 1) ^ 2))⁻¹ ((N : ℝ) ^ (k + 1))⁻¹, by positivity, ?_⟩
  intro n hn M _ _ _ _ a ha
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * k))) = 2 * k := by simp
  rcases le_total N n with h | h
  · refine le_trans ?_ (join_bound_large hk h hE ha)
    gcongr
    exact min_le_left _ _
  · have h1 : (1 : ℝ) ≤ Module.finrank (ZMod 2) (H M k) := by
      exact_mod_cast one_le_of_join hk hn hE ha
    refine le_trans ?_ h1
    calc _ ≤ ((N : ℝ) ^ (k + 1))⁻¹ * (N : ℝ) ^ (k + 1) := by
          gcongr
          exact min_le_right _ _
      _ = 1 := inv_mul_cancel₀ (by positivity)

end TopComb.Heawood.VanKampen
