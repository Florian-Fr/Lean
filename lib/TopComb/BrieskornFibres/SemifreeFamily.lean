module

public import TopComb.BrieskornFibres.CircleFillings
public import TopComb.BrieskornFibres.FillingSigns
public import TopComb.Connectivity.Bridge

@[expose] public section

/-!
# Semifree circle actions on homotopy spheres

For `k, j ≥ 1` let `V_{k,j}^r` be the compact fibre of
`x₀³ + x₁^{6j - 1} + x₂² + ⋯ + x_{2k}² + ∑ (zᵢ² + wᵢ²)` with `r` pairs `(zᵢ, wᵢ)`, a manifold of
dimension `4n`, `n = k + r`. The circle rotates the pairs. The action is semifree, its fixed set is
the fibre `V_{k,j}^0` of dimension `4k`, and the fixed set of `∂V_{k,j}^r` is `∂V_{k,j}^0`.

* `TopComb.BrieskornFibres.exists_semifree_fillings`: `V_{k,j}^r` is a parallelizable, highly
  connected, oriented equivariant filling of its boundary with the index `8j`, and so is its fixed
  set.
* `TopComb.BrieskornFibres.nonempty_homeomorph_sphere_family`: for `n ≥ 2` the manifold `∂V_{k,j}^r`
  is homeomorphic to `S^{4n - 1}`.
* `TopComb.BrieskornFibres.semifree_actions_on_homotopy_spheres`,
  `TopComb.BrieskornFibres.eq_of_equivariant_diffeomorph`: for `r ≥ 1` the circle actions on the
  homotopy spheres `∂V_{k,j}^r`, `j ≥ 1`, are pairwise not equivariantly diffeomorphic. So there are
  infinitely many distinct semifree circle actions on homotopy spheres of dimension `4n - 1` with a
  fixed set of dimension `4k - 1`, for all `1 ≤ k < n` (Bredon, *Introduction to Compact
  Transformation Groups*, pp. 351–352).
-/

noncomputable section

open Set Function Topology TopologicalSpace Module TauCeti
open TopComb.FramedManifolds TopComb.Brieskorn Manifold

open scoped Manifold ContDiff

namespace TopComb.BrieskornFibres

/-! ### Points that are not fixed -/

section Nontrivial

variable {κ : Type} [Fintype κ] [DecidableEq κ] {a : κ → ℕ} {r : ℕ}

/-- **The circle action on the Brieskorn manifold is not trivial** if at least one pair of
coordinates is rotated. -/
theorem CircleBoundary.exists_smul_ne (ha : ∀ k, a k ≠ 0) (hr : 0 < r) :
    ∃ (c : Circle) (x : CircleBoundary a r), c • x ≠ x := by
  let i₀ : Fin r := ⟨0, hr⟩
  let s : ℂ := ((√2)⁻¹ : ℝ)
  have hs : ‖s‖ ^ 2 = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt zero_le_two]
    norm_num
  let y : Coord κ r := WithLp.toLp 2 (Sum.elim (fun _ => 0) fun p =>
    if p.1 = i₀ then (if p.2 = 0 then s else s * Complex.I) else 0)
  have h₀ (i : Fin r) : y (.inr (i, 0)) = if i = i₀ then s else 0 := by simp [y]
  have h₁ (i : Fin r) : y (.inr (i, 1)) = if i = i₀ then s * Complex.I else 0 := by simp [y]
  have hn : ‖y‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, sum_coord,
      Finset.sum_eq_zero fun k _ => by simp [y], zero_add, Finset.sum_eq_single i₀ (fun i _ hi => by
        simp [h₀, h₁, hi]) (fun h => absurd (Finset.mem_univ _) h), h₀, h₁, ite_eq_left rfl,
      ite_eq_left rfl, norm_mul, Complex.norm_I, mul_one, hs]
    norm_num
  have hp : poly (pairExp r a) y = 0 := by
    rw [poly, sum_coord, Finset.sum_eq_zero fun k _ => by simp [y, pairExp, ha k], zero_add]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [h₀, h₁]
    change _ ^ 2 + _ ^ 2 = (0 : ℂ)
    split_ifs
    · rw [mul_pow, Complex.I_sq]
      ring
    · ring
  by_contra! H
  have h₃ := mem_fixedPoints_iff.1 (fun c => H c ⟨y, hn, hp⟩) (i₀, 0)
  change y _ = 0 at h₃
  rw [h₀, ite_eq_left rfl] at h₃
  rw [h₃] at hs
  norm_num at hs

end Nontrivial

/-! ### The family -/

/-- **The exponents** `(3, 6j - 1, 2, …, 2)` with `2k - 1` entries `2`. -/
def familyExp (k j : ℕ) (i : Fin (2 * k + 1)) : ℕ :=
  if i.1 = 0 then 3 else if i.1 = 1 then 6 * j - 1 else 2

variable {k j r d d' : ℕ} [hj : NeZero j]

theorem two_le_familyExp (i : Fin (2 * k + 1)) : 2 ≤ familyExp k j i := by
  have := Nat.pos_of_ne_zero hj.ne
  unfold familyExp
  split_ifs <;> omega

instance (i : Fin (2 * k + 1)) : NeZero (familyExp k j i) :=
  ⟨(two_pos.trans_le (two_le_familyExp i)).ne'⟩

/-- **The dimension** of `∂V_{k,j}^r` is `4(k + r) - 1`. -/
theorem fact_family (h : d + 1 = 4 * (k + r)) :
    Fact (2 * Fintype.card (Fin (2 * k + 1) ⊕ Fin r × Fin 2) = d + 3) :=
  ⟨by rw [card_coord, Fintype.card_fin]; omega⟩

variable (k j) in
omit hj in
/-- The values of the exponents of the family. -/
theorem exists_familyExp (hk : 1 ≤ k) (hj : j ≠ 0) : ∃ u v : Fin (2 * k + 1), u ≠ v ∧
    familyExp k j u = 3 ∧ familyExp k j v + 1 = 6 * j ∧
      ∀ i, i ≠ u → i ≠ v → familyExp k j i = 2 := by
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, rfl, ?_, fun i h₀ h₁ => ?_⟩
  · change 6 * j - 1 + 1 = _
    omega
  · have h₀' : i.1 ≠ 0 := fun h => h₀ (Fin.ext h)
    have h₁' : i.1 ≠ 1 := fun h => h₁ (Fin.ext h)
    rw [familyExp, ite_eq_right h₀', ite_eq_right h₁']

section Family

variable [hd : Fact (2 * Fintype.card (Fin (2 * k + 1) ⊕ Fin r × Fin 2) = d + 3)]

/-- **The fibres are parallelizable.** -/
theorem isParallelizable_family (hk : 1 ≤ k) :
    IsParallelizable (𝓡∂ (d + 1)) (CircleFibre (familyExp k j) r) := by
  refine CircleFibre.isParallelizable two_le_familyExp (i := .inl ⟨2, by omega⟩) ?_
  rfl

omit hd in
/-- **The fibres are highly connected**: the fibre of dimension `4n` is `(2n - 1)`-connected. -/
theorem isNConnected_family (hk : 1 ≤ k) :
    IsNConnected (2 * (k + r) - 1) (CircleFibre (familyExp k j) r) := by
  obtain ⟨u, v, huv, -, -, h₂⟩ := exists_familyExp k j hk hj.ne
  have := fact_family (k := k) (r := r) (d := 4 * (k + r) - 1) (by omega)
  exact isConnBelow_succ_iff_isNConnected'.1 (CircleFibre.isConnBelow
    (d := 4 * (k + r) - 1) (m := 2 * (k + r) - 1) (by rw [Fintype.card_fin]; omega) huv h₂)

/-- **The boundaries of the fibres are homotopy spheres**: for `n = k + r ≥ 2` the manifold
`∂V_{k,j}^r` is homeomorphic to `S^{4n - 1}`. -/
theorem nonempty_homeomorph_sphere_family (hk : 1 ≤ k) (h : 2 ≤ k + r) :
    Nonempty (CircleBoundary (familyExp k j) r ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  obtain ⟨u, v, huv, hu, hv, h₂⟩ := exists_familyExp k j hk hj.ne
  have := hd.out
  rw [card_coord, Fintype.card_fin] at this
  exact CircleBoundary.nonempty_homeomorph_sphere huv hu hv h₂ (by omega)

/-- **The fibres are fillings with the index `8j`.** -/
theorem exists_isCircleFilling_family {n : ℕ} (hk : 1 ≤ k) (hn : d + 1 = 4 * n) :
    ∃ (o : HomologicalOrientation (CircleBoundary (familyExp k j) r)
        (EuclideanSpace ℝ (Fin d)) d)
      (w : PairHomology (CircleFibre (familyExp k j) r)
        ((𝓡∂ (d + 1)).boundary (CircleFibre (familyExp k j) r)) (d + 1)),
      IsCircleFilling o circleIncl w ∧ fillingIndex hn w = 8 * j := by
  obtain ⟨u, v, huv, hu, hv, h₂⟩ := exists_familyExp k j hk hj.ne
  exact exists_isCircleFilling hn huv hu hv h₂

/-- **Semifree circle actions with parallelizable fillings.** Let `k, j ≥ 1`, `n = k + r`, let `V`
be the compact fibre of `x₀³ + x₁^{6j - 1} + x₂² + ⋯ + x_{2k}² + ∑ (zᵢ² + wᵢ²)` with the rotation of
the `r` pairs `(zᵢ, wᵢ)`, and let `V'` be the fibre without the pairs.

* The circle acts semifreely on `V`, and the fixed sets of `V` and `∂V` are the images of `V'` and
  `∂V'` under smooth embeddings.
* `V` and `V'` are parallelizable, `V` is `(2n - 1)`-connected and `V'` is `(2k - 1)`-connected.
* With suitable orientations `V` and `V'` are oriented fillings of `∂V` and `∂V'` with the index
  `8j`. -/
theorem exists_semifree_fillings {n : ℕ}
    [hd' : Fact (2 * Fintype.card (Fin (2 * k + 1) ⊕ Fin 0 × Fin 2) = d' + 3)]
    (hk : 1 ≤ k) (hn : d + 1 = 4 * n) (hk' : d' + 1 = 4 * k) :
    (∀ (c : Circle) (x : CircleFibre (familyExp k j) r), c • x = x →
        c = 1 ∨ x ∈ MulAction.fixedPoints Circle (CircleFibre (familyExp k j) r)) ∧
    IsClosedEmbedding (CircleFibre.fixedIncl r : CircleFibre (familyExp k j) 0 → _) ∧
    ContMDiff (𝓡∂ (d' + 1)) (𝓡∂ (d + 1)) ∞
      (CircleFibre.fixedIncl r : CircleFibre (familyExp k j) 0 → _) ∧
    (∀ x, Injective (mfderiv (𝓡∂ (d' + 1)) (𝓡∂ (d + 1))
      (CircleFibre.fixedIncl r : CircleFibre (familyExp k j) 0 → _) x)) ∧
    range (CircleFibre.fixedIncl r) =
      MulAction.fixedPoints Circle (CircleFibre (familyExp k j) r) ∧
    IsSmoothEmbedding (𝓡 d') (𝓡 d) ∞
      (CircleBoundary.fixedIncl r : CircleBoundary (familyExp k j) 0 → _) ∧
    range (CircleBoundary.fixedIncl r) =
      MulAction.fixedPoints Circle (CircleBoundary (familyExp k j) r) ∧
    IsParallelizable (𝓡∂ (d + 1)) (CircleFibre (familyExp k j) r) ∧
    IsParallelizable (𝓡∂ (d' + 1)) (CircleFibre (familyExp k j) 0) ∧
    IsNConnected (2 * n - 1) (CircleFibre (familyExp k j) r) ∧
    IsNConnected (2 * k - 1) (CircleFibre (familyExp k j) 0) ∧
    (∃ (o : HomologicalOrientation (CircleBoundary (familyExp k j) r)
        (EuclideanSpace ℝ (Fin d)) d)
      (w : PairHomology (CircleFibre (familyExp k j) r)
        ((𝓡∂ (d + 1)).boundary (CircleFibre (familyExp k j) r)) (d + 1)),
      IsCircleFilling o circleIncl w ∧ fillingIndex hn w = 8 * j) ∧
    ∃ (o : HomologicalOrientation (CircleBoundary (familyExp k j) 0)
        (EuclideanSpace ℝ (Fin d')) d')
      (w : PairHomology (CircleFibre (familyExp k j) 0)
        ((𝓡∂ (d' + 1)).boundary (CircleFibre (familyExp k j) 0)) (d' + 1)),
      IsCircleFilling o circleIncl w ∧ fillingIndex hk' w = 8 * j := by
  have h := hd.out
  rw [card_coord, Fintype.card_fin] at h
  obtain rfl : n = k + r := by omega
  exact ⟨fun _ _ => CircleFibre.eq_one_or_mem_fixedPoints,
    CircleFibre.continuous_fixedIncl.isClosedEmbedding CircleFibre.injective_fixedIncl,
    CircleFibre.contMDiff_fixedIncl, CircleFibre.injective_mfderiv_fixedIncl,
    CircleFibre.range_fixedIncl,
    CircleBoundary.isSmoothEmbedding_fixedIncl, CircleBoundary.range_fixedIncl,
    isParallelizable_family hk, isParallelizable_family hk, isNConnected_family hk,
    isNConnected_family (r := 0) hk, exists_isCircleFilling_family hk hn,
    exists_isCircleFilling_family hk hk'⟩

/-- **Infinitely many distinct semifree circle actions on homotopy spheres.** Let `k, r ≥ 1` and
`n = k + r`. If there is an equivariant diffeomorphism between the circle actions on the homotopy
spheres `∂V_{k,j}^r` and `∂V_{k,j'}^r` of dimension `4n - 1`, then `j = j'`: by Theorem VI.9.4 it
gives `8j = ±8j'` (Bredon, *Introduction to Compact Transformation Groups*, pp. 351–352). -/
theorem eq_of_equivariant_diffeomorph {j' : ℕ} [NeZero j'] (hk : 1 ≤ k) (hr : 1 ≤ r)
    (φ : CircleBoundary (familyExp k j) r ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ CircleBoundary (familyExp k j') r)
    (hφ : ∀ (c : Circle) (x : CircleBoundary (familyExp k j) r), φ (c • x) = c • φ x) :
    j = j' := by
  have h := hd.out
  rw [card_coord, Fintype.card_fin] at h
  have hn : d + 1 = 4 * (k + r) := by omega
  obtain ⟨o, w, hw, hi⟩ := exists_isCircleFilling_family (k := k) (j := j) (r := r) hk hn
  obtain ⟨o', w', hw', hi'⟩ := exists_isCircleFilling_family (k := k) (j := j') (r := r) hk hn
  obtain ⟨e⟩ := nonempty_homeomorph_sphere_family (k := k) (j := j) (r := r) (d := d) hk (by omega)
  have := fillingIndex_eq_or_eq_neg hn ⟨e.toHomotopyEquiv⟩ o o'
    (CircleBoundary.exists_smul_ne (fun i => NeZero.ne _) hr) φ hφ hw hw'
    (isParallelizable_family hk) (isParallelizable_family hk)
  have h₁ := Nat.pos_of_ne_zero hj.ne
  rw [hi, hi'] at this
  omega

end Family

omit hj in
/-- **Semifree circle actions on homotopy spheres.** For `1 ≤ k < n = k + r` the manifolds
`S_j = ∂V_{k,j}^r`, `j ≥ 1`, of dimension `4n - 1` are homeomorphic to the sphere. The smooth circle
action on `S_j` is semifree and not trivial, and its fixed set is the image of the smooth manifold
`∂V_{k,j}^0` of dimension `4k - 1`. For `j ≠ j'` there is no equivariant diffeomorphism
`S_j ≅ S_{j'}`. -/
theorem semifree_actions_on_homotopy_spheres
    [hd : Fact (2 * Fintype.card (Fin (2 * k + 1) ⊕ Fin r × Fin 2) = d + 3)]
    [hd' : Fact (2 * Fintype.card (Fin (2 * k + 1) ⊕ Fin 0 × Fin 2) = d' + 3)]
    (hk : 1 ≤ k) (hr : 1 ≤ r) :
    (∀ (j : ℕ) [NeZero j],
      Nonempty (CircleBoundary (familyExp k j) r ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧
      (∀ (c : Circle) (x : CircleBoundary (familyExp k j) r), c • x = x →
        c = 1 ∨ x ∈ MulAction.fixedPoints Circle (CircleBoundary (familyExp k j) r)) ∧
      (∃ (c : Circle) (x : CircleBoundary (familyExp k j) r), c • x ≠ x) ∧
      IsSmoothEmbedding (𝓡 d') (𝓡 d) ∞
        (CircleBoundary.fixedIncl r : CircleBoundary (familyExp k j) 0 → _) ∧
      range (CircleBoundary.fixedIncl r) =
        MulAction.fixedPoints Circle (CircleBoundary (familyExp k j) r)) ∧
    ∀ (j j' : ℕ) [NeZero j] [NeZero j'],
      (∃ φ : CircleBoundary (familyExp k j) r ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ CircleBoundary (familyExp k j') r,
        ∀ (c : Circle) (x : CircleBoundary (familyExp k j) r), φ (c • x) = c • φ x) → j = j' :=
  ⟨fun _ _ => ⟨nonempty_homeomorph_sphere_family hk (by omega),
    fun _ _ => CircleBoundary.eq_one_or_mem_fixedPoints,
    CircleBoundary.exists_smul_ne (fun _ => NeZero.ne _) hr,
    CircleBoundary.isSmoothEmbedding_fixedIncl, CircleBoundary.range_fixedIncl⟩,
    fun _ _ _ _ ⟨φ, hφ⟩ => eq_of_equivariant_diffeomorph hk hr φ hφ⟩

end TopComb.BrieskornFibres
