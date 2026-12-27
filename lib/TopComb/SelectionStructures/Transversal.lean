module

public import TopComb.SelectionStructures.CarrierMap
public import TopComb.CenterTransversal.CommonProjection
public import TopComb.TransformationGroups.ProjectiveManifolds.GrassmannAtlas
public import TopComb.Dimension.ManifoldDimension
public import TopComb.Dimension.NerveMap
public import TopComb.Polytope.Surjective
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Transversals to convex sets and selection structures

Let `F w`, `w ∈ W`, be a finite family of compact convex sets in a real inner product space `E` of
dimension `d`, let `0 ≤ r ≤ k < d`, and let `(K, L)` be an `N`-admissible selection structure on `W`
with `N = (d - k) (r + 1)`.

* `ModelsDependencies 𝕜 m K F φ`: the map `φ : W → 𝕜ʳ` models the systems of `m` affine dependencies
  of the sets `F w` on the facets of `K`. The definition is stated for `𝕜 = ℝ` and `𝕜 = ℂ`.
* `IsSelectionStructure.exists_transversal`, a theorem of Goodman–Pollack type: if a map `φ` models
  the `(d - k)`-dependencies, then there are a set `W'` with `W \ W' ∉ L` and an affine subspace of
  dimension `k` that meets all sets `F w`, `w ∈ W'`.

This is the real case of Theorem 17 of P. Soberón, *KKM theorems and discrete geometry beyond
matroids*, arXiv:2606.16832. The condition on dependencies is that of D. McGinnis and N. Sadovek.

The proof here uses the Grassmannian `G` of the subspaces of dimension `m = d - k` of a fixed
subspace `ℝⁿ` of `E × ℝ`, `n = m + r + 1`. It is a compact manifold of dimension `m (r + 1) = N`.
A subspace `V ∈ G` gives the affine subspace of the points `q` with `(q, 1)` orthogonal to `V`. If
the statement does not hold, then for every `V` the sets `F w` that do not meet it are those of a
member of `L`, and for each of them there is a vector `z ∈ V` with positive inner products with all
`(q, 1)`, `q ∈ F w`. The weights of `IsSelectionStructure.exists_weights` combine these vectors to
`r + 1` vector fields on `G`, with the coordinates of `(φ w, 1)` as coefficients. Their projections
to `V` have a common zero (`CenterTransversal.exists_starProjection_eq_zero`). It gives `m` affine
dependencies of the points `φ w`, and the condition on dependencies contradicts the positivity
(`ModelsDependencies.not_forall_pos`).
-/

@[expose] public section

noncomputable section

open Module Set Topology TauCeti TauCeti.finiteGrassmannian
open scoped InnerProductSpace

namespace TopComb.SelectionStructures

/-! ### The dimension of Grassmannians -/

section Grassmannian

variable (𝕜 : Type*) [RCLike 𝕜] (k m : ℕ)

/-- Every point of the Grassmannian of the `k`-dimensional subspaces of `𝕜ᵏ⁺ᵐ` has a neighborhood
homeomorphic to a real vector space of dimension `k m · dim 𝕜`. -/
theorem isLocallyEuclideanAt_finiteGrassmannian (V : finiteGrassmannian 𝕜 k (k + m)) :
    IsLocallyEuclideanAt V (k * m * finrank ℝ 𝕜) := by
  obtain ⟨e, A, rfl⟩ := exists_mem_range_coordPlane V
  have h := (isLocallyEuclideanAt_finiteDimensional A).map
    (isOpenEmbedding_coordPlane e)
  have hd : finrank ℝ (Fin k → Fin m → 𝕜) = k * m * finrank ℝ 𝕜 := by
    simp [finrank_pi_fintype, mul_assoc]
  rwa [hd] at h

/-- The Grassmannian of the `k`-dimensional subspaces of `𝕜ᵏ⁺ᵐ` has covering dimension at most
`k m · dim 𝕜`. -/
theorem hasCoveringDimLE_finiteGrassmannian :
    HasCoveringDimLE (finiteGrassmannian 𝕜 k (k + m)) (k * m * finrank ℝ 𝕜) := by
  have h := isLocallyEuclideanAt_finiteGrassmannian 𝕜 k m
  have := (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
    fun V => ⟨_, h V⟩).1
  exact coveringDim_le_iff.1
    (coveringDim_le_of_forall_isLocallyEuclideanAt fun V => ⟨_, le_rfl, h V⟩)

end Grassmannian

/-! ### The condition on dependencies -/

section Dependencies

variable {W : Type*} (𝕜 : Type*) [RCLike 𝕜] {r : ℕ}

/-- **Maps that model dependencies** (Definition 5 of arXiv:2606.16832). The map `φ : W → 𝕜ʳ` models
the `(m, K, 𝕜)`-dependencies of the family `F w`, `w ∈ W`, if for every facet `B` of `K` and every
system of `m` affine dependencies `a j`, `j < m`, of the points `φ w`, `w ∈ B`, that is not trivial,
there are real numbers `l w ≥ 0` and points `q w ∈ F w` such that the products `l w * a j w` are
affine dependencies of the points `q w` that are not all trivial. -/
def ModelsDependencies {E : Type*} [AddCommGroup E] [Module 𝕜 E] (m : ℕ)
    (K : PreAbstractSimplicialComplex W) (F : W → Set E) (φ : W → Fin r → 𝕜) : Prop :=
  ∀ B, Maximal (· ∈ K.faces) B → ∀ a : Fin m → W → 𝕜, (∃ j, ∃ w ∈ B, a j w ≠ 0) →
    (∀ j, ∑ w ∈ B, a j w = 0) → (∀ j, ∑ w ∈ B, a j w • φ w = 0) →
    ∃ (l : W → ℝ) (q : W → E), (∀ w ∈ B, 0 ≤ l w) ∧ (∀ w ∈ B, q w ∈ F w) ∧
      (∃ j, ∃ w ∈ B, (l w : 𝕜) * a j w ≠ 0) ∧ (∀ j, ∑ w ∈ B, (l w : 𝕜) * a j w = 0) ∧
      ∀ j, ∑ w ∈ B, ((l w : 𝕜) * a j w) • q w = 0

variable {𝕜} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **The condition on dependencies and positivity.** Let `φ` model the `(m, K, 𝕜)`-dependencies of
the sets `F w ⊆ E`, let `I` be contained in a facet of `K`, and let `V` be a subspace of `E × 𝕜` of
dimension `m`. Let `u w`, `w ∈ I`, be nonzero vectors in `V` and `t w > 0` numbers such that
`∑ t w • u w = 0` and `∑ t w * conj (φ w i) • u w = 0` for all `i`. Then the real parts of the inner
products of `u w` and `(q, 1)` are not all positive for `w ∈ I` and `q ∈ F w`. -/
theorem ModelsDependencies.not_forall_pos {m : ℕ}
    {K : PreAbstractSimplicialComplex W} {F : W → Set E} {φ : W → Fin r → 𝕜}
    (hφ : ModelsDependencies 𝕜 m K F φ) {I B : Finset W} (hI : I.Nonempty)
    (hB : Maximal (· ∈ K.faces) B) (hIB : I ⊆ B) (V : Submodule 𝕜 (WithLp 2 (E × 𝕜)))
    [FiniteDimensional 𝕜 V] (hV : finrank 𝕜 V = m) {t : W → ℝ} (ht : ∀ w ∈ I, 0 < t w)
    {u : W → WithLp 2 (E × 𝕜)} (huV : ∀ w ∈ I, u w ∈ V) (hu0 : ∀ w ∈ I, u w ≠ 0)
    (h1 : ∑ w ∈ I, (t w : 𝕜) • u w = 0)
    (h2 : ∀ i, ∑ w ∈ I, ((t w : 𝕜) * starRingEnd 𝕜 (φ w i)) • u w = 0) :
    ¬ ∀ w ∈ I, ∀ q ∈ F w, 0 < RCLike.re ⟪u w, WithLp.toLp 2 (q, (1 : 𝕜))⟫_𝕜 := by
  classical
  intro hpos
  let b : OrthonormalBasis (Fin m) 𝕜 V := (stdOrthonormalBasis 𝕜 V).reindex (finCongr hV)
  -- expansion in the basis `b`
  have hexp : ∀ w ∈ I, ∀ y, ∑ j, ⟪u w, (b j : WithLp 2 (E × 𝕜))⟫_𝕜 * ⟪(b j : WithLp 2 (E × 𝕜)), y⟫_𝕜
      = ⟪u w, y⟫_𝕜 := by
    intro w hw y
    have h := congrArg (Submodule.subtype V) (b.sum_repr' ⟨u w, huV w hw⟩)
    simp only [map_sum, map_smul, Submodule.subtype_apply, Submodule.coe_inner] at h
    conv_rhs => rw [← h]
    rw [sum_inner]
    exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_left, inner_conj_symm]
  let a : Fin m → W → 𝕜 := fun j w => if w ∈ I then (t w : 𝕜) * ⟪u w, b j⟫_𝕜 else 0
  have ha : ∀ j, ∀ w ∈ I, a j w = (t w : 𝕜) * ⟪u w, b j⟫_𝕜 := fun j w hw => by simp [a, hw]
  have c1 : ∃ j, ∃ w ∈ B, a j w ≠ 0 := by
    obtain ⟨w, hw⟩ := hI
    by_contra hcon
    push Not at hcon
    refine hu0 w hw (inner_self_eq_zero (𝕜 := 𝕜).1 ?_)
    rw [← hexp w hw]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h := hcon j w (hIB hw)
    rw [ha j w hw] at h
    have ht0 : (t w : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 (ht w hw).ne'
    rw [(mul_eq_zero.1 h).resolve_left ht0, zero_mul]
  have c2 : ∀ j, ∑ w ∈ B, a j w = 0 := by
    intro j
    rw [← Finset.sum_subset hIB fun w _ hw => by simp [a, hw]]
    have h := congrArg (fun y => ⟪y, (b j : WithLp 2 (E × 𝕜))⟫_𝕜) h1
    simp only [sum_inner, inner_smul_left, inner_zero_left, RCLike.conj_ofReal] at h
    rw [← h]
    exact Finset.sum_congr rfl fun w hw => ha j w hw
  have c3 : ∀ j, ∑ w ∈ B, a j w • φ w = 0 := by
    intro j
    funext i
    rw [Finset.sum_apply, ← Finset.sum_subset hIB fun w _ hw => by simp [a, hw], Pi.zero_apply]
    have h := congrArg (fun y => ⟪y, (b j : WithLp 2 (E × 𝕜))⟫_𝕜) (h2 i)
    simp only [sum_inner, inner_smul_left, inner_zero_left, map_mul, RCLike.conj_ofReal,
      RCLike.conj_conj] at h
    rw [← h]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Pi.smul_apply, ha j w hw, smul_eq_mul]
    ring
  obtain ⟨l, q, hl, hq, ⟨j₀, w₀, hw₀, hne⟩, hl1, hl2⟩ := hφ B hB a c1 c2 c3
  have hw₀I : w₀ ∈ I := by
    by_contra h
    exact hne (by simp [a, h])
  -- the inner products with the points `(q w, 1)`
  have key : ∑ w ∈ I, l w * t w * RCLike.re ⟪u w, WithLp.toLp 2 (q w, (1 : 𝕜))⟫_𝕜 = 0 := by
    have hj : ∀ j, ∑ w ∈ I, ((l w : 𝕜) * a j w) • (WithLp.toLp 2 (q w, (1 : 𝕜)) :
        WithLp 2 (E × 𝕜)) = 0 := by
      intro j
      rw [Finset.sum_subset hIB fun w _ hw => by simp [a, hw]]
      have e : ∀ w, ((l w : 𝕜) * a j w) • (WithLp.toLp 2 (q w, (1 : 𝕜)) : WithLp 2 (E × 𝕜)) =
          (WithLp.linearEquiv 2 𝕜 (E × 𝕜)).symm
            (((l w : 𝕜) * a j w) • q w, (l w : 𝕜) * a j w) := fun w => by
        rw [show (((l w : 𝕜) * a j w) • q w, (l w : 𝕜) * a j w) =
          ((l w : 𝕜) * a j w) • (q w, (1 : 𝕜)) by simp [Prod.smul_mk], map_smul]
        rfl
      simp_rw [e]
      rw [← map_sum, ← prod_mk_sum, hl1 j, hl2 j]
      exact map_zero _
    have h0 : ∑ j, ⟪(b j : WithLp 2 (E × 𝕜)), ∑ w ∈ I, ((l w : 𝕜) * a j w) •
        (WithLp.toLp 2 (q w, (1 : 𝕜)) : WithLp 2 (E × 𝕜))⟫_𝕜 = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hj j, inner_zero_right]
    simp_rw [inner_sum, inner_smul_right] at h0
    rw [Finset.sum_comm] at h0
    have h3 : ∑ w ∈ I, ((l w * t w : ℝ) : 𝕜) * ⟪u w, WithLp.toLp 2 (q w, (1 : 𝕜))⟫_𝕜 = 0 := by
      rw [← h0]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [← hexp w hw, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ha j w hw]
      push_cast
      ring
    have h4 := congrArg RCLike.re h3
    simpa only [map_sum, RCLike.re_ofReal_mul, map_zero] using h4
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun w hw => mul_nonneg
    (mul_nonneg (hl w (hIB hw)) (ht w hw).le) (hpos w hw _ (hq w (hIB hw))).le).1 key w₀ hw₀I
  have hl0 : l w₀ = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact (mul_eq_zero.1 h).resolve_right (ht w₀ hw₀I).ne'
    · exact absurd h (hpos w₀ hw₀I _ (hq w₀ hw₀)).ne'
  exact hne (by simp [hl0])

/-- The points `q` of `E` with `(q, 1) ∈ M` form an affine subspace of dimension `k` if `M` has
dimension `k + 1` and there is such a point. -/
theorem exists_affineSubspace_mem_iff [FiniteDimensional 𝕜 E] {k : ℕ}
    (M : Submodule 𝕜 (WithLp 2 (E × 𝕜))) (hM : finrank 𝕜 M = k + 1) {q₀ : E}
    (hq₀ : WithLp.toLp 2 (q₀, (1 : 𝕜)) ∈ M) :
    ∃ A : AffineSubspace 𝕜 E, finrank 𝕜 A.direction = k ∧
      ∀ q, q ∈ A ↔ WithLp.toLp 2 (q, (1 : 𝕜)) ∈ M := by
  let e : (E × 𝕜) ≃ₗ[𝕜] WithLp 2 (E × 𝕜) := (WithLp.linearEquiv 2 𝕜 (E × 𝕜)).symm
  let D : Submodule 𝕜 E := M.comap (e.toLinearMap ∘ₗ LinearMap.inl 𝕜 E 𝕜)
  let s : M →ₗ[𝕜] 𝕜 := (LinearMap.snd 𝕜 E 𝕜 ∘ₗ e.symm.toLinearMap) ∘ₗ M.subtype
  have hs : LinearMap.range s = ⊤ := by
    refine LinearMap.range_eq_top.2 fun c => ⟨c • ⟨_, hq₀⟩, ?_⟩
    rw [map_smul]
    change c • (1 : 𝕜) = c
    simp
  have hker : finrank 𝕜 D = finrank 𝕜 (LinearMap.ker s) := by
    let f : D →ₗ[𝕜] LinearMap.ker s :=
      LinearMap.codRestrict _ (LinearMap.codRestrict M
        ((e.toLinearMap ∘ₗ LinearMap.inl 𝕜 E 𝕜) ∘ₗ D.subtype) fun v => v.2) fun v => by
          rw [LinearMap.mem_ker]
          rfl
    refine (LinearEquiv.ofBijective f ⟨fun v w hvw => ?_, fun y => ?_⟩).finrank_eq
    · have h := congrArg (fun x : LinearMap.ker s => (e.symm x.1.1).1) hvw
      exact Subtype.ext h
    · have hy : (e.symm y.1.1).2 = 0 := y.2
      have hy' : e ((e.symm y.1.1).1, 0) = y.1.1 := by
        rw [← hy]
        exact e.apply_symm_apply _
      refine ⟨⟨(e.symm y.1.1).1, ?_⟩, Subtype.ext (Subtype.ext hy')⟩
      change e ((e.symm y.1.1).1, 0) ∈ M
      rw [hy']
      exact y.1.2
  refine ⟨AffineSubspace.mk' q₀ D, ?_, fun q => ?_⟩
  · have h := LinearMap.finrank_range_add_finrank_ker s
    rw [hs, finrank_top, finrank_self, hM, ← hker] at h
    rw [AffineSubspace.direction_mk']
    omega
  · rw [AffineSubspace.mem_mk', vsub_eq_sub]
    have h : (WithLp.toLp 2 (q, (1 : 𝕜)) : WithLp 2 (E × 𝕜)) =
        e (q - q₀, 0) + WithLp.toLp 2 (q₀, (1 : 𝕜)) := by
      change e (q, 1) = e (q - q₀, 0) + e (q₀, 1)
      rw [← map_add]
      simp
    rw [h]
    exact (M.add_mem_iff_left hq₀).symm

end Dependencies

/-! ### The vector fields on the Grassmannian -/

section Fields

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- If no point of a compact convex set `C` is orthogonal to the subspace `V ≠ 0`, then there is a
nonzero vector `z ∈ V` with positive inner products with all points of `C`. -/
theorem exists_mem_forall_inner_pos {V : Submodule ℝ G} (hV : V ≠ ⊥) {C : Set G}
    (hC : IsCompact C) (hconv : Convex ℝ C) (h : ∀ c ∈ C, V.starProjection c ≠ 0) :
    ∃ z ∈ V, z ≠ 0 ∧ ∀ c ∈ C, 0 < ⟪z, c⟫_ℝ := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨z, hz, hz0⟩ := V.ne_bot_iff.1 hV
    exact ⟨z, hz, hz0, by simp⟩
  have hC' : IsCompact (V.starProjection '' C) := hC.image V.starProjection.continuous
  have hconv' : Convex ℝ (V.starProjection '' C) :=
    hconv.linear_image V.starProjection.toLinearMap
  set z := Polytope.nearestPt (V.starProjection '' C) 0
  obtain ⟨c₀, hc₀, hz⟩ := Polytope.nearestPt_mem (hne.image _) hC'.isClosed hconv' 0
  have hz0 : z ≠ 0 := fun h0 => h c₀ hc₀ (hz.trans h0)
  have hzV : z ∈ V := by
    have : V.starProjection c₀ = z := hz
    exact this ▸ Submodule.starProjection_apply_mem _ _
  refine ⟨z, hzV, hz0, fun c hc => ?_⟩
  have h1 : ⟪0 - z, V.starProjection c - z⟫_ℝ ≤ 0 := Polytope.inner_sub_nearestPt_le_zero
    (hne.image _) hC'.isClosed hconv' 0 (mem_image_of_mem _ hc)
  have h2 : ⟪z, V.starProjection c⟫_ℝ = ⟪z, c⟫_ℝ := by
    rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hzV]
  rw [zero_sub, inner_neg_left, inner_sub_right, h2] at h1
  have := real_inner_self_pos.2 hz0
  linarith

variable {W : Type*} [Fintype W] [DecidableEq W] {K : PreAbstractSimplicialComplex W}
  {L : Set (Finset W)} {m n : ℕ}

/-- **Vectors on subspaces.** Let `C w`, `w ∈ W`, be compact convex sets in `ℝⁿ`, `n = m + s`,
`m > 0`, and let `(K, L)` be an `(m s)`-admissible selection structure on `W`. If for every subspace
`V` of dimension `m` the set of the `w` such that no point of `C w` is orthogonal to `V` belongs to
`L`, then for every map `ψ : W → ℝˢ` there are a subspace `V` of dimension `m`, a face `I` of `K`
and, for `w ∈ I`, numbers `t w > 0` and nonzero vectors `u w ∈ V` with positive inner products with
all points of `C w`, such that `∑ t w * ψ w i • u w = 0` for all `i`. -/
theorem IsSelectionStructure.exists_vectors {ι : Type*} [Fintype ι]
    (h : IsSelectionStructure (m * Fintype.card ι) K L) (hm : 0 < m) (hn : n = m + Fintype.card ι)
    {C : W → Set (EuclideanSpace ℝ (Fin n))} (hC : ∀ w, IsCompact (C w))
    (hconv : ∀ w, Convex ℝ (C w))
    (hL : ∀ (V : finiteGrassmannian ℝ m n) (U : Finset W),
      (∀ w, w ∈ U ↔ ∀ c ∈ C w, V.toEuclidean.starProjection c ≠ 0) → U ∈ L) (ψ : W → ι → ℝ) :
    ∃ V : finiteGrassmannian ℝ m n, ∃ I ∈ K, ∃ (t : W → ℝ) (u : W → EuclideanSpace ℝ (Fin n)),
      (∀ w ∈ I, 0 < t w ∧ u w ∈ V.toEuclidean ∧ u w ≠ 0 ∧ ∀ c ∈ C w, 0 < ⟪u w, c⟫_ℝ) ∧
      ∀ i, ∑ w ∈ I, (t w * ψ w i) • u w = 0 := by
  classical
  subst hn
  let G := finiteGrassmannian ℝ m (m + Fintype.card ι)
  let U : G → Finset W := fun V =>
    Finset.univ.filter fun w => ∀ c ∈ C w, V.toEuclidean.starProjection c ≠ 0
  have hU : ∀ V, U V ∈ L := fun V => hL V _ fun w => by simp [U]
  have hbot : ∀ V : G, V.toEuclidean ≠ ⊥ := fun V h0 => by
    have := finrank_toEuclidean V
    rw [h0, finrank_bot] at this
    omega
  -- vectors with positive inner products
  have hz : ∀ (V : G) (w : W), ∃ z, w ∈ U V → z ∈ V.toEuclidean ∧ z ≠ 0 ∧
      ∀ c ∈ C w, 0 < ⟪z, c⟫_ℝ := by
    intro V w
    by_cases hw : w ∈ U V
    · obtain ⟨z, hz⟩ := exists_mem_forall_inner_pos (hbot V) (hC w) (hconv w)
        (Finset.mem_filter.1 hw).2
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose z hz using hz
  -- their projections to nearby subspaces have the same properties
  let O : G → Set G := fun V => {V' | ∀ w ∈ U V, V'.toEuclidean.starProjection (z V w) ≠ 0 ∧
    ∀ c ∈ C w, 0 < ⟪V'.toEuclidean.starProjection (z V w), c⟫_ℝ}
  have hproj : ∀ y : EuclideanSpace ℝ (Fin (m + Fintype.card ι)),
      Continuous fun V : G => V.toEuclidean.starProjection y := fun y =>
    continuous_starProjection_toEuclidean.clm_apply continuous_const
  have hO : ∀ V, IsOpen (O V) := by
    intro V
    have : O V = ⋂ w ∈ U V, ({V' | V'.toEuclidean.starProjection (z V w) ≠ 0} ∩
        {V' | ∀ c ∈ C w, 0 < ⟪V'.toEuclidean.starProjection (z V w), c⟫_ℝ}) := by
      ext V'
      simp [O]
    rw [this]
    refine isOpen_biInter_finset fun w _ => (isOpen_ne.preimage (hproj _)).inter ?_
    rw [isOpen_iff_mem_nhds]
    intro V₁ hV₁
    refine (hC w).eventually_forall_of_forall_eventually fun c hc => ?_
    exact (((hproj _).comp continuous_fst).inner continuous_snd).continuousAt.eventually
      (lt_mem_nhds (hV₁ c hc))
  have hVO : ∀ V, V ∈ O V := fun V w hw => by
    obtain ⟨h1, h2, h3⟩ := hz V w hw
    rw [Submodule.starProjection_eq_self_iff.2 h1]
    exact ⟨h2, h3⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover O hO
    fun V _ => mem_iUnion.2 ⟨V, hVO V⟩
  have hdim : HasCoveringDimLE G (m * Fintype.card ι) := by
    rw [← Nat.mul_one (m * _), ← finrank_self ℝ]
    exact hasCoveringDimLE_finiteGrassmannian ℝ m (Fintype.card ι)
  obtain ⟨ρ, hρ, hcard⟩ := exists_partitionOfUnity_card_finsupport_le hdim (fun V : S => O V)
    (fun V => hO V) (eq_univ_of_forall fun V => by
      obtain ⟨V', hV', hV⟩ := mem_iUnion₂.1 (hS (mem_univ V))
      exact mem_iUnion.2 ⟨⟨V', hV'⟩, hV⟩)
  obtain ⟨t, ht0, -, htI⟩ := h.exists_weights ρ hcard
    (fun V w => if w ∈ U V then {V} else ∅) fun V => by
      convert hU V using 1
      ext w
      by_cases hw : w ∈ U V <;> simp [hw]
  -- the vector fields and their common zero
  obtain ⟨V, hV⟩ := CenterTransversal.exists_starProjection_eq_zero (ι := ι) (m := m)
    (n := m + Fintype.card ι) (by omega)
    (fun i V => ∑ v : W × S, (t v V * ψ v.1 i) • z v.2 v.1) fun i => by fun_prop
  obtain ⟨I, hI, l, hl, hlI⟩ := htI V
  have hlU : ∀ w ∈ I, w ∈ U (l w) ∧ V ∈ O (l w) := by
    intro w hw
    obtain ⟨V', hV', hlV⟩ := hlI w hw
    by_cases hwU : w ∈ U V'
    · rw [ite_eq_left hwU, Finset.mem_singleton] at hlV
      rw [hlV]
      exact ⟨hwU, Nerve.mem_of_isSubordinate ρ hρ hV'⟩
    · simp [hwU] at hlV
  refine ⟨V, I, hI, fun w => t (w, l w) V, fun w => V.toEuclidean.starProjection (z (l w) w),
    fun w hw => ⟨(ht0 _ _).lt_of_ne' ((hl (w, l w)).2 ⟨hw, rfl⟩),
      Submodule.starProjection_apply_mem _ _, (hlU w hw).2 w (hlU w hw).1⟩, fun i => ?_⟩
  rw [← hV i, map_sum]
  simp_rw [map_smul]
  symm
  refine Finset.sum_of_injOn (fun w => (w, l w)) (fun _ _ _ _ h => congrArg Prod.fst h)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun v _ hv => ?_) (fun _ _ => rfl) |>.symm
  have : t v V = 0 := by
    by_contra h0
    obtain ⟨h1, h2⟩ := (hl v).1 h0
    exact hv ⟨v.1, h1, Prod.ext rfl h2.symm⟩
  rw [this, zero_mul, zero_smul]

end Fields

/-! ### Transversals -/

variable {W : Type*} [Fintype W] [DecidableEq W] {K : PreAbstractSimplicialComplex W}
  {L : Set (Finset W)} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {r k : ℕ}

/-- **The Goodman–Pollack theorem for selection structures** (Theorem 17 of P. Soberón, *KKM
theorems and discrete geometry beyond matroids*, arXiv:2606.16832, over the real numbers). Let `E`
have dimension `d`, let `0 ≤ r ≤ k < d`, let `F w`, `w ∈ W`, be a finite family of compact convex
sets in `E`, and let `(K, L)` be a selection structure on `W` that is `N`-admissible for
`N = (d - k) (r + 1)`. If a map `φ : W → ℝʳ` models the `(d - k, K, ℝ)`-dependencies of the family,
then there are a set `W'` with `W \ W' ∉ L` and an affine subspace of dimension `k` that meets all
sets `F w` with `w ∈ W'`. -/
theorem IsSelectionStructure.exists_transversal (hrk : r ≤ k) (hk : k < finrank ℝ E)
    (h : IsSelectionStructure ((finrank ℝ E - k) * (r + 1)) K L) {F : W → Set E}
    (hF : ∀ w, IsCompact (F w)) (hconv : ∀ w, Convex ℝ (F w)) {φ : W → Fin r → ℝ}
    (hφ : ModelsDependencies ℝ (finrank ℝ E - k) K F φ) :
    ∃ W' : Finset W, W'ᶜ ∉ L ∧ ∃ A : AffineSubspace ℝ E, finrank ℝ A.direction = k ∧
      ∀ w ∈ W', ((A : Set E) ∩ F w).Nonempty := by
  classical
  by_contra hcon
  set d := finrank ℝ E
  set m := d - k
  let H := WithLp 2 (E × ℝ)
  have hH : finrank ℝ H = d + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, finrank_prod, finrank_self]
  let n := m + Fintype.card (Option (Fin r))
  have hn : n ≤ d + 1 := by
    simp only [n, Fintype.card_option, Fintype.card_fin]
    omega
  -- an isometric embedding of `ℝⁿ` into `E × ℝ`
  let b : OrthonormalBasis (Fin (d + 1)) ℝ H := (stdOrthonormalBasis ℝ H).reindex (finCongr hH)
  have hJ : Orthonormal ℝ ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.constr ℝ
      (b ∘ Fin.castLE hn) ∘ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) := by
    have : ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.constr ℝ (b ∘ Fin.castLE hn) ∘
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) = b ∘ Fin.castLE hn :=
      funext fun i => Basis.constr_basis _ _ _ _
    rw [this]
    exact b.orthonormal.comp _ (Fin.castLE_injective hn)
  let J : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] H := LinearMap.isometryOfOrthonormal _
    (by simp) hJ
  -- the sets in `ℝⁿ`
  let lift : E → H := fun q => WithLp.toLp 2 (q, (1 : ℝ))
  let g : E → EuclideanSpace ℝ (Fin n) := fun q => J.toContinuousLinearMap.adjoint (lift q)
  have hg : ∀ y q, ⟪y, g q⟫_ℝ = ⟪J y, lift q⟫_ℝ := fun y q =>
    ContinuousLinearMap.adjoint_inner_right _ _ _
  have hgc : Continuous g := (ContinuousLinearMap.continuous _).comp
    ((WithLp.prod_continuous_toLp 2 E ℝ).comp (by fun_prop))
  have hga : ∀ w, Convex ℝ (g '' F w) := by
    intro w
    let e : (E × ℝ) →ₗ[ℝ] H := (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toLinearMap
    have h1 := ((hconv w).prod (convex_singleton (1 : ℝ))).linear_image
      (J.toContinuousLinearMap.adjoint.toLinearMap ∘ₗ e)
    convert h1 using 1
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q, 1), ⟨hq, rfl⟩, rfl⟩
    · rintro ⟨⟨q, c⟩, ⟨hq, rfl⟩, rfl⟩
      exact ⟨q, hq, rfl⟩
  have horth : ∀ (V : finiteGrassmannian ℝ m n) (q : E), V.toEuclidean.starProjection (g q) = 0 ↔
      lift q ∈ (V.toEuclidean.map J.toLinearMap)ᗮ := by
    intro V q
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal,
      Submodule.mem_orthogonal]
    simp only [hg]
    exact ⟨fun h y ⟨x, hx, hxy⟩ => hxy ▸ h x hx, fun h x hx => h _ ⟨x, hx, rfl⟩⟩
  have hrank : ∀ V : finiteGrassmannian ℝ m n,
      finrank ℝ (V.toEuclidean.map J.toLinearMap) = m := fun V => by
    exact (Submodule.equivMapOfInjective J.toLinearMap J.injective _).finrank_eq.symm.trans
      (finrank_toEuclidean V)
  have hcard : m * Fintype.card (Option (Fin r)) = m * (r + 1) := by simp
  obtain ⟨V, I, hI, t, u, hu, hsum⟩ := (hcard ▸ h).exists_vectors (ι := Option (Fin r)) (n := n)
    (by omega) rfl (fun w => (hF w).image hgc) hga (fun V U hU => by
      by_contra hUL
      -- a subspace that meets the sets of the complement of `U`
      refine hcon ⟨Uᶜ, by rwa [compl_compl], ?_⟩
      have hmeet : ∀ w ∈ Uᶜ, ∃ q ∈ F w, lift q ∈ (V.toEuclidean.map J.toLinearMap)ᗮ := by
        intro w hw
        have := (not_congr (hU w)).1 (Finset.mem_compl.1 hw)
        push Not at this
        obtain ⟨-, ⟨q, hq, rfl⟩, h0⟩ := this
        exact ⟨q, hq, (horth V q).1 h0⟩
      have hne : Uᶜ.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        rw [Finset.compl_eq_empty_iff] at h0
        exact hUL (h0 ▸ h.univ_mem)
      obtain ⟨w₀, hw₀⟩ := hne
      obtain ⟨q₀, -, hq₀⟩ := hmeet w₀ hw₀
      obtain ⟨A, hA, hAq⟩ := exists_affineSubspace_mem_iff (k := k) _ (by
        have h1 := (V.toEuclidean.map J.toLinearMap).finrank_add_finrank_orthogonal
        rw [hrank, hH] at h1
        have h2 : finrank ℝ (V.toEuclidean.map J.toLinearMap)ᗮ = k + 1 := by omega
        exact h2) hq₀
      refine ⟨A, hA, fun w hw => ?_⟩
      obtain ⟨q, hq, hqM⟩ := hmeet w hw
      exact ⟨q, (hAq q).2 hqM, hq⟩)
    fun w i => i.elim 1 (φ w)
  have hIne : I.Nonempty := (K.isRelLowerSet_faces hI).1
  obtain ⟨B, hB, hIB, -⟩ := h.exists_facet _ h.univ_mem I hI (Finset.subset_univ _)
  refine hφ.not_forall_pos hIne hB hIB (V.toEuclidean.map J.toLinearMap) (hrank V)
    (t := t) (u := fun w => J (u w)) (fun w hw => (hu w hw).1) (fun w hw => ⟨_, (hu w hw).2.1, rfl⟩)
    (fun w hw h0 => (hu w hw).2.2.1 (J.injective (h0.trans (map_zero J).symm))) ?_ (fun i => ?_)
    fun w hw q hq => ?_
  · have := congrArg J (hsum none)
    simpa using this
  · have := congrArg J (hsum (some i))
    simpa using this
  · have := (hu w hw).2.2.2 _ (mem_image_of_mem g hq)
    rw [hg] at this
    exact this

end TopComb.SelectionStructures
