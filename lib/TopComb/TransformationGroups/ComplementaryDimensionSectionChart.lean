module

public import TopComb.TransformationGroups.ComplementaryDimensionSphere

/-!
# Split charts at the fixed points of the complementary dimension theorem

In the situation of Theorem V.2.1 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 230, a compact Lie group `G` acts near each fixed point as on
`ℝᵈ⁺¹ × ℝᵐ`, `m = n - d - 1`, through an orthogonal representation on `ℝᵈ⁺¹` transitive on spheres
and trivially on `ℝᵐ`. `TopComb.SplitChart G M d m x` is such a chart at `x`.

## Main results

* `TopComb.nonempty_splitChart`: split charts exist at every fixed point in the situation of
  Theorem V.2.1.
* `TopComb.SplitChart.mem_fixedPoints_iff`: the fixed points in the chart are the `θ(0, v)`.
* `TopComb.SplitChart.orbit_eq`: the orbit of `θ(u, v)` is `{θ(u', v) : ‖u'‖ = ‖u‖}`.
* `TopComb.SplitChart.exists_isOpenEmbedding_ball`: the round balls of the chart are the images of
  balls under an open embedding `ℝᵈ⁺¹⁺ᵐ → M`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Module

namespace TopComb

/-- **A split chart at `x`**: an open embedding `θ : ℝᵈ⁺¹ × ℝᵐ → M` with `θ(0, 0) = x`, equivariant
for an orthogonal representation `σ` of `G` on `ℝᵈ⁺¹` which is transitive on the spheres, and for
the trivial action on `ℝᵐ`. -/
structure SplitChart (G : Type*) [Group G] [TopologicalSpace G] (M : Type*) [TopologicalSpace M]
    [MulAction G M] (d m : ℕ) (x : M) where
  /-- The representation of `G` on `ℝᵈ⁺¹`. -/
  σ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ
  /-- The chart. -/
  θ : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin m) → M
  continuous_σ : Continuous σ
  isOpenEmbedding : IsOpenEmbedding θ
  map_smul : ∀ g u v, θ (orthogonalOp σ g u, v) = g • θ (u, v)
  exists_op_eq : ∀ u u', ‖u‖ = ‖u'‖ → ∃ g, orthogonalOp σ g u = u'
  map_zero : θ (0, 0) = x

section Exists

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {M : Type*}
  [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M] {n : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

omit [ContinuousSMul G M] in
/-- **Split charts exist.** Let a compact Lie group act locally smoothly on an `n`-manifold `M` with
dense set of points of type `G/H`, `d = dim G/H`, and let `x` be a fixed point near which `M^G` is
locally Euclidean of dimension `m` with `m + d + 1 = n`. Then there is a split chart at `x`. -/
theorem nonempty_splitChart (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsLocallySmooth G M) {H : Subgroup G} (hHd : Dense (pointsOfType G H : Set M)) {d m : ℕ}
    (hd : coveringDim (G ⧸ H) = d) (hdm : m + d + 1 = n) {x : M} (hx : x ∈ fixedPoints G M)
    (hloc : IsLocallyEuclideanAt (⟨x, hx⟩ : fixedPoints G M) m) :
    Nonempty (SplitChart G M d m x) := by
  obtain ⟨U, ρ, f, hU, hρ, hf, hxU, hf0⟩ := exists_fixedPoints_chart_of_chartedSpace (n := n) hM hx
  have hk : finrank ℝ (orthogonalFixed ρ) = m :=
    (isLocallyEuclideanAt_fixedPoints_of_chart hU hf ⟨x, hxU⟩ hx).eq hloc
  have htr := forall_exists_orthogonalOp_eq_of_chart hG hρ hU hf hHd hd (by omega)
  have hc : finrank ℝ (orthogonalFixed ρ)ᗮ = d + 1 := by
    have := finrank_orthogonalFixed_add_finrank_orthogonal ρ
    omega
  have key : ∃ (σ : G →* Matrix.orthogonalGroup (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)) ℝ)
      (θ : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)) ×
        EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ))) → M), Continuous σ ∧
      IsOpenEmbedding θ ∧ (∀ g u v, θ (orthogonalOp σ g u, v) = g • θ (u, v)) ∧
      (∀ u u', ‖u‖ = ‖u'‖ → ∃ g, orthogonalOp σ g u = u') ∧ θ (0, 0) = x := by
    refine ⟨orthogonalFixedComplRep ρ, fun p => f.symm (orthogonalFixedSplit ρ p),
      continuous_orthogonalFixedComplRep ρ hρ, hU.isOpenEmbedding_subtypeVal.comp
        (f.symm.isOpenEmbedding.comp
          (orthogonalFixedSplit ρ).toHomeomorph.isOpenEmbedding), fun g u v => ?_, fun u u' h => ?_,
      ?_⟩
    · rw [← hf, orthogonalOp_orthogonalFixedSplit]
    · by_cases hu : u = 0
      · subst hu
        rw [norm_zero, eq_comm, norm_eq_zero] at h
        exact ⟨1, by rw [h, map_zero]⟩
      have hu' : u' ≠ 0 := fun h' => hu (by rw [h', norm_zero, norm_eq_zero] at h; exact h)
      obtain ⟨g, hg⟩ := htr (‖u‖⁻¹ • u) (‖u'‖⁻¹ • u') (norm_smul_inv_norm hu)
        (norm_smul_inv_norm hu')
      refine ⟨g, ?_⟩
      rw [map_smul, ← h] at hg
      exact smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.2 hu)) hg
    · have h0 : orthogonalFixedSplit ρ (0, 0) = 0 := _root_.map_zero (orthogonalFixedSplit ρ)
      change (f.symm (orthogonalFixedSplit ρ (0, 0)) : M) = x
      rw [h0, ← hf0, f.symm_apply_apply]
  rw [hc, hk] at key
  obtain ⟨σ, θ, h₁, h₂, h₃, h₄, h₅⟩ := key
  exact ⟨⟨σ, θ, h₁, h₂, h₃, h₄, h₅⟩⟩

end Exists

namespace SplitChart

variable {G : Type*} [Group G] [TopologicalSpace G] {M : Type*} [TopologicalSpace M]
  [MulAction G M] {d m : ℕ} {x : M} (c : SplitChart G M d m x)

/-- **The fixed points of a split chart** are the points `θ(0, v)`. -/
theorem mem_fixedPoints_iff (u : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin m)) :
    c.θ (u, v) ∈ fixedPoints G M ↔ u = 0 := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := c.exists_op_eq u (-u) (norm_neg u).symm
    have h₁ := h g
    rw [← c.map_smul, hg] at h₁
    have h₂ : -u = u := (Prod.ext_iff.1 (c.isOpenEmbedding.injective h₁)).1
    ext i
    have h₃ := congrArg (fun w : EuclideanSpace ℝ (Fin (d + 1)) => w i) h₂
    simp only [PiLp.neg_apply] at h₃
    rw [PiLp.zero_apply]
    linarith
  · rintro rfl g
    rw [← c.map_smul, _root_.map_zero]

theorem norm_op (g : G) (u : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖orthogonalOp c.σ g u‖ = ‖u‖ := 
  ContinuousLinearMap.norm_map_of_mem_unitary (orthogonalOp_mem_unitary c.σ g) _

/-- **The orbits of a split chart**: `θ(u', v')` lies on the orbit of `θ(u, v)` if and only if
`‖u'‖ = ‖u‖` and `v' = v`. -/
theorem mem_orbit_iff (u u' : EuclideanSpace ℝ (Fin (d + 1))) (v v' : EuclideanSpace ℝ (Fin m)) :
    c.θ (u', v') ∈ orbit G (c.θ (u, v)) ↔ ‖u'‖ = ‖u‖ ∧ v' = v := by
  constructor
  · rintro ⟨g, hg⟩
    have hg' : c.θ (orthogonalOp c.σ g u, v) = c.θ (u', v') := (c.map_smul g u v).trans hg
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (c.isOpenEmbedding.injective hg')
    exact ⟨by rw [← show orthogonalOp c.σ g u = u' from h₁, norm_op], h₂.symm⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨g, hg⟩ := c.exists_op_eq u u' h.symm
    exact ⟨g, by rw [← hg, c.map_smul]⟩

/-- **The orbit of a point of a split chart** is a round sphere of the chart. -/
theorem orbit_eq (u : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin m)) :
    orbit G (c.θ (u, v)) = (fun u' => c.θ (u', v)) '' {u' | ‖u'‖ = ‖u‖} := by
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨orthogonalOp c.σ g u, c.norm_op g u, c.map_smul g u v⟩
  · rintro ⟨u', hu', rfl⟩
    exact (c.mem_orbit_iff u u' v v).2 ⟨hu', rfl⟩

/-- **The round unit ball of the chart coordinates.** -/
def roundBall (d m : ℕ) : Set (EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin m)) :=
  {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1}

theorem isOpen_roundBall : IsOpen (roundBall d m) :=
  isOpen_lt (by fun_prop) continuous_const

/-- **The round ball is the image of a ball of `ℝⁿ`**, `n = d + 1 + m`, under an open embedding
of `ℝⁿ` (in any finite-dimensional inner product space `V` of dimension `n`). -/
theorem exists_isOpenEmbedding_ball (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : finrank ℝ V = m + d + 1) :
    ∃ φ : V → M, IsOpenEmbedding φ ∧ φ '' Metric.ball 0 1 = c.θ '' roundBall d m := by
  let W := WithLp 2 (EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin m))
  have hW : finrank ℝ W = m + d + 1 := by
    rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ _), finrank_prod, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
    omega
  let L : V ≃ₗᵢ[ℝ] W := ((stdOrthonormalBasis ℝ V).reindex (finCongr hV)).repr.trans
    ((stdOrthonormalBasis ℝ W).reindex (finCongr hW)).repr.symm
  let e : V ≃ₜ EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin m) :=
    L.toHomeomorph.trans (WithLp.homeomorphProd 2 _ _)
  have he : e '' Metric.ball 0 1 = roundBall d m := by
    rw [e.image_eq_preimage_symm]
    ext p
    have h₁ : ‖e.symm p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
      have h₂ : ‖e.symm p‖ = ‖(WithLp.homeomorphProd 2 _ _).symm p‖ := L.symm.norm_map _
      rw [h₂, WithLp.prod_norm_sq_eq_of_L2]
      rfl
    rw [mem_preimage, mem_ball_zero_iff, roundBall, mem_ofPred_eq, ← h₁, sq_lt_one_iff₀
      (norm_nonneg _)]
  exact ⟨c.θ ∘ e, c.isOpenEmbedding.comp e.isOpenEmbedding, by rw [image_comp, he]⟩

end SplitChart

end TopComb
