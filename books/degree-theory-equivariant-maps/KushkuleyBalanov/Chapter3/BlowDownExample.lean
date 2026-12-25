module

public import KushkuleyBalanov.Chapter3.EqualTypes
public import KushkuleyBalanov.Chapter3.DegreeFormula
public import KushkuleyBalanov.Chapter5.CompactClassification
public import TopComb.Index.TangentRotation.Map

/-!
# Chapter 3, an example for the conditions on the fixed set of the maximal torus

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
Theorem 3.2(a) (p. 50), Corollary 3.3(a) (p. 49), Corollary 3.7(d) (p. 52) and Corollary 5.3(a)
(p. 108). In `theorem_3_2_a`, `corollary_3_3`, `corollary_3_7_d` and `corollary_5_3_a_lie` it is
assumed that the fixed set of the torus in the source has smaller dimension than the one in the
target, or a similar inequality. This example shows the role of these inequalities.

The circle `G` acts on `ℂ ⊕ ℂ²` by scalar multiplication on `ℂ²`. Let `S = S⁵` be the unit sphere,
and let `γ` be the tautological line bundle over `ℂP¹`. The blow-down map `S(ℂ ⊕ γ) → S⁵` is
equivariant and of degree `±1`. The fixed set of `G` in `S(ℂ ⊕ γ)` is `S¹ × ℂP¹`, of dimension `3`,
and the one in `S⁵` is `S¹`. The formalization uses the pullback of this map along the conic
`S² → ℂP¹`, a map of degree `2`. The source is then the unit sphere bundle `M` of `ℂ ⊕ TS²`, which is
the product `S² × S³`, with the action of `G` by rotations of the tangent planes of `S²`, and the
degree of the equivariant map `M → S⁵` is `±2` (`TopComb.TangentRotation.deg_blowDown`).

* `BlowDownExample.isLocallySmooth`, `BlowDownExample.stabilizer_eq`,
  `BlowDownExample.isPreconnected_fixed`, `BlowDownExample.isMaximalTorus_top`,
  `BlowDownExample.dim_source`, `BlowDownExample.dim_target`: the action on `M`;
* `BlowDownExample.nonempty_row`: `M` and `S⁵` are orientable, so that there are degrees;
* `BlowDownExample.example_3_2_a`: `(G)` does not belong to `O_*(M, S)`, and the degrees of
  equivariant maps from `M` to `S` are not all equal;
* `BlowDownExample.example_3_7_d`: the action on `M` is semi-free, `dim M^G ≠ dim S^G`, and the
  degrees of equivariant maps are not all zero;
* `BlowDownExample.example_5_3_a`: the set `A` of Corollary 5.3 is closed, `S^G` is not empty, `(G)`
  does not belong to `O_*(M, S)`, and the degrees of equivariant maps are not all zero.
-/

@[expose] public section

noncomputable section

open Set Topology Module Metric MulAction TopComb TopComb.OrbitDegree TopComb.TangentRotation
open TauCeti.Lie (IsTorus IsMaximalTorus)

namespace KushkuleyBalanov.BlowDownExample

/-- The manifold `M = S² × S³`, the unit sphere bundle of `ℂ ⊕ TS²`. -/
abbrev M : Type := TangentRotation.Source

/-- The unit sphere `S⁵` of `ℂ ⊕ ℂ²`. -/
abbrev S : Type := TangentRotation.Target

/-! ### The action -/

theorem isLocallySmooth : IsLocallySmooth Circle M := isLocallySmooth_source

/-- The action on `M` is semi-free. -/
theorem stabilizer_eq (x : M) : stabilizer Circle x = ⊥ ∨ stabilizer Circle x = ⊤ :=
  TangentRotation.stabilizer_eq x

/-- The action on `M` is effective. -/
theorem faithfulSMul : FaithfulSMul Circle M := by
  refine ⟨fun {c d} h => ?_⟩
  by_contra hcd
  have hc : d⁻¹ * c ≠ 1 := fun h' => hcd (inv_mul_eq_one.1 h').symm
  have h1 : (d⁻¹ * c) • basePoint = basePoint := by rw [mul_smul, h, inv_smul_smul]
  have h2 := congrFun ((smul_eq_self_iff hc basePoint).1 h1) 0
  change (1 : ℝ) - (0 * 1 + 1 * 0 + 0 * 0) * 0 = 0 at h2
  norm_num at h2

/-- The fixed sets of the isotropy groups in `M` are connected. -/
theorem isPreconnected_fixed (x : M) :
    IsPreconnected (fixedSubMulAction (stabilizer Circle x) M : Set M) := by
  rcases stabilizer_eq x with h | h <;> rw [h]
  · have h1 : (fixedSubMulAction (⊥ : Subgroup Circle) M : Set M) = univ :=
      eq_univ_of_forall fun y c hc => by rw [Subgroup.mem_bot.1 hc, one_smul]
    rw [h1]
    exact isPreconnected_univ
  · exact isPreconnected_iff_preconnectedSpace.2 connectedSpace_fixed.toPreconnectedSpace

/-- The fixed set of the circle in `M` has dimension three. -/
theorem dim_source : coveringDim (fixedSubMulAction (⊤ : Subgroup Circle) M) = (3 : ℕ) :=
  coveringDim_fixed

/-- The fixed set of the circle in `S⁵` has dimension one. -/
theorem dim_target : coveringDim (fixedSubMulAction (⊤ : Subgroup Circle) S) = (1 : ℕ) :=
  coveringDim_fixed_target

/-- There are a manifold structure and orientations for which the degree is defined. -/
theorem nonempty_row : Nonempty (FixedRow targetRep M (⊥ : Subgroup Circle)) := nonempty_fixedRow

/-- The circle is its own maximal torus. -/
theorem isMaximalTorus_top : IsMaximalTorus (⊤ : Subgroup Circle) :=
  have : ConnectedSpace Circle := isConnected_iff_connectedSpace.1
    (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one)
  TauCeti.Lie.isMaximalTorus_top

theorem coe_smul (c : Circle) (x : S) :
    ((c • x : S) : EuclideanSpace ℂ (Fin 3)) = targetRep c x := rfl

theorem blowDown_equivariant (c : Circle) (x : M) : blowDown (c • x) = c • blowDown x :=
  Subtype.ext (blowDown_smul c x)

instance : ContinuousConstSMul Circle S :=
  ⟨fun c => ((targetRep c).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The orbit type of the whole group does not belong to `O_*(M, S)`. -/
theorem top_notMem_equalDimensionTypes :
    OrbitType.mk (⊤ : Subgroup Circle) ∉ equalDimensionTypes M S (⊥ : Subgroup Circle) := by
  intro h
  have h1 := ((mem_equalDimensionTypes_iff M S).1 h).2.2
  rw [dim_source, dim_target] at h1
  norm_num at h1

theorem dim_source_bot : coveringDim (fixedSubMulAction (⊥ : Subgroup Circle) M) = (5 : ℕ) := by
  have : Nonempty M := ⟨basePoint⟩
  rw [(fixedSubMulActionBotHomeomorph Circle M).coveringDim_congr,
    coveringDim_eq_of_chartedSpace (E := TangentRotation.Model), Module.finrank_prod,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]

theorem dim_target_bot : coveringDim (fixedSubMulAction (⊥ : Subgroup Circle) S) = (5 : ℕ) :=
  coveringDim_fixedSphere coe_smul finrank_fixedVec_bot

/-- The set `A` of Corollary 5.3 is the fixed set of the circle. -/
theorem excessWeylDimensionSet_eq : (excessWeylDimensionSet Circle S : Set M) =
    (fixedSubMulAction (⊤ : Subgroup Circle) M : Set M) := by
  ext x
  have hx : x ∈ (fixedSubMulAction (⊤ : Subgroup Circle) M : Set M) ↔
      stabilizer Circle x = ⊤ :=
    ⟨fun h => (Subgroup.eq_top_iff' _).2 fun c => h c (Subgroup.mem_top c),
      fun h c hc => mem_stabilizer_iff.1 (h ▸ hc)⟩
  rw [hx]
  change coveringDim (fixedSubMulAction (stabilizer Circle x) S) +
    coveringDim (WeylGroup (stabilizer Circle x)) <
      coveringDim (fixedSubMulAction (stabilizer Circle x) M) ↔ _
  rcases stabilizer_eq x with h | h
  · rw [h, dim_source_bot, dim_target_bot]
    refine iff_of_false (not_lt.2 (le_add_of_nonneg_right (coveringDim_nonneg_of_nonempty _)))
      fun h1 => ?_
    obtain ⟨c, hc⟩ := exists_ne_one
    exact hc (Subgroup.mem_bot.1 (h1 ▸ Subgroup.mem_top c))
  · rw [h, dim_source, dim_target]
    refine iff_of_true ?_ rfl
    have h1 : coveringDim (WeylGroup (⊤ : Subgroup Circle)) ≤ (0 : ℕ) := by
      have : Subsingleton (WeylGroup (⊤ : Subgroup Circle)) :=
        by
        rw [WeylGroup, NormalizerQuotient, Subgroup.subgroupOf_eq_top.2 le_top]
        exact QuotientGroup.subsingleton_quotient_top
      exact coveringDim_le_iff.2 (hasCoveringDimLE_zero_of_subsingleton _)
    exact (add_le_add_right h1 _).trans_lt (by norm_num)

/-- The point `(1, 0, 0)` of `S⁵`. -/
def fixedPoint : S := ⟨EuclideanSpace.single 0 1, by simp⟩

theorem smul_fixedPoint (c : Circle) : c • fixedPoint = fixedPoint := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  rw [coe_smul, diagonalRep_apply]
  fin_cases i <;> simp [fixedPoint]

/-! ### The degrees -/

/-- **Example for Theorem 3.2(a) and Corollary 3.3(a).** The torus `G = T = S¹` acts effectively and
smoothly on `M = S² × S³`, the fixed sets of the isotropy groups are connected, and the orbit type
`(T)` does not belong to `O_*(M, S)`. There are equivariant maps from `M` to `S` with different
degrees. So the condition `dim M^T < dim S^T` of `theorem_3_2_a` cannot be omitted in the conclusion
that all equivariant maps have the same degree; here `dim M^T = 3` and `dim S^T = 1`. -/
theorem example_3_2_a (r : FixedRow targetRep M (⊥ : Subgroup Circle)) :
    (IsMaximalTorus (⊤ : Subgroup Circle) ∧
      (∀ x : M, IsPreconnected (fixedSubMulAction (stabilizer Circle x) M : Set M)) ∧
      OrbitType.mk (⊤ : Subgroup Circle) ∉ equalDimensionTypes M S (⊥ : Subgroup Circle)) ∧
    ¬ ∀ (Φ Ψ : C(M, S)) (hΦ : ∀ (g : Circle) x, Φ (g • x) = g • Φ x)
        (hΨ : ∀ (g : Circle) x, Ψ (g • x) = g • Ψ x),
        r.deg Φ (isEquiv_of_smul coe_smul hΦ) = r.deg Ψ (isEquiv_of_smul coe_smul hΨ) := by
  refine ⟨⟨isMaximalTorus_top, isPreconnected_fixed, top_notMem_equalDimensionTypes⟩, fun h => ?_⟩
  have h1 := h blowDown (.const M fixedPoint) blowDown_equivariant fun g _ =>
    (smul_fixedPoint g).symm
  rw [FixedRow.deg_const] at h1
  rcases deg_blowDown r with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1

/-- **Example for Corollary 5.3(a).** For the action of `G = T = S¹` on `M = S² × S³` the set `A` of
the points `x` with `dim M^{G_x} > dim S^{G_x} + dim W(G_x)` is closed, the set `S^G` is not empty,
and `(T)` does not belong to `O_*(M, S)`. There is an equivariant map from `M` to `S` whose degree
is not zero. So the condition on `dim M^T` of `corollary_5_3_a_lie` cannot be omitted. -/
theorem example_5_3_a (r : FixedRow targetRep M (⊥ : Subgroup Circle)) :
    (IsMaximalTorus (⊤ : Subgroup Circle) ∧
      IsClosed (excessWeylDimensionSet Circle S : Set M) ∧ (fixedPoints Circle S).Nonempty ∧
      OrbitType.mk (⊤ : Subgroup Circle) ∉ equalDimensionTypes M S (⊥ : Subgroup Circle)) ∧
    ¬ ∀ (Φ : C(M, S)) (hΦ : ∀ (g : Circle) x, Φ (g • x) = g • Φ x),
        r.deg Φ (isEquiv_of_smul coe_smul hΦ) = 0 := by
  refine ⟨⟨isMaximalTorus_top, ?_, ⟨fixedPoint, smul_fixedPoint⟩, top_notMem_equalDimensionTypes⟩,
    fun h => ?_⟩
  · rw [excessWeylDimensionSet_eq]
    exact isClosed_fixedSet ⊤
  · have h1 := h blowDown blowDown_equivariant
    rcases deg_blowDown r with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1

/-- **Example for Corollary 3.7(d).** The circle acts semi-freely on `M = S² × S³`, it has a fixed
point in `S⁵`, and `dim M^G = 3` is different from `dim S^G = 1`. There is an equivariant map from
`M` to `S⁵` whose degree is not zero. So the inequality `dim M^G < dim S^G` of `corollary_3_7_d`
cannot be replaced by `dim M^G ≠ dim S^G`. -/
theorem example_3_7_d (r : DegreeRow M S (⊥ : Subgroup Circle)) :
    ((∀ x : M, stabilizer Circle x = ⊥ ∨ stabilizer Circle x = ⊤) ∧
      (fixedPoints Circle S).Nonempty ∧ coveringDim (fixedSubMulAction (⊤ : Subgroup Circle) M) ≠
        coveringDim (fixedSubMulAction (⊤ : Subgroup Circle) S)) ∧
    ¬ ∀ (Φ : C(M, S)) (hΦ : ∀ (g : Circle) x, Φ (g • x) = g • Φ x), r.deg Φ hΦ = 0 := by
  refine ⟨⟨stabilizer_eq, ⟨fixedPoint, smul_fixedPoint⟩, ?_⟩, fun h => ?_⟩
  · rw [dim_source, dim_target]
    norm_num
  · have h1 := h blowDown blowDown_equivariant
    rcases deg_blowDown_manifold r blowDown_equivariant with h2 | h2 <;> rw [h2] at h1 <;>
      norm_num at h1

end KushkuleyBalanov.BlowDownExample
