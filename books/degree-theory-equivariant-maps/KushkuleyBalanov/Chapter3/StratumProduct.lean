module

public import KushkuleyBalanov.Chapter2.Orthogonal
public import KushkuleyBalanov.Chapter3.Product
public import TopComb.TransformationGroups.RegularSphereProduct

/-!
# Chapter 3, §3.3. Products on fixed spheres

In Remark 3.3 the exceptional set in the H-fixed sphere consists of points
whose stabilizer strictly contains H. For an arbitrary finite group the
Weyl group can still act freely at some of these points. We use one factor
for every group element outside H. Although an individual displacement may
leave the fixed subspace, the product is invariant under its normalizer,
and the derivative estimate restricts to the fixed sphere.
-/

@[expose] public section

noncomputable section

open TopComb Set Metric Module Topology MulAction
open scoped Classical Manifold ContDiff RealInnerProductSpace

namespace KushkuleyBalanov

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ρ : G →* E ≃ₗᵢ[ℝ] E) (H : Subgroup G)

/-- Forget the isometry condition to use the fixed subspaces of Chapter 2. -/
def orthogonalLinearRep : G →* E ≃L[ℝ] E where
  toFun g := (ρ g).toContinuousLinearEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' a b := by rw [map_mul]; rfl

/-- The fixed vector subspace of an orthogonal representation. -/
abbrev orthogonalFixed := representationFixed (orthogonalLinearRep ρ) H

/-- The H-fixed set of the action on the ambient unit sphere. -/
abbrev orthogonalFixedSphere :=
  letI := orthogonalSphereMulAction ρ
  fixedSubMulAction H (sphere (0 : E) 1)

/-- Identify the sphere in the fixed subspace with the fixed points of the sphere. -/
def orthogonalFixedSphereHomeomorph :
    sphere (0 : orthogonalFixed ρ H) 1 ≃ₜ orthogonalFixedSphere ρ H :=
  letI := orthogonalSphereMulAction ρ
  sphereRepresentationFixedHomeomorph (orthogonalLinearRep ρ) H (fun _ _ => rfl)

variable [Finite G]

/-- Indices detecting a stabilizer strictly larger than H on the fixed set. -/
def outsideSubgroupIndices : Finset G := (toFinite (H : Set G)ᶜ).toFinset

@[simp] theorem mem_outsideSubgroupIndices (g : G) :
    g ∈ outsideSubgroupIndices H ↔ g ∉ H := Finite.mem_toFinset _

/-- Product on the H-fixed sphere, including the displacements by elements
which do not normalize H. -/
def stratumProduct (x : orthogonalFixedSphere ρ H) : ℝ :=
  normSqProduct (displacement ρ) (outsideSubgroupIndices H) x.val.val

theorem stratumProduct_apply (x : orthogonalFixedSphere ρ H) :
    stratumProduct ρ H x =
      ∏ g ∈ outsideSubgroupIndices H, ‖ρ g x.val.val - x.val.val‖ ^ 2 := rfl

theorem stratumProduct_nonneg (x : orthogonalFixedSphere ρ H) :
    0 ≤ stratumProduct ρ H x := normSqProduct_nonneg _ _ _

theorem continuous_stratumProduct : Continuous (stratumProduct ρ H) :=
  (contDiff_normSqProduct (displacement ρ) (outsideSubgroupIndices H)).continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)

/-- The product detects the whole higher-isotropy locus `C^{>H}`. -/
theorem stratumProduct_eq_zero_iff (x : orthogonalFixedSphere ρ H) :
    letI := orthogonalSphereMulAction ρ
    stratumProduct ρ H x = 0 ↔ H < stabilizer G x.val := by
  let _ := orthogonalSphereMulAction ρ
  have hle : H ≤ stabilizer G x.val := fun g hg => mem_stabilizer_iff.mpr (x.2 g hg)
  simp only [stratumProduct, normSqProduct_eq_zero_iff, displacement_apply,
    mem_outsideSubgroupIndices, sub_eq_zero]
  constructor
  · rintro ⟨g, hg, hx⟩
    exact lt_of_le_not_ge hle fun h => hg (h (mem_stabilizer_iff.mpr (Subtype.ext hx)))
  · intro h
    by_contra hn
    apply h.not_ge
    intro g hg
    exact Classical.byContradiction fun h' =>
      hn ⟨g, h', congrArg Subtype.val (mem_stabilizer_iff.mp hg)⟩

/-- The normalizer acts by conjugating the index set and preserving each norm. -/
theorem stratumProduct_invariant (a : Subgroup.normalizer (H : Set G))
    (x : orthogonalFixedSphere ρ H) :
    stratumProduct ρ H (a • x) = stratumProduct ρ H x := by
  rw [stratumProduct_apply, stratumProduct_apply]
  symm
  refine Finset.prod_equiv (MulAut.conj a.val).toEquiv ?_ ?_
  · intro g
    rw [mem_outsideSubgroupIndices, mem_outsideSubgroupIndices]
    exact not_congr (Subgroup.mem_normalizer_iff.mp a.2 g)
  · intro g _
    have he : ρ (MulAut.conj a.val g) (ρ a.val x.val.val) = ρ a.val (ρ g x.val.val) := by
      change (ρ (MulAut.conj a.val g) * ρ a.val) _ = (ρ a.val * ρ g) _
      rw [← map_mul, ← map_mul, MulAut.conj_apply, mul_assoc, inv_mul_cancel, mul_one]
    change _ = ‖ρ (MulAut.conj a.val g) (ρ a.val x.val.val) - ρ a.val x.val.val‖ ^ 2
    rw [he, ← map_sub, LinearIsometryEquiv.norm_map]

/-- Invariance descends to the Weyl group `N(H)/H`. -/
theorem stratumProduct_weyl_invariant (q : NormalizerQuotient H)
    (x : orthogonalFixedSphere ρ H) : stratumProduct ρ H (q • x) = stratumProduct ρ H x :=
  QuotientGroup.induction_on q fun a => stratumProduct_invariant ρ H a x

/-- The Weyl action on the positive locus is free. -/
theorem stratumProduct_weyl_free (x : orthogonalFixedSphere ρ H)
    (hp : 0 < stratumProduct ρ H x) (q : NormalizerQuotient H) (hq : q • x = x) :
    q = 1 := by
  let _ := orthogonalSphereMulAction ρ
  induction q using QuotientGroup.induction_on with
  | H a =>
    apply (QuotientGroup.eq_one_iff a).mpr
    apply Subgroup.mem_subgroupOf.mpr
    by_contra ha
    refine hp.ne' ((stratumProduct_eq_zero_iff ρ H x).mpr (lt_of_le_not_ge
      (fun g hg => mem_stabilizer_iff.mpr (x.2 g hg)) (fun h => ha (h ?_))))
    exact mem_stabilizer_iff.mpr (congrArg Subtype.val hq)

variable {n : ℕ} [Fact (finrank ℝ (orthogonalFixed ρ H) = n + 1)]

/-- The product is smooth on the unit sphere of the fixed subspace. -/
theorem contMDiff_stratumProduct :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (stratumProduct ρ H ∘ orthogonalFixedSphereHomeomorph ρ H) :=
  ((contDiff_normSqProduct (displacement ρ) (outsideSubgroupIndices H)).comp
    (orthogonalFixed ρ H).subtypeₗᵢ.contDiff).contMDiff.comp contMDiff_coe_sphere

/-- The explicit product has no critical points at sufficiently small positive values. -/
theorem stratumProduct_regular :
    let e := orthogonalFixedSphereHomeomorph ρ H
    ∃ c : ℝ, 0 < c ∧ ∀ x, 0 < stratumProduct ρ H (e x) → stratumProduct ρ H (e x) ≤ c →
      mfderiv (𝓡 n) 𝓘(ℝ) (stratumProduct ρ H ∘ e) x ≠ 0 :=
  exists_regular_levels_normSqProduct_comp (n := n)
    (displacement ρ) (outsideSubgroupIndices H) (orthogonalFixed ρ H).subtypeₗᵢ

/-- **Remark 3.3 in part** (p. 60), on a representation sphere: Lemma 3.6 on
any positive-rank fixed subspace. Smoothness and regularity use the ordinary
sphere in the fixed subspace as a model for the fixed-point set. -/
theorem remark_3_3_orthogonal_sphere :
    letI := orthogonalSphereMulAction ρ
    let e := orthogonalFixedSphereHomeomorph ρ H
    ∃ (f : orthogonalFixedSphere ρ H → ℝ) (c : ℝ), 0 < c ∧
      ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (f ∘ e) ∧ (∀ q : NormalizerQuotient H, ∀ x, f (q • x) = f x) ∧
      (∀ x, 0 ≤ f x) ∧ (∀ x, f x = 0 ↔ H < stabilizer G x.val) ∧
      ∀ x, 0 < f (e x) → f (e x) ≤ c → mfderiv (𝓡 n) 𝓘(ℝ) (f ∘ e) x ≠ 0 := by
  obtain ⟨c, hc, hr⟩ := stratumProduct_regular (n := n) ρ H
  exact ⟨stratumProduct ρ H, c, hc, contMDiff_stratumProduct ρ H,
    stratumProduct_weyl_invariant ρ H, stratumProduct_nonneg ρ H,
    stratumProduct_eq_zero_iff ρ H, hr⟩

/-- Arbitrarily small Weyl-invariant neighborhoods of the higher-isotropy locus
as in Remark 3.3. For every sufficiently small positive parameter the frontier
is a compact regular level with free Weyl action. In the fixed sphere
model its inclusion is a smooth embedding of codimension one. -/
theorem exists_stratumProduct_neighborhood {V : Set (orthogonalFixedSphere ρ H)} (ho : IsOpen V)
    (hv : letI := orthogonalSphereMulAction ρ
          ∀ x : orthogonalFixedSphere ρ H, H < stabilizer G x.val → x ∈ V) :
    letI := orthogonalSphereMulAction ρ
    let e := orthogonalFixedSphereHomeomorph ρ H
    let f := stratumProduct ρ H
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, 0 < a → a ≤ c →
      let U := {x | f x < a}
      IsOpen U ∧ (∀ x, H < stabilizer G x.val → x ∈ U) ∧ closure U ⊆ V ∧
      (∀ q : NormalizerQuotient H, ∀ x ∈ U, q • x ∈ U) ∧
      IsCompact (frontier U) ∧ frontier U = {x | f x = a} ∧
      (∀ x, e x ∈ frontier U → mfderiv (𝓡 n) 𝓘(ℝ) (f ∘ e) x ≠ 0) ∧
      (∀ x ∈ frontier U, ∀ q : NormalizerQuotient H, q • x = x → q = 1) ∧
      (let A := e ⁻¹' frontier U
       ∃ _ : ChartedSpace (Fin (n - 1) → ℝ) A, IsManifold 𝓘(ℝ, Fin (n - 1) → ℝ) ∞ A ∧
         Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (n - 1) → ℝ) (𝓡 n) ∞
           ((↑) : A → sphere (0 : orthogonalFixed ρ H) 1)) := by
  let _ := orthogonalSphereMulAction ρ
  let e := orthogonalFixedSphereHomeomorph ρ H
  let f := stratumProduct ρ H
  have : FiniteDimensional ℝ (orthogonalFixed ρ H) := .of_fact_finrank_eq_succ n
  have : CompactSpace (orthogonalFixedSphere ρ H) := e.compactSpace
  have hf : Continuous f := continuous_stratumProduct ρ H
  have hsmall : ∀ᶠ b in 𝓝 (0 : ℝ), ∀ x ∈ f ⁻¹' {b}, x ∈ V :=
    hf.isClosedMap.eventually_nhds_fiber 0 fun x hx =>
      ho.mem_nhds (hv x ((stratumProduct_eq_zero_iff ρ H x).mp hx))
  obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp hsmall
  obtain ⟨s, hs, hreg⟩ := stratumProduct_regular (n := n) ρ H
  refine ⟨min s (r / 2), lt_min hs (half_pos hr), fun a ha hle => ?_⟩
  let U := {x | f x < a}
  have hlevel (x) (hx : (f ∘ e) x = a) : mfderiv (𝓡 n) 𝓘(ℝ) (f ∘ e) x ≠ 0 :=
    hreg x (ha.trans_eq hx.symm) (hx.le.trans (le_min_iff.mp hle).1)
  have hfr : frontier U = {x | f x = a} := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    change y ∈ e ⁻¹' frontier U ↔ (f ∘ e) y = a
    rw [e.preimage_frontier]
    exact Set.ext_iff.mp (frontier_lt_eq_of_mfderiv_ne_zero (hf.comp e.continuous) a hlevel) y
  refine ⟨isOpen_lt hf continuous_const, fun x hx => ?_, ?_, ?_, isClosed_frontier.isCompact,
    hfr, fun x hx => hlevel x (hfr.subset hx), fun x hx => ?_, ?_⟩
  · exact ((stratumProduct_eq_zero_iff ρ H x).mpr hx).trans_lt ha
  · intro x hx
    have hm : f x ≤ a := closure_lt_subset_le hf continuous_const hx
    refine hsub (y := f x) ?_ x rfl
    rw [dist_zero_right, Real.norm_of_nonneg (stratumProduct_nonneg ρ H x)]
    exact (hm.trans (le_min_iff.mp hle).2).trans_lt (half_lt_self hr)
  · intro q x hx
    exact (stratumProduct_weyl_invariant ρ H q x).trans_lt hx
  · have he : f x = a := hfr.subset hx
    exact stratumProduct_weyl_free ρ H x (ha.trans_eq he.symm)
  · rw [Homeomorph.preimage_frontier]
    exact exists_smoothEmbedding_frontier_lt (contMDiff_stratumProduct (n := n) ρ H)
      a hlevel (by rw [finrank_euclideanSpace_fin])

end KushkuleyBalanov
