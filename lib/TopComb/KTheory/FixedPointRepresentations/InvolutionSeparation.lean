module

public import TauCeti.AlgebraicTopology.Singular.Coefficients.ModTwo
public import TauCeti.Geometry.Manifold.GroupAction.Linearization
public import TopComb.Cech.TopDegreeComponents
public import TopComb.Cohomology.AlexanderDuality.Duality
public import TopComb.TransformationGroups.InvolutionFixedDegrees

@[expose] public section

/-!
# Fixed point sets of codimension one of a smooth involution

Let the group `G = {1, g}` of order two act smoothly on a closed connected manifold `M` of dimension
`k + 1`, with the fixed point set `F`.

* `TopComb.isPreconnected_compl_of_involution`: the complement of the fixed point set of an
  involution on a connected space is connected, if some point `p` and its image are in a connected
  subset of the complement, and if near each fixed point the complement is connected up to the
  involution.
* `TopComb.exists_segments_of_fixed`: this holds near every fixed point of a smooth involution, by
  the linear charts: for two vectors `p`, `q` which are not fixed by a linear involution `σ`, the
  segment `[p, q]` or the segment `[p, σ q]` contains no fixed vector.
* `TopComb.subsingleton_cohomology_mod_two_of_simplyConnected`: for a closed simply connected
  manifold `M` of dimension `k + 1` the group `Ȟᵏ(M; ℤ₂)` is zero, by duality.
* `TopComb.finrank_fixedTangentSubspace_ne_of_isolated`: if `M` is simply connected and `F` has
  an isolated point, then `F` has no component of dimension `k`.

These statements are used for Exercise VI.10 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (p. 367).
-/

noncomputable section

open Set Topology Function MulAction Module CategoryTheory CategoryTheory.Limits TauCeti
open scoped Manifold ContDiff

namespace TopComb

/-! ### The complement of the fixed point set -/

section Topology

variable {X : Type*} [TopologicalSpace X] {T : X → X} {F : Set X}

/-- **Invariant open and closed parts of the complement**: let the complement of the set `F`
without interior points be connected up to the involution `T` near each point of `F`. Then a
nonempty `T`-invariant subset `P` of the complement which is open together with its complement in
`Fᶜ` is all of `Fᶜ`. -/
theorem eq_compl_of_invariant [PreconnectedSpace X] (hint : interior F = ∅)
    (hloc : ∀ z ∈ F, ∃ V ∈ 𝓝 z, ∀ p ∈ V, p ∉ F → ∀ q ∈ V, q ∉ F →
      ∃ S ⊆ Fᶜ, IsPreconnected S ∧ p ∈ S ∧ (q ∈ S ∨ T q ∈ S))
    {P Q : Set X} (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Fᶜ) (hd : Disjoint P Q)
    (hTP : ∀ x, T x ∈ P → x ∈ P) (hne : P.Nonempty) : P = Fᶜ := by
  have hS : ∀ S ⊆ Fᶜ, IsPreconnected S → ∀ p ∈ S, p ∈ P → S ⊆ P := fun S hSF hS p hp hpP =>
    hS.subset_left_of_subset_union hP hQ hd (hPQ ▸ hSF) ⟨p, hp, hpP⟩
  let W : Set X := {z | ∀ᶠ y in 𝓝 z, y ∉ F → y ∈ P}
  let W' : Set X := {z | ∀ᶠ y in 𝓝 z, y ∉ F → y ∈ Q}
  have hW : IsOpen W := isOpen_iff_mem_nhds.2 fun z hz => eventually_eventually_nhds.2 hz
  have hW' : IsOpen W' := isOpen_iff_mem_nhds.2 fun z hz => eventually_eventually_nhds.2 hz
  have hu : (univ : Set X) ⊆ W ∪ W' := by
    intro z _
    by_cases hz : z ∈ F
    · obtain ⟨V, hV, h⟩ := hloc z hz
      by_cases hp : ∃ p ∈ V, p ∈ P
      · obtain ⟨p, hpV, hpP⟩ := hp
        have hpF : p ∉ F := (hPQ.subset (.inl hpP) : p ∈ Fᶜ)
        refine .inl (Filter.mem_of_superset hV fun q hq hqF => ?_)
        obtain ⟨S, hSF, hSc, hpS, h1 | h1⟩ := h p hpV hpF q hq hqF
        · exact hS S hSF hSc p hpS hpP h1
        · exact hTP q (hS S hSF hSc p hpS hpP h1)
      · refine .inr (Filter.mem_of_superset hV fun q hq hqF => ?_)
        exact (hPQ.superset hqF).resolve_left fun h1 => hp ⟨q, hq, h1⟩
    · rcases hPQ.superset hz with h | h
      · exact .inl (Filter.mem_of_superset (hP.mem_nhds h) fun y hy _ => hy)
      · exact .inr (Filter.mem_of_superset (hQ.mem_nhds h) fun y hy _ => hy)
  refine Subset.antisymm (hPQ ▸ subset_union_left) fun z hz => ?_
  by_contra hzP
  have hzQ : z ∈ Q := (hPQ.superset hz).resolve_left hzP
  obtain ⟨p, hp⟩ := hne
  obtain ⟨y, -, hy, hy'⟩ := isPreconnected_univ W W' hW hW' hu
    ⟨p, mem_univ p, Filter.mem_of_superset (hP.mem_nhds hp) fun y hy _ => hy⟩
    ⟨z, mem_univ z, Filter.mem_of_superset (hQ.mem_nhds hzQ) fun y hy _ => hy⟩
  have h : y ∈ interior F := mem_interior_iff_mem_nhds.2 (by
    filter_upwards [hy, hy'] with w h1 h2
    by_contra hw
    exact disjoint_left.1 hd (h1 hw) (h2 hw))
  rw [hint] at h
  exact h

/-- **The complement of the fixed point set**: let `T` be an involution on a connected space with
the closed fixed point set `F`, without interior points, such that the complement is connected up to
`T` near each point of `F`. If some `p ∉ F` and its image `T p` are in a connected subset of the
complement, then the complement is connected. -/
theorem isPreconnected_compl_of_involution [PreconnectedSpace X] (hTc : Continuous T)
    (hT : Involutive T) (hF : IsClosed F) (hTF : ∀ x, T x ∈ F ↔ x ∈ F) (hint : interior F = ∅)
    (hloc : ∀ z ∈ F, ∃ V ∈ 𝓝 z, ∀ p ∈ V, p ∉ F → ∀ q ∈ V, q ∉ F →
      ∃ S ⊆ Fᶜ, IsPreconnected S ∧ p ∈ S ∧ (q ∈ S ∨ T q ∈ S))
    {p : X} {S : Set X} (hS : IsPreconnected S) (hSF : S ⊆ Fᶜ) (hp : p ∈ S) (hTp : T p ∈ S) :
    IsPreconnected Fᶜ := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U U' hU hU' hcov hdis
  -- the statement for the part `P` which contains `p`
  have key : ∀ P Q : Set X, IsOpen P → IsOpen Q → P ∪ Q = Fᶜ → Disjoint P Q → p ∈ P → Q = ∅ := by
    intro P Q hP hQ hPQ hd hpP
    have hTpP : T p ∈ P :=
      hS.subset_left_of_subset_union hP hQ hd (hPQ ▸ hSF) ⟨p, hp, hpP⟩ hTp
    have h := eq_compl_of_invariant (P := P ∩ T ⁻¹' P) (Q := Q ∪ T ⁻¹' Q) hint hloc
      (hP.inter (hP.preimage hTc)) (hQ.union (hQ.preimage hTc)) (by
        ext x
        have h1 : ∀ x, x ∈ P ∨ x ∈ Q ↔ x ∉ F := fun x => Set.ext_iff.1 hPQ x
        have h2 := h1 x
        have h3 := h1 (T x)
        rw [hTF] at h3
        simp only [mem_union, mem_inter_iff, mem_preimage, mem_compl_iff]
        tauto) (by
        rw [disjoint_left] at hd ⊢
        rintro x ⟨h1, h2⟩ (h3 | h3)
        · exact hd h1 h3
        · exact hd h2 h3) (fun x hx => ⟨by simpa only [mem_preimage, hT x] using hx.2, hx.1⟩)
      ⟨p, hpP, hTpP⟩
    refine eq_empty_of_forall_notMem fun x hx => disjoint_left.1 hd ?_ hx
    exact (h.superset (hPQ.subset (.inr hx))).1
  have hFo : IsOpen Fᶜ := hF.isOpen_compl
  have hPQ : Fᶜ ∩ U ∪ Fᶜ ∩ U' = Fᶜ := by rw [← inter_union_distrib_left, inter_eq_left.2 hcov]
  have hd : Disjoint (Fᶜ ∩ U) (Fᶜ ∩ U') := by
    rw [disjoint_iff_inter_eq_empty, ← inter_inter_distrib_left, hdis]
  rcases hPQ.superset (hSF hp) with h | h
  · have h1 := key _ _ (hFo.inter hU) (hFo.inter hU') hPQ hd h
    rw [h1, union_empty] at hPQ
    exact .inl (inter_eq_left.1 hPQ)
  · have h1 := key _ _ (hFo.inter hU') (hFo.inter hU) (by rw [union_comm, hPQ]) hd.symm h
    rw [h1, empty_union] at hPQ
    exact .inr (inter_eq_left.1 hPQ)

end Topology

/-! ### Linear charts of an involution -/

section Linear

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Segments without fixed vectors**: let `p` and `q` be vectors which are not fixed by the linear
involution `σ`. Then the segment `[p, q]` or the segment `[p, σ q]` contains no fixed vector. -/
theorem forall_segment_ne_or {σ : E →ₗ[ℝ] E} (hσ : ∀ v, σ (σ v) = v) {p q : E} (hp : σ p ≠ p)
    (hq : σ q ≠ q) : (∀ w ∈ segment ℝ p q, σ w ≠ w) ∨ ∀ w ∈ segment ℝ p (σ q), σ w ≠ w := by
  by_contra! h
  obtain ⟨⟨_, ⟨a, b, ha, hb, hab, rfl⟩, h1⟩, _, ⟨c, d, hc, hd, hcd, rfl⟩, h2⟩ := h
  have hp' : p - σ p ≠ 0 := sub_ne_zero.2 hp.symm
  have hq' : q - σ q ≠ 0 := sub_ne_zero.2 hq.symm
  rw [map_add, map_smul, map_smul] at h1 h2
  rw [hσ] at h2
  have h3 : a • (p - σ p) = -(b • (q - σ q)) := by
    rw [← sub_eq_zero] at h1 ⊢
    rw [← neg_eq_zero, ← h1]
    module
  have h4 : c • (p - σ p) = d • (q - σ q) := by
    rw [← sub_eq_zero] at h2 ⊢
    rw [← neg_eq_zero, ← h2]
    module
  have h5 : (a * d + b * c) • (q - σ q) = 0 := by
    have h6 := congrArg (a • ·) h4
    have h7 := congrArg (c • ·) h3
    simp only [smul_neg, smul_smul] at h6 h7
    rw [mul_comm c a, h6, mul_comm c b] at h7
    rw [add_smul, h7, neg_add_cancel]
  have h6 := (smul_eq_zero.1 h5).resolve_right hq'
  have h7 : a * d = 0 := by nlinarith [mul_nonneg ha hd, mul_nonneg hb hc]
  rcases mul_eq_zero.1 h7 with rfl | rfl
  · rw [zero_add] at hab
    rw [zero_smul, hab, one_smul, eq_comm, neg_eq_zero] at h3
    exact hq' h3
  · rw [add_zero] at hcd
    rw [zero_smul, hcd, one_smul] at h4
    exact hp' h4

end Linear

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : Type} [Group G] [MulAction G M]

omit [TopologicalSpace M] in
/-- A point is fixed by a group `{1, g}` of order two if it is fixed by `g`. -/
theorem mem_fixedPoints_iff_of_card_two (hG : Nat.card G = 2) {g : G} (hg : g ≠ 1) {z : M} :
    z ∈ fixedPoints G M ↔ g • z = z := by
  refine ⟨fun h => h g, fun h a => ?_⟩
  obtain ⟨u, v, -, huv⟩ := Nat.card_eq_two_iff.1 hG
  have h' := fun b : G => (huv.superset (mem_univ b) : b = u ∨ b = v)
  have ha : a = 1 ∨ a = g := by
    rcases h' a with h1 | h1 <;> rcases h' 1 with h2 | h2 <;> rcases h' g with h3 | h3 <;> simp_all
  rcases ha with rfl | rfl
  · exact one_smul _ _
  · exact h

/-- **Linear charts of an involution**: let `G = {1, g}` act by smooth maps on the manifold `M`, and
let `z` be a fixed point. In each neighbourhood `N` of `z` there is a neighbourhood of `z` which is
the homeomorphic image of a convex open subset `C` of the model space `E`, such that `g` corresponds
to a linear involution `σ` which preserves `C`. -/
theorem exists_linear_chart (hG : Nat.card G = 2) (hs : ∀ a : G, ContMDiff I I ∞ fun y : M => a • y)
    {g : G} (hg : g ≠ 1) {z : M} (hz : ∀ a : G, a • z = z) {N : Set M} (hN : N ∈ 𝓝 z) :
    ∃ (e : OpenPartialHomeomorph M E) (σ : E →ₗ[ℝ] E) (C : Set E), IsOpen C ∧ Convex ℝ C ∧ 0 ∈ C ∧
      C ⊆ e.target ∧ e.symm 0 = z ∧ e.symm '' C ⊆ N ∧ (∀ v, σ (σ v) = v) ∧ (∀ v ∈ C, σ v ∈ C) ∧
      (∀ v ∈ C, g • e.symm v = e.symm (σ v)) ∧
      ∀ v ∈ C, (∀ a : G, a • e.symm v = e.symm v) ↔ σ v = v := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have hgg : g * g = 1 := by
    have h := pow_card_eq_one' (x := g)
    rwa [hG, sq] at h
  obtain ⟨ρ, e, hze, hez, -, -, he, -⟩ :=
    exists_equivariant_contMDiff_chart (I := I) hs (by simp) hz
  have h0 : (0 : E) ∈ e.target := hez ▸ e.map_source hze
  have hz0 : e.symm 0 = z := by rw [← hez, e.left_inv hze]
  have hO : e.target ∩ e.symm ⁻¹' interior N ∈ 𝓝 (0 : E) :=
    (e.isOpen_inter_preimage_symm isOpen_interior).mem_nhds
      ⟨h0, by rw [mem_preimage, hz0]; exact mem_interior_iff_mem_nhds.2 hN⟩
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.1 hO
  let σ : E →L[ℝ] E := ρ g
  have hσ : ∀ v, σ (σ v) = v := fun v => by
    change ρ g (ρ g v) = v
    rw [← mul_apply_eq_comp, ← map_mul, hgg, map_one]
    rfl
  let C : Set E := Metric.ball 0 r ∩ σ ⁻¹' Metric.ball 0 r
  have hCt : C ⊆ e.target := fun v hv => (hB hv.1).1
  have hσC : ∀ v ∈ C, σ v ∈ C := fun v hv => ⟨hv.2, by rw [mem_preimage, hσ]; exact hv.1⟩
  have hgC : ∀ v ∈ C, g • e.symm v = e.symm (σ v) := fun v hv => by
    have h := he g (e.symm v) (e.map_target (hCt hv))
    refine e.injOn h.1 (e.map_target (hCt (hσC v hv))) ?_
    rw [h.2, e.right_inv (hCt hv), e.right_inv (hCt (hσC v hv))]
  refine ⟨e, σ.toLinearMap, C, Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage σ.continuous),
    (convex_ball 0 r).inter ((convex_ball 0 r).linear_preimage σ.toLinearMap),
    ⟨Metric.mem_ball_self hr, by simpa using hr⟩, hCt, hz0, ?_, hσ, hσC, hgC, fun v hv => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact interior_subset (hB hv.1).2
  · refine (mem_fixedPoints_iff_of_card_two hG hg).trans ?_
    rw [hgC v hv]
    exact ⟨fun h => e.symm.injOn (hCt (hσC v hv)) (hCt hv) h, fun h => congrArg e.symm h⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The image of an open neighbourhood of `0` under the inverse of a chart. -/
theorem image_symm_mem_nhds {e : OpenPartialHomeomorph M E} {C : Set E} (hC : IsOpen C)
    (hCt : C ⊆ e.target) {v : E} (hv : v ∈ C) : e.symm '' C ∈ 𝓝 (e.symm v) :=
  (e.symm.isOpen_image_of_subset_source hC hCt).mem_nhds ⟨v, hv, rfl⟩

/-- **The complement of the fixed point set near a fixed point** of a smooth involution is connected
up to the involution. -/
theorem exists_segments_of_fixed (hG : Nat.card G = 2)
    (hs : ∀ a : G, ContMDiff I I ∞ fun y : M => a • y) {g : G} (hg : g ≠ 1) {z : M}
    (hz : z ∈ fixedPoints G M) : ∃ V ∈ 𝓝 z, ∀ p ∈ V, p ∉ fixedPoints G M → ∀ q ∈ V,
      q ∉ fixedPoints G M → ∃ S ⊆ (fixedPoints G M)ᶜ, IsPreconnected S ∧ p ∈ S ∧
        (q ∈ S ∨ g • q ∈ S) := by
  obtain ⟨e, σ, C, hCo, hC, h0, hCt, hz0, -, hσ, hσC, hgC, hfix⟩ :=
    exists_linear_chart hG hs hg hz Filter.univ_mem
  refine ⟨e.symm '' C, hz0 ▸ image_symm_mem_nhds hCo hCt h0, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ hpF _ ⟨q, hq, rfl⟩ hqF
  have hc : ∀ q ∈ C, (∀ w ∈ segment ℝ p q, σ w ≠ w) →
      e.symm '' segment ℝ p q ⊆ (fixedPoints G M)ᶜ ∧ IsPreconnected (e.symm '' segment ℝ p q) := by
    intro q hq h
    have hsC := hC.segment_subset hp hq
    refine ⟨?_, (convex_segment p q).isPreconnected.image _
      (e.continuousOn_symm.mono (hsC.trans hCt))⟩
    rintro _ ⟨w, hw, rfl⟩ hwF
    exact h w hw ((hfix w (hsC hw)).1 hwF)
  rcases forall_segment_ne_or hσ (fun h => hpF ((hfix p hp).2 h))
    (fun h => hqF ((hfix q hq).2 h)) with h | h
  · obtain ⟨h1, h2⟩ := hc q hq h
    exact ⟨_, h1, h2, ⟨p, left_mem_segment ℝ p q, rfl⟩, .inl ⟨q, right_mem_segment ℝ p q, rfl⟩⟩
  · obtain ⟨h1, h2⟩ := hc (σ q) (hσC q hq) h
    exact ⟨_, h1, h2, ⟨p, left_mem_segment ℝ p _, rfl⟩,
      .inr ⟨σ q, right_mem_segment ℝ p _, (hgC q hq).symm⟩⟩

/-- **Interior points of the fixed point set**: if the fixed point set of a smooth involution on a
connected manifold has an interior point, then all points are fixed. -/
theorem interior_fixedPoints_eq_empty_or [PreconnectedSpace M] [T2Space M] (hG : Nat.card G = 2)
    (hs : ∀ a : G, ContMDiff I I ∞ fun y : M => a • y) :
    interior (fixedPoints G M) = ∅ ∨ fixedPoints G M = univ := by
  have : ContinuousConstSMul G M := ⟨fun a => (hs a).continuous⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hF : IsClosed (fixedPoints G M) := isClosed_fixedPoints_of_continuousConstSMul
  have hcl : IsClosed (interior (fixedPoints G M)) := by
    refine isClosed_of_closure_subset fun z hz => ?_
    have hzF : z ∈ fixedPoints G M := hF.closure_subset_iff.2 interior_subset hz
    obtain ⟨e, σ, C, hCo, hC, h0, hCt, hz0, -, hσ, hσC, hgC, hfix⟩ :=
      exists_linear_chart hG hs hg hzF Filter.univ_mem
    have hN : e.symm '' C ∈ 𝓝 z := hz0 ▸ image_symm_mem_nhds hCo hCt h0
    obtain ⟨_, ⟨v, hv, rfl⟩, hvF⟩ := mem_closure_iff_nhds.1 hz _ hN
    have hσ1 : ∀ w, σ w = w := by
      have h1 : ∀ᶠ y in 𝓝 v, y ∈ C ∧ e.symm y ∈ fixedPoints G M :=
        (hCo.eventually_mem hv).and ((e.continuousAt_symm (hCt hv)).eventually
          (mem_interior_iff_mem_nhds.1 hvF))
      intro w
      have h2 : Filter.Tendsto (fun t : ℝ => v + t • w) (𝓝[≠] 0) (𝓝 v) := by
        have h3 : Continuous fun t : ℝ => v + t • w := by fun_prop
        simpa using (h3.tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨t, ⟨htC, htF⟩, ht⟩ := ((h2.eventually h1).and self_mem_nhdsWithin).exists
      have h4 := (hfix _ htC).1 htF
      have h5 := (hfix v hv).1 (interior_subset hvF)
      rw [map_add, map_smul, h5, add_right_inj] at h4
      exact smul_right_injective E ht h4
    refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset hN ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact (hfix w hw).2 (hσ1 w)
  rcases isClopen_iff.1 ⟨hcl, isOpen_interior⟩ with h | h
  · exact .inl h
  · exact .inr (univ_subset_iff.1 (h.symm.subset.trans interior_subset))

/-- **Isolated fixed points**: if a smooth involution of a connected manifold of dimension at least
two has an isolated fixed point, then the complement of the fixed point set is connected. -/
theorem isPreconnected_compl_fixedPoints_of_isolated [PreconnectedSpace M] [T2Space M]
    (hd : 2 ≤ finrank ℝ E) (hG : Nat.card G = 2) (hs : ∀ a : G, ContMDiff I I ∞ fun y : M => a • y)
    {x : M} (hx : x ∈ fixedPoints G M) (hiso : ∃ N ∈ 𝓝 x, ∀ z ∈ N, z ∈ fixedPoints G M → z = x) :
    IsPreconnected (fixedPoints G M)ᶜ := by
  have : ContinuousConstSMul G M := ⟨fun a => (hs a).continuous⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hgg : g * g = 1 := by
    have h := pow_card_eq_one' (x := g)
    rwa [hG, sq] at h
  obtain ⟨N, hN, hNx⟩ := hiso
  obtain ⟨e, σ, C, hCo, hC, h0, hCt, hz0, hCN, hσ, hσC, hgC, hfix⟩ :=
    exists_linear_chart hG hs hg hx hN
  have hne : ∀ w ∈ C, w ≠ 0 → e.symm w ∉ fixedPoints G M := fun w hw hw0 hwF => hw0 (by
    have h := (hNx _ (hCN ⟨w, hw, rfl⟩) hwF).trans hz0.symm
    exact e.symm.injOn (hCt hw) (hCt h0) h)
  -- two independent vectors in `C`
  obtain ⟨a, b, hab⟩ : ∃ a b : E, LinearIndependent ℝ ![a, b] := by
    obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hd
    exact ⟨f 0, f 1, by convert hf using 1; ext i; fin_cases i <;> rfl⟩
  have hsm : ∀ v : E, ∀ᶠ t in 𝓝[≠] (0 : ℝ), t • v ∈ C := fun v => by
    have h3 : Continuous fun t : ℝ => t • v := by fun_prop
    exact ((h3.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (hCo.mem_nhds (by simpa using h0))
  obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := (((hsm a).and (hsm b)).and self_mem_nhdsWithin).exists
  have ht : t ≠ 0 := ht
  have hind : ∀ c d : ℝ, c • t • a + d • t • b = 0 → c = 0 ∧ d = 0 := fun c d h => by
    have h1 := LinearIndependent.pair_iff.1 hab (c * t) (d * t) (by
      rwa [mul_smul, mul_smul])
    exact ⟨(mul_eq_zero.1 h1.1).resolve_right ht, (mul_eq_zero.1 h1.2).resolve_right ht⟩
  -- `σ` is `-1`
  have hσ1 : σ (t • a) = -(t • a) := by
    have h1 : (1 / 2 : ℝ) • (t • a) + (1 / 2 : ℝ) • σ (t • a) ∈ C :=
      hC ht1 (hσC _ ht1) (by norm_num) (by norm_num) (by norm_num)
    by_contra h
    refine hne _ h1 (fun h2 => h ?_) ((hfix _ h1).2 ?_)
    · rw [← smul_add, smul_eq_zero] at h2
      exact eq_neg_of_add_eq_zero_right (h2.resolve_left (by norm_num))
    · rw [map_add, map_smul σ (1 / 2 : ℝ) (t • a), map_smul σ (1 / 2 : ℝ) (σ _),
        hσ, add_comm]
  have hneg : -(t • a) ∈ C := hσ1 ▸ hσC _ ht1
  have hS : ∀ p ∈ C, ∀ q ∈ C, (0 : E) ∉ segment ℝ p q →
      e.symm '' segment ℝ p q ⊆ (fixedPoints G M)ᶜ ∧ IsPreconnected (e.symm '' segment ℝ p q) := by
    intro p hp q hq h
    have hsC := hC.segment_subset hp hq
    refine ⟨?_, (convex_segment p q).isPreconnected.image _
      (e.continuousOn_symm.mono (hsC.trans hCt))⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hne w (hsC hw) fun h1 => h (h1 ▸ hw)
  obtain ⟨h1, h2⟩ := hS _ ht1 _ ht2 (by
    rintro ⟨c, d, -, -, hcd, h⟩
    obtain ⟨rfl, rfl⟩ := hind c d h
    norm_num at hcd)
  obtain ⟨h3, h4⟩ := hS _ ht2 _ hneg (by
    rintro ⟨c, d, -, -, hcd, h⟩
    obtain ⟨h5, rfl⟩ := hind (-d) c (by rw [neg_smul, ← smul_neg, add_comm, h])
    rw [neg_eq_zero] at h5
    norm_num [h5] at hcd)
  have hpF : e.symm (t • a) ∉ fixedPoints G M := h1 ⟨_, left_mem_segment ℝ _ _, rfl⟩
  refine isPreconnected_compl_of_involution (T := fun y : M => g • y)
    (continuous_const_smul g) (fun y => (smul_smul g g y).trans (by rw [hgg, one_smul]))
    isClosed_fixedPoints_of_continuousConstSMul (fun y => ?_)
    ((interior_fixedPoints_eq_empty_or hG hs).resolve_right fun h =>
      hpF (h ▸ mem_univ _))
    (fun z hz => exists_segments_of_fixed hG hs hg hz)
    (h2.union (e.symm (t • b)) (mem_image_of_mem _ (right_mem_segment ℝ _ _))
      (mem_image_of_mem _ (left_mem_segment ℝ _ _)) h4) (union_subset h1 h3)
    (.inl ⟨_, left_mem_segment ℝ _ _, rfl⟩) (.inr ⟨_, right_mem_segment ℝ _ _, ?_⟩)
  · rw [mem_fixedPoints_iff_of_card_two hG hg, mem_fixedPoints_iff_of_card_two hG hg, smul_smul,
      hgg, one_smul, eq_comm]
  · exact (congrArg e.symm hσ1).symm.trans (hgC _ ht1).symm

end Smooth

/-! ### Cohomology in codimension one -/

section Duality

variable {M : Type} [TopologicalSpace M]

/-- The first homology group of a simply connected space vanishes for all coefficient rings. -/
theorem isZero_singularHomology_one_of_simplyConnected [SimplyConnectedSpace M] (R : Type)
    [Ring R] : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) 1).obj
      (ModuleCat.of R R)).obj (TopCat.of M)) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have hsub : ∀ (y : M) (k : ℕ), k ≤ 1 → Subsingleton (HomotopyGroup (Fin k) M y) := by
    intro y k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero y).1 inferInstance
    · exact HomotopyGroup.pi1EquivFundamentalGroup.subsingleton
  have hf : (ContinuousMap.const PUnit.{1} x).IsNConnected 1 := by
    refine ⟨fun y => ⟨PUnit.unit, PathConnectedSpace.joined _ _⟩, fun k hk _ => ?_,
      fun k hk _ => ?_⟩
    · obtain rfl : k = 0 := by omega
      have := (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero PUnit.unit.{1}).1
        inferInstance
      exact fun a b _ => Subsingleton.elim a b
    · have := hsub x k hk
      exact fun b => ⟨default, Subsingleton.elim (α := HomotopyGroup (Fin k) M x) _ _⟩
  have he := hf.epi_singularHomologyMap R le_rfl
  exact @IsZero.of_epi _ _ _ _ _ _ he (isZero_singularHomologyFunctor_of_contractibleSpace _
    (TopCat.of PUnit.{1}) one_ne_zero)

variable [T2Space M] [SecondCountableTopology M] [CompactSpace M] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

/-- **Cohomology of a closed simply connected manifold in codimension one**: if `M` has dimension
`k + 1`, then `Ȟᵏ(M; ℤ₂) ≅ H₁(M; ℤ₂) = 0`. -/
theorem subsingleton_cohomology_mod_two_of_simplyConnected [SimplyConnectedSpace M] {k : ℕ}
    (hd : finrank ℝ E = k + 1) :
    Subsingleton (Cech.cohomology PUnit.{1} M ∅ (Smith.fieldCoeff.{0, 0} (ZMod 2)) k) := by
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (E := E) (M := M) hd
  have hb := AlexanderDuality.bijective_duality o hd (Cech.modCoeff.{0} 2) (Z := TopCat.of M)
    (j := 𝟙 _) (C := ∅) IsOpenEmbedding.id (by simp) k 1 rfl
  have h₁ : Subsingleton (AlexanderDuality.singularHomology (Cech.modCoeff.{0} 2) 1
      (TopCat.of M)) := by
    refine ModuleCat.subsingleton_of_isZero ((TopCat.isZero_singularHomology_modTwo_iff _ 1).2 ?_)
    refine (isZero_singularHomology_one_of_simplyConnected (M := M) (ZMod 2)).of_iso ?_
    exact ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).mapIso
      (ULift.moduleEquiv : ULift.{0} (ZMod 2) ≃ₗ[ZMod 2] ZMod 2).toModuleIso).app _
  have h₂ : Subsingleton (Cech.cohomology PUnit.{1} M ∅ (Cech.modCoeff.{0} 2) k) :=
    hb.1.subsingleton
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (Cech.modCohomologyIso 2 .rel (∅ : Set M) k).toLinearEquiv.toEquiv.subsingleton

/-- **Isolated fixed points and components of codimension one**: a smooth involution of a closed
simply connected manifold of dimension `k + 1 ≥ 2` with an isolated fixed point has no component of
the fixed point set of dimension `k`. -/
theorem finrank_fixedTangentSubspace_ne_of_isolated [SimplyConnectedSpace M]
    [IsManifold 𝓘(ℝ, E) ∞ M]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG) [J.Boundaryless]
    {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G]
    [CompactSpace G] [MulAction G M] [ContMDiffSMul J 𝓘(ℝ, E) ∞ G M] (hG : Nat.card G = 2) {k : ℕ}
    (hd : finrank ℝ E = k + 1) (hk : k ≠ 0) {x : M} (hx : x ∈ fixedPoints G M)
    (hiso : ∃ N ∈ 𝓝 x, ∀ z ∈ N, z ∈ fixedPoints G M → z = x) (y : fixedPoints G M) :
    finrank ℝ (fixedTangentSubspace 𝓘(ℝ, E) G (y : M)) ≠ k := by
  intro hy
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup J ∞
  have hs : ∀ a : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun z : M => a • z := fun a =>
    (contMDiff_smul (I := J) (n := ∞)).comp (contMDiff_const.prodMk contMDiff_id)
  have : ContinuousConstSMul G M := ⟨fun a => (hs a).continuous⟩
  have hF : IsClosed (fixedPoints G M) := isClosed_fixedPoints_of_continuousConstSMul
  have : CompactSpace (fixedPoints G M) := isCompact_iff_compactSpace.1 hF.isCompact
  have hE := isLocallyEuclideanAt_fixedPoints_of_contMDiffSMul 𝓘(ℝ, E) J (G := G) (M := M)
  have h₁ := Cech.not_subsingleton_of_isLocallyEuclideanAt (fun z => ⟨_, hE z⟩) (hy ▸ hE y)
  have h₂ := subsingleton_cohomology_mod_two_of_simplyConnected (M := M) (E := E) hd
  refine Cech.not_isPreconnected_compl_of_not_surjective_of_compactSpace
    (AlexanderDuality.isLocallyEuclidean_of_finrank_eq (E := E) hd) hF (fun h => h₁ ?_)
    (isPreconnected_compl_fixedPoints_of_isolated (by omega) hG hs hx hiso)
  exact h.subsingleton

end Duality
end TopComb
