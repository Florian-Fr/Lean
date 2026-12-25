module

public import TopComb.Smooth.HaarAverage
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Geometry.Lie.Basic
public import Mathlib.Analysis.Convex.Integral
public import DifferentialGeometry.Topology.Morse.RegularLevel.VectorField
public import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport

/-!
# Invariant fields along which a function decreases

Let a compact Lie group `G` act smoothly on a boundaryless manifold `N`, and let `f : N → ℝ` be a
smooth invariant function.

* `exists_invariant_field`: if `f` has no critical point on the compact set `C`, there is an
  invariant smooth field with compact support along which `f` changes at a rate in `[-1, 0]`, and at
  the rate `-1` on `C`.
* `exists_equivariant_sublevel_diffeomorph`: if `f⁻¹[a, b]` is compact and contains no critical
  point, an equivariant diffeomorphism of `N` maps the sublevel set of `a` onto that of `b`.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Function Bundle TauCeti Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Analysis.ODE

namespace TopComb.SemifreeDisks

/-! ### Functions of one variable -/

/-- The values of a function whose derivative lies in `[-1, 0]`. -/
theorem le_of_deriv_mem_Icc {h h' : ℝ → ℝ} (hd : ∀ t, HasDerivAt h (h' t) t)
    (hr : ∀ t, h' t ∈ Icc (-1 : ℝ) 0) {s t : ℝ} (hst : s ≤ t) :
    h t ≤ h s ∧ h s - (t - s) ≤ h t := by
  refine ⟨antitone_of_hasDerivAt_nonpos hd (fun t => (hr t).2) hst, ?_⟩
  have h1 : Monotone fun t => h t + t :=
    monotone_of_hasDerivAt_nonneg (fun t => (hd t).add (hasDerivAt_id t))
      fun t => by
        have := (hr t).1
        change 0 ≤ h' t + 1
        linarith
  have : h s + s ≤ h t + t := h1 hst
  linarith

/-- If the derivative is `-1` on `[s, t]`, the function decreases by `t - s`. -/
theorem eq_sub_of_deriv_eq {h h' : ℝ → ℝ} (hd : ∀ t, HasDerivAt h (h' t) t) {s t : ℝ}
    (hst : s ≤ t) (hr : ∀ r ∈ Icc s t, h' r = -1) : h t = h s - (t - s) := by
  have h1 := constant_of_has_deriv_right_zero (f := fun t => h t + t) (a := s) (b := t)
    (fun r _ => ((hd r).add (hasDerivAt_id r)).continuousAt.continuousWithinAt)
    (fun r hr' => by
      have := (hd r).add (hasDerivAt_id r)
      rw [hr r (Ico_subset_Icc_self hr'), neg_add_cancel] at this
      exact this.hasDerivWithinAt) t (right_mem_Icc.2 hst)
  linarith

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [MulAction G N]
  [LieGroup I ∞ G] [CompactSpace G] [T2Space G] [ContMDiffSMul I J ∞ G N]
  [FiniteDimensional ℝ EN] [J.Boundaryless]
  [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]

omit [SigmaCompactSpace N] in
include I in
/-- **Averaging a field with values in convex sets.** If the values of a smooth field lie in closed
convex sets that the action permutes, there is an invariant field with this property, supported in
the saturation of the support. -/
theorem exists_invariant_field_mem_convex {S : ∀ u : N, Set (TangentSpace J u)}
    (hconv : ∀ u, Convex ℝ (S u : Set EN)) (hcl : ∀ u, IsClosed (S u : Set EN))
    (hS : ∀ (g : G) (u : N), ∀ z ∈ S u, mfderiv J J (fun y : N ↦ g • y) u z ∈ S (g • u))
    {X : (u : N) → TangentSpace J u}
    (hX : ContMDiff J J.tangent ∞ (fun u ↦ (⟨u, X u⟩ : TangentBundle J N)))
    (hXS : ∀ u, X u ∈ S u) (hXc : IsCompact (tsupport X)) :
    ∃ Z : (u : N) → TangentSpace J u,
      ContMDiff J J.tangent ∞ (fun u ↦ (⟨u, Z u⟩ : TangentBundle J N)) ∧
      IsCompact (tsupport Z) ∧ (∀ u, Z u ∈ S u) ∧
      ∀ (g : G) u, mfderiv J J (fun y : N ↦ g • y) u (Z u) = Z (g • u) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have hSc : ∀ {x u : N} (_ : x = u) {z : EN}, z ∈ (S x : Set EN) → z ∈ (S u : Set EN) := by
    rintro x _ rfl z hz
    exact hz
  refine ⟨averageVectorField J (haarProb G) X, contMDiff_averageVectorField (J := I) hX, ?_,
    fun u ↦ ?_, mfderiv_smul_averageVectorField (J := I) _ X⟩
  · -- The support lies in the compact set `G · supp X`.
    have hsm : Continuous fun p : G × N ↦ p.1 • p.2 :=
      (contMDiff_smul (I := I) (I' := J) (n := ∞)).continuous
    have hK : IsCompact ((fun p : G × N ↦ p.1 • p.2) '' (univ ×ˢ tsupport X)) :=
      (isCompact_univ.prod hXc).image hsm
    refine hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hK.isClosed)
    intro u hu
    by_contra hnot
    refine hu ?_
    have h0 (g : G) : averageVectorFieldIntegrand J X u g = 0 := by
      have h1 : X (g • u) = 0 := by
        by_contra h2
        exact hnot ⟨(g⁻¹, g • u), ⟨mem_univ _, subset_closure h2⟩, inv_smul_smul g u⟩
      change mfderiv J J (fun y : N ↦ g⁻¹ • y) (g • u) (X (g • u)) = 0
      rw [h1]
      exact map_zero _
    change (∫ g, averageVectorFieldIntegrand J X u g ∂haarProb G : EN) = 0
    simp only [h0]
    exact integral_zero _ _
  have hmem (g : G) : averageVectorFieldIntegrand J X u g ∈ (S u : Set EN) :=
    hSc (inv_smul_smul g u) (hS g⁻¹ (g • u) _ (hXS (g • u)))
  have hf : ContMDiff (I.prod J) J ∞ (uncurry fun (a : G) (y : N) ↦ a⁻¹ • y) :=
    (contMDiff_smul (I := I) (I' := J)).comp
      (((contMDiff_inv I (n := ∞)).comp contMDiff_fst).prodMk contMDiff_snd)
  have hu : ContMDiff I J ∞ (fun a : G ↦ a • u) :=
    (contMDiff_smul (I := I) (I' := J) (n := ∞)).comp (contMDiff_id.prodMk contMDiff_const)
  have h1 := (hf.contMDiff_tangentMap_family (n := ∞) (by simp)).comp
    (contMDiff_id.prodMk (hX.comp hu))
  have h2 : Continuous fun a : G ↦
      (⟨u, averageVectorFieldIntegrand (E := EN) J X u a⟩ : TangentBundle J N) := by
    refine h1.continuous.congr fun a ↦ ?_
    exact tangentBundle_mk_congr (inv_smul_smul a u) _
  have h3 : Continuous fun a : G ↦ averageVectorFieldIntegrand J X u a :=
    (FiberBundle.totalSpaceMk_isInducing EN (TangentSpace J : N → Type _) u).continuous_iff.2 h2
  exact Convex.integral_mem (E := EN) (μ := haarProb G) (hconv u) (hcl u) (ae_of_all _ hmem)
    (h3.integrable_of_hasCompactSupport (.of_compactSpace _))

include I in
omit [LieGroup I ∞ G] [CompactSpace G] [T2Space G] [FiniteDimensional ℝ EN] [J.Boundaryless]
  [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The differential of an invariant function on translated vectors. -/
theorem mfderiv_smul_of_invariant {f : N → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f)
    (hfG : ∀ (g : G) u, f (g • u) = f u) (g : G) (u : N) (z : TangentSpace J u) :
    mvfderiv J f (g • u) (mfderiv J J (fun y : N ↦ g • y) u z) =
      mvfderiv J f u z := by
  have hg : MDifferentiableAt J J (fun y : N ↦ g • y) u :=
    (ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) g).mdifferentiable (by simp) u
  refine (mfderiv_comp_apply u (hf.mdifferentiable (by simp) (g • u)) hg z).symm.trans ?_
  exact mfderiv_apply_congr_map (I := J) (I' := 𝓘(ℝ, ℝ)) (funext fun y ↦ hfG g y) u z

include I in
/-- **Invariant fields of controlled rate.** If the smooth invariant function `f` has no critical
point on the compact invariant set `C`, there is an invariant smooth field with compact support
along which `f` changes at a rate in `[-1, 0]`, and at the rate `-1` on `C`. -/
theorem exists_invariant_field {f : N → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f)
    (hfG : ∀ (g : G) u, f (g • u) = f u) {C : Set N} (hC : IsCompact C)
    (hCG : ∀ (g : G), ∀ u ∈ C, g • u ∈ C) (hreg : ∀ u ∈ C, ¬ IsCriticalPointAt J f u) :
    ∃ Z : (u : N) → TangentSpace J u,
      ContMDiff J J.tangent ∞ (fun u ↦ (⟨u, Z u⟩ : TangentBundle J N)) ∧
      IsCompact (tsupport Z) ∧ (∀ u, mvfderiv J f u (Z u) ∈ Icc (-1 : ℝ) 0) ∧
      (∀ u ∈ C, mvfderiv J f u (Z u) = -1) ∧
      ∀ (g : G) u, mfderiv J J (fun y : N ↦ g • y) u (Z u) = Z (g • u) := by
  obtain ⟨X, hX, hXc, hX1, hX2⟩ := exists_unitSpeedVectorField_on_compact J f hf C hC hreg
  let S : ∀ u : N, Set (TangentSpace J u) := fun u ↦
    {z | mvfderiv J f u z ∈ Icc (-1 : ℝ) 0 ∧
      (u ∈ C → mvfderiv J f u z = -1)}
  have hSeq (u : N) : (S u : Set EN) = (fun z : EN ↦ mvfderiv J f u z) ⁻¹'
      {r | r ∈ Icc (-1 : ℝ) 0 ∧ (u ∈ C → r = -1)} := rfl
  have hA (u : N) : Convex ℝ {r : ℝ | r ∈ Icc (-1 : ℝ) 0 ∧ (u ∈ C → r = -1)} ∧
      IsClosed {r : ℝ | r ∈ Icc (-1 : ℝ) 0 ∧ (u ∈ C → r = -1)} := by
    by_cases hu : u ∈ C
    · have : {r : ℝ | r ∈ Icc (-1 : ℝ) 0 ∧ (u ∈ C → r = -1)} = {-1} := by
        ext r
        refine ⟨fun h ↦ h.2 hu, fun h ↦ ⟨?_, fun _ ↦ h⟩⟩
        rw [mem_singleton_iff.1 h]
        norm_num
      rw [this]
      exact ⟨convex_singleton _, isClosed_singleton⟩
    · have : {r : ℝ | r ∈ Icc (-1 : ℝ) 0 ∧ (u ∈ C → r = -1)} = Icc (-1) 0 := by
        ext r
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h' ↦ (hu h').elim⟩⟩
      rw [this]
      exact ⟨convex_Icc _ _, isClosed_Icc⟩
  obtain ⟨Z, hZ, hZc, hZS, hZG⟩ := exists_invariant_field_mem_convex (I := I) (G := G) (S := S)
    (fun u ↦ by
      rw [hSeq]
      let L : EN →L[ℝ] ℝ := mvfderiv J f u
      exact (hA u).1.linear_preimage L.toLinearMap)
    (fun u ↦ by
      rw [hSeq]
      exact (hA u).2.preimage (mvfderiv J f u : EN →L[ℝ] ℝ).continuous)
    (fun g u z hz ↦ by
      have h := mfderiv_smul_of_invariant (I := I) hf hfG g u z
      refine ⟨h ▸ hz.1, fun hu ↦ h.trans (hz.2 ?_)⟩
      simpa using hCG g⁻¹ _ hu) hX (fun u ↦ ⟨hX2 u, hX1 u⟩) hXc
  exact ⟨Z, hZ, hZc, fun u ↦ (hZS u).1, fun u ↦ (hZS u).2, hZG⟩

/-! ### The flow of an invariant field -/

omit [T2Space G] [CompactSpace G] [LieGroup I ∞ G] [SigmaCompactSpace N] in
include I in
/-- **The flow of an invariant field with compact support** is an equivariant smooth action of the
real numbers. -/
theorem exists_equivariant_flow_of_invariant {Z : (u : N) → TangentSpace J u}
    (hZ : ContMDiff J J.tangent ∞ (fun u ↦ (⟨u, Z u⟩ : TangentBundle J N)))
    (hZc : IsCompact (tsupport Z))
    (hZG : ∀ (g : G) u, mfderiv J J (fun y : N ↦ g • y) u (Z u) = Z (g • u)) :
    ∃ Θ : ℝ → N → N, ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (uncurry Θ) ∧ (∀ u, Θ 0 u = u) ∧
      (∀ s t u, Θ (s + t) u = Θ s (Θ t u)) ∧ (∀ t (g : G) u, Θ t (g • u) = g • Θ t u) ∧
      ∀ u, IsMIntegralCurve (fun t ↦ Θ t u) Z := by
  have hZ1 := hZ.of_le (m := 1) (by simp)
  have hcomp := exists_globalIntegralCurve_of_compactSupport Z hZ hZc
  have hint := curveAt_integralCurve Z hcomp
  refine ⟨fun t u ↦ curveAt Z hcomp u t, contMDiff_curveAt Z hZ hcomp, curveAt_zero Z hcomp,
    fun s t u ↦ by rw [add_comm]; exact curveAt_add Z hZ1 hcomp u t s, fun t g u ↦ ?_, hint⟩
  have h1 : IsMIntegralCurve (fun t ↦ g • curveAt Z hcomp u t) Z := fun t ↦ by
    have hg : MDifferentiableAt J J (fun y : N ↦ g • y) (curveAt Z hcomp u t) :=
      (ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) g).mdifferentiable (by simp) _
    have h2 := hg.hasMFDerivAt.comp t (hint u t)
    refine h2.congr_mfderiv ?_
    ext
    change mfderiv J J (fun y : N ↦ g • y) _ ((1 : ℝ) • Z _) = (1 : ℝ) • Z _
    rw [one_smul, one_smul, hZG]
  exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hZ1 (hint (g • u))
    h1 (by simp only [curveAt_zero])) t

omit [FiniteDimensional ℝ EN] [J.Boundaryless] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
/-- The derivative of a function along an integral curve. -/
theorem hasDerivAt_along {f : N → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f)
    {Z : (u : N) → TangentSpace J u} {γ : ℝ → N} (hγ : IsMIntegralCurve γ Z) (t : ℝ) :
    HasDerivAt (fun t ↦ f (γ t)) (mvfderiv J f (γ t) (Z (γ t))) t :=
  hasDerivAt_df_comp_integralCurve f hf Z hγ t

include I in
/-- **Equivariant diffeomorphisms between sublevel sets.** If `f⁻¹[a, b]` is compact and contains no
critical point of the smooth invariant function `f`, an equivariant diffeomorphism of the manifold
maps the sublevel set of `a` onto that of `b`. -/
theorem exists_equivariant_sublevel_diffeomorph {f : N → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f)
    (hfG : ∀ (g : G) u, f (g • u) = f u) {a b : ℝ} (hab : a ≤ b)
    (hC : IsCompact (f ⁻¹' Icc a b)) (hreg : ∀ u ∈ f ⁻¹' Icc a b, ¬ IsCriticalPointAt J f u) :
    ∃ Φ : N ≃ₘ^∞⟮J, J⟯ N, (∀ (g : G) u, Φ (g • u) = g • Φ u) ∧ ∀ u, f (Φ u) ≤ b ↔ f u ≤ a := by
  obtain ⟨Z, hZ, hZc, hZr, hZ1, hZG⟩ := exists_invariant_field (I := I) (G := G) hf hfG hC
    (fun g u hu ↦ by simpa only [mem_preimage, hfG] using hu) hreg
  obtain ⟨Θ, hΘ, h0, hadd, hΘG, hint⟩ := exists_equivariant_flow_of_invariant (I := I) hZ hZc hZG
  have hs (t : ℝ) : ContMDiff J J ∞ (Θ t) := hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  let Φ : N ≃ₘ^∞⟮J, J⟯ N :=
    { toFun := Θ (a - b)
      invFun := Θ (b - a)
      left_inv := fun u ↦ by rw [← hadd, sub_add_sub_cancel, sub_self, h0]
      right_inv := fun u ↦ by rw [← hadd, sub_add_sub_cancel, sub_self, h0]
      contMDiff_toFun := hs _
      contMDiff_invFun := hs _ }
  refine ⟨Φ, hΘG _, fun u ↦ ?_⟩
  have hd := hasDerivAt_along hf (hint u)
  change f (Θ (a - b) u) ≤ b ↔ f u ≤ a
  have h1 := le_of_deriv_mem_Icc hd (fun t ↦ hZr _) (sub_nonpos.2 hab)
  simp only [h0] at h1
  refine ⟨fun h ↦ ?_, fun h ↦ by linarith⟩
  by_contra hlt
  rw [not_le] at hlt
  have h2 := eq_sub_of_deriv_eq hd (sub_nonpos.2 hab) fun r hr ↦ hZ1 _ ⟨?_, ?_⟩
  · simp only [h0] at h2
    linarith
  · have := (le_of_deriv_mem_Icc hd (fun t ↦ hZr _) hr.2).1
    simp only [h0] at this
    exact hlt.le.trans this
  · exact ((le_of_deriv_mem_Icc hd (fun t ↦ hZr _) hr.1).1).trans h

end TopComb.SemifreeDisks
