module

public import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.Boundary.OneDimensional
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Regular levels over the unit interval

Let `W` be a manifold without boundary and `Φ` a smooth function on an open set of `W × ℝ` with
values in a vector space of the dimension of `W`. This file studies a compact regular level
`Φ = p` over the interval `[0, 1]`: it is a compact curve whose ends lie over `0` and `1`, so that
the number of its points over `0` and over `1` is even.

## Main results

* `TopComb.MetricVolume.DegreeModTwo.exists_openPartialHomeomorph`: a function `Φ : W × ℝ → E'` and
  a real function whose derivatives are jointly injective at a point form a local homeomorphism
  there.
* `TopComb.MetricVolume.DegreeModTwo.even_ncard_add_ncard`: the parity of the ends of a regular
  level.

## Implementation notes

The count uses the classification of compact one-dimensional spaces with boundary in the form
`TauCeti.even_ncard_of_forall_exists_homeomorph_Ico`, so that no smooth structure on the level is
needed.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, 1965, Section 4.
-/

@[expose] public section

open Function Manifold Module Set TauCeti Topology
open scoped ContDiff Manifold

namespace TopComb.MetricVolume.DegreeModTwo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {W : Type*} [TopologicalSpace W] [ChartedSpace E W] [IsManifold 𝓘(ℝ, E) ∞ W]
  {Φ : W × ℝ → E'} {O : Set (W × ℝ)} {p : E'}

omit [FiniteDimensional ℝ E] in
/-- At a point `z` at which the derivatives of `Φ : W × ℝ → E'` and of the function `l` are jointly
injective, the pair `(Φ, l)` is a local homeomorphism. -/
theorem exists_openPartialHomeomorph [FiniteDimensional ℝ E] (hdim : finrank ℝ E = finrank ℝ E')
    (hO : IsOpen O) (hΦ : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E') ∞ Φ O) {l : W × ℝ → ℝ}
    (hl : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ l O) {z : W × ℝ} (hz : z ∈ O)
    (hinj : ∀ v : TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) z,
      mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E') Φ z v = 0 →
      mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) l z v = 0 → v = 0) :
    ∃ Θ : OpenPartialHomeomorph (W × ℝ) (E' × ℝ), z ∈ Θ.source ∧ Θ.source ⊆ O ∧
      ∀ w ∈ Θ.source, Θ w = (Φ w, l w) := by
  have hf : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E').prod 𝓘(ℝ, ℝ)) ∞
      (fun w ↦ (Φ w, l w)) O := hΦ.prodMk hl
  have h1 := (hΦ.contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp)
  have h2 := (hl.contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp)
  have hreg : IsRegularPoint (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E').prod 𝓘(ℝ, ℝ))
      (fun w ↦ (Φ w, l w)) z := by
    refine (isRegularPoint_iff_injective_mfderiv (by simp [hdim])).2 ?_
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    rw [mfderiv_prodMk h1 h2] at hv
    exact hinj v (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  obtain ⟨e, he⟩ := (isRegularPoint_iff_isInvertible_mfderiv (by simp [hdim])).1 hreg
  have hloc := isLocalDiffeomorphAt_of_mfderiv_eq hf hO hz
    BoundarylessManifold.isInteriorPoint (by simp) he
  let Ψ := hloc.localInverse.toOpenPartialHomeomorph.symm
  refine ⟨Ψ.restrOpen O hO, ⟨hloc.localInverse_mem_target, hz⟩, fun w hw ↦ hw.2, fun w hw ↦ ?_⟩
  have h3 : Ψ w ∈ hloc.localInverse.source := Ψ.map_source hw.1
  have h4 : hloc.localInverse (Ψ w) = w := Ψ.left_inv hw.1
  have h5 := hloc.localInverse_right_inv h3
  rw [h4] at h5
  exact h5.symm

omit [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] in
/-- A parametrization of a piece of the level `Φ = p` in `W × [0, 1]`. -/
theorem exists_homeomorph_level {Θ : OpenPartialHomeomorph (W × ℝ) (E' × ℝ)} {l : W × ℝ → ℝ}
    (hΘO : Θ.source ⊆ O) (hΘ : ∀ w ∈ Θ.source, Θ w = (Φ w, l w)) {S : Set ℝ}
    (hS : ∀ s ∈ S, (p, s) ∈ Θ.target ∧ (Θ.symm (p, s)).2 ∈ Icc (0 : ℝ) 1) :
    ∃ e : S ≃ₜ {z : {z : W × ℝ | z ∈ O ∧ z.2 ∈ Icc (0 : ℝ) 1 ∧ Φ z = p} |
      (z : W × ℝ) ∈ Θ.source ∧ l z ∈ S}, ∀ s, ((e s).1 : W × ℝ) = Θ.symm (p, s) := by
  have hval (s : S) : (Φ (Θ.symm (p, s)), l (Θ.symm (p, s))) = (p, (s : ℝ)) := by
    rw [← hΘ _ (Θ.map_target (hS s s.2).1), Θ.right_inv (hS s s.2).1]
  refine ⟨
    { toFun := fun s ↦ ⟨⟨Θ.symm (p, s), hΘO (Θ.map_target (hS s s.2).1), (hS s s.2).2,
        congrArg Prod.fst (hval s)⟩, Θ.map_target (hS s s.2).1, by
          have h : l (Θ.symm (p, s)) = s := congrArg Prod.snd (hval s)
          change l (Θ.symm (p, s)) ∈ S
          rw [h]
          exact s.2⟩
      invFun := fun z ↦ ⟨l z.1, z.2.2⟩
      left_inv := fun s ↦ Subtype.ext (congrArg Prod.snd (hval s))
      right_inv := fun z ↦ Subtype.ext <| Subtype.ext <| by
        change Θ.symm (p, l z.1) = z.1
        have h : (p, l z.1) = Θ z.1 := by
          rw [hΘ _ z.2.1, z.1.2.2.2]
        rw [h, Θ.left_inv z.2.1]
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact Θ.continuousOn_symm.comp_continuous (by fun_prop) fun s ↦ (hS s s.2).1
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have h : ContinuousOn l Θ.source :=
          (continuous_snd.comp_continuousOn Θ.continuousOn).congr fun w hw ↦
            (congrArg Prod.snd (hΘ w hw)).symm
        exact h.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
          fun z ↦ z.2.1 }, fun s ↦ rfl⟩

/-- Near a point with `0 < t < 1` the regular level `Φ = p` in `W × [0, 1]` is a curve. -/
theorem exists_homeomorph_of_mem_Ioo (hdim : finrank ℝ E = finrank ℝ E')
    (hO : IsOpen O) (hΦ : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E') ∞ Φ O)
    (z : {z : W × ℝ | z ∈ O ∧ z.2 ∈ Icc (0 : ℝ) 1 ∧ Φ z = p})
    (hreg : IsRegularPoint (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E') Φ z) (hz : (z : W × ℝ).2 ∈ Ioo 0 1) :
    ∃ N ∈ 𝓝 z, ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) := by
  let T := TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) (z : W × ℝ)
  have : FiniteDimensional ℝ T := inferInstanceAs (FiniteDimensional ℝ (E × ℝ))
  let D : T →ₗ[ℝ] E' := (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E') Φ z).toLinearMap
  have hker : finrank ℝ (LinearMap.ker D) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker D
    have hr : LinearMap.range D = ⊤ := LinearMap.range_eq_top.2 (isRegularPoint_iff.1 hreg)
    rw [hr, finrank_top] at h
    have h' : finrank ℝ T = finrank ℝ E + 1 := by
      change finrank ℝ (E × ℝ) = _
      simp
    omega
  let e : LinearMap.ker D ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq _ _ (hker.trans (finrank_self ℝ).symm)
  obtain ⟨g, hg⟩ := LinearMap.exists_extend e.toLinearMap
  let c := extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) (z : W × ℝ)
  obtain ⟨A, hA⟩ := isInvertible_mfderiv_extChartAt
    (mem_extChartAt_source (I := 𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) (z : W × ℝ))
  let L : E × ℝ →L[ℝ] ℝ := (g ∘ₗ A.symm.toLinearMap).toContinuousLinearMap
  have hc : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E × ℝ) ∞ c
      (chartAt (ModelProd E ℝ) (z : W × ℝ)).source := contMDiffOn_extChartAt
  have hzc : (z : W × ℝ) ∈ (chartAt (ModelProd E ℝ) (z : W × ℝ)).source := mem_chart_source _ _
  let O' := O ∩ (chartAt (ModelProd E ℝ) (z : W × ℝ)).source ∩ {w | w.2 ∈ Ioo (0 : ℝ) 1}
  have hO' : IsOpen O' := (hO.inter (chartAt _ _).open_source).inter
    (isOpen_Ioo.preimage continuous_snd)
  obtain ⟨Θ, hzΘ, hΘO, hΘ⟩ := exists_openPartialHomeomorph (l := L ∘ c) hdim hO'
    (hΦ.mono fun w hw ↦ hw.1.1)
    (L.contDiff.contMDiff.comp_contMDiffOn (hc.mono fun w hw ↦ hw.1.2)) ⟨⟨z.2.1, hzc⟩, hz⟩ (by
      intro v hv hv'
      have hcz : MDifferentiableAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E × ℝ) c z :=
        (hc.contMDiffAt ((chartAt _ _).open_source.mem_nhds hzc)).mdifferentiableAt (by simp)
      rw [mfderiv_comp _ L.mdifferentiableAt hcz, ContinuousLinearMap.mfderiv_eq] at hv'
      have h1 : g v = 0 := by
        have h2 : L (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E × ℝ) c z v) = 0 := hv'
        rw [← hA] at h2
        have h3 : A.symm (A v) = v := A.symm_apply_apply v
        exact (congrArg g h3).symm.trans h2
      have h2 : e ⟨v, hv⟩ = 0 := (LinearMap.congr_fun hg ⟨v, hv⟩).symm.trans h1
      exact congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff e).1 h2))
  let S : Set ℝ := {s | (p, s) ∈ Θ.target}
  obtain ⟨f, -⟩ := exists_homeomorph_level (p := p) (S := S)
    (hΘO.trans fun w hw ↦ hw.1.1) hΘ fun s hs ↦
      ⟨hs, Ioo_subset_Icc_self (hΘO (Θ.map_target hs)).2⟩
  refine ⟨_, ?_, S, Θ.open_target.preimage (by fun_prop), ⟨f⟩⟩
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
    (Θ.open_source.mem_nhds hzΘ)] with w hw
  refine ⟨hw, ?_⟩
  have h : (p, (L ∘ c) w) = Θ w := by rw [hΘ _ hw, w.2.2.2]
  change (p, (L ∘ c) w) ∈ Θ.target
  exact h ▸ Θ.map_source hw

/-- Near a point with `t = 0` or `t = 1` the regular level `Φ = p` in `W × [0, 1]` is a half-open
interval, if the restriction of `Φ` to the end is regular. -/
theorem exists_homeomorph_of_end (hdim : finrank ℝ E = finrank ℝ E')
    (hO : IsOpen O) (hΦ : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E') ∞ Φ O)
    (z : {z : W × ℝ | z ∈ O ∧ z.2 ∈ Icc (0 : ℝ) 1 ∧ Φ z = p})
    (hreg : IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, E') (fun x ↦ Φ (x, (z : W × ℝ).2)) (z : W × ℝ).1)
    (hz : (z : W × ℝ).2 = 0 ∨ (z : W × ℝ).2 = 1) :
    ∃ N ∈ 𝓝 z, ∃ (ε : ℝ) (hε : 0 < ε) (e : Ico (0 : ℝ) ε ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hε⟩ : {z : W × ℝ | z ∈ O ∧ z.2 ∈ Icc (0 : ℝ) 1 ∧ Φ z = p}) = z := by
  obtain ⟨l, hl, hd, hl0, hl1, hl2, hl3⟩ : ∃ l : W × ℝ → ℝ,
      ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ l ∧
      (∀ v : TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) (z : W × ℝ),
        mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) l z v = 0 → v.2 = 0) ∧
      l z = 0 ∧ (∀ w, l w ∈ Icc (0 : ℝ) 1 → w.2 ∈ Icc (0 : ℝ) 1) ∧
      (∀ w, w.2 ∈ Icc (0 : ℝ) 1 → 0 ≤ l w) ∧ Continuous l := by
    rcases hz with hz | hz
    · refine ⟨Prod.snd, contMDiff_snd, fun v hv ↦ ?_, hz, fun _ h ↦ h, fun _ h ↦ h.1,
        continuous_snd⟩
      rw [mfderiv_snd] at hv
      exact hv
    · have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ 1 - t) (z : W × ℝ).2
          (-ContinuousLinearMap.id ℝ ℝ) :=
        ((hasFDerivAt_id _).const_sub 1).hasMFDerivAt
      refine ⟨fun w ↦ 1 - w.2, (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_snd,
        fun v hv ↦ ?_, by simp [hz], fun w h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun w h ↦ by linarith [h.2], by fun_prop⟩
      have h2 := (h1.comp _ (hasMFDerivAt_snd (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ)) (z : W × ℝ))).mfderiv
      have h3 : mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun w : W × ℝ ↦ 1 - w.2) z v = -v.2 :=
        DFunLike.congr_fun h2 v
      exact neg_eq_zero.1 (h3.symm.trans hv)
  have hzO := z.2.1
  obtain ⟨Θ, hzΘ, hΘO, hΘ⟩ := exists_openPartialHomeomorph (l := l) hdim hO hΦ hl.contMDiffOn hzO
    (by
    intro v hv hv'
    have h2 : v.2 = 0 := hd v hv'
    have hΦz : MDifferentiableAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E') Φ
        ((z : W × ℝ).1, (z : W × ℝ).2) :=
      (hΦ.contMDiffAt (hO.mem_nhds hzO)).mdifferentiableAt (by simp)
    have h3 := (isRegularPoint_iff_injective_mfderiv hdim).1 hreg
    have h4 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (fun x ↦ Φ (x, (z : W × ℝ).2)) (z : W × ℝ).1 =
        (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E') Φ z).comp
          (ContinuousLinearMap.inl ℝ (TangentSpace 𝓘(ℝ, E) (z : W × ℝ).1)
            (TangentSpace 𝓘(ℝ, ℝ) (z : W × ℝ).2)) := by
      rw [← mfderiv_prod_left]
      exact mfderiv_comp (z : W × ℝ).1 hΦz
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    have h5 : (v : E × ℝ) = (v.1, 0) := Prod.ext rfl h2
    have h6 : v.1 = 0 := by
      refine (injective_iff_map_eq_zero _).1 h3 v.1 ?_
      rw [h4]
      exact (congrArg (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E') Φ z) h5.symm).trans hv
    exact Prod.ext h6 h2)
  have hΘz : Θ z = (p, 0) := by rw [hΘ _ hzΘ, hl0, z.2.2.2]
  have ht : {s : ℝ | (p, s) ∈ Θ.target} ∈ 𝓝 (0 : ℝ) :=
    (Θ.open_target.preimage (by fun_prop)).mem_nhds (by
      change (p, (0 : ℝ)) ∈ Θ.target
      exact hΘz ▸ Θ.map_source hzΘ)
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  obtain ⟨f, hf⟩ := exists_homeomorph_level (p := p) (S := Ico 0 δ) hΘO hΘ fun s hs ↦ by
    have h1 : (p, s) ∈ Θ.target := hεt (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hs.1]
      exact hs.2.trans_le (min_le_left _ _))
    refine ⟨h1, hl1 _ ?_⟩
    have h2 : l (Θ.symm (p, s)) = s := by
      have h3 := hΘ _ (Θ.map_target h1)
      rw [Θ.right_inv h1] at h3
      exact (congrArg Prod.snd h3).symm
    rw [h2]
    exact ⟨hs.1, hs.2.le.trans (min_le_right _ _)⟩
  refine ⟨_, ?_, δ, hδ, f, Subtype.ext ?_⟩
  · filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Θ.open_source.mem_nhds hzΘ), (hl3.comp continuous_subtype_val).continuousAt.eventually_lt
        continuousAt_const (hl0.trans_lt hδ)] with w hw hw'
    exact ⟨hw, hl2 _ w.2.2.1, hw'⟩
  · rw [hf]
    change Θ.symm (p, 0) = z
    rw [← hΘz, Θ.left_inv hzΘ]

/-- **Parity of the ends of a regular level.** Let `Φ` be a smooth function on an open set `O` of
`W × ℝ` with values in a vector space of the dimension of `W`. If the level `Φ = p` in `O` is
compact over `[0, 1]` and regular, and the restrictions of `Φ` to `t = 0` and to `t = 1` are regular
on it, then the numbers of points of the level with `t = 0` and with `t = 1` have the same parity.
-/
theorem even_ncard_add_ncard [T2Space W] (hdim : finrank ℝ E = finrank ℝ E')
    (hO : IsOpen O) (hΦ : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E') ∞ Φ O)
    (hK : IsCompact {z : W × ℝ | z ∈ O ∧ z.2 ∈ Icc (0 : ℝ) 1 ∧ Φ z = p})
    (hreg : ∀ z ∈ O, z.2 ∈ Icc (0 : ℝ) 1 → Φ z = p →
      IsRegularPoint (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E') Φ z)
    (h0 : ∀ x, (x, 0) ∈ O → Φ (x, 0) = p →
      IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, E') (fun x ↦ Φ (x, 0)) x)
    (h1 : ∀ x, (x, 1) ∈ O → Φ (x, 1) = p →
      IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, E') (fun x ↦ Φ (x, 1)) x) :
    Even ({x | (x, 0) ∈ O ∧ Φ (x, 0) = p}.ncard + {x | (x, 1) ∈ O ∧ Φ (x, 1) = p}.ncard) := by
  let Z : Set (W × ℝ) := {z | z ∈ O ∧ z.2 ∈ Icc (0 : ℝ) 1 ∧ Φ z = p}
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hK
  let B : Set Z := {z | (z : W × ℝ).2 = 0 ∨ (z : W × ℝ).2 = 1}
  have hBreg (z : Z) (hz : z ∈ B) :
      IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, E') (fun x ↦ Φ (x, (z : W × ℝ).2)) (z : W × ℝ).1 := by
    obtain ⟨⟨x, t⟩, hzO, ht, hzp⟩ := z
    rcases hz with hz | hz
    · obtain rfl : t = 0 := hz
      exact h0 x hzO hzp
    · obtain rfl : t = 1 := hz
      exact h1 x hzO hzp
  have h2 : ∀ z ∈ B, ∃ N ∈ 𝓝 z, ∃ (ε : ℝ) (hε : 0 < ε) (e : Ico (0 : ℝ) ε ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hε⟩ : Z) = z := fun z hz ↦
    exists_homeomorph_of_end hdim hO hΦ z (hBreg z hz) hz
  have h3 : ∀ z ∉ B, ∃ N ∈ 𝓝 z, ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) := fun z hz ↦
    exists_homeomorph_of_mem_Ioo hdim hO hΦ z (hreg z z.2.1 z.2.2.1 z.2.2.2)
      ⟨lt_of_le_of_ne z.2.2.1.1 fun h ↦ hz (.inl h.symm),
        lt_of_le_of_ne z.2.2.1.2 fun h ↦ hz (.inr h)⟩
  have hfin := finite_of_forall_exists_homeomorph_Ico (finrank_self ℝ) h2 h3
  have heven := even_ncard_of_forall_exists_homeomorph_Ico (finrank_self ℝ) h2 h3
  let A₀ : Set W := {x | (x, 0) ∈ O ∧ Φ (x, 0) = p}
  let A₁ : Set W := {x | (x, 1) ∈ O ∧ Φ (x, 1) = p}
  have hB : (Subtype.val '' B : Set (W × ℝ)) =
      (fun x ↦ (x, (0 : ℝ))) '' A₀ ∪ (fun x ↦ (x, (1 : ℝ))) '' A₁ := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨⟨x', t'⟩, hzO, ht, hzp⟩, hz, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rcases hz with hz | hz
      · obtain rfl : t' = 0 := hz
        exact .inl ⟨x', ⟨hzO, hzp⟩, rfl⟩
      · obtain rfl : t' = 1 := hz
        exact .inr ⟨x', ⟨hzO, hzp⟩, rfl⟩
    · rintro (⟨x', hx, h⟩ | ⟨x', hx, h⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨⟨(x', 0), hx.1, by simp, hx.2⟩, .inl rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨⟨(x', 1), hx.1, by simp, hx.2⟩, .inr rfl, rfl⟩
  have hBfin : (Subtype.val '' B : Set (W × ℝ)).Finite := hfin.image _
  rw [hB] at hBfin
  rw [← ncard_image_of_injective B Subtype.val_injective, hB,
    ncard_union_eq ?_ (hBfin.subset subset_union_left) (hBfin.subset subset_union_right),
    ncard_image_of_injective _ (Prod.mk_left_injective _),
    ncard_image_of_injective _ (Prod.mk_left_injective _)] at heven
  · exact heven
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, -, rfl⟩ ⟨x', -, h⟩
    exact one_ne_zero (congrArg Prod.snd h)

end TopComb.MetricVolume.DegreeModTwo
