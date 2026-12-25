module

public import TopComb.Index.RegularDomain.Param
public import TopComb.Index.RegularDomain.Structure
public import TopComb.CircleBoundaryIndex.BoundaryAverage
public import TauCeti.Analysis.Calculus.Sard.OutermostStratum
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Invariant regular domains in the complement of a closed set

Let a finite group `G` act smoothly on a compact smooth manifold `X` with boundary, let `K` be a
closed invariant subset and `W` an open set which contains `K`. There is an invariant regular domain
`{h ≥ 0}` in `X ∖ K` such that the closure of its complement belongs to `W`
(`TopComb.exists_invariant_regularDomain`). The set `K` may meet the boundary of `X`.

The function is `h = b - s ψ²`. Here `b ≥ 0` is an invariant function which vanishes exactly on the
boundary, with non-zero differential there, and `ψ` is an invariant function with `ψ ≥ 1` on `K` and
`ψ = 0` near `X ∖ W`. For large `s` one has `h < 0` on `K`. A point of the boundary with `h ≥ 0` has
`ψ = 0`, and there the differential of `h` is that of `b`. In the interior the zeros of `h` are the
solutions of `b / ψ² = s`, which are regular for almost all `s` by Sard's theorem.
-/

@[expose] public section

noncomputable section

open Set Function Manifold Topology Module MeasureTheory

open scoped ContDiff Manifold

namespace TopComb

open Whitney

section Functions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (m + 1)) ∞ X] {G : Type*} [Group G] [Finite G]
  [MulAction G X] (hG : ∀ g : G, ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ fun x : X => g • x)

include hG

/-- The defining function of the boundary, for a finite group. -/
theorem exists_invariant_boundaryDefiningFunction_finite :
    ∃ f : X → ℝ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, f x = 0 ↔ (𝓡∂ (m + 1)).IsBoundaryPoint x) ∧ (∀ (g : G) x, f (g • x) = f x) ∧
      ∀ x, f x = 0 → ∃ u : EuclideanSpace ℝ (Fin (m + 1)),
        (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x u : ℝ) ≠ 0 := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) G := ChartedSpace.ofDiscreteTopology
  have : IsManifold (𝓡 0) ∞ G := IsManifold.of_discreteTopology _
  have : LieGroup (𝓡 0) ∞ G :=
    { contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
  have : ContMDiffSMul (𝓡 0) (𝓡∂ (m + 1)) ∞ G X := ⟨fun p => by
    refine (((hG p.1).comp contMDiff_snd) p).congr_of_eventuallyEq ?_
    have h : ∀ᶠ q : G × X in 𝓝 p, q.1 = p.1 :=
      continuous_fst.continuousAt.eventually (mem_nhds_discrete.2 rfl : {p.1} ∈ 𝓝 p.1)
    exact h.mono fun q hq => by simp [hq]⟩
  exact exists_invariant_boundaryDefiningFunction (𝓡 0)

/-- **Invariant cutoff functions.** -/
theorem exists_invariant_cutoff_finite {K W : Set X} (hK : IsClosed K)
    (hKG : ∀ (g : G), ∀ x ∈ K, g • x ∈ K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ ψ : X → ℝ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ ψ ∧ (∀ (g : G) x, ψ (g • x) = ψ x) ∧
      (∀ x ∈ K, 1 ≤ ψ x) ∧ closure {x | ψ x ≠ 0} ⊆ W := by
  classical
  have := Fintype.ofFinite G
  let W' : Set X := ⋂ g : G, (fun x => g • x) ⁻¹' W
  have hW' : IsOpen W' := isOpen_iInter_of_finite fun g => hW.preimage (hG g).continuous
  have hW'G : ∀ (g : G) x, x ∉ W' → g • x ∉ W' := fun g x hx h => hx (mem_iInter.2 fun g' => by
    have h1 := mem_iInter.1 h (g' * g⁻¹)
    rwa [mem_preimage, smul_smul, inv_mul_cancel_right] at h1)
  obtain ⟨u, hu0, hu1, hu⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (n := (⊤ : ℕ∞)) (𝓡∂ (m + 1)) hW'.isClosed_compl hK (disjoint_compl_left_iff_subset.2 fun x hx =>
      mem_iInter.2 fun g => hKW (hKG g x hx))
  have hu1' : ∀ x ∈ K, u x = 1 := fun x hx => hu1.self_of_nhdsSet x hx
  refine ⟨fun x => ∑ g : G, u (g • x), ContMDiff.sum fun g _ => u.contMDiff.comp (hG g),
    fun g x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun g' => ?_
    rw [Equiv.coe_mulRight, mul_smul]
  · have h1 := Finset.single_le_sum (f := fun g : G => u (g • x)) (fun g _ => (hu _).1)
      (Finset.mem_univ (1 : G))
    simpa only [one_smul, hu1' x hx] using h1
  · by_contra hxW
    have hxW' : x ∉ W' := fun h => hxW (by simpa using mem_iInter.1 h 1)
    have h1 : ∀ᶠ y in 𝓝 x, ∀ g : G, u (g • y) = 0 := Filter.eventually_all.2 fun g =>
      (hG g).continuous.continuousAt.eventually
        ((eventually_nhdsSet_iff_forall.1 hu0) _ (hW'G g x hxW'))
    obtain ⟨y, hy, hy'⟩ := (mem_closure_iff_frequently.1 hx).and_eventually h1 |>.exists
    exact hy (Finset.sum_eq_zero fun g _ => hy' g)

end Functions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (m + 1)) ∞ X]

omit [T2Space X] in
/-- **Regular levels in the interior.** For smooth functions `b` and `ψ` on `X` there are
arbitrarily large numbers `s` such that `{b - s ψ² ≥ 0}` has coordinates as in `TopComb.DomainParam`
near each interior point of `X` with `b - s ψ² = 0` and `ψ ≠ 0`. -/
theorem exists_param_interior {b ψ : X → ℝ} (hb : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ b)
    (hψ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ ψ) (B : ℝ) :
    ∃ s, B < s ∧ ∀ x, (𝓡∂ (m + 1)).IsInteriorPoint x → ψ x ≠ 0 → b x - s * ψ x ^ 2 = 0 →
      ∃ θ : DomainParam (m := m) (fun x => b x - s * ψ x ^ 2), x ∈ θ.nhd := by
  have : SecondCountableTopology (EuclideanHalfSpace (m + 1)) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin (m + 1)) // 0 ≤ x 0})
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (m + 1)) X
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hex : ∀ x : X, (𝓡∂ (m + 1)).IsInteriorPoint x →
      ∃ χ : SmoothParam (𝓡∂ (m + 1)) X (univ : Set E), χ.toFun 0 = x := fun x hx => by
    obtain ⟨χ, -, h⟩ := exists_smoothParam_interior hx Filter.univ_mem
    exact ⟨χ, h⟩
  choose χ hχ using hex
  let U : X → Set X := fun x => by
    classical
    exact if hx : (𝓡∂ (m + 1)).IsInteriorPoint x then (χ x hx).toFun '' univ else univ
  have hU : ∀ x, U x ∈ 𝓝 x := fun x => by
    by_cases hx : (𝓡∂ (m + 1)).IsInteriorPoint x
    · simp only [U, dite_eq_left hx]
      exact (χ x hx).isOpen_image.mem_nhds ⟨0, mem_univ _, hχ x hx⟩
    · simp only [U, dite_eq_right hx, Filter.univ_mem]
  obtain ⟨t, htI, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := {x : X | (𝓡∂ (m + 1)).IsInteriorPoint x}) fun x _ => mem_nhdsWithin_of_mem_nhds (hU x)
  have hsm : ∀ {F : X → ℝ}, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ F → ∀ x hx,
      ContDiff ℝ ∞ (F ∘ (χ x hx).toFun) := fun hF x hx =>
    contMDiff_iff_contDiff.1 (hF.comp (contMDiffOn_univ.1 (χ x hx).contMDiffOn_toFun))
  let F : ∀ x, (𝓡∂ (m + 1)).IsInteriorPoint x → E → ℝ := fun x hx z =>
    b ((χ x hx).toFun z) / ψ ((χ x hx).toFun z) ^ 2
  let V : ∀ x, (𝓡∂ (m + 1)).IsInteriorPoint x → Set E := fun x hx => {z | ψ ((χ x hx).toFun z) ≠ 0}
  have hF : ∀ x hx, ∀ z ∈ V x hx, ContDiffAt ℝ ∞ (F x hx) z := fun x hx z hz =>
    (hsm hb x hx).contDiffAt.div ((hsm hψ x hx).contDiffAt.pow 2) (pow_ne_zero 2 hz)
  let C : X → Set ℝ := fun x => {s | ∃ hx, s ∈ F x hx ''
    (V x hx ∩ {z | ¬ Surjective (fderiv ℝ (F x hx) z)})}
  have hC : ∀ x, volume (C x) = 0 := fun x => by
    by_cases hx : (𝓡∂ (m + 1)).IsInteriorPoint x
    · refine measure_mono_null (fun s ⟨_, hs⟩ => hs)
        (TauCeti.addHaar_image_criticalPoints_eq_zero (ν := volume) (hF x hx) ?_)
      exact WithTop.coe_le_coe.2 le_top
    · have : C x = ∅ := eq_empty_of_forall_notMem fun s ⟨h, _⟩ => hx h
      rw [this, measure_empty]
  obtain ⟨s, hs, hsC⟩ : ∃ s ∈ Ioo B (B + 1), s ∉ ⋃ x ∈ t, C x := by
    by_contra! hcon
    have h1 : volume (Ioo B (B + 1)) ≤ 0 :=
      (measure_mono hcon).trans (measure_biUnion_null_iff htc |>.2 fun x _ => hC x).le
    rw [Real.volume_Ioo] at h1
    norm_num at h1
  refine ⟨s, hs.1, fun x hx hψx h0 => ?_⟩
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.1 (ht hx)
  have hy : (𝓡∂ (m + 1)).IsInteriorPoint y := htI hyt
  simp only [U, dite_eq_left hy] at hxy
  obtain ⟨z, -, rfl⟩ := hxy
  have hFz : F y hy z = s := by
    change b _ / ψ _ ^ 2 = s
    rw [div_eq_iff (pow_ne_zero 2 hψx)]
    exact sub_eq_zero.1 h0
  have hreg : Surjective (fderiv ℝ (F y hy) z) := by
    by_contra hcon
    exact hsC (mem_iUnion₂.2 ⟨y, hyt, hy, z, ⟨hψx, hcon⟩, hFz⟩)
  have hf : ContDiff ℝ ∞ fun z => b ((χ y hy).toFun z) - s * ψ ((χ y hy).toFun z) ^ 2 :=
    (hsm hb y hy).sub (contDiff_const.mul ((hsm hψ y hy).pow 2))
  refine DomainParam.exists_of_extension finrank_euclideanSpace_fin (χ y hy) (mem_univ z)
    isOpen_univ (mem_univ z) hf.contDiffOn (fun _ _ _ => rfl) (fun _ _ _ => mem_univ _) ?_
  -- `b - s ψ² = ψ² (b / ψ² - s)` near `z`
  have h1 := ((((hsm hψ y hy).contDiffAt (x := z)).differentiableAt
    (by simp)).pow 2).hasFDerivAt.mul
    ((((hF y hy z hψx).differentiableAt (by simp)).hasFDerivAt).sub_const s)
  have h2 : (fun z => b ((χ y hy).toFun z) - s * ψ ((χ y hy).toFun z) ^ 2) =ᶠ[𝓝 z]
      fun z => (ψ ((χ y hy).toFun z)) ^ 2 * (F y hy z - s) := by
    have h3 : ∀ᶠ w in 𝓝 z, ψ ((χ y hy).toFun w) ≠ 0 :=
      (hsm hψ y hy).continuous.continuousAt.eventually_ne hψx
    filter_upwards [h3] with w hw
    have h4 := pow_ne_zero 2 hw
    simp only [F]
    field_simp
  rw [(h1.congr_of_eventuallyEq h2).fderiv]
  intro h3
  obtain ⟨v, hv⟩ := hreg 1
  have h4 := DFunLike.congr_fun h3 v
  simp only [hFz, sub_self, zero_smul, add_zero] at h4
  have h5 : ψ ((χ y hy).toFun z) ^ 2 * fderiv ℝ (F y hy) z v = 0 := h4
  rw [hv, mul_one] at h5
  exact pow_ne_zero 2 hψx h5

/-- **Invariant regular domains.** Let a finite group `G` act smoothly on the compact smooth
manifold `X` with boundary, let `K` be closed and invariant, and let `W` be an open set which
contains `K`. There is an invariant function `h` such that `{h ≥ 0}` is a regular domain, `h < 0` on
`K`, and the closure of `{h < 0}` belongs to `W`. -/
theorem exists_invariant_regularDomain {G : Type*} [Group G] [Finite G] [MulAction G X]
    (hG : ∀ g : G, ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ fun x : X => g • x) {K W : Set X}
    (hK : IsClosed K) (hKG : ∀ (g : G), ∀ x ∈ K, g • x ∈ K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ h : X → ℝ, IsRegularDomain m h ∧ (∀ (g : G) x, h (g • x) = h x) ∧ (∀ x ∈ K, h x < 0) ∧
      closure {x | h x < 0} ⊆ W := by
  obtain ⟨b, hb, hb0, hbb, hbG, hbd⟩ := exists_invariant_boundaryDefiningFunction_finite hG
  obtain ⟨ψ, hψ, hψG, hψK, hψW⟩ := exists_invariant_cutoff_finite hG hK hKG hW hKW
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hb.continuous.continuousOn
  have hB' : ∀ x, b x ≤ B := fun x => hB (mem_image_of_mem _ (mem_univ x))
  obtain ⟨s, hs, hsp⟩ := exists_param_interior hb hψ (max B 0)
  have hs0 : 0 < s := (le_max_right _ _).trans_lt hs
  have hsm : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ fun x => b x - s * ψ x ^ 2 :=
    hb.sub (contMDiff_const.mul (hψ.pow 2))
  refine ⟨fun x => b x - s * ψ x ^ 2, ⟨hsm, fun x hx => ?_⟩, fun g x => by simp only [hbG, hψG],
    fun x hx => ?_, (closure_mono (t := {x | ψ x ≠ 0}) fun x hx h0 => ?_).trans hψW⟩
  · rcases (𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x with hxi | hxb
    · rcases hx.lt_or_eq with hx | hx
      · exact DomainParam.exists_of_pos hsm.continuous hxi hx
      · refine hsp x hxi (fun h0 => ?_) hx.symm
        rw [h0] at hx
        have h1 : b x = 0 := by linarith
        exact ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1 hxi ((hbb x).1 h1)
    · have hbx : b x = 0 := (hbb x).2 hxb
      have hψx : ψ x = 0 := by
        rw [hbx] at hx
        have h1 : ψ x ^ 2 ≤ 0 := by nlinarith [sq_nonneg (ψ x)]
        exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
      obtain ⟨χ, -, rfl⟩ := exists_smoothParam_boundary hxb Filter.univ_mem
      have hq : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) ∈ halfSpace _ := le_refl (0 : ℝ)
      obtain ⟨U, b', hU, hqU, hb', hbb', hneg⟩ := exists_defining_extension hb hb0 hbb hbd χ 0
      obtain ⟨U', ψ', hU', hqU', hψ', hψψ'⟩ :=
        χ.exists_extension hq Filter.univ_mem (hψ.contMDiffOn (s := univ))
      have hψ0 : ψ' (0, 0) = 0 := by rw [← hψψ' _ hqU' hq, hψx]
      refine DomainParam.exists_of_extension (by simp [add_comm]) χ hq (hU.inter hU') ⟨hqU, hqU'⟩
        (f := fun p => b' p - s * ψ' p ^ 2)
        ((hb'.mono inter_subset_left).sub
          (contDiffOn_const.mul ((hψ'.mono inter_subset_right).pow 2)))
        (fun p hp hpS => by rw [hbb' p hp.1 hpS, hψψ' p hp.2 hpS])
        (fun p hp h0 => hneg p hp.1 (by nlinarith [sq_nonneg (ψ' p)])) ?_
      have h1 := ((hb'.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by simp)).hasFDerivAt
      have h2 := ((hψ'.contDiffAt (hU'.mem_nhds hqU')).differentiableAt (by simp)).hasFDerivAt
      have h3 := h1.sub ((h2.pow 2).const_mul s)
      have h3' : HasFDerivAt (fun p => b' p - s * ψ' p ^ 2) _ (0, 0) := h3
      rw [h3'.fderiv]
      obtain ⟨u, hu⟩ := hbd _ hbx
      obtain ⟨v, hv⟩ := χ.exists_fderiv_eq hq hU hqU hb' hbb' u
      intro h4
      refine hu (hv.symm.trans ?_)
      have h5 := DFunLike.congr_fun h4 v
      have h6 : fderiv ℝ b' (0, 0) v = 0 := by simpa [hψ0] using h5
      exact h6
  · have h1 := hψK x hx
    have h2 := hB' x
    have h3 : B < s := (le_max_left _ _).trans_lt hs
    have h4 : 1 ≤ ψ x ^ 2 := one_le_pow₀ h1
    have h5 := mul_le_mul_of_nonneg_left h4 hs0.le
    change b x - s * ψ x ^ 2 < 0
    linarith
  · have h1 : b x - s * ψ x ^ 2 < 0 := hx
    rw [h0] at h1
    have h2 := hb0 x
    norm_num at h1
    linarith

end TopComb
