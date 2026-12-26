module

public import TopComb.MetricVolume.RegularLevels
public import TauCeti.Geometry.Manifold.Measure
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.RegularValue.Open
import TauCeti.Geometry.Manifold.Sard.Basic

/-!
# Parity of the zeros along a continuous homotopy

Let `W` be a manifold without boundary and `Φ` a continuous function on an open set of `W × ℝ` with
values in a vector space of the dimension of `W`, whose zeros over `[0, 1]` stay in a compact set in
the quantitative sense that `‖Φ‖ ≤ r` holds only on a compact set. If the end functions are smooth
with regular value `0`, then their numbers of zeros have the same parity.

## Main results

* `TopComb.MetricVolume.DegreeModTwo.exists_even_end`: a smooth function with regular value `0` and
  a smooth function close to it have the same parity of solutions, at all small regular values
  outside a null set.
* `TopComb.MetricVolume.DegreeModTwo.even_ncard_zeros_add_ncard_zeros`: the parity of the zeros at
  the ends of a continuous homotopy.

## Implementation notes

The homotopy is only continuous. It is replaced by a smooth function close to it on the compact set,
and the regular values that are needed are provided by Sard's theorem.
-/

@[expose] public section

open Function Manifold Module Set TauCeti Topology
open scoped ContDiff Manifold

namespace TopComb.MetricVolume.DegreeModTwo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {W : Type*} [TopologicalSpace W] [ChartedSpace E W] [IsManifold 𝓘(ℝ, E) ∞ W]

/-- The points of a compact set at which a continuous function has a given value form a compact set.
-/
theorem isCompact_level {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [T1Space Y] {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K) (y : Y) :
    IsCompact {x | x ∈ K ∧ f x = y} :=
  hK.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton)
    fun _ h ↦ h.1

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E) ∞ W] in
/-- A function on `W × ℝ` is regular at a point if its restriction to the slice is regular. -/
theorem isRegularPoint_of_slice {Φ : W × ℝ → E'} {x : W} {t : ℝ}
    (hΦ : MDifferentiableAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E') Φ (x, t))
    (h : IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, E') (fun y ↦ Φ (y, t)) x) :
    IsRegularPoint (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E') Φ (x, t) := by
  rw [isRegularPoint_iff] at h ⊢
  have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (fun y ↦ Φ (y, t)) x = _ :=
    mfderiv_comp x hΦ (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  rw [h1] at h
  exact Surjective.of_comp h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E) ∞ W] in
/-- Subtraction of a constant does not change the regular points. -/
theorem isRegularPoint_sub_const {g : W → E'} {x : W}
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') g x) (h : IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, E') g x)
    (c : E') : IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, E') (fun y ↦ g y - c) x := by
  rw [isRegularPoint_iff] at h ⊢
  have h1 : HasMFDerivAt 𝓘(ℝ, E') 𝓘(ℝ, E') (fun y : E' ↦ y - c) (g x)
      (ContinuousLinearMap.id ℝ E') := ((hasFDerivAt_id (g x)).sub_const c).hasMFDerivAt
  have h2 := (h1.comp x hg.hasMFDerivAt).mfderiv
  intro w
  obtain ⟨v, hv⟩ := h w
  exact ⟨v, (DFunLike.congr_fun h2 v).trans hv⟩

/-- Let `g` be smooth on the open set `U` with regular value `0`, let `‖g‖ ≤ r` hold only on a
compact subset of `U`, and let the smooth function `h` be closer than `r / 4` to `g` on this set.
For all sufficiently small `p` outside a null set, the number of zeros of `g` and the number of
solutions of `h = p` with `‖g‖ < r` have the same parity. -/
theorem exists_even_end [T2Space W] [SecondCountableTopology W] [MeasurableSpace E']
    [BorelSpace E'] (hdim : finrank ℝ E = finrank ℝ E') {U : Set W} (hU : IsOpen U)
    {g h : W → E'} (hg : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ g U)
    (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ h) {r : ℝ} (hr : 0 < r)
    (hK : IsCompact {x | x ∈ U ∧ ‖g x‖ ≤ r}) (hgh : ∀ x ∈ U, ‖g x‖ ≤ r → ‖g x - h x‖ < r / 4)
    (hreg : ∀ x ∈ U, g x = 0 → IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, E') g x) :
    ∃ δ > 0, ∃ A : Set E', IsNullSet 𝓘(ℝ, E') A ∧ ∀ p, ‖p‖ < δ → p ∉ A →
      Even ({x | x ∈ U ∧ g x = 0}.ncard + {x | (x ∈ U ∧ ‖g x‖ < r) ∧ h x = p}.ncard) := by
  let K : Set W := {x | x ∈ U ∧ ‖g x‖ ≤ r}
  have hKI : IsCompact (K ×ˢ Icc (0 : ℝ) 1) := hK.prod isCompact_Icc
  have hgK : ContinuousOn g K := hg.continuousOn.mono fun x hx ↦ hx.1
  have hgKI : ContinuousOn (fun z : W × ℝ ↦ g z.1) (K ×ˢ Icc (0 : ℝ) 1) :=
    hgK.comp continuousOn_fst fun z hz ↦ hz.1
  -- Points at which `g` is small are regular.
  obtain ⟨δ, hδ, hδr, hδreg⟩ : ∃ δ > 0, δ ≤ r / 4 ∧
      ∀ x ∈ U, ‖g x‖ < δ → IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, E') g x := by
    let R : Set W := {x | x ∈ U ∧ IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, E') g x}
    have hR : IsOpen R := isOpen_iff_mem_nhds.2 fun x hx ↦
      Filter.inter_mem (hU.mem_nhds hx.1)
        (hx.2.eventually_isRegularPoint (hg.contMDiffAt (hU.mem_nhds hx.1)) (by simp))
    rcases (K \ R).eq_empty_or_nonempty with he | hne
    · refine ⟨r / 4, by positivity, le_rfl, fun x hx hxr ↦ ?_⟩
      by_contra hcon
      exact he.subset ⟨⟨hx, by linarith⟩, fun h ↦ hcon h.2⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := (hK.diff hR).exists_isMinOn hne (hgK.norm.mono sdiff_subset)
      have h0 : 0 < ‖g x₀‖ := norm_pos_iff.2 fun h ↦ hx₀.2 ⟨hx₀.1.1, hreg _ hx₀.1.1 h⟩
      refine ⟨min ‖g x₀‖ (r / 4), lt_min h0 (by positivity), min_le_right _ _, fun x hx hxr ↦ ?_⟩
      by_contra hcon
      have h1 := hxr.trans_le (min_le_left _ _)
      have h2 := hxr.trans_le (min_le_right _ _)
      exact absurd (hmin ⟨⟨hx, by linarith⟩, fun h ↦ hcon h.2⟩) (not_le.2 h1)
  -- The homotopy from `g` to `h`.
  let L : W × ℝ → E' := fun z ↦ (1 - z.2) • g z.1 + z.2 • h z.1
  let U' : Set W := {x | x ∈ U ∧ ‖g x‖ < r}
  have hU' : IsOpen U' :=
    hg.continuousOn.norm.isOpen_inter_preimage hU isOpen_Iio
  let O : Set (W × ℝ) := Prod.fst ⁻¹' U'
  have hO : IsOpen O := hU'.preimage continuous_fst
  have hL : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E') ∞ L O := by
    have h1 : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E') ∞ (fun z : W × ℝ ↦ g z.1) O :=
      hg.comp contMDiffOn_fst fun z hz ↦ hz.1
    have h2 : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E') ∞ (fun z : W × ℝ ↦ h z.1) O :=
      (hh.comp contMDiff_fst).contMDiffOn
    exact ((contMDiffOn_const.sub contMDiffOn_snd).smul h1).add (contMDiffOn_snd.smul h2)
  let A : Set E' := L '' {z | z ∈ O ∧ ¬ IsRegularPoint (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E') L z} ∪
    h '' {x | ¬ IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, E') h x}
  have hA : IsNullSet 𝓘(ℝ, E') A := by
    refine IsNullSet.union ?_ (hh.isNullSet_image_criticalPoints ?_)
    · exact isNullSet_image_of_not_isRegularPoint_of_contMDiffAt (n := ∞) (by simp)
        (fun z hz ↦ hL.contMDiffAt (hO.mem_nhds hz.1)) fun z hz ↦ hz.2
    · simp
  refine ⟨δ, hδ, A, hA, fun p hp hpA ↦ ?_⟩
  have hgp (x : W) (hx : x ∈ U) (hxp : g x = p) : IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, E') g x :=
    hδreg x hx (hxp ▸ hp)
  have hgd (x : W) (hx : x ∈ U) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') g x :=
    (hg.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  -- First, the value moves from `0` to `p`.
  have e1 : Even ({x | x ∈ U ∧ g x = 0}.ncard + {x | x ∈ U ∧ g x = p}.ncard) := by
    let Φ : W × ℝ → E' := fun z ↦ g z.1 - z.2 • p
    have hΦ : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E') ∞ Φ (Prod.fst ⁻¹' U) :=
      (hg.comp contMDiffOn_fst fun z hz ↦ hz).sub (contMDiffOn_snd.smul contMDiffOn_const)
    have hslice (x : W) (hx : x ∈ U) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hz : Φ (x, t) = 0) :
        IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, E') (fun y ↦ Φ (y, t)) x := by
      refine isRegularPoint_sub_const (hgd x hx) (hδreg x hx ?_) (t • p)
      rw [sub_eq_zero.1 hz, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hp
    have h1 := even_ncard_add_ncard (p := (0 : E')) hdim (hU.preimage continuous_fst) hΦ ?_
      (fun z hz ht h0 ↦ isRegularPoint_of_slice
        ((hΦ.contMDiffAt ((hU.preimage continuous_fst).mem_nhds hz)).mdifferentiableAt (by simp))
        (hslice z.1 hz z.2 ht h0))
      (fun x hx h0 ↦ hslice x hx 0 (by simp) h0) (fun x hx h0 ↦ hslice x hx 1 (by simp) h0)
    · simpa [Φ, sub_eq_zero] using h1
    · convert isCompact_level hKI (f := Φ) (hgKI.sub (by fun_prop)) 0 using 1
      ext z
      refine ⟨fun hz ↦ ⟨⟨⟨hz.1, ?_⟩, hz.2.1⟩, hz.2.2⟩, fun hz ↦ ⟨hz.1.1.1, hz.1.2, hz.2⟩⟩
      rw [sub_eq_zero.1 hz.2.2, norm_smul, Real.norm_of_nonneg hz.2.1.1]
      have h2 := mul_le_of_le_one_left (norm_nonneg p) hz.2.1.2
      linarith
  -- Second, the homotopy from `g` to `h` at the value `p`.
  have e2 : Even ({x | x ∈ U ∧ g x = p}.ncard + {x | (x ∈ U ∧ ‖g x‖ < r) ∧ h x = p}.ncard) := by
    have hL0 : (fun x ↦ L (x, 0)) = g := by
      funext x
      simp [L]
    have hL1 : (fun x ↦ L (x, 1)) = h := by
      funext x
      simp [L]
    have hU'p : {x | x ∈ U' ∧ g x = p} = {x | x ∈ U ∧ g x = p} := by
      ext x
      refine ⟨fun hx ↦ ⟨hx.1.1, hx.2⟩, fun hx ↦ ⟨⟨hx.1, ?_⟩, hx.2⟩⟩
      rw [hx.2]
      linarith
    have h1 := even_ncard_add_ncard (p := p) hdim hO hL ?_ (fun z hz _ hzp ↦ ?_)
      (fun x hx hxp ↦ ?_) fun x hx hxp ↦ ?_
    · have h2 : Even ({x | x ∈ U' ∧ g x = p}.ncard + {x | x ∈ U' ∧ h x = p}.ncard) := by
        rw [← hL0, ← hL1]
        exact h1
      rwa [hU'p] at h2
    · convert isCompact_level hKI (f := L) (((by fun_prop :
        ContinuousOn (fun z : W × ℝ ↦ 1 - z.2) (K ×ˢ Icc (0 : ℝ) 1)).smul hgKI).add
          (continuous_snd.smul (hh.continuous.comp continuous_fst)).continuousOn) p using 1
      ext z
      refine ⟨fun hz ↦ ⟨⟨⟨hz.1.1, hz.1.2.le⟩, hz.2.1⟩, hz.2.2⟩,
        fun hz ↦ ⟨⟨hz.1.1.1, ?_⟩, hz.1.2, hz.2⟩⟩
      have h3 : g z.1 = p + z.2 • (g z.1 - h z.1) := by
        rw [← hz.2]
        simp only [L]
        module
      have h4 := hgh z.1 hz.1.1.1 hz.1.1.2
      have h5 : ‖z.2 • (g z.1 - h z.1)‖ ≤ ‖g z.1 - h z.1‖ := by
        rw [norm_smul, Real.norm_of_nonneg hz.1.2.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hz.1.2.2
      have h6 := norm_add_le p (z.2 • (g z.1 - h z.1))
      rw [← h3] at h6
      change ‖g z.1‖ < r
      linarith
    · by_contra hcon
      exact hpA (.inl ⟨z, ⟨hz, hcon⟩, hzp⟩)
    · rw [hL0]
      exact hgp x hx.1 ((congrFun hL0 x).symm.trans hxp)
    · rw [hL1]
      by_contra hcon
      exact hpA (.inr ⟨x, hcon, (congrFun hL1 x).symm.trans hxp⟩)
  have h3 := e1.add e2
  rw [show ∀ a b c : ℕ, a + b + (b + c) = (a + c) + 2 * b by intros; ring] at h3
  exact (Nat.even_add.1 h3).2 (even_two_mul _)

/-- **Parity of the zeros at the ends of a continuous homotopy.** Let `Φ` be a continuous function
on an open set `O` of `W × ℝ` with values in a vector space of the dimension of `W`, such that the
set of the points of `O` over `[0, 1]` with `‖Φ‖ ≤ r` is compact, for some `r > 0`. If the
restrictions of `Φ` to `t = 0` and to `t = 1` are smooth and `0` is a regular value of both, then
their numbers of zeros have the same parity. -/
theorem even_ncard_zeros_add_ncard_zeros [T2Space W] [SecondCountableTopology W]
    (hdim : finrank ℝ E = finrank ℝ E') {O : Set (W × ℝ)} (hO : IsOpen O) {Φ : W × ℝ → E'}
    (hΦ : ContinuousOn Φ O) {r : ℝ} (hr : 0 < r)
    (hK : IsCompact {z | z ∈ O ∧ z.2 ∈ Icc (0 : ℝ) 1 ∧ ‖Φ z‖ ≤ r})
    (hs0 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ (fun x ↦ Φ (x, 0)) {x | (x, 0) ∈ O})
    (hs1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ (fun x ↦ Φ (x, 1)) {x | (x, 1) ∈ O})
    (h0 : ∀ x, (x, 0) ∈ O → Φ (x, 0) = 0 →
      IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, E') (fun x ↦ Φ (x, 0)) x)
    (h1 : ∀ x, (x, 1) ∈ O → Φ (x, 1) = 0 →
      IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, E') (fun x ↦ Φ (x, 1)) x) :
    Even ({x | (x, 0) ∈ O ∧ Φ (x, 0) = 0}.ncard + {x | (x, 1) ∈ O ∧ Φ (x, 1) = 0}.ncard) := by
  borelize E'
  have : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace E W
  let K : Set (W × ℝ) := {z | z ∈ O ∧ z.2 ∈ Icc (0 : ℝ) 1 ∧ ‖Φ z‖ ≤ r}
  -- A smooth function close to `Φ` on `K`.
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : C^∞⟮𝓘(ℝ, E).prod 𝓘(ℝ, ℝ), W × ℝ; 𝓘(ℝ, E'), E'⟯,
      ∀ z, Ψ z ∈ {y : E' | z ∈ K → ‖Φ z - y‖ < r / 4} := by
    refine exists_contMDiffMap_forall_mem_convex_of_local_const _ (fun z ↦ ?_) fun z ↦ ?_
    · by_cases hz : z ∈ K
      · convert convex_ball (Φ z) (r / 4) using 1
        ext y
        simp [hz, dist_eq_norm']
      · convert convex_univ (𝕜 := ℝ) (E := E')
        simp [hz]
    · by_cases hz : z ∈ K
      · refine ⟨Φ z, ?_⟩
        have h2 := (hΦ.continuousAt (hO.mem_nhds hz.1)).eventually
          (Metric.ball_mem_nhds (Φ z) (by positivity : 0 < r / 4))
        filter_upwards [h2] with y hy _
        rwa [← mem_ball_iff_norm]
      · exact ⟨0, Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hz)
          fun y hy hy' ↦ (hy hy').elim⟩
  have hslice (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      IsCompact {x | x ∈ {x | (x, t) ∈ O} ∧ ‖Φ (x, t)‖ ≤ r} := by
    have h2 := (isCompact_level hK continuousOn_snd t).image (continuous_fst (X := W) (Y := ℝ))
    convert h2 using 1
    ext x
    refine ⟨fun hx ↦ ⟨(x, t), ⟨⟨hx.1, ht, hx.2⟩, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨⟨x', t'⟩, ⟨hz, rfl⟩, rfl⟩
    exact ⟨hz.1, hz.2.2⟩
  have hopen (t : ℝ) : IsOpen {x : W | (x, t) ∈ O} := hO.preimage (by fun_prop)
  have hΨt (t : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ (fun x ↦ Ψ (x, t)) :=
    Ψ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  obtain ⟨δ₀, hδ₀, A₀, hA₀, H₀⟩ := exists_even_end hdim (hopen 0) hs0 (hΨt 0) hr
    (hslice 0 (by simp)) (fun x hx hxr ↦ hΨ (x, 0) ⟨hx, by simp, hxr⟩) h0
  obtain ⟨δ₁, hδ₁, A₁, hA₁, H₁⟩ := exists_even_end hdim (hopen 1) hs1 (hΨt 1) hr
    (hslice 1 (by simp)) (fun x hx hxr ↦ hΨ (x, 1) ⟨hx, by simp, hxr⟩) h1
  -- A common regular value.
  have hB₀ := (hΨt 0).isNullSet_image_criticalPoints (by simp)
  have hB₁ := (hΨt 1).isNullSet_image_criticalPoints (by simp)
  have hB := Ψ.contMDiff.isNullSet_image_criticalPoints (by simp)
  have hmin : 0 < min (min δ₀ δ₁) (r / 4) := by positivity
  obtain ⟨p, hpA, hp⟩ :=
    (((hA₀.union hA₁).union (hB₀.union hB₁)).union hB).dense_compl.exists_mem_open
      (Metric.isOpen_ball (x := 0)) (Metric.nonempty_ball.2 hmin)
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff, lt_min_iff] at hp
  simp only [mem_compl_iff, mem_union, not_or] at hpA
  obtain ⟨⟨⟨hp0, hp1⟩, hp2, hp3⟩, hp4⟩ := hpA
  have e0 := H₀ p hp.1.1 hp0
  have e1 := H₁ p hp.1.2 hp1
  -- The homotopy `Ψ` at the value `p`.
  let O' : Set (W × ℝ) := {z | z ∈ O ∧ ‖Φ z‖ < r}
  have hO' : IsOpen O' := hΦ.norm.isOpen_inter_preimage hO isOpen_Iio
  have e2 := even_ncard_add_ncard (p := p) hdim hO' Ψ.contMDiff.contMDiffOn (by
      convert isCompact_level hK Ψ.contMDiff.continuous.continuousOn p using 1
      ext z
      refine ⟨fun hz ↦ ⟨⟨hz.1.1, hz.2.1, hz.1.2.le⟩, hz.2.2⟩,
        fun hz ↦ ⟨⟨hz.1.1, ?_⟩, hz.1.2.1, hz.2⟩⟩
      have h2 := hΨ z hz.1
      rw [hz.2] at h2
      have h3 := norm_sub_norm_le (Φ z) p
      linarith [hp.2])
    (fun z _ _ hzp ↦ by_contra fun hcon ↦ hp4 ⟨z, hcon, hzp⟩)
    (fun x _ hxp ↦ by_contra fun hcon ↦ hp2 ⟨x, hcon, hxp⟩)
    fun x _ hxp ↦ by_contra fun hcon ↦ hp3 ⟨x, hcon, hxp⟩
  have h3 := (e0.add e1).add (show Even
    ({x | (x ∈ {x | (x, 0) ∈ O} ∧ ‖Φ (x, 0)‖ < r) ∧ Ψ (x, 0) = p}.ncard +
      {x | (x ∈ {x | (x, 1) ∈ O} ∧ ‖Φ (x, 1)‖ < r) ∧ Ψ (x, 1) = p}.ncard) from e2)
  rw [show ∀ a b c d : ℕ, a + b + (c + d) + (b + d) = (a + c) + 2 * (b + d) by intros; ring] at h3
  exact (Nat.even_add.1 h3).2 (even_two_mul _)

end TopComb.MetricVolume.DegreeModTwo
