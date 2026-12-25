module

public import TopComb.EquivariantTriangulation.Model
public import TopComb.BorsukUlamBrouwer
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-!
# Straightening a polyhedral model in a chart

Let `(P, T)` be a polyhedral model of a part of the `G`-manifold `X`, and `S` a slice datum with
chart `e`. The map `T` is changed by a map that is small in the Lipschitz norm so that `e ∘ T`
becomes piecewise linear near the polytope of `S` (`IsModel.exists_straight`). This is the step of
J. H. C. Whitehead's construction of triangulations in which a triangulation is made linear in a
chart; the change is averaged over the stabiliser `H`, so that it is equivariant, and it keeps the
values of the given function `f`, which is affine in the chart.

* `SliceDatum.perturb`: the equivariant perturbation of `T` by a map `w` to the model space.
* `SliceDatum.perturb_sub_eq_sum`: the change of a smooth function under the perturbation.
* `closedBall_subset_image_of_near_id`: a map near the identity covers a smaller ball (Brouwer).
* `IsModel.exists_straight`: the straightening.
-/

open Set Metric Geometry TauCeti Module Filter Topology
open scoped Manifold ContDiff

namespace TopComb.EquivariantTriangulation

/-- A continuous map of a closed ball of radius `2r` that moves every point by at most `r` covers
the concentric ball of radius `r`, by Brouwer's fixed point theorem. -/
theorem closedBall_subset_image_of_near_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {φ : E → E} {y : E} {r : ℝ} (hr : 0 < r)
    (hφ : ContinuousOn φ (closedBall y (2 * r))) (hd : ∀ z ∈ closedBall y (2 * r), ‖φ z - z‖ ≤ r) :
    closedBall y r ⊆ φ '' closedBall y (2 * r) := by
  intro c hc
  let j : E → E := fun z => y + (2 * r) • z
  have hj : ∀ z ∈ closedBall (0 : E) 1, j z ∈ closedBall y (2 * r) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_closedBall, dist_eq_norm]
    simp only [j, add_sub_cancel_left]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have hjc : Continuous j := by fun_prop
  let ψ : E → E := fun z => (2 * r)⁻¹ • (c - (φ (j z) - j z) - y)
  have hψ : ∀ z ∈ closedBall (0 : E) 1, ψ z ∈ closedBall (0 : E) 1 := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    simp only [ψ]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    rw [mem_closedBall, dist_eq_norm] at hc
    calc ‖c - (φ (j z) - j z) - y‖ = ‖(c - y) - (φ (j z) - j z)‖ := by congr 1; abel
      _ ≤ ‖c - y‖ + ‖φ (j z) - j z‖ := norm_sub_le _ _
      _ ≤ 2 * r * 1 := by linarith [hd _ (hj z hz)]
  have hψc : ContinuousOn ψ (closedBall (0 : E) 1) := by
    have h1 : ContinuousOn (fun z => φ (j z)) (closedBall (0 : E) 1) :=
      hφ.comp hjc.continuousOn hj
    exact (((continuousOn_const.sub (h1.sub hjc.continuousOn)).sub continuousOn_const).const_smul _)
  obtain ⟨x, hx⟩ := TopComb.BorsukUlam.exists_fixedPoint_closedBall
    (f := fun z : closedBall (0 : E) 1 => ⟨ψ z, hψ z z.2⟩)
    ((continuousOn_iff_continuous_domRestrict.1 hψc).subtype_mk _)
  have hx' : ψ x = x := congrArg Subtype.val hx
  refine ⟨j x, hj _ x.2, ?_⟩
  have h2 : (2 * r) • ψ x = (2 * r) • (x : E) := by rw [hx']
  simp only [ψ] at h2
  rw [smul_inv_smul₀ (by positivity)] at h2
  have h3 : (2 * r) • (x : E) = j x - y := by simp [j]
  rw [h3, sub_left_inj] at h2
  calc φ (j x) = c - (c - (φ (j x) - j x)) + j x := by abel
    _ = c := by rw [h2]; abel

variable {G E X W : Type*} [Group G] [Fintype G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace X] [ChartedSpace E X] [MulAction G X]

namespace SliceDatum

variable {f : X → ℝ} (S : SliceDatum G E f) {P : Set (G → W)} {T : (G → W) → X}

/-! ### The equivariant perturbation -/

open Classical in
/-- The equivariant perturbation of `T` by a map `w` to the model space: over the translate by `g`
of the source of the chart it adds the value of `w` at the translate of the point, in the chart. -/
noncomputable def perturb (T : (G → W) → X) (w : (G → W) → E) (x : G → W) : X :=
  if h : ∃ g : G, g⁻¹ • T x ∈ S.e.source then
    h.choose • S.e.symm (S.e (h.choose⁻¹ • T x) + w (shift h.choose⁻¹ x)) else T x

/-- The conditions on the perturbing map: it is equivariant under `H`, it does not leave the
target of the chart, and it is tangent to the levels of `f`. -/
structure Admissible (P : Set (G → W)) (T : (G → W) → X) (w : (G → W) → E) : Prop where
  equivariant : ∀ h ∈ S.H, ∀ x ∈ P, w (shift h x) = S.σ h (w x)
  mem_target : ∀ x ∈ P, T x ∈ S.e.source → S.e (T x) + w x ∈ S.e.target
  level : ∀ x ∈ P, S.L (w x) = 0

variable {S} {w : (G → W) → E}

theorem perturb_of_forall_notMem {x : G → W} (h : ∀ g : G, g⁻¹ • T x ∉ S.e.source) :
    S.perturb T w x = T x := by
  rw [perturb, dite_eq_right fun ⟨g, hg⟩ => h g hg]

theorem perturb_of_mem (hM : IsModel E f P T) (hw : S.Admissible P T w) {x : G → W} (hx : x ∈ P)
    {g : G} (hg : g⁻¹ • T x ∈ S.e.source) :
    S.perturb T w x = g • S.e.symm (S.e (g⁻¹ • T x) + w (shift g⁻¹ x)) := by
  have hex : ∃ g : G, g⁻¹ • T x ∈ S.e.source := ⟨g, hg⟩
  rw [perturb, dite_eq_left hex]
  set a := hex.choose with ha
  have has : a⁻¹ • T x ∈ S.e.source := hex.choose_spec
  have hh : g⁻¹ * a ∈ S.H := S.mem_H _ _ has (by simpa [smul_smul, mul_assoc] using hg)
  have h1 : g⁻¹ • T x = (g⁻¹ * a) • a⁻¹ • T x := by simp [smul_smul]
  have h2 : shift g⁻¹ x = shift (g⁻¹ * a) (shift a⁻¹ x) := by simp [mul_assoc]
  have hxa := hM.shift_mem a⁻¹ x hx
  have hT : T (shift a⁻¹ x) ∈ S.e.source := by rwa [hM.map_shift _ _ hx]
  have h3 := hw.mem_target _ hxa hT
  rw [hM.map_shift _ _ hx] at h3
  rw [h1, h2, S.e_smul _ hh _ has, hw.equivariant _ hh _ hxa, ← map_add, S.symm_σ hh h3, smul_smul,
    mul_inv_cancel_left]

theorem perturb_of_forall_eq_zero (hM : IsModel E f P T) (hw : S.Admissible P T w) {x : G → W}
    (hx : x ∈ P) (h : ∀ g : G, w (shift g x) = 0) : S.perturb T w x = T x := by
  by_cases hex : ∃ g : G, g⁻¹ • T x ∈ S.e.source
  · obtain ⟨g, hg⟩ := hex
    rw [perturb_of_mem hM hw hx hg, h, add_zero, S.e.left_inv hg, smul_inv_smul]
  · exact perturb_of_forall_notMem fun g hg => hex ⟨g, hg⟩

theorem perturb_shift (hM : IsModel E f P T) (hw : S.Admissible P T w) (g : G) {x : G → W}
    (hx : x ∈ P) : S.perturb T w (shift g x) = g • S.perturb T w x := by
  have hTg := hM.map_shift g x hx
  by_cases hex : ∃ a : G, a⁻¹ • T x ∈ S.e.source
  · obtain ⟨a, ha⟩ := hex
    have h1 : (g * a)⁻¹ • T (shift g x) = a⁻¹ • T x := by rw [hTg, smul_smul]; simp
    rw [perturb_of_mem hM hw hx ha, perturb_of_mem hM hw (hM.shift_mem g x hx) (g := g * a)
      (by rwa [h1]), h1, smul_smul]
    congr 4
    simp
  · rw [perturb_of_forall_notMem fun a ha => hex ⟨a, ha⟩, perturb_of_forall_notMem, hTg]
    intro a ha
    refine hex ⟨g⁻¹ * a, ?_⟩
    rw [hTg, smul_smul] at ha
    simpa using ha

/-- The perturbation keeps the values of `f`. -/
theorem height_perturb (hM : IsModel E f P T) (hf : ∀ (g : G) (z : X), f (g • z) = f z)
    (hw : S.Admissible P T w) {x : G → W} (hx : x ∈ P) : f (S.perturb T w x) = f (T x) := by
  by_cases hex : ∃ g : G, g⁻¹ • T x ∈ S.e.source
  · obtain ⟨g, hg⟩ := hex
    have hxg := hM.shift_mem g⁻¹ x hx
    have ht := hw.mem_target _ hxg (by rwa [hM.map_shift _ _ hx])
    rw [hM.map_shift _ _ hx] at ht
    rw [perturb_of_mem hM hw hx hg, hf, S.height _ (S.e.map_target ht), S.e.right_inv ht, map_add,
      hw.level _ hxg, add_zero, ← S.height _ hg, hf]
  · rw [perturb_of_forall_notMem fun g hg => hex ⟨g, hg⟩]

/-- **The change of a function under the perturbation**, as a sum over the group of increments of
functions on the model space. Here `χ` is a cut-off function that equals `1` at the points where
the perturbation takes place. -/
theorem perturb_sub_eq_sum (hM : IsModel E f P T) (hw : S.Admissible P T w) {χ : X → ℝ}
    (hχ : ∀ x ∈ P, w x ≠ 0 → T x ∈ S.e.source ∧ χ (T x) = 1 ∧ χ (S.e.symm (S.e (T x) + w x)) = 1)
    (θ : X → ℝ) {x : G → W} (hx : x ∈ P) :
    ∑ g : G, (S.extend (fun z => χ z * θ (g • z))
        (S.localCoord χ (T (shift g⁻¹ x)) + w (shift g⁻¹ x)) -
      S.extend (fun z => χ z * θ (g • z)) (S.localCoord χ (T (shift g⁻¹ x)))) =
      ((elems S.H).card : ℝ) * (θ (S.perturb T w x) - θ (T x)) := by
  set F : G → ℝ := fun g => S.extend (fun z => χ z * θ (g • z))
        (S.localCoord χ (T (shift g⁻¹ x)) + w (shift g⁻¹ x)) -
      S.extend (fun z => χ z * θ (g • z)) (S.localCoord χ (T (shift g⁻¹ x))) with hF
  have hzero : ∀ g, w (shift g⁻¹ x) = 0 → F g = 0 := fun g hg => by simp [hF, hg]
  have hval : ∀ g, g⁻¹ • T x ∈ S.e.source → F g = θ (S.perturb T w x) - θ (T x) := by
    intro g hg
    have hxg := hM.shift_mem g⁻¹ x hx
    have hT := hM.map_shift g⁻¹ x hx
    rw [perturb_of_mem hM hw hx hg]
    by_cases h0 : w (shift g⁻¹ x) = 0
    · rw [hzero g h0, h0, add_zero, S.e.left_inv hg, smul_inv_smul, sub_self]
    · obtain ⟨h1, h2, h3⟩ := hχ _ hxg h0
      have ht := hw.mem_target _ hxg h1
      simp only [hF]
      rw [S.localCoord_of_eq_one h1 h2, S.extend_e _ h1, S.extend_of_mem _ ht, h2, h3, one_mul,
        one_mul, hT, smul_inv_smul]
  by_cases hex : ∃ a : G, a⁻¹ • T x ∈ S.e.source
  · obtain ⟨a, ha⟩ := hex
    rw [sum_eq_card_elems_smul S.H a F (θ (S.perturb T w x) - θ (T x)), nsmul_eq_mul]
    · intro h hh
      refine hval _ ?_
      have := S.smul_mem h⁻¹ (S.H.inv_mem hh) _ ha
      simpa [smul_smul] using this
    · intro h hh
      refine hzero _ ?_
      by_contra h0
      obtain ⟨h1, -⟩ := hχ _ (hM.shift_mem _ x hx) h0
      rw [hM.map_shift _ _ hx, mul_inv_rev, ← smul_smul] at h1
      exact hh (by simpa using S.H.inv_mem (S.mem_H _ _ ha h1))
  · rw [perturb_of_forall_notMem fun g hg => hex ⟨g, hg⟩, sub_self, mul_zero]
    refine Finset.sum_eq_zero fun g _ => hzero g ?_
    by_contra h0
    obtain ⟨h1, -⟩ := hχ _ (hM.shift_mem _ x hx) h0
    rw [hM.map_shift _ _ hx] at h1
    exact hex ⟨g, h1⟩

/-! ### The equivariant piecewise-linear approximation -/

/-- **The correction.** For a cut-off function `μ` that is invariant under `H` and a function `χ`
that equals `1` on the support of `μ`, there are arbitrarily small admissible maps `μ(T) b` such
that `e ∘ T + b` is PL where `μ(T)` does not vanish. -/
theorem exists_correction [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] (hM : IsModel E f P T)
    {μ χ : X → ℝ} (hμ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ μ) (hμH : ∀ h ∈ S.H, ∀ z, μ (h • z) = μ z)
    (hμs : ∀ z, μ z ≠ 0 → z ∈ S.e.source ∧ χ z = 1)
    (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ) (hχs : tsupport χ ⊆ S.e.source) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s b : (G → W) → E, TauCeti.IsPLOn s P ∧ IsPLLimitOn P b ∧
      (∀ x ∈ P, μ (T x) ≠ 0 → s x = S.e (T x) + b x) ∧
      (∀ h ∈ S.H, ∀ x, b (shift h x) = S.σ h (b x)) ∧ (∀ x, S.L (b x) = 0) ∧
      SmallOn P δ fun x => μ (T x) • b x := by
  have hcard : ((elems S.H).card : ℝ) ≠ 0 := by exact_mod_cast (card_elems_pos S.H).ne'
  have hc : IsPLLimitOn P fun x => S.localCoord χ (T x) :=
    hM.limit_vector (S.contMDiff_localCoord hχ hχs)
  let pr : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - S.L.smulRight S.v
  let A : G → E →L[ℝ] E := fun h => ((elems S.H).card : ℝ)⁻¹ • pr.comp (S.σ h)
  have hpr : ∀ y, pr y = y - S.L y • S.v := fun y => by simp [pr]
  have hprσ : ∀ h ∈ S.H, ∀ y, pr (S.σ h y) = S.σ h (pr y) := fun h hh y => by
    rw [hpr, hpr, S.L_σ h hh, map_sub, map_smul, S.σ_v h hh]
  have hLA : ∀ h y, S.L (A h y) = 0 := fun h y => by
    simp only [A, smul_apply, ContinuousLinearMap.comp_apply, hpr, map_smul, map_sub, smul_eq_mul,
      S.L_mul, sub_self, mul_zero]
  obtain ⟨Cμ, hCμ, hμC⟩ := (hM.limit μ hμ).exists_smallOn hM.poly
  set CA : ℝ := ∑ h ∈ elems S.H, ‖A h‖ with hCA
  have hCA0 : 0 ≤ CA := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨s₀, hs₀, hd⟩ := hc (δ / (2 * Cμ * (CA + 1))) (by positivity)
  set ε := δ / (2 * Cμ * (CA + 1)) with hε
  have hε0 : 0 < ε := by positivity
  set d : (G → W) → E := fun x => s₀ x - S.localCoord χ (T x) with hddef
  let b : (G → W) → E := fun x => ∑ h ∈ elems S.H, A h (d (shift h⁻¹ x))
  let s : (G → W) → E := fun x =>
    (∑ h ∈ elems S.H, A h (s₀ (shift h⁻¹ x))) + (f (T x) - S.b) • S.v
  have hsh : ∀ h : G, TauCeti.IsPLOn (fun x : G → W => shift h x) P := fun h =>
    MW.LinearFrame.Cap.isPLOn_clm (shift h) P
  have hbsmall : SmallOn P (CA * ε) b := by
    have : SmallOn P (∑ h ∈ elems S.H, ‖A h‖ * ε) b := by
      refine SmallOn.sum _ fun h _ => ?_
      have h1 := (hd.comp hε0.le (hM.shift_mem h⁻¹)
        (fun x _ y _ => (norm_shift_sub_le h⁻¹ x y).trans (one_mul _).ge) le_rfl).clm_comp (A h)
      rw [one_mul] at h1
      exact h1
    rwa [← Finset.sum_mul] at this
  refine ⟨s, b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine MW.LinearFrame.Cap.isPLOn_add (isPLOn_sum _ fun h _ => ?_) ?_
    · exact (MW.LinearFrame.Cap.isPLOn_clm (A h) univ).comp (hs₀.comp (hsh h⁻¹) (hM.shift_mem h⁻¹))
        fun _ _ => mem_univ _
    · exact MW.LinearFrame.Cap.isPLOn_smul_const (MW.LinearFrame.Cap.isPLOn_sub hM.height
        (MW.LinearFrame.Cap.isPLOn_const _ _)) _
  · exact IsPLLimitOn.sum _ fun h _ => (hM.limit_comp_shift
      ((IsPLLimitOn.of_isPLOn hs₀).sub hc) h⁻¹).clm_comp (A h)
  · intro x hx hμx
    have hxs := (hμs _ hμx).1
    have key : ∑ h ∈ elems S.H, A h (S.localCoord χ (T (shift h⁻¹ x))) =
        S.e (T x) - S.L (S.e (T x)) • S.v := by
      have : ∀ h ∈ elems S.H, A h (S.localCoord χ (T (shift h⁻¹ x))) =
          ((elems S.H).card : ℝ)⁻¹ • pr (S.e (T x)) := by
        intro h hh
        have hh' := mem_elems.1 hh
        have hh'' := S.H.inv_mem hh'
        have hne : μ (h⁻¹ • T x) ≠ 0 := by rwa [hμH _ hh'']
        rw [hM.map_shift _ _ hx, S.localCoord_of_eq_one (hμs _ hne).1 (hμs _ hne).2,
          S.e_smul _ hh'' _ hxs]
        simp only [A, smul_apply, ContinuousLinearMap.comp_apply]
        rw [← S.σ_mul h hh' _ hh'', mul_inv_cancel, S.σ_one]
      rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ hcard, one_smul, hpr]
    have hsum : ∑ h ∈ elems S.H, A h (s₀ (shift h⁻¹ x)) =
        b x + ∑ h ∈ elems S.H, A h (S.localCoord χ (T (shift h⁻¹ x))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun h _ => by rw [← map_add, hddef]; simp
    simp only [s]
    rw [hsum, key, S.height _ hxs, add_sub_cancel_right]
    abel
  · intro h hh x
    simp only [b, map_sum]
    rw [← sum_elems_mul_left hh fun g => A g (d (shift g⁻¹ (shift h x)))]
    refine Finset.sum_congr rfl fun g hg => ?_
    have h1 : shift (h * g)⁻¹ (shift h x) = shift g⁻¹ x := by simp
    rw [h1]
    simp only [A, smul_apply, ContinuousLinearMap.comp_apply, map_smul]
    rw [S.σ_mul h hh g (mem_elems.1 hg), hprσ h hh]
  · intro x
    simp only [b, map_sum, hLA, Finset.sum_const_zero]
  · refine (hμC.smul_of_ne_zero (b := b) (ε := CA * ε) (by positivity) fun x hx _ =>
      ⟨(hbsmall x hx).1, fun y hy _ => (hbsmall x hx).2 y hy⟩).mono ?_
    have : 2 * Cμ * ((CA + 1) * ε) = δ := by
      rw [hε]; field_simp
    calc 2 * Cμ * (CA * ε) ≤ 2 * Cμ * ((CA + 1) * ε) := by gcongr; linarith
      _ = δ := this

/-! ### Smallness of the change of smooth functions -/

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [CompactSpace X]

/-- The perturbation changes a smooth function by a map that is small when the perturbing map is,
and smooth functions still pull back to limits of PL maps. -/
theorem exists_smallOn_perturb (hG : ∀ g : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun z : X => g • z)
    (hM : IsModel E f P T) {χ : X → ℝ} (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ)
    (hχs : tsupport χ ⊆ S.e.source) {θ : X → ℝ} (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ) :
    ∃ M > 0, ∀ (w : (G → W) → E) (δ : ℝ), S.Admissible P T w →
      (∀ x ∈ P, w x ≠ 0 → T x ∈ S.e.source ∧ χ (T x) = 1 ∧ χ (S.e.symm (S.e (T x) + w x)) = 1) →
      0 ≤ δ → δ ≤ 1 → SmallOn P δ w → IsPLLimitOn P w →
      SmallOn P (M * δ) (fun x => θ (S.perturb T w x) - θ (T x)) ∧
        IsPLLimitOn P (θ ∘ S.perturb T w) := by
  have hc : IsPLLimitOn P fun x => S.localCoord χ (T x) :=
    hM.limit_vector (S.contMDiff_localCoord hχ hχs)
  obtain ⟨C, -, hC⟩ := hc.exists_smallOn hM.poly
  have hΦ : ∀ g : G, ContDiff ℝ 2 (S.extend fun z => χ z * θ (g • z)) := fun g => by
    exact_mod_cast contDiff_infty.1 (S.contDiff_extend (hχ.mul (hθ.comp (hG g)))
      ((closure_mono (Function.support_mul_subset_left _ _)).trans hχs)) 2
  choose M hM0 hMs using fun g : G => exists_smallOn_comp_add_sub (hΦ g) hC
  have hcard : (0 : ℝ) < ((elems S.H).card : ℝ) := by exact_mod_cast card_elems_pos S.H
  have hsumpos : 0 < ∑ g, M g := Finset.sum_pos (fun g _ => hM0 g) ⟨1, Finset.mem_univ _⟩
  refine ⟨((elems S.H).card : ℝ)⁻¹ * ∑ g, M g, by positivity,
    fun w δ hw hχw hδ0 hδ1 hwδ hwl => ?_⟩
  have key : ∀ x ∈ P, θ (S.perturb T w x) - θ (T x) = ((elems S.H).card : ℝ)⁻¹ •
      ∑ g : G, (S.extend (fun z => χ z * θ (g • z))
        (S.localCoord χ (T (shift g⁻¹ x)) + w (shift g⁻¹ x)) -
      S.extend (fun z => χ z * θ (g • z)) (S.localCoord χ (T (shift g⁻¹ x)))) := by
    intro x hx
    rw [perturb_sub_eq_sum hM hw hχw θ hx, smul_eq_mul, inv_mul_cancel_left₀ hcard.ne']
  constructor
  · have h1 : SmallOn P (∑ g, M g * δ) fun x => ∑ g : G, (S.extend (fun z => χ z * θ (g • z))
        (S.localCoord χ (T (shift g⁻¹ x)) + w (shift g⁻¹ x)) -
      S.extend (fun z => χ z * θ (g • z)) (S.localCoord χ (T (shift g⁻¹ x)))) := by
      refine SmallOn.sum _ fun g _ => ?_
      have := (hMs g w δ hδ0 hδ1 hwδ).comp (mul_nonneg (hM0 g).le hδ0) (hM.shift_mem g⁻¹)
        (fun x _ y _ => (norm_shift_sub_le g⁻¹ x y).trans (one_mul _).ge) le_rfl
      rw [one_mul] at this
      exact this
    refine ((h1.clm_comp (((elems S.H).card : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ)).mono ?_).congr
      fun x hx => ?_
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), ← Finset.sum_mul, mul_assoc]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_of_le_one_left (mul_nonneg hsumpos.le hδ0) ContinuousLinearMap.norm_id_le
    · simp only [key x hx, smul_apply, ContinuousLinearMap.id_apply]
  · have h1 : IsPLLimitOn P fun x => ∑ g : G, (S.extend (fun z => χ z * θ (g • z))
        (S.localCoord χ (T (shift g⁻¹ x)) + w (shift g⁻¹ x)) -
      S.extend (fun z => χ z * θ (g • z)) (S.localCoord χ (T (shift g⁻¹ x)))) := by
      refine IsPLLimitOn.sum _ fun g _ => ?_
      exact hM.limit_comp_shift (((hc.add hwl).contDiff_comp hM.poly (hΦ g)).sub
        (hc.contDiff_comp hM.poly (hΦ g))) g⁻¹
    refine ((hM.limit θ hθ).add
      (h1.clm_comp (((elems S.H).card : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ))).congr fun x hx => ?_
    have := key x hx
    simp only [Function.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at this ⊢
    rw [← this]; ring

/-- The version for the sum of the increments of finitely many functions. -/
theorem exists_gauge_perturb (hG : ∀ g : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun z : X => g • z)
    (hM : IsModel E f P T) {χ : X → ℝ} (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ)
    (hχs : tsupport χ ⊆ S.e.source) (l : List (X → ℝ))
    (hl : ∀ θ ∈ l, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ) :
    ∃ M > 0, ∀ (w : (G → W) → E) (δ : ℝ), S.Admissible P T w →
      (∀ x ∈ P, w x ≠ 0 → T x ∈ S.e.source ∧ χ (T x) = 1 ∧ χ (S.e.symm (S.e (T x) + w x)) = 1) →
      0 ≤ δ → δ ≤ 1 → SmallOn P δ w → IsPLLimitOn P w → ∀ x ∈ P, ∀ y ∈ P,
      gauge l (T x) (T y) ≤ gauge l (S.perturb T w x) (S.perturb T w y) + M * δ * ‖x - y‖ := by
  induction l with
  | nil => exact ⟨1, one_pos, fun w δ _ _ h0 _ _ _ x _ y _ => by simp; positivity⟩
  | cons θ l ih =>
    obtain ⟨M₁, hM₁, h₁⟩ := ih fun η hη => hl η (by simp [hη])
    obtain ⟨M₂, hM₂, h₂⟩ := exists_smallOn_perturb (S := S) hG hM hχ hχs (hl θ (by simp))
    refine ⟨M₁ + M₂, by positivity, fun w δ hw hχw hδ0 hδ1 hwδ hwl x hx y hy => ?_⟩
    have h3 := h₁ w δ hw hχw hδ0 hδ1 hwδ hwl x hx y hy
    have h4 := ((h₂ w δ hw hχw hδ0 hδ1 hwδ hwl).1 x hx).2 y hy
    rw [Real.norm_eq_abs, abs_sub_comm] at h4
    simp only [gauge_cons]
    have h5 : |θ (T x) - θ (T y)| ≤ |θ (S.perturb T w x) - θ (S.perturb T w y)| +
        |θ (S.perturb T w y) - θ (T y) - (θ (S.perturb T w x) - θ (T x))| := by
      refine le_trans (le_of_eq ?_) (abs_add_le _ _)
      congr 1; ring
    linarith

end SliceDatum

/-! ### The straightening -/

open SliceDatum in
/-- **Straightening.** Let `(P, T)` be a model, `S` a slice datum and `A` a compact set in the
interior of the image of `T`. There is another map `T'` on `P` that is a model with `A` in the
interior of its image, and a PL map `s` that agrees with the chart `e` composed with `T'` at all
points whose image belongs to a neighbourhood of the polytope of `S`. -/
theorem IsModel.exists_straight [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [T2Space X]
    [CompactSpace X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (hG : ∀ g : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun z : X => g • z) {f : X → ℝ}
    (hf : ∀ (g : G) (z : X), f (g • z) = f z) {P : Set (G → W)} {T : (G → W) → X}
    (hM : IsModel E f P T) (S : SliceDatum G E f) {A : Set X} (hA : IsCompact A)
    (hAT : A ⊆ interior (T '' P)) :
    ∃ T' : (G → W) → X, IsModel E f P T' ∧ A ⊆ interior (T' '' P) ∧
      ∃ s : (G → W) → E, TauCeti.IsPLOn s P ∧ ∃ N, IsOpen N ∧ S.cap ⊆ N ∧ N ⊆ S.e.source ∧
        ∀ x ∈ P, T' x ∈ N → s x = S.e (T' x) := by
  -- the cut-off functions
  obtain ⟨μ, hμ, hμ01, hμH, hμ1, hμs⟩ := exists_cutoff hG S.H S.isCompact_cap.isClosed
    S.e.open_source S.cap_subset (fun h hh z hz => S.smul_mem_cap hh hz) S.smul_mem
  obtain ⟨O₁, hO₁, hcO₁, hO₁μ⟩ := eventually_nhdsSet_iff_exists.1 hμ1
  have hK₁ : IsCompact (S.e '' tsupport μ) :=
    (isClosed_tsupport μ).isCompact.image_of_continuousOn (S.e.continuousOn.mono hμs)
  have hK₁t : S.e '' tsupport μ ⊆ S.e.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact S.e.map_source (hμs hz)
  obtain ⟨δ₀, hδ₀, hthick⟩ := hK₁.exists_cthickening_subset_open S.e.open_target hK₁t
  have hK₂ : IsCompact (S.e.symm '' cthickening δ₀ (S.e '' tsupport μ)) :=
    hK₁.cthickening.image_of_continuousOn (S.e.continuousOn_symm.mono hthick)
  have hK₂s : S.e.symm '' cthickening δ₀ (S.e '' tsupport μ) ⊆ S.e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact S.e.map_target (hthick hy)
  obtain ⟨χ, hχ, -, -, hχ1, hχs⟩ := exists_cutoff hG (⊥ : Subgroup G) hK₂.isClosed
    S.e.open_source hK₂s (fun h hh z hz => by rwa [Subgroup.mem_bot.1 hh, one_smul])
    (fun h hh z hz => by rwa [Subgroup.mem_bot.1 hh, one_smul])
  have hχK : ∀ z ∈ S.e.symm '' cthickening δ₀ (S.e '' tsupport μ), χ z = 1 := fun z hz =>
    hχ1.self_of_nhdsSet z hz
  have hμχ : ∀ z, μ z ≠ 0 → z ∈ S.e.source ∧ χ z = 1 := fun z hz => by
    have hz' : z ∈ tsupport μ := subset_tsupport μ hz
    exact ⟨hμs hz', hχK z ⟨S.e z, self_subset_cthickening _ (mem_image_of_mem _ hz'),
      S.e.left_inv (hμs hz')⟩⟩
  -- the neighbourhood of the polytope on which the new map is straight
  have hO₂ : IsOpen (S.e.target ∩ S.e.symm ⁻¹' O₁) := S.e.isOpen_inter_preimage_symm hO₁
  obtain ⟨δ₁, hδ₁, hthick₁⟩ := S.isCompact_hull.exists_thickening_subset_open hO₂
    fun y hy => ⟨S.hull_subset hy, hcO₁ ⟨y, hy, rfl⟩⟩
  -- the radius of the balls in the image
  have hO₃ : IsOpen (S.e.target ∩ S.e.symm ⁻¹' interior (T '' P)) :=
    S.e.isOpen_inter_preimage_symm isOpen_interior
  have hGA : IsClosed (⋃ g : G, (fun z : X => g • z) ⁻¹' A) :=
    isClosed_iUnion_of_finite fun g => hA.isClosed.preimage (hG g).continuous
  have hK₃ : IsCompact (S.e '' (tsupport μ ∩ ⋃ g : G, (fun z : X => g • z) ⁻¹' A)) :=
    ((isClosed_tsupport μ).inter hGA).isCompact.image_of_continuousOn
      (S.e.continuousOn.mono (inter_subset_left.trans hμs))
  obtain ⟨ρ, hρ, hthick₃⟩ := hK₃.exists_cthickening_subset_open hO₃ (by
    rintro _ ⟨z, ⟨hz, hzA⟩, rfl⟩
    obtain ⟨g, hg⟩ := mem_iUnion.1 hzA
    refine ⟨S.e.map_source (hμs hz), ?_⟩
    rw [mem_preimage, S.e.left_inv (hμs hz)]
    simpa using hM.smul_mem_interior_image (fun g => (hG g).continuous) g⁻¹ (hAT hg))
  obtain ⟨l, hl, hanti⟩ := hM.anti
  obtain ⟨M, hM0, hgauge⟩ := exists_gauge_perturb (S := S) hG hM hχ hχs l hl
  -- the perturbing map
  let δ : ℝ := min 1 (min δ₀ (min (δ₁ / 4) (min (ρ / 2) (2 * M)⁻¹)))
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδδ₀ : δ ≤ δ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hδδ₁ : δ ≤ δ₁ / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδρ : δ ≤ ρ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hδM : M * δ ≤ 1 / 2 := by
    have : δ ≤ (2 * M)⁻¹ := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    calc M * δ ≤ M * (2 * M)⁻¹ := by gcongr
      _ = 1 / 2 := by field_simp
  obtain ⟨s, b, hs, hbl, hsb, hbH, hLb, hsmall⟩ :=
    exists_correction (S := S) hM hμ hμH hμχ hχ hχs hδ
  let w : (G → W) → E := fun x => μ (T x) • b x
  have hw0 : ∀ x, w x ≠ 0 → μ (T x) ≠ 0 := fun x hx h => hx (by simp [w, h])
  have hnear : ∀ x ∈ P, w x ≠ 0 → S.e (T x) + w x ∈ cthickening δ₀ (S.e '' tsupport μ) := by
    intro x hx h
    refine mem_cthickening_of_dist_le _ (S.e (T x)) _ _
      (mem_image_of_mem _ (subset_tsupport μ (hw0 x h))) ?_
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (hsmall x hx).1.trans hδδ₀
  have hadm : S.Admissible P T w := by
    refine ⟨fun h hh x hx => ?_, fun x hx hxs => ?_, fun x _ => by simp [w, hLb]⟩
    · simp only [w]
      rw [hM.map_shift h x hx, hμH h hh, hbH h hh, map_smul]
    · by_cases h0 : w x = 0
      · rw [h0, add_zero]; exact S.e.map_source hxs
      · exact hthick (hnear x hx h0)
  have hadm' : ∀ x ∈ P, w x ≠ 0 →
      T x ∈ S.e.source ∧ χ (T x) = 1 ∧ χ (S.e.symm (S.e (T x) + w x)) = 1 := fun x hx h =>
    ⟨(hμχ _ (hw0 x h)).1, (hμχ _ (hw0 x h)).2, hχK _ (mem_image_of_mem _ (hnear x hx h))⟩
  have hwl : IsPLLimitOn P w :=
    ((hM.limit μ hμ).prodMk hbl).contDiff_comp hM.poly (θ := fun p : ℝ × E => p.1 • p.2)
      (by fun_prop)
  set T' := S.perturb T w with hT'
  have hM' : IsModel E f P T' := by
    refine ⟨hM.poly, hM.shift_mem, fun g x hx => perturb_shift hM hadm g hx, fun θ hθ => ?_,
      ⟨l.map fun θ z => 2 * θ z, ?_, fun x hx y hy => ?_⟩, ?_⟩
    · obtain ⟨_, _, h⟩ := exists_smallOn_perturb (S := S) hG hM hχ hχs hθ
      exact (h w δ hadm hadm' hδ.le hδ1 hsmall hwl).2
    · intro θ hθ
      obtain ⟨η, hη, rfl⟩ := List.mem_map.1 hθ
      exact contMDiff_const.mul (hl η hη)
    · have h1 := hgauge w δ hadm hadm' hδ.le hδ1 hsmall hwl x hx y hy
      have h2 := hanti x hx y hy
      have h3 : gauge (l.map fun θ z => 2 * θ z) (T' x) (T' y) = 2 * gauge l (T' x) (T' y) := by
        clear * -
        induction l with
        | nil => simp
        | cons θ l ih =>
          simp only [List.map_cons, gauge_cons, ih, mul_add, ← mul_sub, abs_mul, abs_two]
      rw [h3]
      have h4 : M * δ * ‖x - y‖ ≤ 1 / 2 * ‖x - y‖ := by gcongr
      linarith
    · exact hM.height.congr fun x hx => height_perturb hM hf hadm hx
  refine ⟨T', hM', fun t ht => ?_, s, hs,
    S.e.source ∩ S.e ⁻¹' thickening (δ₁ / 2) S.hull,
    S.e.isOpen_inter_preimage isOpen_thickening, fun z hz => ⟨S.cap_subset hz, ?_⟩,
    inter_subset_left, fun x hx hxN => ?_⟩
  · -- the interior of the image
    by_cases hex : ∃ g : G, g⁻¹ • t ∈ tsupport μ
    · obtain ⟨g, hg⟩ := hex
      suffices h : g⁻¹ • t ∈ interior (T' '' P) by
        simpa using hM'.smul_mem_interior_image (fun g => (hG g).continuous) g h
      set t₀ := g⁻¹ • t with ht₀
      have ht₀s := hμs hg
      have hball : closedBall (S.e t₀) (2 * (ρ / 2)) ⊆
          S.e.target ∩ S.e.symm ⁻¹' interior (T '' P) := by
        rw [mul_div_cancel₀ _ two_ne_zero]
        have hmem : t₀ ∈ tsupport μ ∩ ⋃ g : G, (fun z : X => g • z) ⁻¹' A :=
          ⟨hg, mem_iUnion.2 ⟨g, by simpa [ht₀] using ht⟩⟩
        exact (closedBall_subset_cthickening (mem_image_of_mem S.e hmem) ρ).trans hthick₃
      let κ : E → G → W := fun y => Function.invFunOn T P (S.e.symm y)
      have hκ : ∀ y ∈ closedBall (S.e t₀) (2 * (ρ / 2)), κ y ∈ P ∧ T (κ y) = S.e.symm y := by
        intro y hy
        have := interior_subset (hball hy).2
        exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩
      have hκc : ContinuousOn κ (closedBall (S.e t₀) (2 * (ρ / 2))) :=
        hM.continuousOn_invFunOn.comp (S.e.continuousOn_symm.mono fun y hy => (hball hy).1)
          fun y hy => interior_subset (hball hy).2
      have hcov := closedBall_subset_image_of_near_id (φ := fun y => y + w (κ y)) (half_pos hρ)
        (continuousOn_id.add ((hsmall.continuousOn hδ.le).comp hκc fun y hy => (hκ y hy).1))
        (fun y hy => by
          rw [add_sub_cancel_left]
          exact (hsmall _ (hκ y hy).1).1.trans hδρ)
      refine mem_interior.2 ⟨S.e.source ∩ S.e ⁻¹' ball (S.e t₀) (ρ / 2), ?_,
        S.e.isOpen_inter_preimage isOpen_ball, ht₀s, mem_ball_self (half_pos hρ)⟩
      rintro u ⟨hu, hub⟩
      obtain ⟨y, hy, hyu⟩ := hcov (ball_subset_closedBall hub)
      obtain ⟨hyP, hyT⟩ := hκ y hy
      refine ⟨κ y, hyP, ?_⟩
      have h1 : (1 : G)⁻¹ • T (κ y) = S.e.symm y := by rw [inv_one, one_smul, hyT]
      rw [hT', perturb_of_mem hM hadm hyP (g := 1)
        (by rw [h1]; exact S.e.map_target (hball hy).1), h1, S.e.right_inv (hball hy).1]
      simp only [one_smul, inv_one, shift_one]
      beta_reduce at hyu
      rw [hyu, S.e.left_inv hu]
    · have hU : IsOpen (interior (T '' P) ∩
          ⋂ g : G, (fun z : X => g⁻¹ • z) ⁻¹' (tsupport μ)ᶜ) :=
        isOpen_interior.inter (isOpen_iInter_of_finite fun g : G =>
          (isClosed_tsupport μ).isOpen_compl.preimage (hG g⁻¹).continuous)
      have htU : t ∈ interior (T '' P) ∩ ⋂ g : G, (fun z : X => g⁻¹ • z) ⁻¹' (tsupport μ)ᶜ :=
        ⟨hAT ht, mem_iInter.2 fun g => mt (fun hg => ⟨g, hg⟩) hex⟩
      refine mem_interior.2 ⟨_, ?_, hU, htU⟩
      rintro u ⟨hu, hug⟩
      obtain ⟨x, hx, rfl⟩ := interior_subset hu
      refine ⟨x, hx, perturb_of_forall_eq_zero hM hadm hx fun g => ?_⟩
      by_contra h0
      have h1 := subset_tsupport μ (hw0 _ h0)
      rw [hM.map_shift g x hx] at h1
      exact (mem_iInter.1 hug g⁻¹) (by simpa using h1)
  · exact self_subset_thickening (half_pos hδ₁) _ ((S.mem_cap_iff (S.cap_subset hz)).1 hz)
  · -- the new map is straight near the polytope
    obtain ⟨hxs, hxh⟩ := hxN
    have hTx : (1 : G)⁻¹ • T x ∈ S.e.source := by
      by_cases hex : ∃ g : G, g⁻¹ • T x ∈ S.e.source
      · obtain ⟨g, hg⟩ := hex
        have hxg := hM.shift_mem g⁻¹ x hx
        have ht := hadm.mem_target _ hxg (by rwa [hM.map_shift _ _ hx])
        rw [hM.map_shift _ _ hx] at ht
        rw [hT', perturb_of_mem hM hadm hx hg] at hxs
        have hgH := S.mem_H g _ (S.e.map_target ht) hxs
        simpa using S.smul_mem g hgH _ hg
      · rw [hT', perturb_of_forall_notMem fun g hg => hex ⟨g, hg⟩] at hxs
        simpa using hxs
    have h1 := perturb_of_mem hM hadm hx hTx
    simp only [inv_one, one_smul, shift_one] at h1 hTx
    have h2 := hadm.mem_target x hx hTx
    have h3 : S.e (T' x) = S.e (T x) + w x := by rw [hT', h1, S.e.right_inv h2]
    have h4 : S.e (T x) ∈ thickening δ₁ S.hull := by
      obtain ⟨y, hy, hyd⟩ := mem_thickening_iff.1 hxh
      refine mem_thickening_iff.2 ⟨y, hy, ?_⟩
      have h5 : dist (S.e (T x)) (S.e (T' x)) ≤ δ₁ / 4 := by
        rw [h3, dist_eq_norm, sub_add_cancel_left, norm_neg]
        exact (hsmall x hx).1.trans hδδ₁
      have := dist_triangle (S.e (T x)) (S.e (T' x)) y
      linarith
    have h6 : μ (T x) = 1 := by
      have := (hthick₁ h4).2
      rw [mem_preimage, S.e.left_inv hTx] at this
      exact hO₁μ _ this
    rw [h3, hsb x hx (by rw [h6]; exact one_ne_zero)]
    simp [w, h6]

end TopComb.EquivariantTriangulation
