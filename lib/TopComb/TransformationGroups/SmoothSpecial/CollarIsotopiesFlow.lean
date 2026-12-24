module

public import TopComb.Smooth.IsotopyEquivariant
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Geometry.Manifold.Flow.Related
public import TauCeti.Geometry.Manifold.IntegralCurve.Monotone

/-!
# Equivariant motions along the fibres of an invariant map

Let a compact Lie group `G` act smoothly on a boundaryless manifold `N`, and let `T : N → ℝ` (the
time) and `Ψ : N → P` be smooth invariant maps, such that the set of points with a given value of
`Ψ` and times in a compact interval is compact. If near every point of `N` there is a smooth motion
that increases the time with speed one and preserves `Ψ`, then there is an equivariant flow on `N`
with these properties (`TopComb.exists_equivariant_flow`). On a set that is a union of fibres of
`Ψ` a further equivariant map `κ : N → Q` may be preserved.

This is the integration step in the proof of G. E. Bredon, *Introduction to Compact Transformation
Groups*, Academic Press, 1972, Theorem VI.6.1 (p. 328). The velocities of the local motions are
glued by a partition of unity and averaged over `G`.

* `TopComb.motionVelocities`: the admissible velocities at a point;
* `TopComb.exists_equivariant_velocityField`: the equivariant field of admissible velocities;
* `TopComb.exists_equivariant_flow`: its flow.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Function Bundle TauCeti Manifold
open scoped Topology ContDiff Manifold

namespace TopComb

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [MulAction G N]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  {HQ : Type*} [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q] [MulAction G Q]

variable (J IP IQ) in
/-- **The admissible velocities** at `u`: the vectors `z` with `dT(z) = 1` and `dΨ(z) = 0`, and
`dκ(z) = 0` if `u ∈ S`. -/
def motionVelocities (T : N → ℝ) (Ψ : N → P) (κ : N → Q) (S : Set N) (u : N) :
    Set (TangentSpace J u) :=
  {z | (mfderiv J 𝓘(ℝ, ℝ) T u z : ℝ) = 1 ∧ (mfderiv J IP Ψ u z : EP) = 0 ∧
    (u ∈ S → (mfderiv J IQ κ u z : EQ) = 0)}

variable {T : N → ℝ} {Ψ : N → P} {κ : N → Q} {S : Set N}

omit [MulAction G N] [MulAction G Q] in
theorem convex_motionVelocities (u : N) : Convex ℝ (motionVelocities J IP IQ T Ψ κ S u) := by
  rintro z ⟨h1, h2, h3⟩ z' ⟨h1', h2', h3'⟩ a b - - hab
  refine ⟨?_, ?_, fun hu ↦ ?_⟩
  · refine ((mfderiv J 𝓘(ℝ, ℝ) T u).map_add _ _).trans ?_
    rw [map_smul, map_smul]
    rw [h1, h1']
    change a * 1 + b * 1 = 1
    rw [mul_one, mul_one, hab]
  · refine ((mfderiv J IP Ψ u).map_add _ _).trans ?_
    rw [map_smul, map_smul]
    change a • (mfderiv J IP Ψ u z : EP) + b • (mfderiv J IP Ψ u z' : EP) = 0
    rw [h2, h2', smul_zero, smul_zero, add_zero]
  · refine ((mfderiv J IQ κ u).map_add _ _).trans ?_
    rw [map_smul, map_smul]
    change a • (mfderiv J IQ κ u z : EQ) + b • (mfderiv J IQ κ u z' : EQ) = 0
    rw [h3 hu, h3' hu, smul_zero, smul_zero, add_zero]

omit [MulAction G N] [MulAction G Q] in
theorem isClosed_motionVelocities (u : N) :
    IsClosed (motionVelocities J IP IQ T Ψ κ S u : Set EN) := by
  have h1 : IsClosed {z : EN | (mfderiv J 𝓘(ℝ, ℝ) T u z : ℝ) = 1} :=
    isClosed_eq (mfderiv J 𝓘(ℝ, ℝ) T u).continuous continuous_const
  have h2 : IsClosed {z : EN | (mfderiv J IP Ψ u z : EP) = 0} :=
    isClosed_eq (mfderiv J IP Ψ u).continuous continuous_const
  have h3 : IsClosed {z : EN | u ∈ S → (mfderiv J IQ κ u z : EQ) = 0} := by
    by_cases hu : u ∈ S
    · have h4 : {z : EN | u ∈ S → (mfderiv J IQ κ u z : EQ) = 0} =
          {z : EN | (mfderiv J IQ κ u z : EQ) = 0} := by
        ext z
        exact ⟨fun h ↦ h hu, fun h _ ↦ h⟩
      rw [h4]
      exact isClosed_eq (mfderiv J IQ κ u).continuous continuous_const
    · simp only [hu, false_imp_iff, ofPred_true, isClosed_univ]
  exact h1.inter (h2.inter h3)

omit [MulAction G N] [MulAction G Q] in
/-- Admissibility at equal points. -/
theorem mem_motionVelocities_congr {x u : N} (h : x = u) {z : EN}
    (hz : z ∈ (motionVelocities J IP IQ T Ψ κ S x : Set EN)) :
    z ∈ (motionVelocities J IP IQ T Ψ κ S u : Set EN) := by
  subst h
  exact hz

omit [MulAction G N] [MulAction G Q] in
/-- The velocity of a curve that moves with speed one in time, preserves `Ψ`, and preserves `κ` if
it starts in `S`, is admissible. -/
theorem mfderiv_mem_motionVelocities (hT : MDifferentiable J 𝓘(ℝ, ℝ) T)
    (hΨ : MDifferentiable J IP Ψ) (hκ : MDifferentiable J IQ κ) {c : ℝ → N}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) J c 0) (h1 : ∀ᶠ r in 𝓝 0, T (c r) = T (c 0) + r)
    (h2 : ∀ᶠ r in 𝓝 0, Ψ (c r) = Ψ (c 0)) (h3 : c 0 ∈ S → ∀ᶠ r in 𝓝 0, κ (c r) = κ (c 0)) :
    mfderiv 𝓘(ℝ, ℝ) J c 0 (1 : ℝ) ∈ motionVelocities J IP IQ T Ψ κ S (c 0) := by
  refine ⟨?_, ?_, fun hu ↦ ?_⟩
  · refine (mfderiv_comp_apply (0 : ℝ) (hT (c 0)) hc (1 : ℝ)).symm.trans ?_
    have h4 : (T ∘ c) =ᶠ[𝓝 0] fun r ↦ T (c 0) + r := h1
    rw [h4.mfderiv_eq, mfderiv_eq_fderiv]
    have h5 : HasDerivAt (fun r : ℝ ↦ T (c 0) + r) 1 0 := (hasDerivAt_id 0).const_add _
    exact h5.deriv
  · refine (mfderiv_comp_apply (0 : ℝ) (hΨ (c 0)) hc (1 : ℝ)).symm.trans ?_
    have h4 : (Ψ ∘ c) =ᶠ[𝓝 0] fun _ ↦ Ψ (c 0) := h2
    rw [h4.mfderiv_eq, mfderiv_const]
    rfl
  · refine (mfderiv_comp_apply (0 : ℝ) (hκ (c 0)) hc (1 : ℝ)).symm.trans ?_
    have h4 : (κ ∘ c) =ᶠ[𝓝 0] fun _ ↦ κ (c 0) := h3 hu
    rw [h4.mfderiv_eq, mfderiv_const]
    rfl

variable (J T Ψ κ S) in
/-- **Local motions.** Near every point `u₀` there is a smooth family of curves `r ↦ Λ(u, r)` with
`Λ(u, 0) = u` that increases the time `T` with speed one and preserves `Ψ`. The curves of points of
`S` preserve `κ`. -/
def HasLocalMotions : Prop :=
  ∀ u₀ : N, ∃ O : Set (N × ℝ), IsOpen O ∧ (u₀, 0) ∈ O ∧ ∃ Λ : N → ℝ → N,
    ContMDiffOn (J.prod 𝓘(ℝ, ℝ)) J ∞ (uncurry Λ) O ∧ ∀ u r, (u, r) ∈ O → Λ u 0 = u ∧
      T (Λ u r) = T u + r ∧ Ψ (Λ u r) = Ψ u ∧ (u ∈ S → κ (Λ u r) = κ u)

section Field

variable [LieGroup I ∞ G] [CompactSpace G] [T2Space G] [ContMDiffSMul I J ∞ G N]
  [ContMDiffSMul I IQ ∞ G Q] [FiniteDimensional ℝ EN] [J.Boundaryless]
  [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]

omit [MulAction G N] [MulAction G Q] [J.Boundaryless] in
/-- A smooth field of admissible velocities, from local motions. -/
theorem HasLocalMotions.exists_velocityField (h : HasLocalMotions J T Ψ κ S)
    (hT : MDifferentiable J 𝓘(ℝ, ℝ) T) (hΨ : MDifferentiable J IP Ψ)
    (hκ : MDifferentiable J IQ κ) :
    ∃ Z : (u : N) → TangentSpace J u,
      ContMDiff J J.tangent ∞ (fun u ↦ (⟨u, Z u⟩ : TangentBundle J N)) ∧
        ∀ u, Z u ∈ motionVelocities J IP IQ T Ψ κ S u := by
  refine Exists.elim (exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤) J
    (F_fiber := EN) (V := fun u : N ↦ TangentSpace J u) (motionVelocities J IP IQ T Ψ κ S)
    convex_motionVelocities fun u₀ ↦ ?_) fun s hs ↦ ⟨s, s.contMDiff, hs⟩
  obtain ⟨O, hO, hu₀, Λ, hΛ, hΛO⟩ := h u₀
  have hU : IsOpen {u : N | (u, (0 : ℝ)) ∈ O} := hO.preimage (by fun_prop)
  refine ⟨_, hU.mem_nhds hu₀, fun u ↦ (mfderiv 𝓘(ℝ, ℝ) J (Λ u) 0 (1 : ℝ) : EN), ?_, ?_⟩
  · have hsec : ContMDiff J (J.prod 𝓘(ℝ, ℝ)).tangent ∞ (fun u : N ↦
        (⟨(u, (0 : ℝ)), ((0 : EN), (1 : ℝ))⟩ : TangentBundle (J.prod 𝓘(ℝ, ℝ)) (N × ℝ))) := by
      have hclock : ContMDiff J 𝓘(ℝ, ℝ).tangent ∞
          (fun _ : N ↦ (⟨(0 : ℝ), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := contMDiff_const
      have hzero : ContMDiff J J.tangent ∞ (fun u : N ↦ (⟨u, (0 : EN)⟩ : TangentBundle J N)) :=
        contMDiff_zeroSection ℝ (TangentSpace J : N → Type _)
      exact contMDiff_equivTangentBundleProd_symm.comp (hzero.prodMk hclock)
    have hT := hΛ.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hO.uniqueMDiffOn
    refine (hT.comp hsec.contMDiffOn (s := {u : N | (u, (0 : ℝ)) ∈ O}) fun u hu ↦ hu).congr
      fun u hu ↦ ?_
    have hΛu : MDifferentiableAt (J.prod 𝓘(ℝ, ℝ)) J (uncurry Λ) (u, (0 : ℝ)) :=
      (hΛ.contMDiffAt (hO.mem_nhds hu)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I'' := J) (0 : ℝ) (f := fun r : ℝ ↦ (u, r)) hΛu
      (contMDiff_const.prodMk contMDiff_id |>.mdifferentiable (n := ∞) (by simp) _) (1 : ℝ)
    rw [mfderiv_prod_right] at h1
    refine (tangentBundle_mk_congr (hΛO u 0 hu).1.symm _).trans ?_
    refine congrArg (TotalSpace.mk (Λ u 0)) ?_
    refine Eq.trans h1 ?_
    exact congrArg (fun L : EN × ℝ →L[ℝ] EN ↦ L ((0 : EN), (1 : ℝ)))
      (mfderivWithin_of_isOpen hO hu).symm
  · intro u hu
    have hev : ∀ᶠ r in 𝓝 (0 : ℝ), (u, r) ∈ O :=
      (hO.preimage (by fun_prop : Continuous fun r : ℝ ↦ (u, r))).mem_nhds hu
    have h0 : Λ u 0 = u := (hΛO u 0 hu).1
    have hc : MDifferentiableAt 𝓘(ℝ, ℝ) J (Λ u) 0 :=
      ((hΛ.contMDiffAt (hO.mem_nhds hu)).comp (0 : ℝ) (f := fun r : ℝ ↦ (u, r))
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have h1 := mfderiv_mem_motionVelocities (S := S) hT hΨ hκ hc
      (hev.mono fun r hr ↦ by rw [h0]; exact (hΛO u r hr).2.1)
      (hev.mono fun r hr ↦ by rw [h0]; exact (hΛO u r hr).2.2.1)
      fun hu' ↦ hev.mono fun r hr ↦ by rw [h0] at hu' ⊢; exact (hΛO u r hr).2.2.2 hu'
    exact mem_motionVelocities_congr (EN := EN) h0 h1

omit [FiniteDimensional ℝ EN] [J.Boundaryless] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N] [LieGroup I ∞ G] [CompactSpace G] [T2Space G] in
include I in
/-- The differential of `u ↦ g u` maps admissible velocities to admissible velocities. -/
theorem mfderiv_smul_mem_motionVelocities (hT : ContMDiff J 𝓘(ℝ, ℝ) ∞ T) (hΨ : ContMDiff J IP ∞ Ψ)
    (hκ : ContMDiff J IQ ∞ κ) (hTG : ∀ (g : G) u, T (g • u) = T u)
    (hΨG : ∀ (g : G) u, Ψ (g • u) = Ψ u) (hκG : ∀ (g : G) u, κ (g • u) = g • κ u)
    (hSG : ∀ (g : G) u, u ∈ S → g • u ∈ S) (g : G) (w : N) {z : TangentSpace J w}
    (hz : z ∈ motionVelocities J IP IQ T Ψ κ S w) :
    mfderiv J J (fun y : N ↦ g • y) w z ∈ motionVelocities J IP IQ T Ψ κ S (g • w) := by
  have hg : MDifferentiableAt J J (fun y : N ↦ g • y) w :=
    (ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) g).mdifferentiable (by simp) w
  obtain ⟨h1, h2, h3⟩ := hz
  refine ⟨?_, ?_, fun hu ↦ ?_⟩
  · refine (mfderiv_comp_apply w (hT.mdifferentiable (by simp) (g • w)) hg z).symm.trans ?_
    exact (mfderiv_apply_congr_map (I := J) (I' := 𝓘(ℝ, ℝ)) (funext fun y ↦ hTG g y) w z).trans h1
  · refine (mfderiv_comp_apply w (hΨ.mdifferentiable (by simp) (g • w)) hg z).symm.trans ?_
    exact (mfderiv_apply_congr_map (I := J) (I' := IP) (funext fun y ↦ hΨG g y) w z).trans h2
  · refine (mfderiv_comp_apply w (hκ.mdifferentiable (by simp) (g • w)) hg z).symm.trans ?_
    refine (mfderiv_apply_congr_map (I := J) (I' := IQ) (g := (fun q : Q ↦ g • q) ∘ κ)
      (funext fun y ↦ hκG g y) w z).trans ?_
    refine (mfderiv_comp_apply w ((ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞)
      g).mdifferentiable (by simp) _) (hκ.mdifferentiable (by simp) w) z).trans ?_
    have h4 : w ∈ S := by simpa using hSG g⁻¹ _ hu
    refine (congrArg _ (h3 h4)).trans ?_
    exact map_zero _

include I in
/-- **The equivariant field of admissible velocities**: the average over `G` of a field of
admissible velocities. -/
theorem HasLocalMotions.exists_equivariant_velocityField (h : HasLocalMotions J T Ψ κ S)
    (hT : ContMDiff J 𝓘(ℝ, ℝ) ∞ T) (hΨ : ContMDiff J IP ∞ Ψ) (hκ : ContMDiff J IQ ∞ κ)
    (hTG : ∀ (g : G) u, T (g • u) = T u) (hΨG : ∀ (g : G) u, Ψ (g • u) = Ψ u)
    (hκG : ∀ (g : G) u, κ (g • u) = g • κ u) (hSG : ∀ (g : G) u, u ∈ S → g • u ∈ S) :
    ∃ Z : (u : N) → TangentSpace J u,
      ContMDiff J J.tangent ∞ (fun u ↦ (⟨u, Z u⟩ : TangentBundle J N)) ∧
      (∀ u, Z u ∈ motionVelocities J IP IQ T Ψ κ S u) ∧
        ∀ (g : G) u, mfderiv J J (fun y : N ↦ g • y) u (Z u) = Z (g • u) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨X, hX, hXm⟩ := h.exists_velocityField (hT.mdifferentiable (by simp))
    (hΨ.mdifferentiable (by simp)) (hκ.mdifferentiable (by simp))
  have hsm (g : G) : ContMDiff J J ∞ (fun y : N ↦ g • y) :=
    ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) g
  refine ⟨averageVectorField J (haarProb G) X, contMDiff_averageVectorField (J := I) hX,
    fun u ↦ ?_, mfderiv_smul_averageVectorField (J := I) _ X⟩
  have hconv : Convex ℝ (motionVelocities J IP IQ T Ψ κ S u : Set EN) := convex_motionVelocities u
  have hmem (g : G) : averageVectorFieldIntegrand J X u g ∈
      (motionVelocities J IP IQ T Ψ κ S u : Set EN) :=
    mem_motionVelocities_congr (EN := EN) (inv_smul_smul g u)
      (mfderiv_smul_mem_motionVelocities (I := I) hT hΨ hκ hTG hΨG hκG hSG g⁻¹ (g • u)
        (hXm (g • u)))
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
  exact Convex.integral_mem (E := EN) (μ := haarProb G) hconv (isClosed_motionVelocities u)
    (ae_of_all _ hmem)
    (h3.integrable_of_hasCompactSupport (.of_compactSpace _))

include I in
/-- **Equivariant flows along the fibres of an invariant map.** Let the time `T` and the map `Ψ` be
invariant, let the sets of points with a given value of `Ψ` and times in a compact interval be
compact, and let `N` have local motions. Then there is an equivariant flow that increases the time
with speed one and preserves `Ψ`. On the union `S` of fibres of `Ψ` it preserves the equivariant
map `κ`. -/
theorem HasLocalMotions.exists_equivariant_flow (h : HasLocalMotions J T Ψ κ S)
    [IsManifold IP 1 P] [IsManifold IQ 1 Q]
    (hT : ContMDiff J 𝓘(ℝ, ℝ) ∞ T) (hΨ : ContMDiff J IP ∞ Ψ) (hκ : ContMDiff J IQ ∞ κ)
    (hTG : ∀ (g : G) u, T (g • u) = T u) (hΨG : ∀ (g : G) u, Ψ (g • u) = Ψ u)
    (hκG : ∀ (g : G) u, κ (g • u) = g • κ u) (hS : ∀ u u', Ψ u = Ψ u' → u ∈ S → u' ∈ S)
    (hK : ∀ (c : P) (a b : ℝ), IsCompact (Ψ ⁻¹' {c} ∩ T ⁻¹' Icc a b)) :
    ∃ Θ : ℝ × N → N, ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ Θ ∧ (∀ u, Θ (0, u) = u) ∧
      (∀ r u, Θ (-r, Θ (r, u)) = u) ∧ (∀ r (g : G) u, Θ (r, g • u) = g • Θ (r, u)) ∧
      (∀ r u, T (Θ (r, u)) = T u + r) ∧ (∀ r u, Ψ (Θ (r, u)) = Ψ u) ∧
      ∀ r, ∀ u ∈ S, κ (Θ (r, u)) = κ u := by
  obtain ⟨Z, hZ, hZm, hZG⟩ := h.exists_equivariant_velocityField (I := I) hT hΨ hκ hTG hΨG hκG
    fun g u hu ↦ hS u _ (hΨG g u).symm hu
  have hZ1 := hZ.of_le (m := 1) (by simp)
  let D : N → Set ℝ := fun u ↦ {t | (t, u) ∈ flowDomain Z}
  have hDm (u : N) : D u = maximalIntegralCurveInterval Z u := ext fun t ↦ mem_flowDomain
  have hDo (u : N) : IsOpen (D u) := hDm u ▸ isOpen_maximalIntegralCurveInterval
  have hDc (u : N) : IsPreconnected (D u) := hDm u ▸ isPreconnected_maximalIntegralCurveInterval
  have hD0 (u : N) : (0 : ℝ) ∈ D u := mem_flowDomain_zero hZ1 u
  have hγ (u : N) : IsMIntegralCurveOn (fun t ↦ flowOf Z t u) Z (D u) :=
    isMIntegralCurveOn_flowOf hZ1 u
  have hΨγ (u : N) (t : ℝ) (ht : t ∈ D u) : Ψ (flowOf Z t u) = Ψ u :=
    ((hγ u).apply_eq_of_mfderiv_apply_eq_zero (hDo u) (hDc u)
      (fun t _ ↦ hΨ.mdifferentiable (by simp) _) (fun t _ ↦ (hZm _).2.1) (hD0 u) ht).trans
      (congrArg Ψ (flowOf_zero Z u))
  have hκγ (u : N) (hu : u ∈ S) (t : ℝ) (ht : t ∈ D u) : κ (flowOf Z t u) = κ u :=
    ((hγ u).apply_eq_of_mfderiv_apply_eq_zero (hDo u) (hDc u)
      (fun t _ ↦ hκ.mdifferentiable (by simp) _)
      (fun t ht ↦ (hZm _).2.2 (hS u _ (hΨγ u t ht).symm hu)) (hD0 u) ht).trans
      (congrArg κ (flowOf_zero Z u))
  have hTγ (u : N) (t : ℝ) (ht : t ∈ D u) : T (flowOf Z t u) = T u + t := by
    have hder : ∀ t ∈ D u, HasDerivAt (fun t ↦ T (flowOf Z t u) - t) 0 t := fun t ht ↦ by
      have h1 := TauCeti.Manifold.hasDerivAt_comp_curve
        (hT.mdifferentiable (by simp) (flowOf Z t u)) ((hγ u t ht).hasMFDerivAt
          ((hDo u).mem_nhds ht))
      have h2 := h1.sub (hasDerivAt_id t)
      have h3 : mvfderiv J T (flowOf Z t u) (Z (flowOf Z t u)) = 1 := (hZm _).1
      rw [h3, sub_self] at h2
      exact h2
    have h4 := (hDo u).is_const_of_deriv_eq_zero (hDc u)
      (fun t ht ↦ (hder t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hder t ht).deriv) ht (hD0 u)
    simp only [flowOf_zero, sub_zero] at h4
    linarith
  -- The curves stay in compact sets, so the flow is complete.
  have huniv (u : N) : D u = univ := by
    rw [hDm]
    refine maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow (fun hb ↦ ?_)
      fun hb ↦ ?_
    · obtain ⟨b, hb⟩ := Real.exists_isLUB ⟨0, hDm u ▸ hD0 u⟩ hb
      obtain ⟨a, ha, hb0, hab⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hb
      obtain ⟨t, ht, ht'⟩ := ((eventually_notMem_nhdsLT_maximalIntegralCurve hZ1 hb
        (hK (Ψ u) (T u) (T u + b))).and (Ioo_mem_nhdsLT hb0)).exists
      have htD : t ∈ D u := hDm u ▸ hab ⟨ha.trans ht'.1, ht'.2⟩
      refine ht ⟨(congrArg Ψ (flowOf_apply Z t u)).symm.trans (hΨγ u t htD), ?_⟩
      have h1 := hTγ u t htD
      rw [flowOf_apply] at h1
      rw [mem_preimage, h1]
      exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    · obtain ⟨a, ha⟩ := Real.exists_isGLB ⟨0, hDm u ▸ hD0 u⟩ hb
      obtain ⟨b, hb, ha0, hab⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB ha
      obtain ⟨t, ht, ht'⟩ := ((eventually_notMem_nhdsGT_maximalIntegralCurve hZ1 ha
        (hK (Ψ u) (T u + a) (T u))).and (Ioo_mem_nhdsGT ha0)).exists
      have htD : t ∈ D u := hDm u ▸ hab ⟨ht'.1, ht'.2.trans hb⟩
      refine ht ⟨(congrArg Ψ (flowOf_apply Z t u)).symm.trans (hΨγ u t htD), ?_⟩
      have h1 := hTγ u t htD
      rw [flowOf_apply] at h1
      rw [mem_preimage, h1]
      exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have hcomplete : IsCompleteVectorField Z :=
    isCompleteVectorField_iff_maximalIntegralCurveInterval.2 fun u ↦ hDm u ▸ huniv u
  have hall (t : ℝ) (u : N) : t ∈ D u := huniv u ▸ mem_univ t
  refine ⟨fun p ↦ flowOf Z p.1 p.2, ?_, flowOf_zero Z, fun r u ↦ ?_, fun r g u ↦ ?_,
    fun r u ↦ hTγ u r (hall r u), fun r u ↦ hΨγ u r (hall r u),
    fun r u hu ↦ hκγ u hu r (hall r u)⟩
  · have h1 := contMDiffOn_flowOf (n := ⊤) (by simp) hZ
    rw [hcomplete.flowDomain_eq_univ, contMDiffOn_univ] at h1
    exact h1
  · exact flowOf_neg_flowOf hZ1 (hall r u)
  · exact (MDifferentiable.apply_flowOf ((ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞)
      g).mdifferentiable (by simp)) hZ1 (hZG g) (hall r u)).symm

end Field

end TopComb
