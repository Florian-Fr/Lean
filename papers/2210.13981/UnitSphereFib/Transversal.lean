module

public import UnitSphereFib.Defs
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-!
# Fibers near a given fiber, and a transversal through a point

Let `S` be a unit `n`-sphere in `ℝ^d` with center `c` and subspace `W`, and `p ∈ S`. With
`u = p − c`, the tangent space of `S` at `p` is `T = W ∩ uᗮ` and the normal space is
`S.normalSpace p = Wᗮ ⊔ ℝ u = Tᗮ`, of dimension `d − n`.

* `UnitSphere.centerProj S`: the pair (center, orthogonal projection onto the subspace), the
  parameters in which a fibration is continuous.
* `UnitSphere.exists_transversal`: every unit sphere (of any dimension) whose parameters are close
  to those of `S` meets the affine normal plane `p + S.normalSpace p` near `p` in exactly one
  point, and this point depends continuously on the parameters. The proof applies the implicit
  function theorem to an equation `transversalEq` whose partial derivative in the point is the
  identity.
* `IsFibration.exists_thickening_subset`: in a fibration of an open set, the fibers through all
  points of a thickening of a fiber `F p` lie in `E` and have parameters in a given neighborhood
  of those of `F p`.
* `UnitSphere.isCompact_carrier`, `UnitSphere.dist_le_two`: a unit sphere is compact, of diameter
  at most `2`.
-/

noncomputable section

open Set Filter Metric
open scoped Topology RealInnerProductSpace

namespace UnitSphereFib

variable {d n : ℕ}

/-- Parameter space of unit spheres: a center and an operator (the orthogonal projection onto the
subspace). -/
abbrev SphereParams (d : ℕ) := Euc d × (Euc d →L[ℝ] Euc d)

namespace UnitSphere

/-- The center of `S` and the orthogonal projection onto its subspace. -/
def centerProj (S : UnitSphere d n) : SphereParams d :=
  (S.center, S.plane.starProjection)

/-- The normal space of the unit sphere `S` at the point `p`: the orthogonal complement of the
subspace of `S` plus the line through `p − c`. -/
def normalSpace (S : UnitSphere d n) (p : Euc d) : Submodule ℝ (Euc d) :=
  S.planeᗮ ⊔ ℝ ∙ (p - S.center)

theorem isClosed_carrier (S : UnitSphere d n) : IsClosed S.carrier := by
  have h1 : IsClosed {x : Euc d | x - S.center ∈ S.plane} :=
    S.plane.isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)
  have h2 : IsClosed {x : Euc d | ‖x - S.center‖ = 1} :=
    isClosed_eq (continuous_id.sub continuous_const).norm continuous_const
  exact h1.inter h2

theorem carrier_subset_sphere (S : UnitSphere d n) : S.carrier ⊆ sphere S.center 1 :=
  fun x hx => by rw [mem_sphere, dist_eq_norm]; exact hx.2

theorem isCompact_carrier (S : UnitSphere d n) : IsCompact S.carrier :=
  isCompact_of_isClosed_isBounded S.isClosed_carrier
    (isBounded_sphere.subset S.carrier_subset_sphere)

/-- Two points of a unit sphere are at distance at most `2`. -/
theorem dist_le_two (S : UnitSphere d n) {x y : Euc d} (hx : x ∈ S.carrier)
    (hy : y ∈ S.carrier) : dist x y ≤ 2 := by
  have := dist_triangle_right x y S.center
  rw [S.carrier_subset_sphere hx, S.carrier_subset_sphere hy] at this
  linarith

end UnitSphere

/-! ### The normal space -/

section NormalSpace

variable {W : Submodule ℝ (Euc d)} {u : Euc d}

/-- `v` lies in `Wᗮ ⊔ ℝ u` iff its component in the tangent space `W ∩ uᗮ` vanishes. -/
theorem starProjection_sub_inner_smul_eq_zero_iff (hu : u ∈ W) (hu1 : ‖u‖ = 1) {v : Euc d} :
    W.starProjection v - ⟪u, v⟫ • u = 0 ↔ v ∈ Wᗮ ⊔ ℝ ∙ u := by
  constructor
  · intro h
    have hv : v = (v - W.starProjection v) + ⟪u, v⟫ • u := by
      rw [sub_eq_zero.1 h]; abel
    rw [hv]
    exact Submodule.add_mem_sup (W.sub_starProjection_mem_orthogonal v)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb
    have hPa : W.starProjection a = 0 := (Submodule.starProjection_apply_eq_zero_iff W).2 ha
    have hPu : W.starProjection u = u := Submodule.starProjection_eq_self_iff.2 hu
    have hua : ⟪u, a⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hu ha
    simp [map_add, map_smul, hPa, hPu, inner_add_right, inner_smul_right, hua,
      hu1]

/-- The space `Wᗮ ⊔ ℝ u`, for `u ∈ W` nonzero and `dim W = n + 1`, has dimension `d − n`. -/
theorem finrank_orthogonal_sup_span (hW : Module.finrank ℝ W = n + 1) (hu : u ∈ W)
    (hu0 : u ≠ 0) : Module.finrank ℝ ↥(Wᗮ ⊔ ℝ ∙ u) + n = d := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq Wᗮ (ℝ ∙ u)
  have h2 : Wᗮ ⊓ ℝ ∙ u = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxW, hxu⟩ := Submodule.mem_inf.1 hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hxu
    have h0 : ⟪u, t • u⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hu hxW
    rw [inner_smul_right, real_inner_self_eq_norm_sq] at h0
    have : t = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd (by simpa using h) hu0
    simp [this]
  have h3 := W.finrank_add_finrank_orthogonal
  rw [h2, finrank_bot, finrank_span_singleton hu0] at h1
  rw [finrank_euclideanSpace_fin, hW] at h3
  omega

end NormalSpace

/-! ### The transversal equation -/

/-- The equation whose zeros `y` near `p`, for parameters `x = (c', Q)` near those of a unit
sphere through `p`, are the points of the sphere `(c', Q)` on the affine normal plane at `p`. Its
three summands lie in `Wᗮ`, `ℝ u` and `W ∩ uᗮ`. -/
def transversalEq (W : Submodule ℝ (Euc d)) (p u : Euc d) (q : SphereParams d × Euc d) :
    Euc d :=
  ((q.2 - q.1.1 - q.1.2 (q.2 - q.1.1)) - W.starProjection (q.2 - q.1.1 - q.1.2 (q.2 - q.1.1)))
    + (2⁻¹ * (‖q.2 - q.1.1‖ ^ 2 - 1)) • u
    + (W.starProjection (q.2 - p) - ⟪u, q.2 - p⟫ • u)

theorem contDiff_transversalEq (W : Submodule ℝ (Euc d)) (p u : Euc d) :
    ContDiff ℝ 1 (transversalEq W p u) := by
  have h1 : ContDiff ℝ 1 (fun q : SphereParams d × Euc d => q.2 - q.1.1) :=
    contDiff_snd.sub (contDiff_fst.comp contDiff_fst)
  have h2 : ContDiff ℝ 1 (fun q : SphereParams d × Euc d => q.1.2) :=
    contDiff_snd.comp contDiff_fst
  have h3 := h1.sub (h2.clm_apply h1)
  have hP := W.starProjection.contDiff (n := 1)
  have h4 : ContDiff ℝ 1 (fun q : SphereParams d × Euc d => q.2 - p) :=
    contDiff_snd.sub contDiff_const
  unfold transversalEq
  refine (h3.sub (hP.comp h3)).add ((((h1.norm_sq ℝ).sub contDiff_const).const_smul
    (2⁻¹ : ℝ)).smul contDiff_const) |>.add
    ((hP.comp h4).sub ((contDiff_const.inner ℝ h4).smul contDiff_const))

/-- At the parameters `(c, P)` of a sphere, the derivative of the transversal equation in the
point is the identity. -/
theorem hasFDerivAt_transversalEq_right (W : Submodule ℝ (Euc d)) (c p : Euc d) :
    HasFDerivAt (fun y => transversalEq W p (p - c) ((c, W.starProjection), y))
      (ContinuousLinearMap.id ℝ (Euc d)) p := by
  set P := W.starProjection
  have hv : HasFDerivAt (fun y : Euc d => y - c) (ContinuousLinearMap.id ℝ (Euc d)) p :=
    (hasFDerivAt_id p).sub_const c
  have hA := (hv.sub (P.hasFDerivAt.comp p hv))
  have hB := HasFDerivAt.smul_const
    (HasFDerivAt.const_mul (hv.norm_sq.sub_const 1) (2⁻¹ : ℝ)) (p - c)
  have hC : HasFDerivAt (fun y : Euc d => y - p) (ContinuousLinearMap.id ℝ (Euc d)) p :=
    (hasFDerivAt_id p).sub_const p
  have hD := ((P.hasFDerivAt.comp p hC).sub
    (((innerSL ℝ (p - c)).hasFDerivAt.comp p hC).smul_const (p - c)))
  have := ((hA.sub (P.hasFDerivAt.comp p hA)).add hB).add hD
  refine (this.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  · ext1 w
    have hPP : P (P w) = P w :=
      (Submodule.starProjection_eq_self_iff).2 (W.starProjection_apply_mem w)
    simp [P, hPP]
  · simp [transversalEq, P, inner_sub_left]

/-- The zeros of the transversal equation: for `u ∈ W` a unit vector and a submodule `W'` whose
projection is at distance `< 1` from that of `W`, `transversalEq W p u ((c', P_{W'}), y) = 0` iff
`y` lies on the unit sphere with center `c'` and subspace `W'` and `y − p ∈ Wᗮ ⊔ ℝ u`. -/
theorem transversalEq_eq_zero_iff {W W' : Submodule ℝ (Euc d)} {p u c' y : Euc d} (hu : u ∈ W)
    (hu1 : ‖u‖ = 1) (hWW' : ‖W'.starProjection - W.starProjection‖ < 1) :
    transversalEq W p u ((c', W'.starProjection), y) = 0 ↔
      (y - c' ∈ W' ∧ ‖y - c'‖ = 1) ∧ y - p ∈ Wᗮ ⊔ ℝ ∙ u := by
  set P := W.starProjection
  set Q := W'.starProjection
  set a := y - c' - Q (y - c')
  set β : ℝ := 2⁻¹ * (‖y - c'‖ ^ 2 - 1)
  set b := y - p
  have hPu : P u = u := Submodule.starProjection_eq_self_iff.2 hu
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu1]; norm_num
  have hPP : ∀ v, P (P v) = P v := fun v =>
    (Submodule.starProjection_eq_self_iff).2 (W.starProjection_apply_mem v)
  have hQQ : ∀ v, Q (Q v) = Q v := fun v =>
    (Submodule.starProjection_eq_self_iff).2 (W'.starProjection_apply_mem v)
  have hT : ⟪u, P b - ⟪u, b⟫ • u⟫ = 0 := by
    have : ⟪u, P b⟫ = ⟪u, b⟫ := by
      have := Submodule.inner_starProjection_left_eq_right W u b
      rw [Submodule.starProjection_eq_self_iff.2 hu] at this
      exact this.symm
    rw [inner_sub_right, inner_smul_right, huu, mul_one, this, sub_self]
  have heq : transversalEq W p u ((c', Q), y) = (a - P a) + β • u + (P b - ⟪u, b⟫ • u) := rfl
  rw [heq]
  constructor
  · intro h
    -- apply `P`: the first summand is killed
    have h1 : β • u + (P b - ⟪u, b⟫ • u) = 0 := by
      have := congrArg P h
      simpa [map_add, map_sub, map_smul, hPP, hPu, map_zero] using this
    have h2 : a - P a = 0 := by
      rw [add_assoc, h1, add_zero] at h
      exact h
    -- inner product with `u`
    have hβ : β = 0 := by
      have := congrArg (fun v => ⟪u, v⟫) h1
      simp only [inner_add_right, inner_smul_right, huu, hT, inner_zero_right] at this
      linarith
    have h3 : P b - ⟪u, b⟫ • u = 0 := by simpa [hβ] using h1
    -- `a ∈ W ∩ W'ᗮ` and `‖P − Q‖ < 1` force `a = 0`
    have ha : a = 0 := by
      have hPa : P a = a := (sub_eq_zero.1 h2).symm
      have hQa : Q a = 0 := by
        change Q (y - c' - Q (y - c')) = 0
        rw [map_sub Q (y - c'), hQQ, sub_self]
      have hle : ‖a‖ ≤ ‖Q - P‖ * ‖a‖ := by
        have : (Q - P) a = -a := by
          change Q a - P a = -a
          rw [hQa, hPa, zero_sub]
        calc ‖a‖ = ‖(Q - P) a‖ := by rw [this, norm_neg]
          _ ≤ ‖Q - P‖ * ‖a‖ := (Q - P).le_opNorm a
      by_contra hne
      have hpos : 0 < ‖a‖ := norm_pos_iff.2 hne
      nlinarith
    refine ⟨⟨?_, ?_⟩, (starProjection_sub_inner_smul_eq_zero_iff hu hu1).1 h3⟩
    · have : y - c' = Q (y - c') := sub_eq_zero.1 ha
      rw [this]
      exact W'.starProjection_apply_mem _
    · have : ‖y - c'‖ ^ 2 = 1 := by simp only [β] at hβ; linarith
      have h0 : 0 ≤ ‖y - c'‖ := norm_nonneg _
      nlinarith
  · rintro ⟨⟨hy, hy1⟩, hn⟩
    have ha : a = 0 := by
      simp only [a, Q, (Submodule.starProjection_eq_self_iff).2 hy, sub_self]
    have hβ : β = 0 := by simp [β, hy1]
    rw [ha, hβ, (starProjection_sub_inner_smul_eq_zero_iff hu hu1).2 hn]
    simp

/-! ### The transversal -/

namespace UnitSphere

/-- **Transversal at a point.** Let `p` be a point of the unit sphere `S`. There are an open
neighborhood `V` of the parameters of `S`, a radius `r > 0` and a map `ψ`, continuous on `V`
with `ψ (S.centerProj) = p`, such that every unit sphere `S'` with parameters in `V` meets the
affine normal plane `p + S.normalSpace p` inside `ball p r` exactly in the point
`ψ (S'.centerProj)`. -/
theorem exists_transversal (S : UnitSphere d n) {p : Euc d} (hp : p ∈ S.carrier) :
    ∃ V : Set (SphereParams d), IsOpen V ∧ S.centerProj ∈ V ∧
    ∃ r > 0, ∃ ψ : SphereParams d → Euc d, ψ S.centerProj = p ∧ ContinuousOn ψ V ∧
      ∀ {m : ℕ} (S' : UnitSphere d m), S'.centerProj ∈ V →
        (ψ S'.centerProj ∈ S'.carrier ∧ ψ S'.centerProj - p ∈ S.normalSpace p ∧
          ψ S'.centerProj ∈ ball p r) ∧
        ∀ y ∈ S'.carrier, y - p ∈ S.normalSpace p → y ∈ ball p r → y = ψ S'.centerProj := by
  set W := S.plane
  set c := S.center
  set u := p - c
  set x₀ : SphereParams d := (c, W.starProjection)
  have hu : u ∈ W := hp.1
  have hu1 : ‖u‖ = 1 := hp.2
  set f := transversalEq W p u
  have hf0 : f (x₀, p) = 0 := by
    simp only [f, x₀]
    rw [transversalEq_eq_zero_iff hu hu1 (by simp)]
    refine ⟨⟨hu, hu1⟩, ?_⟩
    rw [sub_self]
    exact Submodule.zero_mem _
  have cdf : ContDiffAt ℝ 1 f (x₀, p) := (contDiff_transversalEq W p u).contDiffAt
  have hderiv : fderiv ℝ f (x₀, p) ∘L ContinuousLinearMap.inr ℝ (SphereParams d) (Euc d) =
      ContinuousLinearMap.id ℝ (Euc d) := by
    have h1 : HasFDerivAt (fun y => f (x₀, y))
        (fderiv ℝ f (x₀, p) ∘L ContinuousLinearMap.inr ℝ (SphereParams d) (Euc d)) p :=
      (cdf.differentiableAt one_ne_zero).hasFDerivAt.comp p (hasFDerivAt_prodMk_right x₀ p)
    exact h1.unique (hasFDerivAt_transversalEq_right W c p)
  have if₂ : (fderiv ℝ f (x₀, p) ∘L
      ContinuousLinearMap.inr ℝ (SphereParams d) (Euc d)).IsInvertible := by
    rw [hderiv]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  set ψ := cdf.implicitFunction one_ne_zero if₂
  have hψ0 : ψ x₀ = p := cdf.implicitFunction_apply_self one_ne_zero if₂
  have hev1 : ∀ᶠ x in 𝓝 x₀, f (x, ψ x) = 0 := by
    simpa [hf0] using cdf.eventually_apply_implicitFunction one_ne_zero if₂
  have hev2 := cdf.eventually_apply_eq_iff_implicitFunction one_ne_zero if₂
  rw [hf0] at hev2
  have hev3 : ∀ᶠ x in 𝓝 x₀, ContinuousAt ψ x :=
    ((cdf.contDiffAt_implicitFunction one_ne_zero if₂).eventually (by simp)).mono
      fun x hx => hx.continuousAt
  obtain ⟨U, hU, B, hB, hUB⟩ := mem_nhds_prod_iff.1 hev2
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB
  have hev4 : ∀ᶠ x in 𝓝 x₀, ψ x ∈ ball p r := by
    have : ContinuousAt ψ x₀ := hev3.self_of_nhds
    exact this.preimage_mem_nhds (hψ0 ▸ ball_mem_nhds p hr)
  have hev5 : ∀ᶠ x in 𝓝 x₀, ‖x.2 - W.starProjection‖ < 1 := by
    have hc : Continuous fun x : SphereParams d => ‖x.2 - W.starProjection‖ :=
      (continuous_snd.sub continuous_const).norm
    exact hc.continuousAt.eventually_lt continuousAt_const (by simp [x₀])
  obtain ⟨V, hV, hVo, hx₀V⟩ := _root_.eventually_nhds_iff.1
    ((((hev1.and hev3).and hev4).and hev5).and hU)
  refine ⟨V, hVo, hx₀V, r, hr, ψ, hψ0, fun x hx => (hV x hx).1.1.1.2.continuousWithinAt, ?_⟩
  intro m S' hS'
  obtain ⟨⟨⟨⟨h1, -⟩, h4⟩, h5⟩, hxU⟩ := hV _ hS'
  have hzero : ∀ y, f (S'.centerProj, y) = 0 ↔
      (y ∈ S'.carrier ∧ y - p ∈ S.normalSpace p) := fun y =>
    transversalEq_eq_zero_iff hu hu1 h5
  refine ⟨?_, fun y hy hyn hyr => ?_⟩
  · obtain ⟨h1a, h1b⟩ := (hzero _).1 h1
    exact ⟨h1a, h1b, h4⟩
  · have hfy : f (S'.centerProj, y) = 0 := (hzero y).2 ⟨hy, hyn⟩
    exact ((hUB (mk_mem_prod hxU (hrB hyr))).1 hfy).symm

end UnitSphere

/-! ### Fibers near a fiber -/

namespace IsFibration

variable {E : Set (Euc d)} {F : Euc d → UnitSphere d n}

theorem continuousOn_centerProj (hF : IsFibration E n F) :
    ContinuousOn (fun x => (F x).centerProj) E :=
  hF.continuousOn_center.prodMk hF.continuousOn_proj

/-- **Uniform closeness of nearby fibers.** In a fibration of an open set `E`, for a fiber `F p`
and an open set `V` containing its parameters, the fibers through all points of some thickening
of `F p` lie in `E` and have parameters in `V`. -/
theorem exists_thickening_subset (hE : IsOpen E) (hF : IsFibration E n F) {p : Euc d}
    (hp : p ∈ E) {V : Set (SphereParams d)} (hV : IsOpen V) (hpV : (F p).centerProj ∈ V) :
    ∃ δ > 0, thickening δ (F p).carrier ⊆ E ∩ (fun x => (F x).centerProj) ⁻¹' V := by
  have hU : IsOpen (E ∩ (fun x => (F x).centerProj) ⁻¹' V) :=
    hF.continuousOn_centerProj.isOpen_inter_preimage hE hV
  have hCU : (F p).carrier ⊆ E ∩ (fun x => (F x).centerProj) ⁻¹' V := fun y hy => by
    refine ⟨hF.subset p hp hy, ?_⟩
    simp only [mem_preimage, hF.eq_of_mem p hp y hy]
    exact hpV
  exact (F p).isCompact_carrier.exists_thickening_subset_open hU hCU

end IsFibration

end UnitSphereFib
