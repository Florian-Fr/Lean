module

public import TopComb.EquivariantDiagonal.ManifoldClasses
public import TopComb.EquivariantDiagonal.ManifoldDiscs
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The restriction of the equivariant diagonal class to a fixed point

Let `M` be a topological manifold of dimension `n + 1`, and let `f₀, …, f_{n+1}` be an equivariant
cocycle modulo two of the pair `(M × M, (M × M) ∖ Δ)`, for the exchange of the factors. If the
restriction of the class of `f_{n+1}` to the pair `(M, M ∖ x)` under `y ↦ (x, y)` is not zero, then
the value of `f₀` at the point `(x, x)` is one
(`TopComb.EquivariantDiagonal.IsEquivCocycle.apply_diagonal_eq_one`). In other words, the
restriction of the equivariant class to the fixed point `(x, x)` is the class `t^{n+1}`.

For the proof, a coordinate neighborhood of `x` contains the points `x + v` and `x - v` for `v` in a
ball around the origin of a Euclidean space `W`, and `v ↦ (x + v, x - v)` is an equivariant map of
the pair `(W, W ∖ 0)` with the antipodal action. As a map of pairs it is homotopic to
`v ↦ (x, x - v)`, and the claim follows from `TopComb.EquivariantDiagonal.exists_disc`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set TauCeti TopComb TopComb.InvolutionDegree
open Module AlgebraicTopology Metric Topology

namespace TopComb.EquivariantDiagonal

set_option backward.isDefEq.respectTransparency false

local notation "kk" => ModuleCat.of (ZMod 2) (ZMod 2)

/-- The local homology modulo two of a manifold at a point has two elements. -/
theorem kronecker_eq_one {M E : Type} [TopologicalSpace M] [T1Space M] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ} (hE : finrank ℝ E = n)
    (x : M) {a : RelCoh ({x}ᶜ : Set M) n} (ha : a ≠ 0) {ζ : RelHom ({x}ᶜ : Set M) n}
    (hζ : ζ ≠ 0) : (pr ({x}ᶜ : Set M)).singularKronecker (ZMod 2) n a ζ = (1 : ZMod 2) := by
  let e := localHomologySingletonLinearEquiv kk hE (LinearEquiv.refl _ _) x
  let k := (pr ({x}ᶜ : Set M)).singularCohomologyDualEquiv (k := ZMod 2) n
  have h := TopologicalPach.modTwo_linear_eval_one e hζ (k a) (k.map_ne_zero_iff.2 ha)
  simpa only [k, TopPair.singularCohomologyDualEquiv_apply] using h

section Chart

variable {M E : Type} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ChartedSpace E M]

open OpenPartialHomeomorph in
/-- A family of vectors in a ball of radius `r`, parametrized by the whole space. -/
def smallVec (r : ℝ) : C(E, E) :=
  ⟨fun v => r • univUnitBall v, (continuousOn_univ.1 univUnitBall.continuousOn).const_smul r⟩

open OpenPartialHomeomorph in
theorem smallVec_neg (r : ℝ) (v : E) : smallVec r (-v) = -smallVec r v := by
  change r • univUnitBall (-v) = -(r • univUnitBall v)
  rw [univUnitBall_apply, univUnitBall_apply, norm_neg, smul_neg, smul_neg]

theorem smallVec_zero (r : ℝ) : smallVec r (0 : E) = 0 := by
  change r • OpenPartialHomeomorph.univUnitBall (0 : E) = 0
  rw [OpenPartialHomeomorph.univUnitBall_apply_zero, smul_zero]

open OpenPartialHomeomorph in
theorem norm_smallVec_lt {r : ℝ} (hr : 0 < r) (v : E) : ‖smallVec r v‖ < r := by
  have h : ‖univUnitBall v‖ < 1 := mem_ball_zero_iff.1 (univUnitBall.map_source (mem_univ v))
  change ‖r • univUnitBall v‖ < r
  rw [norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_lt_of_lt_one_right hr h

open OpenPartialHomeomorph in
theorem isOpenEmbedding_smallVec {r : ℝ} (hr : 0 < r) :
    IsOpenEmbedding (smallVec (E := E) r) :=
  (Homeomorph.smulOfNeZero r hr.ne').isOpenEmbedding.comp (univUnitBall.isOpenEmbedding rfl)

theorem smallVec_ne_zero {r : ℝ} (hr : 0 < r) {v : E} (hv : v ≠ 0) : smallVec r v ≠ 0 :=
  fun h => hv ((isOpenEmbedding_smallVec hr).injective (h.trans (smallVec_zero r).symm))

/-- **Symmetric pairs of points near `x`.** There is an equivariant map `h` from a Euclidean space
`W` with the antipodal action to the square of a manifold `M`, with `h 0 = (x, x)`, that maps
`W ∖ 0` to the complement of the diagonal, and that is homotopic, as a map of pairs, to a map
`v ↦ (x, j v)` for an open embedding `j` with `j 0 = x`. -/
theorem exists_symmetric_chart {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : W ≃L[ℝ] E) (x : M) :
    ∃ (h : C(W, M × M)) (j : C(W, M)), h 0 = (x, x) ∧ (∀ v, h (negMap W v) = swapMap M (h v)) ∧
      IsOpenEmbedding j ∧ j 0 = x ∧
      ∃ F : ((slice x).comp j).Homotopy h,
        ∀ (τ : unitInterval) (v : W), v ∈ punct W → F (τ, v) ∈ offDiag M := by
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  let c := e x
  obtain ⟨r, hr, hrN⟩ : ∃ r > 0, ball c r ⊆ e.target :=
    nhds_basis_ball.mem_iff.1 (e.open_target.mem_nhds (e.map_source hx))
  let a : C(W, E) := (smallVec r).comp ⟨L, L.continuous⟩
  have ha0 : a 0 = 0 := by
    change smallVec r (L 0) = 0
    rw [map_zero, smallVec_zero]
  have haneg : ∀ v, a (-v) = -a v := fun v => by
    change smallVec r (L (-v)) = _
    rw [map_neg, smallVec_neg]
    rfl
  have hane : ∀ v, v ≠ 0 → a v ≠ 0 := fun v hv =>
    smallVec_ne_zero hr fun h => hv (L.injective (h.trans (map_zero L).symm))
  have hanorm : ∀ v, ‖a v‖ < r := fun v => norm_smallVec_lt hr _
  have hb : ∀ (s : ℝ) v, |s| ≤ 1 → c + s • a v ∈ e.target := fun s v hs => hrN (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans_lt (hanorm v))
  let g : C(unitInterval × W, M) :=
    ⟨fun p => e.symm (c + (p.1 : ℝ) • a p.2), e.continuousOn_symm.comp_continuous (by fun_prop)
      fun p => hb _ _ (by rw [abs_of_nonneg p.1.2.1]; exact p.1.2.2)⟩
  let j : C(W, M) := ⟨fun v => e.symm (c + (-1 : ℝ) • a v),
    e.continuousOn_symm.comp_continuous (by fun_prop) fun v => hb _ _ (by simp)⟩
  let h : C(W, M × M) := ⟨fun v => (g (1, v), j v), by fun_prop⟩
  have hc : e.symm c = x := e.left_inv hx
  have hg0 : ∀ v, g (0, v) = x := fun v => by
    change e.symm (c + (0 : ℝ) • a v) = x
    rw [zero_smul, add_zero, hc]
  have hg1 : ∀ v, g (1, v) = e.symm (c + a v) := fun v => by
    change e.symm (c + (1 : ℝ) • a v) = _
    rw [one_smul]
  have hjv : ∀ v, j v = e.symm (c + -a v) := fun v => by
    change e.symm (c + (-1 : ℝ) • a v) = _
    rw [neg_one_smul]
  refine ⟨h, j, ?_, fun v => ?_, ?_, ?_, ⟨⟨fun p => (g (p.1, p.2), j p.2),
      (g.continuous.comp (continuous_fst.prodMk continuous_snd)).prodMk
        (j.continuous.comp continuous_snd)⟩,
    fun v => ?_, fun v => rfl⟩, fun τ v hv h1 => ?_⟩
  · refine Prod.ext ((hg1 0).trans ?_) ((hjv 0).trans ?_)
    · rw [ha0, add_zero, hc]
    · rw [ha0, neg_zero, add_zero, hc]
  · refine Prod.ext ?_ ?_
    · change g (1, -v) = j v
      rw [hg1, hjv, haneg]
    · change j (-v) = g (1, v)
      rw [hg1, hjv, haneg, neg_neg]
  · have h2 : IsOpenEmbedding (e.target.domRestrict e.symm) := e.symm.isOpenEmbedding_restrict
    have h3 : IsOpenEmbedding fun v => c + -a v :=
      ((Homeomorph.neg E).trans (Homeomorph.addLeft c)).isOpenEmbedding.comp
        ((isOpenEmbedding_smallVec hr).comp L.toHomeomorph.isOpenEmbedding)
    have h4 : IsOpenEmbedding (codRestrict (fun v => c + -a v) e.target fun v => by
        simpa using hb (-1) v (by simp)) :=
      ⟨h3.isEmbedding.codRestrict _ _, by
        rw [range_codRestrict]
        exact h3.isOpen_range.preimage continuous_subtype_val⟩
    have h5 := h2.comp h4
    refine (congrArg IsOpenEmbedding (funext fun v => ?_)).mp h5
    exact (hjv v).symm
  · rw [hjv, ha0, neg_zero, add_zero, hc]
  · exact Prod.ext (hg0 v) rfl
  · have h2 : (c + (τ : ℝ) • a v) = c + (-1 : ℝ) • a v :=
      e.symm.injOn (hb _ _ (by rw [abs_of_nonneg τ.2.1]; exact τ.2.2)) (hb _ _ (by simp)) h1
    have h3 : ((τ : ℝ) + 1) • a v = 0 := by
      rw [add_smul, one_smul, add_left_cancel h2, neg_one_smul, neg_add_cancel]
    have h4 : (0 : ℝ) < τ + 1 := by linarith [τ.2.1]
    exact hane v hv ((smul_eq_zero.1 h3).resolve_left h4.ne')

end Chart

/-- **The restriction to a fixed point.** -/
theorem IsEquivCocycle.apply_diagonal_eq_one {M E : Type} [TopologicalSpace M] [T1Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}
    (hE : finrank ℝ E = n + 1) {f : ∀ q, Cochain (M × M) q}
    (hf : IsEquivCocycle (swapMap M) (offDiag M) (n + 1) f) (x : M)
    (hx : ¬ Cob {x}ᶜ (EquivariantDiagonal.pull (slice x) (f (n + 1)))) : f 0 (pt (x, x)) = 1 := by
  let W := EuclideanSpace ℝ (Fin (n + 1))
  let L : W ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin.trans hE.symm)
  obtain ⟨h, j, h0, hs, hj, hj0, F, hF⟩ := exists_symmetric_chart L x
  obtain ⟨z, hz1, hz2, hz3⟩ := exists_disc (W := W) finrank_euclideanSpace_fin
  have hh : MapsTo h (punct W) (offDiag M) := fun v hv => F.apply_one v ▸ hF 1 v hv
  have hv := hz3 _ (hf.pull hh hs)
  have h1 : EquivariantDiagonal.pull h (f 0) (pt 0) = f 0 (pt (x, x)) := by
    rw [EquivariantDiagonal.pull, push_pt, h0]
  rw [← h1, hv]
  obtain ⟨ζ, hζ1, hζ2⟩ := exists_relativeClass hz1
  have hφ : Van (offDiag M) (f (n + 1)) ∧ cobd (n + 1) (f (n + 1)) = 0 :=
    ⟨hf.van _ le_rfl, hf.top⟩
  have hsl := pull_cocycle (mapsTo_slice x) hφ
  have hjm : MapsTo j (punct W) ({x}ᶜ : Set M) := fun v hv h =>
    hv (hj.injective (h.trans hj0.symm))
  have hsj : MapsTo ((slice x).comp j) (punct W) (offDiag M) := fun v hv =>
    mapsTo_slice x (hjm hv)
  have h2 := cls_pull_eq F hF (f (n + 1)) hφ (pull_cocycle hsj hφ) (pull_cocycle hh hφ)
  rw [← hζ1 _ (pull_cocycle hh hφ), ← h2, cls_congr (pull_pull j (slice x) _).symm
    (pull_cocycle hsj hφ) (pull_cocycle hjm hsl), ← map_cls j hjm _ hsl (pull_cocycle hjm hsl)]
  have h3 := congrArg (fun u => u.hom ζ) (TopPair.singularKronecker_naturality (R := kk) (M := kk)
    (prMap j hjm) (ZMod 2) (n + 1) (cls {x}ᶜ _ hsl))
  refine h3.trans (kronecker_eq_one hE x (fun h4 => hx ((cls_eq_zero_iff hsl).1 h4)) ?_)
  -- the class of the disc is not zero, and the embedding induces an isomorphism
  have hpre : j ⁻¹' {x} = {0} := by
    ext v
    exact ⟨fun h => hj.injective (h.trans hj0.symm), fun h => (congrArg j h).trans hj0⟩
  have h5 := isIso_localHomologyMap kk j hj hpre isClosed_singleton
    (singleton_subset_iff.2 ⟨0, hj0⟩) (n + 1)
  rw [localHomologyMap_def] at h5
  have h6 := ((ConcreteCategory.isIso_iff_bijective _).1 h5).1
  intro h7
  obtain ⟨w, hw, hw'⟩ := hζ2 (h6 (h7.trans (map_zero _).symm))
  exact hz2 w hw hw'

end TopComb.EquivariantDiagonal
