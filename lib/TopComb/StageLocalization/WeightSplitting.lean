module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import TopComb.StageLocalization.SubspaceFamilies
public import TopComb.StageLocalization.WeightFrames

/-!
# The splitting of a circle vector bundle by weights

Let the circle act trivially on the compact Hausdorff space `A`, and let `ξ` be a real circle vector
bundle over `A` without nonzero fixed vectors, for example the normal bundle of a component of the
fixed set of a smooth circle action. Then `ξ` is the direct sum of complex vector bundles `ν_k`,
`k = 1, …, M`, on which `g ∈ S¹` acts as the multiplication by `gᵏ`. In particular `ξ` has a complex
structure such that all weights are positive.

* `TopComb.StageLocalization.exists_weight_splitting`.
-/

@[expose] public section

noncomputable section

open Set Function Manifold MulAction Bundle TauCeti Filter Topology

open scoped ContDiff Manifold InnerProductSpace

namespace TopComb.StageLocalization

section Bundles

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The projection to the coordinates of weight `k` is idempotent. -/
theorem diagonal_weightIndicator_idem (m : Fin n → ℕ) (k : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    diagonal (weightIndicator m k) (diagonal (weightIndicator m k) z) =
      diagonal (weightIndicator m k) z := by
  ext i
  rw [diagonal_apply, diagonal_apply, weightIndicator]
  split_ifs
  · rw [one_mul]
  · rw [zero_mul, zero_mul]

/-- The part of weight `k` of a complex vector bundle in `ℂⁿ` whose fibres are invariant under a
projection to the coordinates of weight `k`. -/
def weightPart (E : ComplexProjectionBundle X (EuclideanSpace ℂ (Fin n))) (m : Fin n → ℕ) (k : ℕ)
    (hE : ∀ x, ∀ z ∈ E.fiber x, diagonal (weightIndicator m k) z ∈ E.fiber x) :
    ComplexProjectionBundle X (EuclideanSpace ℂ (Fin n)) :=
  have hc (i : Fin n) : (starRingEnd ℂ) (weightIndicator m k i) = weightIndicator m k i := by
    rw [weightIndicator]
    split_ifs
    · exact map_one _
    · exact map_zero _
  have hcomm (x : X) (z : EuclideanSpace ℂ (Fin n)) : E.pr x (diagonal (weightIndicator m k) z) =
      diagonal (weightIndicator m k) (E.pr x z) := by
    refine ext_inner_right ℂ fun w ↦ ?_
    have h₁ : E.pr x (diagonal (weightIndicator m k) (E.pr x w)) =
        diagonal (weightIndicator m k) (E.pr x w) := E.mem_fiber.1 (hE x _ (E.pr_mem x w))
    have h₂ : E.pr x (diagonal (weightIndicator m k) (E.pr x z)) =
        diagonal (weightIndicator m k) (E.pr x z) := E.mem_fiber.1 (hE x _ (E.pr_mem x z))
    rw [E.symm, inner_diagonal_left hc, ← h₁, ← E.symm, ← inner_diagonal_left hc, ← E.symm, h₂]
  { pr := ⟨fun x ↦ (diagonal (weightIndicator m k)).comp (E.pr x),
      continuous_const.clm_comp E.pr.continuous⟩
    idem := fun x z ↦ by
      change diagonal _ (E.pr x (diagonal _ (E.pr x z))) = diagonal _ (E.pr x z)
      rw [hcomm, E.idem, diagonal_weightIndicator_idem]
    symm := fun x z w ↦ by
      change ⟪diagonal _ (E.pr x z), w⟫_ℂ = ⟪z, diagonal _ (E.pr x w)⟫_ℂ
      rw [inner_diagonal_left hc, E.symm, hcomm] }

/-- The vectors of the part of weight `k` are the vectors of the bundle whose coordinates of other
weights vanish. -/
theorem mem_fiber_weightPart {E : ComplexProjectionBundle X (EuclideanSpace ℂ (Fin n))}
    {m : Fin n → ℕ} {k : ℕ}
    {hE : ∀ x, ∀ z ∈ E.fiber x, diagonal (weightIndicator m k) z ∈ E.fiber x} {x : X}
    {z : EuclideanSpace ℂ (Fin n)} : z ∈ (weightPart E m k hE).fiber x ↔
      z ∈ E.fiber x ∧ diagonal (weightIndicator m k) z = z := by
  rw [ComplexProjectionBundle.mem_fiber]
  change diagonal _ (E.pr x z) = z ↔ _
  constructor
  · intro h
    have h₁ : z ∈ E.fiber x := h ▸ hE x _ (E.pr_mem x z)
    exact ⟨h₁, by conv_lhs => rw [← h, diagonal_weightIndicator_idem, h]⟩
  · rintro ⟨h₁, h₂⟩
    rw [E.mem_fiber.1 h₁, h₂]

end Bundles

variable {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  {I : ModelWithCorners ℝ EC HC} [ChartedSpace HC Circle]
  {EA : Type} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type} [TopologicalSpace HA]
  {IA : ModelWithCorners ℝ EA HA} {A : Type} [TopologicalSpace A] [ChartedSpace HA A]
  [MulAction Circle A] (ξ : SmoothGVectorBundle.{0, 0, 0} I IA Circle A)

/-- The images of the fibres under an equivariant map to `ℂⁿ` that is linear and injective on the
fibres form a complex vector bundle. -/
theorem exists_image_bundle (hA : ∀ (g : Circle) (x : A), g • x = x) {n : ℕ} {m : Fin n → ℕ}
    (T : C(ξ.Total, EuclideanSpace ℂ (Fin n))) (hm : ∀ i, m i ≠ 0) (hT : IsFiberLinear T)
    (hTg : ∀ (g : Circle) p, T (g • p) = weightAct m g (T p))
    (hT₀ : ∀ x (v : ξ.Fiber x), T ⟨x, v⟩ = 0 → v = 0) :
    ∃ E : ComplexProjectionBundle A (EuclideanSpace ℂ (Fin n)),
      (∀ x z, z ∈ E.fiber x ↔ ∃ v : ξ.Fiber x, T ⟨x, v⟩ = z) ∧
        ∀ k x, ∀ z ∈ E.fiber x, diagonal (weightIndicator m k) z ∈ E.fiber x := by
  let U (x : A) : Submodule ℝ (EuclideanSpace ℂ (Fin n)) := ((hT x).mk' _).range
  have hU (x : A) (g : Circle) : ∀ z ∈ U x, weightAct m g z ∈ U x := by
    rintro _ ⟨v, rfl⟩
    change weightAct m g (T ⟨x, v⟩) ∈ U x
    rw [← hTg, ξ.isGBundle.smul_mk]
    generalize ξ.isGBundle.fiberMap g x v = w
    revert w
    rw [hA]
    exact fun w ↦ ⟨w, rfl⟩
  obtain ⟨E, hE⟩ := exists_bundle_of_frames (fun x ↦ complexSubspace hm (U x) (hU x)) fun x₀ ↦ by
    let e := trivializationAt ξ.Model ξ.Fiber x₀
    have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    let b := toEuclidean (E := ξ.Model)
    let B (x : A) : EuclideanSpace ℝ (Fin (Module.finrank ℝ ξ.Model)) →L[ℝ]
        EuclideanSpace ℂ (Fin n) :=
      LinearMap.toContinuousLinearMap (((hT x).mk' _).comp
        ((e.symmL ℝ x).toLinearMap.comp b.symm.toLinearEquiv.toLinearMap))
    have hB (x : A) (hx : x ∈ e.baseSet) (w) : B x w = T ⟨x, e.symm x (b.symm w)⟩ :=
      congrArg (fun v ↦ T ⟨x, v⟩) (e.symmL_apply hx (b.symm w))
    refine ⟨_, B, continuousAt_clm_apply.2 fun w ↦ ?_, ?_⟩
    · have h₁ : ContinuousAt (fun x ↦ T (e.toOpenPartialHomeomorph.symm (x, b.symm w))) x₀ :=
        T.continuous.continuousAt.comp (ContinuousAt.comp (f := fun x ↦ (x, b.symm w))
          (e.toOpenPartialHomeomorph.continuousAt_symm (e.mem_target.2 hx₀))
            (continuousAt_id.prodMk continuousAt_const))
      refine h₁.congr ?_
      filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
      rw [hB x hx]
      exact congrArg T (e.mk_symm hx _).symm
    · filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
      have hl (w : ξ.Model) : e.symm x w = (e.linearEquivAt ℝ x hx).symm w := rfl
      refine ⟨(injective_iff_map_eq_zero _).2 fun w hw ↦ ?_, fun z ↦ ⟨?_, ?_⟩⟩
      · have h₂ := hT₀ x _ ((hB x hx w).symm.trans hw)
        rw [hl] at h₂
        exact b.symm.map_eq_zero_iff.1 ((e.linearEquivAt ℝ x hx).symm.map_eq_zero_iff.1 h₂)
      · rintro ⟨v, rfl⟩
        refine ⟨b (e.linearEquivAt ℝ x hx v), ?_⟩
        rw [hB x hx, b.symm_apply_apply, hl, LinearEquiv.symm_apply_apply]
        rfl
      · rintro ⟨w, rfl⟩
        exact ⟨_, rfl⟩
  refine ⟨E, fun x z ↦ by rw [hE]; rfl, fun k x z hz ↦ ?_⟩
  rw [hE] at hz ⊢
  exact weightIndicator_mem_multipliers (hU x) k z hz

/-- **The splitting by weights.** Let the circle act trivially on the compact Hausdorff space `A`,
and let `ξ` be a circle vector bundle over `A` without nonzero fixed vectors. There are finitely
many complex vector bundles `ν_j`, `j < M`, over `A` and maps `T_j : ξ → ν_j`, linear on the fibres,
with `T_j(g v) = g^{j + 1} T_j(v)`, such that `(T_j)_j : ξ → ⨁_j ν_j` is bijective. Some of the
`ν_j` can be zero. -/
theorem exists_weight_splitting [CompactSpace A] [T2Space A]
    (hA : ∀ (g : Circle) (x : A), g • x = x)
    (hξ : ∀ x (v : ξ.Fiber x), (∀ g : Circle, g • (⟨x, v⟩ : ξ.Total) = ⟨x, v⟩) → v = 0) :
    ∃ (n M : ℕ) (ν : Fin M → ComplexProjectionBundle A (EuclideanSpace ℂ (Fin n)))
      (T : Fin M → C(ξ.Total, EuclideanSpace ℂ (Fin n))),
      (∀ j, IsFiberLinear (T j)) ∧ (∀ j p, T j p ∈ (ν j).fiber p.proj) ∧
        (∀ j (g : Circle) p, T j (g • p) = ((g ^ (j + 1 : ℕ) : Circle) : ℂ) • T j p) ∧
          ∀ x (w : Fin M → EuclideanSpace ℂ (Fin n)), (∀ j, w j ∈ (ν j).fiber x) →
            ∃! v : ξ.Fiber x, ∀ j, T j ⟨x, v⟩ = w j := by
  obtain ⟨n, m, T, hm, hT, hTg, hT₀⟩ := exists_weight_frame ξ hA hξ
  obtain ⟨E, hE, hEk⟩ := exists_image_bundle ξ hA T hm hT hTg hT₀
  let M := Finset.univ.sup m
  have hM (i : Fin n) : ∃ j : Fin M, m i = j + 1 :=
    ⟨⟨m i - 1, by have := Finset.le_sup (f := m) (Finset.mem_univ i); have := hm i; omega⟩, by
      have := hm i
      change m i = m i - 1 + 1
      omega⟩
  -- a vector is the sum of its parts
  have hsum (z : EuclideanSpace ℂ (Fin n)) :
      ∑ j : Fin M, diagonal (weightIndicator m (j + 1)) z = z := by
    ext i
    obtain ⟨j, hj⟩ := hM i
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · rw [diagonal_apply, weightIndicator, ite_eq_left hj, one_mul]
    · intro l _ hl
      rw [diagonal_apply, weightIndicator, ite_eq_right fun h ↦ hl (Fin.ext (by omega)), zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  have hpart (j l : Fin M) (hjl : j ≠ l) (z : EuclideanSpace ℂ (Fin n)) :
      diagonal (weightIndicator m (j + 1)) (diagonal (weightIndicator m (l + 1)) z) = 0 := by
    ext i
    rw [diagonal_apply, diagonal_apply, weightIndicator, weightIndicator]
    split_ifs with h₁ h₂
    · exact absurd (Fin.ext (by omega)) hjl
    · rw [zero_mul, mul_zero]
      rfl
    · rw [zero_mul]
      rfl
    · rw [zero_mul]
      rfl
  refine ⟨n, M, fun j ↦ weightPart E m (j + 1) (hEk _), fun j ↦
    ⟨fun p ↦ diagonal (weightIndicator m (j + 1)) (T p),
      (diagonal (weightIndicator m (j + 1))).continuous.comp T.continuous⟩, fun j x ↦ ?_,
        fun j p ↦ ?_, fun j g p ↦ ?_, fun x w hw ↦ ?_⟩
  · exact ((diagonal (weightIndicator m (j + 1))).toLinearMap.restrictScalars ℝ ∘ₗ
      (hT x).mk' _).isLinear
  · have h := hEk (j + 1) _ _ ((hE p.proj (T p)).2 ⟨p.snd, rfl⟩)
    exact mem_fiber_weightPart.2 ⟨h, diagonal_weightIndicator_idem _ _ _⟩
  · ext i
    change weightIndicator m (j + 1) i * T (g • p) i =
      ((g ^ (j + 1 : ℕ) : Circle) : ℂ) * (weightIndicator m (j + 1) i * T p i)
    rw [hTg, weightAct, diagonal_apply, weightIndicator]
    split_ifs with h
    · rw [h, one_mul, one_mul]
    · rw [zero_mul, zero_mul, mul_zero]
  · have hw' (j) := mem_fiber_weightPart.1 (hw j)
    obtain ⟨v, hv⟩ := (hE x _).1 ((E.fiber x).sum_mem (t := Finset.univ) fun j _ ↦ (hw' j).1)
    refine ⟨v, fun j ↦ ?_, fun v' hv' ↦ ?_⟩
    · change diagonal _ (T ⟨x, v⟩) = w j
      rw [hv, map_sum, Finset.sum_eq_single j]
      · exact (hw' j).2
      · intro l _ hl
        rw [← (hw' l).2]
        exact hpart j l hl.symm _
      · exact fun h ↦ absurd (Finset.mem_univ j) h
    · have h₁ : T ⟨x, v'⟩ = T ⟨x, v⟩ := by
        rw [hv, ← hsum (T ⟨x, v'⟩)]
        exact Finset.sum_congr rfl fun j _ ↦ hv' j
      refine sub_eq_zero.1 (hT₀ x _ ?_)
      exact ((hT x).map_sub v' v).trans (sub_eq_zero.2 h₁)

end TopComb.StageLocalization
