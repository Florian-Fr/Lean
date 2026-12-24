module

public import TopComb.KTheory.EquivariantThom.IndexExistence
public import TopComb.KTheory.StructuredIndex.AntilinearIdempotents

/-!
# Conjugate-linear symmetries of a quantization

Let `P` be a quantized space. A **conjugate symmetry** of `P` (`TopComb.Quantization.ConjSymmetry`)
is a homeomorphism `τ` of `P` which preserves the measure and conjugates the kernels, such that
`τ²` multiplies the functions of degree `n` with `(-1)ⁿ`. The example is the restriction of a
quaternionic structure of a hermitian space to the unit sphere.

Let `J` be a conjugate-linear operator on a space `V` with `J² = ε`, `ε = ±1`. The conjugate-linear
operator `φ ↦ (s ↦ J φ(τ⁻¹ s))` on the functions on `P` with values in `V` commutes with the
projection onto the functions of degree `n`. It defines a conjugate-linear operator
`TopComb.Quantization.ConjSymmetry.polyConj` on the functions of degree `n`, whose square is
`(-1)ⁿ ε`.

If the idempotent of a bundle `E` over `X × S` commutes with `J`, then `polyConj` commutes with the
idempotent operators `TopComb.EquivariantThom.polyIdem` which define the index bundles of `E`
(`TopComb.EquivariantThom.polyConj_polyIdem`). In this way the index bundles of a bundle
with a real structure have a real structure for even `n` and a quaternionic structure for odd `n`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace TopComb.Quantization

variable (P : Type) {S : Type} [TopologicalSpace P] [MeasureSpace P] [TopologicalSpace S]
  [Quantization P S]

/-- A **conjugate symmetry** of a quantized space: a homeomorphism `τ` which preserves the measure
and conjugates the kernels, such that `τ²` acts on the functions of degree `n` by `(-1)ⁿ`. -/
structure ConjSymmetry where
  /-- The homeomorphism. -/
  toHomeomorph : P ≃ₜ P
  measurePreserving : MeasurePreserving toHomeomorph
  kernel_conj : ∀ (n : ℕ) (s t : P),
    kernel n (toHomeomorph s) (toHomeomorph t) = conj (kernel n s t)
  mon_square : ∀ (n : ℕ) (k : Idx P n) (s : P),
    mon n k (toHomeomorph.symm (toHomeomorph.symm s)) = (-1) ^ n * mon n k s

namespace ConjSymmetry

variable {P} (τ : ConjSymmetry P)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The conjugate-linear operator `φ ↦ (s ↦ J φ(h s))` on the functions on `P`. -/
def functionConj [CompactProbabilitySpace P] (h : P ≃ₜ P) (J : V →L⋆[ℂ] V) :
    C(P, V) →L⋆[ℂ] C(P, V) :=
  LinearMap.mkContinuous
    { toFun φ := ⟨fun s ↦ J (φ (h s)), J.continuous.comp (φ.continuous.comp h.continuous)⟩
      map_add' φ ψ := ContinuousMap.ext fun s ↦ J.map_add _ _
      map_smul' c φ := ContinuousMap.ext fun s ↦ J.map_smulₛₗ _ _ } ‖J‖ fun φ ↦
    (ContinuousMap.norm_le _ (by positivity)).2 fun s ↦
      (J.le_opNorm _).trans (by gcongr; exact φ.norm_coe_le_norm _)

theorem functionConj_apply [CompactProbabilitySpace P] (h : P ≃ₜ P) (J : V →L⋆[ℂ] V) (φ : C(P, V))
    (s : P) : functionConj h J φ s = J (φ (h s)) := rfl

variable [CompactProbabilitySpace P] (J : V →L⋆[ℂ] V)

variable [CompleteSpace V]

/-- The conjugate-linear operator on the functions commutes with the projection onto the functions
of degree `n`. -/
theorem functionConj_projection (n : ℕ) (φ : C(P, V)) :
    functionConj τ.toHomeomorph.symm J (evalPoly P V n (coeffPoly P V n φ)) =
      evalPoly P V n (coeffPoly P V n (functionConj τ.toHomeomorph.symm J φ)) := by
  let _ : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  let J' : V →L[ℝ] V := ⟨⟨⟨J, J.map_add⟩, fun c x ↦ by simpa using J.map_smulₛₗ (c : ℂ) x⟩,
    J.continuous⟩
  ext1 s
  refine Eq.trans (congrArg J (evalPoly_coeffPoly_apply n φ _)) (Eq.trans ?_
    (evalPoly_coeffPoly_apply n (functionConj τ.toHomeomorph.symm J φ) s).symm)
  have h1 := ContinuousLinearMap.integral_comp_comm J' (μ := volume)
    (φ := fun t ↦ kernel n (τ.toHomeomorph.symm s) t • φ t)
    (integrable_of_continuous ((continuous_kernel_right n _).smul φ.continuous))
  refine h1.symm.trans (Eq.trans ?_ (τ.measurePreserving.integral_comp
    τ.toHomeomorph.measurableEmbedding _))
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have h2 := τ.kernel_conj n (τ.toHomeomorph.symm s) t
  rw [Homeomorph.apply_symm_apply] at h2
  change J (kernel n (τ.toHomeomorph.symm s) t • φ t) = kernel n s (τ.toHomeomorph t) •
    J (φ (τ.toHomeomorph.symm (τ.toHomeomorph t)))
  rw [J.map_smulₛₗ, Homeomorph.symm_apply_apply, h2]

/-- The conjugate-linear operator on the functions of degree `n` with coefficients in `V`. -/
def polyConj (n : ℕ) : (Idx P n → V) →L⋆[ℂ] (Idx P n → V) :=
  (coeffPoly P V n).comp ((functionConj τ.toHomeomorph.symm J).comp (evalPoly P V n))

theorem coeffPoly_evalPoly (n : ℕ) (h : Idx P n → V) :
    coeffPoly P V n (evalPoly P V n h) = h := DFunLike.congr_fun (coeffPoly_comp_evalPoly n) h

theorem evalPoly_polyConj (n : ℕ) (h : Idx P n → V) :
    evalPoly P V n (polyConj τ J n h) =
      functionConj τ.toHomeomorph.symm J (evalPoly P V n h) := by
  change evalPoly P V n (coeffPoly P V n (functionConj τ.toHomeomorph.symm J (evalPoly P V n h))) =
    _
  rw [← functionConj_projection, coeffPoly_evalPoly]

/-- **The square of the conjugate-linear operator** on the functions of degree `n` is `(-1)ⁿ ε` if
`J² = ε`. -/
theorem polyConj_polyConj {ε : ℂ} (hJ : ∀ v, J (J v) = ε • v) (n : ℕ) (h : Idx P n → V) :
    polyConj τ J n (polyConj τ J n h) = ((-1) ^ n * ε) • h := by
  have h1 : functionConj τ.toHomeomorph.symm J (functionConj τ.toHomeomorph.symm J
      (evalPoly P V n h)) = ((-1) ^ n * ε) • evalPoly P V n h := by
    ext1 s
    change J (J (evalPoly P V n h _)) = ((-1) ^ n * ε) • evalPoly P V n h s
    rw [hJ, evalPoly_apply, evalPoly_apply, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [τ.mon_square, smul_smul, smul_smul]
    congr 1
    ring
  refine Eq.trans (congrArg (fun φ ↦ coeffPoly P V n (functionConj τ.toHomeomorph.symm J φ))
    (evalPoly_polyConj τ J n h)) ?_
  rw [h1, map_smul, coeffPoly_evalPoly]

end ConjSymmetry

end TopComb.Quantization

namespace TopComb.EquivariantThom

open BurnsideRing ContinuousBundle Quantization ConjSymmetry

variable {P S : Type} [TopologicalSpace P] [MeasureSpace P] [TopologicalSpace S]
  [Quantization P S] [CompactProbabilitySpace P] (τ : ConjSymmetry P)

variable {G : Type*} [Group G] [MulAction G P] [MulAction G S] [Invariant G P]

/-- The conjugate-linear operator on the functions of degree `n` commutes with the action of the
elements of the group which commute with the symmetry. -/
theorem polyConj_polyAction {V : FDRep ℂ G} {J : CoordSpace V.V →L⋆[ℂ] CoordSpace V.V} (g : G)
    (hg : ∀ s, τ.toHomeomorph (g • s) = g • τ.toHomeomorph s)
    (hJ : ∀ v, J (coordAction V g v) = coordAction V g (J v)) (n : ℕ)
    (h : Idx P n → CoordSpace V.V) :
    polyConj τ J n (polyAction P V n g h) = polyAction P V n g (polyConj τ J n h) := by
  have h1 (h : Idx P n → CoordSpace V.V) : evalPoly P (CoordSpace V.V) n (polyAction P V n g h) =
      functionAction P V g (evalPoly P (CoordSpace V.V) n h) := by
    rw [← ContinuousLinearMap.comp_apply, ← functionAction_comp_evalPoly V n g,
      ContinuousLinearMap.comp_apply]
  have h2 (φ : C(P, CoordSpace V.V)) : polyAction P V n g (coeffPoly P (CoordSpace V.V) n φ) =
      coeffPoly P (CoordSpace V.V) n (functionAction P V g φ) := by
    rw [← ContinuousLinearMap.comp_apply, polyAction_comp_coeffPoly V n g,
      ContinuousLinearMap.comp_apply]
  change coeffPoly P (CoordSpace V.V) n (functionConj τ.toHomeomorph.symm J
    (evalPoly P (CoordSpace V.V) n _)) = polyAction P V n g (coeffPoly P (CoordSpace V.V) n _)
  have e (s : P) : g⁻¹ • τ.toHomeomorph.symm s = τ.toHomeomorph.symm (g⁻¹ • s) := by
    apply τ.toHomeomorph.injective
    have h3 := hg (g⁻¹ • τ.toHomeomorph.symm s)
    rw [smul_inv_smul, Homeomorph.apply_symm_apply] at h3
    rw [Homeomorph.apply_symm_apply, eq_inv_smul_iff]
    exact h3.symm
  rw [h1, h2]
  change coeffPoly P (CoordSpace V.V) n _ = coeffPoly P (CoordSpace V.V) n (functionAction P V g
    (functionConj τ.toHomeomorph.symm J (evalPoly P (CoordSpace V.V) n h)))
  generalize evalPoly P (CoordSpace V.V) n h = ψ
  congr 1
  ext1 s
  change J (coordAction V g (ψ (g⁻¹ • τ.toHomeomorph.symm s))) =
    coordAction V g (J (ψ (τ.toHomeomorph.symm (g⁻¹ • s))))
  rw [hJ, e]

variable {X : Type*} [TopologicalSpace X] [MulAction G X] [CompactSpace X]
  {E : ContinuousBundle G (X × S)} {n : ℕ} {δ : ℝ}

omit [MulAction G P] [Invariant G P] in
/-- **The idempotents of the index bundles commute with the conjugate-linear operator** on the
functions of degree `n`, if the idempotents of the bundle commute with `J`. -/
theorem polyConj_polyIdem (hδ : ∀ x, ‖idemCommutator P E n x‖ ≤ δ)
    (hs : 100 * idemBound P E ^ 11 * δ ≤ 1)
    {J J' : CoordSpace E.ambient.V →L⋆[ℂ]
      CoordSpace E.ambient.V}
    (h : ∀ v, J (J' v) = v) (h' : ∀ v, J' (J v) = v) (x : X)
    (hE : ∀ s v, J (idemOp P E (x, s) v) = idemOp P E (x, τ.toHomeomorph s) (J v))
    (v : Idx P n → CoordSpace E.ambient.V) :
    polyConj τ J n (polyIdem P E n x v) = polyIdem P E n x (polyConj τ J n v) := by
  refine compressedIdem_antilinear (J := functionConj τ.toHomeomorph.symm J)
    (J' := functionConj τ.toHomeomorph J') (coeffPoly_comp_evalPoly n)
    (fun φ ↦ ?_) (fun φ ↦ ?_) (functionConj_projection τ J n) (fun φ ↦ ?_)
    (compression_defect_lt hδ hs x) v
  · ext1 s
    change J (J' (φ _)) = φ s
    rw [h, Homeomorph.apply_symm_apply]
  · ext1 s
    change J' (J (φ _)) = φ s
    rw [h', Homeomorph.symm_apply_apply]
  · ext1 s
    change J (idemOp P E (x, τ.toHomeomorph.symm s) _) = idemOp P E (x, s) (J _)
    rw [hE, Homeomorph.apply_symm_apply]

end TopComb.EquivariantThom
