module

public import TopComb.ChernCharacter.IndexFormula

/-!
# Spinor bundles of normal bundles

Let `C` be a closed smooth manifold and `P` an open subset with a stable framing such that
`H¹(C, P; ℤ/2) = 0` and `H²(C, P; ℤ/2) = 0`. For a suitable embedding of `C` in a Euclidean space
the normal bundle is trivial over `P`, of rank `8q`, and has a real Clifford bundle of rank `16^q`.

* `TopComb.exists_continuous_leftInverse`: continuous left inverses of a family of injective linear
  maps;
* `TopComb.exists_isSmoothEmbedding_prod`: the embedding `x ↦ (θ x, 0)`;
* `TopComb.exists_normal_spinorBundle`: **the spinor bundle of the normal bundle**.
-/

@[expose] public section

noncomputable section

open Topology Module Set Function TauCeti Manifold TopologicalSpace
open TopComb.FramedManifolds TopComb.ProjectionBundle TopComb.AlexanderSpanier

open scoped ContDiff RealInnerProductSpace

namespace TopComb

/-- A continuous family of injective linear maps between Euclidean spaces has a continuous family of
left inverses. -/
theorem exists_continuous_leftInverse {X U W : Type} [TopologicalSpace X] [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (A : C(X, U →L[ℝ] W)) (hA : ∀ x, Injective (A x)) :
    ∃ B : C(X, W →L[ℝ] U), ∀ x u, B x (A x u) = u := by
  let ad := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := U) (F := W)
  have hu (x : X) : IsUnit (ad (A x) ∘L A x) := by
    have h : Injective (ad (A x) ∘L A x) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw ↦ hA x ?_
      have h₁ : ⟪A x w, A x w⟫ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_left]
        exact (congrArg (⟪·, w⟫) hw).trans (inner_zero_left _)
      rw [map_zero]
      exact inner_self_eq_zero.1 h₁
    exact ContinuousLinearMap.isUnit_iff_bijective.2
      ⟨h, LinearMap.surjective_of_injective (f := (ad (A x) ∘L A x).toLinearMap) h⟩
  have h₁ : Continuous fun x ↦ ad (A x) := ad.continuous.comp A.continuous
  have h₂ : Continuous fun x ↦ Ring.inverse (ad (A x) ∘L A x) := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    obtain ⟨B, hB⟩ := hu x
    have h₃ := NormedRing.inverse_continuousAt B
    rw [hB] at h₃
    exact ContinuousAt.comp (f := fun x ↦ ad (A x) ∘L A x) h₃
      (h₁.clm_comp A.continuous).continuousAt
  exact ⟨⟨fun x ↦ Ring.inverse (ad (A x) ∘L A x) ∘L ad (A x), h₂.clm_comp h₁⟩, fun x u ↦
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu x)) u⟩

section Embedding

variable {F C V E : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace C] [ChartedSpace F C] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℝ, F) ∞ C]

/-- The inclusion of the first factor. -/
def inlIsometry (V E : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : V →ₗᵢ[ℝ] WithLp 2 (V × E) where
  toFun v := .toLp 2 (v, 0)
  map_add' v w := by rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
  map_smul' a v := by rw [RingHom.id_apply, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero]
  norm_map' v := by
    change ‖WithLp.toLp 2 (v, (0 : E))‖ = ‖v‖
    rw [WithLp.prod_norm_eq_of_L2]
    simp

omit [FiniteDimensional ℝ F] in
/-- **The embedding `x ↦ (θ x, 0)`**, with its differential. -/
theorem exists_isSmoothEmbedding_prod {θ : C(C, V)}
    (hθ : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ θ) :
    ∃ θ' : C(C, WithLp 2 (V × E)), IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, WithLp 2 (V × E)) ∞ θ' ∧
      ∀ x v, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, WithLp 2 (V × E)) θ' x v =
        inlIsometry V E (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) θ x v) := by
  let j := inlIsometry V E
  have h₀ := hθ.contMDiff
  have h₁ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, WithLp 2 (V × E)) ∞ (j ∘ θ) :=
    j.toContinuousLinearMap.contMDiff.comp h₀
  have h₂ (x : C) : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, WithLp 2 (V × E)) (j ∘ θ) x =
      j.toContinuousLinearMap.comp (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) θ x) :=
    ((j.toContinuousLinearMap.hasMFDerivAt (x := θ x)).comp x
      ((h₀ x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  refine ⟨⟨j ∘ θ, h₁.continuous⟩, ⟨h₁.isImmersion_of_injective_mfderiv (by simp) fun x ↦ ?_,
    j.isometry.isEmbedding.comp hθ.isEmbedding⟩, fun x v ↦ DFunLike.congr_fun (h₂ x) v⟩
  change Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, WithLp 2 (V × E)) (j ∘ θ) x)
  rw [h₂]
  exact j.injective.comp (hθ.isImmersion.mfderiv_injective (by simp) x)

end Embedding

section Spinors

variable {F C : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace C] [T2Space C] [CompactSpace C] [ChartedSpace F C]
  [IsManifold 𝓘(ℝ, F) ∞ C]

/-- **The spinor bundle of the normal bundle.** Let `C` be a closed smooth manifold of dimension `d`
and `P` an open subset with a stable framing and with `H¹(C, P; ℤ/2) = 0`, `H²(C, P; ℤ/2) = 0`.
There is an embedding of `C` in a Euclidean space of dimension `8q + d`, `q > 0`, such that the
normal bundle has a real Clifford bundle of rank `16^q`. -/
theorem exists_normal_spinorBundle {P : Opens C} {F' W' : Type} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    [FiniteDimensional ℝ W']
    (hP : haveI : IsManifold 𝓘(ℝ, F) 1 P := .of_le (n := ∞) (by simp); HasFraming 𝓘(ℝ, F) P F' W')
    (h₁ : Subsingleton (PairH (ZMod 2) C (P : Set C) 1))
    (h₂ : Subsingleton (PairH (ZMod 2) C (P : Set C) 2)) :
    haveI : IsManifold 𝓘(ℝ, F) 1 C := .of_le (n := ∞) (by simp)
    ∃ (q : ℕ) (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : FiniteDimensional ℝ V) (θ : C(C, V)) (T : ProjectionBundle C V)
      (R : RealTangentModel 𝓘(ℝ, F) T) (M : ℕ) (S : CliffordBundle ℝ T.compl (Fin M)),
      0 < q ∧ finrank ℝ V = 8 * q + finrank ℝ F ∧ IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ θ ∧
        (∀ x v, R.map ⟨x, v⟩ = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) θ x v) ∧ S.HasRank (16 ^ q) := by
  have : IsManifold 𝓘(ℝ, F) 1 C := .of_le (n := ∞) (by simp)
  obtain ⟨n₀, hn₀⟩ := exists_isSmoothEmbedding_of_le (F := F) (C := C)
  let d := finrank ℝ F
  obtain ⟨θ₀, hθ₀⟩ := hn₀ (d + n₀) (by omega)
  obtain ⟨T₀, R₀, hR₀⟩ := exists_realTangentModel 𝓘(ℝ, F) hθ₀.contMDiff
    (hθ₀.isImmersion.mfderiv_injective (by simp))
  obtain ⟨j₀, hj₀⟩ := R₀.exists_fiberMap hP
  -- the numbers `j ≥ j₀` and `q` with `d + n₀ + j = 8 q`
  let q := d + n₀ + j₀ + 1
  let j := 8 * q - (d + n₀)
  have hj : d + n₀ + j = 8 * q := by omega
  obtain ⟨φ⟩ := hj₀ j (by omega)
  let V₀ := EuclideanSpace ℝ (Fin (d + n₀))
  let E := EuclideanSpace ℝ (Fin (d + j))
  let V := WithLp 2 (V₀ × E)
  have hV : finrank ℝ V = 8 * q + d := by
    rw [(WithLp.linearEquiv 2 ℝ (V₀ × E)).finrank_eq, finrank_prod, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
    omega
  obtain ⟨θ, hθ, hθ'⟩ := exists_isSmoothEmbedding_prod (E := E) hθ₀
  obtain ⟨T, R, hR⟩ := exists_realTangentModel 𝓘(ℝ, F) hθ.contMDiff
    (hθ.isImmersion.mfderiv_injective (by simp))
  obtain ⟨B, hB⟩ := exists_continuous_leftInverse φ.op fun x ↦ (injective_iff_map_eq_zero _).2
    fun v hv ↦ φ.inj x v (by rw [fiber_trivial]; exact Submodule.mem_top) hv
  let e : EuclideanSpace ℝ (Fin (8 * q)) ≃L[ℝ] V₀ × EuclideanSpace ℝ (Fin j) :=
    .ofFinrankEq (by
      rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin, hj])
  -- the trivialization `(v, s) ↦ (v - T v, φ⁻¹ (T v, s))`
  have hφ (x : (P : Set C)) (w : WithLp 2 (V₀ × EuclideanSpace ℝ (Fin j)))
      (hw : w ∈ (T₀.sum (trivial C (EuclideanSpace ℝ (Fin j)))).fiber x) : ∃ u, φ.op x u = w := by
    have h := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [hasRank_trivial x, finrank_euclideanSpace_fin]
      exact ((R₀.hasRank.sum hasRank_trivial x.1).trans (by
        rw [finrank_euclideanSpace_fin])).symm)).1 (φ.fiberMap_injective x)
    obtain ⟨u, hu⟩ := h ⟨w, hw⟩
    exact ⟨u, congrArg Subtype.val hu⟩
  let proj : EuclideanSpace ℝ (Fin (8 * q)) →L[ℝ] V₀ := (ContinuousLinearMap.fst ℝ _ _).comp
    e.toContinuousLinearMap
  let proj' : EuclideanSpace ℝ (Fin (8 * q)) →L[ℝ] EuclideanSpace ℝ (Fin j) :=
    (ContinuousLinearMap.snd ℝ _ _).comp e.toContinuousLinearMap
  let toW : V₀ × EuclideanSpace ℝ (Fin j) →L[ℝ] WithLp 2 (V₀ × EuclideanSpace ℝ (Fin j)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap
  let toV : V₀ × E →L[ℝ] V := (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap
  let op (x : (P : Set C)) : EuclideanSpace ℝ (Fin (8 * q)) →L[ℝ] V :=
    toV.comp ((proj - (T₀.pr x).comp proj).prod
      ((B x).comp (toW.comp (((T₀.pr x).comp proj).prod proj'))))
  have hop : Continuous op := continuous_clm_apply.2 fun u ↦ by
    have h₁ : Continuous fun x : (P : Set C) ↦ T₀.pr x (proj u) :=
      (T₀.pr.continuous.comp continuous_subtype_val).clm_apply continuous_const
    exact toV.continuous.comp ((continuous_const.sub h₁).prodMk
      (B.continuous.clm_apply (toW.continuous.comp (h₁.prodMk continuous_const))))
  let Ψ : FiberMap (.id (P : Set C)) (trivial (P : Set C) (EuclideanSpace ℝ (Fin (8 * q))))
      (T.compl.pullback (incl (P : Set C))) :=
    { op := ⟨op, hop⟩
      mem := fun x u _ ↦ by
        refine T.mem_fiber_compl.2 ?_
        obtain ⟨v, hv⟩ := (R.mem_fiber x.1 _).1 (T.pr_mem x.1 (op x u))
        have h₁ : ⟪T.pr x.1 (op x u), T.pr x.1 (op x u)⟫ = 0 := by
          rw [T.symm, T.idem, ← hv, hR, hθ', ← hR₀]
          have h₂ := T₀.mem_fiber.1 ((R₀.mem_fiber x.1 _).2 ⟨v, rfl⟩)
          change ⟪proj u - T₀.pr x.1 (proj u), R₀.map ⟨x.1, v⟩⟫ + ⟪_, (0 : E)⟫ = 0
          rw [inner_zero_right, add_zero, inner_sub_left, T₀.symm, h₂, sub_self]
        exact inner_self_eq_zero.1 h₁
      inj := fun x u _ hu ↦ by
        have h₁ : proj u - T₀.pr x.1 (proj u) = 0 := congrArg WithLp.fst hu
        have h₂ : B x (toW (T₀.pr x.1 (proj u), proj' u)) = 0 := congrArg WithLp.snd hu
        obtain ⟨w, hw⟩ := hφ x (toW (T₀.pr x.1 (proj u), proj' u))
          ((T₀.mem_fiber_sum).2 ⟨T₀.pr_mem _ _, by
            rw [fiber_trivial]
            exact Submodule.mem_top⟩)
        rw [← hw, hB] at h₂
        rw [h₂, map_zero] at hw
        have h₃ : T₀.pr x.1 (proj u) = 0 := (congrArg WithLp.fst hw).symm
        have h₄ : proj' u = 0 := (congrArg WithLp.snd hw).symm
        rw [h₃, sub_zero] at h₁
        exact e.map_eq_zero_iff.1 (Prod.ext h₁ h₄) }
  have hξ : T.compl.HasRank (8 * q) := by
    have h := R.hasRank.compl
    rwa [hV, Nat.add_sub_cancel] at h
  obtain ⟨M, S, hS⟩ := exists_spinorBundle_of_subsingleton F hξ Ψ h₁ h₂
  exact ⟨q, V, inferInstance, inferInstance, inferInstance, θ, T, R, M, S, by omega, hV, hθ, hR, hS⟩

end Spinors

end TopComb
