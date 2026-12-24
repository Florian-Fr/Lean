module

public import TopComb.TransformationGroups.KnotManifoldCells
public import TopComb.Cech.DiskProduct

/-!
# Products with balls, and pairs of parallel vectors in one more dimension

Two steps for Theorem V.11.5 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 291.

* `TopComb.Cech.IsShift M m B A`: `Ȟʲ⁺ᵐ(X, A; M) ≅ Ȟʲ(Y, B; M)` for all `j`, and
  `Ȟʲ(X, A; M) = 0` for `j < m`.
* `TopComb.isShift_ball`: the product of a pair `(Y, Y')` with the ball `(D^m, S^{m-1})` is a
  shift of `(Y, Y')` by `m`.
* `TopComb.ParallelPairs.isShift_zeros`: let `P(w, V)` be the space of pairs of parallel vectors of
  `V` and `Q ⊆ P(w, V)` its part over the zeros of `w`. If `n - 1 > 0` is even, `(P(w, ℝⁿ), Q)` is a
  shift of `(P(w, ℝ), Q)` by `n - 1`, for all coefficients.
-/

@[expose] public section

noncomputable section

open Set Metric Topology Module TopComb.Cech

namespace TopComb

universe v

variable {R : Type v} [CommRing R]

namespace Cech

/-- **Shifts of pairs**: `Ȟʲ⁺ᵐ(X, A; M) ≅ Ȟʲ(Y, B; M)` for all `j`, and `Ȟʲ(X, A; M) = 0` for
`j < m`. -/
def IsShift (M : ModuleCat.{v} R) (m : ℕ) {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
    (B : Set Y) (A : Set X) : Prop :=
  (∀ j < m, Subsingleton (cohomology PUnit.{1} X A M j)) ∧
    ∀ j, Nonempty (cohomology PUnit.{1} Y B M j ≃ₗ[R] cohomology PUnit.{1} X A M (j + m))

variable {M : ModuleCat.{v} R} {m : ℕ} {Y X X' : Type} [TopologicalSpace Y] [TopologicalSpace X]
  [TopologicalSpace X'] {B : Set Y} {A : Set X} {A' : Set X'}

/-- Shifts along isomorphisms of the second pair. -/
theorem IsShift.congr (h : IsShift M m B A)
    (e : ∀ j, Nonempty (cohomology PUnit.{1} X A M j ≃ₗ[R] cohomology PUnit.{1} X' A' M j)) :
    IsShift M m B A' :=
  ⟨fun j hj => have := h.1 j hj; (e j).some.symm.toEquiv.subsingleton,
    fun j => ⟨(h.2 j).some.trans (e _).some⟩⟩

theorem IsShift.of_homeomorph (h : IsShift M m B A) (e : X ≃ₜ X') (he : e ⁻¹' A' = A) :
    IsShift M m B A' :=
  h.congr fun j => ⟨(cohomologyIsoOfHomeomorph .rel M j e he).toLinearEquiv.symm⟩

theorem IsShift.of_relHomeomorph [CompactSpace X] [T2Space X] [CompactSpace X'] [T2Space X']
    (h : IsShift M m B A) {q : X → X'} (hq : Continuous q) (hsurj : Function.Surjective q)
    (hAB : q ⁻¹' A' = A) (hinj : InjOn q Aᶜ) : IsShift M m B A' :=
  h.congr fun j => ⟨(LinearEquiv.ofBijective _
    (bijective_cohomologyMap_of_relHomeomorph M j hq hsurj hAB hinj)).symm⟩

/-- **The product with a segment** is a shift by one. -/
theorem IsShift.seg [CompactSpace X] [T2Space X] (h : IsShift M m B A) (hA : IsClosed A) :
    IsShift M (m + 1) B (segRel A) := by
  refine ⟨fun j hj => ?_, fun j => ⟨(h.2 j).some.trans (segSuspensionEquiv hA M (j + m))⟩⟩
  rcases j with _ | j
  · exact subsingleton_cohomology_seg_zero hA M
  · have := h.1 j (Nat.lt_of_succ_lt_succ hj)
    exact (segSuspensionEquiv hA M j).symm.toEquiv.subsingleton

end Cech

/-! ### Products with balls -/

open ParallelPairs in
/-- The pair `(D(V), S(V)) × (Y, Y')`; the sphere is the set of the `τ` with `√(1 - |τ|²) = 0`. -/
def ballRel (V : Type) [NormedAddCommGroup V] {Y : Type} (Y' : Set Y) :
    Set (closedBall (0 : V) 1 × Y) :=
  {τ : closedBall (0 : V) 1 | height τ = 0} ×ˢ univ ∪ univ ×ˢ Y'

/-- `ℝᵐ × ℝ ≅ ℝᵐ⁺¹`. -/
def prodEuclideanIsometry (m : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  have : FiniteDimensional ℝ (WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :=
    (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m) × ℝ)).symm.finiteDimensional
  (stdOrthonormalBasis ℝ _).repr.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by
    rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m) × ℝ)).finrank_eq, finrank_prod,
      finrank_euclideanSpace_fin, finrank_self])))

section Ball

open ParallelPairs

variable {V : Type} [NormedAddCommGroup V] {Y : Type} {Y' : Set Y}

theorem continuous_height : Continuous (height : closedBall (0 : V) 1 → ℝ) := by
  unfold height
  fun_prop

theorem isClosed_ballRel [TopologicalSpace Y] (hY : IsClosed Y') : IsClosed (ballRel V Y') :=
  ((isClosed_eq continuous_height continuous_const).prod isClosed_univ).union
    (isClosed_univ.prod hY)

theorem norm_segVec_sq (τ : closedBall (0 : V) 1) (t : ℝ) :
    ‖WithLp.toLp 2 ((τ : V), height τ * t)‖ ^ 2 = 1 - height τ ^ 2 * (1 - t ^ 2) := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(τ : V)‖ ^ 2 + ‖height τ * t‖ ^ 2 = _
  rw [norm_mul, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, height_sq]
  ring

/-- **The ball as a quotient of a cylinder**: `(τ, t) ↦ (τ, √(1 - |τ|²) t)`. -/
def segBall (x : closedBall (0 : V) 1 × Seg) : closedBall (0 : WithLp 2 (V × ℝ)) 1 :=
  ⟨WithLp.toLp 2 ((x.1 : V), height x.1 * x.2), mem_closedBall_zero_iff.2 (by
    refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
    rw [norm_segVec_sq]
    have h : (x.2 : ℝ) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_le.2 x.2.2)
    nlinarith [mul_nonneg (sq_nonneg (height x.1)) (sub_nonneg.2 h)])⟩

theorem continuous_segBall : Continuous (segBall (V := V)) := by
  refine Continuous.subtype_mk ((WithLp.prod_continuous_toLp 2 V ℝ).comp ?_) _
  have := continuous_height (V := V)
  fun_prop

theorem height_segBall_eq_zero_iff (x : closedBall (0 : V) 1 × Seg) :
    height (segBall x) = 0 ↔ height x.1 = 0 ∨ |(x.2 : ℝ)| = 1 := by
  have h : height (segBall x) ^ 2 = height x.1 ^ 2 * (1 - (x.2 : ℝ) ^ 2) := by
    rw [height_sq]
    change 1 - ‖WithLp.toLp 2 ((x.1 : V), height x.1 * x.2)‖ ^ 2 = _
    rw [norm_segVec_sq]
    ring
  rw [← pow_eq_zero_iff two_ne_zero, h, mul_eq_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero,
    eq_comm (a := (1 : ℝ)), ← sq_abs, pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero]

/-- The map `((τ, y), t) ↦ (segBall (τ, t), y)`. -/
def segBallProd (x : (closedBall (0 : V) 1 × Y) × Seg) :
    closedBall (0 : WithLp 2 (V × ℝ)) 1 × Y := (segBall (x.1.1, x.2), x.1.2)

theorem continuous_segBallProd [TopologicalSpace Y] : Continuous (segBallProd (V := V) (Y := Y)) :=
  (continuous_segBall.comp (by fun_prop)).prodMk (by fun_prop)

theorem segBallProd_preimage :
    segBallProd ⁻¹' ballRel (WithLp 2 (V × ℝ)) Y' = segRel (ballRel V Y') := by
  ext ⟨⟨τ, y⟩, t⟩
  have e : ((τ, y), t) ∈ segBallProd ⁻¹' ballRel (WithLp 2 (V × ℝ)) Y' ↔
      height (segBall (τ, t)) = 0 ∨ y ∈ Y' :=
    or_congr (and_iff_left trivial) (and_iff_right trivial)
  have e' : ((τ, y), t) ∈ segRel (ballRel V Y') ↔ |(t : ℝ)| = 1 ∨ height τ = 0 ∨ y ∈ Y' :=
    or_congr Iff.rfl (or_congr (and_iff_left trivial) (and_iff_right trivial))
  rw [e, e', height_segBall_eq_zero_iff, or_comm (a := height τ = 0), or_assoc]

theorem surjective_segBallProd : Function.Surjective (segBallProd (V := V) (Y := Y)) := by
  rintro ⟨⟨a, ha⟩, y⟩
  have hsq : ‖a.fst‖ ^ 2 + ‖a.snd‖ ^ 2 ≤ 1 := by
    rw [← WithLp.prod_norm_sq_eq_of_L2]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 ha)
  let τ : closedBall (0 : V) 1 := ⟨a.fst, mem_closedBall_zero_iff.2
    ((sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith [sq_nonneg ‖a.snd‖]))⟩
  have hs : |a.snd| ^ 2 ≤ height τ ^ 2 := by
    rw [height_sq, ← Real.norm_eq_abs]
    change _ ≤ 1 - ‖a.fst‖ ^ 2
    linarith
  have hs' : |a.snd| ≤ height τ := (sq_le_sq₀ (abs_nonneg _) (height_nonneg _)).1 hs
  let t : Seg := ⟨a.snd / height τ, abs_le.1 (by
    rw [abs_div, abs_of_nonneg (height_nonneg τ)]
    exact div_le_one_of_le₀ hs' (height_nonneg _))⟩
  refine ⟨((τ, y), t), Prod.ext (Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl ?_))) rfl⟩
  change height τ * (a.snd / height τ) = a.snd
  by_cases h : height τ = 0
  · rw [h, zero_mul]
    exact (abs_nonpos_iff.1 (hs'.trans h.le)).symm
  · exact mul_div_cancel₀ _ h

theorem injOn_segBallProd :
    InjOn (segBallProd (V := V) (Y := Y)) (segRel (ballRel V Y'))ᶜ := by
  rintro ⟨⟨τ, y⟩, t⟩ hx ⟨⟨τ', y'⟩, t'⟩ - h
  have h₁ : WithLp.toLp 2 ((τ : V), height τ * t) = WithLp.toLp 2 ((τ' : V), height τ' * t') :=
    congrArg (fun p => (p.1 : WithLp 2 (V × ℝ))) h
  obtain rfl : τ = τ' := Subtype.ext (congrArg WithLp.fst h₁)
  have h0 : height τ ≠ 0 := fun h => hx (Or.inr (Or.inl ⟨h, trivial⟩))
  obtain rfl : t = t' := Subtype.ext (mul_left_cancel₀ h0 (congrArg WithLp.snd h₁))
  obtain rfl : y = y' := congrArg Prod.snd h
  rfl

variable [TopologicalSpace Y] {M : ModuleCat.{v} R}

theorem isShift_ball_of_isometry [NormedSpace ℝ V] {V' : Type} [NormedAddCommGroup V']
    [NormedSpace ℝ V'] {m : ℕ}
    (e : V ≃ₗᵢ[ℝ] V') (h : Cech.IsShift M m Y' (ballRel V Y')) :
    Cech.IsShift M m Y' (ballRel V' Y') := by
  have he : e.toHomeomorph ⁻¹' closedBall 0 1 = closedBall 0 1 := by
    ext x
    change e x ∈ closedBall (0 : V') 1 ↔ _
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, e.norm_map]
  let e' : closedBall (0 : V) 1 ≃ₜ closedBall (0 : V') 1 := e.toHomeomorph.sets he.symm
  refine h.of_homeomorph (e'.prodCongr (Homeomorph.refl Y)) ?_
  ext ⟨τ, y⟩
  have hh : height (e' τ) = height τ := by
    change Real.sqrt (1 - ‖e (τ : V)‖ ^ 2) = _
    rw [e.norm_map]
    rfl
  change height (e' τ) = 0 ∧ True ∨ _ ↔ _
  rw [hh]
  rfl

/-- **The product with a ball** `(D^m, S^{m-1})` is a shift by `m`. -/
theorem isShift_ball [CompactSpace Y] [T2Space Y] (hY : IsClosed Y') (m : ℕ) :
    Cech.IsShift M m Y' (ballRel (EuclideanSpace ℝ (Fin m)) Y') := by
  induction m with
  | zero =>
    let o : closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 := ⟨0, by simp⟩
    have ho : ∀ τ : closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1, τ = o := fun τ =>
      Subtype.ext (Subsingleton.elim _ _)
    let e : Y ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 × Y :=
      { toFun := fun y => (o, y)
        invFun := Prod.snd
        left_inv := fun _ => rfl
        right_inv := fun p => Prod.ext (ho p.1).symm rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine ⟨fun j hj => (Nat.not_lt_zero j hj).elim, fun j =>
      ⟨(cohomologyIsoOfHomeomorph .rel M j e ?_).toLinearEquiv.symm⟩⟩
    ext y
    have h1 : height o ≠ 0 := by
      have := height_sq o
      change _ = 1 - ‖(0 : EuclideanSpace ℝ (Fin 0))‖ ^ 2 at this
      intro h
      rw [h, norm_zero] at this
      norm_num at this
    exact ⟨fun h => h.elim (fun h => (h1 h.1).elim) fun h => h.2, fun h => Or.inr ⟨trivial, h⟩⟩
  | succ m ih =>
    have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    have : ProperSpace (WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :=
      have : FiniteDimensional ℝ (WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :=
        (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m) × ℝ)).symm.finiteDimensional
      FiniteDimensional.proper ℝ _
    have : CompactSpace (closedBall (0 : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    exact isShift_ball_of_isometry (prodEuclideanIsometry m)
      ((ih.seg (isClosed_ballRel hY)).of_relHomeomorph continuous_segBallProd
        surjective_segBallProd segBallProd_preimage injOn_segBallProd)

end Ball

/-! ### Pairs of parallel vectors -/

namespace ParallelPairs

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {w : C(Z, ℂ)}
  {M : ModuleCat.{v} R}

/-- **One more coordinate**: if `(P(w, ℝᵐ), Q)` is acyclic, `(P(w, ℝᵐ⁺¹), Q)` is a shift of
`(P(w, ℝ), Q)` by `m`. -/
theorem isShift_zeros {m : ℕ}
    (h : IsAcyclicPair M _ (zeros w (EuclideanSpace ℝ (Fin m)))) :
    Cech.IsShift M m (zeros w ℝ) (zeros w (EuclideanSpace ℝ (Fin (m + 1)))) := by
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : ProperSpace (WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :=
    have : FiniteDimensional ℝ (WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :=
      (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m) × ℝ)).symm.finiteDimensional
    FiniteDimensional.proper ℝ _
  have h₁ : Cech.IsShift M m (zeros w ℝ) (face w ℝ (EuclideanSpace ℝ (Fin m))) :=
    (isShift_ball (isClosed_zeros w ℝ) m).of_relHomeomorph continuous_cellMap
      surjective_cellMap cellMap_preimage_face (by
        rw [ballRel, ← cellMap_preimage_face (w := w) (𝕜 := ℝ)]
        exact injOn_cellMap)
  have h₂ : Cech.IsShift M m (zeros w ℝ) (zeros w (WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ))) :=
    h₁.congr fun j => ⟨LinearEquiv.ofBijective _ (bijective_restrictMap zeros_subset_face
      isClosed_face (h.of_homeomorph (faceHomeomorph (𝕜 := ℝ)) rfl) j)⟩
  exact h₂.of_homeomorph (homeomorph (prodEuclideanIsometry m)) rfl

end ParallelPairs

end TopComb
