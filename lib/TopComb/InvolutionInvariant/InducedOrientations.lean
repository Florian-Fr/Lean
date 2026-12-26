module

public import TopComb.InvolutionInvariant.LocalSigns
public import TopComb.InvolutionInvariant.AbsoluteEvaluation
public import TopComb.InvolutionInvariant.NormalCoordinates

@[expose] public section

/-!
# The orientation of the zero set of a normal field

Let `T` be a smooth involution of a manifold `M` with boundary, `w ∈ Hₙ(M, ∂M; ℤ)` a fundamental
class, and `Y` the zero set of a transverse section `ξ` of the normal bundle `ν` of the fixed set.
Then `T_yM = T_yY ⊕ ν_y ⊕ ν_y` for `y ∈ Y`. The manifold `Y` has the orientation for which this
decomposition preserves orientations if both copies of `ν_y` have the same orientation: the choice
of the orientation of `ν_y` does not matter. The bundle `ν` need not be orientable.

An orientation of `Y` is a class `u ∈ H_d(Y; ℤ)` that generates `H_d(Y, Y ∖ y; ℤ)` for each `y`.
The product rule is stated with the pairing: in normal coordinates `(ρ, κ)` at `y` the number
`⟨ρ^*α ⌣ κ^*(Θ × Θ), w⟩` is a positive multiple of `⟨α, u⟩`, for `Θ ∈ Hʳ(ℝʳ, ℝʳ ∖ 0)`, `Θ ≠ 0`
(`TopComb.InvolutionInvariant.IsInducedOrientation`).

* `TopComb.InvolutionInvariant.IsInducedOrientation.unique`: there is at most one such class.
* `TopComb.InvolutionInvariant.HasInducedSigns.cupIndex_eq`: the index of the form
  `(a, b) ↦ φ(a ⌣ b)` is the same for all functionals `φ` with these signs.
-/

noncomputable section

open Set Topology Function Module Manifold ContDiff TauCeti
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.InvolutionSignature
open TopComb.NormalFieldCuts

namespace TopComb.InvolutionInvariant

/-- **The class** `Θ × Θ` of `(ℝʳ × ℝʳ, ℝʳ × ℝʳ ∖ 0)`. -/
def squareClass {r : ℕ} (Θ : PairH ℝ (EuclideanSpace ℝ (Fin r)) {0}ᶜ r) :
    PairH ℝ (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) {0}ᶜ (r + r) :=
  relCup ContinuousMap.fst ContinuousMap.snd isOpen_compl_singleton isOpen_compl_singleton
    (forall_mem_compl_zero 0) rfl Θ Θ

/-- Another nonzero class `Θ` changes `Θ × Θ` by a positive factor. -/
theorem exists_squareClass_eq {r : ℕ} {Θ Θ' : PairH ℝ (EuclideanSpace ℝ (Fin r)) {0}ᶜ r}
    (h : Θ ≠ 0) (h' : Θ' ≠ 0) : ∃ c : ℝ, 0 < c ∧ squareClass Θ' = c • squareClass Θ := by
  obtain ⟨a, rfl⟩ := exists_eq_smul_of_ne_zero (EuclideanSpace ℝ (Fin r)) (by simp) h Θ'
  refine ⟨a * a, mul_self_pos.2 fun ha ↦ h' (by rw [ha, zero_smul]), ?_⟩
  unfold squareClass
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : M → M} {ξ : ∀ x : M, TangentSpace I x} {Y : Set M} {r d m : ℕ}

variable (T ξ) in
/-- **The signs of the induced orientation.** For each `y ∈ Y` there are normal coordinates `(ρ, κ)`
at `y` and `Θ ≠ 0` such that `⟨ρ^*α ⌣ κ^*(Θ × Θ), w⟩ = c φ(α)` with `c > 0`, for all
`α ∈ Hᵈ(Y, Y ∖ y; ℝ)`. -/
def HasInducedSigns (w : PairHomology M (I.boundary M) (m + 1)) (h : d + (r + r) = m + 1)
    (φ : AbsH ℝ Y d →ₗ[ℝ] ℝ) : Prop :=
  ∀ y : Y, ∃ (D : NormalCoordinates I T ξ r y) (hy : I.boundary M ⊆ {y.1}ᶜ)
    (Θ : PairH ℝ (EuclideanSpace ℝ (Fin r)) {0}ᶜ r) (c : ℝ), Θ ≠ 0 ∧ 0 < c ∧
      ∀ α : PairH ℝ Y ({y}ᶜ : Set Y) d,
        localValue (pairEval w) hy isOpen_compl_singleton D.isOpen_dom D.singleton_subset
          (D.germ h α (squareClass Θ)) = c * φ (toAbs _ d α)

variable (T ξ) in
/-- **The induced orientation** of the zero set `Y` of a normal field: a class `u ∈ H_d(Y; ℤ)` that
generates `H_d(Y, Y ∖ y; ℤ)` for each `y`, with the orientation of `T_yY` for which
`T_yM = T_yY ⊕ ν_y ⊕ ν_y` is oriented by `w`, with the same orientation on both copies of the normal
space `ν_y` of the fixed set. -/
structure IsInducedOrientation (w : PairHomology M (I.boundary M) (m + 1))
    (h : d + (r + r) = m + 1) (u : AbsHomology Y d) : Prop where
  isLocalOrientation : ∀ y : Y, IsLocalOrientation y d (toLocal y u)
  hasInducedSigns : HasInducedSigns T ξ w h (absEval u)

/-- **The conditions on the field** that make the signs independent of the normal coordinates: `T`
is an involution, the points of `Y` are interior points and transverse zeros, and the derivative
of `ξ` maps `T_yMᵀ` to `ν_y`. -/
structure IsRegularZeroSet (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (T : M → M)
    (ξ : ∀ x : M, TangentSpace I x) (Y : Set M) : Prop where
  isTransverse : IsTransverseField I T ξ
  subset : Y ⊆ zeroSet I T ξ
  isInteriorPoint : ∀ y ∈ Y, I.IsInteriorPoint y
  mfderiv_mfderiv : ∀ y ∈ Y, ∀ v : E, (mfderiv I I T y (mfderiv I I T y v : E) : E) = v
  mfderiv_fieldDeriv : ∀ y ∈ Y, ∀ v : E, (mfderiv I I T y v : E) = v →
    (mfderiv I I T y (fieldDeriv I ξ y v) : E) = -(fieldDeriv I ξ y v : E)

variable [FiniteDimensional ℝ E] {w : PairHomology M (I.boundary M) (m + 1)}
  {h : d + (r + r) = m + 1} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [ChartedSpace G Y]

variable (G) in
include G in
/-- **The signs in other normal coordinates.** Let `φ` have the signs of the induced orientation. If
`ρ'`, `κ'` are a retraction and a map with the zero set `Y` near `y`, and the derivative of `κ'` is
that of normal coordinates up to an automorphism with a positive determinant, then
`⟨ρ'^*α ⌣ κ'^*(Θ × Θ), w⟩ = c φ(α)` with `c > 0`, for each `Θ ≠ 0`. -/
theorem HasInducedSigns.exists_eq {φ : AbsH ℝ Y d →ₗ[ℝ] ℝ} (hφ : HasInducedSigns T ξ w h φ)
    (hY : IsRegularZeroSet I T ξ Y) (y : Y) {O : Set M} (hO : IsOpen O)
    (hyO : ({y.1}ᶜ : Set M)ᶜ ⊆ O) {ρ : C(O, Y)}
    {κ : M → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)} {κ' : C(O, _)}
    (hκκ : ∀ x : O, κ' x = κ x) (hρ : ∀ (x : O) (h : x.1 ∈ Y), ρ x = ⟨x, h⟩)
    (hκ₀ : ∀ x : O, κ' x = 0 ↔ x.1 ∈ Y)
    (hκ : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) 1 κ y)
    {A : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) →L[ℝ]
      EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)} (hA : 0 < A.det)
    {j : E →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hj : BijOn j {v | (mfderiv I I T y v : E) = -v} univ)
    (h₁ : ∀ v : E, (mfderiv I I T y v : E) = v →
      mvfderiv I κ y v = A (j (fieldDeriv I ξ y v), 0))
    (h₂ : ∀ v : E, (mfderiv I I T y v : E) = -v → mvfderiv I κ y v = A (0, j v))
    {Θ : PairH ℝ (EuclideanSpace ℝ (Fin r)) {0}ᶜ r} (hΘ : Θ ≠ 0) (hy : I.boundary M ⊆ {y.1}ᶜ) :
    ∃ c : ℝ, 0 < c ∧ ∀ α : PairH ℝ Y ({y}ᶜ : Set Y) d,
      localValue (pairEval w) hy isOpen_compl_singleton hO hyO
        (germClass hρ (fun x ↦ (hκ₀ x).1) h α (squareClass Θ)) = c * φ (toAbs _ d α) := by
  obtain ⟨D, hy', Θ₀, c, hΘ₀, hc, hD⟩ := hφ y
  obtain ⟨c', hc', hΘc⟩ := exists_squareClass_eq hΘ₀ hΘ
  refine ⟨c' * c, mul_pos hc' hc, fun α ↦ ?_⟩
  rw [← D.localValue_eq_of_deriv (G₀ := G) (hY.isInteriorPoint y y.2) hY.isTransverse
    (hY.subset y.2) (hY.mfderiv_mfderiv y y.2) (hY.mfderiv_fieldDeriv y y.2) hO hyO hκκ hρ hκ₀ hκ hA
    hj h₁ h₂ (pairEval w) hy h α (squareClass Θ), hΘc, mul_assoc, ← hD α, ← smul_eq_mul, ← map_smul]
  congr 1
  exact map_smul _ _ _

variable (G) in
include G in
/-- Two functionals with the signs of the induced orientation differ at each point by a positive
factor. -/
theorem HasInducedSigns.exists_pos {φ φ' : AbsH ℝ Y d →ₗ[ℝ] ℝ} (hφ : HasInducedSigns T ξ w h φ)
    (hφ' : HasInducedSigns T ξ w h φ') (hY : IsRegularZeroSet I T ξ Y) (y : Y) :
    ∃ c : ℝ, 0 < c ∧ ∀ α : PairH ℝ Y ({y}ᶜ : Set Y) d,
      φ' (toAbs _ d α) = c * φ (toAbs _ d α) := by
  obtain ⟨D, hy, Θ, c, hΘ, hc, hD⟩ := hφ' y
  obtain ⟨c', hc', hD'⟩ := hφ.exists_eq G hY y D.isOpen_dom D.singleton_subset (κ' := D.coordMap)
    (κ := D.coord) (fun _ ↦ rfl) D.retr_apply (fun x ↦ D.coord_eq_zero x x.2) D.contMDiffAt
    (A := .id ℝ _) (by
      change 0 < LinearMap.det LinearMap.id
      rw [LinearMap.det_id]
      exact one_pos) D.frame_bijOn D.deriv_fixed D.deriv_normal hΘ hy
  refine ⟨c⁻¹ * c', by positivity, fun α ↦ ?_⟩
  rw [mul_assoc, ← hD' α, eq_inv_mul_iff_mul_eq₀ hc.ne']
  exact (hD α).symm

variable [FiniteDimensional ℝ G]

variable (G) in
include G in
/-- **The index depends only on the signs**: the forms `(a, b) ↦ φ(a ⌣ b)` on the middle cohomology
of the closed manifold `Y` have the same index for all functionals `φ` with the signs of the induced
orientation. -/
theorem HasInducedSigns.cupIndex_eq [CompactSpace Y] (hG : finrank ℝ G = d) {q : ℕ}
    (hq : q + q = d) {φ φ' : AbsH ℝ Y d →ₗ[ℝ] ℝ} (hφ : HasInducedSigns T ξ w h φ)
    (hφ' : HasInducedSigns T ξ w h φ') (hY : IsRegularZeroSet I T ξ Y) :
    cupIndex hq φ' = cupIndex hq φ :=
  cupIndex_eq_of_localSigns G hG hq fun y ↦ hφ.exists_pos G hφ' hY y

variable (G) in
include G in
/-- **Uniqueness of the induced orientation.** -/
theorem IsInducedOrientation.unique [CompactSpace Y] (hG : finrank ℝ G = d)
    {u u' : AbsHomology Y d} (hu : IsInducedOrientation T ξ w h u)
    (hu' : IsInducedOrientation T ξ w h u') (hY : IsRegularZeroSet I T ξ Y) : u = u' := by
  subst hG
  -- the local orientations agree
  have key (y : Y) : toLocal y u = toLocal y u' := by
    obtain ⟨α, φ, hφ, hα⟩ := exists_dual G rfl (hu.isLocalOrientation y)
    obtain ⟨s, hs⟩ := exists_isChainOf (toLocal y u)
    have h₁ : absEval u (toAbs _ _ α) = (1 : ℝ) := (absEval_toAbs hφ hs).trans (hα s hs)
    obtain ⟨c, hc, hcu⟩ := hu.hasInducedSigns.exists_pos G hu'.hasInducedSigns hY y
    have h₂ : absEval u' (toAbs _ _ α) = c := by rw [hcu, h₁, mul_one]
    refine ((IsLocalOrientation.eq_or_eq_neg (singularHomologyComplSingletonFinrankIso _
      (chartAt G y) (mem_chart_source G y)) (hu.isLocalOrientation y)
      (hu'.isLocalOrientation y)).resolve_right fun h₃ ↦ ?_).symm
    have h₄ : IsChainOf (-s) (toLocal y u') := h₃ ▸ isChainOf_neg hs
    have h₅ := (absEval_toAbs hφ h₄).trans
      ((map_neg (chainValue φ).hom s).trans (congrArg Neg.neg (hα s hs)))
    linarith [h₂.symm.trans h₅]
  have h₁ := (singularHomologyπ_compl_univ_bijective Y intObj (finrank ℝ G)).1
  refine h₁ (localHomology_ext_of_isCompact (E := G) intObj rfl isCompact_univ fun y _ ↦ ?_)
  have h₂ := key y
  rwa [toLocal, toLocal, singularHomologyToLocalHomology_apply,
    singularHomologyToLocalHomology_apply] at h₂

end TopComb.InvolutionInvariant
