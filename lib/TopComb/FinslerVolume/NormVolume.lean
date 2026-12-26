module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid
import TopComb.MetricCurves.FinslerLength

/-!
# Volumes of normed spaces

A *volume of norms* on `ℝⁿ` is a function `ν` on the norms of `ℝⁿ`: the number `ν(p)` is the volume
of the unit cube in the normed space `(ℝⁿ, p)`. The conditions (`IsNormVolume`) are

* `ν` is `1` at the Euclidean norm;
* `ν(p ∘ L) = |det L| ν(p)` for a linear automorphism `L`, so that linear isometries preserve the
  volume `ν(p) · mₙ`; and
* `ν` is monotone: `p ≤ q` implies `ν(p) ≤ ν(q)`.

Norms are seminorms `p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))` that are definite (`IsDefinite`).

## The largest determinant

For two norms `q` and `p` let `maxDet q p` be the largest number `|det L|`, where `L` is a linear
map with `q(L x) ≤ p(x)` for all `x`. Three volumes of norms are

* `maxDet |·| p`, the largest volume of a Euclidean norm `≤ p` (`circumscribedVolume`);
* `(maxDet p |·|)⁻¹`, the smallest volume of a Euclidean norm `≥ p` (`inscribedVolume`); and
* `maxDet ‖·‖_∞ p`, the largest volume of a cube norm `≤ p` (`comassVolume`).

## Main results

* `IsNormVolume.circumscribedVolume_le`, `IsNormVolume.le_inscribedVolume`: every volume of norms
  lies between the first two.
* `inscribedVolume_le_sqrt_pow_mul`: they differ at most by the factor `n^{n/2}` (John's theorem);
  hence so do any two volumes of norms (`IsNormVolume.le_sqrt_pow_mul`).
* `IsNormVolume.comassVolume_le`: `comassVolume` is the smallest volume of norms with the value `1`
  at the norm `max |xᵢ|`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Section 5.5.3
-/

@[expose] public section

open Module Set Metric
open scoped NNReal

namespace TopComb.FinslerVolume

universe u

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

/-! ### Norms on a vector space -/

/-- The seminorm `p` is a norm: it vanishes only at `0`. -/
def IsDefinite {V : Type*} [AddCommGroup V] [Module ℝ V] (p : Seminorm ℝ V) : Prop :=
  ∀ v, p v = 0 → v = 0

namespace IsDefinite

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {p q : Seminorm ℝ V}

theorem pos (hp : IsDefinite p) {v : V} (hv : v ≠ 0) : 0 < p v :=
  (apply_nonneg p v).lt_of_ne fun h ↦ hv (hp v h.symm)

theorem mono (hp : IsDefinite p) (h : p ≤ q) : IsDefinite q := fun v hv ↦
  hp v (le_antisymm ((h v).trans_eq hv) (apply_nonneg p v))

theorem comp {p : Seminorm ℝ W} (hp : IsDefinite p) {L : V →ₗ[ℝ] W} (hL : Function.Injective L) :
    IsDefinite (p.comp L) := fun v hv ↦ hL ((hp (L v) hv).trans (map_zero L).symm)

/-- The norm of a normed space is definite. -/
theorem normSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    IsDefinite (_root_.normSeminorm ℝ V) := fun _ hv ↦ norm_eq_zero.1 hv

/-- A norm on a finite-dimensional space is the norm of an isomorphic normed space. -/
theorem exists_continuousLinearEquiv {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {p : Seminorm ℝ V} (hp : IsDefinite p) :
    ∃ (V' : Type u) (_ : NormedAddCommGroup V') (_ : NormedSpace ℝ V') (e : V ≃L[ℝ] V'),
      ∀ v, ‖e v‖ = p v :=
  MetricCurves.exists_continuousLinearEquiv_norm_eq (fun k v ↦ map_smul_eq_mul p k v)
    (fun _ hv ↦ hp.pos hv) (map_add_le_add p)

/-- Two norms on a finite-dimensional space are equivalent. -/
theorem exists_bounds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {p : Seminorm ℝ V} (hp : IsDefinite p) :
    ∃ c > 0, ∃ C > 0, ∀ v, c * ‖v‖ ≤ p v ∧ p v ≤ C * ‖v‖ := by
  obtain ⟨V', _, _, e, he⟩ := hp.exists_continuousLinearEquiv
  refine ⟨(‖(e.symm : V' →L[ℝ] V)‖ + 1)⁻¹, by positivity, ‖(e : V →L[ℝ] V')‖ + 1, by positivity,
    fun v ↦ ⟨?_, ?_⟩⟩
  · rw [inv_mul_le_iff₀ (by positivity), ← he]
    calc ‖v‖ = ‖(e.symm : V' →L[ℝ] V) (e v)‖ := by simp
      _ ≤ ‖(e.symm : V' →L[ℝ] V)‖ * ‖e v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by gcongr; linarith
  · rw [← he]
    calc ‖e v‖ ≤ ‖(e : V →L[ℝ] V')‖ * ‖v‖ := (e : V →L[ℝ] V').le_opNorm v
      _ ≤ _ := by gcongr; linarith

theorem continuous {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {p : Seminorm ℝ V} (hp : IsDefinite p) : Continuous p := by
  obtain ⟨V', _, _, e, he⟩ := hp.exists_continuousLinearEquiv
  exact (continuous_norm.comp e.continuous).congr he

end IsDefinite

/-- A linear map with nonzero determinant is injective. -/
theorem injective_of_det_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {L : V →ₗ[ℝ] V} (hL : LinearMap.det L ≠ 0) : Function.Injective L :=
  (LinearMap.equivOfDetNeZero L hL).injective

/-! ### Volumes of norms -/

/-- The conditions on a **volume of norms** on `ℝⁿ`. The number `ν(p)` is the volume of the unit
cube in the normed space `(ℝⁿ, p)`, for a norm `p`; the values on other seminorms mean nothing. -/
structure IsNormVolume {n : ℕ} (ν : Seminorm ℝ (𝔼 n) → ℝ) : Prop where
  /-- The unit cube of the Euclidean space has the volume `1`. -/
  euclidean : ν (normSeminorm ℝ (𝔼 n)) = 1
  /-- Linear isometries preserve the volume. -/
  comp {p : Seminorm ℝ (𝔼 n)} (hp : IsDefinite p) {L : 𝔼 n →ₗ[ℝ] 𝔼 n}
    (hL : LinearMap.det L ≠ 0) : ν (p.comp L) = |LinearMap.det L| * ν p
  /-- The volume is monotone with respect to the norm. -/
  mono {p q : Seminorm ℝ (𝔼 n)} (hp : IsDefinite p) (h : p ≤ q) : ν p ≤ ν q

namespace IsNormVolume

variable {n : ℕ} {ν ν' : Seminorm ℝ (𝔼 n) → ℝ} {p q : Seminorm ℝ (𝔼 n)}

/-- If `q(L x) ≤ p(x)` for all `x`, then `|det L| ν(q) ≤ ν(p)`. -/
theorem det_mul_le (hν : IsNormVolume ν) (hq : IsDefinite q) {L : 𝔼 n →ₗ[ℝ] 𝔼 n}
    (hL : LinearMap.det L ≠ 0) (h : q.comp L ≤ p) : |LinearMap.det L| * ν q ≤ ν p := by
  rw [← hν.comp hq hL]
  exact hν.mono (hq.comp (injective_of_det_ne_zero hL)) h

/-- Multiplication of the norm by `c > 0` multiplies the volume by `cⁿ`. -/
theorem smul (hν : IsNormVolume ν) (hp : IsDefinite p) {c : ℝ≥0} (hc : 0 < c) :
    ν (c • p) = (c : ℝ) ^ n * ν p := by
  have h1 : c • p = p.comp ((c : ℝ) • LinearMap.id) := by
    rw [Seminorm.comp_smul, Seminorm.comp_id]
    congr 1
    ext
    simp
  have h2 : LinearMap.det ((c : ℝ) • LinearMap.id : 𝔼 n →ₗ[ℝ] 𝔼 n) = (c : ℝ) ^ n := by
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  have h3 : (0 : ℝ) < (c : ℝ) ^ n := pow_pos hc n
  rw [h1, hν.comp hp (by rw [h2]; exact h3.ne'), h2, abs_of_pos h3]

/-- The volume of a norm is positive. -/
theorem pos (hν : IsNormVolume ν) (hp : IsDefinite p) : 0 < ν p := by
  obtain ⟨c, hc, C, -, h⟩ := hp.exists_bounds
  lift c to ℝ≥0 using hc.le
  have h1 := hν.smul (IsDefinite.normSeminorm (𝔼 n)) (c := c) (by exact_mod_cast hc)
  rw [hν.euclidean, mul_one] at h1
  refine (pow_pos hc n).trans_le (h1.symm.trans_le (hν.mono ?_ fun v ↦ (h v).1))
  intro v hv
  have hv' : (c : ℝ) * ‖v‖ = 0 := hv
  simpa [hc.ne'] using hv'

end IsNormVolume

/-! ### The largest determinant -/

/-- The largest number `|det L|`, where `L` is a linear map with `q(L x) ≤ p(x)` for all `x`. -/
noncomputable def maxDet {n : ℕ} (q p : Seminorm ℝ (𝔼 n)) : ℝ :=
  sSup {r | ∃ L : 𝔼 n →ₗ[ℝ] 𝔼 n, q.comp L ≤ p ∧ r = |LinearMap.det L|}

section MaxDet

variable {n : ℕ} {p q r : Seminorm ℝ (𝔼 n)}

/-- The largest determinant is attained, and it is positive. -/
theorem exists_maxDet (hq : IsDefinite q) (hp : IsDefinite p) :
    ∃ L : 𝔼 n →ₗ[ℝ] 𝔼 n, q.comp L ≤ p ∧ |LinearMap.det L| = maxDet q p ∧ 0 < maxDet q p ∧
      ∀ L' : 𝔼 n →ₗ[ℝ] 𝔼 n, q.comp L' ≤ p → |LinearMap.det L'| ≤ maxDet q p := by
  obtain ⟨c, hc, C, hC, hqb⟩ := hq.exists_bounds
  obtain ⟨c', hc', C', hC', hpb⟩ := hp.exists_bounds
  have : ProperSpace (𝔼 n →L[ℝ] 𝔼 n) := FiniteDimensional.proper ℝ _
  let K : Set (𝔼 n →L[ℝ] 𝔼 n) := {L | ∀ x, q (L x) ≤ p x}
  have hKc : IsClosed K := by
    have h : K = ⋂ x, {L | q (L x) ≤ p x} := by
      ext
      simp [K]
    rw [h]
    exact isClosed_iInter fun x ↦
      isClosed_le (hq.continuous.comp (ContinuousLinearMap.apply ℝ (𝔼 n) x).continuous)
        continuous_const
  have hKb : K ⊆ closedBall 0 (c⁻¹ * C') := fun L hL ↦ by
    rw [mem_closedBall_zero_iff]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀' hc]
    exact ((hqb _).1.trans (hL x)).trans (hpb x).2
  have hK : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset hKc hKb
  obtain ⟨L, hL, hmax⟩ := hK.exists_isMaxOn ⟨0, fun x ↦ by simp⟩
    (ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := 𝔼 n)).abs.continuousOn
  have hall (L' : 𝔼 n →ₗ[ℝ] 𝔼 n) (hL' : q.comp L' ≤ p) :
      |LinearMap.det L'| ≤ |LinearMap.det (L : 𝔼 n →ₗ[ℝ] 𝔼 n)| := by
    have h : (LinearMap.toContinuousLinearMap L' : 𝔼 n →L[ℝ] 𝔼 n) ∈ K := fun x ↦ hL' x
    simpa [ContinuousLinearMap.det] using hmax h
  have heq : |LinearMap.det (L : 𝔼 n →ₗ[ℝ] 𝔼 n)| = maxDet q p := by
    refine le_antisymm (le_csSup ⟨|LinearMap.det (L : 𝔼 n →ₗ[ℝ] 𝔼 n)|, ?_⟩ ⟨_, fun x ↦ hL x, rfl⟩)
      (csSup_le ⟨_, _, fun x ↦ hL x, rfl⟩ ?_) <;>
    · rintro _ ⟨L', hL', rfl⟩
      exact hall L' hL'
  refine ⟨L, fun x ↦ hL x, heq, ?_, fun L' hL' ↦ heq ▸ hall L' hL'⟩
  -- A small multiple of the identity is admissible.
  have ha : 0 < c' / C := by positivity
  have h := hall ((c' / C) • LinearMap.id) fun x ↦ by
    change q ((c' / C) • x) ≤ p x
    rw [map_smul_eq_mul, Real.norm_of_nonneg ha.le]
    calc c' / C * q x ≤ c' / C * (C * ‖x‖) := by gcongr; exact (hqb x).2
      _ = c' * ‖x‖ := by field_simp
      _ ≤ p x := (hpb x).1
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, abs_of_pos (pow_pos ha _), heq] at h
  exact (pow_pos ha _).trans_le h

theorem maxDet_pos (hq : IsDefinite q) (hp : IsDefinite p) : 0 < maxDet q p := by
  obtain ⟨-, -, -, h, -⟩ := exists_maxDet hq hp
  exact h

theorem abs_det_le_maxDet (hq : IsDefinite q) (hp : IsDefinite p) {L : 𝔼 n →ₗ[ℝ] 𝔼 n}
    (hL : q.comp L ≤ p) : |LinearMap.det L| ≤ maxDet q p := by
  obtain ⟨-, -, -, -, h⟩ := exists_maxDet hq hp
  exact h L hL

theorem maxDet_le (hq : IsDefinite q) (hp : IsDefinite p) {a : ℝ}
    (h : ∀ L : 𝔼 n →ₗ[ℝ] 𝔼 n, q.comp L ≤ p → |LinearMap.det L| ≤ a) : maxDet q p ≤ a := by
  obtain ⟨L, hL, h1, -⟩ := exists_maxDet hq hp
  exact h1 ▸ h L hL

theorem one_le_maxDet_self (hp : IsDefinite p) : 1 ≤ maxDet p p := by
  simpa using abs_det_le_maxDet hp hp (L := LinearMap.id) (by simp)

/-- The largest determinants are supermultiplicative. -/
theorem maxDet_mul_maxDet_le (hq : IsDefinite q) (hp : IsDefinite p) (hr : IsDefinite r) :
    maxDet q p * maxDet p r ≤ maxDet q r := by
  obtain ⟨L, hL, h1, -⟩ := exists_maxDet hq hp
  obtain ⟨L', hL', h2, -⟩ := exists_maxDet hp hr
  rw [← h1, ← h2, ← abs_mul, ← LinearMap.det_comp]
  exact abs_det_le_maxDet hq hr fun x ↦ (hL (L' x)).trans (hL' x)

theorem maxDet_mono_right (hq : IsDefinite q) (hp : IsDefinite p) (h : p ≤ r) :
    maxDet q p ≤ maxDet q r :=
  maxDet_le hq hp fun _ hL ↦ abs_det_le_maxDet hq (hp.mono h) (hL.trans h)

theorem maxDet_mono_left (hq : IsDefinite q) (hr : IsDefinite r) (h : q ≤ p) :
    maxDet p r ≤ maxDet q r :=
  maxDet_le (hq.mono h) hr fun _ hL ↦
    abs_det_le_maxDet hq hr ((Seminorm.comp_mono _ h).trans hL)

/-- For a linear automorphism `A` there is a linear map `B` with `A ∘ B = B ∘ A = id`. -/
theorem exists_inverse {A : 𝔼 n →ₗ[ℝ] 𝔼 n} (hA : LinearMap.det A ≠ 0) :
    ∃ B : 𝔼 n →ₗ[ℝ] 𝔼 n, A ∘ₗ B = LinearMap.id ∧ B ∘ₗ A = LinearMap.id ∧
      LinearMap.det B = (LinearMap.det A)⁻¹ := by
  let e := LinearMap.equivOfDetNeZero A hA
  have h1 : A ∘ₗ (e.symm : 𝔼 n →ₗ[ℝ] 𝔼 n) = LinearMap.id := by
    ext1 x
    exact e.apply_symm_apply x
  have h2 : (e.symm : 𝔼 n →ₗ[ℝ] 𝔼 n) ∘ₗ A = LinearMap.id := by
    ext1 x
    exact e.symm_apply_apply x
  refine ⟨e.symm, h1, h2, eq_inv_of_mul_eq_one_right ?_⟩
  rw [← LinearMap.det_comp, h1, LinearMap.det_id]

theorem maxDet_comp_right (hq : IsDefinite q) (hp : IsDefinite p) {A : 𝔼 n →ₗ[ℝ] 𝔼 n}
    (hA : LinearMap.det A ≠ 0) : maxDet q (p.comp A) = |LinearMap.det A| * maxDet q p := by
  obtain ⟨B, hAB, hBA, hB⟩ := exists_inverse hA
  have hpA := hp.comp (injective_of_det_ne_zero hA)
  have hA' : 0 < |LinearMap.det A| := abs_pos.2 hA
  refine le_antisymm (maxDet_le hq hpA fun L hL ↦ ?_) ?_
  · have h := abs_det_le_maxDet hq hp (L := L ∘ₗ B) fun x ↦ by
      have h1 := hL (B x)
      rwa [Seminorm.comp_apply, Seminorm.comp_apply, ← LinearMap.comp_apply A, hAB] at h1
    rwa [LinearMap.det_comp, hB, abs_mul, abs_inv, ← div_eq_mul_inv, div_le_iff₀' hA'] at h
  · obtain ⟨L, hL, h1, -⟩ := exists_maxDet hq hp
    rw [← h1, mul_comm, ← abs_mul, ← LinearMap.det_comp]
    exact abs_det_le_maxDet hq hpA fun x ↦ hL (A x)

theorem maxDet_comp_left (hq : IsDefinite q) (hp : IsDefinite p) {A : 𝔼 n →ₗ[ℝ] 𝔼 n}
    (hA : LinearMap.det A ≠ 0) : maxDet (q.comp A) p = |LinearMap.det A|⁻¹ * maxDet q p := by
  obtain ⟨B, hAB, hBA, hB⟩ := exists_inverse hA
  have hqA := hq.comp (injective_of_det_ne_zero hA)
  have hA' : 0 < |LinearMap.det A| := abs_pos.2 hA
  refine le_antisymm (maxDet_le hqA hp fun L hL ↦ ?_) ?_
  · rw [← div_eq_inv_mul, le_div_iff₀' hA', ← abs_mul, ← LinearMap.det_comp]
    exact abs_det_le_maxDet hq hp fun x ↦ hL x
  · obtain ⟨L, hL, h1, -⟩ := exists_maxDet hq hp
    rw [← h1, ← abs_inv, ← hB, ← abs_mul, ← LinearMap.det_comp]
    refine abs_det_le_maxDet hqA hp fun x ↦ ?_
    change q ((A ∘ₗ B) (L x)) ≤ p x
    rw [hAB]
    exact hL x

/-- **Hadamard's inequality**, in terms of the vectors `Lᵀ eᵢ`: these are the vectors `rᵢ` with
`⟪rᵢ, x⟫ = (L x)ᵢ`. -/
theorem abs_det_eq_det_adjoint (L : 𝔼 n →ₗ[ℝ] 𝔼 n) :
    |LinearMap.det L| = ‖(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
      fun i ↦ LinearMap.adjoint L (EuclideanSpace.single i 1)‖ := by
  have h := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det_comp (LinearMap.adjoint L)
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [Basis.det_self, mul_one, LinearMap.det_adjoint] at h
  rw [Real.norm_eq_abs]
  refine congrArg _ ((star_trivial _).symm.trans (h.symm.trans (congrArg _ ?_)))
  ext1 i
  simp

theorem inner_adjoint_single (L : 𝔼 n →ₗ[ℝ] 𝔼 n) (i : Fin n) (x : 𝔼 n) :
    inner ℝ (LinearMap.adjoint L (EuclideanSpace.single i 1)) x = L x i := by
  rw [LinearMap.adjoint_inner_left, EuclideanSpace.inner_single_left]
  simp

/-- A vector `r` has norm at most `a` if `⟪r, x⟫ ≤ a ‖x‖` for all `x`. -/
theorem norm_adjoint_single_le {L : 𝔼 n →ₗ[ℝ] 𝔼 n} {i : Fin n} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x, |L x i| ≤ a * ‖x‖) : ‖LinearMap.adjoint L (EuclideanSpace.single i 1)‖ ≤ a := by
  set r := LinearMap.adjoint L (EuclideanSpace.single i 1)
  rcases (norm_nonneg r).eq_or_lt with h0 | h0
  · exact h0 ▸ ha
  · have h1 := (le_abs_self _).trans (h r)
    rw [← inner_adjoint_single, real_inner_self_eq_norm_mul_norm] at h1
    exact le_of_mul_le_mul_right h1 h0

theorem abs_det_le_prod {L : 𝔼 n →ₗ[ℝ] 𝔼 n} {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i x, |L x i| ≤ a i * ‖x‖) : |LinearMap.det L| ≤ ∏ i, a i := by
  rw [abs_det_eq_det_adjoint]
  refine ((EuclideanSpace.basisFun (Fin n) ℝ).norm_det_le_prod_norm _).trans ?_
  gcongr with i
  exact norm_adjoint_single_le (ha i) (h i)

end MaxDet

/-! ### Three volumes of norms -/

section Examples

variable {n : ℕ} {p : Seminorm ℝ (𝔼 n)}

/-- The norm `max |xᵢ|` on `ℝⁿ`; its unit ball is the cube `[-1, 1]ⁿ`. -/
noncomputable def cubeNorm (n : ℕ) : Seminorm ℝ (𝔼 n) :=
  (normSeminorm ℝ (Fin n → ℝ)).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap

theorem cubeNorm_apply (x : 𝔼 n) : cubeNorm n x = ‖WithLp.ofLp x‖ := rfl

theorem cubeNorm_le_iff {x : 𝔼 n} {a : ℝ} (ha : 0 ≤ a) : cubeNorm n x ≤ a ↔ ∀ i, |x i| ≤ a :=
  pi_norm_le_iff_of_nonneg ha

theorem abs_apply_le_cubeNorm (x : 𝔼 n) (i : Fin n) : |x i| ≤ cubeNorm n x :=
  (cubeNorm_le_iff (apply_nonneg _ _)).1 le_rfl i

theorem isDefinite_cubeNorm (n : ℕ) : IsDefinite (cubeNorm n) :=
  (IsDefinite.normSeminorm _).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).injective

theorem cubeNorm_le_normSeminorm : cubeNorm n ≤ normSeminorm ℝ (𝔼 n) := fun x ↦
  (cubeNorm_le_iff (norm_nonneg x)).2 fun i ↦ PiLp.norm_apply_le x i

/-- Hadamard's inequality: a linear map with `max |(L x)ᵢ| ≤ |x|` has determinant at most `1`. -/
theorem maxDet_cubeNorm_normSeminorm : maxDet (cubeNorm n) (normSeminorm ℝ (𝔼 n)) = 1 := by
  have hE := IsDefinite.normSeminorm (𝔼 n)
  refine le_antisymm (maxDet_le (isDefinite_cubeNorm n) hE fun L hL ↦ ?_) ?_
  · have h := abs_det_le_prod (L := L) (a := fun _ ↦ 1) (fun _ ↦ zero_le_one) fun i x ↦ by
      rw [one_mul]
      exact (abs_apply_le_cubeNorm _ i).trans (hL x)
    simpa using h
  · simpa using abs_det_le_maxDet (isDefinite_cubeNorm n) hE (L := LinearMap.id)
      (by simpa using cubeNorm_le_normSeminorm)

theorem maxDet_normSeminorm_normSeminorm :
    maxDet (normSeminorm ℝ (𝔼 n)) (normSeminorm ℝ (𝔼 n)) = 1 :=
  le_antisymm ((maxDet_mono_left (isDefinite_cubeNorm n) (IsDefinite.normSeminorm _)
    cubeNorm_le_normSeminorm).trans_eq maxDet_cubeNorm_normSeminorm)
    (one_le_maxDet_self (IsDefinite.normSeminorm _))

/-- The function `p ↦ maxDet q p` is a volume of norms if it is `1` at the Euclidean norm. -/
theorem isNormVolume_maxDet {q : Seminorm ℝ (𝔼 n)} (hq : IsDefinite q)
    (h : maxDet q (normSeminorm ℝ (𝔼 n)) = 1) : IsNormVolume (maxDet q) where
  euclidean := h
  comp hp _ hL := maxDet_comp_right hq hp hL
  mono hp h := maxDet_mono_right hq hp h

/-- The **circumscribed Euclidean volume** of a norm `p`: the largest number `|det L|` with
`|L x| ≤ p(x)` for all `x`. The set `{x | |L x| ≤ 1}` is then an ellipsoid of smallest volume that
contains the unit ball of `p`. -/
noncomputable def circumscribedVolume (p : Seminorm ℝ (𝔼 n)) : ℝ := maxDet (normSeminorm ℝ (𝔼 n)) p

/-- The **comass volume** of a norm `p` (Gromov's `mass*`): the largest number `|det L|` with
`|(L x)ᵢ| ≤ p(x)` for all `x` and `i`. The set `{x | |(L x)ᵢ| ≤ 1}` is then an affine cube of
smallest volume that contains the unit ball of `p`. -/
noncomputable def comassVolume (p : Seminorm ℝ (𝔼 n)) : ℝ := maxDet (cubeNorm n) p

/-- The **inscribed Euclidean volume** of a norm `p`: the inverse of the largest number `|det L|`
with `p(L x) ≤ |x|` for all `x`. The image of the Euclidean unit ball under `L` is then an ellipsoid
of largest volume in the unit ball of `p`. -/
noncomputable def inscribedVolume (p : Seminorm ℝ (𝔼 n)) : ℝ :=
  (maxDet p (normSeminorm ℝ (𝔼 n)))⁻¹

theorem isNormVolume_circumscribedVolume : IsNormVolume (circumscribedVolume (n := n)) :=
  isNormVolume_maxDet (IsDefinite.normSeminorm _) maxDet_normSeminorm_normSeminorm

theorem isNormVolume_comassVolume : IsNormVolume (comassVolume (n := n)) :=
  isNormVolume_maxDet (isDefinite_cubeNorm n) maxDet_cubeNorm_normSeminorm

theorem isNormVolume_inscribedVolume : IsNormVolume (inscribedVolume (n := n)) where
  euclidean := by rw [inscribedVolume, maxDet_normSeminorm_normSeminorm, inv_one]
  comp hp _ hL := by
    rw [inscribedVolume, inscribedVolume, maxDet_comp_left hp (IsDefinite.normSeminorm _) hL,
      mul_inv, inv_inv]
  mono hp h := inv_anti₀ (maxDet_pos (hp.mono h) (IsDefinite.normSeminorm _))
    (maxDet_mono_left hp (IsDefinite.normSeminorm _) h)

namespace IsNormVolume

variable {ν ν' : Seminorm ℝ (𝔼 n) → ℝ}

theorem maxDet_mul_le (hν : IsNormVolume ν) {q : Seminorm ℝ (𝔼 n)} (hq : IsDefinite q)
    (hp : IsDefinite p) : maxDet q p * ν q ≤ ν p := by
  obtain ⟨L, hL, h1, h2, -⟩ := exists_maxDet hq hp
  rw [← h1] at h2 ⊢
  exact hν.det_mul_le hq (abs_pos.1 h2) hL

/-- The circumscribed Euclidean volume is the smallest volume of norms. -/
theorem circumscribedVolume_le (hν : IsNormVolume ν) (hp : IsDefinite p) :
    circumscribedVolume p ≤ ν p := by
  have h := hν.maxDet_mul_le (IsDefinite.normSeminorm _) hp
  rwa [hν.euclidean, mul_one] at h

/-- The inscribed Euclidean volume is the largest volume of norms. -/
theorem le_inscribedVolume (hν : IsNormVolume ν) (hp : IsDefinite p) :
    ν p ≤ inscribedVolume p := by
  have h := hν.maxDet_mul_le hp (IsDefinite.normSeminorm (𝔼 n))
  rwa [hν.euclidean, ← le_inv_mul_iff₀ (maxDet_pos hp (IsDefinite.normSeminorm _)), mul_one] at h

/-- The comass volume is the smallest volume of norms with the value at least `1` at the norm
`max |xᵢ|`. -/
theorem comassVolume_le (hν : IsNormVolume ν) (h1 : 1 ≤ ν (cubeNorm n)) (hp : IsDefinite p) :
    comassVolume p ≤ ν p := by
  refine le_trans ?_ (hν.maxDet_mul_le (isDefinite_cubeNorm n) hp)
  exact le_mul_of_one_le_right (maxDet_pos (isDefinite_cubeNorm n) hp).le h1

end IsNormVolume

/-- **John's theorem**: the inscribed and the circumscribed Euclidean volume differ at most by the
factor `n^{n/2}`. -/
theorem inscribedVolume_le_sqrt_pow_mul (hp : IsDefinite p) :
    inscribedVolume p ≤ √n ^ n * circumscribedVolume p := by
  rcases n.eq_zero_or_pos with rfl | hn
  · have h := isNormVolume_inscribedVolume.mono (n := 0) hp (q := normSeminorm ℝ (𝔼 0))
      fun x ↦ by simp [Subsingleton.elim x 0]
    have h' := isNormVolume_circumscribedVolume.mono (n := 0) (IsDefinite.normSeminorm (𝔼 0))
      (q := p) fun x ↦ by simp [Subsingleton.elim x 0]
    rw [isNormVolume_inscribedVolume.euclidean] at h
    rw [isNormVolume_circumscribedVolume.euclidean] at h'
    simpa using h.trans h'
  have hn' : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  obtain ⟨V', _, _, e, he⟩ := hp.exists_continuousLinearEquiv
  have : FiniteDimensional ℝ V' := e.toLinearEquiv.finiteDimensional
  obtain ⟨T, hT⟩ := TauCeti.exists_isMaxVolumeEllipsoid (𝕜 := ℝ) (E := 𝔼 n) (F := V')
    e.toLinearEquiv.finrank_eq
  -- The ellipsoid of John's theorem, as an automorphism of `ℝⁿ`.
  let A : 𝔼 n ≃L[ℝ] 𝔼 n := T.trans e.symm
  have hpA (x : 𝔼 n) : p (A x) = ‖T x‖ := by simp [A, ← he]
  have h1 := abs_det_le_maxDet hp (IsDefinite.normSeminorm (𝔼 n)) (L := (A : 𝔼 n →ₗ[ℝ] 𝔼 n))
    fun x ↦ by
      change p (A x) ≤ ‖x‖
      rw [hpA]
      simpa using (T : 𝔼 n →L[ℝ] V').le_of_opNorm_le hT.norm_le_one x
  have hdet : LinearMap.det (A : 𝔼 n →ₗ[ℝ] 𝔼 n) ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
  have hdet' : LinearMap.det (A.symm : 𝔼 n →ₗ[ℝ] 𝔼 n) =
      (LinearMap.det (A : 𝔼 n →ₗ[ℝ] 𝔼 n))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← LinearMap.det_comp, ← LinearMap.det_id (M := 𝔼 n) (A := ℝ)]
    congr 1
    ext1 x
    exact A.symm_apply_apply x
  have h2 := abs_det_le_maxDet (IsDefinite.normSeminorm (𝔼 n)) hp
    (L := (√(n : ℝ))⁻¹ • (A.symm : 𝔼 n →ₗ[ℝ] 𝔼 n)) fun x ↦ by
      change ‖(√(n : ℝ))⁻¹ • A.symm x‖ ≤ p x
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hn']
      have h := hT.norm_le_sqrt_finrank_mul_norm_apply (A.symm x)
      rwa [← hpA, A.apply_symm_apply, finrank_euclideanSpace_fin] at h
  rw [LinearMap.det_smul, finrank_euclideanSpace_fin, abs_mul, hdet', abs_inv,
    abs_of_pos (by positivity : (0 : ℝ) < (√(n : ℝ))⁻¹ ^ n), inv_pow,
    inv_mul_le_iff₀ (by positivity)] at h2
  exact (inv_anti₀ (abs_pos.2 hdet) h1).trans h2

/-- **Comparison of volumes of norms.** Any two volumes of norms on `ℝⁿ` differ at most by the
factor `n^{n/2}` (compare D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Theorem 5.5.18, where the factor is `n^{3n/2}`). -/
theorem IsNormVolume.le_sqrt_pow_mul {ν ν' : Seminorm ℝ (𝔼 n) → ℝ} (hν : IsNormVolume ν)
    (hν' : IsNormVolume ν') (hp : IsDefinite p) : ν p ≤ √n ^ n * ν' p :=
  (hν.le_inscribedVolume hp).trans ((inscribedVolume_le_sqrt_pow_mul hp).trans
    (mul_le_mul_of_nonneg_left (hν'.circumscribedVolume_le hp) (by positivity)))

end Examples

end TopComb.FinslerVolume
