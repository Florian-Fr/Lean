module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Irreducible Clifford modules and the lifts of isometries

Let `E` be a real inner product space and `A` a real normed `*`-algebra with the `C^*`-identity, for
example the real matrices of size `d`. A *graded irreducible Clifford module*
`TopComb.CliffordRep E A` is a linear family `γ(v)`, `v ∈ E`, of self-adjoint elements with
`γ(v)² = ‖v‖²`, together with a self-adjoint involution `Γ` that anticommutes with all `γ(v)`, such
that only the scalars commute with all `γ(v)`.

* `CliffordRep.exists_lift`: for every isometry `g` of `E` there is a unitary element `B` with
  `B γ(v) = γ(g v) B`;
* `CliffordRep.exists_deg`: `B Γ = ± Γ B` for each such `B`;
* `CliffordRep.exists_near_one`: a unitary element that almost commutes with all `γ(v)` is near `1`
  or near `-1`.

The signs are the values of `TopComb.ZMod2.sgn : ZMod 2 → ℝ`.
-/

@[expose] public section

noncomputable section

open Topology Module
open scoped RealInnerProductSpace

namespace TopComb

/-! ### Signs -/

namespace ZMod2

/-- The sign `(-1)ᵗ` of `t ∈ ℤ/2`. -/
def sgn (t : ZMod 2) : ℝ := if t = 0 then 1 else -1

@[simp] theorem sgn_zero : sgn 0 = 1 := ite_eq_left rfl

@[simp] theorem sgn_one : sgn 1 = -1 := ite_eq_right one_ne_zero

theorem eq_zero_or_eq_one : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide

theorem sgn_add (s t : ZMod 2) : sgn (s + t) = sgn s * sgn t := by
  rcases eq_zero_or_eq_one s with rfl | rfl <;> rcases eq_zero_or_eq_one t with rfl | rfl
  · simp
  · simp
  · simp
  · rw [show (1 + 1 : ZMod 2) = 0 by decide]
    simp

theorem sgn_mul_self (t : ZMod 2) : sgn t * sgn t = 1 := by
  rcases eq_zero_or_eq_one t with rfl | rfl <;> simp

theorem abs_sgn (t : ZMod 2) : |sgn t| = 1 := by
  rcases eq_zero_or_eq_one t with rfl | rfl <;> simp

end ZMod2

open ZMod2

/-! ### The structure -/

/-- **Graded irreducible Clifford modules**: a linear family of self-adjoint elements `γ(v)` with
`γ(v)² = ‖v‖²`, a grading `Γ`, and only the scalars commute with all `γ(v)`. -/
structure CliffordRep (E A : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedRing A]
    [NormedAlgebra ℝ A] [StarRing A] where
  /-- The multiplication by a vector. -/
  gam : E →ₗ[ℝ] A
  /-- The grading. -/
  gr : A
  star_gam : ∀ v, star (gam v) = gam v
  gam_mul_self : ∀ v, gam v * gam v = (‖v‖ ^ 2) • (1 : A)
  star_gr : star gr = gr
  gr_mul_gr : gr * gr = 1
  /-- The multiplication by a vector is odd. -/
  gr_mul_gam : ∀ v, gr * gam v = -(gam v * gr)
  /-- Only the scalars commute with all `γ(v)`. -/
  scalar : ∀ B : A, (∀ v, B * gam v = gam v * B) → ∃ a : ℝ, B = a • (1 : A)

namespace CliffordRep

variable {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedRing A]
  [NormedAlgebra ℝ A] [StarRing A] (M : CliffordRep E A)

/-- The polarized Clifford relation. -/
theorem gam_mul_add (v w : E) : M.gam v * M.gam w + M.gam w * M.gam v = (2 * ⟪v, w⟫) • (1 : A) := by
  have h := M.gam_mul_self (v + w)
  rw [map_add, add_mul, mul_add, mul_add, M.gam_mul_self, M.gam_mul_self, norm_add_sq_real,
    add_smul, add_smul] at h
  rw [← sub_eq_zero] at h ⊢
  rw [← h]
  abel

theorem gam_mul_of_inner_eq_zero {v w : E} (h : ⟪v, w⟫ = 0) :
    M.gam v * M.gam w = -(M.gam w * M.gam v) := by
  have h' := M.gam_mul_add v w
  rw [h, mul_zero, zero_smul] at h'
  exact eq_neg_of_add_eq_zero_left h'

omit [StarRing A] in
/-- A scalar with square `1` is a sign. -/
theorem smul_one_eq_one [Nontrivial A] {a : ℝ} (h : (a * a) • (1 : A) = 1) : a = 1 ∨ a = -1 := by
  rw [← Algebra.algebraMap_eq_smul_one, map_eq_one_iff _ (algebraMap ℝ A).injective] at h
  exact mul_self_eq_one_iff.1 h

/-! ### Lifts of isometries -/

/-- **Lifts.** A unitary element `B` lifts the linear map `g` of `E` if `B γ(v) = γ(g v) B`. -/
def IsLift (g : E → E) (B : A) : Prop := B ∈ unitary A ∧ ∀ v, B * M.gam v = M.gam (g v) * B

theorem isLift_id : M.IsLift id 1 := ⟨one_mem _, fun v ↦ by rw [one_mul, mul_one]; rfl⟩

variable {M} in
theorem IsLift.mul {g h : E → E} {B B' : A} (hB : M.IsLift g B) (hB' : M.IsLift h B') :
    M.IsLift (g ∘ h) (B * B') :=
  ⟨mul_mem hB.1 hB'.1, fun v ↦ by
    rw [mul_assoc, hB'.2, ← mul_assoc, hB.2, mul_assoc, Function.comp_apply]⟩

/-- The element `Γ γ(u)` lifts the reflection at the hyperplane orthogonal to the unit vector
`u`. -/
theorem isLift_reflection {u : E} (hu : ‖u‖ = 1) :
    M.IsLift (ℝ ∙ u)ᗮ.reflection (M.gr * M.gam u) := by
  have h1 : M.gam u * M.gam u = 1 := by rw [M.gam_mul_self, hu, one_pow, one_smul]
  have hs : star (M.gr * M.gam u) = M.gam u * M.gr := by rw [star_mul, M.star_gam, M.star_gr]
  refine ⟨Unitary.mem_iff.2 ⟨?_, ?_⟩, fun v ↦ ?_⟩
  · rw [hs, mul_assoc, ← mul_assoc M.gr, M.gr_mul_gr, one_mul, h1]
  · rw [hs, mul_assoc, ← mul_assoc (M.gam u), h1, one_mul, M.gr_mul_gr]
  · obtain ⟨p, hp, q, hq, rfl⟩ := (ℝ ∙ u).exists_add_mem_mem_orthogonal v
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hp
    have hqu : ⟪u, q⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hq
    have h2 : (ℝ ∙ u)ᗮ.reflection (a • u + q) = -(a • u) + q := by
      rw [map_add, map_smul, Submodule.reflection_orthogonalComplement_singleton_eq_neg,
        Submodule.reflection_mem_subspace_eq_self hq, smul_neg]
    have h3 : M.gr * M.gam u * M.gam q = M.gam q * (M.gr * M.gam u) := by
      rw [mul_assoc, M.gam_mul_of_inner_eq_zero hqu, mul_neg, ← mul_assoc, M.gr_mul_gam, neg_mul,
        neg_neg, mul_assoc]
    have h4 : M.gr * M.gam u * M.gam u = -(M.gam u * (M.gr * M.gam u)) := by
      rw [← mul_assoc (M.gam u), ← neg_mul, ← M.gr_mul_gam]
    rw [h2, map_add, map_add, map_neg, map_smul, mul_add, add_mul, h3, mul_smul_comm, h4, neg_mul,
      smul_mul_assoc, smul_neg]

/-- **Every isometry has a lift.** -/
theorem exists_lift [FiniteDimensional ℝ E] (g : E ≃ₗᵢ[ℝ] E) : ∃ B, M.IsLift g B := by
  obtain ⟨l, -, rfl⟩ := g.reflections_generate_dim
  induction l with
  | nil => exact ⟨1, M.isLift_id⟩
  | cons v l ih =>
    obtain ⟨B, hB⟩ := ih
    rw [List.map_cons, List.prod_cons]
    rcases eq_or_ne v 0 with rfl | hv
    · have hr : (ℝ ∙ (0 : E))ᗮ.reflection = 1 := by
        ext w
        exact Submodule.reflection_mem_subspace_eq_self (by simp)
      rw [hr, one_mul]
      exact ⟨B, hB⟩
    · have h1 : ‖(‖v‖⁻¹ • v)‖ = 1 := norm_smul_inv_norm hv
      have h2 : (ℝ ∙ (‖v‖⁻¹ • v)) = ℝ ∙ v :=
        Submodule.span_singleton_smul_eq (inv_ne_zero (norm_ne_zero_iff.2 hv)).isUnit v
      have h3 := M.isLift_reflection h1
      simp only [h2] at h3
      exact ⟨_, h3.mul hB⟩

/-! ### The degree -/

/-- The element `B` has degree `d ∈ ℤ/2`: `B Γ = (-1)ᵈ Γ B`. -/
def IsDeg (d : ZMod 2) (B : A) : Prop := B * M.gr = sgn d • (M.gr * B)

variable {M} in
theorem IsDeg.mul {d e : ZMod 2} {B C : A} (hB : M.IsDeg d B) (hC : M.IsDeg e C) :
    M.IsDeg (d + e) (B * C) := by
  rw [IsDeg, mul_assoc, hC, mul_smul_comm, ← mul_assoc, hB, smul_mul_assoc, smul_smul, sgn_add,
    mul_comm (sgn d), mul_assoc]

variable {M} in
theorem IsDeg.star [StarModule ℝ A] {d : ZMod 2} {B : A} (hB : M.IsDeg d B) :
    M.IsDeg d (star B) := by
  have h := congrArg Star.star hB
  rw [star_smul, star_mul, star_mul, M.star_gr, star_trivial (sgn d)] at h
  rw [IsDeg, h, smul_smul, sgn_mul_self, one_smul]

/-- **A lift is even or odd.** -/
theorem exists_deg [Nontrivial A] {g : E ≃ₗᵢ[ℝ] E} {B : A}
    (hB : M.IsLift g B) : ∃ d, M.IsDeg d B := by
  have hB1 := Unitary.star_mul_self_of_mem hB.1
  have hB2 := Unitary.mul_star_self_of_mem hB.1
  -- `star B` lifts the inverse
  have hinv (v : E) : star B * M.gam v = M.gam (g.symm v) * star B := by
    have h := hB.2 (g.symm v)
    rw [g.apply_symm_apply] at h
    calc star B * M.gam v = star B * (M.gam v * B) * star B := by
          rw [mul_assoc, mul_assoc, hB2, mul_one]
      _ = M.gam (g.symm v) * star B := by rw [← h, ← mul_assoc, hB1, one_mul]
  set C := B * M.gr * star B with hC
  have hC1 (v : E) : C * M.gam v = -(M.gam v * C) := by
    rw [hC, mul_assoc, hinv, ← mul_assoc, mul_assoc B, M.gr_mul_gam, mul_neg, ← mul_assoc, hB.2,
      g.apply_symm_apply, neg_mul, mul_assoc, mul_assoc, mul_assoc]
  have hC2 : C * C = 1 := by
    rw [hC, mul_assoc, mul_assoc B, ← mul_assoc (star B), ← mul_assoc (star B), hB1, one_mul,
      ← mul_assoc M.gr, M.gr_mul_gr, one_mul, hB2]
  obtain ⟨a, ha⟩ := M.scalar (M.gr * C) fun v ↦ by
    rw [mul_assoc, hC1, mul_neg, ← mul_assoc, M.gr_mul_gam, neg_mul, neg_neg, mul_assoc]
  have h1 : C = a • M.gr := by
    rw [← one_mul C, ← M.gr_mul_gr, mul_assoc, ha, mul_smul_comm, mul_one]
  have h2 : (a * a) • (1 : A) = 1 := by
    rw [← M.gr_mul_gr, ← smul_mul_smul_comm, ← h1, hC2, M.gr_mul_gr]
  have h3 : B * M.gr = a • (M.gr * B) := by
    rw [← smul_mul_assoc, ← h1, hC, mul_assoc, hB1, mul_one]
  rcases smul_one_eq_one h2 with rfl | rfl
  · exact ⟨0, by rw [IsDeg, sgn_zero, h3]⟩
  · exact ⟨1, by rw [IsDeg, sgn_one, h3]⟩

/-! ### Norms -/

section Norm

variable [CStarRing A] [Nontrivial A]

theorem norm_gam (v : E) : ‖M.gam v‖ = ‖v‖ := by
  have h := CStarRing.norm_star_mul_self (x := M.gam v)
  rw [M.star_gam, M.gam_mul_self, norm_smul, CStarRing.norm_one, mul_one, norm_pow, norm_norm,
    sq] at h
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 h.symm

/-- The multiplication as a continuous linear map. -/
def gamL : E →L[ℝ] A := M.gam.mkContinuous 1 fun v ↦ by rw [M.norm_gam, one_mul]

@[simp] theorem gamL_apply (v : E) : M.gamL v = M.gam v := rfl

theorem continuous_gam : Continuous M.gam := M.gamL.continuous

omit [CStarRing A] [Nontrivial A] in
theorem gr_mem_unitary : M.gr ∈ unitary A :=
  Unitary.mem_iff.2 ⟨by rw [M.star_gr, M.gr_mul_gr], by rw [M.star_gr, M.gr_mul_gr]⟩

variable {M} in
/-- An odd element is not near `1` or `-1`. -/
theorem IsDeg.le_norm_sub {B : A} (hB : M.IsDeg 1 B) (t : ZMod 2) :
    1 ≤ ‖B - sgn t • (1 : A)‖ := by
  set D := B - sgn t • (1 : A) with hD
  have h1 : D * M.gr + M.gr * D = -(2 * sgn t) • M.gr := by
    have h := hB
    rw [IsDeg, sgn_one, neg_one_smul] at h
    rw [hD, sub_mul, mul_sub, h, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  have h2 : ‖D * M.gr + M.gr * D‖ ≤ 2 * ‖D‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_mul_mem_unitary _ M.gr_mem_unitary,
      CStarRing.norm_mem_unitary_mul _ M.gr_mem_unitary, two_mul]
  rw [h1, norm_smul, CStarRing.norm_of_mem_unitary M.gr_mem_unitary, mul_one, norm_neg, norm_mul,
    Real.norm_eq_abs (sgn t), abs_sgn, mul_one, Real.norm_two] at h2
  linarith

/-- **Unitary elements that almost commute with the Clifford module** are near `1` or `-1`. -/
theorem exists_near_one [ProperSpace A] [StarModule ℝ A] {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ B ∈ unitary A, (∀ v, ‖B * M.gam v - M.gam v * B‖ ≤ ε * ‖v‖) →
      ∃ t, ‖B - sgn t • (1 : A)‖ < δ := by
  -- the elements that are not near `1` or `-1`, with the commutator bound as a closed condition
  by_contra! hcon
  let K : Set A := {B | B ∈ unitary A ∧ ∀ t, δ ≤ ‖B - sgn t • (1 : A)‖}
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · change IsClosed ((unitary A : Set A) ∩ {B | ∀ t, δ ≤ ‖B - sgn t • (1 : A)‖})
      refine (isClosed_unitary (R := A)).inter ?_
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun t ↦
        isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    · refine (Metric.isBounded_closedBall (x := (0 : A)) (r := 1)).subset fun B hB ↦ ?_
      rw [mem_closedBall_zero_iff, CStarRing.norm_of_mem_unitary hB.1]
  let F : ℕ → Set A := fun n ↦
    K ∩ ⋂ v, {B | ‖B * M.gam v - M.gam v * B‖ ≤ (1 / ((n : ℝ) + 1)) * ‖v‖}
  have hFc (n) : IsClosed (F n) := hKc.isClosed.inter (isClosed_iInter fun v ↦
    isClosed_le ((continuous_id.mul continuous_const).sub
      (continuous_const.mul continuous_id)).norm continuous_const)
  have hFn (n) : (F n).Nonempty := by
    obtain ⟨B, hB, h1, h2⟩ := hcon (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨B, ⟨hB, h2⟩, Set.mem_iInter.2 h1⟩
  have hFm (n) : F (n + 1) ⊆ F n := by
    refine fun B hB ↦ ⟨hB.1, Set.mem_iInter.2 fun v ↦ ?_⟩
    have h : ‖B * M.gam v - M.gam v * B‖ ≤ _ := Set.mem_iInter.1 hB.2 v
    refine h.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨B, hB⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F hFm hFn
    (hKc.of_isClosed_subset (hFc 0) Set.inter_subset_left) hFc
  have hB0 := (Set.mem_iInter.1 hB 0).1
  obtain ⟨a, ha⟩ := M.scalar B fun v ↦ by
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.mul_const ‖v‖
    rw [zero_mul] at h
    exact ge_of_tendsto' h fun n ↦ Set.mem_iInter.1 (Set.mem_iInter.1 hB n).2 v
  have h1 := Unitary.star_mul_self_of_mem hB0.1
  rw [ha, star_smul, star_one, star_trivial, smul_mul_smul_comm, one_mul] at h1
  have h2 : ∃ t, a = sgn t := by
    rcases smul_one_eq_one h1 with rfl | rfl
    exacts [⟨0, sgn_zero.symm⟩, ⟨1, sgn_one.symm⟩]
  obtain ⟨t, rfl⟩ := h2
  have h3 := hB0.2 t
  rw [ha, sub_self, norm_zero] at h3
  exact absurd h3 (not_le.2 hδ)

end Norm

end CliffordRep

end TopComb
